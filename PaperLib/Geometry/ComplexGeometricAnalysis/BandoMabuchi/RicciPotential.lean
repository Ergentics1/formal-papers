/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import PaperLib.Geometry.Complex.KahlerRicci.Models
public import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.AubinEnergy
public import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.DelignePairing

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Ricci Potential and Volume Ratio

standard Lean axioms Kähler-geometric foundations for the Bando–Mabuchi continuity method:
1. Pointwise unitary diagonalization of `J`-invariant real two-forms relative to a Kähler form `σ`.
2. Smooth volume ratio `τ^n / σ^n`, agreement of `σ^n / n!` with the Riemannian volume form of
   `g_σ`, and identification of `d(log(τ^n / σ^n))` with the trace of `∇^τ - ∇^σ`.
3. Coordinate-free Ricci-form difference formula
   `hτ.ricciForm - hσ.ricciForm = -realIDelDelBar E (logVolumeRatio hσ hτ hn)` and its
   Kähler–Einstein / continuity-equation consequences.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

section UnitaryFiber

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma eval₂_add_left_E (η : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (u v w : E) :
    η.eval₂ x (u + v) w = η.eval₂ x u w + η.eval₂ x v w :=
  SmoothBundleForm.eval₂_add_left η x u v w

private lemma eval₂_add_right_E (η : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (u v w : E) :
    η.eval₂ x u (v + w) = η.eval₂ x u v + η.eval₂ x u w :=
  SmoothBundleForm.eval₂_add_right η x u v w

private lemma eval₂_neg_right_E (η : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (u v : E) :
    η.eval₂ x u (-v) = -η.eval₂ x u v :=
  SmoothBundleForm.eval₂_neg_right η x u v

private lemma eval₂_smul_left_E (η : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (r : ℝ) (u v : E) :
    η.eval₂ x (r • u) v = r * η.eval₂ x u v :=
  SmoothBundleForm.eval₂_smul_left η x r u v

private lemma eval₂_smul_right_E (η : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (r : ℝ) (u v : E) :
    η.eval₂ x u (r • v) = r * η.eval₂ x u v :=
  SmoothBundleForm.eval₂_smul_right η x r u v

private lemma eval₂_swap_E (η : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (u v : E) :
    η.eval₂ x u v = -η.eval₂ x v u :=
  SmoothBundleForm.eval₂_swap η x u v

private lemma eval₂_zero_left_E (η : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (v : E) :
    η.eval₂ x (0 : E) v = 0 :=
  SmoothBundleForm.eval₂_zero_left η x v

private lemma eval₂_self_E (η : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) (u : E) :
    η.eval₂ x u u = 0 :=
  SmoothBundleForm.eval₂_self η x u

private lemma eval₂_apply_I_left_of_invariant {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hη : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x : M) (u v : E) :
    η.eval₂ x (Complex.I • u) v = -η.eval₂ x u (Complex.I • v) := by
  have h := SmoothTwoForm.invariant_iff.mp hη x u (Complex.I • v)
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply,
    SmoothAlmostComplexStructure.ofComplexManifold_apply,
    smul_smul, Complex.I_mul_I, neg_one_smul, eval₂_neg_right_E] at h
  linarith

private lemma eval₂_apply_I_symm_of_invariant {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hη : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x : M) (u v : E) :
    η.eval₂ x u (Complex.I • v) = η.eval₂ x v (Complex.I • u) := by
  have h := eval₂_apply_I_left_of_invariant hη x u v
  rw [eval₂_swap_E η x (Complex.I • u) v] at h
  linarith

variable [FiniteDimensional ℂ E]

private lemma eval₂_apply_I_pos_of_isKahler {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (x : M) {u : E} (hu : u ≠ 0) :
    0 < σ.eval₂ x u (Complex.I • u) := by
  have ht := SmoothTwoForm.tames_iff.mp hσ.tames x u hu
  rwa [SmoothAlmostComplexStructure.ofComplexManifold_apply] at ht

/-- Wrapper type carrying the Hermitian inner product induced by a Kähler form `σ` at `x`. -/
structure KahlerFiber {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (x : M) where
  /-- Underlying vector in `E = TangentSpace 𝓘(ℝ, E) x`. -/
  val : E

namespace KahlerFiber

variable {σ : SmoothTwoForm 𝓘(ℝ, E) M} {hσ : σ.IsKahlerForm E} {x : M}

@[ext]
theorem ext {u v : KahlerFiber hσ x} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

instance : AddCommGroup (KahlerFiber hσ x) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ n u := ext (succ_nsmul u.val n)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n u := ext (by
    change ((n.succ : ℕ) : ℤ) • u.val = (n : ℤ) • u.val + u.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n u := ext (by
    change Int.negSucc n • u.val = -(((n.succ : ℕ) : ℤ) • u.val)
    rw [negSucc_zsmul, natCast_zsmul])
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)

instance : Module ℂ (KahlerFiber hσ x) where
  smul r u := ⟨r • u.val⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

instance : Module ℝ (KahlerFiber hσ x) where
  smul r u := ⟨r • u.val⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

instance : IsScalarTower ℝ ℂ (KahlerFiber hσ x) where
  smul_assoc r z u := ext (smul_assoc r z u.val)

/-- Complex linear equivalence `KahlerFiber hσ x ≃ₗ[ℂ] E`. -/
def linearEquiv : KahlerFiber hσ x ≃ₗ[ℂ] E where
  toFun := KahlerFiber.val
  invFun := KahlerFiber.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℂ (KahlerFiber hσ x) :=
  Module.Finite.equiv linearEquiv.symm

/-- Hermitian inner product core on `KahlerFiber hσ x`:
`⟪u, v⟫_ℂ = σ(u, i v) + i σ(u, v)` (antilinear in first slot, linear in second slot). -/
@[instance_reducible]
def hermitianCore (hσ : σ.IsKahlerForm E) (x : M) :
    InnerProductSpace.Core ℂ (KahlerFiber hσ x) where
  inner u v := ⟨σ.eval₂ x u.val (Complex.I • v.val), σ.eval₂ x u.val v.val⟩
  conj_inner_symm u v := by
    apply Complex.ext
    · simp only [Complex.conj_re]
      exact (eval₂_apply_I_symm_of_invariant hσ.invariant x u.val v.val).symm
    · simp only [Complex.conj_im]
      exact (eval₂_swap_E σ x u.val v.val).symm
  re_inner_nonneg u := by
    by_cases hu : u.val = 0
    · change 0 ≤ σ.eval₂ x u.val (Complex.I • u.val)
      rw [hu, eval₂_zero_left_E]
    · exact (eval₂_apply_I_pos_of_isKahler hσ x hu).le
  definite u hu := by
    cases u with
    | mk u =>
      by_contra hne
      have hu0 : u ≠ 0 := fun h0 ↦ hne (ext h0)
      have hre : σ.eval₂ x u (Complex.I • u) = 0 := congrArg Complex.re hu
      exact (eval₂_apply_I_pos_of_isKahler hσ x hu0).ne' hre
  add_left u v w := by
    apply Complex.ext
    · change σ.eval₂ x (u.val + v.val) (Complex.I • w.val) =
        σ.eval₂ x u.val (Complex.I • w.val) + σ.eval₂ x v.val (Complex.I • w.val)
      exact eval₂_add_left_E σ x u.val v.val (Complex.I • w.val)
    · change σ.eval₂ x (u.val + v.val) w.val = σ.eval₂ x u.val w.val + σ.eval₂ x v.val w.val
      exact eval₂_add_left_E σ x u.val v.val w.val
  smul_left u v r := by
    have hre : r.re • u.val + r.im • (Complex.I • u.val) = r • u.val := by
      change (r.re : ℂ) • u.val + (r.im : ℂ) • (Complex.I • u.val) = r • u.val
      rw [smul_smul, ← add_smul, Complex.re_add_im]
    have hI2 (a : E) : Complex.I • (Complex.I • a) = -a := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    apply Complex.ext
    · change σ.eval₂ x (r • u.val) (Complex.I • v.val) =
        (starRingEnd ℂ r * ⟨σ.eval₂ x u.val (Complex.I • v.val), σ.eval₂ x u.val v.val⟩).re
      rw [← hre, eval₂_add_left_E, eval₂_smul_left_E, eval₂_smul_left_E,
        eval₂_apply_I_left_of_invariant hσ.invariant, hI2, eval₂_neg_right_E, neg_neg]
      simp [Complex.mul_re]
    · change σ.eval₂ x (r • u.val) v.val =
        (starRingEnd ℂ r * ⟨σ.eval₂ x u.val (Complex.I • v.val), σ.eval₂ x u.val v.val⟩).im
      rw [← hre, eval₂_add_left_E, eval₂_smul_left_E, eval₂_smul_left_E,
        eval₂_apply_I_left_of_invariant hσ.invariant]
      simp [Complex.mul_im]

instance : NormedAddCommGroup (KahlerFiber hσ x) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := hermitianCore hσ x)

instance : InnerProductSpace ℂ (KahlerFiber hσ x) :=
  InnerProductSpace.ofCore (hermitianCore hσ x).toCore

instance : CompleteSpace (KahlerFiber hσ x) :=
  FiniteDimensional.completeSpace ℂ (KahlerFiber hσ x)

@[simp]
lemma inner_re (u v : KahlerFiber hσ x) :
    (@inner ℂ (KahlerFiber hσ x) _ u v).re = σ.eval₂ x u.val (Complex.I • v.val) := rfl

@[simp]
lemma inner_im (u v : KahlerFiber hσ x) :
    (@inner ℂ (KahlerFiber hσ x) _ u v).im = σ.eval₂ x u.val v.val := rfl

end KahlerFiber

/-- Any Kähler form `σ` admits at every point `x` a complex basis `c : Basis (Fin n) ℂ E` that is
simultaneously `g_σ`-orthonormal and a Darboux basis for `σ`. -/
theorem exists_unitaryBasis {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    ∃ c : Module.Basis (Fin n) ℂ E,
      (∀ i j, σ.eval₂ x (c i) (c j) = 0) ∧
      (∀ i j, σ.eval₂ x (Complex.I • c i) (Complex.I • c j) = 0) ∧
      (∀ i j, σ.eval₂ x (c i) (Complex.I • c j) = if i = j then 1 else 0) := by
  have hfn : Module.finrank ℂ (KahlerFiber hσ x) = n := by
    rw [KahlerFiber.linearEquiv.finrank_eq, hn]
  let ob : OrthonormalBasis (Fin n) ℂ (KahlerFiber hσ x) :=
    (stdOrthonormalBasis ℂ (KahlerFiber hσ x)).reindex (finCongr hfn)
  let c : Module.Basis (Fin n) ℂ E := ob.toBasis.map KahlerFiber.linearEquiv
  have hc_eq (k : Fin n) : c k = (ob k).val := by simp [c, KahlerFiber.linearEquiv]
  refine ⟨c, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; exact eval₂_self_E σ x (c i)
    · have him := congrArg Complex.im (ob.orthonormal.2 hij)
      rw [KahlerFiber.inner_im, Complex.zero_im] at him
      rw [hc_eq, hc_eq]; exact him
  · have hinv := SmoothTwoForm.invariant_iff.mp hσ.invariant x (c i) (c j)
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply,
      SmoothAlmostComplexStructure.ofComplexManifold_apply] at hinv
    rw [hinv]
    by_cases hij : i = j
    · subst hij; exact eval₂_self_E σ x (c i)
    · have him := congrArg Complex.im (ob.orthonormal.2 hij)
      rw [KahlerFiber.inner_im, Complex.zero_im] at him
      rw [hc_eq, hc_eq]; exact him
  · by_cases hij : i = j
    · subst hij
      have h1 : @inner ℂ (KahlerFiber hσ x) _ (ob i) (ob i) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ob.orthonormal.1 i]; simp
      have hre := congrArg Complex.re h1
      rw [KahlerFiber.inner_re, Complex.one_re] at hre
      simp only [↓reduceIte, hc_eq]
      exact hre
    · have hre := congrArg Complex.re (ob.orthonormal.2 hij)
      rw [KahlerFiber.inner_re, Complex.zero_re] at hre
      simp only [hij, ↓reduceIte, hc_eq]
      exact hre

/-- Simultaneous unitary diagonalization: for any `J`-invariant smooth two-form `η` and Kähler form
`σ` at a point `x`, there is a `σ`-unitary complex basis `c : Basis (Fin n) ℂ E` and real
eigenvalues `lam : Fin n → ℝ` diagonalizing `η` simultaneously with `σ`. -/
theorem exists_simultaneousUnitaryBasis {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hη : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    ∃ (c : Module.Basis (Fin n) ℂ E) (lam : Fin n → ℝ),
      (∀ i j, σ.eval₂ x (c i) (c j) = 0) ∧
      (∀ i j, σ.eval₂ x (Complex.I • c i) (Complex.I • c j) = 0) ∧
      (∀ i j, σ.eval₂ x (c i) (Complex.I • c j) = if i = j then 1 else 0) ∧
      (∀ i j, η.eval₂ x (c i) (c j) = 0) ∧
      (∀ i j, η.eval₂ x (Complex.I • c i) (Complex.I • c j) = 0) ∧
      (∀ i j, η.eval₂ x (c i) (Complex.I • c j) = if i = j then lam i else 0) := by
  have hfn : Module.finrank ℂ (KahlerFiber hσ x) = n := by
    rw [KahlerFiber.linearEquiv.finrank_eq, hn]
  -- Sesquilinear form `B(u, v) = η(u, i v) + i η(u, v)` represented by a self-adjoint operator `T`.
  let formAt (u : KahlerFiber hσ x) : KahlerFiber hσ x →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ ⟨η.eval₂ x u.val (Complex.I • v.val), η.eval₂ x u.val v.val⟩
      map_add' := fun v w ↦ by
        apply Complex.ext
        · change η.eval₂ x u.val (Complex.I • (v.val + w.val)) =
            η.eval₂ x u.val (Complex.I • v.val) + η.eval₂ x u.val (Complex.I • w.val)
          rw [smul_add, eval₂_add_right_E]
        · change η.eval₂ x u.val (v.val + w.val) = η.eval₂ x u.val v.val + η.eval₂ x u.val w.val
          exact eval₂_add_right_E η x u.val v.val w.val
      map_smul' := fun r v ↦ by
        have hrv : r.re • v.val + r.im • (Complex.I • v.val) = r • v.val := by
          change (r.re : ℂ) • v.val + (r.im : ℂ) • (Complex.I • v.val) = r • v.val
          rw [smul_smul, ← add_smul, Complex.re_add_im]
        have hI2 (a : E) : Complex.I • (Complex.I • a) = -a := by
          rw [smul_smul, Complex.I_mul_I, neg_one_smul]
        apply Complex.ext
        · change η.eval₂ x u.val (Complex.I • (r • v.val)) =
            (r * ⟨η.eval₂ x u.val (Complex.I • v.val), η.eval₂ x u.val v.val⟩).re
          rw [← hrv, smul_add, smul_comm Complex.I r.re, smul_comm Complex.I r.im, hI2,
            eval₂_add_right_E, eval₂_smul_right_E, eval₂_smul_right_E, eval₂_neg_right_E]
          simp [Complex.mul_re]; ring
        · change η.eval₂ x u.val (r • v.val) =
            (r * ⟨η.eval₂ x u.val (Complex.I • v.val), η.eval₂ x u.val v.val⟩).im
          rw [← hrv, eval₂_add_right_E, eval₂_smul_right_E, eval₂_smul_right_E]
          simp [Complex.mul_im] }
  -- Represent `formAt u` via Riesz representation: `⟪T u, v⟫ = formAt u v`.
  let Tfun (u : KahlerFiber hσ x) : KahlerFiber hσ x :=
    (InnerProductSpace.toDual ℂ (KahlerFiber hσ x)).symm
      (formAt u).toContinuousLinearMap
  have hinnerT (u v : KahlerFiber hσ x) :
      @inner ℂ (KahlerFiber hσ x) _ (Tfun u) v =
        ⟨η.eval₂ x u.val (Complex.I • v.val), η.eval₂ x u.val v.val⟩ := by
    simp [Tfun, formAt]
  have hT_symm_aux (u v : KahlerFiber hσ x) :
      @inner ℂ (KahlerFiber hσ x) _ (Tfun u) v =
        @inner ℂ (KahlerFiber hσ x) _ u (Tfun v) := by
    have h1 := hinnerT u v
    have h2 := hinnerT v u
    have h3 : @inner ℂ (KahlerFiber hσ x) _ u (Tfun v) =
        starRingEnd ℂ (@inner ℂ (KahlerFiber hσ x) _ (Tfun v) u) :=
      (inner_conj_symm u (Tfun v)).symm
    rw [h1, h3, h2]
    apply Complex.ext
    · simp only [Complex.conj_re]
      exact eval₂_apply_I_symm_of_invariant hη x u.val v.val
    · simp only [Complex.conj_im]
      exact eval₂_swap_E η x u.val v.val
  let T : KahlerFiber hσ x →ₗ[ℂ] KahlerFiber hσ x :=
    { toFun := Tfun
      map_add' := fun u₁ u₂ ↦ ext_inner_right ℂ fun v ↦ by
        rw [inner_add_left, hinnerT, hinnerT, hinnerT]
        apply Complex.ext
        · exact eval₂_add_left_E η x u₁.val u₂.val (Complex.I • v.val)
        · exact eval₂_add_left_E η x u₁.val u₂.val v.val
      map_smul' := fun r u ↦ ext_inner_right ℂ fun v ↦ by
        simp only [RingHom.id_apply]
        rw [hT_symm_aux, inner_smul_left, ← hT_symm_aux, inner_smul_left] }
  have hT_symm : T.IsSymmetric := hT_symm_aux
  let ob := hT_symm.eigenvectorBasis hfn
  let lam := hT_symm.eigenvalues hfn
  let c : Module.Basis (Fin n) ℂ E := ob.toBasis.map KahlerFiber.linearEquiv
  have hc_eq (k : Fin n) : c k = (ob k).val := by simp [c, KahlerFiber.linearEquiv]
  refine ⟨c, lam, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_,
      fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; exact eval₂_self_E σ x (c i)
    · have him := congrArg Complex.im (ob.orthonormal.2 hij)
      rw [KahlerFiber.inner_im, Complex.zero_im] at him
      rw [hc_eq, hc_eq]; exact him
  · have hinv := SmoothTwoForm.invariant_iff.mp hσ.invariant x (c i) (c j)
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply,
      SmoothAlmostComplexStructure.ofComplexManifold_apply] at hinv
    rw [hinv]
    by_cases hij : i = j
    · subst hij; exact eval₂_self_E σ x (c i)
    · have him := congrArg Complex.im (ob.orthonormal.2 hij)
      rw [KahlerFiber.inner_im, Complex.zero_im] at him
      rw [hc_eq, hc_eq]; exact him
  · by_cases hij : i = j
    · subst hij
      have h1 : @inner ℂ (KahlerFiber hσ x) _ (ob i) (ob i) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ob.orthonormal.1 i]; simp
      have hre := congrArg Complex.re h1
      rw [KahlerFiber.inner_re, Complex.one_re] at hre
      simp only [↓reduceIte, hc_eq]
      exact hre
    · have hre := congrArg Complex.re (ob.orthonormal.2 hij)
      rw [KahlerFiber.inner_re, Complex.zero_re] at hre
      simp only [hij, ↓reduceIte, hc_eq]
      exact hre
  · have hTe : @inner ℂ (KahlerFiber hσ x) _ (T (ob i)) (ob j) =
        (lam i : ℂ) * @inner ℂ (KahlerFiber hσ x) _ (ob i) (ob j) := by
      simp only [lam, ob, hT_symm.apply_eigenvectorBasis hfn i, inner_smul_left,
        RCLike.conj_ofReal]; rfl
    have him := congrArg Complex.im ((hinnerT (ob i) (ob j)).symm.trans hTe)
    by_cases hij : i = j
    · subst hij; exact eval₂_self_E η x (c i)
    · rw [ob.orthonormal.2 hij, mul_zero, Complex.zero_im] at him
      rw [hc_eq, hc_eq]; exact him
  · have hinv := SmoothTwoForm.invariant_iff.mp hη x (c i) (c j)
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply,
      SmoothAlmostComplexStructure.ofComplexManifold_apply] at hinv
    rw [hinv]
    by_cases hij : i = j
    · subst hij; exact eval₂_self_E η x (c i)
    · have hTe : @inner ℂ (KahlerFiber hσ x) _ (T (ob i)) (ob j) = 0 := by
        rw [hT_symm.apply_eigenvectorBasis hfn i, inner_smul_left, ob.orthonormal.2 hij, mul_zero]
      have him := congrArg Complex.im ((hinnerT (ob i) (ob j)).symm.trans hTe)
      rw [Complex.zero_im] at him
      rw [hc_eq, hc_eq]; exact him
  · have hTe : @inner ℂ (KahlerFiber hσ x) _ (T (ob i)) (ob j) =
        (lam i : ℂ) * @inner ℂ (KahlerFiber hσ x) _ (ob i) (ob j) := by
      simp only [lam, ob, hT_symm.apply_eigenvectorBasis hfn i, inner_smul_left,
        RCLike.conj_ofReal]; rfl
    have hre := congrArg Complex.re ((hinnerT (ob i) (ob j)).symm.trans hTe)
    by_cases hij : i = j
    · subst hij
      have h1 : @inner ℂ (KahlerFiber hσ x) _ (ob i) (ob i) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ob.orthonormal.1 i]; simp
      rw [h1, mul_one, Complex.ofReal_re] at hre
      simp only [↓reduceIte, hc_eq]
      exact hre
    · rw [ob.orthonormal.2 hij, mul_zero, Complex.zero_re] at hre
      simp only [hij, ↓reduceIte, hc_eq]
      exact hre

end UnitaryFiber

section VolumeRatioAndAgreement

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The real-orthonormal basis `b = c.complexToReal.reindex (complexRealIndexEquiv n)` associated
to a `σ`-unitary complex basis `c` at `x`. -/
def unitaryRealBasis {n : ℕ} (c : Module.Basis (Fin n) ℂ E) :
    Module.Basis (Fin (2 * n)) ℝ E :=
  c.complexToReal.reindex (complexRealIndexEquiv n)

lemma unitaryRealBasis_orientation {n : ℕ} (hn : Module.finrank ℂ E = n)
    (c : Module.Basis (Fin n) ℂ E) (x : M) :
    (unitaryRealBasis c).orientation =
      ((complexManifoldOrientation E M).reindex
        (finCongr (congrArg (2 * ·) hn))).orientationAt x := by
  rw [Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation, unitaryRealBasis,
    Module.Basis.orientation_reindex]
  exact c.complexOrientation_eq_reindex hn.symm

omit [FiniteDimensional ℂ E] in
lemma unitaryRealBasis_symm_eq {n : ℕ} (c : Module.Basis (Fin n) ℂ E) (k : Fin (2 * n)) :
    unitaryRealBasis c k =
      if k.val % 2 = 0 then c ⟨k.val / 2, by omega⟩
      else Complex.I • c ⟨k.val / 2, by omega⟩ := by
  have hsymm : (complexRealIndexEquiv n).symm k =
      (⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩) := by
    apply (complexRealIndexEquiv n).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    rw [complexRealIndexEquiv_apply_val]
    dsimp only
    omega
  change (c.complexToReal.reindex (complexRealIndexEquiv n)) k = _
  rw [Module.Basis.reindex_apply, hsymm]
  have hmod : k.val % 2 = 0 ∨ k.val % 2 = 1 := Nat.mod_two_eq_zero_or_one k.val
  rcases hmod with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For a Kähler form `σ` on a complex manifold of complex dimension `n`, its symplectic volume
form `σ.volumeForm n = σ^n / n!` equals `riemannianVolumeForm` for the induced Kähler metric `g_σ`
and the canonical complex orientation. -/
theorem volumeForm_eq_riemannianVolumeForm {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    (σ.volumeForm n).1 x =
      riemannianVolumeForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))) x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  obtain ⟨c, hc00, hc11, hc01⟩ := exists_unitaryBasis hσ hn x
  let b : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) := unitaryRealBasis c
  have hortho : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro p q
    change hσ.toContMDiffRiemannianMetric.inner x (b p) (b q) = if p = q then 1 else 0
    rw [hσ.toContMDiffRiemannianMetric_inner]
    change σ.eval₂ x (unitaryRealBasis c p)
        (SmoothAlmostComplexStructure.ofComplexManifold E M x (unitaryRealBasis c q)) = _
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply]
    simp only [unitaryRealBasis_symm_eq]
    by_cases hp : p.val % 2 = 0 <;> by_cases hq : q.val % 2 = 0
    · simp only [hp, hq, ↓reduceIte]
      by_cases hdiv : p.val / 2 = q.val / 2
      · have hpq : p = q := Fin.ext (by omega)
        simp only [hpq, hc01, ↓reduceIte]
      · have hpq : p ≠ q := fun h ↦ hdiv (congrArg (fun r : Fin (2 * n) ↦ r.val / 2) h)
        have hfin : (⟨p.val / 2, by omega⟩ : Fin n) ≠ ⟨q.val / 2, by omega⟩ :=
          fun h ↦ hdiv (congrArg Fin.val h)
        simp only [hpq, hfin, hc01, ↓reduceIte]
    · simp only [hp, hq, ↓reduceIte]
      have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
      simp only [hpq, ↓reduceIte]
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, eval₂_neg_right_E, hc00, neg_zero]
    · simp only [hp, hq, ↓reduceIte]
      have hpq : p ≠ q := fun h ↦ hp (h ▸ hq)
      simp only [hpq, ↓reduceIte, hc11]
    · simp only [hp, hq, ↓reduceIte]
      have hp1 : p.val % 2 = 1 := (Nat.mod_two_eq_zero_or_one p.val).resolve_left hp
      have hq1 : q.val % 2 = 1 := (Nat.mod_two_eq_zero_or_one q.val).resolve_left hq
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, eval₂_neg_right_E,
        eval₂_swap_E σ x (Complex.I • _) _, neg_neg]
      by_cases hdiv : p.val / 2 = q.val / 2
      · have hpq : p = q := Fin.ext (by omega)
        have hfin : (⟨q.val / 2, by omega⟩ : Fin n) = ⟨p.val / 2, by omega⟩ := Fin.ext hdiv.symm
        simp only [hpq, hfin, hc01, ↓reduceIte]
      · have hpq : p ≠ q := fun h ↦ hdiv (congrArg (fun r : Fin (2 * n) ↦ r.val / 2) h)
        have hfin : (⟨q.val / 2, by omega⟩ : Fin n) ≠ ⟨p.val / 2, by omega⟩ :=
          fun h ↦ hdiv (congrArg Fin.val h).symm
        simp only [hpq, hfin, hc01, ↓reduceIte]
  let ob : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    b.toOrthonormalBasis hortho
  have hob_orient : ob.toBasis.orientation = o.orientationAt x := by
    rw [Module.Basis.toBasis_toOrthonormalBasis]
    exact unitaryRealBasis_orientation hn c x
  have hdarb : (hσ.isNondegenerate.symplecticFormAt x).IsDarbouxBasis c.complexToReal := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
      have h0 : c.complexToReal (i, 0) = c i := by simp
      have h0' : c.complexToReal (j, 0) = c j := by simp
      change σ.eval₂ x (c.complexToReal (i, 0)) (c.complexToReal (j, 0)) = 0
      rw [h0, h0']; exact hc00 i j
    · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
      have h1 : c.complexToReal (i, 1) = Complex.I • c i := by simp
      have h1' : c.complexToReal (j, 1) = Complex.I • c j := by simp
      change σ.eval₂ x (c.complexToReal (i, 1)) (c.complexToReal (j, 1)) = 0
      rw [h1, h1']; exact hc11 i j
    · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
      have h0 : c.complexToReal (i, 0) = c i := by simp
      have h1 : c.complexToReal (j, 1) = Complex.I • c j := by simp
      change σ.eval₂ x (c.complexToReal (i, 0)) (c.complexToReal (j, 1)) = if i = j then 1 else 0
      rw [h0, h1]; exact hc01 i j
  have hvol1 : (σ.volumeForm n).1 x ob = 1 := by
    have heq_idx :
        finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)) = complexRealIndexEquiv n := by
      ext ⟨i, k⟩; simp; omega
    have h := hσ.isNondegenerate.volumeForm_apply_reindex hdarb
    rw [heq_idx] at h
    have hob_coe : (ob : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) = b :=
      Module.Basis.coe_toOrthonormalBasis b hortho
    rw [hob_coe]
    exact h
  exact eq_riemannianVolumeForm_of_apply_orthonormal o x ((σ.volumeForm n).1 x) ob hob_orient hvol1

/-- Pointwise volume ratio `τ^n / σ^n` of two two-forms `σ` and `τ`. -/
def volumeRatioFun (σ τ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M) : ℝ :=
  let hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  let b : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    Module.finBasisOfFinrankEq ℝ E hnR
  (τ.volumeForm n).1 x b / (σ.volumeForm n).1 x b

/-- At every point `x`, `(τ.volumeForm n).1 x = volumeRatioFun σ τ hn x • (σ.volumeForm n).1 x`. -/
theorem volumeForm_eq_volumeRatioFun_smul {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    (τ.volumeForm n).1 x = volumeRatioFun σ τ hn x • (σ.volumeForm n).1 x := by
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  let b : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    Module.finBasisOfFinrankEq ℝ E hnR
  have hne : (σ.volumeForm n).1 x b ≠ 0 := by
    intro h0
    have hzero : (σ.volumeForm n).1 x = 0 := by
      ext v
      have heq := ((σ.volumeForm n).1 x).toAlternatingMap.eq_smul_basis_det b
      have hv := congrArg (fun A : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ A v) heq
      change (σ.volumeForm n).1 x v = (σ.volumeForm n).1 x b * b.det v at hv
      rw [hv, h0, zero_mul]; rfl
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    exact hσ.isNondegenerate.volumeForm_apply_ne_zero hnR x hzero
  ext v
  have hτeq := ((τ.volumeForm n).1 x).toAlternatingMap.eq_smul_basis_det b
  have hσeq := ((σ.volumeForm n).1 x).toAlternatingMap.eq_smul_basis_det b
  have hτv := congrArg (fun A : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ A v) hτeq
  have hσv := congrArg (fun A : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ A v) hσeq
  change (τ.volumeForm n).1 x v = (τ.volumeForm n).1 x b * b.det v at hτv
  change (σ.volumeForm n).1 x v = (σ.volumeForm n).1 x b * b.det v at hσv
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hτv, hσv]
  change (τ.volumeForm n).1 x b * b.det v =
    ((τ.volumeForm n).1 x b / (σ.volumeForm n).1 x b) * ((σ.volumeForm n).1 x b * b.det v)
  field_simp [hne]

/-- Evaluating `volumeRatioFun` on ANY basis of `T_x M`. -/
theorem volumeRatioFun_eq_div_basis {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) {x : M}
    (b : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    volumeRatioFun σ τ hn x = (τ.volumeForm n).1 x b / (σ.volumeForm n).1 x b := by
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  have hne : (σ.volumeForm n).1 x b ≠ 0 := by
    intro h0
    have hzero : (σ.volumeForm n).1 x = 0 := by
      ext v
      have heq := ((σ.volumeForm n).1 x).toAlternatingMap.eq_smul_basis_det b
      have hv := congrArg (fun A : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ A v) heq
      change (σ.volumeForm n).1 x v = (σ.volumeForm n).1 x b * b.det v at hv
      rw [hv, h0, zero_mul]; rfl
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    exact hσ.isNondegenerate.volumeForm_apply_ne_zero hnR x hzero
  have h := congrArg (fun A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ A b)
    (volumeForm_eq_volumeRatioFun_smul hσ (τ := τ) hn x)
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h
  rw [h, mul_div_cancel_right₀ _ hne]

/-- The volume ratio of two Kähler forms is everywhere strictly positive. -/
theorem volumeRatioFun_pos {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hτ : τ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    0 < volumeRatioFun σ τ hn x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  obtain ⟨c, -, -, -⟩ := exists_unitaryBasis hσ hn x
  let b : Module.Basis (Fin (2 * n)) ℝ E := unitaryRealBasis c
  have hb : b.orientation =
      ((complexManifoldOrientation E M).reindex
        (finCongr (congrArg (2 * ·) hn))).orientationAt x :=
    unitaryRealBasis_orientation hn c x
  have hσpos : 0 < (σ.volumeForm n).1 x b := by
    have hbσ := hb
    rw [← hσ.tames.volumeOrientation_eq_complexManifoldOrientation hn] at hbσ
    exact (hσ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b).mp hbσ
  have hτpos : 0 < (τ.volumeForm n).1 x b := by
    have hbτ := hb
    rw [← hτ.tames.volumeOrientation_eq_complexManifoldOrientation hn] at hbτ
    exact (hτ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b).mp hbτ
  rw [volumeRatioFun_eq_div_basis hσ hn b]
  exact div_pos hτpos hσpos

/-- In any chart `α`, `volumeRatioFun σ τ hn y` equals the ratio of Riemannian chart volume
densities of `g_τ` and `g_σ`. -/
theorem volumeRatioFun_eq_div_chartVolumeDensity {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (α : M) {y : M} (hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).baseSet) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    volumeRatioFun σ τ hn y =
      (@chartVolumeDensity E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
        ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩ α y) /
      (@chartVolumeDensity E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
        ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩ α y) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) α
  let b0 : Module.Basis (Fin (2 * n)) ℝ E :=
    (Module.finBasis ℝ E).reindex (finCongr hnR)
  let b : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) y) := e.basisAt b0 hy
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  have habs_for (η : SmoothTwoForm 𝓘(ℝ, E) M) (hη : η.IsKahlerForm E) :
      |(η.volumeForm n).1 y b| =
        (@chartVolumeDensity E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
          ⟨hη.toContMDiffRiemannianMetric.toRiemannianMetric⟩ α y) := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      ⟨hη.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ := o.fact_finrank_tangentSpace y
    have hdet : (Matrix.gram ℝ b).det =
        (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) α y).det := by
      rw [Riemannian.Tensor.gram_basisAt_finBasis_reindex, Matrix.det_submatrix_equiv_self]
    rw [volumeForm_eq_riemannianVolumeForm hη hn y, riemannianVolumeForm_apply,
      chartVolumeDensity_def, ← hdet]
    by_cases h : b.orientation = o.orientationAt y
    · rw [(o.orientationAt y).volumeForm_apply_eq_sqrt_det_gram b h,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [(o.orientationAt y).volumeForm_apply_eq_neg_sqrt_det_gram b h,
        abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hpos := volumeRatioFun_pos hσ hτ hn y
  have hdiv_abs : |(τ.volumeForm n).1 y b / (σ.volumeForm n).1 y b| =
      |(τ.volumeForm n).1 y b| / |(σ.volumeForm n).1 y b| := abs_div _ _
  calc volumeRatioFun σ τ hn y
      = |volumeRatioFun σ τ hn y| := (abs_of_pos hpos).symm
    _ = |(τ.volumeForm n).1 y b / (σ.volumeForm n).1 y b| := by
        rw [volumeRatioFun_eq_div_basis hσ hn b]
    _ = |(τ.volumeForm n).1 y b| / |(σ.volumeForm n).1 y b| := hdiv_abs
    _ = _ := by rw [habs_for τ hτ, habs_for σ hσ]

/-- Smoothness of `volumeRatioFun σ τ hn`. -/
theorem contMDiff_volumeRatioFun {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hτ : τ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (volumeRatioFun σ τ hn) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  intro x
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hσ_sm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (@chartVolumeDensity E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
        ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩ x) x := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    exact (contMDiffOn_chartVolumeDensity (n := ∞) (I := 𝓘(ℝ, E)) x).contMDiffAt
      (e.open_baseSet.mem_nhds hx)
  have hτ_sm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (@chartVolumeDensity E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
        ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩ x) x := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
    exact (contMDiffOn_chartVolumeDensity (n := ∞) (I := 𝓘(ℝ, E)) x).contMDiffAt
      (e.open_baseSet.mem_nhds hx)
  have hσ_pos : 0 < @chartVolumeDensity E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩ x x := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    exact chartVolumeDensity_pos (I := 𝓘(ℝ, E)) x hx
  refine (hτ_sm.div₀ hσ_sm hσ_pos.ne').congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact volumeRatioFun_eq_div_chartVolumeDensity hσ hτ hn x hy

/-- The smooth volume ratio `τ^n / σ^n ∈ C^∞(M, ℝ)` of two Kähler forms `σ` and `τ`. -/
def volumeRatio {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨volumeRatioFun σ τ hn, contMDiff_volumeRatioFun hσ hτ hn⟩

/-- The smooth log volume ratio `log(τ^n / σ^n) ∈ C^∞(M, ℝ)` of two Kähler forms `σ` and `τ`. -/
def logVolumeRatio {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ Real.log (volumeRatioFun σ τ hn x), fun x ↦
    (Real.contDiffAt_log.mpr (volumeRatioFun_pos hσ hτ hn x).ne').contMDiffAt.comp x
      (contMDiff_volumeRatioFun hσ hτ hn x)⟩

@[simp]
theorem volumeRatio_apply {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hτ : τ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    volumeRatio hσ hτ hn x = volumeRatioFun σ τ hn x := rfl

@[simp]
theorem logVolumeRatio_apply {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hτ : τ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    logVolumeRatio hσ hτ hn x = Real.log (volumeRatioFun σ τ hn x) := rfl

/-- `τ^n = (volumeRatio hσ hτ hn) • σ^n` as smooth top-degree forms. -/
theorem wedgePow_eq_funSMul_volumeRatio {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hτ : τ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    τ.wedgePow n = SmoothForm.funSMulₗ (volumeRatio hσ hτ hn) (σ.wedgePow n) := by
  ext x v
  have h := congrArg (fun A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ A v)
    (volumeForm_eq_volumeRatioFun_smul hσ (τ := τ) hn x)
  rw [SmoothTwoForm.volumeForm_apply, SmoothTwoForm.volumeForm_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  have hfac : (n.factorial : ℝ)⁻¹ ≠ 0 := by positivity
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    volumeRatio_apply]
  have h' : (n.factorial : ℝ)⁻¹ * (τ.1 x).wedgePow n v =
      (n.factorial : ℝ)⁻¹ * (volumeRatioFun σ τ hn x * (σ.1 x).wedgePow n v) := by
    linarith
  have h'' := mul_left_cancel₀ hfac h'
  simpa only [SmoothForm.wedgePow_apply] using h''

end VolumeRatioAndAgreement

section RicciDifference

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The Levi-Civita connection on `M` associated to a Kähler form `σ`. -/
def leviCivitaOfKahler {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    CovariantDerivative 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  leviCivitaConnection 𝓘(ℝ, E) M

@[instance_reducible]
private def kahlerRiemannianBundle {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩

private theorem kahlerContMDiffRiemannianBundle {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) :
    let _ := kahlerRiemannianBundle hσ
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  let _ := kahlerRiemannianBundle hσ
  Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric

/-- On `M` equipped with the Kähler metric `g_σ`, `ofComplexManifold E M` is a Kähler structure. -/
theorem isKahlerStructure_ofComplexManifold {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerContMDiffRiemannianBundle hσ
  rw [SmoothAlmostComplexStructure.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero]
  have hH : (SmoothAlmostComplexStructure.ofComplexManifold E M).IsRiemannianHermitian := by
    intro x u v
    change hσ.toContMDiffRiemannianMetric.inner x _ _ = hσ.toContMDiffRiemannianMetric.inner x u v
    rw [hσ.toContMDiffRiemannianMetric_inner, hσ.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u
      (SmoothAlmostComplexStructure.ofComplexManifold E M x v)
  have hfund : (SmoothAlmostComplexStructure.ofComplexManifold E M).fundamentalTwoForm = σ := by
    refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
    rw [hH.fundamentalTwoForm_eval₂_eq]
    change hσ.toContMDiffRiemannianMetric.inner x _ v = σ.eval₂ x u v
    rw [hσ.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u v
  refine ⟨hH, ?_, SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold⟩
  rw [hfund]; exact hσ.isClosed

/-- `leviCivitaOfKahler hσ` is smooth of class `C^∞`. -/
theorem contMDiffCovariantDerivative_leviCivitaOfKahler {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerContMDiffRiemannianBundle hσ
  (inferInstance : ContMDiffCovariantDerivative (leviCivitaConnection 𝓘(ℝ, E) M) ∞)

/-- `leviCivitaOfKahler hσ` is torsion-free. -/
theorem torsion_leviCivitaOfKahler {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    (leviCivitaOfKahler hσ).torsion = 0 :=
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerContMDiffRiemannianBundle hσ
  (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)).torsion

/-- `leviCivitaOfKahler hσ` preserves the complex structure `J_M`. -/
theorem leviCivitaOfKahler_apply_J {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {W : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hW : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% W) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    leviCivitaOfKahler hσ
        (fun y ↦ SmoothAlmostComplexStructure.ofComplexManifold E M y (W y)) x v =
      SmoothAlmostComplexStructure.ofComplexManifold E M x (leviCivitaOfKahler hσ W x v) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerContMDiffRiemannianBundle hσ
  have h0 := (isKahlerStructure_ofComplexManifold hσ).leviCivita_hom_eq_zero x v (W x)
  rw [(leviCivitaConnection 𝓘(ℝ, E) M).hom_apply (leviCivitaConnection 𝓘(ℝ, E) M)
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism.contMDiff.mdifferentiableAt
      (x := x) (by simp)) hW v] at h0
  exact sub_eq_zero.mp h0

/-- For two Kähler forms `σ, τ`, the difference tensor `A = ∇^τ - ∇^σ` has trace
`tr_ℝ(z ↦ A(z, v)) = d(logVolumeRatio hσ hτ hn)(v)`. -/
theorem trace_difference_eq_mvfderiv_logVolumeRatio {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
      { toFun := fun z ↦ (leviCivitaOfKahler hτ).difference (leviCivitaOfKahler hσ) x z v
        map_add' := fun a b ↦ by simp
        map_smul' := fun r a ↦ by simp } =
      mvfderiv 𝓘(ℝ, E) (logVolumeRatio hσ hτ hn) x v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let ρσ : M → ℝ := @chartVolumeDensity E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩ x
  let ρτ : M → ℝ := @chartVolumeDensity E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
    ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩ x
  have hρσ_pos : 0 < ρσ x := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    exact chartVolumeDensity_pos (I := 𝓘(ℝ, E)) x hx
  have hρτ_pos : 0 < ρτ x := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    exact chartVolumeDensity_pos (I := 𝓘(ℝ, E)) x hx
  have hρσ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρσ x := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    exact ((contMDiffOn_chartVolumeDensity (n := ∞) (I := 𝓘(ℝ, E)) x).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hρτ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρτ x := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
    exact ((contMDiffOn_chartVolumeDensity (n := ∞) (I := 𝓘(ℝ, E)) x).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hlog_near : (fun y ↦ logVolumeRatio hσ hτ hn y) =ᶠ[𝓝 x]
      fun y ↦ Real.log (ρτ y) - Real.log (ρσ y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    have hσy : 0 < ρσ y := by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
        ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
      exact chartVolumeDensity_pos (I := 𝓘(ℝ, E)) x hy
    have hτy : 0 < ρτ y := by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
        ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
      exact chartVolumeDensity_pos (I := 𝓘(ℝ, E)) x hy
    rw [logVolumeRatio_apply, volumeRatioFun_eq_div_chartVolumeDensity hσ hτ hn x hy,
      Real.log_div hτy.ne' hσy.ne']
  have hd_log (f : M → ℝ) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) (hf0 : 0 < f x) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ Real.log (f y)) x v = (f x)⁻¹ * mvfderiv 𝓘(ℝ, E) f x v := by
    have hcomp := mvfderiv_comp_apply_of_differentiableAt (I := 𝓘(ℝ, E)) (φ := Real.log) (g := f)
      (Real.hasDerivAt_log hf0.ne').differentiableAt hf v
    rw [Function.comp_def, (Real.hasDerivAt_log hf0.ne').hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] at hcomp
    exact hcomp
  have hlogσ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y ↦ Real.log (ρσ y)) x :=
    (Real.differentiableAt_log hρσ_pos.ne').mdifferentiableAt.comp x hρσ_diff
  have hlogτ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y ↦ Real.log (ρτ y)) x :=
    (Real.differentiableAt_log hρτ_pos.ne').mdifferentiableAt.comp x hρτ_diff
  have hd_diff : mvfderiv 𝓘(ℝ, E) (logVolumeRatio hσ hτ hn) x v =
      (ρτ x)⁻¹ * mvfderiv 𝓘(ℝ, E) ρτ x v - (ρσ x)⁻¹ * mvfderiv 𝓘(ℝ, E) ρσ x v := by
    have hsub : (fun y ↦ Real.log (ρτ y) - Real.log (ρσ y)) =
        (fun y ↦ Real.log (ρτ y)) - (fun y ↦ Real.log (ρσ y)) := rfl
    rw [hlog_near.mvfderiv_eq, hsub, mvfderiv_sub hlogτ_diff hlogσ_diff]
    change mvfderiv 𝓘(ℝ, E) (fun y ↦ Real.log (ρτ y)) x v -
        mvfderiv 𝓘(ℝ, E) (fun y ↦ Real.log (ρσ y)) x v = _
    rw [hd_log ρτ hρτ_diff hρτ_pos, hd_log ρσ hρσ_diff hρσ_pos]
  have hd_ρσ : mvfderiv 𝓘(ℝ, E) ρσ x v =
      ρσ x * ∑ k, e.localFrameCoeff 𝓘(ℝ, E) b k x
        (leviCivitaOfKahler hσ (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x k) x v) := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    exact mvfderiv_chartVolumeDensity
      (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)).isMetricCompatible x hx v
  have hd_ρτ : mvfderiv 𝓘(ℝ, E) ρτ x v =
      ρτ x * ∑ k, e.localFrameCoeff 𝓘(ℝ, E) b k x
        (leviCivitaOfKahler hτ (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x k) x v) := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
    exact mvfderiv_chartVolumeDensity
      (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)).isMetricCompatible x hx v
  dsimp only
  rw [hd_diff, hd_ρτ, hd_ρσ, inv_mul_cancel_left₀ hρτ_pos.ne', inv_mul_cancel_left₀ hρσ_pos.ne',
    ← Finset.sum_sub_distrib, TauCeti.Manifold.trace_eq_sum_localFrameCoeff 𝓘(ℝ, E) b hx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hframe : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% (e.localFrame b k)) x :=
    ((e.contMDiffOn_localFrame_baseSet (I := 𝓘(ℝ, E)) 1 b k).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have hdA := (leviCivitaOfKahler hτ).difference_apply (leviCivitaOfKahler hσ) hframe
  change e.localFrameCoeff 𝓘(ℝ, E) b k x
      (((leviCivitaOfKahler hτ).difference (leviCivitaOfKahler hσ) x (e.localFrame b k x)) v) = _
  rw [hdA, sub_apply, map_sub]
  simp only [Riemannian.Tensor.chartLocalFrame_def, e, b]

section Hausdorff

variable [T2Space M]

/-- On any Kähler manifold, `tr_ℝ(z ↦ J(R(u, v) z)) = 2 * ρ(u, v)`. -/
theorem trace_J_comp_curvatureTensor {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
      contMDiffCovariantDerivative_leviCivitaOfKahler hσ
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
      ((J.toEndomorphism x).toLinearMap.comp
        ((leviCivitaOfKahler hσ).curvatureTensor x u v)) =
      2 * hσ.ricciForm.eval₂ x u v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hJ : J.IsKahlerStructure := isKahlerStructure_ofComplexManifold hσ
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  let Jiso : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    { toLinearEquiv :=
        { toFun := fun w ↦ J x w
          map_add' := (J.toEndomorphism x).map_add
          map_smul' := (J.toEndomorphism x).map_smul
          invFun := fun w ↦ -(J x w)
          left_inv := fun w ↦ by simp only [J.apply_apply, _root_.neg_neg]
          right_inv := fun w ↦ by
            change J.toEndomorphism x (-(J.toEndomorphism x w)) = w
            rw [map_neg]; simp only [J.apply_apply, _root_.neg_neg] }
      norm_map' := hJ.isRiemannianHermitian.norm_apply x }
  let bJ := b.map Jiso
  -- Step 1: express the trace via `b`: `tr(J ∘ R(u,v)) = -∑ i, ⟪R(u,v)(b i), J(b i)⟫`.
  have htr : LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
      ((J.toEndomorphism x).toLinearMap.comp (cov.curvatureTensor x u v)) =
      -∑ i, ⟪cov.curvatureTensor x u v (b i), J x (b i)⟫ := by
    rw [LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪b i, J x (cov.curvatureTensor x u v (b i))⟫ = _
    rw [real_inner_comm, hJ.isRiemannianHermitian.inner_apply_left]
  -- Step 2: compute `∑ i, ⟪R(u,v)(b i), J(b i)⟫ = -2 * Ric(J u, v)`.
  have hswap (i) : ⟪cov.curvatureTensor x u v (b i), J x (b i)⟫ =
      -⟪cov.curvatureTensor x (J x (b i)) u (b i), v⟫ -
        ⟪cov.curvatureTensor x u (b i) (J x (b i)), v⟫ := by
    rw [hLC.isMetricCompatible.inner_curvatureTensor_swap_pairs hLC.torsion]
    have h1 : cov.curvatureTensor x (b i) (J x (b i)) u =
        -(cov.curvatureTensor x (J x (b i)) u (b i) +
          cov.curvatureTensor x u (b i) (J x (b i))) :=
      eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using
        cov.curvatureTensor_cyclic_eq_zero hLC.torsion x (b i) (J x (b i)) u)
    rw [h1, inner_neg_left, inner_add_left]; ring
  have hterm1 (i) : -⟪cov.curvatureTensor x (J x (b i)) u (b i), v⟫ =
      ⟪bJ i, cov.curvatureTensor x (bJ i) u (J x v)⟫ := by
    have hbi : b i = -(J x (bJ i)) := by
      change b i = -(J x (J x (b i))); rw [J.apply_apply, _root_.neg_neg]
    rw [show J x (b i) = bJ i from rfl]
    conv_lhs => rw [hbi]
    rw [map_neg, inner_neg_left, _root_.neg_neg, hJ.curvatureTensor_apply_right,
      hJ.isRiemannianHermitian.inner_apply_left,
      hLC.isMetricCompatible.inner_curvatureTensor_eq_neg, _root_.neg_neg]
  have hterm2 (i) : -⟪cov.curvatureTensor x u (b i) (J x (b i)), v⟫ =
      ⟪b i, cov.curvatureTensor x (b i) u (J x v)⟫ := by
    rw [hJ.curvatureTensor_apply_right, hJ.isRiemannianHermitian.inner_apply_left,
      _root_.neg_neg, cov.curvatureTensor_antisymm x u (b i), LinearMap.neg_apply,
      inner_neg_left, hLC.isMetricCompatible.inner_curvatureTensor_eq_neg, _root_.neg_neg]
  have hsum : ∑ i, ⟪cov.curvatureTensor x u v (b i), J x (b i)⟫ =
      -2 * cov.ricciTensor x (J x u) v := by
    simp_rw [hswap, sub_eq_add_neg, Finset.sum_add_distrib, hterm1, hterm2]
    rw [← cov.ricciTensor_eq_sum_inner x bJ u (J x v),
      ← cov.ricciTensor_eq_sum_inner x b u (J x v),
      hJ.ricciTensor_apply_left]
    ring
  rw [hσ.ricciForm_eval₂, hσ.ricciTensor_eq_leviCivitaConnection]
  change LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x)
      ((J.toEndomorphism x).toLinearMap.comp (cov.curvatureTensor x u v)) =
    2 * cov.ricciTensor x (J x u) v
  rw [htr, hsum]; ring

/-- **Coordinate-Free Ricci-Form Difference Formula**: for any two Kähler forms `σ` and `τ` on a
Hausdorff complex manifold `M` of complex dimension `n`,
`ρ_τ - ρ_σ = -i∂∂̄ log(τ^n / σ^n)`. -/
theorem ricciForm_sub_eq_neg_realIDelDelBar_logVolumeRatio {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    hτ.ricciForm - hσ.ricciForm = -realIDelDelBar E (logVolumeRatio hσ hτ hn) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : ContMDiffCovariantDerivative (leviCivitaOfKahler hσ) ∞ :=
    contMDiffCovariantDerivative_leviCivitaOfKahler hσ
  have : ContMDiffCovariantDerivative (leviCivitaOfKahler hτ) ∞ :=
    contMDiffCovariantDerivative_leviCivitaOfKahler hτ
  let _ : ∀ y : M, IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, E) y) := fun y ↦
    instIsNormableSpaceTangentSpace 𝓘(ℝ, E) y
  let cov₁ := leviCivitaOfKahler hσ
  let cov₂ := leviCivitaOfKahler hτ
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let A := cov₂.difference cov₁
  -- Step 1: symmetry and `J`-linearity of `A`.
  have hA_symm (y : M) (a b : TangentSpace 𝓘(ℝ, E) y) : A y a b = A y b a := by
    obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ a
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ b
    have hUd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% U) y :=
      hU.mdifferentiableAt (x := y) (by simp)
    have hVd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% V) y :=
      hV.mdifferentiableAt (x := y) (by simp)
    have h1 := cov₂.difference_apply cov₁ hUd
    have h2 := cov₂.difference_apply cov₁ hVd
    have ht1 := cov₁.torsion_eq_zero_iff.mp (torsion_leviCivitaOfKahler hσ) hUd hVd
    have ht2 := cov₂.torsion_eq_zero_iff.mp (torsion_leviCivitaOfKahler hτ) hUd hVd
    change (A y (U y)) (V y) = (A y (V y)) (U y)
    rw [h1, h2, sub_apply, sub_apply]
    have hcomm : cov₂ V y (U y) - cov₂ U y (V y) = cov₁ V y (U y) - cov₁ U y (V y) :=
      ht2.trans ht1.symm
    calc cov₂ U y (V y) - cov₁ U y (V y)
        = (cov₂ V y (U y) - cov₁ V y (U y)) -
            ((cov₂ V y (U y) - cov₂ U y (V y)) - (cov₁ V y (U y) - cov₁ U y (V y))) := by abel
      _ = cov₂ V y (U y) - cov₁ V y (U y) := by rw [hcomm, sub_self, sub_zero]
  have hA_J_left (y : M) (a b : TangentSpace 𝓘(ℝ, E) y) :
      A y (J y a) b = J y (A y a b) := by
    obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ a
    have hUd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% U) y :=
      hU.mdifferentiableAt (x := y) (by simp)
    have hJU : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% (fun z ↦ J z (U z))) y :=
      (J.toEndomorphism.contMDiff.clm_bundle_apply hU).mdifferentiableAt (by simp)
    have h1 := cov₂.difference_apply cov₁ hJU
    have h2 := cov₂.difference_apply cov₁ hUd
    change (A y (J y (U y))) b = J y ((A y (U y)) b)
    rw [h1, h2, sub_apply, sub_apply,
      leviCivitaOfKahler_apply_J hτ hUd b, leviCivitaOfKahler_apply_J hσ hUd b]
    change J.toEndomorphism y _ - J.toEndomorphism y _ = J.toEndomorphism y _
    rw [map_sub]
  have hA_J_right (y : M) (a b : TangentSpace 𝓘(ℝ, E) y) :
      A y a (J y b) = J y (A y a b) := by
    rw [hA_symm y a (J y b), hA_J_left, hA_symm]
  -- Step 2: for any smooth vector field `Y`, the endomorphism `B_Y(z) = J(A(z, Y))` is smooth.
  have hA_apply_smooth {U V : Π y : M, TangentSpace 𝓘(ℝ, E) y}
      (hU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% U))
      (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% V)) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (fun y ↦ A y (U y) (V y))) := by
    have heq : (T% (fun y ↦ A y (U y) (V y))) = T% (fun y ↦ cov₂ U y (V y) - cov₁ U y (V y)) := by
      funext y
      congr 1
      have h := cov₂.difference_apply cov₁ (hU.mdifferentiableAt (x := y) (by simp))
      change (A y (U y)) (V y) = _
      rw [h, sub_apply]
    rw [heq]
    have hU' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (∞ + 1) (T% U) := hU.of_le (by simp)
    exact (cov₂.contMDiff_apply hV hU').sub_section (cov₁.contMDiff_apply hV hU')
  have hB_smooth {Y : Π y : M, TangentSpace 𝓘(ℝ, E) y}
      (hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% Y)) :
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun z ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z)
          y ((J.toEndomorphism y).comp (ContinuousLinearMap.flip (A y) (Y y)))) := by
    intro x₀
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let b := Module.finBasis ℝ E
    have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    refine (TauCeti.Manifold.contMDiffOn_hom_of_localFrame (e := e) (e' := e) (b := b)
      (f := id) (u := e.baseSet) contMDiffOn_id (fun _ hy ↦ ⟨hy, hy⟩) (fun j ↦ ?_)).contMDiffAt
      (e.open_baseSet.mem_nhds hx₀)
    intro y hy
    obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := 𝓘(ℝ, E)) b hy
    have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (fun z ↦ J z (A z (F j z) (Y z)))) :=
      J.toEndomorphism.contMDiff.clm_bundle_apply (hA_apply_smooth (hF j) hY)
    refine (hsm y).contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hFeq j)] with z hz
      simp only [id_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
      rw [hz]
    · simp only [id_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
      rw [(hFeq j).self_of_nhds]
  -- Step 3: trace of `B_Y` is `-2 * realHalfDC E (logVolumeRatio) (Y)`.
  have htrace_B (y : M) (w : TangentSpace 𝓘(ℝ, E) y) :
      LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) y)
        (((J.toEndomorphism y).comp (ContinuousLinearMap.flip (A y) w)).toLinearMap) =
      -2 * (realHalfDC E (logVolumeRatio hσ hτ hn)).1 y ![w] := by
    have hlin : ((J.toEndomorphism y).comp (ContinuousLinearMap.flip (A y) w)).toLinearMap =
        { toFun := fun z ↦ A y z (J y w)
          map_add' := fun a b ↦ by simp
          map_smul' := fun r a ↦ by simp } := by
      ext z
      change J y (A y z w) = A y z (J y w)
      exact (hA_J_right y z w).symm
    have htr := trace_difference_eq_mvfderiv_logVolumeRatio hσ hτ hn y (J y w)
    dsimp only at htr
    rw [hlin, htr, realHalfDC_apply]
    ring
  -- Step 4: pointwise evaluation of `hτ.ricciForm - hσ.ricciForm` vs `-realIDelDelBar`.
  refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  let B (W : Π y : M, TangentSpace 𝓘(ℝ, E) y) (y : M) :
      TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y :=
    (J.toEndomorphism y).comp (ContinuousLinearMap.flip (A y) (W y))
  have hBX_md : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z) y (B X y)) x :=
    (hB_smooth hX x).mdifferentiableAt (by simp)
  have hBY_md : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z) y (B Y y)) x :=
    (hB_smooth hY x).mdifferentiableAt (by simp)
  -- Express `J ∘ (R^τ(X, Y) - R^σ(X, Y))` as a linear map on `T_x M`.
  let Ldiff : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    (J.toEndomorphism x).toLinearMap.comp (cov₂.curvatureTensor x (X x) (Y x)) -
      (J.toEndomorphism x).toLinearMap.comp (cov₁.curvatureTensor x (X x) (Y x))
  let Lquad : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    ((J.toEndomorphism x).comp (ContinuousLinearMap.flip (A x) (X x))).toLinearMap.comp
        (ContinuousLinearMap.flip (A x) (Y x)).toLinearMap -
      (ContinuousLinearMap.flip (A x) (Y x)).toLinearMap.comp
        ((J.toEndomorphism x).comp (ContinuousLinearMap.flip (A x) (X x))).toLinearMap
  have hLdiff_eq : Ldiff =
      (cov₁.hom cov₁ (B Y) x (X x)).toLinearMap - (cov₁.hom cov₁ (B X) x (Y x)).toLinearMap -
        ((J.toEndomorphism x).comp
          (ContinuousLinearMap.flip (A x) (mlieBracket 𝓘(ℝ, E) X Y x))).toLinearMap + Lquad := by
    ext z
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ z
    have hZ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (∞ + 1) (T% Z) := hZ.of_le (by simp)
    have hcov2_eq : cov₂.curvatureOperator X Y Z x =
        (cov₁.addOneForm A).curvatureOperator X Y Z x := by
      have h_eq (W : Π y : M, TangentSpace 𝓘(ℝ, E) y)
          (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% W)) :
          (fun y ↦ cov₂ W y) = fun y ↦ (cov₁.addOneForm A) W y := by
        funext y
        have h := cov₂.difference_apply cov₁ (hW.mdifferentiableAt (x := y) (by simp))
        change cov₂ W y = cov₁ W y + A y (W y)
        rw [h]; abel
      have hXZ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (fun y ↦ cov₂ Z y (X y))) :=
        cov₂.contMDiff_apply hX hZ'
      have hYZ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (fun y ↦ cov₂ Z y (Y y))) :=
        cov₂.contMDiff_apply hY hZ'
      rw [curvatureOperator_apply, curvatureOperator_apply]
      have h1 : (fun y ↦ cov₂ Z y (Y y)) = fun y ↦ (cov₁.addOneForm A) Z y (Y y) :=
        funext fun y ↦ congrArg (fun L ↦ L (Y y)) (congrFun (h_eq Z hZ) y)
      have h2 : (fun y ↦ cov₂ Z y (X y)) = fun y ↦ (cov₁.addOneForm A) Z y (X y) :=
        funext fun y ↦ congrArg (fun L ↦ L (X y)) (congrFun (h_eq Z hZ) y)
      rw [← h1, ← h2]
      rw [congrFun (h_eq _ hYZ) x, congrFun (h_eq _ hXZ) x, congrFun (h_eq Z hZ) x]
    have hadd := cov₁.curvatureOperator_addOneForm_of_torsion_eq_zero
      (torsion_leviCivitaOfKahler hσ) A
      (hX.mdifferentiableAt (x := x) (by simp))
      (hY.mdifferentiableAt (x := x) (by simp))
      ((cov₁.contMDiff_apply hX hZ').mdifferentiableAt (x := x) (by simp))
      ((cov₁.contMDiff_apply hY hZ').mdifferentiableAt (x := x) (by simp))
      ((hA_apply_smooth hZ hX).mdifferentiableAt (x := x) (by simp))
      ((hA_apply_smooth hZ hY).mdifferentiableAt (x := x) (by simp))
    have hbr := cov₁.torsion_eq_zero_iff.mp (torsion_leviCivitaOfKahler hσ)
      (hX.mdifferentiableAt (x := x) (by simp)) (hY.mdifferentiableAt (x := x) (by simp))
    have hhomY := cov₁.hom_apply cov₁ hBY_md (hZ.mdifferentiableAt (x := x) (by simp)) (X x)
    have hhomX := cov₁.hom_apply cov₁ hBX_md (hZ.mdifferentiableAt (x := x) (by simp)) (Y x)
    simp only [Ldiff, Lquad, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    rw [cov₂.curvatureTensor_apply x hX hY hZ, cov₁.curvatureTensor_apply x hX hY hZ,
      hcov2_eq, hadd, hhomY, hhomX]
    have hJY : cov₁ (fun y ↦ B Y y (Z y)) x (X x) =
        J x (cov₁ (fun y ↦ A y (Z y) (Y y)) x (X x)) := by
      simpa only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using
        leviCivitaOfKahler_apply_J hσ ((hA_apply_smooth hZ hY).mdifferentiableAt (by simp)) (X x)
    have hJX : cov₁ (fun y ↦ B X y (Z y)) x (Y x) =
        J x (cov₁ (fun y ↦ A y (Z y) (X y)) x (Y x)) := by
      simpa only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using
        leviCivitaOfKahler_apply_J hσ ((hA_apply_smooth hZ hX).mdifferentiableAt (by simp)) (Y x)
    rw [hJY, hJX, ← hbr]
    change J.toEndomorphism x _ - J.toEndomorphism x _ = _
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      map_add, map_sub, hA_J_left]
    abel
  -- Step 5: take trace of `hLdiff_eq`.
  have htr_quad : LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) Lquad = 0 := by
    let P : Module.End ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      ((J.toEndomorphism x).comp (ContinuousLinearMap.flip (A x) (X x))).toLinearMap
    let Q : Module.End ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      (ContinuousLinearMap.flip (A x) (Y x)).toLinearMap
    change LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) (P * Q - Q * P) = 0
    rw [map_sub, LinearMap.trace_mul_comm, sub_self]
  have htr_lhs : LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) Ldiff =
      2 * (hτ.ricciForm.eval₂ x (X x) (Y x) - hσ.ricciForm.eval₂ x (X x) (Y x)) := by
    have hτtr := trace_J_comp_curvatureTensor hτ x (X x) (Y x)
    have hσtr := trace_J_comp_curvatureTensor hσ x (X x) (Y x)
    dsimp only at hτtr hσtr
    dsimp only [Ldiff]
    rw [map_sub, hτtr, hσtr]
    ring
  have htr_rhs : LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) x) Ldiff =
      -2 * (realIDelDelBar E (logVolumeRatio hσ hτ hn)).eval₂ x (X x) (Y x) := by
    rw [hLdiff_eq, map_add, map_sub, map_sub, htr_quad, add_zero,
      ← cov₁.mvfderiv_trace_eq_trace_hom hBY_md (X x),
      ← cov₁.mvfderiv_trace_eq_trace_hom hBX_md (Y x)]
    have hfunY : (fun y ↦ LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) y) (B Y y).toLinearMap) =
        fun y ↦ (-2 : ℝ) * (realHalfDC E (logVolumeRatio hσ hτ hn)).1 y ![Y y] :=
      funext fun y ↦ htrace_B y (Y y)
    have hfunX : (fun y ↦ LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) y) (B X y).toLinearMap) =
        fun y ↦ (-2 : ℝ) * (realHalfDC E (logVolumeRatio hσ hτ hn)).1 y ![X y] :=
      funext fun y ↦ htrace_B y (X y)
    rw [hfunY, hfunX, htrace_B x (mlieBracket 𝓘(ℝ, E) X Y x)]
    rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar,
      SmoothForm.mextDeriv_apply_one (φ := realHalfDC E (logVolumeRatio hσ hτ hn))
        (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))]
    have hsmulY : mvfderiv 𝓘(ℝ, E)
        (fun y ↦ (-2 : ℝ) * (realHalfDC E (logVolumeRatio hσ hτ hn)).1 y ![Y y]) x (X x) =
        (-2 : ℝ) * mvfderiv 𝓘(ℝ, E)
          (fun y ↦ (realHalfDC E (logVolumeRatio hσ hτ hn)).1 y ![Y y]) x (X x) := by
      have hmul : (fun y ↦ (-2 : ℝ) * (realHalfDC E (logVolumeRatio hσ hτ hn)).1 y ![Y y]) =
          (-2 : ℝ) • fun y ↦ (realHalfDC E (logVolumeRatio hσ hτ hn)).1 y ![Y y] := rfl
      rw [hmul, mvfderiv_const_smul_field]
      rfl
    have hsmulX : mvfderiv 𝓘(ℝ, E)
        (fun y ↦ (-2 : ℝ) * (realHalfDC E (logVolumeRatio hσ hτ hn)).1 y ![X y]) x (Y x) =
        (-2 : ℝ) * mvfderiv 𝓘(ℝ, E)
          (fun y ↦ (realHalfDC E (logVolumeRatio hσ hτ hn)).1 y ![X y]) x (Y x) := by
      have hmul : (fun y ↦ (-2 : ℝ) * (realHalfDC E (logVolumeRatio hσ hτ hn)).1 y ![X y]) =
          (-2 : ℝ) • fun y ↦ (realHalfDC E (logVolumeRatio hσ hτ hn)).1 y ![X y] := rfl
      rw [hmul, mvfderiv_const_smul_field]
      rfl
    rw [hsmulY, hsmulX]; ring
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
  change (hτ.ricciForm.1 x - hσ.ricciForm.1 x) ![X x, Y x] =
    (-(realIDelDelBar E (logVolumeRatio hσ hτ hn)).1 x) ![X x, Y x]
  rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply,
    ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
    ← SmoothBundleForm.eval₂_apply]
  linarith [htr_lhs, htr_rhs]

/-- **Two Kähler–Einstein(1) forms differ by a global smooth Monge–Ampère potential**:
if `hσ.IsKahlerEinstein 1` and `hτ.IsKahlerEinstein 1`, then `φ := -logVolumeRatio hσ hτ hn`
satisfies `τ = σ.perturbedForm φ` and `τ^n = exp(-φ) • σ^n`. -/
theorem exists_potential_mongeAmpere_of_isKahlerEinstein_one {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hKEσ : PaperLib.Geometry.Complex.IsKahlerEinstein hσ 1)
    (hKEτ : PaperLib.Geometry.Complex.IsKahlerEinstein hτ 1) :
    let φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := -logVolumeRatio hσ hτ hn
    τ = σ.perturbedForm φ ∧
      φ ∈ σ.kahlerPotentials ∧
      (σ.perturbedForm φ).wedgePow n =
        SmoothForm.funSMulₗ
          ⟨fun x ↦ Real.exp (-φ x), Real.contDiff_exp.contMDiff.comp (-φ).contMDiff⟩
          (σ.wedgePow n) := by
  intro φ
  have hdiff := ricciForm_sub_eq_neg_realIDelDelBar_logVolumeRatio hσ hτ hn
  have hKEσ' : hσ.ricciForm = (1 : ℝ) • σ :=
    (PaperLib.Geometry.Complex.isKahlerEinstein_iff hσ 1).mp hKEσ
  have hKEτ' : hτ.ricciForm = (1 : ℝ) • τ :=
    (PaperLib.Geometry.Complex.isKahlerEinstein_iff hτ 1).mp hKEτ
  rw [hKEσ', hKEτ', one_smul, one_smul] at hdiff
  have hτ_eq : τ = σ.perturbedForm φ := by
    rw [SmoothTwoForm.perturbedForm_def, show realIDelDelBar E φ =
      -realIDelDelBar E (logVolumeRatio hσ hτ hn) from map_neg _ _]
    rw [← hdiff]; abel
  refine ⟨hτ_eq, ?_, ?_⟩
  · rw [SmoothTwoForm.mem_kahlerPotentials_iff, ← hτ_eq]; exact hτ.tames
  · rw [← hτ_eq, wedgePow_eq_funSMul_volumeRatio hσ hτ hn]
    refine congrArg (fun f ↦ SmoothForm.funSMulₗ f (σ.wedgePow n)) ?_
    ext x
    change volumeRatioFun σ τ hn x = Real.exp (-(-Real.log (volumeRatioFun σ τ hn x)))
    rw [neg_neg, Real.exp_log (volumeRatioFun_pos hσ hτ hn x)]

/-- **Continuity-path Ricci curvature formula**: if `IsKahlerEinstein hσ 1` and
`φ ∈ σ.kahlerPotentials` satisfies `(σ_φ)^n = exp(-t φ) • σ^n`, then
`ρ_{σ_φ} = t • σ_φ + (1 - t) • σ`. -/
theorem ricciForm_of_continuity_mongeAmpere {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hKE : PaperLib.Geometry.Complex.IsKahlerEinstein hσ 1)
    {t : ℝ} {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (hMA : ∀ x, volumeRatioFun σ (σ.perturbedForm φ) hn x = Real.exp (-t * φ x)) :
    ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).ricciForm =
      t • σ.perturbedForm φ + (1 - t) • σ := by
  let hτ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  have hlog : logVolumeRatio hσ hτ hn = (-t) • φ := by
    ext x
    rw [logVolumeRatio_apply, hMA x, Real.log_exp]
    simp [smul_eq_mul]
  have hdiff := ricciForm_sub_eq_neg_realIDelDelBar_logVolumeRatio hσ hτ hn
  have hKE' : hσ.ricciForm = (1 : ℝ) • σ :=
    (PaperLib.Geometry.Complex.isKahlerEinstein_iff hσ 1).mp hKE
  rw [hKE', one_smul, hlog, map_smul, neg_smul, neg_neg] at hdiff
  have hsub : hτ.ricciForm = σ + t • realIDelDelBar E φ := eq_add_of_sub_eq' hdiff
  rw [hsub, SmoothTwoForm.perturbedForm_def, smul_add]
  module

end Hausdorff

end RicciDifference

end BandoMabuchi
end TauCeti

end

