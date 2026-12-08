module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.DC
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.Volume

import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

/-!
# Kähler Forms, Smooth Potentials, and Monge–Ampère Volume

Kähler forms, smooth $d d^c$-potentials, and Monge–Ampère volume theory on complex manifolds
modelled without boundary on a complex normed space `E`: bidegree-`(1,1)` characterization of
`J`-invariant real `2`-forms, Kähler cone and biholomorphic pullback properties, bundled real
half-$d^c$ and $i\partial\bar{\partial}$ operators with complexification bridge, exactness and
convexity of smooth Kähler potentials, exactness of wedge-power differences, Stokes Monge–Ampère
volume invariance, symplectic/complex orientation agreement, strict volume positivity, unique
zero-mean potential normalization, and `[Nontrivial]` witnesses on `ℂ`.

## Main declarations

- `TauCeti.SmoothForm.ofFunctionₗ`, `TauCeti.SmoothTwoForm.invariant_iff_isOfType_one_one`,
  `TauCeti.SmoothTwoForm.IsKahlerForm`, `TauCeti.SmoothTwoForm.isKahlerForm_iff`,
  `TauCeti.SmoothTwoForm.IsKahler.smul_of_pos`,
  `TauCeti.SmoothTwoForm.IsKahler.convex_combination`,
  `TauCeti.SmoothTwoForm.IsKahler.mpullback_of_isLocalDiffeomorph`,
  `Diffeomorph.isKahler_mpullback_iff`.
- `TauCeti.realHalfDC`, `TauCeti.realIDelDelBar`, `TauCeti.mapCoeff_ofReal_realIDelDelBar`,
  `TauCeti.SmoothTwoForm.perturbedForm`, `TauCeti.SmoothTwoForm.kahlerPotentials`,
  `TauCeti.SmoothTwoForm.deRhamCohomology_mk_perturbedForm`,
  `TauCeti.SmoothTwoForm.IsKahler.isKahler_perturbedForm_iff`,
  `TauCeti.SmoothTwoForm.convex_kahlerPotentials`.
- `TauCeti.SmoothForm.wedgePow_sub_mem_exactForms`,
  `TauCeti.integralTopForm_perturbedForm_wedgePow_eq`,
  `TauCeti.integralTopForm_perturbedForm_volumeForm_eq`,
  `TauCeti.SmoothTwoForm.Tames.volumeOrientation_eq_complexManifoldOrientation`,
  `TauCeti.SmoothTwoForm.IsKahler.mongeAmpereVolume_pos`,
  `TauCeti.SmoothTwoForm.zeroMeanPotentialShift`,
  `TauCeti.SmoothTwoForm.IsKahler.existsUnique_add_const_integral_eq_zero`,
  `TauCeti.complexPlaneKahlerForm`, `TauCeti.isKahler_complexPlaneKahlerForm`,
  `TauCeti.not_isKahler_neg_complexPlaneKahlerForm`, `TauCeti.complexPlaneNegNormSq`,
  `TauCeti.complexPlaneNegNormSq_notMem_kahlerPotentials`.
-/

public section
noncomputable section
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

namespace TauCeti
namespace SmoothForm

section OfFunctionLinear

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bundled real-linear map sending `f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯` to its smooth `0`-form. -/
def ofFunctionₗ : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ →ₗ[ℝ] SmoothForm I M F 0 where
  toFun := ofFunction
  map_add' _ _ := by ext x v; simp
  map_smul' _ _ := by ext x v; simp

/-- Definitional equality for `SmoothForm.ofFunctionₗ`. -/
theorem ofFunctionₗ_def (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) : ofFunctionₗ f = ofFunction f := (rfl)

/-- Evaluation of `SmoothForm.ofFunctionₗ` on a smooth function. -/
@[simp, grind =]
theorem ofFunctionₗ_apply (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) : ofFunctionₗ f = ofFunction f := (rfl)

end OfFunctionLinear
end SmoothForm

namespace SmoothTwoForm
section AlmostComplexAlgebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ σ₁ σ₂ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- A smooth real `2`-form `σ` is `J`-invariant iff its complexification has bidegree `(1, 1)`. -/
theorem invariant_iff_isOfType_one_one (σ : SmoothTwoForm I M)
    (J : SmoothAlmostComplexStructure I M) :
    σ.Invariant J ↔ (SmoothForm.mapCoeff Complex.ofRealCLM σ).IsOfType J 1 1 := by
  rw [invariant_iff, SmoothForm.isOfType_iff_forall]
  simp only [Nat.reduceAdd, true_and, ContinuousAlternatingMap.isOfType_iff, Nat.cast_one,
    sub_self, zero_mul, zero_smul, SmoothForm.coe_mapCoeff]
  refine ⟨fun h x ↦ ?_, fun h x v w ↦ ?_⟩
  · ext v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_two,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, RoughForm.mapCoeff_apply,
      RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]
    have h1 : σ.eval₂ x (J x (J x (v 0))) (J x (v 1)) = σ.eval₂ x (J x (v 0)) (v 1) :=
      h x (J x (v 0)) (v 1)
    rw [J.apply_apply, SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_apply,
      SmoothBundleForm.eval₂_apply, neg_eq_iff_eq_neg] at h1
    change ((σ.1 x ![J x (v 0), v 1] : ℝ) : ℂ) + ((σ.1 x ![v 0, J x (v 1)] : ℝ) : ℂ) = 0
    rw [h1]; push_cast; ring
  · have hx := congrArg (fun A : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ ↦ A ![v, J x w]) (h x)
    simp only [ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_two,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, RoughForm.mapCoeff_apply,
      Complex.ofRealCLM_apply] at hx
    have hJw : J.toEndomorphism x (J x w) = -w := J.apply_apply x w
    have hJv : J.toEndomorphism x v = J x v := rfl
    have hneg : σ.1 x ![v, -w] = -σ.1 x ![v, w] := by
      simpa only [SmoothBundleForm.eval₂_apply] using SmoothBundleForm.eval₂_neg_right σ x v w
    rw [hJv, hJw, hneg] at hx
    have hxR : σ.1 x ![J x v, J x w] + -σ.1 x ![v, w] = 0 := by exact_mod_cast hx
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]; linarith

/-- The sum of two `J`-invariant smooth two-forms is `J`-invariant. -/
theorem Invariant.add (h₁ : σ₁.Invariant J) (h₂ : σ₂.Invariant J) : (σ₁ + σ₂).Invariant J :=
  invariant_iff.mpr fun x v w ↦ by
    rw [SmoothBundleForm.eval₂_add, SmoothBundleForm.eval₂_add, invariant_iff.mp h₁ x v w,
      invariant_iff.mp h₂ x v w]

/-- The negation of a `J`-invariant smooth two-form is `J`-invariant. -/
theorem Invariant.neg (h : σ.Invariant J) : (-σ).Invariant J :=
  invariant_iff.mpr fun x v w ↦ by
    rw [SmoothBundleForm.eval₂_neg, SmoothBundleForm.eval₂_neg, invariant_iff.mp h x v w]

/-- Real scalar multiples of a `J`-invariant smooth two-form are `J`-invariant. -/
theorem Invariant.smul (c : ℝ) (h : σ.Invariant J) : (c • σ).Invariant J :=
  invariant_iff.mpr fun x v w ↦ by
    rw [SmoothForm.eval₂_smul, SmoothForm.eval₂_smul, invariant_iff.mp h x v w]

/-- The sum of two smooth two-forms taming `J` tames `J`. -/
theorem Tames.add (h₁ : σ₁.Tames J) (h₂ : σ₂.Tames J) : (σ₁ + σ₂).Tames J :=
  tames_iff.mpr fun x v hv ↦ by
    rw [SmoothBundleForm.eval₂_add]; exact add_pos (tames_iff.mp h₁ x v hv) (tames_iff.mp h₂ x v hv)

/-- Positive scalar multiples of a smooth two-form taming `J` tame `J`. -/
theorem Tames.smul_of_pos {c : ℝ} (hc : 0 < c) (h : σ.Tames J) : (c • σ).Tames J :=
  tames_iff.mpr fun x v hv ↦ by
    rw [SmoothForm.eval₂_smul, smul_eq_mul]; exact mul_pos hc (tames_iff.mp h x v hv)

/-- Convex combinations of smooth two-forms taming `J` tame `J`. -/
theorem Tames.convex_combination {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (h₁ : σ₁.Tames J) (h₂ : σ₂.Tames J) : (s • σ₁ + t • σ₂).Tames J := by
  rw [tames_iff] at h₁ h₂ ⊢
  intro x v hv
  rw [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, SmoothForm.eval₂_smul, smul_eq_mul,
    smul_eq_mul]
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [zero_add] at hst; subst hst; simpa using h₂ x v hv
  · exact add_pos_of_pos_of_nonneg (mul_pos hs_pos (h₁ x v hv)) (mul_nonneg ht (h₂ x v hv).le)

/-- The sum of two `J`-compatible smooth two-forms is `J`-compatible. -/
theorem Compatible.add (h₁ : σ₁.Compatible J) (h₂ : σ₂.Compatible J) :
    (σ₁ + σ₂).Compatible J := ⟨h₁.invariant.add h₂.invariant, h₁.tames.add h₂.tames⟩

/-- Positive scalar multiples of a `J`-compatible smooth two-form are `J`-compatible. -/
theorem Compatible.smul_of_pos {c : ℝ} (hc : 0 < c) (h : σ.Compatible J) :
    (c • σ).Compatible J := ⟨h.invariant.smul c, h.tames.smul_of_pos hc⟩

/-- Convex combinations of `J`-compatible smooth two-forms are `J`-compatible. -/
theorem Compatible.convex_combination {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (h₁ : σ₁.Compatible J) (h₂ : σ₂.Compatible J) : (s • σ₁ + t • σ₂).Compatible J :=
  ⟨(h₁.invariant.smul s).add (h₂.invariant.smul t), h₁.tames.convex_combination hs ht hst h₂.tames⟩

end AlmostComplexAlgebra

section KahlerForm

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A smooth real `2`-form `σ` on a finite-dimensional complex manifold `M` modelled on `𝓘(ℂ, E)`
is a **Kähler form** when `σ` satisfies `TauCeti.SmoothTwoForm.IsKahler` with respect to
`SmoothAlmostComplexStructure.ofComplexManifold E M`. -/
abbrev IsKahlerForm (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  σ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M)

variable {E} {σ σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Definitional characterization of `SmoothTwoForm.IsKahlerForm`. -/
theorem isKahlerForm_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsKahlerForm E ↔ σ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M) := Iff.rfl

/-- Unfolding characterization of `SmoothTwoForm.IsKahlerForm`. -/
@[simp, grind =] theorem isKahlerForm_iff :
    σ.IsKahlerForm E ↔
      σ.IsClosed ∧ σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
  isKahler_ofComplexManifold_iff

/-- Every Kähler form on `M` is invariant under `ofComplexManifold E M`. -/
theorem IsKahler.invariant (hσ : σ.IsKahlerForm E) :
    σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) := hσ.compatible.invariant

/-- Every Kähler form on `M` tames `ofComplexManifold E M`. -/
theorem IsKahler.tames (hσ : σ.IsKahlerForm E) :
    σ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M) := hσ.compatible.tames

/-- The sum of two Kähler forms on `M` is a Kähler form. -/
theorem IsKahler.add (h₁ : σ₁.IsKahlerForm E) (h₂ : σ₂.IsKahlerForm E) :
    (σ₁ + σ₂).IsKahlerForm E :=
  isKahlerForm_iff.mpr ⟨h₁.isClosed.add h₂.isClosed, h₁.compatible.add h₂.compatible⟩

/-- Positive scalar multiples of a Kähler form are Kähler forms. -/
theorem IsKahler.smul_of_pos {c : ℝ} (hc : 0 < c) (hσ : σ.IsKahlerForm E) :
    (c • σ).IsKahlerForm E :=
  isKahlerForm_iff.mpr ⟨hσ.isClosed.smul c, hσ.compatible.smul_of_pos hc⟩

/-- Scaling by a positive real number preserves and reflects the Kähler condition. -/
theorem isKahler_smul_iff_of_pos {c : ℝ} (hc : 0 < c) :
    (c • σ).IsKahlerForm E ↔ σ.IsKahlerForm E :=
  ⟨fun h ↦ by simpa only [inv_smul_smul₀ hc.ne'] using h.smul_of_pos (inv_pos.mpr hc),
    fun h ↦ h.smul_of_pos hc⟩

/-- Convex combinations of Kähler forms on `M` are Kähler forms. -/
theorem IsKahler.convex_combination {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (h₁ : σ₁.IsKahlerForm E) (h₂ : σ₂.IsKahlerForm E) : (s • σ₁ + t • σ₂).IsKahlerForm E :=
  isKahlerForm_iff.mpr ⟨(h₁.isClosed.smul s).add (h₂.isClosed.smul t),
    h₁.compatible.convex_combination hs ht hst h₂.compatible⟩

section Pullback

variable {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {τ : SmoothTwoForm 𝓘(ℝ, E') N}

/-- Pullback along a smooth local biholomorphism preserves Kähler forms. -/
theorem IsKahler.mpullback_of_isLocalDiffeomorph {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (hτ : τ.IsKahlerForm E') :
    SmoothTwoForm.IsKahlerForm E
      (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff τ) := by
  have hfR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.contMDiff.mdifferentiable (by simp))
  refine isKahlerForm_iff.mpr ⟨hτ.isClosed.mpullback f hfR.contMDiff, ⟨?_, ?_⟩⟩
  · rw [invariant_iff]; intro x v w
    have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, hcomm v, hcomm w]
    exact invariant_iff.mp hτ.invariant (f x) _ _
  · rw [tames_iff]; intro x v hv
    have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v
    have hinj := (hfR.isInvertible_mfderiv (by simp) x).injective
    rw [SmoothForm.eval₂_mpullback, hcomm]
    exact tames_iff.mp hτ.tames (f x) _ fun h0 ↦ hv ((injective_iff_map_eq_zero _).mp hinj v h0)

/-- Along a surjective smooth local biholomorphism, pullback preserves and reflects Kähler forms. -/
theorem _root_.IsLocalDiffeomorph.isKahler_mpullback_iff {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) (hsurj : Function.Surjective f) :
    SmoothTwoForm.IsKahlerForm E (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff τ) ↔
      τ.IsKahlerForm E' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mpullback_of_isLocalDiffeomorph hf⟩
  have hfR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.contMDiff.mdifferentiable (by simp))
  refine isKahlerForm_iff.mpr ⟨(hfR.isClosed_mpullback_iff hsurj).mp h.isClosed, ⟨?_, ?_⟩⟩
  · rw [invariant_iff]; intro y v w
    obtain ⟨x, rfl⟩ := hsurj y
    have hinv := hfR.isInvertible_mfderiv (by simp) x
    obtain ⟨v₀, rfl⟩ := hinv.surjective v; obtain ⟨w₀, rfl⟩ := hinv.surjective w
    have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute
    rw [← hcomm v₀, ← hcomm w₀, ← SmoothForm.eval₂_mpullback f hfR.contMDiff,
      ← SmoothForm.eval₂_mpullback f hfR.contMDiff]
    exact invariant_iff.mp h.invariant x v₀ w₀
  · rw [tames_iff]; intro y v hv
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨v₀, rfl⟩ := (hfR.isInvertible_mfderiv (by simp) x).surjective v
    have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v₀
    rw [← hcomm, ← SmoothForm.eval₂_mpullback f hfR.contMDiff]
    exact tames_iff.mp h.tames x v₀ fun h0 ↦ hv (by simp [h0])

/-- Pullback along a biholomorphism `Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N` preserves Kähler forms. -/
theorem IsKahler.mpullback_diffeomorph (Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) (hτ : τ.IsKahlerForm E') :
    SmoothTwoForm.IsKahlerForm E
      (SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff τ) :=
  hτ.mpullback_of_isLocalDiffeomorph Φ.isLocalDiffeomorph

/-- Pullback along a biholomorphism `Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N` preserves and reflects the
Kähler condition. -/
theorem _root_.Diffeomorph.isKahler_mpullback_iff (Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) :
    SmoothTwoForm.IsKahlerForm E
      (SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff τ) ↔
      τ.IsKahlerForm E' :=
  Φ.isLocalDiffeomorph.isKahler_mpullback_iff Φ.surjective

end Pullback
end KahlerForm
end SmoothTwoForm

section RealDDBar

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

/-- The **real half-$d^c$ primitive** operator `φ ↦ (1/2) Re (d^c (ι_ℂ φ₀))` sending a smooth real
function `φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` to a smooth real `1`-form, bundled as an `ℝ`-linear
map. -/
def realHalfDC : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ 1 :=
  (2⁻¹ : ℝ) •
    ((SmoothForm.mapCoeff Complex.reCLM).comp
      (((ofComplexManifold E M).dC.restrictScalars ℝ).comp
        ((SmoothForm.mapCoeff Complex.ofRealCLM).comp SmoothForm.ofFunctionₗ)))

/-- The **real $i\partial\bar{\partial}$-operator** `φ ↦ d (realHalfDC E φ)` sending a smooth real
function `φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` to a smooth real `2`-form, bundled as an `ℝ`-linear
map. -/
def realIDelDelBar : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] SmoothTwoForm 𝓘(ℝ, E) M :=
  (mextDerivₗ 𝓘(ℝ, E) 1).comp (realHalfDC E)

variable {E}

/-- Definitional formula for `TauCeti.realHalfDC`. -/
theorem realHalfDC_def (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realHalfDC E φ = (2⁻¹ : ℝ) • SmoothForm.mapCoeff Complex.reCLM ((ofComplexManifold E M).dC
      (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ))) := by rw [realHalfDC]; rfl

/-- Definitional formula for `TauCeti.realIDelDelBar`. -/
theorem realIDelDelBar_def (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realIDelDelBar E φ = mextDerivₗ 𝓘(ℝ, E) 1 (realHalfDC E φ) := (rfl)

/-- Underlying rough form of `realIDelDelBar E φ` equals `mextDeriv (realHalfDC E φ).1`. -/
@[simp] theorem coe_realIDelDelBar (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (realIDelDelBar E φ).1 = mextDeriv (realHalfDC E φ).1 := by
  rw [realIDelDelBar_def, mextDerivₗ_apply]

/-- Pointwise evaluation of `realHalfDC`: `(realHalfDC E φ)_x(v) = -(1/2) dφ_x(J_M v)`. -/
@[simp, grind =]
theorem realHalfDC_apply (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (realHalfDC E φ).1 x ![v] =
      -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ x (ofComplexManifold E M x v) := by
  let f : SmoothForm 𝓘(ℝ, E) M ℂ 0 :=
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ)
  have hf_val : (fun y ↦ f.1 y 0) = Complex.ofRealCLM ∘ φ := by funext y; simp [f]
  have hd (w : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ f.1 y 0) x w = (mvfderiv 𝓘(ℝ, E) φ x w : ℂ) := by
    rw [hf_val]
    exact Complex.ofRealCLM.mvfderiv_comp_apply (φ.contMDiff.mdifferentiableAt (by simp)) w
  rw [realHalfDC_def, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  change (2⁻¹ : ℝ) • Complex.reCLM (((ofComplexManifold E M).dC f).1 x ![v]) = _
  rw [dC_apply]
  simp only [SmoothForm.smul_toRoughForm, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply]
  rw [delBar_apply_apply, del_apply_apply, hd, hd]
  have hcalc : Complex.I • ((2 : ℂ)⁻¹ • ((mvfderiv 𝓘(ℝ, E) φ x v : ℂ) +
      Complex.I • (mvfderiv 𝓘(ℝ, E) φ x (ofComplexManifold E M x v) : ℂ)) -
    (2 : ℂ)⁻¹ • ((mvfderiv 𝓘(ℝ, E) φ x v : ℂ) -
      Complex.I • (mvfderiv 𝓘(ℝ, E) φ x (ofComplexManifold E M x v) : ℂ))) =
    -((mvfderiv 𝓘(ℝ, E) φ x (ofComplexManifold E M x v) : ℝ) : ℂ) := by
    simp only [smul_eq_mul]; ring_nf; simp [Complex.I_sq]
  rw [hcalc, Complex.reCLM_apply, Complex.neg_re, Complex.ofReal_re, smul_eq_mul]; ring

/-- Because `d^c` commutes with conjugation, `ι_ℂ (realHalfDC E φ) = (1/2) d^c (ι_ℂ φ₀)`. -/
theorem mapCoeff_ofReal_realHalfDC (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mapCoeff Complex.ofRealCLM (realHalfDC E φ) =
      (2⁻¹ : ℝ) • (ofComplexManifold E M).dC
        (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ)) := by
  let f : SmoothForm 𝓘(ℝ, E) M ℂ 0 :=
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ)
  have hf_conj : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) f = f := by ext x v; simp [f]
  have hdC_conj : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      ((ofComplexManifold E M).dC f) = (ofComplexManifold E M).dC f := by
    rw [mapCoeff_conj_dC, hf_conj]
  rw [realHalfDC_def, map_smul]; congr 1; ext x v
  have hpt := congrArg (fun α : SmoothForm 𝓘(ℝ, E) M ℂ 1 ↦ α.1 x v) hdC_conj
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply] at hpt ⊢
  exact Complex.conj_eq_iff_re.mp hpt

/-- Complexification of `realIDelDelBar E φ` as `(1/2) d d^c (ι_ℂ φ₀)`. -/
theorem mapCoeff_ofReal_realIDelDelBar_eq_half_d_dC (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mapCoeff Complex.ofRealCLM (realIDelDelBar E φ) =
      (2⁻¹ : ℝ) • mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E M).dC
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ))) := by
  rw [realIDelDelBar_def, ← SmoothForm.mextDerivₗ_mapCoeff, mapCoeff_ofReal_realHalfDC,
    SmoothForm.mextDerivₗ_smul]

/-- **Complexification bridge**: `ι_ℂ (realIDelDelBar E φ) = i ∂ ∂bar (ι_ℂ φ₀)`. -/
theorem mapCoeff_ofReal_realIDelDelBar (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mapCoeff Complex.ofRealCLM (realIDelDelBar E φ) =
      Complex.I • (ofComplexManifold E M).del
        ((ofComplexManifold E M).delBar
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction φ))) := by
  rw [mapCoeff_ofReal_realIDelDelBar_eq_half_d_dC, mextDerivₗ_dC_ofComplexManifold, ← smul_assoc]
  congr 1; rw [Complex.real_smul]; push_cast; ring

/-- For every smooth real function `φ`, `realIDelDelBar E φ` is an exact smooth `2`-form. -/
theorem realIDelDelBar_mem_exactForms (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realIDelDelBar E φ ∈ exactForms 𝓘(ℝ, E) M 2 := by
  rw [exactForms_succ, LinearMap.mem_range]; exact ⟨realHalfDC E φ, rfl⟩

/-- For every smooth real function `φ`, `realIDelDelBar E φ` is `d`-closed. -/
theorem isClosed_realIDelDelBar (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (realIDelDelBar E φ).IsClosed := SmoothForm.isClosed_mextDerivₗ (realHalfDC E φ)

/-- For every smooth real function `φ`, `realIDelDelBar E φ` is `J_M`-invariant. -/
theorem invariant_realIDelDelBar (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (realIDelDelBar E φ).Invariant (ofComplexManifold E M) := by
  rw [SmoothTwoForm.invariant_iff_isOfType_one_one, mapCoeff_ofReal_realIDelDelBar]
  exact ((SmoothForm.isOfType_zero_zero _ (ofComplexManifold E M)).delBar.del).smul Complex.I

/-- The real half-$d^c$ primitive of any constant real function vanishes. -/
@[simp, grind =] theorem realHalfDC_const (c : ℝ) :
    realHalfDC E (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = 0 := by
  ext x v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  have hconst : ⇑(ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = fun _ : M ↦ c := (rfl)
  rw [hv, realHalfDC_apply, hconst]; simp [mvfderiv, mfderiv_const]

/-- The real $i\partial\bar{\partial}$-form of any constant real function vanishes. -/
@[simp, grind =] theorem realIDelDelBar_const (c : ℝ) :
    realIDelDelBar E (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = 0 := by
  rw [realIDelDelBar_def, realHalfDC_const, map_zero]

end RealDDBar

namespace SmoothTwoForm

section Potentials

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The **perturbed smooth real two-form** `σ_φ = σ + dd^c_ℝ φ` associated to `σ` and `φ`. -/
def perturbedForm (σ : SmoothTwoForm 𝓘(ℝ, E) M) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothTwoForm 𝓘(ℝ, E) M := σ + realIDelDelBar E φ

/-- Definitional formula for `SmoothTwoForm.perturbedForm`. -/
theorem perturbedForm_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.perturbedForm φ = σ + realIDelDelBar E φ := (rfl)

/-- Pointwise bilinear evaluation of `SmoothTwoForm.perturbedForm`. -/
@[grind =]
theorem perturbedForm_eval₂ (σ : SmoothTwoForm 𝓘(ℝ, E) M) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (σ.perturbedForm φ).eval₂ x v w = σ.eval₂ x v w + (realIDelDelBar E φ).eval₂ x v w := by
  rw [perturbedForm_def, SmoothBundleForm.eval₂_add]

/-- Perturbing a smooth two-form by the zero potential leaves it unchanged. -/
@[simp, grind =]
theorem perturbedForm_zero (σ : SmoothTwoForm 𝓘(ℝ, E) M) : σ.perturbedForm 0 = σ := by
  rw [perturbedForm_def, map_zero, add_zero]

/-- Difference `σ.perturbedForm φ - σ` equals `realIDelDelBar E φ`. -/
@[simp]
theorem perturbedForm_sub_self (σ : SmoothTwoForm 𝓘(ℝ, E) M) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.perturbedForm φ - σ = realIDelDelBar E φ := by
  rw [perturbedForm_def]; exact add_sub_cancel_left σ (realIDelDelBar E φ)

/-- Successive potential perturbations compose additively: `σ_{φ + ψ} = (σ_φ)_ψ`. -/
theorem perturbedForm_add (σ : SmoothTwoForm 𝓘(ℝ, E) M) (φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.perturbedForm (φ + ψ) = (σ.perturbedForm φ).perturbedForm ψ := by
  rw [perturbedForm_def, perturbedForm_def, perturbedForm_def, map_add, add_assoc]

/-- Perturbing a smooth two-form by a constant potential leaves it unchanged. -/
@[simp, grind =]
theorem perturbedForm_const (σ : SmoothTwoForm 𝓘(ℝ, E) M) (c : ℝ) :
    σ.perturbedForm (ContMDiffMap.const c) = σ := by
  rw [perturbedForm_def, realIDelDelBar_const, add_zero]

/-- Adding a real constant to a smooth potential leaves the perturbed two-form unchanged. -/
@[simp, grind =]
theorem perturbedForm_add_const (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ) :
    σ.perturbedForm (φ + ContMDiffMap.const c) = σ.perturbedForm φ := by
  rw [perturbedForm_add, perturbedForm_const]

/-- Perturbing `s • φ₀ + t • φ₁` with `s + t = 1` forms the affine combination of perturbed
two-forms. -/
theorem perturbedForm_affine_combination (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (φ₀ φ₁ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {s t : ℝ} (hst : s + t = 1) :
    σ.perturbedForm (s • φ₀ + t • φ₁) = s • σ.perturbedForm φ₀ + t • σ.perturbedForm φ₁ := by
  rw [perturbedForm_def, perturbedForm_def, perturbedForm_def, map_add, map_smul, map_smul]
  conv_lhs => rw [← one_smul ℝ σ, ← hst]
  module

/-- Explicit `(1 - t, t)` affine identity for `perturbedForm`. -/
theorem perturbedForm_one_sub_smul_add_smul (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (φ₀ φ₁ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (t : ℝ) :
    σ.perturbedForm ((1 - t) • φ₀ + t • φ₁) =
      (1 - t) • σ.perturbedForm φ₀ + t • σ.perturbedForm φ₁ :=
  σ.perturbedForm_affine_combination φ₀ φ₁ (sub_add_cancel 1 t)

/-- The **space of smooth Kähler potentials** `ℋ(M, σ)` relative to `σ`: smooth real functions `φ`
whose perturbed form `σ_φ` tames `ofComplexManifold E M`. -/
def kahlerPotentials (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Set C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  {φ | (σ.perturbedForm φ).Tames (SmoothAlmostComplexStructure.ofComplexManifold E M)}

/-- Definitional characterization of `SmoothTwoForm.kahlerPotentials`. -/
theorem kahlerPotentials_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.kahlerPotentials =
      {φ | (σ.perturbedForm φ).Tames (SmoothAlmostComplexStructure.ofComplexManifold E M)} := (rfl)

/-- Membership characterization for `SmoothTwoForm.kahlerPotentials`. -/
@[simp, grind =] theorem mem_kahlerPotentials_iff {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} :
    φ ∈ σ.kahlerPotentials ↔
      (σ.perturbedForm φ).Tames (SmoothAlmostComplexStructure.ofComplexManifold E M) := Iff.rfl

/-- Perturbing a `d`-closed two-form by `realIDelDelBar E φ` preserves `d`-closedness. -/
theorem _root_.TauCeti.SmoothForm.IsClosed.perturbedForm {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsClosed) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (σ.perturbedForm φ).IsClosed := hσ.add (isClosed_realIDelDelBar φ)

/-- Perturbing a `J_M`-invariant two-form by `realIDelDelBar E φ` preserves `J_M`-invariance. -/
theorem Invariant.perturbedForm {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (σ.perturbedForm φ).Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) :=
  hσ.add (invariant_realIDelDelBar φ)

/-- The difference `σ.perturbedForm φ - σ` is an exact smooth two-form. -/
theorem perturbedForm_sub_mem_exactForms (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.perturbedForm φ - σ ∈ exactForms 𝓘(ℝ, E) M 2 := by
  rw [perturbedForm_sub_self]; exact realIDelDelBar_mem_exactForms φ

/-- For any `d`-closed two-form `σ`, `σ_φ` represents the same degree-`2` de Rham cohomology class
as `σ`. -/
theorem deRhamCohomology_mk_perturbedForm {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsClosed)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    deRhamCohomology.mk 𝓘(ℝ, E) 2 ⟨σ.perturbedForm φ, (mem_closedForms 𝓘(ℝ, E) _).mpr
        ((σ.perturbedForm φ).isClosed_def.mp (hσ.perturbedForm φ))⟩ =
      deRhamCohomology.mk 𝓘(ℝ, E) 2 ⟨σ, (mem_closedForms 𝓘(ℝ, E) _).mpr
        (σ.isClosed_def.mp hσ)⟩ := by
  rw [← sub_eq_zero, ← map_sub, deRhamCohomology.mk_eq_zero_iff]
  exact σ.perturbedForm_sub_mem_exactForms φ

/-- When `σ` is Kähler on `M`, `σ_φ` is Kähler on `M` if and only if `φ ∈ σ.kahlerPotentials`. -/
theorem IsKahler.isKahler_perturbedForm_iff [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (σ.perturbedForm φ).IsKahlerForm E ↔ φ ∈ σ.kahlerPotentials := by
  rw [isKahlerForm_iff, mem_kahlerPotentials_iff]
  exact ⟨fun h ↦ h.2.tames, fun htame ↦ ⟨hσ.isClosed.perturbedForm φ,
    ⟨hσ.invariant.perturbedForm φ, htame⟩⟩⟩

/-- Translation by a real constant preserves membership in `SmoothTwoForm.kahlerPotentials`. -/
@[grind =]
theorem add_const_mem_kahlerPotentials_iff {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (c : ℝ) :
    φ + ContMDiffMap.const c ∈ σ.kahlerPotentials ↔ φ ∈ σ.kahlerPotentials := by
  simp only [mem_kahlerPotentials_iff, perturbedForm_add_const]

/-- For a Kähler form `σ`, every constant real function belongs to `σ.kahlerPotentials`. -/
theorem IsKahler.const_mem_kahlerPotentials [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (c : ℝ) : ContMDiffMap.const c ∈ σ.kahlerPotentials := by
  rw [mem_kahlerPotentials_iff, perturbedForm_const]; exact hσ.tames

/-- For a Kähler form `σ`, the zero function belongs to `σ.kahlerPotentials`. -/
theorem IsKahler.zero_mem_kahlerPotentials [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ∈ σ.kahlerPotentials := by
  rw [mem_kahlerPotentials_iff, perturbedForm_zero]; exact hσ.tames

/-- **Convexity of the space of smooth Kähler potentials**: `σ.kahlerPotentials` is convex in
`C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯`. -/
theorem convex_kahlerPotentials (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    Convex ℝ σ.kahlerPotentials := fun φ₀ hφ₀ φ₁ hφ₁ _ _ hs ht hst ↦ by
  rw [mem_kahlerPotentials_iff, σ.perturbedForm_affine_combination φ₀ φ₁ hst]
  exact hφ₀.convex_combination hs ht hst hφ₁

/-- Segment convexity of `σ.kahlerPotentials` for `t ∈ Set.Icc 0 1`. -/
theorem one_sub_smul_add_smul_mem_kahlerPotentials {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {φ₀ φ₁ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ₀ : φ₀ ∈ σ.kahlerPotentials)
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • φ₀ + t • φ₁ ∈ σ.kahlerPotentials :=
  σ.convex_kahlerPotentials hφ₀ hφ₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end Potentials
end SmoothTwoForm

namespace SmoothForm
section WedgePowExactness

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- The first wedge power of a smooth two-form equals the form itself. -/
@[simp, grind =]
theorem wedgePow_one_twoForm [IsManifold I ∞ N] (σ : SmoothTwoForm I N) :
    σ.wedgePow 1 = σ := by
  ext x v; rw [σ.wedgePow_succ 0, coe_wedge]
  have h0 : (σ.wedgePow 0).1 = RoughForm.ofFunction I fun _ ↦ (1 : ℝ) := by funext y; ext u; simp
  rw [h0, RoughForm.ofFunction_wedge_apply, one_mul]; rfl

/-- Every wedge power `φ.wedgePow m` of a closed smooth `k`-form on a `C²` manifold is closed. -/
theorem wedgePow_mem_closedForms [IsManifold I 2 N] {k : ℕ} {φ : SmoothForm I N ℝ k}
    (hφ : φ ∈ closedForms I N k) : ∀ m : ℕ, φ.wedgePow m ∈ closedForms I N (k * m)
  | 0 => (mem_closedForms_zero_iff I (φ.wedgePow 0)).mpr <|
      IsLocallyConstant.of_constant _ fun x y ↦ by simp
  | m + 1 => φ.wedgePow_succ m ▸ wedge_mem_closedForms (wedgePow_mem_closedForms hφ m) hφ

/-- **Exactness of wedge-power differences.** On any smooth manifold `N`, if two `d`-closed smooth
two-forms `σ₁, σ₂ : SmoothTwoForm I N` differ by an exact `2`-form (`σ₂ - σ₁ ∈ exactForms I N 2`),
then for every integer `m ≥ 1`, `σ₂.wedgePow m - σ₁.wedgePow m` is `d`-exact in degree `2 * m`. -/
theorem wedgePow_sub_mem_exactForms [IsManifold I ∞ N] {σ₁ σ₂ : SmoothTwoForm I N}
    (h₁ : σ₁.IsClosed) (h₂ : σ₂.IsClosed) (hexact : σ₂ - σ₁ ∈ exactForms I N 2)
    {m : ℕ} (hm : 1 ≤ m) :
    σ₂.wedgePow m - σ₁.wedgePow m ∈ exactForms I N (2 * m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction d with
  | zero =>
    change σ₂.wedgePow 1 - σ₁.wedgePow 1 ∈ exactForms I N 2
    rwa [wedgePow_one_twoForm, wedgePow_one_twoForm]
  | succ d ih =>
    have hprev := ih (Nat.succ_le_succ (Nat.zero_le d))
    have hdecomp : σ₂.wedgePow (d + 1 + 1) - σ₁.wedgePow (d + 1 + 1) =
        wedge (σ₂.wedgePow (d + 1) - σ₁.wedgePow (d + 1)) σ₂ +
          wedge (σ₁.wedgePow (d + 1)) (σ₂ - σ₁) := by
      rw [σ₂.wedgePow_succ (d + 1), σ₁.wedgePow_succ (d + 1), LinearMap.map_sub₂, map_sub]; abel
    rw [hdecomp]
    exact Submodule.add_mem (exactForms I N (2 * (d + 1 + 1)))
      (wedge_mem_exactForms_of_left_mem hprev ((mem_closedForms I σ₂).mpr (σ₂.isClosed_def.mp h₂)))
      (wedge_mem_exactForms_of_right_mem
        (wedgePow_mem_closedForms ((mem_closedForms I σ₁).mpr (σ₁.isClosed_def.mp h₁)) (d + 1))
        hexact)

end WedgePowExactness
end SmoothForm

section StokesInvariance

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [CompactSpace M] [T2Space M]

private theorem integralTopForm_eq_zero_of_mem_exactForms_succ {k : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (k + 1))) {α : SmoothForm 𝓘(ℝ, E) M ℝ (k + 1)}
    (hα : α ∈ exactForms 𝓘(ℝ, E) M (k + 1)) :
    integralTopForm o α.1 = 0 := by
  rw [exactForms_succ, LinearMap.mem_range] at hα; obtain ⟨θ, rfl⟩ := hα; rw [mextDerivₗ_apply]
  exact integralTopForm_mextDeriv_eq_zero o (θ.isSmoothForm.of_le (by simp))
    (isClosed_tsupport _).isCompact

/-- On a compact Hausdorff complex manifold, for any `d`-closed smooth real two-form `σ`, any
smooth real function `φ`, and any orientation `o` in top degree `2 * n` (`1 ≤ n`),
`∫_M (σ_φ)^n = ∫_M σ^n`. -/
theorem SmoothForm.IsClosed.integralTopForm_perturbedForm_wedgePow_eq {n : ℕ} (hn1 : 1 ≤ n)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * n))) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsClosed) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm o ((σ.perturbedForm φ).wedgePow n).1 =
      integralTopForm o (σ.wedgePow n).1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  have hexact : (σ.perturbedForm φ).wedgePow (m + 1) - σ.wedgePow (m + 1) ∈
      exactForms 𝓘(ℝ, E) M ((2 * m + 1) + 1) :=
    SmoothForm.wedgePow_sub_mem_exactForms hσ (hσ.perturbedForm φ)
      (σ.perturbedForm_sub_mem_exactForms φ) (Nat.succ_le_succ (Nat.zero_le m))
  have hdecomp : ((σ.perturbedForm φ).wedgePow (m + 1)).1 =
      (σ.wedgePow (m + 1)).1 +
        ((σ.perturbedForm φ).wedgePow (m + 1) - σ.wedgePow (m + 1)).1 := by
    rw [Submodule.coe_sub, add_sub_cancel]
  rw [hdecomp, integralTopForm_add_of_compactSpace o
    ((σ.wedgePow (m + 1)).isSmoothForm.of_le bot_le)
    (((σ.perturbedForm φ).wedgePow (m + 1) - σ.wedgePow (m + 1)).isSmoothForm.of_le bot_le),
    integralTopForm_eq_zero_of_mem_exactForms_succ o hexact, add_zero]

/-- **Stokes Monge–Ampère volume invariance (`ω_φ^n`).** On a compact Hausdorff complex manifold
`M` of complex dimension `n ≥ 1`, oriented by its canonical complex orientation, every smooth real
function `φ` satisfies `∫_M (σ_φ)^n = ∫_M σ^n` for any Kähler form `σ`. -/
theorem integralTopForm_perturbedForm_wedgePow_eq {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn1 : 1 ≤ n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        ((σ.perturbedForm φ).wedgePow n).1 =
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.wedgePow n).1 :=
  hσ.isClosed.integralTopForm_perturbedForm_wedgePow_eq hn1 _ φ

/-- **Stokes Monge–Ampère volume invariance (`ω_φ^n / n!`).** Normalized symplectic volume form
companion to `TauCeti.integralTopForm_perturbedForm_wedgePow_eq`. -/
theorem integralTopForm_perturbedForm_volumeForm_eq {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn1 : 1 ≤ n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        ((σ.perturbedForm φ).volumeForm n).1 =
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.volumeForm n).1 := by
  have hv (τ : SmoothTwoForm 𝓘(ℝ, E) M) :
      (τ.volumeForm n).1 = (n.factorial : ℝ)⁻¹ • (τ.wedgePow n).1 := by
    funext x; rw [Pi.smul_apply, SmoothTwoForm.volumeForm_apply, SmoothForm.wedgePow_apply]
  rw [hv, hv, integralTopForm_smul, integralTopForm_smul,
    integralTopForm_perturbedForm_wedgePow_eq hn hn1 hσ φ]

end StokesInvariance

namespace SmoothTwoForm

section OrientationAgreement

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- If `σ` tames `ofComplexManifold E M` on a complex manifold of complex dimension `n`, its
symplectic volume orientation agrees with the canonical complex orientation of `M`. -/
theorem Tames.volumeOrientation_eq_complexManifoldOrientation {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (htame : σ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {n : ℕ} (hn : Module.finrank ℂ E = n) :
    htame.isNondegenerate.volumeOrientation
        ((_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)) =
      (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)) := by
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  ext x
  rw [IsNondegenerate.orientationAt_volumeOrientation, Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation]
  let c : Module.Basis (Fin n) ℂ E := Module.finBasisOfFinrankEq ℂ E hn
  have hlin := (htame.isNondegenerate.tames_iff.mp htame) x
  have hb (i : Fin n) : c.complexToReal (i, 1) =
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt x)
        (c.complexToReal (i, 0)) := by simp
  have hnT : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n := hnR
  have heq_idx : finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)) = complexRealIndexEquiv n := by
    ext ⟨i, k⟩; simp; omega
  refine (hlin.orientation_reindex (b := c.complexToReal) hb hnT (Nat.mul_comm n 2)).symm.trans ?_
  rw [Module.Basis.orientation_reindex, heq_idx]
  exact c.complexOrientation_eq_reindex hn.symm

/-- If `σ` tames `ofComplexManifold E M` on a complex manifold of complex dimension `n`, its
Darboux symplectic orientation agrees with the canonical complex orientation of `M`. -/
theorem Tames.orientation_eq_complexManifoldOrientation {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (htame : σ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {n : ℕ} (hn : Module.finrank ℂ E = n) :
    htame.isNondegenerate.orientation
        ((_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)) =
      (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)) := by
  ext x
  rw [IsNondegenerate.orientationAt_orientation,
    ← htame.volumeOrientation_eq_complexManifoldOrientation hn,
    IsNondegenerate.orientationAt_volumeOrientation]

end OrientationAgreement

section VolumePositivity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On a nonempty compact complex manifold of complex dimension `n ≥ 1`, any Kähler form `σ` has
strictly positive normalized symplectic volume `∫_M σ^n / n! > 0`. -/
theorem IsKahler.integralTopForm_volumeForm_pos [CompactSpace M] [Nonempty M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn1 : 1 ≤ n) :
    0 < integralTopForm
      ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (σ.volumeForm n).1 := by
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  have : NeZero (2 * n) := ⟨by omega⟩
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  have ho : hσ.isNondegenerate.volumeOrientation hnR = o :=
    hσ.tames.volumeOrientation_eq_complexManifoldOrientation hn
  have hpos_basis (x : M) (b : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x))
      (hb : b.orientation = o.orientationAt x) : 0 < (σ.volumeForm n).1 x b := by
    rw [← ho] at hb
    exact (hσ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b).mp hb
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let bE : Module.Basis (Fin (2 * n)) ℝ E := Module.finBasisOfFinrankEq ℝ E hnR
  let b₀ : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x₀) :=
    bE.adjustToOrientation (o.orientationAt x₀)
  have hb₀ : b₀.orientation = o.orientationAt x₀ := bE.orientation_adjustToOrientation _
  exact integralTopForm_pos o ((σ.volumeForm n).isSmoothForm.of_le bot_le)
    (isClosed_tsupport _).isCompact (fun x b hb ↦ (hpos_basis x b hb).le)
    ⟨x₀, b₀, hb₀, hpos_basis x₀ b₀ hb₀⟩

/-- **Monge–Ampère volume positivity.** On a nonempty compact complex manifold `M` of complex
dimension `n ≥ 1`, the total Monge–Ampère volume `V_σ = ∫_M σ^n` of any Kähler form `σ` is
strictly positive. -/
theorem IsKahler.mongeAmpereVolume_pos [CompactSpace M] [Nonempty M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn1 : 1 ≤ n) :
    0 < integralTopForm
      ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (σ.wedgePow n).1 := by
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have heq : (σ.wedgePow n).1 = (n.factorial : ℝ) • (σ.volumeForm n).1 := by
    funext x
    rw [Pi.smul_apply, volumeForm_apply, SmoothForm.wedgePow_apply, smul_smul,
      mul_inv_cancel₀ hfac.ne', one_smul]
  rw [heq, integralTopForm_smul]
  exact mul_pos hfac (hσ.integralTopForm_volumeForm_pos hn hn1)

/-- Explicit constant shift `- (∫_M φ σ^n) / (∫_M σ^n)` normalizing `φ` to zero Monge–Ampère mean
against `σ^n`. -/
def zeroMeanPotentialShift (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : ℝ :=
  -integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (SmoothForm.funSMulₗ φ (σ.wedgePow n)).1 /
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (σ.wedgePow n).1

/-- Definitional formula for `SmoothTwoForm.zeroMeanPotentialShift`. -/
theorem zeroMeanPotentialShift_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    σ.zeroMeanPotentialShift hn φ =
      -integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (SmoothForm.funSMulₗ φ (σ.wedgePow n)).1 /
        integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (σ.wedgePow n).1 := (rfl)

/-- **Zero-mean normalization of Kähler potentials.** On a nonempty compact complex manifold `M` of
complex dimension `n ≥ 1` with Kähler form `σ`, for every `φ ∈ σ.kahlerPotentials` there exists a
unique real constant `c` (namely `σ.zeroMeanPotentialShift hn φ`) such that
`φ + ContMDiffMap.const c ∈ σ.kahlerPotentials` and `∫_M (φ + c) σ^n = 0`. -/
theorem IsKahler.existsUnique_add_const_integral_eq_zero [CompactSpace M] [Nonempty M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn1 : 1 ≤ n) {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials) :
    ∃! c : ℝ, φ + ContMDiffMap.const c ∈ σ.kahlerPotentials ∧
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (φ + ContMDiffMap.const c) (σ.wedgePow n)).1 = 0 := by
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  have hV : 0 < integralTopForm o (σ.wedgePow n).1 := hσ.mongeAmpereVolume_pos hn hn1
  have hint (c : ℝ) :
      integralTopForm o (SmoothForm.funSMulₗ (φ + ContMDiffMap.const c) (σ.wedgePow n)).1 =
        integralTopForm o (SmoothForm.funSMulₗ φ (σ.wedgePow n)).1 +
          c * integralTopForm o (σ.wedgePow n).1 := by
    have hsplit : (SmoothForm.funSMulₗ (φ + ContMDiffMap.const c) (σ.wedgePow n)).1 =
        (SmoothForm.funSMulₗ φ (σ.wedgePow n)).1 + c • (σ.wedgePow n).1 := by
      funext x; simp only [SmoothForm.coe_funSMulₗ, ContMDiffMap.coe_add, Pi.add_apply, add_smul]
      rfl
    rw [hsplit, integralTopForm_add_of_compactSpace o
      ((SmoothForm.funSMulₗ φ (σ.wedgePow n)).isSmoothForm.of_le bot_le)
      (((σ.wedgePow n).isSmoothForm.smul c).of_le bot_le), integralTopForm_smul]
  refine ⟨σ.zeroMeanPotentialShift hn φ, ⟨(add_const_mem_kahlerPotentials_iff _).mpr hφ, ?_⟩, ?_⟩
  · rw [hint, zeroMeanPotentialShift_def, div_mul_cancel₀ _ hV.ne', add_neg_cancel]
  · rintro c ⟨-, hc⟩
    rw [hint] at hc; rw [zeroMeanPotentialShift_def, eq_div_iff hV.ne']; linarith

end VolumePositivity
end SmoothTwoForm

section ComplexPlaneWitnesses

private lemma fromTangentSpace_ofComplexManifold_complex (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    NormedSpace.fromTangentSpace z (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v) =
      Complex.I * NormedSpace.fromTangentSpace z v :=
  (NormedSpace.fromTangentSpace_apply z _).trans
    ((SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) z v).trans
      (smul_eq_mul Complex.I (NormedSpace.fromTangentSpace z v)))

private lemma fromTangentSpace_symm_one_ne_zero :
    ((NormedSpace.fromTangentSpace (0 : ℂ)).symm 1 : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ)) ≠ 0 :=
  fun h0 ↦ one_ne_zero <| by
    simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using
      congrArg (NormedSpace.fromTangentSpace (0 : ℂ)) h0

/-- The standard Euclidean Kähler two-form `dx ∧ dy` on the complex plane `ℂ`. -/
def complexPlaneKahlerForm : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ :=
  SmoothTwoForm.const
    (Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM)

/-- Definitional formula for `TauCeti.complexPlaneKahlerForm`. -/
theorem complexPlaneKahlerForm_def :
    complexPlaneKahlerForm = SmoothTwoForm.const
      (Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM) := (rfl)

/-- Pointwise bilinear evaluation of `TauCeti.complexPlaneKahlerForm`. -/
theorem complexPlaneKahlerForm_eval₂ (z : ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
    complexPlaneKahlerForm.eval₂ z v w =
      (NormedSpace.fromTangentSpace z v).re * (NormedSpace.fromTangentSpace z w).im -
        (NormedSpace.fromTangentSpace z v).im * (NormedSpace.fromTangentSpace z w).re := by
  have h := SmoothTwoForm.const_apply
    (Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM)
    (fun u ↦ by
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]; ring) z v w
  rw [complexPlaneKahlerForm_def, h]
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]

/-- **Positive Kähler witness on `ℂ`**: `complexPlaneKahlerForm` is a Kähler form on `ℂ`. -/
theorem isKahler_complexPlaneKahlerForm : complexPlaneKahlerForm.IsKahlerForm ℂ := by
  refine SmoothTwoForm.isKahlerForm_iff.mpr ⟨SmoothTwoForm.isClosed_const _, ⟨?_, ?_⟩⟩
  · rw [SmoothTwoForm.invariant_iff]; intro z v w
    rw [complexPlaneKahlerForm_eval₂, complexPlaneKahlerForm_eval₂,
      fromTangentSpace_ofComplexManifold_complex, fromTangentSpace_ofComplexManifold_complex]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add]; ring
  · rw [SmoothTwoForm.tames_iff]; intro z v hv
    rw [complexPlaneKahlerForm_eval₂, fromTangentSpace_ofComplexManifold_complex]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add]
    have hv' : NormedSpace.fromTangentSpace z v ≠ 0 :=
      fun h0 ↦ hv ((NormedSpace.fromTangentSpace z).injective (h0.trans (map_zero _).symm))
    have hpos := Complex.normSq_pos.mpr hv'
    rw [Complex.normSq_apply] at hpos; linarith

/-- **Negative Kähler witness on `ℂ`**: `-complexPlaneKahlerForm` is `d`-closed and invariant under
`ofComplexManifold ℂ ℂ`, yet fails tameness and is therefore not a Kähler form. -/
theorem not_isKahler_neg_complexPlaneKahlerForm :
    (-complexPlaneKahlerForm).IsClosed ∧
      (-complexPlaneKahlerForm).Invariant (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) ∧
      ¬ (-complexPlaneKahlerForm).IsKahlerForm ℂ := by
  refine ⟨isKahler_complexPlaneKahlerForm.isClosed.neg,
    isKahler_complexPlaneKahlerForm.invariant.neg, fun h ↦ ?_⟩
  have htame := SmoothTwoForm.tames_iff.mp h.tames (0 : ℂ) _ fromTangentSpace_symm_one_ne_zero
  rw [SmoothBundleForm.eval₂_neg, complexPlaneKahlerForm_eval₂,
    fromTangentSpace_ofComplexManifold_complex,
    (NormedSpace.fromTangentSpace (0 : ℂ)).apply_symm_apply] at htame
  simp at htame; linarith

/-- **Positive potential witness on `ℂ`**: `0 ∈ complexPlaneKahlerForm.kahlerPotentials`. -/
theorem zero_mem_kahlerPotentials_complexPlaneKahlerForm :
    (0 : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯) ∈ complexPlaneKahlerForm.kahlerPotentials :=
  isKahler_complexPlaneKahlerForm.zero_mem_kahlerPotentials

/-- The smooth real quadratic function `z ↦ -|z|² = -(z.re * z.re + z.im * z.im)` on `ℂ`. -/
def complexPlaneNegNormSq : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ -(z.re * z.re + z.im * z.im),
    ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).neg.contMDiff⟩

/-- Definitional formula for `TauCeti.complexPlaneNegNormSq`. -/
theorem complexPlaneNegNormSq_def :
    complexPlaneNegNormSq = ⟨fun z ↦ -(z.re * z.re + z.im * z.im),
      ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).neg.contMDiff⟩ := (rfl)

/-- Pointwise evaluation of `TauCeti.complexPlaneNegNormSq`. -/
@[simp, grind =]
theorem complexPlaneNegNormSq_apply (z : ℂ) :
    complexPlaneNegNormSq z = -(z.re * z.re + z.im * z.im) := by
  rw [complexPlaneNegNormSq_def]; rfl

/-- **Negative potential witness on `ℂ`**: `complexPlaneNegNormSq` does not belong to
`complexPlaneKahlerForm.kahlerPotentials`. -/
theorem complexPlaneNegNormSq_notMem_kahlerPotentials :
    complexPlaneNegNormSq ∉ complexPlaneKahlerForm.kahlerPotentials := by
  intro hmem
  have hφ_fn : (complexPlaneNegNormSq : ℂ → ℝ) = fun y ↦ -(y.re * y.re + y.im * y.im) :=
    funext complexPlaneNegNormSq_apply
  have hη (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
      (realHalfDC ℂ complexPlaneNegNormSq).1 z ![v] =
        z.im * (NormedSpace.fromTangentSpace z v).re -
          z.re * (NormedSpace.fromTangentSpace z v).im := by
    rw [realHalfDC_apply, mvfderiv_eq_fderiv_apply, hφ_fn]
    have hvI : (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v : ℂ) =
        Complex.I * NormedSpace.fromTangentSpace z v :=
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) z _).symm.trans
        (fromTangentSpace_ofComplexManifold_complex z v)
    have hd1 : HasFDerivAt (fun y : ℂ ↦ -(y.re * y.re + y.im * y.im))
        (-((z.re • Complex.reCLM + z.re • Complex.reCLM) +
          (z.im • Complex.imCLM + z.im • Complex.imCLM))) z :=
      (((Complex.reCLM.hasFDerivAt (x := z)).fun_mul (Complex.reCLM.hasFDerivAt (x := z))).add
        ((Complex.imCLM.hasFDerivAt (x := z)).fun_mul (Complex.imCLM.hasFDerivAt (x := z)))).neg
    rw [hvI, hd1.fderiv]
    simp only [neg_apply, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add]; ring
  let Θ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := (realHalfDC ℂ complexPlaneNegNormSq).1
  have hdΘ : Differentiable ℝ Θ :=
    (isSmoothForm_modelSpace_iff.1 (realHalfDC ℂ complexPlaneNegNormSq).isSmoothForm).differentiable
      (by simp)
  have hcoord (u y : ℂ) : Θ y (fun _ ↦ u) = y.im * u.re - y.re * u.im := by
    have hv : (fun _ : Fin 1 ↦ (u : TangentSpace 𝓘(ℝ, ℂ) y)) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u] := by
      ext i; fin_cases i; exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) y u).symm
    change (realHalfDC ℂ complexPlaneNegNormSq).1 y (fun _ ↦ u) = _
    rw [hv, hη, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).apply_symm_apply]
  let v₁ : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := (NormedSpace.fromTangentSpace (0 : ℂ)).symm 1
  have hJv₁ : SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ (0 : ℂ) v₁ =
      (NormedSpace.fromTangentSpace (0 : ℂ)).symm Complex.I := by
    apply (NormedSpace.fromTangentSpace (0 : ℂ)).injective
    rw [fromTangentSpace_ofComplexManifold_complex]; simp [v₁]
  have hval : (realIDelDelBar ℂ complexPlaneNegNormSq).eval₂ (0 : ℂ) v₁
      ((NormedSpace.fromTangentSpace (0 : ℂ)).symm Complex.I) = -2 := by
    rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar]
    have hvec0 : ![v₁, (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm Complex.I] =
        (![(1 : ℂ), Complex.I] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ)) := by
      ext i; fin_cases i
      · exact NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) (0 : ℂ) 1
      · exact NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) (0 : ℂ) Complex.I
    rw [hvec0]
    refine ((congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![(1 : ℂ), Complex.I])
      (mextDeriv_eq_extDeriv (realHalfDC ℂ complexPlaneNegNormSq).1 (0 : ℂ))).trans
      (extDeriv_apply_pair_of_differentiableAt (hdΘ (0 : ℂ)) (1 : ℂ) Complex.I)).trans ?_
    have h1 : (fun y : ℂ ↦ Θ y fun _ ↦ Complex.I) = -Complex.reCLM := by funext y; simp [hcoord]
    have h2 : (fun y : ℂ ↦ Θ y fun _ ↦ (1 : ℂ)) = Complex.imCLM := by funext y; simp [hcoord]
    rw [h1, h2, ((Complex.reCLM.hasFDerivAt (x := (0 : ℂ))).neg).fderiv,
      (Complex.imCLM.hasFDerivAt (x := (0 : ℂ))).fderiv]
    simp; norm_num
  have hpos := SmoothTwoForm.tames_iff.mp hmem (0 : ℂ) v₁ fromTangentSpace_symm_one_ne_zero
  rw [hJv₁, SmoothTwoForm.perturbedForm_eval₂, complexPlaneKahlerForm_eval₂, hval] at hpos
  simp [v₁] at hpos

/-- Non-vacuity and non-tautology summary on `ℂ`: there exist both Kähler and closed `J`-invariant
non-Kähler smooth two-forms on `ℂ`, as well as both valid and invalid smooth potentials for
`complexPlaneKahlerForm`. -/
theorem exists_nontrivial_kahler_and_potential_witnesses :
    Nontrivial ℂ ∧ (∃ σ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ, σ.IsKahlerForm ℂ) ∧
      (∃ σ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ, σ.IsClosed ∧
        σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) ∧
        ¬ σ.IsKahlerForm ℂ) ∧
      (∃ σ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ, σ.IsKahlerForm ℂ ∧
        (∃ φ : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯, φ ∈ σ.kahlerPotentials) ∧
        (∃ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯, ψ ∉ σ.kahlerPotentials)) :=
  ⟨inferInstance, ⟨complexPlaneKahlerForm, isKahler_complexPlaneKahlerForm⟩,
    ⟨-complexPlaneKahlerForm, not_isKahler_neg_complexPlaneKahlerForm⟩,
    ⟨complexPlaneKahlerForm, isKahler_complexPlaneKahlerForm,
      ⟨0, zero_mem_kahlerPotentials_complexPlaneKahlerForm⟩,
      ⟨complexPlaneNegNormSq, complexPlaneNegNormSq_notMem_kahlerPotentials⟩⟩⟩
end ComplexPlaneWitnesses
end TauCeti
end
