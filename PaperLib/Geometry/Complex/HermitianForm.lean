module

public import PaperLib.Geometry.Complex.KahlerPotential
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Hermitian, Semipositive, and Gauduchon Forms on Complex Manifolds

Real `(1, 1)`-forms, semipositive forms, Hermitian fundamental forms, the `(1, 1)`-form partial
order, compactness dominance, the canonical Hermitian Riemannian metric and volume measure, and
Gauduchon forms (`d d^c (σ^{n - 1}) = 0`) on complex manifolds modelled without boundary on a
complex normed space `E`, together with `[Nontrivial]` positive and negative witnesses on `ℂ` and
`ℂ × ℂ`.

## Main declarations

- `TauCeti.SmoothTwoForm.IsRealOneOne`, `TauCeti.SmoothTwoForm.isRealOneOne_iff`,
  `TauCeti.SmoothTwoForm.isRealOneOne_iff_isOfType_one_one`,
  `TauCeti.SmoothTwoForm.isRealOneOne_realIDelDelBar`,
  `TauCeti.SmoothTwoForm.IsRealOneOne.perturbedForm`.
- `TauCeti.SmoothTwoForm.IsSemipositive`, `TauCeti.SmoothTwoForm.isSemipositive_iff`,
  `TauCeti.SmoothTwoForm.IsSemipositive.convex_combination`,
  `TauCeti.SmoothTwoForm.IsSemipositive.mpullback_of_holomorphic`.
- `TauCeti.SmoothTwoForm.IsHermitian`, `TauCeti.SmoothTwoForm.isHermitian_iff`,
  `TauCeti.SmoothTwoForm.isKahler_iff_isClosed_and_isHermitian`,
  `TauCeti.SmoothTwoForm.IsHermitian.add_semipositive`,
  `TauCeti.SmoothTwoForm.IsHermitian.mpullback_of_isLocalDiffeomorph`,
  `Diffeomorph.isHermitian_mpullback_iff`,
  `TauCeti.SmoothTwoForm.IsHermitian.mongeAmpereVolume_pos`.
- `TauCeti.SmoothTwoForm.FormLE`, `TauCeti.SmoothTwoForm.formLE_iff`,
  `TauCeti.SmoothTwoForm.FormLE.eq_of_le_of_le`,
  `TauCeti.SmoothTwoForm.IsHermitian.of_formLE`,
  `TauCeti.SmoothTwoForm.IsHermitian.exists_pos_smul_formLE`.
- `TauCeti.SmoothTwoForm.IsHermitian.toContMDiffRiemannianMetric`,
  `TauCeti.SmoothTwoForm.IsHermitian.hermitianMeasure`,
  `TauCeti.SmoothTwoForm.IsHermitian.isFiniteMeasure_hermitianMeasure`,
  `TauCeti.SmoothTwoForm.IsHermitian.hermitianMeasure_univ_pos`.
- `TauCeti.SmoothTwoForm.IsGauduchon`, `TauCeti.SmoothTwoForm.isGauduchon_iff`,
  `TauCeti.SmoothTwoForm.IsKahler.isGauduchon`,
  `TauCeti.SmoothTwoForm.IsGauduchon.smul_of_pos`,
  `TauCeti.SmoothTwoForm.IsHermitian.isGauduchon_of_finrank_eq_one`.
- `TauCeti.isHermitian_complexPlaneKahlerForm`, `TauCeti.isGauduchon_complexPlaneKahlerForm`,
  `TauCeti.complexTwoSpaceNonKahlerHermitianForm`,
  `TauCeti.isHermitian_and_not_isKahler_complexTwoSpaceNonKahlerHermitianForm`,
  `TauCeti.exists_nontrivial_hermitian_and_gauduchon_witnesses`.
-/

public section
noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothTwoForm

section RealOneOneAndPositivity

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Smooth real `(1, 1)`-forms (`J_M`-invariant smooth real `2`-forms) on `M`. -/
def IsRealOneOne (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)

/-- Smooth semipositive `(1, 1)`-forms (`J_M`-invariant with `0 ≤ σ_x(v, J_M v)`) on `M`. -/
def IsSemipositive (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) ∧
    ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      0 ≤ σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v)

/-- Smooth **Hermitian forms** (`J_M`-compatible smooth real `2`-forms) on `M`. -/
def IsHermitian (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M)

/-- Pointwise semipositive partial order `σ₁ ≤ σ₂` on smooth real `(1, 1)`-forms. -/
def FormLE (σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  σ₁.IsRealOneOne E ∧ (σ₂ - σ₁).IsSemipositive E

variable {E} {σ σ₁ σ₂ σ₃ τ : SmoothTwoForm 𝓘(ℝ, E) M}

private lemma eval₂_zero_form (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (0 : SmoothTwoForm 𝓘(ℝ, E) M).eval₂ x v w = 0 := by simp [SmoothBundleForm.eval₂_apply]

private lemma eval₂_sub_form (φ ψ : SmoothTwoForm 𝓘(ℝ, E) M) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    (φ - ψ).eval₂ x v w = φ.eval₂ x v w - ψ.eval₂ x v w := by
  rw [sub_eq_add_neg, SmoothBundleForm.eval₂_add, SmoothBundleForm.eval₂_neg, sub_eq_add_neg]

/-- Definitional characterization of `SmoothTwoForm.IsRealOneOne`. -/
theorem isRealOneOne_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsRealOneOne E ↔ σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) := Iff.rfl

@[simp, grind =]
theorem isRealOneOne_iff :
    σ.IsRealOneOne E ↔ σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) := Iff.rfl

/-- `σ` is a real `(1, 1)`-form if and only if its complexification has pure bidegree `(1, 1)`. -/
theorem isRealOneOne_iff_isOfType_one_one :
    σ.IsRealOneOne E ↔ (SmoothForm.mapCoeff Complex.ofRealCLM σ).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold E M) 1 1 :=
  σ.invariant_iff_isOfType_one_one _

/-- The zero smooth two-form is a real `(1, 1)`-form. -/
theorem isRealOneOne_zero : (0 : SmoothTwoForm 𝓘(ℝ, E) M).IsRealOneOne E :=
  invariant_iff.mpr fun _ _ _ ↦ by simp

theorem IsRealOneOne.add (h₁ : σ₁.IsRealOneOne E) (h₂ : σ₂.IsRealOneOne E) :
    (σ₁ + σ₂).IsRealOneOne E := Invariant.add h₁ h₂

theorem IsRealOneOne.neg (h : σ.IsRealOneOne E) : (-σ).IsRealOneOne E := Invariant.neg h

theorem IsRealOneOne.sub (h₁ : σ₁.IsRealOneOne E) (h₂ : σ₂.IsRealOneOne E) :
    (σ₁ - σ₂).IsRealOneOne E := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

theorem IsRealOneOne.smul (c : ℝ) (h : σ.IsRealOneOne E) : (c • σ).IsRealOneOne E :=
  Invariant.smul c h

/-- For every smooth real function `φ`, `realIDelDelBar E φ` is a real `(1, 1)`-form. -/
theorem isRealOneOne_realIDelDelBar (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (realIDelDelBar E φ).IsRealOneOne E := invariant_realIDelDelBar φ

/-- Perturbing a real `(1, 1)`-form by `realIDelDelBar E φ` preserves `IsRealOneOne`. -/
theorem IsRealOneOne.perturbedForm (hσ : σ.IsRealOneOne E) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (σ.perturbedForm φ).IsRealOneOne E := Invariant.perturbedForm hσ φ

private lemma eval₂_neg_J_left_of_isRealOneOne (hσ : σ.IsRealOneOne E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    σ.eval₂ x (-(SmoothAlmostComplexStructure.ofComplexManifold E M x u)) v =
      σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have h1 := invariant_iff.mp hσ x u (J x v)
  rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right] at h1
  rw [SmoothBundleForm.eval₂_neg_left, h1]

private lemma eval₂_apply_J_symm_of_isRealOneOne (hσ : σ.IsRealOneOne E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x u) := by
  rw [← eval₂_neg_J_left_of_isRealOneOne hσ x u v, SmoothBundleForm.eval₂_neg_left,
    SmoothBundleForm.eval₂_swap σ x v _]

/-- A real `(1, 1)`-form with `σ_x(v, J_M v) = 0` for all `x, v` vanishes identically. -/
theorem IsRealOneOne.eq_zero_of_forall_eval₂_J_eq_zero (hσ : σ.IsRealOneOne E)
    (h0 : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = 0) : σ = 0 := by
  refine SmoothBundleForm.ext_eval₂ fun x u w ↦ ?_
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hsym (v : TangentSpace 𝓘(ℝ, E) x) : σ.eval₂ x u (J x v) = 0 := by
    have hexp : σ.eval₂ x (u + v) (J x (u + v)) =
        σ.eval₂ x u (J x u) + 2 * σ.eval₂ x u (J x v) + σ.eval₂ x v (J x v) := by
      have hJuv : J x (u + v) = J x u + J x v := (J.toEndomorphism x).map_add u v
      rw [hJuv, SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
        SmoothBundleForm.eval₂_add_right, eval₂_apply_J_symm_of_isRealOneOne hσ x v u]; ring
    linarith [h0 x u, h0 x v, h0 x (u + v)]
  have hw : J x (-(J x w)) = w := by
    change J.toEndomorphism x (-(J x w)) = w
    rw [map_neg]; exact neg_eq_iff_eq_neg.mpr (J.apply_apply x w)
  rw [eval₂_zero_form]; simpa only [hw] using hsym (-(J x w))

/-- Definitional characterization of `SmoothTwoForm.IsSemipositive`. -/
theorem isSemipositive_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsSemipositive E ↔ σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) ∧
      ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
        0 ≤ σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := Iff.rfl

@[simp, grind =]
theorem isSemipositive_iff :
    σ.IsSemipositive E ↔ σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) ∧
      ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
        0 ≤ σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := Iff.rfl

theorem IsSemipositive.isRealOneOne (hσ : σ.IsSemipositive E) : σ.IsRealOneOne E := hσ.1

theorem IsSemipositive.eval₂_nonneg (hσ : σ.IsSemipositive E) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    0 ≤ σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := hσ.2 x v

/-- The zero smooth two-form is semipositive. -/
theorem isSemipositive_zero : (0 : SmoothTwoForm 𝓘(ℝ, E) M).IsSemipositive E :=
  ⟨isRealOneOne_zero, fun _ _ ↦ by simp⟩

theorem IsSemipositive.add (h₁ : σ₁.IsSemipositive E) (h₂ : σ₂.IsSemipositive E) :
    (σ₁ + σ₂).IsSemipositive E :=
  ⟨h₁.isRealOneOne.add h₂.isRealOneOne, fun x v ↦ by
    rw [SmoothBundleForm.eval₂_add]; exact add_nonneg (h₁.eval₂_nonneg x v) (h₂.eval₂_nonneg x v)⟩

theorem IsSemipositive.smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (hσ : σ.IsSemipositive E) :
    (c • σ).IsSemipositive E :=
  ⟨hσ.isRealOneOne.smul c, fun x v ↦ by
    rw [SmoothForm.eval₂_smul, smul_eq_mul]; exact mul_nonneg hc (hσ.eval₂_nonneg x v)⟩

/-- The cone of semipositive smooth two-forms on `M` is convex over `ℝ`. -/
theorem convex_setOf_isSemipositive :
    Convex ℝ {σ : SmoothTwoForm 𝓘(ℝ, E) M | σ.IsSemipositive E} :=
  fun _ h₁ _ h₂ _ _ hs ht _ ↦ (h₁.smul_of_nonneg hs).add (h₂.smul_of_nonneg ht)

/-- Convex combinations of semipositive smooth two-forms are semipositive. -/
theorem IsSemipositive.convex_combination {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (h₁ : σ₁.IsSemipositive E) (h₂ : σ₂.IsSemipositive E) :
    (s • σ₁ + t • σ₂).IsSemipositive E :=
  convex_setOf_isSemipositive h₁ h₂ hs ht hst

/-- Pullback along any smooth holomorphic map `f : M → N` preserves real `(1, 1)`-forms. -/
theorem IsRealOneOne.mpullback_of_holomorphic {E' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) {η : SmoothTwoForm 𝓘(ℝ, E') N}
    (hη : η.IsRealOneOne E') :
    SmoothTwoForm.IsRealOneOne E (SmoothForm.mpullback f
      (by simpa only [modelWithCornersSelf_restrictScalars] using (hf.restrictScalars ℝ)) η) := by
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by
    simpa only [modelWithCornersSelf_restrictScalars] using (hf.restrictScalars ℝ)
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.mdifferentiable (by simp))
  rw [isRealOneOne_iff, invariant_iff]; intro x v w
  have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute
  rw [SmoothForm.eval₂_mpullback f hfR, SmoothForm.eval₂_mpullback f hfR, hcomm v, hcomm w]
  exact invariant_iff.mp hη (f x) _ _

/-- Pullback along any smooth holomorphic map `f : M → N` preserves semipositive `(1, 1)`-forms. -/
theorem IsSemipositive.mpullback_of_holomorphic {E' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) {η : SmoothTwoForm 𝓘(ℝ, E') N}
    (hη : η.IsSemipositive E') :
    SmoothTwoForm.IsSemipositive E (SmoothForm.mpullback f
      (by simpa only [modelWithCornersSelf_restrictScalars] using (hf.restrictScalars ℝ)) η) := by
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by
    simpa only [modelWithCornersSelf_restrictScalars] using (hf.restrictScalars ℝ)
  refine ⟨IsRealOneOne.mpullback_of_holomorphic hf hη.isRealOneOne, fun x v ↦ ?_⟩
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.mdifferentiable (by simp))
  rw [SmoothForm.eval₂_mpullback f hfR, (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v]
  exact hη.eval₂_nonneg (f x) _

/-- Definitional characterization of `SmoothTwoForm.IsHermitian`. -/
theorem isHermitian_def (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsHermitian E ↔ σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) := Iff.rfl

@[simp, grind =]
theorem isHermitian_iff :
    σ.IsHermitian E ↔ σ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) := Iff.rfl

/-- Every Kähler form on `M` is a Hermitian form. -/
theorem IsKahler.isHermitian [FiniteDimensional ℂ E] (hσ : σ.IsKahlerForm E) :
    σ.IsHermitian E := hσ.compatible

/-- A smooth real `2`-form on `M` is Kähler if and only if it is `d`-closed and Hermitian. -/
theorem isKahler_iff_isClosed_and_isHermitian [FiniteDimensional ℂ E] :
    σ.IsKahlerForm E ↔ σ.IsClosed ∧ σ.IsHermitian E := by
  rw [isKahlerForm_iff, isHermitian_iff]

theorem IsHermitian.isRealOneOne (hσ : σ.IsHermitian E) : σ.IsRealOneOne E := hσ.invariant

theorem IsHermitian.tames (hσ : σ.IsHermitian E) :
    σ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E M) := hσ.2

theorem IsHermitian.isNondegenerate (hσ : σ.IsHermitian E) : σ.IsNondegenerate :=
  Compatible.isNondegenerate hσ

theorem IsHermitian.isSemipositive (hσ : σ.IsHermitian E) : σ.IsSemipositive E :=
  ⟨hσ.invariant, fun x v ↦ by
    by_cases hv : v = 0
    · subst hv; simp
    · exact (tames_iff.mp hσ.tames x v hv).le⟩

theorem IsHermitian.add (h₁ : σ₁.IsHermitian E) (h₂ : σ₂.IsHermitian E) :
    (σ₁ + σ₂).IsHermitian E := Compatible.add h₁ h₂

/-- Adding a semipositive `(1, 1)`-form to a Hermitian form yields a Hermitian form. -/
theorem IsHermitian.add_semipositive (hσ : σ.IsHermitian E) (hτ : τ.IsSemipositive E) :
    (σ + τ).IsHermitian E :=
  ⟨hσ.isRealOneOne.add hτ.isRealOneOne, tames_iff.mpr fun x v hv ↦ by
    rw [SmoothBundleForm.eval₂_add]
    exact add_pos_of_pos_of_nonneg (tames_iff.mp hσ.tames x v hv) (hτ.eval₂_nonneg x v)⟩

/-- Adding a Hermitian form to a semipositive `(1, 1)`-form yields a Hermitian form. -/
theorem IsSemipositive.add_hermitian (hτ : τ.IsSemipositive E) (hσ : σ.IsHermitian E) :
    (τ + σ).IsHermitian E := add_comm τ σ ▸ hσ.add_semipositive hτ

theorem IsHermitian.smul_of_pos {c : ℝ} (hc : 0 < c) (hσ : σ.IsHermitian E) :
    (c • σ).IsHermitian E := Compatible.smul_of_pos hc hσ

/-- Scaling by `c > 0` preserves and reflects the Hermitian condition. -/
theorem isHermitian_smul_iff_of_pos {c : ℝ} (hc : 0 < c) :
    (c • σ).IsHermitian E ↔ σ.IsHermitian E :=
  ⟨fun h ↦ by simpa only [inv_smul_smul₀ hc.ne'] using h.smul_of_pos (inv_pos.mpr hc),
    fun h ↦ h.smul_of_pos hc⟩

/-- Convex combinations of Hermitian forms on `M` are Hermitian forms. -/
theorem IsHermitian.convex_combination {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (h₁ : σ₁.IsHermitian E) (h₂ : σ₂.IsHermitian E) : (s • σ₁ + t • σ₂).IsHermitian E :=
  Compatible.convex_combination hs ht hst h₁ h₂

/-- Pullback along a smooth local biholomorphism preserves Hermitian forms. -/
theorem IsHermitian.mpullback_of_isLocalDiffeomorph {E' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {f : M → N} (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) {η : SmoothTwoForm 𝓘(ℝ, E') N}
    (hη : η.IsHermitian E') :
    SmoothTwoForm.IsHermitian E (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff η) := by
  have hfR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.contMDiff.mdifferentiable (by simp))
  refine ⟨IsRealOneOne.mpullback_of_holomorphic hf.contMDiff hη.isRealOneOne,
    tames_iff.mpr fun x v hv ↦ ?_⟩
  have hinj := (hfR.isInvertible_mfderiv (by simp) x).injective
  rw [SmoothForm.eval₂_mpullback, (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v]
  exact tames_iff.mp hη.tames (f x) _ fun h0 ↦ hv ((injective_iff_map_eq_zero _).mp hinj v h0)

/-- Along a surjective smooth local biholomorphism, pullback preserves and reflects Hermitian
forms. -/
theorem _root_.IsLocalDiffeomorph.isHermitian_mpullback_iff {E' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace N] [ChartedSpace E' N]
    [IsManifold 𝓘(ℂ, E') ∞ N] {f : M → N} (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (hsurj : Function.Surjective f) {η : SmoothTwoForm 𝓘(ℝ, E') N} :
    SmoothTwoForm.IsHermitian E (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff η) ↔
      η.IsHermitian E' := by
  have hfR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.contMDiff.mdifferentiable (by simp))
  refine ⟨fun h ↦ ⟨invariant_iff.mpr fun y v w ↦ ?_, tames_iff.mpr fun y v hv ↦ ?_⟩,
    fun h ↦ h.mpullback_of_isLocalDiffeomorph hf⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    have hinv := hfR.isInvertible_mfderiv (by simp) x
    obtain ⟨v₀, rfl⟩ := hinv.surjective v; obtain ⟨w₀, rfl⟩ := hinv.surjective w
    have hcomm := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute
    rw [← hcomm v₀, ← hcomm w₀, ← SmoothForm.eval₂_mpullback f hfR.contMDiff,
      ← SmoothForm.eval₂_mpullback f hfR.contMDiff]
    exact invariant_iff.mp h.invariant x v₀ w₀
  · obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨v₀, rfl⟩ := (hfR.isInvertible_mfderiv (by simp) x).surjective v
    rw [← (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v₀,
      ← SmoothForm.eval₂_mpullback f hfR.contMDiff]
    exact tames_iff.mp h.tames x v₀ fun h0 ↦ hv (by simp [h0])

/-- Pullback along a biholomorphism preserves and reflects the Hermitian condition. -/
theorem _root_.Diffeomorph.isHermitian_mpullback_iff {E' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    (Φ : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) {η : SmoothTwoForm 𝓘(ℝ, E') N} :
    SmoothTwoForm.IsHermitian E
        (SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff η) ↔
      η.IsHermitian E' :=
  Φ.isLocalDiffeomorph.isHermitian_mpullback_iff Φ.surjective

/-- Definitional characterization of `SmoothTwoForm.FormLE`. -/
theorem formLE_def (σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M) :
    FormLE E σ₁ σ₂ ↔ σ₁.IsRealOneOne E ∧ (σ₂ - σ₁).IsSemipositive E := Iff.rfl

@[simp, grind =]
theorem formLE_iff : FormLE E σ₁ σ₂ ↔ σ₁.IsRealOneOne E ∧ (σ₂ - σ₁).IsSemipositive E := Iff.rfl

/-- Pointwise diagonal characterization of `FormLE`. -/
theorem formLE_iff_forall_eval₂_le :
    FormLE E σ₁ σ₂ ↔ σ₁.IsRealOneOne E ∧ σ₂.IsRealOneOne E ∧
      ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
        σ₁.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ≤
          σ₂.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
  rw [formLE_iff, isSemipositive_iff, ← isRealOneOne_iff]
  refine ⟨fun ⟨h₁, hsub, hle⟩ ↦ ⟨h₁, ?_, fun x v ↦ ?_⟩,
    fun ⟨h₁, h₂, hle⟩ ↦ ⟨h₁, h₂.sub h₁, fun x v ↦ ?_⟩⟩
  · simpa only [sub_add_cancel] using hsub.add h₁
  · have h := hle x v; rw [eval₂_sub_form] at h; linarith
  · rw [eval₂_sub_form]; linarith [hle x v]

theorem FormLE.isRealOneOne_left (h : FormLE E σ₁ σ₂) : σ₁.IsRealOneOne E := h.1

theorem FormLE.isRealOneOne_right (h : FormLE E σ₁ σ₂) : σ₂.IsRealOneOne E :=
  (formLE_iff_forall_eval₂_le.mp h).2.1

theorem FormLE.eval₂_le (h : FormLE E σ₁ σ₂) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    σ₁.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ≤
      σ₂.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) :=
  (formLE_iff_forall_eval₂_le.mp h).2.2 x v

theorem IsRealOneOne.formLE_refl (hσ : σ.IsRealOneOne E) : FormLE E σ σ :=
  ⟨hσ, by rw [sub_self]; exact isSemipositive_zero⟩

theorem FormLE.trans (h₁₂ : FormLE E σ₁ σ₂) (h₂₃ : FormLE E σ₂ σ₃) : FormLE E σ₁ σ₃ :=
  ⟨h₁₂.1, by
    have hsplit : σ₃ - σ₁ = (σ₃ - σ₂) + (σ₂ - σ₁) := by abel
    rw [hsplit]; exact h₂₃.2.add h₁₂.2⟩

/-- **Antisymmetry of `FormLE`** via polarization of `g_σ(u, v) = σ(u, J_M v)`. -/
theorem FormLE.eq_of_le_of_le (h₁₂ : FormLE E σ₁ σ₂) (h₂₁ : FormLE E σ₂ σ₁) : σ₁ = σ₂ := by
  rw [← sub_eq_zero]
  refine (h₁₂.isRealOneOne_left.sub h₁₂.isRealOneOne_right).eq_zero_of_forall_eval₂_J_eq_zero
    fun x v ↦ ?_
  rw [eval₂_sub_form]; linarith [h₁₂.eval₂_le x v, h₂₁.eval₂_le x v]

/-- `σ` is semipositive if and only if `0 ≤ σ` in `FormLE`. -/
theorem isSemipositive_iff_formLE_zero : σ.IsSemipositive E ↔ FormLE E 0 σ := by
  rw [formLE_iff, sub_zero]; exact ⟨fun h ↦ ⟨isRealOneOne_zero, h⟩, fun h ↦ h.2⟩

theorem FormLE.add {τ₁ τ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : FormLE E σ₁ σ₂)
    (hτ : FormLE E τ₁ τ₂) : FormLE E (σ₁ + τ₁) (σ₂ + τ₂) :=
  ⟨hσ.1.add hτ.1, by
    have hsplit : (σ₂ + τ₂) - (σ₁ + τ₁) = (σ₂ - σ₁) + (τ₂ - τ₁) := by abel
    rw [hsplit]; exact hσ.2.add hτ.2⟩

theorem FormLE.smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (h : FormLE E σ₁ σ₂) :
    FormLE E (c • σ₁) (c • σ₂) :=
  ⟨h.1.smul c, by rw [← smul_sub]; exact h.2.smul_of_nonneg hc⟩

/-- Any `(1, 1)`-form dominating a Hermitian form in `FormLE` is itself Hermitian. -/
theorem IsHermitian.of_formLE (h₁ : σ₁.IsHermitian E) (hle : FormLE E σ₁ σ₂) :
    σ₂.IsHermitian E := by
  have heq : σ₂ = σ₁ + (σ₂ - σ₁) := (add_sub_cancel σ₁ σ₂).symm
  rw [heq]; exact h₁.add_semipositive hle.2

end RealOneOneAndPositivity

section VolumeAndMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- On a nonempty compact complex manifold of complex dimension `n ≥ 1`, any Hermitian form `σ`
has strictly positive normalized volume `∫_M σ^n / n! > 0` and Monge–Ampère volume `∫_M σ^n > 0`. -/
theorem IsHermitian.mongeAmpereVolume_pos [CompactSpace M] [Nonempty M]
    (hσ : σ.IsHermitian E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n) :
    0 < integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.volumeForm n).1 ∧
      0 < integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.wedgePow n).1 := by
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
  have hvol : 0 < integralTopForm o (σ.volumeForm n).1 :=
    integralTopForm_pos o ((σ.volumeForm n).isSmoothForm.of_le bot_le)
      (isClosed_tsupport _).isCompact (fun x b hb ↦ (hpos_basis x b hb).le)
      ⟨x₀, b₀, bE.orientation_adjustToOrientation _,
        hpos_basis x₀ b₀ (bE.orientation_adjustToOrientation _)⟩
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have heq : (σ.wedgePow n).1 = (n.factorial : ℝ) • (σ.volumeForm n).1 := by
    funext x
    rw [Pi.smul_apply, volumeForm_apply, SmoothForm.wedgePow_apply, smul_smul,
      mul_inv_cancel₀ hfac.ne', one_smul]
  refine ⟨hvol, ?_⟩; rw [heq, integralTopForm_smul]; exact mul_pos hfac hvol

/-- Smooth Riemannian metric `g_σ(u, v) = σ(u, J_M v)` induced by a Hermitian form `σ`. -/
def IsHermitian.toContMDiffRiemannianMetric (hσ : σ.IsHermitian E) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  refine Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    (σ.flatComp (-J).toEndomorphism) ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun x u v ↦ ?_, fun x v hv ↦ ?_⟩)
  · simp only [SmoothTwoForm.flatComp_apply, ContinuousLinearMap.comp_apply,
      SmoothTwoForm.flat_apply, SmoothAlmostComplexStructure.neg_toEndomorphism]
    change σ.eval₂ x (-(J x u)) v = σ.eval₂ x (-(J x v)) u
    rw [eval₂_neg_J_left_of_isRealOneOne hσ.isRealOneOne,
      eval₂_neg_J_left_of_isRealOneOne hσ.isRealOneOne,
      eval₂_apply_J_symm_of_isRealOneOne hσ.isRealOneOne]
  · simp only [SmoothTwoForm.flatComp_apply, ContinuousLinearMap.comp_apply,
      SmoothTwoForm.flat_apply, SmoothAlmostComplexStructure.neg_toEndomorphism]
    change 0 < σ.eval₂ x (-(J x v)) v
    rw [eval₂_neg_J_left_of_isRealOneOne hσ.isRealOneOne]
    exact tames_iff.mp hσ.tames x v hv

@[simp, grind =]
theorem IsHermitian.toContMDiffRiemannianMetric_inner (hσ : σ.IsHermitian E) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    hσ.toContMDiffRiemannianMetric.inner x u v =
      σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  dsimp only [IsHermitian.toContMDiffRiemannianMetric]
  rw [Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner,
    SmoothTwoForm.flatComp_apply, ContinuousLinearMap.comp_apply, SmoothTwoForm.flat_apply,
    SmoothAlmostComplexStructure.neg_toEndomorphism]
  exact eval₂_neg_J_left_of_isRealOneOne hσ.isRealOneOne x u v

/-- Scaling a Hermitian form by `c > 0` rescales its Riemannian metric by `c`. -/
theorem IsHermitian.toContMDiffRiemannianMetric_smul_of_pos (hσ : σ.IsHermitian E) {c : ℝ}
    (hc : 0 < c) :
    (hσ.smul_of_pos hc).toContMDiffRiemannianMetric =
      hσ.toContMDiffRiemannianMetric.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc := by
  ext x u v
  rw [toContMDiffRiemannianMetric_inner, Bundle.ContMDiffRiemannianMetric.rescale_inner,
    toContMDiffRiemannianMetric_inner, SmoothForm.eval₂_smul, smul_eq_mul]

/-- Canonical Borel volume measure on `M` associated to a Hermitian form `σ`. -/
def IsHermitian.hermitianMeasure [MeasurableSpace M] [LindelofSpace M]
    (hσ : σ.IsHermitian E) : Measure M :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  Measure.map WithMetric.ofWithMetric
    (riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric))

/-- Definitional formula for `IsHermitian.hermitianMeasure`. -/
theorem IsHermitian.hermitianMeasure_def [MeasurableSpace M] [LindelofSpace M]
    (hσ : σ.IsHermitian E) :
    hσ.hermitianMeasure =
      have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      Measure.map WithMetric.ofWithMetric
        (riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)) := (rfl)

theorem IsHermitian.hermitianMeasure_congr [MeasurableSpace M] [LindelofSpace M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (h : σ₁ = σ₂) (h₁ : σ₁.IsHermitian E)
    (h₂ : σ₂.IsHermitian E) : h₁.hermitianMeasure = h₂.hermitianMeasure := by subst h; rfl

theorem IsHermitian.hermitianMeasure_univ [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hσ : σ.IsHermitian E) :
    hσ.hermitianMeasure Set.univ =
      have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric) Set.univ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  rw [hermitianMeasure_def,
    Measure.map_apply WithMetric.continuous_ofWithMetric.measurable MeasurableSet.univ,
    Set.preimage_univ]

/-- On a compact complex manifold, the Borel volume measure of a Hermitian fundamental form is
finite. -/
instance IsHermitian.isFiniteMeasure_hermitianMeasure [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] (hσ : σ.IsHermitian E) : IsFiniteMeasure hσ.hermitianMeasure := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact ⟨by rw [hermitianMeasure_univ]; exact measure_lt_top _ _⟩

theorem IsHermitian.hermitianMeasure_univ_ne_top [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] (hσ : σ.IsHermitian E) : hσ.hermitianMeasure Set.univ ≠ ⊤ :=
  measure_ne_top hσ.hermitianMeasure Set.univ

/-- On a nonempty compact complex manifold, the total Hermitian volume is strictly positive. -/
theorem IsHermitian.hermitianMeasure_univ_pos [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [Nonempty M] (hσ : σ.IsHermitian E) :
    0 < hσ.hermitianMeasure Set.univ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : Nonempty (WithMetric hσ.toContMDiffRiemannianMetric) := (WithMetric.equiv _).nonempty
  rw [hermitianMeasure_univ, ← ofReal_riemannianTotalVolume]
  exact ENNReal.ofReal_pos.mpr riemannianTotalVolume_pos

/-- **Compactness dominance for Hermitian forms.** On a compact finite-dimensional complex manifold
`M`, every Hermitian form `σ` dominates every real `(1, 1)`-form `τ` up to a positive constant:
there exists `A > 0` such that `τ ≤ A • σ` and `-A • σ ≤ τ` in `FormLE`. -/
theorem IsHermitian.exists_pos_smul_formLE [CompactSpace M] (hσ : σ.IsHermitian E)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsRealOneOne E) :
    ∃ A : ℝ, 0 < A ∧ FormLE E τ (A • σ) ∧ FormLE E (-A • σ) τ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hlocal : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ A : ℝ, 0 < A ∧ ∀ y ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) y,
        |τ.eval₂ y v (J y v)| ≤ A * σ.eval₂ y v (J y v) := by
    intro x
    set z₀ : E := extChartAt 𝓘(ℝ, E) x x
    obtain ⟨r, hr_pos, hball_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_extChartAt_target x) z₀ (mem_extChartAt_target x)
    have hcb_sub : Metric.closedBall z₀ (r / 2) ⊆ (extChartAt 𝓘(ℝ, E) x).target :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball_sub
    set K : Set (E × E) := Metric.closedBall z₀ (r / 2) ×ˢ Metric.sphere (0 : E) 1
    have hK : IsCompact K := (isCompact_closedBall z₀ (r / 2)).prod (isCompact_sphere (0 : E) 1)
    let L : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
    have hcont_eval (η : SmoothTwoForm 𝓘(ℝ, E) M) :
        ContinuousOn (fun p : E × E ↦ RoughForm.inChartAt η.1 x p.1 ![p.2, L p.2]) K := by
      intro p hp
      have hc1 : ContinuousWithinAt (fun q : E × E ↦ RoughForm.inChartAt η.1 x q.1) K p :=
        ((η.isSmoothForm.continuousOn_inChartAt x).continuousWithinAt (hcb_sub hp.1)).comp
          continuous_fst.continuousWithinAt fun q hq ↦ hcb_sub hq.1
      have hc2 : ContinuousWithinAt (fun q : E × E ↦ (![q.2, L q.2] : Fin 2 → E)) K p := by
        rw [continuousWithinAt_pi]; intro i; fin_cases i
        · exact continuous_snd.continuousWithinAt
        · exact (L.continuous.comp continuous_snd).continuousWithinAt
      exact hc1.eval hc2
    have hchart_src (η : SmoothTwoForm 𝓘(ℝ, E) M) {y : M}
        (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source) (u : E) :
        RoughForm.inChartAt η.1 x (extChartAt 𝓘(ℝ, E) x y) ![u, L u] =
          η.eval₂ y ((tangentSpaceCastModel 𝓘(ℝ, E) y).symm (tangentCoordChange 𝓘(ℝ, E) x y y u))
            (J y ((tangentSpaceCastModel 𝓘(ℝ, E) y).symm
              (tangentCoordChange 𝓘(ℝ, E) x y y u))) := by
      have hy_chart : y ∈ (chartAt E x).source := by simpa only [extChartAt_source] using hy
      rw [RoughForm.inChartAt_chart_apply η.1 x hy, SmoothBundleForm.eval₂_apply]
      congr 1; ext i; fin_cases i
      · rfl
      · change tangentCoordChange 𝓘(ℝ, E) x y y (Complex.I • u) =
            SmoothAlmostComplexStructure.ofComplexManifold E M y
              (tangentCoordChange 𝓘(ℝ, E) x y y u)
        rw [tangentCoordChange_smul ℝ (𝕜' := ℂ) ⟨hy_chart, mem_chart_source E y⟩ Complex.I u,
          SmoothAlmostComplexStructure.ofComplexManifold_apply]
    by_cases hE : Nontrivial E
    · have hKne : K.Nonempty := (Metric.nonempty_closedBall.mpr (half_pos hr_pos).le).prod
        (NormedSpace.sphere_nonempty.mpr zero_le_one)
      obtain ⟨p₀, hp₀, hp₀_min⟩ := hK.exists_isMinOn hKne (hcont_eval σ)
      have hp₀_pos : 0 < RoughForm.inChartAt σ.1 x p₀.1 ![p₀.2, L p₀.2] := by
        have hzt : p₀.1 ∈ (extChartAt 𝓘(ℝ, E) x).target := hcb_sub hp₀.1
        set y₀ : M := (extChartAt 𝓘(ℝ, E) x).symm p₀.1
        have hy₀ : y₀ ∈ (extChartAt 𝓘(ℝ, E) x).source := (extChartAt 𝓘(ℝ, E) x).map_target hzt
        rw [← (extChartAt 𝓘(ℝ, E) x).right_inv hzt, hchart_src σ hy₀ p₀.2]
        have hu_ne : p₀.2 ≠ 0 := ne_zero_of_mem_unit_sphere ⟨p₀.2, hp₀.2⟩
        exact tames_iff.mp hσ.tames y₀ _ fun h0 ↦ hu_ne <| by
          have h0' : tangentCoordChange 𝓘(ℝ, E) x y₀ y₀ p₀.2 = 0 := by
            simpa using congrArg (tangentSpaceCastModel 𝓘(ℝ, E) y₀) h0
          have hinv : tangentCoordChange 𝓘(ℝ, E) y₀ x y₀
              (tangentCoordChange 𝓘(ℝ, E) x y₀ y₀ p₀.2) = p₀.2 := by
            rw [tangentCoordChange_comp ⟨⟨hy₀, mem_extChartAt_source y₀⟩, hy₀⟩,
              tangentCoordChange_self hy₀]
          rw [← hinv, h0', map_zero]
      obtain ⟨Mτ, hMτ⟩ := hK.exists_bound_of_continuousOn (hcont_eval τ)
      set c₀ := RoughForm.inChartAt σ.1 x p₀.1 ![p₀.2, L p₀.2]
      set A := max 1 (|Mτ| / c₀ + 1)
      have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨(extChartAt 𝓘(ℝ, E) x).source ∩ (extChartAt 𝓘(ℝ, E) x) ⁻¹' Metric.ball z₀ (r / 2),
        (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
          Metric.isOpen_ball,
        ⟨mem_extChartAt_source x, Metric.mem_ball_self (half_pos hr_pos)⟩, A, hA_pos,
        fun y hy v ↦ ?_⟩
      by_cases hv : v = 0
      · subst hv; simp
      · set z : E := extChartAt 𝓘(ℝ, E) x y
        set w : E := tangentCoordChange 𝓘(ℝ, E) y x y (tangentSpaceCastModel 𝓘(ℝ, E) y v)
        have hsymm_w :
            (tangentSpaceCastModel 𝓘(ℝ, E) y).symm (tangentCoordChange 𝓘(ℝ, E) x y y w) = v :=
          (tangentSpaceCastModel 𝓘(ℝ, E) y).injective <| by
            rw [ContinuousLinearEquiv.apply_symm_apply]; dsimp only [w]
            rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy.1⟩, mem_extChartAt_source y⟩,
              tangentCoordChange_self (mem_extChartAt_source y)]
        have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr fun hw0 ↦ hv <| by
          rw [← hsymm_w, hw0, map_zero, map_zero]
        set u : E := ‖w‖⁻¹ • w
        have hpK : (z, u) ∈ K := ⟨Metric.ball_subset_closedBall hy.2, by simp [u, norm_smul, hnw]⟩
        have hscale (η : SmoothTwoForm 𝓘(ℝ, E) M) :
            η.eval₂ y v (J y v) = ‖w‖ ^ 2 * RoughForm.inChartAt η.1 x z ![u, L u] := by
          have hw_eq : w = ‖w‖ • u := by rw [smul_smul, mul_inv_cancel₀ hnw, one_smul]
          have hvec : ![w, L w] = fun i ↦ ‖w‖ • ![u, L u] i := by
            ext i; fin_cases i
            · exact hw_eq
            · change L w = ‖w‖ • L u; rw [← map_smul, ← hw_eq]
          have h1 := hchart_src η hy.1 w; rw [hsymm_w] at h1
          rw [← h1, hvec, (RoughForm.inChartAt η.1 x z).map_smul_univ, smul_eq_mul, Fin.prod_const]
        rw [hscale τ, hscale σ, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
        have hτ_le : |RoughForm.inChartAt τ.1 x z ![u, L u]| ≤ |Mτ| :=
          (Real.norm_eq_abs _ ▸ hMτ (z, u) hpK).trans (le_abs_self Mτ)
        have hmul : |Mτ| ≤ A * RoughForm.inChartAt σ.1 x z ![u, L u] :=
          calc |Mτ| = (|Mτ| / c₀) * c₀ := (div_mul_cancel₀ _ hp₀_pos.ne').symm
            _ ≤ A * c₀ := mul_le_mul_of_nonneg_right
                ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) hp₀_pos.le
            _ ≤ A * RoughForm.inChartAt σ.1 x z ![u, L u] :=
                mul_le_mul_of_nonneg_left (hp₀_min hpK) hA_pos.le
        calc ‖w‖ ^ 2 * |RoughForm.inChartAt τ.1 x z ![u, L u]|
            ≤ ‖w‖ ^ 2 * |Mτ| := mul_le_mul_of_nonneg_left hτ_le (sq_nonneg _)
          _ ≤ ‖w‖ ^ 2 * (A * RoughForm.inChartAt σ.1 x z ![u, L u]) :=
              mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
          _ = A * (‖w‖ ^ 2 * RoughForm.inChartAt σ.1 x z ![u, L u]) := by ring
    · rw [not_nontrivial_iff_subsingleton] at hE
      refine ⟨Set.univ, isOpen_univ, mem_univ x, 1, zero_lt_one, fun y _ v ↦ ?_⟩
      have hv0 : v = 0 := (tangentSpaceCastModel 𝓘(ℝ, E) y).injective (Subsingleton.elim _ _)
      subst hv0; simp
  choose U hU_open hxU A hA_pos hA_bound using hlocal
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open fun x _ ↦
    mem_iUnion.mpr ⟨x, hxU x⟩
  let A_tot : ℝ := 1 + ∑ x ∈ s, A x
  have hAtot_pos : 0 < A_tot :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun x _ ↦ (hA_pos x).le)
  have hpoint (y : M) (v : TangentSpace 𝓘(ℝ, E) y) :
      |τ.eval₂ y v (J y v)| ≤ A_tot * σ.eval₂ y v (J y v) := by
    obtain ⟨x, hxs, hyU⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    have hAx_le : A x ≤ A_tot := by linarith [Finset.single_le_sum (fun z _ ↦ (hA_pos z).le) hxs]
    exact (hA_bound x y hyU v).trans
      (mul_le_mul_of_nonneg_right hAx_le (hσ.isSemipositive.eval₂_nonneg y v))
  refine ⟨A_tot, hAtot_pos,
    formLE_iff_forall_eval₂_le.mpr ⟨hτ, hσ.isRealOneOne.smul A_tot, fun y v ↦ ?_⟩,
    formLE_iff_forall_eval₂_le.mpr ⟨hσ.isRealOneOne.smul (-A_tot), hτ, fun y v ↦ ?_⟩⟩
  · rw [SmoothForm.eval₂_smul, smul_eq_mul]; exact (le_abs_self _).trans (hpoint y v)
  · rw [SmoothForm.eval₂_smul, smul_eq_mul, neg_mul]
    exact neg_le.mp ((neg_le_abs _).trans (hpoint y v))

end VolumeAndMetric

section Gauduchon

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A smooth real `2`-form `σ` on a complex manifold `M` of complex dimension `n`
(`Module.finrank ℂ E = n`) is a **Gauduchon form** when `σ` is Hermitian and `d d^c (σ^{n-1}) = 0`.
-/
def IsGauduchon {n : ℕ} (hn : Module.finrank ℂ E = n) (σ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  have := hn
  σ.IsHermitian E ∧
    mextDerivₗ 𝓘(ℝ, E) (2 * (n - 1) + 1)
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dC
        (SmoothForm.mapCoeff Complex.ofRealCLM (σ.wedgePow (n - 1)))) = 0

variable {E} {n : ℕ} {hn : Module.finrank ℂ E = n} {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Definitional characterization of `SmoothTwoForm.IsGauduchon`. -/
theorem isGauduchon_def (hn : Module.finrank ℂ E = n) (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsGauduchon E hn ↔
      σ.IsHermitian E ∧
        mextDerivₗ 𝓘(ℝ, E) (2 * (n - 1) + 1)
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dC
            (SmoothForm.mapCoeff Complex.ofRealCLM (σ.wedgePow (n - 1)))) = 0 := by rfl

@[simp, grind =]
theorem isGauduchon_iff :
    σ.IsGauduchon E hn ↔
      σ.IsHermitian E ∧
        mextDerivₗ 𝓘(ℝ, E) (2 * (n - 1) + 1)
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dC
            (SmoothForm.mapCoeff Complex.ofRealCLM (σ.wedgePow (n - 1)))) = 0 := by rfl

theorem IsGauduchon.isHermitian (hσ : σ.IsGauduchon E hn) : σ.IsHermitian E := hσ.1

private lemma d_dC_mapCoeff_of_mextDerivₗ_eq_zero {k : ℕ} {α : SmoothForm 𝓘(ℝ, E) M ℝ k}
    (hα : mextDerivₗ 𝓘(ℝ, E) k α = 0) :
    mextDerivₗ 𝓘(ℝ, E) (k + 1)
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dC
        (SmoothForm.mapCoeff Complex.ofRealCLM α)) = 0 := by
  have hmap : mextDerivₗ 𝓘(ℝ, E) k (SmoothForm.mapCoeff Complex.ofRealCLM α) = 0 := by
    rw [SmoothForm.mextDerivₗ_mapCoeff, hα, map_zero]
  have hdc := SmoothAlmostComplexStructure.dC_mextDerivₗ_ofComplexManifold
    (SmoothForm.mapCoeff Complex.ofRealCLM α)
  rw [hmap, map_zero] at hdc; exact neg_eq_zero.mp hdc.symm

/-- Every Kähler form on a complex manifold of complex dimension `n` is Gauduchon. -/
theorem IsKahler.isGauduchon [FiniteDimensional ℂ E] (hn : Module.finrank ℂ E = n)
    (hσ : σ.IsKahlerForm E) :
    σ.IsGauduchon E hn :=
  (isGauduchon_iff).mpr ⟨hσ.isHermitian, d_dC_mapCoeff_of_mextDerivₗ_eq_zero <|
    (mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, E) (σ.wedgePow (n - 1))).mp
      (SmoothForm.wedgePow_mem_closedForms
        ((mem_closedForms 𝓘(ℝ, E) σ).mpr (σ.isClosed_def.mp hσ.isClosed)) (n - 1))⟩

/-- Scaling a Gauduchon form by `c > 0` preserves the Gauduchon condition. -/
theorem IsGauduchon.smul_of_pos {c : ℝ} (hc : 0 < c) (hσ : σ.IsGauduchon E hn) :
    (c • σ).IsGauduchon E hn := by
  rw [isGauduchon_iff] at hσ ⊢
  refine ⟨hσ.1.smul_of_pos hc, ?_⟩
  have hpow : (c • σ).wedgePow (n - 1) = (c ^ (n - 1)) • σ.wedgePow (n - 1) := by
    ext x v
    simp only [SmoothForm.smul_toRoughForm, Pi.smul_apply, SmoothForm.wedgePow_apply,
      ContinuousAlternatingMap.wedgePow_smul]
  rw [hpow, map_smul, LinearMap.map_smul_of_tower, SmoothForm.mextDerivₗ_smul, hσ.2, smul_zero]

/-- On any complex curve (`Module.finrank ℂ E = 1`), every Hermitian form is Gauduchon. -/
theorem IsHermitian.isGauduchon_of_finrank_eq_one (hn : Module.finrank ℂ E = 1)
    (hσ : σ.IsHermitian E) : σ.IsGauduchon E hn :=
  (isGauduchon_iff).mpr ⟨hσ, by
    simpa using d_dC_mapCoeff_of_mextDerivₗ_eq_zero
      ((mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, E) (σ.wedgePow 0)).mp <|
        (mem_closedForms_zero_iff 𝓘(ℝ, E) (σ.wedgePow 0)).mpr <|
          IsLocallyConstant.of_constant _ fun _ _ ↦ by simp)⟩

end Gauduchon

end SmoothTwoForm

section Witnesses

/-- `complexPlaneKahlerForm` is Hermitian on `ℂ`. -/
theorem isHermitian_complexPlaneKahlerForm : complexPlaneKahlerForm.IsHermitian ℂ :=
  isKahler_complexPlaneKahlerForm.isHermitian

/-- `complexPlaneKahlerForm` is semipositive on `ℂ`. -/
theorem isSemipositive_complexPlaneKahlerForm : complexPlaneKahlerForm.IsSemipositive ℂ :=
  isHermitian_complexPlaneKahlerForm.isSemipositive

/-- `complexPlaneKahlerForm` is Gauduchon on `ℂ`. -/
theorem isGauduchon_complexPlaneKahlerForm :
    complexPlaneKahlerForm.IsGauduchon ℂ (Module.finrank_self ℂ) :=
  isKahler_complexPlaneKahlerForm.isGauduchon (Module.finrank_self ℂ)

/-- The zero `2`-form on `ℂ` is `IsRealOneOne` and semipositive, but not Hermitian. -/
theorem isSemipositive_and_not_isHermitian_zero_complex :
    (0 : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ).IsRealOneOne ℂ ∧
      (0 : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ).IsSemipositive ℂ ∧
      ¬ (0 : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ).IsHermitian ℂ := by
  refine ⟨SmoothTwoForm.isRealOneOne_zero, SmoothTwoForm.isSemipositive_zero, fun h ↦ ?_⟩
  let v₁ : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := (NormedSpace.fromTangentSpace (0 : ℂ)).symm 1
  have hpos := SmoothTwoForm.tames_iff.mp h.tames (0 : ℂ) v₁ fun h0 ↦ one_ne_zero <| by
    simpa only [v₁, ContinuousLinearEquiv.apply_symm_apply, map_zero] using
      congrArg (NormedSpace.fromTangentSpace (0 : ℂ)) h0
  simp at hpos

/-- `-complexPlaneKahlerForm` is a real `(1, 1)`-form on `ℂ`, yet is neither semipositive nor
Hermitian. -/
theorem isRealOneOne_and_not_isSemipositive_neg_complexPlaneKahlerForm :
    (-complexPlaneKahlerForm).IsRealOneOne ℂ ∧
      ¬ (-complexPlaneKahlerForm).IsSemipositive ℂ ∧
      ¬ (-complexPlaneKahlerForm).IsHermitian ℂ := by
  refine ⟨isHermitian_complexPlaneKahlerForm.isRealOneOne.neg, fun h ↦ ?_, fun h ↦ ?_⟩
  · let v₁ : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := (NormedSpace.fromTangentSpace (0 : ℂ)).symm 1
    have hge := h.eval₂_nonneg (0 : ℂ) v₁
    have hv1_eq : @id ℂ v₁ = 1 :=
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (0 : ℂ) v₁).symm.trans
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).apply_symm_apply 1)
    have hJv₁ : NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ (0 : ℂ) v₁) = Complex.I :=
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (0 : ℂ) _).trans
        ((SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) (0 : ℂ) v₁).trans
          (by change Complex.I • @id ℂ v₁ = Complex.I; rw [hv1_eq, smul_eq_mul, mul_one]))
    rw [SmoothBundleForm.eval₂_neg, complexPlaneKahlerForm_eval₂, hJv₁,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).apply_symm_apply] at hge
    simp at hge; linarith
  · exact not_isKahler_neg_complexPlaneKahlerForm.2.2
      (SmoothTwoForm.isKahler_iff_isClosed_and_isHermitian.mpr
        ⟨isKahler_complexPlaneKahlerForm.isClosed.neg, h⟩)

/-- Standard Euclidean Kähler form `dx₁ ∧ dy₁ + dx₂ ∧ dy₂` on `ℂ × ℂ`. -/
def complexTwoSpaceStdKahlerForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff complexPlaneKahlerForm +
    SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff complexPlaneKahlerForm

/-- Smooth conformal weight `p ↦ 1 + |p.1|²` on `ℂ × ℂ`. -/
def complexTwoSpaceWeight : C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p ↦ 1 + (p.1.re * p.1.re + p.1.im * p.1.im),
    (contDiff_const.add
      (((Complex.reCLM.contDiff.comp contDiff_fst).mul
          (Complex.reCLM.contDiff.comp contDiff_fst)).add
        ((Complex.imCLM.contDiff.comp contDiff_fst).mul
          (Complex.imCLM.contDiff.comp contDiff_fst)))).contMDiff⟩

@[simp]
theorem complexTwoSpaceWeight_apply (p : ℂ × ℂ) :
    complexTwoSpaceWeight p = 1 + (p.1.re * p.1.re + p.1.im * p.1.im) := by rfl

/-- Conformally rescaled two-form `(1 + |z₁|²) (dx₁ ∧ dy₁ + dx₂ ∧ dy₂)` on `ℂ × ℂ`, which is
Hermitian everywhere yet fails `d`-closedness. -/
def complexTwoSpaceNonKahlerHermitianForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  SmoothForm.funSMulₗ complexTwoSpaceWeight complexTwoSpaceStdKahlerForm

/-- **Strict separation of `IsHermitian` and `IsKahler` on `ℂ × ℂ`**:
`complexTwoSpaceNonKahlerHermitianForm` is Hermitian on `ℂ × ℂ` but not Kähler. -/
theorem isHermitian_and_not_isKahler_complexTwoSpaceNonKahlerHermitianForm :
    complexTwoSpaceNonKahlerHermitianForm.IsHermitian (ℂ × ℂ) ∧
      ¬ complexTwoSpaceNonKahlerHermitianForm.IsKahlerForm (ℂ × ℂ) := by
  have hfst_eval (p : ℂ × ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
      (SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff
          complexPlaneKahlerForm).eval₂ p v w =
        (NormedSpace.fromTangentSpace p v).1.re * (NormedSpace.fromTangentSpace p w).1.im -
          (NormedSpace.fromTangentSpace p v).1.im * (NormedSpace.fromTangentSpace p w).1.re := by
    rw [SmoothForm.eval₂_mpullback, complexPlaneKahlerForm_eval₂]
    have hmf (u : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
        NormedSpace.fromTangentSpace p.1 (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.fst p u) =
          (NormedSpace.fromTangentSpace p u).1 := by
      rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
        mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv]; rfl
    rw [hmf, hmf]
  have hsnd_eval (p : ℂ × ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
      (SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff
          complexPlaneKahlerForm).eval₂ p v w =
        (NormedSpace.fromTangentSpace p v).2.re * (NormedSpace.fromTangentSpace p w).2.im -
          (NormedSpace.fromTangentSpace p v).2.im * (NormedSpace.fromTangentSpace p w).2.re := by
    rw [SmoothForm.eval₂_mpullback, complexPlaneKahlerForm_eval₂]
    have hmf (u : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
        NormedSpace.fromTangentSpace p.2 (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.snd p u) =
          (NormedSpace.fromTangentSpace p u).2 := by
      rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
        mfderiv_eq_fderiv, hasFDerivAt_snd.fderiv]; rfl
    rw [hmf, hmf]
  have hstd_inv : complexTwoSpaceStdKahlerForm.IsRealOneOne (ℂ × ℂ) :=
    (SmoothTwoForm.IsRealOneOne.mpullback_of_holomorphic
      (contDiff_fst (𝕜 := ℂ)).contMDiff isHermitian_complexPlaneKahlerForm.isRealOneOne).add
      (SmoothTwoForm.IsRealOneOne.mpullback_of_holomorphic
        (contDiff_snd (𝕜 := ℂ)).contMDiff isHermitian_complexPlaneKahlerForm.isRealOneOne)
  have hJ_prod (p : ℂ × ℂ) (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
      NormedSpace.fromTangentSpace p
          (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) p v) =
        Complex.I • NormedSpace.fromTangentSpace p v :=
    (NormedSpace.fromTangentSpace_apply p _).trans
      ((SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) (M := ℂ × ℂ) p v).trans
        (congrArg (Complex.I • ·) (NormedSpace.fromTangentSpace_apply p v).symm))
  have hw_pos (p : ℂ × ℂ) : 0 < complexTwoSpaceWeight p :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (add_nonneg (mul_self_nonneg p.1.re) (mul_self_nonneg p.1.im))
  refine ⟨⟨SmoothTwoForm.invariant_iff.mpr fun p v w ↦ ?_,
      SmoothTwoForm.tames_iff.mpr fun p v hv ↦ ?_⟩, fun hkah ↦ ?_⟩
  · simp only [complexTwoSpaceNonKahlerHermitianForm, SmoothBundleForm.eval₂_apply,
      SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
      SmoothTwoForm.invariant_iff.mp hstd_inv p v w]
  · simp only [complexTwoSpaceNonKahlerHermitianForm, SmoothBundleForm.eval₂_apply,
      SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [← SmoothBundleForm.eval₂_apply, complexTwoSpaceStdKahlerForm, SmoothBundleForm.eval₂_add,
      hfst_eval, hsnd_eval, hJ_prod]
    set u : ℂ × ℂ := NormedSpace.fromTangentSpace p v
    have hu : u ≠ 0 := fun h0 ↦ hv ((NormedSpace.fromTangentSpace p).injective
      (h0.trans (map_zero _).symm))
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    have hsq : 0 < Complex.normSq u.1 + Complex.normSq u.2 := by
      rcases not_and_or.mp (mt Prod.ext_iff.mpr hu) with h1 | h2
      · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h1) (Complex.normSq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h2)
    rw [Complex.normSq_apply, Complex.normSq_apply] at hsq
    exact mul_pos (hw_pos p) (by linarith)
  · let p₀ : ℂ × ℂ := (1, 0); let e₁ : ℂ × ℂ := (1, 0)
    let e₂ : ℂ × ℂ := (0, 1); let e₃ : ℂ × ℂ := (0, Complex.I)
    let Ω : (ℂ × ℂ) → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ := complexTwoSpaceNonKahlerHermitianForm.1
    have hdΩ : Differentiable ℝ Ω :=
      (isSmoothForm_modelSpace_iff.1
        complexTwoSpaceNonKahlerHermitianForm.isSmoothForm).differentiable (by simp)
    have hd0 : extDeriv Ω p₀ ![e₁, e₂, e₃] = 0 := by
      have h0 := (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).mp hkah.isClosed p₀
      rw [← mextDeriv_eq_extDeriv complexTwoSpaceNonKahlerHermitianForm.1 p₀, h0]; rfl
    have hd_eq := extDeriv_apply (hdΩ p₀) ![e₁, e₂, e₃]
    rw [hd0, Fin.sum_univ_three] at hd_eq
    have h₀ : Fin.removeNth 0 ![e₁, e₂, e₃] = ![e₂, e₃] := by funext i; fin_cases i <;> rfl
    have h₁ : Fin.removeNth 1 ![e₁, e₂, e₃] = ![e₁, e₃] := by funext i; fin_cases i <;> rfl
    have h₂ : Fin.removeNth 2 ![e₁, e₂, e₃] = ![e₁, e₂] := by funext i; fin_cases i <;> rfl
    simp only [h₀, h₁, h₂, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
      neg_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, even_two, Even.neg_pow, one_pow] at hd_eq
    have hpair (q a b : ℂ × ℂ) :
        Ω q ![a, b] = complexTwoSpaceWeight q *
          ((a.1.re * b.1.im - a.1.im * b.1.re) + (a.2.re * b.2.im - a.2.im * b.2.re)) := by
      have hvec : (![a, b] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℂ) q) =
          ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm a,
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm b] := by
        ext i; fin_cases i
        · exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) q a).symm
        · exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) q b).symm
      change (SmoothForm.funSMulₗ complexTwoSpaceWeight complexTwoSpaceStdKahlerForm).1 q
        (![a, b] : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℂ) q) = _
      rw [SmoothForm.coe_funSMulₗ, hvec, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        ← SmoothBundleForm.eval₂_apply, complexTwoSpaceStdKahlerForm, SmoothBundleForm.eval₂_add,
        hfst_eval, hsnd_eval, (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).apply_symm_apply,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).apply_symm_apply]
    have hval23 : (fun q : ℂ × ℂ ↦ Ω q ![e₂, e₃]) =
        fun q : ℂ × ℂ ↦ 1 + (q.1.re * q.1.re + q.1.im * q.1.im) := by
      funext q; rw [hpair, complexTwoSpaceWeight_apply]; simp [e₂, e₃]
    have hval0 (b : ℂ × ℂ) (hb : b.1 = 0) :
        (fun q : ℂ × ℂ ↦ Ω q ![e₁, b]) = Function.const (ℂ × ℂ) 0 := by
      funext q; rw [hpair]; simp [e₁, hb]
    rw [hval23, hval0 e₃ rfl, hval0 e₂ rfl, fderiv_const] at hd_eq
    have hre : HasFDerivAt (fun q : ℂ × ℂ ↦ q.1.re)
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p₀ :=
      (Complex.reCLM.hasFDerivAt (x := p₀.1)).comp p₀ hasFDerivAt_fst
    have him : HasFDerivAt (fun q : ℂ × ℂ ↦ q.1.im)
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p₀ :=
      (Complex.imCLM.hasFDerivAt (x := p₀.1)).comp p₀ hasFDerivAt_fst
    rw [((hasFDerivAt_const (1 : ℝ) p₀).fun_add
      ((hre.fun_mul hre).fun_add (him.fun_mul him))).fderiv] at hd_eq
    simp [p₀, e₁] at hd_eq; linarith

/-- Summary of `[Nontrivial]` positive and negative witnesses for `IsRealOneOne`,
`IsSemipositive`, `IsHermitian`, `IsGauduchon`, and `IsKahler` across `ℂ` and `ℂ × ℂ`. -/
theorem exists_nontrivial_hermitian_and_gauduchon_witnesses :
    Nontrivial ℂ ∧ Nontrivial (ℂ × ℂ) ∧
      (∃ σ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ, σ.IsGauduchon ℂ (Module.finrank_self ℂ)) ∧
      (∃ σ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ, σ.IsSemipositive ℂ ∧ ¬ σ.IsHermitian ℂ) ∧
      (∃ σ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ, σ.IsRealOneOne ℂ ∧ ¬ σ.IsSemipositive ℂ) ∧
      (∃ σ : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ),
        σ.IsHermitian (ℂ × ℂ) ∧ ¬ σ.IsKahlerForm (ℂ × ℂ)) :=
  ⟨inferInstance, inferInstance,
    ⟨complexPlaneKahlerForm, isGauduchon_complexPlaneKahlerForm⟩,
    ⟨0, isSemipositive_and_not_isHermitian_zero_complex.2⟩,
    ⟨-complexPlaneKahlerForm, isRealOneOne_and_not_isSemipositive_neg_complexPlaneKahlerForm.1,
      isRealOneOne_and_not_isSemipositive_neg_complexPlaneKahlerForm.2.1⟩,
    ⟨complexTwoSpaceNonKahlerHermitianForm,
      isHermitian_and_not_isKahler_complexTwoSpaceNonKahlerHermitianForm⟩⟩

end Witnesses

end TauCeti

end
