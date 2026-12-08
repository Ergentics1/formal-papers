/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.RicciPotential
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Top-Form Integration, Kähler `WithMetric` Volume, and Laplacian

Under standard Lean axioms, analytic bridge for the Bando–Mabuchi continuity method:
1. Agreement of oriented top-form integration against `riemannianVolumeForm` with Bochner
   integration against `riemannianVolume`, and specialization to `WithMetric` Kähler copies.
2. Coordinate-free identification of `realIDelDelBar` with the `J`-invariant part of the
   Riemannian Hessian and half the Laplace–Beltrami operator `Δ_σ`, plus the unitary basis
   norm-squared formula for the Kähler gradient.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

/-! ### Part 1: Oriented top-form integration equals Riemannian volume integration -/

section TopFormMeasureBridge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

private lemma isSmoothForm_zero_smul_riemannianVolumeForm
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (o : Manifold.Orientation I M (Fin m)) {f : M → ℝ} (hf : Continuous f) :
    IsSmoothForm I 0 (fun x ↦ f x • riemannianVolumeForm o x) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  have hvol : IsSmoothForm I 0 (riemannianVolumeForm o) := by
    have : IsManifold I ((0 : WithTop ℕ∞) + 1) M := by
      simpa using (inferInstance : IsManifold I 1 M)
    exact isSmoothForm_riemannianVolumeForm (n := 0) o
  have hv := (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp hvol) x v
  have hf' : ContMDiffAt I 𝓘(ℝ) 0 f x := (contMDiff_zero_iff.mpr hf).contMDiffAt
  refine (hf'.mul hv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [ContinuousAlternatingMap.smul_apply, smul_eq_mul]

private lemma signedInChartAt_smul_riemannianVolumeForm
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (l : Manifold.OrientationLift I M (Fin m))
    (e_idx : Fin (Module.finrank ℝ E) ≃ Fin m)
    (hl : l.modelOrientation = ((Module.finBasis ℝ E).reindex e_idx).orientation)
    (f : M → ℝ) (α : M) {x : M} (hx : x ∈ (extChartAt I α).source) :
    let o := Manifold.Orientation.mk l
    let b := (Module.finBasis ℝ E).reindex e_idx
    RoughForm.signedInChartAt (fun z ↦ f z • riemannianVolumeForm o z) b α
        (fun z ↦ l.signAt α z) (extChartAt I α x) =
      chartVolumeDensity (I := I) α x * f x := by
  intro o b
  have hx_src : x ∈ (chartAt H α).source := by rwa [extChartAt_source] at hx
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx_src
  rw [RoughForm.signedInChartAt_apply_of_mem_source _ _ _ _ hx,
    ← RoughForm.inCoordinates_eq_inChartAt _ hx]
  simp only [ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) α),
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousLinearMap.id_apply]
  have hframe : ⇑((trivializationAt E (TangentSpace I) α).symmL ℝ x) ∘ ⇑b =
      (trivializationAt E (TangentSpace I) α).basisAt b hx_base := by
    funext i
    rw [Function.comp_apply, Trivialization.symmL_apply _ hx_base, Trivialization.basisAt,
      Module.Basis.map_apply, Trivialization.linearEquivAt_symm_apply]
  rw [hframe, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  let _ := o.fact_finrank_tangentSpace x
  set e := trivializationAt E (TangentSpace I) α
  have hdet : (Matrix.gram ℝ (e.basisAt b hx_base)).det =
      (Riemannian.Tensor.chartGramMatrix (I := I) α x).det := by
    rw [Riemannian.Tensor.gram_basisAt_finBasis_reindex, Matrix.det_submatrix_equiv_self]
  have hor_iff : (e.basisAt b hx_base).orientation = o.orientationAt x ↔
      b.orientation = e.mapOrientation (Fin m) hx_base (o.orientationAt x) := by
    rw [Trivialization.basisAt, Module.Basis.orientation_map, Trivialization.mapOrientation_apply,
      ← Orientation.map_symm, Equiv.symm_apply_eq]
  have hmap : e.mapOrientation (Fin m) hx_base (o.orientationAt x) =
      l.chartOrientation α ⟨x, hx_src⟩ := by
    simpa only [o, Manifold.Orientation.orientationAt_mk] using
      l.mapOrientation_orientationAt hx_src
  rw [riemannianVolumeForm_apply, chartVolumeDensity_def, ← hdet, l.signAt_of_mem hx_src]
  rcases Int.units_eq_one_or (l.sign α ⟨x, hx_src⟩) with hs | hs
  · have hor : (e.basisAt b hx_base).orientation = o.orientationAt x := by
      rw [hor_iff, hmap, l.chartOrientation_eq_ite, hs]
      simp only [↓reduceIte, hl]
      rfl
    rw [hs, (o.orientationAt x).volumeForm_apply_eq_sqrt_det_gram _ hor]
    simp [mul_comm]
  · have hor : (e.basisAt b hx_base).orientation ≠ o.orientationAt x := by
      rw [ne_eq, hor_iff, hmap, l.chartOrientation_eq_ite, hs, hl]
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [hne, ↓reduceIte]
      exact Module.Ray.ne_neg_self b.orientation
    rw [hs, (o.orientationAt x).volumeForm_apply_eq_neg_sqrt_det_gram _ hor]
    simp [mul_comm]

/-- **Top-form integral of `f • dV_g` equals Bochner integral against `riemannianVolume`**:
on any compact oriented manifold with a continuous Riemannian metric, integrating `f • dV_g`
as a top differential form coincides with the Riemannian volume integral of `f`. -/
theorem integralTopForm_smul_riemannianVolumeForm [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (o : Manifold.Orientation I M (Fin m)) {f : M → ℝ} (hf : Continuous f) :
    integralTopForm o (fun x ↦ f x • riemannianVolumeForm o x) =
      ∫ x, f x ∂riemannianVolume I M := by
  have hm : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
  let e_idx : Fin (Module.finrank ℝ E) ≃ Fin m := finCongr hm
  let b : Module.Basis (Fin m) ℝ E := (Module.finBasis ℝ E).reindex e_idx
  obtain ⟨l, rfl, hl⟩ := o.exists_lift_modelOrientation_eq b.orientation
  obtain ⟨r, α, s, hcm, hsub, hdisj, hcover, hform⟩ :=
    exists_chart_partition_integralTopForm l b
  let φ : RoughForm I M ℝ m := fun x ↦ f x • riemannianVolumeForm (Manifold.Orientation.mk l) x
  have hsm : IsSmoothForm I 0 φ := isSmoothForm_zero_smul_riemannianVolumeForm _ hf
  have hint_top : IntegrableTopForm φ := hsm.integrableTopForm (isCompact_univ.of_isClosed_subset
    (isClosed_tsupport _) (subset_univ _)) b
  have hsign : (Orientation.signBasis l.modelOrientation b : ℝ) = 1 := by
    rw [hl, Orientation.signBasis_orientation]; simp
  rw [hform φ hint_top, hsign, one_mul]
  have hs_meas : ∀ i, MeasurableSet (s i) := fun i ↦ by
    have hcm_i : MeasurableSet ((extChartAt I (α i)) '' s i) := by
      have h1 := (isChartMeasurable_iff (s i)).mp (hcm i) (α i)
      rwa [inter_eq_right.mpr (hsub i)] at h1
    have heq : s i = (extChartAt I (α i)).source ∩
        (extChartAt I (α i)) ⁻¹' ((extChartAt I (α i)) '' s i) := by
      ext x
      constructor
      · intro hx; exact ⟨hsub i hx, ⟨x, hx, rfl⟩⟩
      · rintro ⟨hx_src, ⟨y, hy, hyx⟩⟩
        have hxy : y = x := (extChartAt I (α i)).injOn (hsub i hy) hx_src hyx
        rwa [← hxy]
    rw [heq]
    have hopen : IsOpen (extChartAt I (α i)).source := isOpen_extChartAt_source (α i)
    have hcont : ContinuousOn (extChartAt I (α i)) (extChartAt I (α i)).source :=
      continuousOn_extChartAt (α i)
    have hsub_meas : Measurable (fun z : (extChartAt I (α i)).source ↦ extChartAt I (α i) z) :=
      hcont.domRestrict.measurable
    have hpre : MeasurableSet
        (Subtype.val '' ((fun z : (extChartAt I (α i)).source ↦ extChartAt I (α i) z) ⁻¹'
          ((extChartAt I (α i)) '' s i))) :=
      (MeasurableEmbedding.subtype_coe hopen.measurableSet).measurableSet_image.mpr
        (hsub_meas hcm_i)
    convert hpre using 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy⟩⟩
  have hpiece : ∀ i,
      ∫ y in (extChartAt I (α i)) '' s i,
          φ.signedInChartAt b (α i) (fun x ↦ l.signAt (α i) x) y ∂b.addHaar =
        ∫ x in s i, f x ∂riemannianVolume I M := fun i ↦ by
    have hsub' : s i ⊆ (chartAt H (α i)).source := by
      simpa only [extChartAt_source] using hsub i
    rw [setIntegral_riemannianVolume_of_subset hsub' (hs_meas i) f]
    have hhaar : b.addHaar = (Module.finBasis ℝ E).addHaar := Module.Basis.addHaar_reindex _ _
    rw [hhaar]
    have himg_meas : MeasurableSet ((extChartAt I (α i)) '' s i) := by
      have h1 := (isChartMeasurable_iff (s i)).mp (hcm i) (α i)
      rwa [inter_eq_right.mpr (hsub i)] at h1
    refine setIntegral_congr_fun himg_meas fun y hy ↦ ?_
    rcases hy with ⟨x, hx, rfl⟩
    have hx_src : x ∈ (extChartAt I (α i)).source := hsub i hx
    rw [(extChartAt I (α i)).left_inv hx_src, smul_eq_mul]
    exact signedInChartAt_smul_riemannianVolumeForm l e_idx hl f (α i) hx_src
  simp_rw [hpiece]
  have hf_int : Integrable f (riemannianVolume I M) := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  rw [← integral_biUnion_finset (Finset.univ) (fun i _ ↦ hs_meas i)
    (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hf_int.integrableOn)]
  simp only [Finset.mem_univ, iUnion_true, hcover, Measure.restrict_univ]

end TopFormMeasureBridge

/-! ### Part 2: Kähler `WithMetric` integration, volume ratio, and Laplacian -/

/-- Canonical complex orientation reindexed to `Fin (2 * n)` via `hn : Module.finrank ℂ E = n`. -/
abbrev complexOrientationFin (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) :
    Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * n)) :=
  (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))

section KahlerWithMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

@[instance_reducible]
private def kahlerRiemannianBundleLocal {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩

private theorem kahlerContMDiffRiemannianBundleLocal {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) :
    let _ := kahlerRiemannianBundleLocal hσ
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  let _ := kahlerRiemannianBundleLocal hσ
  Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric

/-- The copy `WithMetric hσ.toContMDiffRiemannianMetric` of `M` carrying the Kähler metric
induced by `hσ : σ.IsKahlerForm E`. -/
abbrev KahlerSpace {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) : Type _ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  WithMetric hσ.toContMDiffRiemannianMetric

/-- The Riemannian volume measure on `KahlerSpace hσ`. -/
abbrev kahlerVolume {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) [CompactSpace M] :
    Measure (KahlerSpace hσ) :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  riemannianVolume 𝓘(ℝ, E) (KahlerSpace hσ)

/-- Scalar Hessian of `u : M → ℝ` with respect to the Kähler metric `g_σ`. -/
def kahlerHessian {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (u : M → ℝ) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
      (fun y : KahlerSpace hσ ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  Manifold.hessian 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric)
    (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x w)

@[simp]
theorem kahlerHessian_zero_left {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (u : M → ℝ) (x : M) (w : TangentSpace 𝓘(ℝ, E) x) :
    kahlerHessian hσ u x 0 w = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
      (fun y : KahlerSpace hσ ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  simpa only [kahlerHessian, map_zero] using
    Manifold.hessian_zero_left 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x w)

@[simp]
theorem kahlerHessian_zero_right {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (u : M → ℝ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    kahlerHessian hσ u x v 0 = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
      (fun y : KahlerSpace hσ ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  simpa only [kahlerHessian, map_zero] using
    Manifold.hessian_zero_right 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v)

/-- Riemannian gradient of `u : M → ℝ` with respect to the Kähler metric `g_σ`. -/
def kahlerGradient {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (u : M → ℝ) (x : M) :
    TangentSpace 𝓘(ℝ, E) x :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric
    (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)
    (Manifold.mgradient 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x))

@[simp]
theorem kahlerGradient_const {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (c : ℝ) (x : M) :
    kahlerGradient hσ (fun _ ↦ c) x = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  simp [kahlerGradient, Function.comp_def]

/-- Laplace–Beltrami operator `Δ_σ u` with respect to the Kähler metric `g_σ`. -/
def kahlerLaplacian {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (u : M → ℝ) (x : M) : ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
      (fun y : KahlerSpace hσ ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  Manifold.laplaceBeltrami 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric)
    (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)

/-- Orthonormality of `unitaryRealBasis c` in the tangent space of `KahlerSpace hσ` at `x`. -/
theorem unitaryRealBasis_orthonormal_kahlerSpace {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) {n : ℕ} (x : M) {c : Module.Basis (Fin n) ℂ E}
    (hc00 : ∀ i j, σ.eval₂ x (c i) (c j) = 0)
    (hc11 : ∀ i j, σ.eval₂ x (Complex.I • c i) (Complex.I • c j) = 0)
    (hc01 : ∀ i j, σ.eval₂ x (c i) (Complex.I • c j) = if i = j then 1 else 0) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let x' : KahlerSpace hσ := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
    let d : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x') := unitaryRealBasis (E := E) c
    Orthonormal ℝ d := by
  intro _ x' d
  rw [orthonormal_iff_ite]
  intro p q
  rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply]
  let dp : TangentSpace 𝓘(ℝ, E) x := d p
  let dq : TangentSpace 𝓘(ℝ, E) x := d q
  change hσ.toContMDiffRiemannianMetric.inner x dp dq = _
  rw [hσ.toContMDiffRiemannianMetric_inner]
  change σ.eval₂ x (unitaryRealBasis (E := E) c p)
      (SmoothAlmostComplexStructure.ofComplexManifold E M x (unitaryRealBasis (E := E) c q)) = _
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
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    let u : TangentSpace 𝓘(ℝ, E) x := c ⟨p.val / 2, by omega⟩
    let v : TangentSpace 𝓘(ℝ, E) x := c ⟨q.val / 2, by omega⟩
    have hneg : σ.eval₂ x u (-v) = -σ.eval₂ x u v := SmoothBundleForm.eval₂_neg_right σ x u v
    change σ.eval₂ x u (-v) = 0
    rw [hneg, hc00, neg_zero]
  · simp only [hp, hq, ↓reduceIte]
    have hpq : p ≠ q := fun h ↦ hp (h ▸ hq)
    simp only [hpq, ↓reduceIte, hc11]
  · simp only [hp, hq, ↓reduceIte]
    have hp1 : p.val % 2 = 1 := (Nat.mod_two_eq_zero_or_one p.val).resolve_left hp
    have hq1 : q.val % 2 = 1 := (Nat.mod_two_eq_zero_or_one q.val).resolve_left hq
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    let u : TangentSpace 𝓘(ℝ, E) x := Complex.I • c ⟨p.val / 2, by omega⟩
    let v : TangentSpace 𝓘(ℝ, E) x := c ⟨q.val / 2, by omega⟩
    have hflip : σ.eval₂ x u (-v) = σ.eval₂ x v u := by
      rw [SmoothBundleForm.eval₂_neg_right σ x u v, SmoothBundleForm.eval₂_swap σ x u v, neg_neg]
    change σ.eval₂ x u (-v) = _
    rw [hflip]
    by_cases hdiv : p.val / 2 = q.val / 2
    · have hpq : p = q := Fin.ext (by omega)
      have hfin : (⟨q.val / 2, by omega⟩ : Fin n) = ⟨p.val / 2, by omega⟩ := Fin.ext hdiv.symm
      simp only [hpq, hfin, u, v, hc01, ↓reduceIte]
    · have hpq : p ≠ q := fun h ↦ hdiv (congrArg (fun r : Fin (2 * n) ↦ r.val / 2) h)
      have hfin : (⟨q.val / 2, by omega⟩ : Fin n) ≠ ⟨p.val / 2, by omega⟩ :=
        fun h ↦ hdiv (congrArg Fin.val h).symm
      simp only [hpq, hfin, u, v, hc01, ↓reduceIte]

/-- Integrating `f • (σ^n / n!)` as a top form on compact `M` equals the Bochner integral of `f`
against `riemannianVolume` on `KahlerSpace hσ`. -/
theorem integralTopForm_smul_volumeForm_eq_integral_withMetric [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {f : M → ℝ} (hf : Continuous f) :
    integralTopForm (complexOrientationFin E M hn)
        (fun x ↦ f x • (σ.volumeForm n).1 x) =
      ∫ x : KahlerSpace hσ, f x.ofWithMetric ∂kahlerVolume hσ := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ := kahlerRiemannianBundleLocal hσ
  let _ := kahlerContMDiffRiemannianBundleLocal hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContinuousRiemannianBundle
      hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  have hvol : (fun x ↦ f x • (σ.volumeForm n).1 x) =
      fun x ↦ f x • riemannianVolumeForm (complexOrientationFin E M hn) x :=
    funext fun x ↦ congrArg (f x • ·) (volumeForm_eq_riemannianVolumeForm hσ hn x)
  rw [hvol, integralTopForm_smul_riemannianVolumeForm _ hf,
    WithMetric.integral_comp_ofWithMetric hσ.toContMDiffRiemannianMetric f]

/-- Smooth-function specialization of `integralTopForm_smul_volumeForm_eq_integral_withMetric`. -/
theorem integralTopForm_funSMul_volumeForm_eq_integral_withMetric [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm (complexOrientationFin E M hn)
        (SmoothForm.funSMulₗ f (σ.volumeForm n)).1 =
      ∫ x : KahlerSpace hσ, f x.ofWithMetric ∂kahlerVolume hσ := by
  rw [SmoothForm.coe_funSMulₗ]
  exact integralTopForm_smul_volumeForm_eq_integral_withMetric hσ hn f.contMDiff.continuous

/-- The Monge–Ampère total volume `(1 / n!) ∫_M σ^n` equals the Riemannian total volume of
`KahlerSpace hσ`. -/
theorem mongeAmpereTotalVolume_eq_riemannianTotalVolume [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    σ.mongeAmpereTotalVolume hn = riemannianTotalVolume 𝓘(ℝ, E) (KahlerSpace hσ) := by
  intro _
  have h1 := integralTopForm_smul_volumeForm_eq_integral_withMetric hσ hn
    (f := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [one_smul, integral_const, smul_eq_mul, mul_one, ← riemannianTotalVolume_def] at h1
  rw [SmoothTwoForm.mongeAmpereTotalVolume_def, ← integralTopForm_smul]
  have hvf : ((n.factorial : ℝ)⁻¹ • (σ.wedgePow n).1) = (σ.volumeForm n).1 := by
    funext x
    rw [Pi.smul_apply, SmoothForm.wedgePow_apply, SmoothTwoForm.volumeForm_apply]
  rw [hvf, h1]

/-- On a nonempty compact complex manifold, every Kähler form has strictly positive total
Monge–Ampère volume. -/
theorem mongeAmpereTotalVolume_pos [CompactSpace M] [Nonempty M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    0 < σ.mongeAmpereTotalVolume hn := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : Nonempty (KahlerSpace hσ) := Nonempty.map
    (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) inferInstance
  rw [mongeAmpereTotalVolume_eq_riemannianTotalVolume hσ hn]
  exact riemannianTotalVolume_pos

/-- Change-of-volume formula between two Kähler metrics `σ` and `τ`: integrating `f` against `dV_τ`
equals integrating `volumeRatioFun σ τ hn * f` against `dV_σ`. -/
theorem integral_withMetric_eq_integral_volumeRatioFun_mul [CompactSpace M]
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) {f : M → ℝ} (hf : Continuous f) :
    ∫ x : KahlerSpace hτ, f x.ofWithMetric ∂kahlerVolume hτ =
      ∫ x : KahlerSpace hσ, volumeRatioFun σ τ hn x.ofWithMetric * f x.ofWithMetric
        ∂kahlerVolume hσ := by
  have hprod : Continuous (fun x : M ↦ volumeRatioFun σ τ hn x * f x) :=
    (contMDiff_volumeRatioFun hσ hτ hn).continuous.mul hf
  rw [← integralTopForm_smul_volumeForm_eq_integral_withMetric hτ hn hf,
    ← integralTopForm_smul_volumeForm_eq_integral_withMetric hσ hn hprod]
  congr 1; funext x
  rw [volumeForm_eq_volumeRatioFun_smul hσ hn x, smul_smul, mul_comm (f x)]

/-- Coordinate-free pointwise identity relating `realIDelDelBar E u` and the Riemannian Hessian of
`u` for any Kähler metric `g_σ`:
`(i ∂ ∂̄ u)(v, J w) = (1/2) (Hess_σ u(v, w) + Hess_σ u(J v, J w))`. -/
theorem realIDelDelBar_eval₂_apply_J {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    (realIDelDelBar E u).eval₂ x v (J x w) =
      (2⁻¹ : ℝ) * (kahlerHessian hσ u x v w + kahlerHessian hσ u x (J x v) (J x w)) := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundleLocal hσ
  let _ := kahlerContMDiffRiemannianBundleLocal hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro J
  have hH_eq (a b : TangentSpace 𝓘(ℝ, E) x) :
      kahlerHessian hσ u x a b = Manifold.hessian 𝓘(ℝ, E) u x a b := by
    simpa only [kahlerHessian] using WithMetric.hessian_comp_ofWithMetric
      (g := hσ.toContMDiffRiemannianMetric) (by simp)
      (u.contMDiff.contMDiffAt.of_le (by simp)) a b
  rw [hH_eq, hH_eq]
  have hEval (a b : TangentSpace 𝓘(ℝ, E) x) :
      (realIDelDelBar E u).eval₂ x a b =
        (2⁻¹ : ℝ) * (Manifold.hessian 𝓘(ℝ, E) u x b (J x a) -
          Manifold.hessian 𝓘(ℝ, E) u x a (J x b)) := by
    let X : (y : M) → TangentSpace 𝓘(ℝ, E) y := FiberBundle.extend E a
    let Y : (y : M) → TangentSpace 𝓘(ℝ, E) y := FiberBundle.extend E b
    have hX_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
        (fun y ↦ (X y : TangentBundle 𝓘(ℝ, E) M)) x :=
      FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E a
    have hY_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
        (fun y ↦ (Y y : TangentBundle 𝓘(ℝ, E) M)) x :=
      FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E b
    have hJX_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
        (fun y ↦ ((J y (X y) : TangentSpace 𝓘(ℝ, E) y) : TangentBundle 𝓘(ℝ, E) M)) x :=
      J.mdifferentiableAt_apply hX_md
    have hJY_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
        (fun y ↦ ((J y (Y y) : TangentSpace 𝓘(ℝ, E) y) : TangentBundle 𝓘(ℝ, E) M)) x :=
      J.mdifferentiableAt_apply hY_md
    have hXx : X x = a := FiberBundle.extend_apply_self E a
    have hYx : Y x = b := FiberBundle.extend_apply_self E b
    have hu2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x := u.contMDiff.contMDiffAt.of_le (by simp)
    have hH1 := Manifold.hessian_apply_eq_mvfderiv_sub x hu2 X (fun y ↦ J y (Y y)) hJY_md
    have hH2 := Manifold.hessian_apply_eq_mvfderiv_sub x hu2 Y (fun y ↦ J y (X y)) hJX_md
    have hcov_eq : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M = leviCivitaOfKahler hσ := rfl
    have hJcovY : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
        (fun y ↦ J y (Y y)) x (X x) =
        J x (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y x (X x)) := by
      rw [hcov_eq]; exact leviCivitaOfKahler_apply_J hσ hY_md (X x)
    have hJcovX : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
        (fun y ↦ J y (X y)) x (Y x) =
        J x (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M X x (Y x)) := by
      rw [hcov_eq]; exact leviCivitaOfKahler_apply_J hσ hX_md (Y x)
    have htors : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y x (X x) -
        CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M X x (Y x) =
        mlieBracket 𝓘(ℝ, E) X Y x := by
      have h0 : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).torsion x (X x) (Y x) = 0 := by
        rw [CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E)]; simp
      have ht := CovariantDerivative.torsion_apply
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M) hX_md hY_md
      rw [h0] at ht
      exact sub_eq_zero.mp ht.symm
    have hsmulY : mvfderiv 𝓘(ℝ, E) (fun y ↦ (realHalfDC E u).1 y ![Y y]) x (X x) =
        -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) u y (J y (Y y))) x (X x) := by
      have hfn : (fun y ↦ (realHalfDC E u).1 y ![Y y]) =
          (-(2⁻¹ : ℝ)) • fun y ↦ mvfderiv 𝓘(ℝ, E) u y (J y (Y y)) := by
        funext y; exact realHalfDC_apply u y (Y y)
      rw [hfn, mvfderiv_const_smul_field]; rfl
    have hsmulX : mvfderiv 𝓘(ℝ, E) (fun y ↦ (realHalfDC E u).1 y ![X y]) x (Y x) =
        -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) u y (J y (X y))) x (Y x) := by
      have hfn : (fun y ↦ (realHalfDC E u).1 y ![X y]) =
          (-(2⁻¹ : ℝ)) • fun y ↦ mvfderiv 𝓘(ℝ, E) u y (J y (X y)) := by
        funext y; exact realHalfDC_apply u y (X y)
      rw [hfn, mvfderiv_const_smul_field]; rfl
    have hdu_cancel : mvfderiv 𝓘(ℝ, E) u x (J x (mlieBracket 𝓘(ℝ, E) X Y x)) =
        mvfderiv 𝓘(ℝ, E) u x
          (J x (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y x (X x))) -
        mvfderiv 𝓘(ℝ, E) u x
          (J x (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M X x (Y x))) := by
      rw [← htors]
      dsimp only
      rw [(J.toEndomorphism x).map_sub, (mvfderiv 𝓘(ℝ, E) u x).map_sub]
    have hd_eq : (realIDelDelBar E u).eval₂ x (X x) (Y x) =
        mvfderiv 𝓘(ℝ, E) (fun y ↦ (realHalfDC E u).1 y ![Y y]) x (X x) -
        mvfderiv 𝓘(ℝ, E) (fun y ↦ (realHalfDC E u).1 y ![X y]) x (Y x) -
        (realHalfDC E u).1 x ![mlieBracket 𝓘(ℝ, E) X Y x] := by
      rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar]
      exact SmoothForm.mextDeriv_apply_one (φ := realHalfDC E u) hX_md hY_md
    rw [← hXx, ← hYx, hd_eq, hsmulY, hsmulX, realHalfDC_apply]
    rw [hJcovY] at hH1
    rw [hJcovX] at hH2
    linarith [hH1, hH2, hdu_cancel]
  have h1 := hEval v (J x w)
  have hJw : J x (J x w) = -w := J.apply_apply x w
  have hneg : Manifold.hessian 𝓘(ℝ, E) u x v (-w) = -Manifold.hessian 𝓘(ℝ, E) u x v w := by
    rw [← neg_one_smul ℝ w, Manifold.hessian_smul_right]; ring
  rw [hJw, hneg,
    Manifold.hessian_symm x (u.contMDiff.contMDiffAt.of_le (by simp)) (J x w) (J x v)] at h1
  linarith

/-- Specialization of `realIDelDelBar_eval₂_apply_J` to `v w : E` where `J x v = Complex.I • v`. -/
theorem realIDelDelBar_eval₂_apply_I {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v w : E) :
    (realIDelDelBar E u).eval₂ x v (Complex.I • w) =
      (2⁻¹ : ℝ) * (kahlerHessian hσ u x v w +
        kahlerHessian hσ u x (Complex.I • v) (Complex.I • w)) := by
  have h := realIDelDelBar_eval₂_apply_J hσ u x v w
  simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply] using h

/-- In any `σ`-unitary complex basis `c` at `x`, the trace of `realIDelDelBar E u` is
`(1/2) Δ_σ u(x)`. -/
theorem sum_realIDelDelBar_eval₂_eq_half_kahlerLaplacian {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) {n : ℕ} (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M)
    {c : Module.Basis (Fin n) ℂ E}
    (hc00 : ∀ i j, σ.eval₂ x (c i) (c j) = 0)
    (hc11 : ∀ i j, σ.eval₂ x (Complex.I • c i) (Complex.I • c j) = 0)
    (hc01 : ∀ i j, σ.eval₂ x (c i) (Complex.I • c j) = if i = j then 1 else 0) :
    ∑ j : Fin n, (realIDelDelBar E u).eval₂ x (c j) (Complex.I • c j) =
      (2⁻¹ : ℝ) * kahlerLaplacian hσ u x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
      (fun y : KahlerSpace hσ ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set x' : KahlerSpace hσ := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let d : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x') := unitaryRealBasis (E := E) c
  have hortho : Orthonormal ℝ d :=
    unitaryRealBasis_orthonormal_kahlerSpace hσ x hc00 hc11 hc01
  let ob : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x') :=
    d.toOrthonormalBasis hortho
  have hlap : kahlerLaplacian hσ u x =
      ∑ k : Fin (2 * n),
        kahlerHessian hσ u x (unitaryRealBasis (E := E) c k) (unitaryRealBasis (E := E) c k) := by
    dsimp only [kahlerLaplacian]
    rw [Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ x' ob]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hobk : ob k = d k := congrFun (d.coe_toOrthonormalBasis hortho) k
    dsimp only [kahlerHessian]
    let v : TangentSpace 𝓘(ℝ, E) x := unitaryRealBasis (E := E) c k
    have hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v =
        d k := WithMetric.mfderiv_toWithMetric_apply (g := hσ.toContMDiffRiemannianMetric) x v
    change Manifold.hessian 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric) x' (ob k) (ob k) =
      Manifold.hessian 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric) x'
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v)
    rw [hobk, hv]
  have hpair : ∑ k : Fin (2 * n),
      kahlerHessian hσ u x (unitaryRealBasis (E := E) c k) (unitaryRealBasis (E := E) c k) =
      ∑ j : Fin n, (kahlerHessian hσ u x (c j) (c j) +
        kahlerHessian hσ u x (Complex.I • c j) (Complex.I • c j)) := by
    let e := complexRealIndexEquiv n
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    have h0 : unitaryRealBasis (E := E) c (e (j, 0)) = c j := by
      change (c.complexToReal.reindex e) (e (j, 0)) = c j
      rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]; simp
    have h1 : unitaryRealBasis (E := E) c (e (j, 1)) = Complex.I • c j := by
      change (c.complexToReal.reindex e) (e (j, 1)) = Complex.I • c j
      rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]; simp
    rw [h0, h1]
  rw [hlap, hpair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact realIDelDelBar_eval₂_apply_I hσ u x (c j) (c j)

/-- Squared norm of `kahlerGradient hσ u x` in any `σ`-unitary complex basis `c`. -/
theorem norm_sq_kahlerGradient_eq_sum {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (u : M → ℝ) (x : M) {c : Module.Basis (Fin n) ℂ E}
    (hc00 : ∀ i j, σ.eval₂ x (c i) (c j) = 0)
    (hc11 : ∀ i j, σ.eval₂ x (Complex.I • c i) (Complex.I • c j) = 0)
    (hc01 : ∀ i j, σ.eval₂ x (c i) (Complex.I • c j) = if i = j then 1 else 0) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    ‖Manifold.mgradient 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)‖ ^ 2 =
      ∑ j : Fin n, (mvfderiv 𝓘(ℝ, E) u x (c j) ^ 2 +
        mvfderiv 𝓘(ℝ, E) u x (Complex.I • c j) ^ 2) := by
  intro _
  set x' : KahlerSpace hσ := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let d : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x') := unitaryRealBasis (E := E) c
  have hortho : Orthonormal ℝ d :=
    unitaryRealBasis_orthonormal_kahlerSpace hσ x hc00 hc11 hc01
  let ob : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x') :=
    d.toOrthonormalBasis hortho
  set g := Manifold.mgradient 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric) x'
  have hparse : ‖g‖ ^ 2 = ∑ k : Fin (2 * n), ‖inner ℝ (ob k) g‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (ob.sum_sq_norm_inner_right g).symm
  rw [hparse]
  let e := complexRealIndexEquiv n
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  have hinner (k : Fin (2 * n)) :
      ‖inner ℝ (ob k) g‖ ^ 2 = mvfderiv 𝓘(ℝ, E) u x (unitaryRealBasis (E := E) c k) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm, Manifold.inner_mgradient,
      WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply]
    have hobk : ob k = d k := congrFun (d.coe_toOrthonormalBasis hortho) k
    rw [hobk]
    rfl
  have h0 : unitaryRealBasis (E := E) c (e (j, 0)) = c j := by
    change (c.complexToReal.reindex e) (e (j, 0)) = c j
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]; simp
  have h1 : unitaryRealBasis (E := E) c (e (j, 1)) = Complex.I • c j := by
    change (c.complexToReal.reindex e) (e (j, 1)) = Complex.I • c j
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]; simp
  rw [hinner, hinner]
  change mvfderiv 𝓘(ℝ, E) u x (unitaryRealBasis (E := E) c (e (j, 0))) ^ 2 +
      mvfderiv 𝓘(ℝ, E) u x (unitaryRealBasis (E := E) c (e (j, 1))) ^ 2 = _
  rw [h0, h1]

end KahlerWithMetric

end BandoMabuchi
end TauCeti

end
