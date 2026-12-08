module

public import PaperLib.Geometry.MeasureTheory.TangentialDerivative.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.Rectifiability
import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import PaperLib.Geometry.MeasureTheory.TangentialCalculus
import PaperLib.Geometry.MeasureTheory.TangentialDerivative.Rademacher
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Determinant
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.Coarea.Measurability
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Rectifiable Coarea on Reduced Boundaries, Good Steiner Directions, and Null Cylinders

On a finite-dimensional real inner product space `E` with unit direction `e : E`, we establish the
projection and slicing foundations for sets of finite perimeter:

1. **Rectifiable coarea on reduced boundaries**: computing the tangential coarea Jacobian of the
   orthogonal projection `(ℝ ∙ e)ᗮ.orthogonalProjectionOnto` along `TauCeti.reducedBoundary` to be
   `|⟪e, TauCeti.outerNormal volume ⊤ s x⟫|` almost everywhere, yielding `ℝ≥0∞`, `Measure.count`,
   and real/vector Bochner coarea formulas together with measurability of fiber integrals.
2. **Sphere Fubini selection of good directions**: defining `MeasureTheory.verticalReducedBoundary`
   and `MeasureTheory.goodSteinerDirections`, proving that almost every direction on the unit
   sphere has `μHE[n - 1]`-null vertical reduced boundary, and deriving countable-family selection
   inside arbitrary spherical caps.
3. **Null-cylinder characterization of the vertical reduced boundary** (Barchiesi–Cagnetti–Fusco):
   `μHE[n - 1] (verticalReducedBoundary s e ∩ π⁻¹(U)) = 0` holds if and only if
   `μHE[n - 1] (reducedBoundary s ∩ π⁻¹(V)) = 0` for every Lebesgue-null Borel subset `V ⊆ U`.
4. **Concrete two-dimensional witnesses**: verifying that every unit direction is good for a
   Euclidean ball and exhibiting a half-space in `EuclideanSpace ℝ (Fin 2)` with a non-good
   direction tangent to its boundary hyperplane.

## Main declarations

- `MeasureTheory.ae_approxTangentialCojacobian_orthogonalProjection_reducedBoundary`,
  `MeasureTheory.aemeasurable_lintegral_count_reducedBoundary_lineSection`,
  `MeasureTheory.lintegral_mul_abs_inner_outerNormal_reducedBoundary`,
  `MeasureTheory.lintegral_mul_abs_inner_outerNormal_reducedBoundary_eq_count`,
  `MeasureTheory.lintegral_abs_inner_outerNormal_reducedBoundary_eq_count`,
  `MeasureTheory.integral_mul_abs_inner_outerNormal_reducedBoundary`,
  `MeasureTheory.integral_abs_inner_outerNormal_smul_reducedBoundary`.
- `MeasureTheory.verticalReducedBoundary`, `MeasureTheory.goodSteinerDirections`,
  `MeasureTheory.euclideanHausdorffMeasure_sphere_sdiff_goodSteinerDirections`,
  `MeasureTheory.exists_mem_ball_inter_sphere_forall_goodSteinerDirections`.
- `MeasureTheory.volume_image_orthogonalProjection_verticalReducedBoundary`,
  `MeasureTheory.euclideanHausdorffMeasure_verticalReducedBoundary_inter_preimage_eq_zero_iff`,
  `euclideanHausdorffMeasure_verticalReducedBoundary_inter_starProjection_eq_zero_iff`,
  `MeasureTheory.mem_goodSteinerDirections_iff_forall_null_preimage`.
- `MeasureTheory.mem_goodSteinerDirections_ball`,
  `MeasureTheory.not_mem_goodSteinerDirections_halfSpace_fin2`.
-/

@[expose] public section

open Set Filter Metric Module MeasureTheory Measure TopologicalSpace TauCeti
open PaperLib.Geometry.MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

/-! ### Part 1: Rectifiable Coarea on Reduced Boundaries -/

section RectifiableCoarea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma finrank_orthogonal_span_unit {e : E} (he : ‖e‖ = 1) :
    finrank ℝ (ℝ ∙ e)ᗮ = finrank ℝ E - 1 := by
  have he0 : e ≠ 0 := by intro h0; simp [h0] at he
  have hspan : finrank ℝ (ℝ ∙ e) = 1 := finrank_span_singleton he0
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
  omega

omit [MeasurableSpace E] [BorelSpace E] in
private lemma one_le_finrank_of_norm_eq_one {e : E} (he : ‖e‖ = 1) : 1 ≤ finrank ℝ E := by
  have he0 : e ≠ 0 := by intro h0; simp [h0] at he
  have : Nontrivial E := ⟨⟨e, 0, he0⟩⟩
  exact Module.finrank_pos

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma orthogonalProjectionOnto_add_inner_smul {e : E} (he : ‖e‖ = 1) (x : E) :
    ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x : E) + ⟪e, x⟫ • e = x := by
  have h := Submodule.starProjection_orthogonal_val (K := (ℝ ∙ e)) x
  rw [Submodule.starProjection_unit_singleton (𝕜 := ℝ) he x] at h
  change (ℝ ∙ e)ᗮ.starProjection x + ⟪e, x⟫ • e = x
  rw [h]; abel

private lemma det_id_sub_rankOne {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (u : W) :
    LinearMap.det (LinearMap.id - (innerSL ℝ u).toLinearMap.smulRight u) = 1 - ‖u‖ ^ 2 := by
  by_cases hu : u = 0
  · subst hu; simp
  · let u₀ : W := ‖u‖⁻¹ • u
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hu₀ : ‖u₀‖ = 1 := by
      simp [u₀, norm_smul, inv_mul_cancel₀ hu_pos.ne']
    let e := orthogonalLineEquiv u₀ hu₀
    let T : Module.End ℝ W := LinearMap.id - (innerSL ℝ u).toLinearMap.smulRight u
    let S : Module.End ℝ ((ℝ ∙ u₀)ᗮ × ℝ) :=
      LinearMap.prodMap LinearMap.id ((1 - ‖u‖ ^ 2) • LinearMap.id)
    have hconj : T = e.toLinearEquiv.toLinearMap ∘ₗ S ∘ₗ e.toLinearEquiv.symm.toLinearMap := by
      ext w
      obtain ⟨⟨y, t⟩, rfl⟩ := e.surjective w
      simp only [LinearMap.comp_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        LinearEquiv.coe_toLinearMap]
      have hsymm : e.toLinearEquiv.symm (e (y, t)) = (y, t) := e.symm_apply_apply (y, t)
      rw [show (e.toLinearEquiv.symm : W → (ℝ ∙ u₀)ᗮ × ℝ) (e (y, t)) = (y, t) from hsymm]
      have hy_u : ⟪u, (y : W)⟫ = 0 := by
        have h1 : ⟪u₀, (y : W)⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
        have h2 : u = ‖u‖ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hu_pos.ne']
        rw [h2, real_inner_smul_left, h1, mul_zero]
      have hu_u₀ : ⟪u, u₀⟫ = ‖u‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hu_pos.ne']
      simp only [T, S, e, orthogonalLineEquiv_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        LinearMap.prodMap_apply, LinearMap.smul_apply, smul_eq_mul, inner_add_right,
        hy_u, zero_add, real_inner_smul_right, hu_u₀]
      have hsub : t • u₀ - (t * ‖u‖) • u = ((1 - ‖u‖ ^ 2) * t) • u₀ := by
        simp only [u₀, smul_smul]
        rw [← sub_smul]
        congr 1
        have hne : ‖u‖ ≠ 0 := hu_pos.ne'
        field_simp [hne]
      rw [add_sub_assoc, hsub]
    rw [show LinearMap.id - (innerSL ℝ u).toLinearMap.smulRight u = T from rfl, hconj,
      LinearMap.det_conj S e.toLinearEquiv, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
      LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_self, pow_one]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma adjoint_orthogonalProjectionOnto (K : Submodule ℝ E) :
    K.orthogonalProjectionOnto.adjoint = K.subtypeL := by
  ext w
  apply ext_inner_right ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left, K.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
private lemma subtypeL_comp_adjoint_subtypeL' (K : Submodule ℝ E) :
    K.subtypeL.comp K.subtypeL.adjoint = K.starProjection := by
  ext x
  have hmem : K.subtypeL.adjoint x = K.orthogonalProjectionOnto x := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, K.inner_orthogonalProjectionOnto_eq_of_mem_right]
    rfl
  exact congrArg K.subtypeL hmem

omit [MeasurableSpace E] [BorelSpace E] in
private lemma cojacobian_orthogonalProjection_eq {e ν : E} (he : ‖e‖ = 1) (hν : ‖ν‖ = 1) :
    let π : E →L[ℝ] (ℝ ∙ e)ᗮ := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
    let P : Submodule ℝ E := (ℝ ∙ ν)ᗮ
    ((π.comp P.starProjection).comp P.subtypeL).adjoint.normDet = |⟪e, ν⟫| := by
  intro π P
  set S : P →L[ℝ] (ℝ ∙ e)ᗮ := (π.comp P.starProjection).comp P.subtypeL
  refine (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (abs_nonneg _)).mp ?_
  have hsq : S.adjoint.normDet ^ 2 = (S.comp S.adjoint).det := by
    have h := S.adjoint.normDet_sq
    rwa [ContinuousLinearMap.adjoint_adjoint] at h
  rw [hsq, sq_abs]
  have hS_eq : S = π.comp P.subtypeL := by
    ext w
    simp [S, Submodule.starProjection_mem_subspace_eq_self]
  have hcomp : (S.comp S.adjoint).toLinearMap =
      LinearMap.id - (innerSL ℝ (π ν)).toLinearMap.smulRight (π ν) := by
    ext w
    have h1 : S.comp S.adjoint = π.comp (P.starProjection.comp (ℝ ∙ e)ᗮ.subtypeL) := by
      rw [hS_eq, ContinuousLinearMap.adjoint_comp, adjoint_orthogonalProjectionOnto,
        ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc P.subtypeL,
        subtypeL_comp_adjoint_subtypeL' P]
    rw [ContinuousLinearMap.coe_coe, h1]
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    dsimp only [P]
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton (𝕜 := ℝ) hν,
      map_sub, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    have hinner : ⟪ν, (w : E)⟫ = ⟪π ν, w⟫ :=
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right w ν).symm
    rw [hinner]
  have hdet : (S.comp S.adjoint).det = 1 - ‖π ν‖ ^ 2 := by
    change LinearMap.det (S.comp S.adjoint).toLinearMap = _
    rw [hcomp, det_id_sub_rankOne]
  rw [hdet]
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection ν (ℝ ∙ e)
  have hproj : (ℝ ∙ e).starProjection ν = ⟪e, ν⟫ • e :=
    Submodule.starProjection_unit_singleton (𝕜 := ℝ) he ν
  have horth : ‖(ℝ ∙ e)ᗮ.starProjection ν‖ = ‖π ν‖ := rfl
  rw [hproj, horth, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, hν, one_pow] at hpyth
  linarith

/-- **Tangential coarea Jacobian of orthogonal projection on a reduced boundary.** For any unit
vector `e : E` and subset `s : Set E`, the `(n - 1)`-dimensional approximate tangential coarea
Jacobian of `(ℝ ∙ e)ᗮ.orthogonalProjectionOnto` along `TauCeti.reducedBoundary volume ⊤ s` equals
`|⟪e, TauCeti.outerNormal volume ⊤ s x⟫|` for `μHE[n - 1]`-almost every
`x ∈ TauCeti.reducedBoundary volume ⊤ s`. -/
theorem ae_approxTangentialCojacobian_orthogonalProjection_reducedBoundary
    {e : E} (he : ‖e‖ = 1) (s : Set E) :
    ∀ᵐ x ∂μHE[finrank ℝ E - 1], x ∈ reducedBoundary volume ⊤ s →
      approxTangentialCojacobian (finrank ℝ E - 1) (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
        (reducedBoundary volume ⊤ s) x = |⟪e, outerNormal volume ⊤ s x⟫| := by
  let k := finrank ℝ E - 1
  let M := reducedBoundary volume ⊤ s
  let π : E →L[ℝ] (ℝ ∙ e)ᗮ := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  have h1 : 1 ≤ finrank ℝ E := one_le_finrank_of_norm_eq_one he
  have hloc : IsLocallyFiniteMeasure (μHE[k].restrict M) :=
    isLocallyFiniteMeasure_restrict_reducedBoundary s
  have hMm : MeasurableSet M := measurableSet_reducedBoundary_measurability
  have hMrect : CountablyRectifiable k M := countablyRectifiable_reducedBoundary
  have hπLip : LipschitzOnWith 1 π M :=
    (π.lipschitzWith.weaken (by exact_mod_cast
      Submodule.orthogonalProjectionOnto_norm_le (ℝ ∙ e)ᗮ)).lipschitzOnWith
  filter_upwards [ae_approxTangentPlane_reducedBoundary h1 ⊤ s,
    ae_isApproxTangentialFDerivAt_approxTangentialFDeriv hMrect hMm.nullMeasurableSet hπLip]
    with x hP_ae hD_ae hxM
  obtain ⟨hP_uniq, hP_eq⟩ := hP_ae hxM
  obtain ⟨_, hD_uniq, _, _⟩ := hD_ae hxM
  have htan : IsApproximateTangentPlaneAt k M x (ℝ ∙ outerNormal volume ⊤ s x)ᗮ :=
    isApproximateTangentPlaneAt_reducedBoundary h1 hxM
  have hD_π : IsApproxTangentialFDerivAt k π M
      (π.comp (ℝ ∙ outerNormal volume ⊤ s x)ᗮ.starProjection) x :=
    π.hasFDerivAt.isApproxTangentialFDerivAt htan
  have hD_eq : approxTangentialFDeriv k π M x =
      π.comp (ℝ ∙ outerNormal volume ⊤ s x)ᗮ.starProjection :=
    (hD_uniq.2 _ hD_π).symm
  rw [approxTangentialCojacobian_def, hD_eq, hP_eq]
  exact cojacobian_orthogonalProjection_eq he (norm_outerNormal hxM)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fiber_bijection_lineSection {e : E} (he : ‖e‖ = 1) (M : Set E) (x' : (ℝ ∙ e)ᗮ) :
    (fun t : ℝ ↦ (x' : E) + t • e) '' {t : ℝ | (x' : E) + t • e ∈ M} =
      M ∩ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' {x'} := by
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨ht, ?_⟩
    simp only [mem_preimage, mem_singleton_iff, map_add, map_smul,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
        (Submodule.mem_span_singleton_self e),
      smul_zero, add_zero]
  · rintro ⟨hxM, hxπ⟩
    rw [mem_preimage, mem_singleton_iff] at hxπ
    refine ⟨⟪e, x⟫, ?_, ?_⟩
    · change (x' : E) + ⟪e, x⟫ • e ∈ M
      rw [← hxπ, orthogonalProjectionOnto_add_inner_smul he x]; exact hxM
    · dsimp only
      rw [← hxπ, orthogonalProjectionOnto_add_inner_smul he x]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma isometry_add_smul_unit {e : E} (he : ‖e‖ = 1) (x' : (ℝ ∙ e)ᗮ) :
    Isometry (fun t : ℝ ↦ (x' : E) + t • e) := by
  refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
  rw [dist_eq_norm, Real.dist_eq,
    show ((x' : E) + t₁ • e) - ((x' : E) + t₂ • e) = (t₁ - t₂) • e by module,
    norm_smul, Real.norm_eq_abs, he, mul_one]

private lemma setLIntegral_fiber_eq_count {e : E} (he : ‖e‖ = 1) {M : Set E}
    (hMm : MeasurableSet M) {g : E → ℝ≥0∞} (hg : Measurable g) (x' : (ℝ ∙ e)ᗮ) :
    (∫⁻ x in M ∩ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' {x'}, g x ∂μHE[0]) =
      ∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ M}, g ((x' : E) + y • e) ∂Measure.count := by
  have hiso := isometry_add_smul_unit he x'
  have hemb : MeasurableEmbedding (fun t : ℝ ↦ (x' : E) + t • e) :=
    hiso.isClosedEmbedding.measurableEmbedding
  have hS : MeasurableSet {t : ℝ | (x' : E) + t • e ∈ M} :=
    hMm.preimage hiso.continuous.measurable
  have hmap : Measure.map (fun t : ℝ ↦ (x' : E) + t • e) (Measure.count.restrict
      {t : ℝ | (x' : E) + t • e ∈ M}) =
      (μHE[0] : Measure E).restrict (M ∩ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' {x'}) := by
    ext A hA
    rw [Measure.map_apply hemb.measurable hA, Measure.restrict_apply (hA.preimage hemb.measurable),
      Measure.restrict_apply hA, Measure.euclideanHausdorffMeasure_zero,
      hausdorffMeasure_zero_eq_count]
    have hpre : (fun t : ℝ ↦ (x' : E) + t • e) ⁻¹' A ∩ {t : ℝ | (x' : E) + t • e ∈ M} =
        (fun t : ℝ ↦ (x' : E) + t • e) ⁻¹'
          (A ∩ (M ∩ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' {x'})) := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨htA, htM⟩
        refine ⟨htA, htM, ?_⟩
        simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
          Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
            (Submodule.mem_span_singleton_self e)]
      · rintro ⟨htA, htM, _⟩; exact ⟨htA, htM⟩
    have himg : (fun t : ℝ ↦ (x' : E) + t • e) ''
        ((fun t : ℝ ↦ (x' : E) + t • e) ⁻¹'
          (A ∩ (M ∩ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' {x'}))) =
        A ∩ (M ∩ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' {x'}) := by
      rw [image_preimage_eq_inter_range, inter_eq_left]
      intro z hz
      have hmem : z ∈ (fun t : ℝ ↦ (x' : E) + t • e) '' {t : ℝ | (x' : E) + t • e ∈ M} := by
        rw [fiber_bijection_lineSection he M x']; exact hz.2
      obtain ⟨t, _, rfl⟩ := hmem
      exact mem_range_self t
    have hmeas_pre : MeasurableSet ((fun t : ℝ ↦ (x' : E) + t • e) ⁻¹'
        (A ∩ (M ∩ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' {x'}))) :=
      (hA.inter (hMm.inter ((measurableSet_singleton x').preimage
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.continuous.measurable))).preimage hemb.measurable
    have hmeas_rhs : MeasurableSet (A ∩ (M ∩ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' {x'})) :=
      hA.inter (hMm.inter ((measurableSet_singleton x').preimage
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.continuous.measurable))
    rw [hpre, Measure.count_apply hmeas_pre, Measure.count_apply hmeas_rhs,
      ← hiso.injective.encard_image, himg]
  rw [← hmap, lintegral_map hg hemb.measurable]

private lemma aemeasurable_count_reducedBoundary_lineSection_set {e : E} (he : ‖e‖ = 1)
    {s A : Set E} (hA : MeasurableSet A) :
    AEMeasurable (fun x' : (ℝ ∙ e)ᗮ ↦
      Measure.count {t : ℝ | (x' : E) + t • e ∈ A ∩ reducedBoundary volume ⊤ s}) volume := by
  let k := finrank ℝ E - 1
  let M := reducedBoundary volume ⊤ s
  let π : E →L[ℝ] (ℝ ∙ e)ᗮ := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  have hloc : IsLocallyFiniteMeasure (μHE[k].restrict M) :=
    isLocallyFiniteMeasure_restrict_reducedBoundary s
  have hMm : MeasurableSet M := measurableSet_reducedBoundary_measurability
  have hAM : MeasurableSet (A ∩ M) := hA.inter hMm
  have hπLip : LipschitzOnWith 1 π (A ∩ M) :=
    (π.lipschitzWith.weaken (by exact_mod_cast
      Submodule.orthogonalProjectionOnto_norm_le (ℝ ∙ e)ᗮ)).lipschitzOnWith
  obtain ⟨S, hSsub, hSsc, hSae⟩ :=
    (hAM.nullMeasurableSet (μ := μHE[k].restrict M)).exists_isSigmaCompact_subset_ae_eq
  have hSm : MeasurableSet S := by
    obtain ⟨K, hKc, rfl⟩ := hSsc
    exact MeasurableSet.iUnion fun n ↦ (hKc n).isClosed.measurableSet
  have hnull_k : μHE[k] ((A ∩ M) \ S) = 0 := by
    have h := (ae_eq_set.mp hSae).2
    rwa [Measure.restrict_apply (hAM.diff hSm),
      inter_eq_left.mpr (sdiff_subset.trans inter_subset_right)] at h
  have hnull_H : μH[finrank ℝ (ℝ ∙ e)ᗮ + (0 : ℝ)] ((A ∩ M) \ S) = 0 := by
    rw [add_zero, finrank_orthogonal_span_unit he]
    exact Measure.euclideanHausdorffMeasure_eq_zero_iff.mp hnull_k
  have haem := hπLip.aemeasurable_hausdorffMeasure_inter_preimage volume hSsub hSsc hnull_H
  refine haem.congr (Eventually.of_forall fun x' ↦ ?_)
  dsimp only
  have hS1 : MeasurableSet {t : ℝ | (x' : E) + t • e ∈ A ∩ M} :=
    hAM.preimage (isometry_add_smul_unit he x').continuous.measurable
  have hS2 : MeasurableSet (A ∩ M ∩ π ⁻¹' {x'}) :=
    hAM.inter ((measurableSet_singleton x').preimage π.continuous.measurable)
  rw [hausdorffMeasure_zero_eq_count, Measure.count_apply hS2, Measure.count_apply hS1,
    ← fiber_bijection_lineSection he (A ∩ M) x',
    (isometry_add_smul_unit he x').injective.encard_image]

/-- **Measurability of fiber counting integrals over a reduced boundary.** For any unit vector
`e : E`, subset `s : Set E`, and Borel measurable `g : E → ℝ≥0∞`, the slice counting integral
`x' ↦ ∫⁻ y in {t | (x' : E) + t • e ∈ ∂* s}, g ((x' : E) + y • e) ∂Measure.count` is
`volume`-almost everywhere measurable on `(ℝ ∙ e)ᗮ`. -/
theorem aemeasurable_lintegral_count_reducedBoundary_lineSection {e : E} (he : ‖e‖ = 1)
    (s : Set E) {g : E → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun x' : (ℝ ∙ e)ᗮ ↦
      ∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        g ((x' : E) + y • e) ∂Measure.count) volume := by
  refine Measurable.ennreal_induction ?_ ?_ ?_ hg
  · intro c A hA
    have hfun : (fun x' : (ℝ ∙ e)ᗮ ↦
        ∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          A.indicator (fun _ ↦ c) ((x' : E) + y • e) ∂Measure.count) =
        fun x' : (ℝ ∙ e)ᗮ ↦ c * Measure.count
          {t : ℝ | (x' : E) + t • e ∈ A ∩ reducedBoundary volume ⊤ s} := by
      funext x'
      have hA' : MeasurableSet {t : ℝ | (x' : E) + t • e ∈ A} :=
        hA.preimage (isometry_add_smul_unit he x').continuous.measurable
      have h1 : (fun y : ℝ ↦ A.indicator (fun _ ↦ c) ((x' : E) + y • e)) =
          {t : ℝ | (x' : E) + t • e ∈ A}.indicator (fun _ ↦ c) := by
        funext y; by_cases hy : (x' : E) + y • e ∈ A <;> simp [hy]
      rw [h1, lintegral_indicator hA', Measure.restrict_restrict hA', lintegral_const,
        Measure.restrict_apply_univ]
      rfl
    rw [hfun]
    exact (aemeasurable_count_reducedBoundary_lineSection_set he hA).const_mul c
  · intro f₁ f₂ _ hf₁ _ ih₁ ih₂
    have hsum : (fun x' : (ℝ ∙ e)ᗮ ↦
        ∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          (f₁ + f₂) ((x' : E) + y • e) ∂Measure.count) =
        (fun x' : (ℝ ∙ e)ᗮ ↦ (∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
            f₁ ((x' : E) + y • e) ∂Measure.count) +
          ∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
            f₂ ((x' : E) + y • e) ∂Measure.count) := by
      funext x'
      exact lintegral_add_left (hf₁.comp (isometry_add_smul_unit he x').continuous.measurable) _
    rw [hsum]
    exact ih₁.add ih₂
  · intro f hf hmono ih
    have hsup : (fun x' : (ℝ ∙ e)ᗮ ↦
        ∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          (fun x ↦ ⨆ n, f n x) ((x' : E) + y • e) ∂Measure.count) =
        fun x' : (ℝ ∙ e)ᗮ ↦ ⨆ n, ∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          f n ((x' : E) + y • e) ∂Measure.count := by
      funext x'
      exact lintegral_iSup
        (fun n ↦ (hf n).comp (isometry_add_smul_unit he x').continuous.measurable)
        (fun i j hij y ↦ hmono hij _)
    rw [hsup]
    exact AEMeasurable.iSup ih

/-- **Rectifiable coarea formula on reduced boundaries (`Measure.count` form).** For any unit
vector `e : E`, subset `s : Set E`, and Borel measurable `g : E → ℝ≥0∞`,
`∫⁻ x in ∂* s, g x * ENNReal.ofReal |⟪e, ν_s x⟫| ∂μHE[n - 1] =
∫⁻ x' : (ℝ ∙ e)ᗮ, ∫⁻ y in (∂* s)_{x'}, g (x' + y • e) ∂Measure.count`. -/
theorem lintegral_mul_abs_inner_outerNormal_reducedBoundary_eq_count {e : E} (he : ‖e‖ = 1)
    (s : Set E) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in reducedBoundary volume ⊤ s,
        g x * ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫| ∂μHE[finrank ℝ E - 1] =
      ∫⁻ x' : (ℝ ∙ e)ᗮ,
        ∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          g ((x' : E) + y • e) ∂Measure.count := by
  let k := finrank ℝ E - 1
  let M := reducedBoundary volume ⊤ s
  let π : E →L[ℝ] (ℝ ∙ e)ᗮ := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  have hloc : IsLocallyFiniteMeasure (μHE[k].restrict M) :=
    isLocallyFiniteMeasure_restrict_reducedBoundary s
  have hMm : MeasurableSet M := measurableSet_reducedBoundary_measurability
  have hMrect : CountablyRectifiable k M := countablyRectifiable_reducedBoundary
  have hdim : finrank ℝ (ℝ ∙ e)ᗮ ≤ k := (finrank_orthogonal_span_unit he).le
  have hπLip : LipschitzOnWith 1 π M :=
    (π.lipschitzWith.weaken (by exact_mod_cast
      Submodule.orthogonalProjectionOnto_norm_le (ℝ ∙ e)ᗮ)).lipschitzOnWith
  have hcoarea := lintegral_approxTangentialCojacobian_mul_eq_lintegral_setLIntegral_fiber
    hdim hMm hMrect hπLip hg
  have hsub0 : k - finrank ℝ (ℝ ∙ e)ᗮ = 0 := by rw [finrank_orthogonal_span_unit he, Nat.sub_self]
  rw [hsub0] at hcoarea
  have hlhs : (∫⁻ x in M, g x * ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫| ∂μHE[k]) =
      ∫⁻ x in M, ENNReal.ofReal (approxTangentialCojacobian k π M x) * g x ∂μHE[k] := by
    refine setLIntegral_congr_fun_ae hMm ?_
    filter_upwards [ae_approxTangentialCojacobian_orthogonalProjection_reducedBoundary he s]
      with x hx hxM
    rw [hx hxM, mul_comm]
  rw [hlhs, hcoarea]
  refine lintegral_congr fun x' ↦ ?_
  exact setLIntegral_fiber_eq_count he hMm hg x'

/-- **Rectifiable coarea formula on reduced boundaries (`μHE[0]` form).** -/
theorem lintegral_mul_abs_inner_outerNormal_reducedBoundary {e : E} (he : ‖e‖ = 1)
    (s : Set E) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in reducedBoundary volume ⊤ s,
        g x * ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫| ∂μHE[finrank ℝ E - 1] =
      ∫⁻ x' : (ℝ ∙ e)ᗮ,
        ∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          g ((x' : E) + y • e) ∂μHE[0] := by
  simpa only [Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_eq_count] using
    lintegral_mul_abs_inner_outerNormal_reducedBoundary_eq_count he s hg

/-- **Unweighted rectifiable coarea formula on reduced boundaries.** -/
theorem lintegral_abs_inner_outerNormal_reducedBoundary_eq_count {e : E} (he : ‖e‖ = 1)
    (s : Set E) :
    ∫⁻ x in reducedBoundary volume ⊤ s,
        ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫| ∂μHE[finrank ℝ E - 1] =
      ∫⁻ x' : (ℝ ∙ e)ᗮ,
        Measure.count {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} := by
  simpa using lintegral_mul_abs_inner_outerNormal_reducedBoundary_eq_count he s (g := 1)
    measurable_one

private lemma lintegral_mul_abs_inner_outerNormal_reducedBoundary_of_nonneg {e : E} (he : ‖e‖ = 1)
    (s : Set E) {g : E → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hint : IntegrableOn (fun x ↦ g x * |⟪e, outerNormal volume ⊤ s x⟫|)
      (reducedBoundary volume ⊤ s) μHE[finrank ℝ E - 1]) :
    (∀ᵐ x' : (ℝ ∙ e)ᗮ, IntegrableOn (fun y : ℝ ↦ g ((x' : E) + y • e))
      {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} Measure.count) ∧
    Integrable (fun x' : (ℝ ∙ e)ᗮ ↦
      ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        g ((x' : E) + y • e) ∂Measure.count) volume ∧
    ∫ x in reducedBoundary volume ⊤ s, g x * |⟪e, outerNormal volume ⊤ s x⟫|
        ∂μHE[finrank ℝ E - 1] =
      ∫ x' : (ℝ ∙ e)ᗮ,
        ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          g ((x' : E) + y • e) ∂Measure.count := by
  have hco := lintegral_mul_abs_inner_outerNormal_reducedBoundary_eq_count he s
    (ENNReal.measurable_ofReal.comp hg)
  have hfin_lhs : ∫⁻ x in reducedBoundary volume ⊤ s,
      ENNReal.ofReal (g x) * ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫|
        ∂μHE[finrank ℝ E - 1] < ⊤ := by
    have hlt := hint.2
    rw [hasFiniteIntegral_iff_eNorm] at hlt
    refine lt_of_eq_of_lt ?_ hlt
    refine setLIntegral_congr_fun measurableSet_reducedBoundary_measurability fun x _ ↦ ?_
    rw [← ENNReal.ofReal_mul (hg0 x), Real.eNorm_of_nonneg (mul_nonneg (hg0 x) (abs_nonneg _))]
  have hfin_rhs : ∫⁻ x' : (ℝ ∙ e)ᗮ,
      ∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        ENNReal.ofReal (g ((x' : E) + y • e)) ∂Measure.count < ⊤ := hco ▸ hfin_lhs
  have haem := aemeasurable_lintegral_count_reducedBoundary_lineSection he s
    (ENNReal.measurable_ofReal.comp hg)
  have hae_fin : ∀ᵐ x' : (ℝ ∙ e)ᗮ,
      ∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        ENNReal.ofReal (g ((x' : E) + y • e)) ∂Measure.count < ⊤ :=
    ae_lt_top' haem hfin_rhs.ne
  have hae_int : ∀ᵐ x' : (ℝ ∙ e)ᗮ, IntegrableOn (fun y : ℝ ↦ g ((x' : E) + y • e))
      {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} Measure.count := by
    filter_upwards [hae_fin] with x' hx'
    refine ⟨(hg.comp (isometry_add_smul_unit he x').continuous.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_eq_of_lt ?_ hx'
    exact lintegral_congr fun y ↦ Real.eNorm_of_nonneg (hg0 _)
  have htoReal_ae : (fun x' : (ℝ ∙ e)ᗮ ↦
      ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        g ((x' : E) + y • e) ∂Measure.count) =ᵐ[volume]
      fun x' : (ℝ ∙ e)ᗮ ↦
        (∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          ENNReal.ofReal (g ((x' : E) + y • e)) ∂Measure.count).toReal := by
    filter_upwards [hae_int] with x' hx'
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y ↦ hg0 _)
      hx'.aestronglyMeasurable]
  have hint_outer : Integrable (fun x' : (ℝ ∙ e)ᗮ ↦
      ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        g ((x' : E) + y • e) ∂Measure.count) volume := by
    refine Integrable.congr ?_ htoReal_ae.symm
    exact integrable_toReal_of_lintegral_ne_top haem hfin_rhs.ne
  refine ⟨hae_int, hint_outer, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ mul_nonneg (hg0 x) (abs_nonneg _)) hint.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x' ↦ integral_nonneg fun y ↦ hg0 _) hint_outer.aestronglyMeasurable]
  congr 1
  have hlhs_eq : (∫⁻ x in reducedBoundary volume ⊤ s,
      ENNReal.ofReal (g x * |⟪e, outerNormal volume ⊤ s x⟫|) ∂μHE[finrank ℝ E - 1]) =
      ∫⁻ x in reducedBoundary volume ⊤ s,
        (ENNReal.ofReal ∘ g) x * ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫|
          ∂μHE[finrank ℝ E - 1] :=
    setLIntegral_congr_fun measurableSet_reducedBoundary_measurability fun x _ ↦
      ENNReal.ofReal_mul (hg0 x)
  rw [hlhs_eq, hco]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_fin, htoReal_ae] with x' hx' heq
  rw [heq, ENNReal.ofReal_toReal hx'.ne]
  rfl

/-- **Bochner real-valued rectifiable coarea formula on reduced boundaries.** If `g : E → ℝ` is
Borel measurable and `x ↦ g x * |⟪e, outerNormal volume ⊤ s x⟫|` is integrable on
`reducedBoundary volume ⊤ s` with respect to `μHE[n - 1]`, then the slice functions are
`Measure.count`-integrable for almost every `x' ∈ (ℝ ∙ e)ᗮ`, their counting integrals are
`volume`-integrable on `(ℝ ∙ e)ᗮ`, and the integral identity holds. -/
theorem integral_mul_abs_inner_outerNormal_reducedBoundary {e : E} (he : ‖e‖ = 1)
    (s : Set E) {g : E → ℝ} (hg : Measurable g)
    (hint : IntegrableOn (fun x ↦ g x * |⟪e, outerNormal volume ⊤ s x⟫|)
      (reducedBoundary volume ⊤ s) μHE[finrank ℝ E - 1]) :
    (∀ᵐ x' : (ℝ ∙ e)ᗮ, IntegrableOn (fun y : ℝ ↦ g ((x' : E) + y • e))
      {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} Measure.count) ∧
    Integrable (fun x' : (ℝ ∙ e)ᗮ ↦
      ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        g ((x' : E) + y • e) ∂Measure.count) volume ∧
    ∫ x in reducedBoundary volume ⊤ s, g x * |⟪e, outerNormal volume ⊤ s x⟫|
        ∂μHE[finrank ℝ E - 1] =
      ∫ x' : (ℝ ∙ e)ᗮ,
        ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          g ((x' : E) + y • e) ∂Measure.count := by
  let gPos : E → ℝ := fun x ↦ max (g x) 0
  let gNeg : E → ℝ := fun x ↦ max (-g x) 0
  have hgPos_m : Measurable gPos := hg.max measurable_const
  have hgNeg_m : Measurable gNeg := hg.neg.max measurable_const
  have hIntPos : IntegrableOn (fun x ↦ gPos x * |⟪e, outerNormal volume ⊤ s x⟫|)
      (reducedBoundary volume ⊤ s) μHE[finrank ℝ E - 1] := by
    refine hint.norm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · have hmeas_abs : Measurable fun x ↦ |⟪e, outerNormalBorel volume ⊤ s x⟫| :=
        continuous_abs.measurable.comp
          (continuous_inner.measurable.comp (measurable_const.prodMk measurable_outerNormalBorel))
      refine (hgPos_m.mul hmeas_abs).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with x hx
      simp [outerNormalBorel_of_mem hx]
    · rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (abs_nonneg _)),
        Real.norm_eq_abs, abs_mul, abs_abs]
      exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _)
  have hIntNeg : IntegrableOn (fun x ↦ gNeg x * |⟪e, outerNormal volume ⊤ s x⟫|)
      (reducedBoundary volume ⊤ s) μHE[finrank ℝ E - 1] := by
    refine hint.norm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · have hmeas_abs : Measurable fun x ↦ |⟪e, outerNormalBorel volume ⊤ s x⟫| :=
        continuous_abs.measurable.comp
          (continuous_inner.measurable.comp (measurable_const.prodMk measurable_outerNormalBorel))
      refine (hgNeg_m.mul hmeas_abs).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with x hx
      simp [outerNormalBorel_of_mem hx]
    · rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (abs_nonneg _)),
        Real.norm_eq_abs, abs_mul, abs_abs]
      exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (abs_nonneg _)
  obtain ⟨hPos_fib, hPos_int, hPos_eq⟩ :=
    lintegral_mul_abs_inner_outerNormal_reducedBoundary_of_nonneg he s hgPos_m
      (fun _ ↦ le_max_right _ _) hIntPos
  obtain ⟨hNeg_fib, hNeg_int, hNeg_eq⟩ :=
    lintegral_mul_abs_inner_outerNormal_reducedBoundary_of_nonneg he s hgNeg_m
      (fun _ ↦ le_max_right _ _) hIntNeg
  have hsplit (x : E) : g x = gPos x - gNeg x := by
    dsimp [gPos, gNeg]
    rcases le_total (g x) 0 with h | h <;> simp [h, neg_nonneg.mpr]
  have hae_fib : ∀ᵐ x' : (ℝ ∙ e)ᗮ, IntegrableOn (fun y : ℝ ↦ g ((x' : E) + y • e))
      {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} Measure.count := by
    filter_upwards [hPos_fib, hNeg_fib] with x' hp hn
    exact (hp.sub hn).congr (Eventually.of_forall fun y ↦ (hsplit _).symm)
  have hfib_sub : (fun x' : (ℝ ∙ e)ᗮ ↦
      ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        g ((x' : E) + y • e) ∂Measure.count) =ᵐ[volume]
      fun x' : (ℝ ∙ e)ᗮ ↦
        (∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
            gPos ((x' : E) + y • e) ∂Measure.count) -
          ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
            gNeg ((x' : E) + y • e) ∂Measure.count := by
    filter_upwards [hPos_fib, hNeg_fib] with x' hp hn
    rw [← integral_sub hp hn]
    refine setIntegral_congr_fun
      (measurableSet_reducedBoundary_measurability.preimage
        (isometry_add_smul_unit he x').continuous.measurable)
      fun y _ ↦ hsplit _
  have hint_outer := (hPos_int.sub hNeg_int).congr hfib_sub.symm
  refine ⟨hae_fib, hint_outer, ?_⟩
  have hlhs_split : (∫ x in reducedBoundary volume ⊤ s,
      g x * |⟪e, outerNormal volume ⊤ s x⟫| ∂μHE[finrank ℝ E - 1]) =
      (∫ x in reducedBoundary volume ⊤ s,
          gPos x * |⟪e, outerNormal volume ⊤ s x⟫| ∂μHE[finrank ℝ E - 1]) -
        ∫ x in reducedBoundary volume ⊤ s,
          gNeg x * |⟪e, outerNormal volume ⊤ s x⟫| ∂μHE[finrank ℝ E - 1] := by
    rw [← integral_sub hIntPos hIntNeg]
    refine setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun x _ ↦ ?_
    rw [← sub_mul, ← hsplit]
  rw [hlhs_split, hPos_eq, hNeg_eq, ← integral_sub hPos_int hNeg_int]
  exact integral_congr_ae hfib_sub.symm

/-- **Vector-valued Bochner rectifiable coarea formula on reduced boundaries.** For any
finite-dimensional real inner product space `F`, Borel measurable `g : E → F`, and integrable
`x ↦ |⟪e, outerNormal volume ⊤ s x⟫| • g x` on `∂* s`, the slice integrals are integrable and
satisfy the vector-valued coarea identity. -/
theorem integral_abs_inner_outerNormal_smul_reducedBoundary {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {e : E} (he : ‖e‖ = 1) (s : Set E) {g : E → F} (hg : Measurable g)
    (hint : IntegrableOn (fun x ↦ |⟪e, outerNormal volume ⊤ s x⟫| • g x)
      (reducedBoundary volume ⊤ s) μHE[finrank ℝ E - 1]) :
    (∀ᵐ x' : (ℝ ∙ e)ᗮ, IntegrableOn (fun y : ℝ ↦ g ((x' : E) + y • e))
      {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} Measure.count) ∧
    Integrable (fun x' : (ℝ ∙ e)ᗮ ↦
      ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        g ((x' : E) + y • e) ∂Measure.count) volume ∧
    ∫ x in reducedBoundary volume ⊤ s, |⟪e, outerNormal volume ⊤ s x⟫| • g x
        ∂μHE[finrank ℝ E - 1] =
      ∫ x' : (ℝ ∙ e)ᗮ,
        ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          g ((x' : E) + y • e) ∂Measure.count := by
  let b := stdOrthonormalBasis ℝ F
  have hcoord (i : Fin (finrank ℝ F)) :
      (∀ᵐ x' : (ℝ ∙ e)ᗮ, IntegrableOn (fun y : ℝ ↦ ⟪b i, g ((x' : E) + y • e)⟫)
        {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} Measure.count) ∧
      Integrable (fun x' : (ℝ ∙ e)ᗮ ↦
        ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          ⟪b i, g ((x' : E) + y • e)⟫ ∂Measure.count) volume ∧
      ∫ x in reducedBoundary volume ⊤ s, ⟪b i, g x⟫ * |⟪e, outerNormal volume ⊤ s x⟫|
          ∂μHE[finrank ℝ E - 1] =
        ∫ x' : (ℝ ∙ e)ᗮ,
          ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
            ⟪b i, g ((x' : E) + y • e)⟫ ∂Measure.count := by
    refine integral_mul_abs_inner_outerNormal_reducedBoundary he s
      ((innerSL ℝ (b i)).continuous.measurable.comp hg) ?_
    have h1 := (innerSL ℝ (b i)).integrable_comp hint
    refine h1.congr (Eventually.of_forall fun x ↦ ?_)
    simp [mul_comm]
  have hae_fib : ∀ᵐ x' : (ℝ ∙ e)ᗮ, IntegrableOn (fun y : ℝ ↦ g ((x' : E) + y • e))
      {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} Measure.count := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hcoord i).1] with x' hx'
    have hsum : IntegrableOn (fun y : ℝ ↦ ∑ i, ⟪b i, g ((x' : E) + y • e)⟫ • b i)
        {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s} Measure.count :=
      integrable_finsetSum _ fun i _ ↦ (hx' i).smul_const (b i)
    refine hsum.congr (Eventually.of_forall fun y ↦ b.sum_repr' (g ((x' : E) + y • e)))
  have hfib_eq : (fun x' : (ℝ ∙ e)ᗮ ↦
      ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        g ((x' : E) + y • e) ∂Measure.count) =ᵐ[volume]
      fun x' : (ℝ ∙ e)ᗮ ↦ ∑ i,
        (∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          ⟪b i, g ((x' : E) + y • e)⟫ ∂Measure.count) • b i := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hcoord i).1] with x' hx'
    calc ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
            g ((x' : E) + y • e) ∂Measure.count
        = ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
            ∑ i, ⟪b i, g ((x' : E) + y • e)⟫ • b i ∂Measure.count :=
          setIntegral_congr_fun
            (measurableSet_reducedBoundary_measurability.preimage
              (isometry_add_smul_unit he x').continuous.measurable)
            fun y _ ↦ (b.sum_repr' _).symm
      _ = ∑ i, ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
            ⟪b i, g ((x' : E) + y • e)⟫ • b i ∂Measure.count :=
          integral_finsetSum _ fun i _ ↦ (hx' i).smul_const (b i)
      _ = _ := Finset.sum_congr rfl fun i _ ↦ integral_smul_const _ _
  have hint_outer : Integrable (fun x' : (ℝ ∙ e)ᗮ ↦
      ∫ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        g ((x' : E) + y • e) ∂Measure.count) volume :=
    (integrable_finsetSum _ fun i _ ↦ (hcoord i).2.1.smul_const (b i)).congr hfib_eq.symm
  refine ⟨hae_fib, hint_outer, ?_⟩
  rw [integral_congr_ae hfib_eq,
    integral_finsetSum _ fun i _ ↦ (hcoord i).2.1.smul_const (b i)]
  rw [← b.sum_repr' (∫ x in reducedBoundary volume ⊤ s,
    |⟪e, outerNormal volume ⊤ s x⟫| • g x ∂μHE[finrank ℝ E - 1])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_const]
  congr 1
  change (innerSL ℝ (b i)) (∫ x in reducedBoundary volume ⊤ s,
      |⟪e, outerNormal volume ⊤ s x⟫| • g x ∂μHE[finrank ℝ E - 1]) = _
  rw [← (innerSL ℝ (b i)).integral_comp_comm hint]
  simpa only [innerSL_apply_apply, real_inner_smul_right, mul_comm] using (hcoord i).2.2

end RectifiableCoarea

/-! ### Part 2: Sphere Fubini Selection of Good Directions -/

section SphereFubini

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **vertical reduced boundary** of `s ⊆ E` in direction `u : E`: the subset of
`TauCeti.reducedBoundary volume ⊤ s` where the measure-theoretic outer unit normal is orthogonal
to `u`. -/
noncomputable def verticalReducedBoundary (s : Set E) (u : E) : Set E :=
  {x ∈ reducedBoundary volume ⊤ s | ⟪u, outerNormal volume ⊤ s x⟫ = 0}

/-- Unfolding definition of `MeasureTheory.verticalReducedBoundary`. -/
theorem verticalReducedBoundary_def (s : Set E) (u : E) :
    verticalReducedBoundary s u =
      {x ∈ reducedBoundary volume ⊤ s | ⟪u, outerNormal volume ⊤ s x⟫ = 0} := rfl

/-- Membership characterization of `MeasureTheory.verticalReducedBoundary`. -/
@[simp, grind =] theorem mem_verticalReducedBoundary {s : Set E} {u x : E} :
    x ∈ verticalReducedBoundary s u ↔
      x ∈ reducedBoundary volume ⊤ s ∧ ⟪u, outerNormal volume ⊤ s x⟫ = 0 := Iff.rfl

/-- `verticalReducedBoundary s u` is a subset of `reducedBoundary volume ⊤ s`. -/
theorem verticalReducedBoundary_subset (s : Set E) (u : E) :
    verticalReducedBoundary s u ⊆ reducedBoundary volume ⊤ s := fun _ hx ↦ hx.1

/-- `verticalReducedBoundary s u` is Borel measurable. -/
theorem measurableSet_verticalReducedBoundary (s : Set E) (u : E) :
    MeasurableSet (verticalReducedBoundary s u) := by
  have heq : verticalReducedBoundary s u =
      reducedBoundary volume ⊤ s ∩ {x : E | ⟪u, outerNormalBorel volume ⊤ s x⟫ = 0} := by
    ext x
    simp only [mem_verticalReducedBoundary, mem_inter_iff, mem_ofPred_eq]
    exact and_congr_right fun hx ↦ by rw [outerNormalBorel_of_mem hx]
  rw [heq]
  exact measurableSet_reducedBoundary_measurability.inter
    (measurableSet_eq_fun (continuous_inner.measurable.comp
      (measurable_const.prodMk measurable_outerNormalBorel)) measurable_const)

/-- `verticalReducedBoundary` depends only on the `volume`-almost-everywhere equivalence class of
`s`. -/
theorem verticalReducedBoundary_congr_ae {s t : Set E} (hst : s =ᵐ[volume] t) (u : E) :
    verticalReducedBoundary s u = verticalReducedBoundary t u := by
  have hst' : s =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] t := by
    rwa [Opens.coe_top, Measure.restrict_univ]
  simp only [verticalReducedBoundary_def, reducedBoundary_congr_ae hst', outerNormal_congr_ae hst']

/-- The set of **good Steiner directions** for `s ⊆ E`: unit vectors `u ∈ Metric.sphere 0 1` whose
vertical reduced boundary has zero `(n - 1)`-dimensional Euclidean Hausdorff measure. -/
def goodSteinerDirections (s : Set E) : Set E :=
  {u ∈ sphere (0 : E) 1 | μHE[finrank ℝ E - 1] (verticalReducedBoundary s u) = 0}

/-- Unfolding definition of `MeasureTheory.goodSteinerDirections`. -/
theorem goodSteinerDirections_def (s : Set E) :
    goodSteinerDirections s =
      {u ∈ sphere (0 : E) 1 | μHE[finrank ℝ E - 1] (verticalReducedBoundary s u) = 0} := rfl

/-- Membership characterization of `MeasureTheory.goodSteinerDirections`. -/
@[simp, grind =] theorem mem_goodSteinerDirections {s : Set E} {u : E} :
    u ∈ goodSteinerDirections s ↔
      u ∈ sphere (0 : E) 1 ∧ μHE[finrank ℝ E - 1] (verticalReducedBoundary s u) = 0 := Iff.rfl

/-- Every good Steiner direction lies on the unit sphere. -/
theorem goodSteinerDirections_subset_sphere (s : Set E) :
    goodSteinerDirections s ⊆ sphere (0 : E) 1 := fun _ hu ↦ hu.1

/-- `goodSteinerDirections` depends only on the `volume`-almost-everywhere equivalence class of
`s`. -/
theorem goodSteinerDirections_congr_ae {s t : Set E} (hst : s =ᵐ[volume] t) :
    goodSteinerDirections s = goodSteinerDirections t := by
  simp only [goodSteinerDirections_def, verticalReducedBoundary_congr_ae hst]

private lemma euclideanHausdorffMeasure_sphere_inter_orthogonal_eq_zero {ν : E} (hν : ‖ν‖ = 1) :
    μHE[finrank ℝ E - 1] (sphere (0 : E) 1 ∩ {u : E | ⟪u, ν⟫ = 0}) = 0 := by
  have h1 : 1 ≤ finrank ℝ E := one_le_finrank_of_norm_eq_one hν
  rcases eq_or_lt_of_le h1 with hn1 | hn2
  · have hemp : sphere (0 : E) 1 ∩ {u : E | ⟪u, ν⟫ = 0} = ∅ := by
      refine eq_empty_of_forall_notMem fun u ⟨huS, hu0⟩ ↦ ?_
      have horth : u ∈ (ℝ ∙ ν)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hu0
      have hfin0 : finrank ℝ (ℝ ∙ ν)ᗮ = 0 := by rw [finrank_orthogonal_span_unit hν]; omega
      have : Subsingleton (ℝ ∙ ν)ᗮ := finrank_zero_iff.mp hfin0
      have hu_zero : u = 0 := congrArg Subtype.val (Subsingleton.elim (⟨u, horth⟩ : (ℝ ∙ ν)ᗮ) 0)
      rw [mem_sphere_zero_iff_norm, hu_zero, norm_zero] at huS
      exact zero_ne_one huS
    rw [hemp, measure_empty]
  · let K : Submodule ℝ E := (ℝ ∙ ν)ᗮ
    have himg : sphere (0 : E) 1 ∩ {u : E | ⟪u, ν⟫ = 0} =
        K.subtypeₗᵢ '' sphere (0 : K) 1 := by
      ext u; constructor
      · rintro ⟨huS, hu0⟩
        have hmem : u ∈ K := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hu0
        refine ⟨⟨u, hmem⟩, ?_, rfl⟩
        simpa [mem_sphere_zero_iff_norm] using huS
      · rintro ⟨w, hwS, rfl⟩
        exact ⟨by simpa [mem_sphere_zero_iff_norm] using hwS,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2⟩
    rw [himg, euclideanHausdorffMeasure_image_eq_of_dist_eq
      (fun x _ y _ ↦ K.subtypeₗᵢ.isometry.dist_eq x y)]
    have hlt : finrank ℝ K - 1 < finrank ℝ E - 1 := by
      rw [finrank_orthogonal_span_unit hν]; omega
    have hfin : μHE[finrank ℝ K - 1] (sphere (0 : K) 1) ≠ ⊤ := by
      rw [euclideanHausdorffMeasure_sphere_zero_one]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
    exact (Measure.euclideanHausdorffMeasure_zero_or_top hlt
      (sphere (0 : K) 1)).resolve_right hfin

/-- **Sphere Fubini theorem for good Steiner directions.** For every subset `s ⊆ E`, the set of
directions on the unit sphere whose vertical reduced boundary has positive `μHE[n - 1]`-measure is
`μHE[n - 1]`-null. -/
theorem euclideanHausdorffMeasure_sphere_sdiff_goodSteinerDirections (s : Set E) :
    μHE[finrank ℝ E - 1] (sphere (0 : E) 1 \ goodSteinerDirections s) = 0 := by
  let k := finrank ℝ E - 1
  let μS : Measure E := μHE[k].restrict (sphere (0 : E) 1)
  let μR : Measure E := μHE[k].restrict (reducedBoundary volume ⊤ s)
  have hSfin : IsFiniteMeasure μS := ⟨by
    rw [Measure.restrict_apply_univ, euclideanHausdorffMeasure_sphere_zero_one]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top⟩
  have hRloc : IsLocallyFiniteMeasure μR := isLocallyFiniteMeasure_restrict_reducedBoundary s
  let A : Set (E × E) := {p | ⟪p.1, outerNormalBorel volume ⊤ s p.2⟫ = 0}
  have hAm : MeasurableSet A :=
    measurableSet_eq_fun (continuous_inner.measurable.comp
      (measurable_fst.prodMk (measurable_outerNormalBorel.comp measurable_snd))) measurable_const
  have hswap : (∫⁻ u, ∫⁻ x, A.indicator (1 : E × E → ℝ≥0∞) (u, x) ∂μR ∂μS) =
      ∫⁻ x, ∫⁻ u, A.indicator (1 : E × E → ℝ≥0∞) (u, x) ∂μS ∂μR :=
    lintegral_lintegral_swap (measurable_one.indicator hAm).aemeasurable
  have hrhs : (∫⁻ x, ∫⁻ u, A.indicator (1 : E × E → ℝ≥0∞) (u, x) ∂μS ∂μR) = 0 := by
    refine (lintegral_eq_zero_iff' ?_).mpr ?_
    · exact ((measurable_one.indicator hAm).aemeasurable.lintegral_prod_left')
    · filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with x hx
      have hsec : (fun u : E ↦ A.indicator (1 : E × E → ℝ≥0∞) (u, x)) =
          {u : E | ⟪u, outerNormal volume ⊤ s x⟫ = 0}.indicator 1 := by
        funext u
        by_cases h0 : ⟪u, outerNormal volume ⊤ s x⟫ = 0 <;>
          simp [A, h0, outerNormalBorel_of_mem hx]
      have hmeas_x : MeasurableSet {u : E | ⟪u, outerNormal volume ⊤ s x⟫ = 0} :=
        measurableSet_eq_fun (continuous_inner.measurable.comp
          (measurable_id.prodMk measurable_const)) measurable_const
      change (∫⁻ u, A.indicator (1 : E × E → ℝ≥0∞) (u, x) ∂μS) = 0
      rw [hsec, lintegral_indicator_one hmeas_x, Measure.restrict_apply hmeas_x, inter_comm]
      exact euclideanHausdorffMeasure_sphere_inter_orthogonal_eq_zero (norm_outerNormal hx)
  have hlhs0 : (∫⁻ u, ∫⁻ x, A.indicator (1 : E × E → ℝ≥0∞) (u, x) ∂μR ∂μS) = 0 :=
    hswap.trans hrhs
  have hae0 : ∀ᵐ u ∂μS, (∫⁻ x, A.indicator (1 : E × E → ℝ≥0∞) (u, x) ∂μR) = 0 :=
    (lintegral_eq_zero_iff'
      (measurable_one.indicator hAm).aemeasurable.lintegral_prod_right').mp hlhs0
  have hae_good : ∀ᵐ u ∂μS, μHE[k] (verticalReducedBoundary s u) = 0 := by
    filter_upwards [hae0] with u hu
    have hsec : (fun x : E ↦ A.indicator (1 : E × E → ℝ≥0∞) (u, x)) =
        {x : E | ⟪u, outerNormalBorel volume ⊤ s x⟫ = 0}.indicator 1 := by
      funext x; by_cases h0 : ⟪u, outerNormalBorel volume ⊤ s x⟫ = 0 <;> simp [A, h0]
    have hmeas_u : MeasurableSet {x : E | ⟪u, outerNormalBorel volume ⊤ s x⟫ = 0} :=
      measurableSet_eq_fun (continuous_inner.measurable.comp
        (measurable_const.prodMk measurable_outerNormalBorel)) measurable_const
    rw [hsec, lintegral_indicator_one hmeas_u, Measure.restrict_apply hmeas_u] at hu
    have heq : {x : E | ⟪u, outerNormalBorel volume ⊤ s x⟫ = 0} ∩ reducedBoundary volume ⊤ s =
        verticalReducedBoundary s u := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_verticalReducedBoundary]
      exact ⟨fun ⟨h0, hx⟩ ↦ ⟨hx, by rwa [outerNormalBorel_of_mem hx] at h0⟩,
        fun ⟨hx, h0⟩ ↦ ⟨by rwa [outerNormalBorel_of_mem hx], hx⟩⟩
    rwa [heq] at hu
  have hsdiff : sphere (0 : E) 1 \ goodSteinerDirections s =
      {u : E | ¬ μHE[k] (verticalReducedBoundary s u) = 0} ∩ sphere (0 : E) 1 := by
    ext u; simp [goodSteinerDirections_def]; tauto
  rw [hsdiff, ← Measure.restrict_apply' isClosed_sphere.measurableSet]
  exact ae_iff.mp hae_good

private lemma euclideanHausdorffMeasure_ball_inter_sphere_pos {v : E} (hv : v ∈ sphere (0 : E) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    0 < μHE[finrank ℝ E - 1] (ball v δ ∩ sphere (0 : E) 1) := by
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  have h1 : 1 ≤ finrank ℝ E := one_le_finrank_of_norm_eq_one hv1
  have hrot (w : E) (hw : w ∈ sphere (0 : E) 1) : ∃ L : E ≃ₗᵢ[ℝ] E, L v = w := by
    by_cases hvw : v = w
    · exact ⟨LinearIsometryEquiv.refl ℝ E, hvw⟩
    · have hvw_ne : v - w ≠ 0 := sub_ne_zero.mpr hvw
      have hvw_pos : 0 < ‖v - w‖ := norm_pos_iff.mpr hvw_ne
      let u : E := ‖v - w‖⁻¹ • (v - w)
      have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hvw_pos.ne']
      let K : Submodule ℝ E := (ℝ ∙ u)ᗮ
      refine ⟨K.reflection, ?_⟩
      have hhw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
      have h2inner : 2 * ⟪v - w, v⟫ = ‖v - w‖ ^ 2 := by
        have h := norm_sub_sq_real v w
        rw [hv1, hhw1, real_inner_comm w v] at h
        rw [inner_sub_left, real_inner_self_eq_norm_sq, hv1]
        linarith
      have hproj : (ℝ ∙ u).starProjection v = (2⁻¹ : ℝ) • (v - w) := by
        rw [Submodule.starProjection_unit_singleton (𝕜 := ℝ) hu1 v]
        simp only [u, real_inner_smul_left, smul_smul]
        congr 1
        have hne : ‖v - w‖ ≠ 0 := hvw_pos.ne'
        field_simp [hne]
        linarith
      rw [Submodule.reflection_apply, Submodule.starProjection_orthogonal_val, hproj]
      module
  have hball_eq (w : E) (hw : w ∈ sphere (0 : E) 1) :
      μHE[finrank ℝ E - 1] (ball w δ ∩ sphere (0 : E) 1) =
        μHE[finrank ℝ E - 1] (ball v δ ∩ sphere (0 : E) 1) := by
    obtain ⟨L, hLv⟩ := hrot w hw
    have himg : L '' (ball v δ ∩ sphere (0 : E) 1) = ball w δ ∩ sphere (0 : E) 1 := by
      ext z; constructor
      · rintro ⟨x, ⟨hxv, hxS⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [mem_ball, ← hLv, L.dist_map]; exact hxv
        · rw [mem_sphere_zero_iff_norm, L.norm_map]; exact mem_sphere_zero_iff_norm.mp hxS
      · rintro ⟨hzw, hzS⟩
        refine ⟨L.symm z, ⟨?_, ?_⟩, L.apply_symm_apply z⟩
        · rw [mem_ball, ← L.dist_map, L.apply_symm_apply, hLv]; exact hzw
        · rw [mem_sphere_zero_iff_norm, L.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp hzS
    rw [← himg, euclideanHausdorffMeasure_image_eq_of_dist_eq
      (fun x _ y _ ↦ L.isometry.dist_eq x y)]
  obtain ⟨t, htS, hcov⟩ := (isCompact_sphere (0 : E) 1).elim_nhds_subcover
    (fun w : E ↦ ball w δ) (fun w _ ↦ ball_mem_nhds w hδ)
  by_contra hle
  have hzero : μHE[finrank ℝ E - 1] (ball v δ ∩ sphere (0 : E) 1) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hS0 : μHE[finrank ℝ E - 1] (sphere (0 : E) 1) = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc μHE[finrank ℝ E - 1] (sphere (0 : E) 1)
        ≤ μHE[finrank ℝ E - 1] (⋃ w ∈ t, ball w δ ∩ sphere (0 : E) 1) :=
          measure_mono fun x hx ↦ by
            obtain ⟨w, hwt, hxw⟩ := mem_iUnion₂.mp (hcov hx)
            exact mem_iUnion₂.mpr ⟨w, hwt, hxw, hx⟩
      _ ≤ ∑ w ∈ t, μHE[finrank ℝ E - 1] (ball w δ ∩ sphere (0 : E) 1) :=
          measure_biUnion_finset_le _ _
      _ = 0 := Finset.sum_eq_zero fun w hwt ↦ (hball_eq w (htS w hwt)).trans hzero
  have hSpos : 0 < μHE[finrank ℝ E - 1] (sphere (0 : E) 1) := by
    rw [euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
      (Nat.sub_add_cancel h1).symm]
    exact ENNReal.ofReal_pos.mpr (roundSphereVolume_pos _)
  exact hSpos.ne' hS0

/-- **Countable-family good-direction selection inside spherical caps.** For any countable family
`s : ℕ → Set E`, any unit vector `v ∈ Metric.sphere 0 1`, and any `δ > 0`, there exists a unit
vector `u ∈ Metric.ball v δ ∩ Metric.sphere 0 1` that is a good Steiner direction for every `s k`.
-/
theorem exists_mem_ball_inter_sphere_forall_goodSteinerDirections (s : ℕ → Set E)
    {v : E} (hv : v ∈ sphere (0 : E) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u ∈ ball v δ ∩ sphere (0 : E) 1, ∀ k : ℕ, u ∈ goodSteinerDirections (s k) := by
  let bad : Set E := ⋃ k : ℕ, sphere (0 : E) 1 \ goodSteinerDirections (s k)
  have hbad0 : μHE[finrank ℝ E - 1] bad = 0 :=
    measure_iUnion_null fun k ↦ euclideanHausdorffMeasure_sphere_sdiff_goodSteinerDirections (s k)
  have hpos := euclideanHausdorffMeasure_ball_inter_sphere_pos hv hδ
  have hne : ((ball v δ ∩ sphere (0 : E) 1) \ bad).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact hpos.ne' (measure_mono_null hemp hbad0)
  obtain ⟨u, hu_cap, hu_not_bad⟩ := hne
  refine ⟨u, hu_cap, fun k ↦ ?_⟩
  by_contra hk
  exact hu_not_bad (mem_iUnion.mpr ⟨k, hu_cap.2, hk⟩)

end SphereFubini

/-! ### Part 3: Vertical Reduced-Boundary Null-Cylinder Characterization -/

section NullCylinder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The orthogonal projection onto `(ℝ ∙ e)ᗮ` of `verticalReducedBoundary s e` has zero
`(n - 1)`-dimensional Lebesgue measure. -/
theorem volume_image_orthogonalProjection_verticalReducedBoundary {e : E} (he : ‖e‖ = 1)
    (s : Set E) :
    volume ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' verticalReducedBoundary s e) = 0 := by
  let Z := verticalReducedBoundary s e
  have hZm : MeasurableSet Z := measurableSet_verticalReducedBoundary s e
  have hco := lintegral_mul_abs_inner_outerNormal_reducedBoundary_eq_count he s
    (g := Z.indicator 1) (measurable_one.indicator hZm)
  have hlhs0 : (∫⁻ x in reducedBoundary volume ⊤ s,
      Z.indicator (1 : E → ℝ≥0∞) x * ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫|
        ∂μHE[finrank ℝ E - 1]) = 0 := by
    refine setLIntegral_eq_zero measurableSet_reducedBoundary_measurability fun x _ ↦ ?_
    by_cases hxZ : x ∈ Z
    · simp [hxZ, hxZ.2]
    · simp [hxZ]
  have hrhs0 : (∫⁻ x' : (ℝ ∙ e)ᗮ,
      ∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
        Z.indicator (1 : E → ℝ≥0∞) ((x' : E) + y • e) ∂Measure.count) = 0 :=
    hco.symm.trans hlhs0
  have haem := aemeasurable_lintegral_count_reducedBoundary_lineSection he s
    (measurable_one.indicator hZm)
  have hae0 := (lintegral_eq_zero_iff' haem).mp hrhs0
  refine measure_mono_null (fun x' hx' ↦ ?_) (ae_iff.mp hae0)
  obtain ⟨x, hxZ, rfl⟩ := hx'
  intro hzero
  dsimp only [Pi.zero_apply] at hzero
  have hdecomp : ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x : E) + ⟪e, x⟫ • e = x :=
    orthogonalProjectionOnto_add_inner_smul he x
  have hmem : ⟪e, x⟫ ∈ {t : ℝ | ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x : E) + t • e ∈
      reducedBoundary volume ⊤ s} := by
    simpa only [mem_ofPred_eq, hdecomp] using hxZ.1
  have hge1 : (1 : ℝ≥0∞) ≤ ∫⁻ y in {t : ℝ | ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x : E) + t • e ∈
      reducedBoundary volume ⊤ s},
      Z.indicator (1 : E → ℝ≥0∞) (((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x : E) + y • e)
        ∂Measure.count := by
    calc (1 : ℝ≥0∞) = ∫⁻ y in ({⟪e, x⟫} : Set ℝ),
          Z.indicator (1 : E → ℝ≥0∞) (((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x : E) + y • e)
            ∂Measure.count := by
          rw [lintegral_singleton, Measure.count_singleton, mul_one, hdecomp, indicator_of_mem hxZ]
          rfl
      _ ≤ _ := lintegral_mono_set (singleton_subset_iff.mpr hmem)
  rw [hzero] at hge1
  exact one_ne_zero (nonpos_iff_eq_zero.mp hge1)

/-- **Null-cylinder characterization of the vertical reduced boundary.** For any unit vector
`e : E`, subset `s : Set E`, and Borel subset `U ⊆ (ℝ ∙ e)ᗮ`, the vertical reduced boundary over
`U` is `μHE[n - 1]`-null if and only if every Lebesgue-null Borel subset `V ⊆ U` has
`μHE[n - 1]`-null reduced-boundary cylinder `reducedBoundary volume ⊤ s ∩ π⁻¹(V)`. -/
theorem euclideanHausdorffMeasure_verticalReducedBoundary_inter_preimage_eq_zero_iff
    {e : E} (he : ‖e‖ = 1) (s : Set E) {U : Set (ℝ ∙ e)ᗮ} (hU : MeasurableSet U) :
    μHE[finrank ℝ E - 1]
        (verticalReducedBoundary s e ∩ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' U) = 0 ↔
      ∀ V ⊆ U, MeasurableSet V → volume V = 0 →
        μHE[finrank ℝ E - 1]
          (reducedBoundary volume ⊤ s ∩ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' V) = 0 := by
  let π : E →L[ℝ] (ℝ ∙ e)ᗮ := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  let Z := verticalReducedBoundary s e
  let R := reducedBoundary volume ⊤ s \ Z
  have hZm : MeasurableSet Z := measurableSet_verticalReducedBoundary s e
  have hRm : MeasurableSet R := measurableSet_reducedBoundary_measurability.diff hZm
  have hR_null (V : Set (ℝ ∙ e)ᗮ) (hVm : MeasurableSet V) (hV0 : volume V = 0) :
      μHE[finrank ℝ E - 1] (R ∩ π ⁻¹' V) = 0 := by
    let g : E → ℝ≥0∞ := (R ∩ π ⁻¹' V).indicator
      (fun x ↦ (ENNReal.ofReal |⟪e, outerNormalBorel volume ⊤ s x⟫|)⁻¹)
    have hgm : Measurable g :=
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        (continuous_inner.measurable.comp
          (measurable_const.prodMk measurable_outerNormalBorel)))).inv.indicator
        (hRm.inter (hVm.preimage π.continuous.measurable))
    have hco := lintegral_mul_abs_inner_outerNormal_reducedBoundary_eq_count he s hgm
    have hlhs : (∫⁻ x in reducedBoundary volume ⊤ s,
        g x * ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫| ∂μHE[finrank ℝ E - 1]) =
        μHE[finrank ℝ E - 1] (R ∩ π ⁻¹' V) := by
      have hpt (x : E) (hx : x ∈ reducedBoundary volume ⊤ s) :
          g x * ENNReal.ofReal |⟪e, outerNormal volume ⊤ s x⟫| =
            (R ∩ π ⁻¹' V).indicator (1 : E → ℝ≥0∞) x := by
        by_cases hxRV : x ∈ R ∩ π ⁻¹' V
        · rw [indicator_of_mem hxRV, Pi.one_apply]
          dsimp only [g]
          rw [indicator_of_mem hxRV, outerNormalBorel_of_mem hx]
          have hpos : 0 < |⟪e, outerNormal volume ⊤ s x⟫| :=
            abs_pos.mpr fun h0 ↦ hxRV.1.2 ⟨hx, h0⟩
          exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
        · simp [g, hxRV]
      rw [setLIntegral_congr_fun measurableSet_reducedBoundary_measurability hpt,
        lintegral_indicator_one (hRm.inter (hVm.preimage π.continuous.measurable)),
        Measure.restrict_apply (hRm.inter (hVm.preimage π.continuous.measurable)),
        inter_eq_left.mpr (inter_subset_left.trans sdiff_subset)]
    have hrhs : (∫⁻ x' : (ℝ ∙ e)ᗮ,
        ∫⁻ y in {t : ℝ | (x' : E) + t • e ∈ reducedBoundary volume ⊤ s},
          g ((x' : E) + y • e) ∂Measure.count) = 0 := by
      rw [← setLIntegral_univ, ← lintegral_inter_add_sdiff _ univ hVm, univ_inter,
        setLIntegral_measure_zero _ _ hV0, zero_add]
      refine setLIntegral_eq_zero (MeasurableSet.univ.diff hVm) fun x' hx' ↦ ?_
      refine setLIntegral_eq_zero
        (measurableSet_reducedBoundary_measurability.preimage
          (isometry_add_smul_unit he x').continuous.measurable)
        fun y _ ↦ ?_
      have hnot : (x' : E) + y • e ∉ R ∩ π ⁻¹' V := fun hmem ↦ by
        have hπ : π ((x' : E) + y • e) = x' := by
          simp [π, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
            Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
              (Submodule.mem_span_singleton_self e)]
        exact hx'.2 (hπ ▸ hmem.2)
      simp [g, hnot]
    exact hlhs.symm.trans (hco.trans hrhs)
  constructor
  · intro hZU V hVU hVm hV0
    have hsplit : reducedBoundary volume ⊤ s ∩ π ⁻¹' V ⊆
        (Z ∩ π ⁻¹' U) ∪ (R ∩ π ⁻¹' V) := fun x ⟨hxM, hxV⟩ ↦ by
      by_cases hxZ : x ∈ Z
      · exact Or.inl ⟨hxZ, hVU hxV⟩
      · exact Or.inr ⟨⟨hxM, hxZ⟩, hxV⟩
    exact nonpos_iff_eq_zero.mp <| (measure_mono hsplit).trans <|
      (measure_union_le _ _).trans_eq (by rw [hZU, hR_null V hVm hV0, add_zero])
  · intro hV
    obtain ⟨V₀, hsub₀, hV₀m, hV₀0⟩ := exists_measurable_superset_of_null
      (volume_image_orthogonalProjection_verticalReducedBoundary he s)
    let V := V₀ ∩ U
    have hV_sub : V ⊆ U := inter_subset_right
    have hVm : MeasurableSet V := hV₀m.inter hU
    have hV0 : volume V = 0 := measure_mono_null inter_subset_left hV₀0
    have hZU_sub : Z ∩ π ⁻¹' U ⊆ reducedBoundary volume ⊤ s ∩ π ⁻¹' V := fun x ⟨hxZ, hxU⟩ ↦
      ⟨hxZ.1, ⟨hsub₀ ⟨x, hxZ, rfl⟩, hxU⟩⟩
    exact measure_mono_null hZU_sub (hV V hV_sub hVm hV0)

/-- Equivalent form of
`euclideanHausdorffMeasure_verticalReducedBoundary_inter_preimage_eq_zero_iff` stated with
`(ℝ ∙ e)ᗮ.starProjection`. -/
theorem euclideanHausdorffMeasure_verticalReducedBoundary_inter_starProjection_eq_zero_iff
    {e : E} (he : ‖e‖ = 1) (s : Set E) {U : Set (ℝ ∙ e)ᗮ} (hU : MeasurableSet U) :
    μHE[finrank ℝ E - 1]
        (verticalReducedBoundary s e ∩ (ℝ ∙ e)ᗮ.starProjection ⁻¹' (Subtype.val '' U)) = 0 ↔
      ∀ V ⊆ U, MeasurableSet V → volume V = 0 →
        μHE[finrank ℝ E - 1]
          (reducedBoundary volume ⊤ s ∩
            (ℝ ∙ e)ᗮ.starProjection ⁻¹' (Subtype.val '' V)) = 0 := by
  have hpre (W : Set (ℝ ∙ e)ᗮ) :
      (ℝ ∙ e)ᗮ.starProjection ⁻¹' (Subtype.val '' W) =
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' W := by
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨w, hwW, hwx⟩
      have heq : (ℝ ∙ e)ᗮ.orthogonalProjectionOnto x = w := Subtype.ext hwx.symm
      rwa [heq]
    · intro hx; exact ⟨(ℝ ∙ e)ᗮ.orthogonalProjectionOnto x, hx, rfl⟩
  simp_rw [hpre]
  exact euclideanHausdorffMeasure_verticalReducedBoundary_inter_preimage_eq_zero_iff he s hU

/-- **Global null-cylinder characterization of good Steiner directions.** A unit vector `e` belongs
to `goodSteinerDirections s` if and only if every Lebesgue-null Borel subset `V ⊆ (ℝ ∙ e)ᗮ` has
`μHE[n - 1]`-null reduced-boundary cylinder `reducedBoundary volume ⊤ s ∩ π⁻¹(V)`. -/
theorem mem_goodSteinerDirections_iff_forall_null_preimage {e : E} (he : ‖e‖ = 1) (s : Set E) :
    e ∈ goodSteinerDirections s ↔
      ∀ V : Set (ℝ ∙ e)ᗮ, MeasurableSet V → volume V = 0 →
        μHE[finrank ℝ E - 1]
          (reducedBoundary volume ⊤ s ∩ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' V) = 0 := by
  have heS : e ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr he
  rw [mem_goodSteinerDirections, and_iff_right heS]
  have h := euclideanHausdorffMeasure_verticalReducedBoundary_inter_preimage_eq_zero_iff
    he s MeasurableSet.univ
  simpa only [preimage_univ, inter_univ, subset_univ, true_imp_iff] using h

end NullCylinder

/-! ### Part 4: Concrete Witnesses on Euclidean Balls and Half-Spaces -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Positive witness on Euclidean balls.** Every unit vector `e ∈ Metric.sphere 0 1` is a good
Steiner direction for every open ball `Metric.ball c r` with `r > 0`. -/
theorem mem_goodSteinerDirections_ball {e : E} (he : ‖e‖ = 1) (c : E) {r : ℝ} (hr : 0 < r) :
    e ∈ goodSteinerDirections (ball c r) := by
  have h1 : 1 ≤ finrank ℝ E := one_le_finrank_of_norm_eq_one he
  refine ⟨mem_sphere_zero_iff_norm.mpr he, ?_⟩
  have hsub : verticalReducedBoundary (ball c r) e ⊆
      (fun u : E ↦ c + r • u) '' (sphere (0 : E) 1 ∩ {u : E | ⟪u, e⟫ = 0}) := by
    intro x ⟨hxR, hx0⟩
    rw [reducedBoundary_ball h1 c hr] at hxR
    rw [outerNormal_ball_eq_of_mem_sphere h1 hr hxR, real_inner_smul_right,
      mul_eq_zero] at hx0
    have hinner0 : ⟪x - c, e⟫ = 0 := by
      rw [real_inner_comm]
      exact hx0.resolve_left (inv_ne_zero hr.ne')
    refine ⟨r⁻¹ • (x - c), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        ← dist_eq_norm, mem_sphere.mp hxR, inv_mul_cancel₀ hr.ne']
    · rw [mem_ofPred_eq, real_inner_smul_left, hinner0, mul_zero]
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hlip : LipschitzWith ⟨r, hr.le⟩ (fun u : E ↦ c + r • u) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hr.le]
    rfl
  have hzero : μHE[finrank ℝ E - 1] (sphere (0 : E) 1 ∩ {u : E | ⟪u, e⟫ = 0}) = 0 :=
    euclideanHausdorffMeasure_sphere_inter_orthogonal_eq_zero he
  have hzero_H : μH[(finrank ℝ E - 1 : ℕ)] (sphere (0 : E) 1 ∩ {u : E | ⟪u, e⟫ = 0}) = 0 :=
    Measure.euclideanHausdorffMeasure_eq_zero_iff.mp hzero
  have himg0 : μHE[finrank ℝ E - 1]
      ((fun u : E ↦ c + r • u) '' (sphere (0 : E) 1 ∩ {u : E | ⟪u, e⟫ = 0})) = 0 := by
    rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]
    exact nonpos_iff_eq_zero.mp <|
      (hlip.hausdorffMeasure_image_le (Nat.cast_nonneg _) _).trans_eq <| by rw [hzero_H, mul_zero]
  exact measure_mono_null hsub himg0

/-- **Negative witness in `EuclideanSpace ℝ (Fin 2)`.** The unit vector `e₁` tangent to the
boundary line of the half-space `{x | ⟪x, e₀⟫ < 0}` is not a good Steiner direction for that
half-space. -/
theorem not_mem_goodSteinerDirections_halfSpace_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    e₁ ∉ goodSteinerDirections {x : EuclideanSpace ℝ (Fin 2) | ⟪x, e₀⟫ < 0} := by
  intro e₀ e₁ hgood
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {x | ⟪x, e₀⟫ < 0}
  have hH_loc : HasLocallyFinitePerimeterOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) H := by
    refine ⟨?_, ?_⟩
    · have hHm : MeasurableSet H := measurableSet_lt (by fun_prop) measurable_const
      exact ((locallyIntegrable_const (1 : ℝ)).indicator hHm).locallyIntegrableOn _
    · intro K hK _
      obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball 0
      refine ⟨⟨ball 0 (max R 1), isOpen_ball⟩, hKR.trans (ball_subset_ball (le_max_left R 1)), ?_⟩
      rw [← perimeter_def]
      have hpos : 0 < max R 1 := lt_max_of_lt_right one_pos
      have hper := perimeter_ball_setOf_inner_lt he₀ (0 : EuclideanSpace ℝ (Fin 2)) hpos
      simp only [inner_zero_left] at hper
      rw [show H = {y | ⟪y, e₀⟫ < 0} from rfl, hper]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_ball_lt_top.ne
  have hsub0 : reducedBoundary volume ⊤ H ⊆
      (ℝ ∙ e₁)ᗮ.orthogonalProjectionOnto ⁻¹' {0} := by
    intro x hx
    have hfront : x ∈ frontier H := reducedBoundary_subset_frontier hx
    have hx0 : ⟪x, e₀⟫ = 0 := by
      have hcl : H ⊆ {y | ⟪y, e₀⟫ ≤ 0} := fun y hy ↦ le_of_lt (show ⟪y, e₀⟫ < 0 from hy)
      have hle : ⟪x, e₀⟫ ≤ 0 :=
        (isClosed_le (continuous_inner.comp (continuous_id.prodMk continuous_const))
          continuous_const).closure_subset_iff.mpr hcl hfront.1
      have hnot : ¬ ⟪x, e₀⟫ < 0 := fun hlt ↦ by
        have hopen : IsOpen H :=
          isOpen_lt (continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const
        exact hfront.2 (hopen.interior_eq.symm ▸ hlt)
      linarith
    rw [mem_preimage, mem_singleton_iff]
    apply Subtype.ext
    ext i
    have hdecomp := orthogonalProjectionOnto_add_inner_smul he₁ x
    have hi : ((ℝ ∙ e₁)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin 2)) i =
        x i - ⟪e₁, x⟫ * e₁ i := by
      have hsub : ((ℝ ∙ e₁)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin 2)) =
          x - ⟪e₁, x⟫ • e₁ := eq_sub_of_add_eq hdecomp
      rw [hsub]; simp
    rw [hi]
    fin_cases i
    · have h0 : x 0 = 0 := by
        simpa [e₀, EuclideanSpace.inner_single_right] using hx0
      simp [e₁, h0]
    · simp [e₁, EuclideanSpace.inner_single_left]
  have hvol0 : volume ({0} : Set (ℝ ∙ e₁)ᗮ) = 0 := by
    have hdim : finrank ℝ (ℝ ∙ e₁)ᗮ = 1 := by
      rw [finrank_orthogonal_span_unit he₁, finrank_euclideanSpace_fin]
    have : Nontrivial (ℝ ∙ e₁)ᗮ := Module.nontrivial_of_finrank_eq_succ hdim
    exact measure_singleton 0
  have hnull := (mem_goodSteinerDirections_iff_forall_null_preimage he₁ H).mp hgood
    {0} (measurableSet_singleton 0) hvol0
  rw [inter_eq_left.mpr hsub0] at hnull
  have hper_top : perimeter volume ⊤ H = 0 := by
    rw [hH_loc.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary, hnull]
  have hper_pos : 0 < perimeter volume ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ H := by
    have hper := perimeter_ball_setOf_inner_lt he₀ (0 : EuclideanSpace ℝ (Fin 2)) one_pos
    simp only [inner_zero_left] at hper
    rw [show H = {y | ⟪y, e₀⟫ < 0} from rfl, hper]
    exact ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.mpr one_pos).ne')
      (measure_ball_pos volume _ one_pos).ne'
  have hmono : perimeter volume ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ H ≤
      perimeter volume ⊤ H := perimeter_mono (subset_univ _)
  exact hper_pos.ne' (nonpos_iff_eq_zero.mp (hmono.trans_eq hper_top))

end Witnesses

end MeasureTheory
