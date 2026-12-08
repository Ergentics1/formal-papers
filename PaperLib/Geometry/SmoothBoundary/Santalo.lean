module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import TauCeti.Analysis.Normed.Lp.GraphDomain
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.AreaFormula.Graph

/-!
# Unit-Sphere Hausdorff Measure, Hemisphere Moments, and Inward Sphere Bundles

Standard Lean axioms integral-geometric boundary foundations on smooth bounded domains
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`):

1. **Unit-sphere Hausdorff measure and hemisphere moments** (`TauCeti.PDE.unitSphereMeasure`):
   total mass `2 π ^ (n / 2) / Γ(n / 2)` (`4 π` in `ℝ³`), isometric/antipodal invariance, equator
   nullity, full-sphere quadratic moment `|S^{n-1}| / n`, and hemisphere `0`th, `1`st, and `2`nd
   cosine moments (`|S^{n-1}| / 2`, `ω_{n-1}`, and `|S^{n-1}| / (2 n)`).
2. **Inward unit normal regularity, inward sphere bundle, and Liouville boundary measure**
   (`TauCeti.PDE.inwardSphereBundle`, `TauCeti.PDE.inwardBundleMeasure`): regularity and explicit
   formulas for `TauCeti.PDE.inwardUnitNormal` on smooth bounded domains, measurable inward bundle
   `U⁺ = {(x, σ) ∈ ∂Ω × S^{n-1} : ⟪σ, ν_Ω(x)⟫_ℝ > 0}`, cosine-weighted boundary measure, and
   boundary projection identities for unweighted, linear-cosine, and quadratic-cosine weights.

## Main declarations

* `TauCeti.PDE.unitSphereMeasure`, `TauCeti.PDE.unitSphereMeasure_univ`,
  `TauCeti.PDE.setIntegral_hemisphere_one`, `TauCeti.PDE.setIntegral_hemisphere_inner`,
  `TauCeti.PDE.integral_inner_sq_unitSphereMeasure`, `TauCeti.PDE.setIntegral_hemisphere_inner_sq`.
* `TauCeti.PDE.inwardUnitNormal_ball`, `TauCeti.PDE.inwardSphereBundle`,
  `TauCeti.PDE.nontrivial_inwardSphereBundle_ball`,
  `TauCeti.PDE.inwardBundleMeasure`, `TauCeti.PDE.integral_inwardBundleMeasure_fst`,
  `TauCeti.PDE.setIntegral_inwardSphereBundle_fst`,
  `TauCeti.PDE.setIntegral_inwardSphereBundle_mul_inner_sq`.

## References

* L. A. Santaló, *Integral Geometry and Geometric Probability*, Cambridge University Press (2004).
* O. Chodosh, I. Ruohoniemi, *On minimizers in the liquid drop model*, §4.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.PDE

/-! ### Unit-Sphere Hausdorff Measure and Hemisphere Moments -/

section UnitSphereMeasure

variable {n : ℕ}

/-- Normalized `(n - 1)`-dimensional Euclidean Hausdorff measure restricted to the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
def unitSphereMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1)

/-- Definitional unfolding of `unitSphereMeasure`. -/
theorem unitSphereMeasure_def (n : ℕ) : unitSphereMeasure n =
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 1) := by
  rw [unitSphereMeasure]

@[simp, grind =]
theorem unitSphereMeasure_apply {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    unitSphereMeasure n s = μHE[n - 1] (s ∩ Metric.sphere 0 1) := by
  rw [unitSphereMeasure_def, Measure.restrict_apply hs]

/-- Almost every point under `unitSphereMeasure n` belongs to the unit sphere. -/
theorem ae_unitSphereMeasure_mem_sphere (n : ℕ) :
    ∀ᵐ σ ∂(unitSphereMeasure n), σ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [unitSphereMeasure_def]; exact ae_restrict_mem isClosed_sphere.measurableSet

/-- Almost every vector under `unitSphereMeasure n` has unit Euclidean norm. -/
theorem ae_unitSphereMeasure_norm_eq_one (n : ℕ) : ∀ᵐ σ ∂(unitSphereMeasure n), ‖σ‖ = 1 :=
  (ae_unitSphereMeasure_mem_sphere n).mono fun _ hσ ↦ by simpa using hσ

/-- Total mass of `unitSphereMeasure n` in terms of `π` and Euler's Gamma function. -/
theorem unitSphereMeasure_univ (n : ℕ) : unitSphereMeasure n univ =
    ENNReal.ofReal (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) := by
  rw [unitSphereMeasure_def, Measure.restrict_apply_univ]
  simpa [show finrank ℝ (EuclideanSpace ℝ (Fin n)) = n from finrank_euclideanSpace_fin] using
    (TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal (E := EuclideanSpace ℝ (Fin n)))

/-- `unitSphereMeasure n` is a finite Borel measure for every dimension `n`. -/
instance isFiniteMeasure_unitSphereMeasure (n : ℕ) : IsFiniteMeasure (unitSphereMeasure n) :=
  ⟨by rw [unitSphereMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Real-valued total mass of `unitSphereMeasure n`. -/
theorem unitSphereMeasure_real_univ (n : ℕ) :
    (unitSphereMeasure n).real univ = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  rw [measureReal_def, unitSphereMeasure_univ, ENNReal.toReal_ofReal]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · exact div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg Real.pi_nonneg _))
      (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) / 2)).le

/-- Total `ℝ≥0∞` surface area of the unit sphere `S² ⊆ ℝ³` equals `4 π`. -/
theorem unitSphereMeasure_three_univ : unitSphereMeasure 3 univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [unitSphereMeasure_def, Measure.restrict_apply_univ]
  have h := TauCeti.euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin 3)) one_pos
  rw [show finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 from finrank_euclideanSpace_fin] at h
  simp only [Nat.add_one_sub_one, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul, mul_one] at h
  rw [h, show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1; ring

/-- Real-valued surface area of the unit sphere `S² ⊆ ℝ³` equals `4 π`. -/
@[simp]
theorem unitSphereMeasure_real_three_univ : (unitSphereMeasure 3).real univ = 4 * Real.pi := by
  rw [measureReal_def, unitSphereMeasure_three_univ, ENNReal.toReal_ofReal (by positivity)]

/-- Every linear isometry equivalence of `EuclideanSpace ℝ (Fin n)` preserves
`unitSphereMeasure n`. -/
theorem measurePreserving_unitSphereMeasure_linearIsometryEquiv
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving L (unitSphereMeasure n) (unitSphereMeasure n) := by
  have hmp : MeasurePreserving L μHE[n - 1] μHE[n - 1] :=
    L.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (n - 1)
  refine ⟨L.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply L.continuous.measurable hs, unitSphereMeasure_apply hs,
    unitSphereMeasure_apply (hs.preimage L.continuous.measurable)]
  conv_lhs => rw [← show L ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 = Metric.sphere 0 1
    by ext x; simp]
  rw [← preimage_inter,
    hmp.measure_preimage (hs.inter isClosed_sphere.measurableSet).nullMeasurableSet]

/-- Antipodal negation `σ ↦ -σ` preserves `unitSphereMeasure n`. -/
theorem measurePreserving_neg_unitSphereMeasure (n : ℕ) :
    MeasurePreserving
      (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (unitSphereMeasure n) (unitSphereMeasure n) :=
  measurePreserving_unitSphereMeasure_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)

/-- Integral of a linear inner-product functional over the full unit sphere vanishes. -/
theorem integral_inner_unitSphereMeasure_eq_zero (w : EuclideanSpace ℝ (Fin n)) :
    ∫ σ, ⟪w, σ⟫_ℝ ∂(unitSphereMeasure n) = 0 := by
  let negE : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := LinearIsometryEquiv.neg ℝ
  have hsym := (measurePreserving_neg_unitSphereMeasure n).integral_comp
    negE.toHomeomorph.isClosedEmbedding.measurableEmbedding (fun σ ↦ ⟪w, σ⟫_ℝ)
  rw [show (fun σ : EuclideanSpace ℝ (Fin n) ↦ ⟪w, negE σ⟫_ℝ) = fun σ ↦ -⟪w, σ⟫_ℝ from
    funext fun σ ↦ inner_neg_right w σ, integral_neg] at hsym
  linarith

/-- Any equatorial hyperplane `{σ | ⟪σ, ν⟫_ℝ = 0}` orthogonal to a unit vector `ν` has zero
`unitSphereMeasure n`. -/
theorem unitSphereMeasure_hyperplane_eq_zero {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    unitSphereMeasure n {σ | ⟪σ, ν⟫_ℝ = 0} = 0 := by
  have hm : MeasurableSet {σ : EuclideanSpace ℝ (Fin n) | ⟪σ, ν⟫_ℝ = 0} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [unitSphereMeasure_apply hm]
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · have h0 : ν = 0 := Subsingleton.elim _ _; rw [h0, norm_zero] at hν; norm_num at hν
    · have hempty : {σ : EuclideanSpace ℝ (Fin 1) | ⟪σ, ν⟫_ℝ = 0} ∩ Metric.sphere 0 1 = ∅ := by
        ext σ; simp only [mem_inter_iff, mem_ofPred_eq, Metric.mem_sphere, dist_zero_right,
          mem_empty_iff_false, iff_false, not_and]; intro hinner hσ
        have h1 : ‖σ‖ ^ 2 = σ 0 ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
        have h2 : ‖ν‖ ^ 2 = ν 0 ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
        have hip : ⟪σ, ν⟫_ℝ = σ 0 * ν 0 := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        rcases mul_eq_zero.mp (hip ▸ hinner) with h0 | h0
        · rw [hσ, h0] at h1; norm_num at h1
        · rw [hν, h0] at h2; norm_num at h2
      simp [hempty]
  · have hν0 : ν ≠ 0 := fun h ↦ by rw [h, norm_zero] at hν; norm_num at hν
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ ν)ᗮ
    have hdimK : finrank ℝ K = n - 1 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ν)
      rw [finrank_span_singleton hν0, finrank_euclideanSpace_fin] at hadd
      change 1 + finrank ℝ K = n at hadd; omega
    have _ : Nontrivial K := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega : 0 < finrank ℝ K)
    have himg : {σ : EuclideanSpace ℝ (Fin n) | ⟪σ, ν⟫_ℝ = 0} ∩ Metric.sphere 0 1 =
        K.subtypeₗᵢ '' Metric.sphere (0 : K) 1 := by
      ext σ; simp only [mem_inter_iff, mem_ofPred_eq, Metric.mem_sphere, dist_zero_right, mem_image]
      refine ⟨fun ⟨horth, hnorm⟩ ↦
        ⟨⟨σ, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr horth⟩,
          by simpa using hnorm, rfl⟩, ?_⟩
      rintro ⟨⟨w, hw⟩, hnorm, rfl⟩
      exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw, by simpa using hnorm⟩
    rw [himg, K.subtypeₗᵢ.isometry.euclideanHausdorffMeasure_image, ← hdimK,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact Measure.addHaar_sphere volume (0 : K) 1

/-- Open hemisphere `{σ | 0 < ⟪σ, ν⟫_ℝ}` has half the `ℝ≥0∞` measure of the full unit sphere. -/
theorem unitSphereMeasure_hemisphere {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    unitSphereMeasure n {σ | 0 < ⟪σ, ν⟫_ℝ} = unitSphereMeasure n univ / 2 := by
  let Hpos : Set (EuclideanSpace ℝ (Fin n)) := {σ | 0 < ⟪σ, ν⟫_ℝ}
  let Hneg : Set (EuclideanSpace ℝ (Fin n)) := {σ | ⟪σ, ν⟫_ℝ < 0}
  let Heq : Set (EuclideanSpace ℝ (Fin n)) := {σ | ⟪σ, ν⟫_ℝ = 0}
  have hm_pos : MeasurableSet Hpos :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hm_neg : MeasurableSet Hneg :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hm_eq : MeasurableSet Heq :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hsym : unitSphereMeasure n Hneg = unitSphereMeasure n Hpos := by
    rw [← show (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) ⁻¹' Hpos = Hneg by
        ext σ; simp [Hpos, Hneg, inner_neg_left],
      (measurePreserving_neg_unitSphereMeasure n).measure_preimage hm_pos.nullMeasurableSet]
  have hunion : (univ : Set (EuclideanSpace ℝ (Fin n))) = (Hpos ∪ Hneg) ∪ Heq := by
    ext σ; simp only [mem_univ, mem_union, Hpos, Hneg, Heq, mem_ofPred_eq, true_iff]
    rcases lt_trichotomy ⟪σ, ν⟫_ℝ 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hdisj1 : Disjoint Hpos Hneg :=
    Set.disjoint_left.mpr fun _ (h1 : 0 < _) (h2 : _ < 0) ↦ lt_asymm h1 h2
  have hdisj2 : Disjoint (Hpos ∪ Hneg) Heq := Set.disjoint_left.mpr fun _ h12 h0 ↦
    h12.elim (fun h1 : 0 < _ ↦ (ne_of_gt h1) h0) (fun h2 : _ < 0 ↦ (ne_of_lt h2) h0)
  rw [show unitSphereMeasure n univ = 2 * unitSphereMeasure n Hpos by
    rw [hunion, measure_union hdisj2 hm_eq, measure_union hdisj1 hm_neg,
      unitSphereMeasure_hyperplane_eq_zero hν, add_zero, hsym, two_mul],
    mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

/-- Real-valued measure of `{σ | 0 < ⟪σ, ν⟫_ℝ}` is half the sphere area. -/
theorem unitSphereMeasure_real_hemisphere {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    (unitSphereMeasure n).real {σ | 0 < ⟪σ, ν⟫_ℝ} = (unitSphereMeasure n).real univ / 2 := by
  rw [measureReal_def, measureReal_def, unitSphereMeasure_hemisphere hν, ENNReal.toReal_div,
    ENNReal.toReal_ofNat]

/-- Integral of `1` over `{σ | 0 < ⟪σ, ν⟫_ℝ}` equals half the total sphere area. -/
theorem setIntegral_hemisphere_one {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ∫ _ in {σ | 0 < ⟪σ, ν⟫_ℝ}, (1 : ℝ) ∂(unitSphereMeasure n) =
      (unitSphereMeasure n).real univ / 2 := by
  rw [setIntegral_const, smul_eq_mul, mul_one, unitSphereMeasure_real_hemisphere hν]

/-- In dimension `3`, the area of `{σ ∈ S² | 0 < ⟪σ, ν⟫_ℝ}` equals `2 π`. -/
theorem setIntegral_hemisphere_one_three {ν : EuclideanSpace ℝ (Fin 3)} (hν : ‖ν‖ = 1) :
    ∫ _ in {σ | 0 < ⟪σ, ν⟫_ℝ}, (1 : ℝ) ∂(unitSphereMeasure 3) = 2 * Real.pi := by
  rw [setIntegral_hemisphere_one hν, unitSphereMeasure_real_three_univ]; ring

private lemma hasFDerivAt_hemisphereCap {m : ℕ} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.sqrt (1 - ‖w‖ ^ 2))
      (-(Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • innerSL ℝ y) y := by
  have hpos : 0 < 1 - ‖y‖ ^ 2 := sub_pos.mpr (by
    have h1 : ‖y‖ < 1 := by simpa using hy
    nlinarith [norm_nonneg y])
  have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ 1 - ‖w‖ ^ 2)
      (-(2 • innerSL ℝ y)) y := by
    refine ((hasFDerivAt_const (1 : ℝ) y).sub
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt).congr_fderiv ?_
    ext v; simp
  refine ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt y hsub).congr_fderiv ?_
  ext v; simp only [smul_apply, _root_.neg_apply, innerSL_apply_apply, smul_eq_mul]; ring

/-- **Hemisphere cosine integral**: integrating `⟪σ, ν⟫_ℝ` over `{σ ∈ S^{n-1} | 0 < ⟪σ, ν⟫_ℝ}` gives
`ω_{n-1}` (`n ≥ 2`). -/
theorem setIntegral_hemisphere_inner (hn : 2 ≤ n) {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ∫ σ in {σ | 0 < ⟪σ, ν⟫_ℝ}, ⟪σ, ν⟫_ℝ ∂(unitSphereMeasure n) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := by
  obtain ⟨e, -, heν⟩ := exists_unitNormal_affineIsometryEquiv hn 0 ν hν
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
    e.linearIsometryEquiv
  have hLν : L ν = WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (n - 1)))) := heν
  let φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun y ↦ Real.sqrt (1 - ‖y‖ ^ 2)
  let B : Set (EuclideanSpace ℝ (Fin (n - 1))) := Metric.ball 0 1
  have himg : TauCeti.normalGraphEmbedding φ '' B =
      {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) | 0 < z.fst} ∩ Metric.sphere 0 1 := by
    ext z; simp only [mem_image, B, Metric.mem_ball, dist_zero_right, mem_inter_iff,
      Metric.mem_sphere]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hpos : 0 < 1 - ‖y‖ ^ 2 := sub_pos.mpr (by nlinarith [norm_nonneg y])
      have hfst := TauCeti.normalGraphEmbedding_fst φ y
      have hsnd := TauCeti.normalGraphEmbedding_snd φ y
      refine ⟨by change 0 < (TauCeti.normalGraphEmbedding φ y).fst; rw [hfst]
                 exact Real.sqrt_pos.mpr hpos, ?_⟩
      have hsq_norm : ‖TauCeti.normalGraphEmbedding φ y‖ ^ 2 = 1 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt hpos.le]; ring
      nlinarith [norm_nonneg (TauCeti.normalGraphEmbedding φ y)]
    · rintro ⟨hfst_pos, hnorm⟩
      have hpos_z : 0 < z.fst := hfst_pos
      have hsq : z.fst ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hnorm
        simpa [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using h
      refine ⟨z.snd, by nlinarith [sq_pos_of_pos hpos_z, norm_nonneg z.snd],
        WithLp.ofLp_injective 2 (Prod.ext ?_ (TauCeti.normalGraphEmbedding_snd φ z.snd))⟩
      change (TauCeti.normalGraphEmbedding φ z.snd).fst = z.fst
      rw [TauCeti.normalGraphEmbedding_fst]
      dsimp only [φ]
      rw [show 1 - ‖z.snd‖ ^ 2 = z.fst ^ 2 by linarith, Real.sqrt_sq hpos_z.le]
  have hm_hem : MeasurableSet {σ : EuclideanSpace ℝ (Fin n) | 0 < ⟪σ, ν⟫_ℝ} :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hmp_W : MeasurePreserving L.symm μHE[n - 1] μHE[n - 1] :=
    L.symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (n - 1)
  have hemb : MeasurableEmbedding L.symm :=
    L.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hpre_eq : L.symm ''
      ({z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) | 0 < z.fst} ∩ Metric.sphere 0 1) =
      {σ : EuclideanSpace ℝ (Fin n) | 0 < ⟪σ, ν⟫_ℝ} ∩ Metric.sphere 0 1 := by
    ext σ; simp only [mem_image, mem_inter_iff, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      refine ⟨?_, by simpa using hz2⟩
      change 0 < ⟪L.symm z, ν⟫_ℝ
      rw [← L.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hLν, WithLp.prod_inner_apply]
      have hz1' : 0 < z.fst := hz1; simpa using hz1'
    · rintro ⟨h1, h2⟩
      refine ⟨L σ, ⟨?_, by simpa using h2⟩, L.symm_apply_apply σ⟩
      have hip : ⟪L σ, L ν⟫_ℝ = ⟪σ, ν⟫_ℝ := L.inner_map_map σ ν
      rw [hLν, WithLp.prod_inner_apply] at hip
      have h1' : 0 < ⟪σ, ν⟫_ℝ := h1
      change 0 < (L σ).fst; linarith [show (L σ).fst = ⟪σ, ν⟫_ℝ by simpa using hip]
  rw [unitSphereMeasure_def, Measure.restrict_restrict hm_hem, ← hpre_eq,
    hmp_W.setIntegral_image_emb hemb]
  have hcongr_w : ∀ z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))),
      ⟪L.symm z, ν⟫_ℝ = z.fst := fun z ↦ by
    rw [← L.inner_map_map, L.apply_symm_apply, hLν, WithLp.prod_inner_apply]; simp
  have hfinE' : finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) = n - 1 := finrank_euclideanSpace_fin
  simp_rw [hcongr_w, ← himg, ← hfinE']
  rw [TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
    Metric.isOpen_ball.measurableSet (fun y hy ↦ (hasFDerivAt_hemisphereCap hy).differentiableAt)
    (fun z ↦ z.fst)]
  have hprod_one : ∀ y ∈ B, Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) •
      (TauCeti.normalGraphEmbedding φ y).fst = (1 : ℝ) := fun y hy ↦ by
    have hpos : 0 < 1 - ‖y‖ ^ 2 := sub_pos.mpr (by
      have h1 : ‖y‖ < 1 := by simpa [B] using hy
      nlinarith [norm_nonneg y])
    have hsqrt_pos : 0 < Real.sqrt (1 - ‖y‖ ^ 2) := Real.sqrt_pos.mpr hpos
    have hnorm_fd : ‖fderiv ℝ φ y‖ = (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ * ‖y‖ := by
      change ‖fderiv ℝ (fun w ↦ Real.sqrt (1 - ‖w‖ ^ 2)) y‖ = _
      rw [(hasFDerivAt_hemisphereCap hy).fderiv, norm_smul, norm_neg, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsqrt_pos)]
      exact congrArg _ ((InnerProductSpace.toDual ℝ _).norm_map y)
    rw [TauCeti.normalGraphEmbedding_fst, smul_eq_mul, hnorm_fd,
      show 1 + ((Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ * ‖y‖) ^ 2 = (1 - ‖y‖ ^ 2)⁻¹ by
        rw [mul_pow, inv_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring,
      Real.sqrt_inv, show φ y = Real.sqrt (1 - ‖y‖ ^ 2) from rfl,
      inv_mul_cancel₀ hsqrt_pos.ne']
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hprod_one, setIntegral_const,
    smul_eq_mul, mul_one]

/-- Nonnegative `ℝ≥0∞` form of the hemisphere cosine integral (`n ≥ 2`). -/
theorem setLIntegral_hemisphere_inner (hn : 2 ≤ n) {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ∫⁻ σ in {σ | 0 < ⟪σ, ν⟫_ℝ}, ENNReal.ofReal ⟪σ, ν⟫_ℝ ∂(unitSphereMeasure n) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := by
  have hm : MeasurableSet {σ : EuclideanSpace ℝ (Fin n) | 0 < ⟪σ, ν⟫_ℝ} :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hint : IntegrableOn (fun σ ↦ ⟪σ, ν⟫_ℝ) {σ | 0 < ⟪σ, ν⟫_ℝ} (unitSphereMeasure n) := by
    refine (Integrable.of_mem_Icc (-1) 1 (continuous_id.inner continuous_const).aemeasurable
      ?_).integrableOn
    filter_upwards [ae_unitSphereMeasure_norm_eq_one n] with σ hσ
    exact abs_le.mp (by simpa [hσ, hν] using abs_real_inner_le_norm σ ν)
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem hm).mono fun _ hσ ↦ le_of_lt hσ),
    setIntegral_hemisphere_inner hn hν, measureReal_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- Volume of the open unit disk in `ℝ²` equals `π`. -/
@[simp]
theorem volume_real_unitBall_two :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
  simp [measureReal_def, Real.pi_nonneg]

/-- In dimension `3`, the hemisphere cosine integral equals `π`. -/
theorem setIntegral_hemisphere_inner_three {ν : EuclideanSpace ℝ (Fin 3)} (hν : ‖ν‖ = 1) :
    ∫ σ in {σ | 0 < ⟪σ, ν⟫_ℝ}, ⟪σ, ν⟫_ℝ ∂(unitSphereMeasure 3) = Real.pi := by
  rw [setIntegral_hemisphere_inner (by decide) hν]; exact volume_real_unitBall_two

private lemma integrable_inner_sq_unitSphereMeasure (w : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun σ ↦ ⟪σ, w⟫_ℝ ^ 2) (unitSphereMeasure n) := by
  refine Integrable.of_mem_Icc 0 (‖w‖ ^ 2)
    ((continuous_id.inner continuous_const).pow 2).aemeasurable ?_
  filter_upwards [ae_unitSphereMeasure_norm_eq_one n] with σ hσ
  have hcs := abs_real_inner_le_norm σ w
  rw [hσ, one_mul] at hcs
  exact ⟨sq_nonneg _, sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg w)] using hcs)⟩

/-- **Full-sphere quadratic cosine integral**: integrating `⟪σ, ν⟫_ℝ ^ 2` over `S^{n-1}` yields
`|S^{n-1}| / n` (`n ≥ 1`, `‖ν‖ = 1`). -/
theorem integral_inner_sq_unitSphereMeasure (hn : 1 ≤ n) {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) :
    ∫ σ, ⟪σ, ν⟫_ℝ ^ 2 ∂(unitSphereMeasure n) = (unitSphereMeasure n).real Set.univ / n := by
  have heq_unit : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
      ∫ σ, ⟪σ, w⟫_ℝ ^ 2 ∂(unitSphereMeasure n) = ∫ σ, ⟪σ, ν⟫_ℝ ^ 2 ∂(unitSphereMeasure n) := by
    intro w hw
    let R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (ℝ ∙ (ν - w))ᗮ.reflection
    have hRν : R ν = w := Submodule.reflection_sub (hν.trans hw.symm)
    rw [← (measurePreserving_unitSphereMeasure_linearIsometryEquiv R).integral_comp
      R.toHomeomorph.isClosedEmbedding.measurableEmbedding (fun σ ↦ ⟪σ, w⟫_ℝ ^ 2)]
    exact integral_congr_ae (Eventually.of_forall fun σ ↦ by
      dsimp only [Function.comp_def]; rw [← hRν, R.inner_map_map])
  have hsum : ∑ i : Fin n, ∫ σ, ⟪σ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ^ 2 ∂(unitSphereMeasure n) =
      (n : ℝ) * ∫ σ, ⟪σ, ν⟫_ℝ ^ 2 ∂(unitSphereMeasure n) := by
    rw [Finset.sum_congr rfl fun i _ ↦ heq_unit _ (by simp), Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
  have hnorm_ae : ∀ᵐ σ ∂(unitSphereMeasure n),
      (∑ i : Fin n, ⟪σ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ^ 2) = (1 : ℝ) := by
    filter_upwards [ae_unitSphereMeasure_norm_eq_one n] with σ hσ
    rw [show ∑ i : Fin n, ⟪σ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ^ 2 = ‖σ‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [EuclideanSpace.inner_single_right]; simp [Real.norm_eq_abs, sq_abs], hσ, one_pow]
  have htot : ∑ i : Fin n, ∫ σ, ⟪σ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ^ 2 ∂(unitSphereMeasure n) =
      (unitSphereMeasure n).real Set.univ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_inner_sq_unitSphereMeasure _,
      integral_congr_ae hnorm_ae, integral_const, smul_eq_mul, mul_one]
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)).mpr (by linarith)

/-- **Hemisphere quadratic cosine integral**: integrating `⟪σ, ν⟫_ℝ ^ 2` over
`{σ ∈ S^{n-1} | 0 < ⟪σ, ν⟫_ℝ}` yields `|S^{n-1}| / (2 n)` (`n ≥ 1`, `‖ν‖ = 1`). -/
theorem setIntegral_hemisphere_inner_sq (hn : 1 ≤ n) {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) :
    ∫ σ in {σ | 0 < ⟪σ, ν⟫_ℝ}, ⟪σ, ν⟫_ℝ ^ 2 ∂(unitSphereMeasure n) =
      (unitSphereMeasure n).real Set.univ / (2 * n) := by
  let Hpos : Set (EuclideanSpace ℝ (Fin n)) := {σ | 0 < ⟪σ, ν⟫_ℝ}
  let Hneg : Set (EuclideanSpace ℝ (Fin n)) := {σ | ⟪σ, ν⟫_ℝ < 0}
  let Heq : Set (EuclideanSpace ℝ (Fin n)) := {σ | ⟪σ, ν⟫_ℝ = 0}
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun σ ↦ ⟪σ, ν⟫_ℝ ^ 2
  have hf_int : Integrable f (unitSphereMeasure n) := integrable_inner_sq_unitSphereMeasure ν
  have hm_pos : MeasurableSet Hpos :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hm_neg : MeasurableSet Hneg :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hm_eq : MeasurableSet Heq :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hsym : ∫ σ in Hneg, f σ ∂(unitSphereMeasure n) =
      ∫ σ in Hpos, f σ ∂(unitSphereMeasure n) := by
    let negE : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := LinearIsometryEquiv.neg ℝ
    have himg : negE '' Hpos = Hneg := by
      ext σ; simp only [mem_image, Hpos, Hneg, mem_ofPred_eq]
      exact ⟨fun ⟨τ, hτ, hστ⟩ ↦ by rw [← hστ]; simpa [negE, inner_neg_left] using hτ,
        fun hσ ↦ ⟨-σ, by simpa [inner_neg_left] using hσ, by simp [negE]⟩⟩
    rw [← himg, (measurePreserving_neg_unitSphereMeasure n).setIntegral_image_emb
      negE.toHomeomorph.isClosedEmbedding.measurableEmbedding]
    exact setIntegral_congr_fun hm_pos fun σ _ ↦ by simp [f, inner_neg_left]
  have hzero : ∫ σ in Heq, f σ ∂(unitSphereMeasure n) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun σ (hσ : ⟪σ, ν⟫_ℝ = 0) ↦ by simp [f, hσ]
  have hunion : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = (Hpos ∪ Hneg) ∪ Heq := by
    ext σ; simp only [mem_univ, mem_union, Hpos, Hneg, Heq, mem_ofPred_eq, true_iff]
    exact (lt_trichotomy ⟪σ, ν⟫_ℝ 0).elim (Or.inl ∘ Or.inr)
      (·.elim Or.inr (Or.inl ∘ Or.inl))
  have hdisj1 : Disjoint Hpos Hneg :=
    Set.disjoint_left.mpr fun _ (h1 : 0 < _) (h2 : _ < 0) ↦ lt_asymm h1 h2
  have hdisj2 : Disjoint (Hpos ∪ Hneg) Heq := Set.disjoint_left.mpr fun _ h12 h0 ↦
    h12.elim (fun h1 : 0 < _ ↦ (ne_of_gt h1) h0) (fun h2 : _ < 0 ↦ (ne_of_lt h2) h0)
  have htot : ∫ σ, f σ ∂(unitSphereMeasure n) = 2 * ∫ σ in Hpos, f σ ∂(unitSphereMeasure n) := by
    rw [← setIntegral_univ, hunion,
      setIntegral_union hdisj2 hm_eq hf_int.integrableOn hf_int.integrableOn,
      setIntegral_union hdisj1 hm_neg hf_int.integrableOn hf_int.integrableOn,
      hzero, add_zero, hsym, two_mul]
  have hfull := integral_inner_sq_unitSphereMeasure hn hν
  change ∫ σ, f σ ∂(unitSphereMeasure n) = _ at hfull
  rw [htot] at hfull
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_div_iff (mul_ne_zero two_ne_zero hn_ne)]; linarith [(eq_div_iff hn_ne).mp hfull]

/-- In dimension `3`, integrating `⟪σ, ν⟫_ℝ ^ 2` over `{σ ∈ S² | 0 < ⟪σ, ν⟫_ℝ}` yields `2 π / 3`. -/
theorem setIntegral_hemisphere_inner_sq_three {ν : EuclideanSpace ℝ (Fin 3)} (hν : ‖ν‖ = 1) :
    ∫ σ in {σ | 0 < ⟪σ, ν⟫_ℝ}, ⟪σ, ν⟫_ℝ ^ 2 ∂(unitSphereMeasure 3) = 2 * Real.pi / 3 := by
  rw [setIntegral_hemisphere_inner_sq (by decide) hν, unitSphereMeasure_real_three_univ]; ring

end UnitSphereMeasure

/-! ### Inward Unit Normal, Inward Sphere Bundle, and Boundary Projections -/

section InwardSphereBundle

variable {n : ℕ}

/-- Outside `frontier Ω`, `inwardUnitNormal Ω` vanishes identically. -/
theorem inwardUnitNormal_of_notMem_frontier {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) : inwardUnitNormal Ω x = 0 :=
  inwardUnitNormal_of_not_mem_frontier hx

/-- On a smooth bounded domain (`n ≥ 2`), any `ν` with `HasInwardUnitNormalAt Ω ν x` equals
`inwardUnitNormal Ω x`. -/
theorem inwardUnitNormal_eq_of_hasInwardUnitNormalAt (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {x ν : EuclideanSpace ℝ (Fin n)} (h : HasInwardUnitNormalAt Ω ν x) :
    inwardUnitNormal Ω x = ν := by
  obtain ⟨ρ, -, -, -, -, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hΩ
  have hxfr : x ∈ frontier Ω := (hasInwardUnitNormalAt_iff.mp h).1
  exact inwardUnitNormal_eq_of_unique h fun ν' hν' ↦
    (((hρ_grad x hxfr).2 ν').mp hν').trans (((hρ_grad x hxfr).2 ν).mp h).symm

/-- On `frontier Ω`, `inwardUnitNormal Ω` agrees with `gradient ρ` for any smooth global defining
function `ρ` of `Ω` (`n ≥ 2`). -/
theorem inwardUnitNormal_eq_gradient_of_definingFunction (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ_grad : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1 ∧
      ∀ ν, HasInwardUnitNormalAt Ω ν x ↔ ν = gradient ρ x)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    inwardUnitNormal Ω x = gradient ρ x :=
  inwardUnitNormal_eq_of_hasInwardUnitNormalAt hn hΩ (((hρ_grad x hx).2 _).mpr rfl)

/-- At every `x ∈ frontier Ω` of a smooth bounded domain (`n ≥ 2`), `inwardUnitNormal Ω x`
satisfies `HasInwardUnitNormalAt Ω (inwardUnitNormal Ω x) x`. -/
theorem IsSmoothBoundedDomain.hasInwardUnitNormalAt_inwardUnitNormal
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    HasInwardUnitNormalAt Ω (inwardUnitNormal Ω x) x := by
  obtain ⟨ρ, -, -, -, -, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hΩ
  rw [inwardUnitNormal_eq_gradient_of_definingFunction hn hΩ hρ_grad hx]
  exact ((hρ_grad x hx).2 _).mpr rfl

/-- At every `x ∈ frontier Ω` of a smooth bounded domain (`n ≥ 2`), `‖inwardUnitNormal Ω x‖ = 1`. -/
@[simp]
theorem norm_inwardUnitNormal (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    ‖inwardUnitNormal Ω x‖ = 1 :=
  (hasInwardUnitNormalAt_iff.mp (hΩ.hasInwardUnitNormalAt_inwardUnitNormal hn hx)).2.1

/-- Norm of `inwardUnitNormal Ω x` is at most `1` at every `x ∈ ℝⁿ` (`n ≥ 2`). -/
theorem norm_inwardUnitNormal_le_one (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) (x : EuclideanSpace ℝ (Fin n)) :
    ‖inwardUnitNormal Ω x‖ ≤ 1 := by
  by_cases hx : x ∈ frontier Ω
  · exact (norm_inwardUnitNormal hn hΩ hx).le
  · simp [inwardUnitNormal_of_notMem_frontier hx]

/-- `inwardUnitNormal Ω` is continuous on `frontier Ω` for any smooth bounded domain (`n ≥ 2`). -/
theorem continuousOn_inwardUnitNormal (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    ContinuousOn (inwardUnitNormal Ω) (frontier Ω) := by
  obtain ⟨ρ, hρ_cd, -, -, -, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hΩ
  have hgrad_cont : Continuous (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρ_cd.continuous_fderiv (by simp))
  exact hgrad_cont.continuousOn.congr fun x hx ↦
    inwardUnitNormal_eq_gradient_of_definingFunction hn hΩ hρ_grad hx

/-- `inwardUnitNormal Ω` is Borel measurable on `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`). -/
theorem measurable_inwardUnitNormal (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    Measurable (inwardUnitNormal Ω) := by
  classical
  rw [show inwardUnitNormal Ω = (frontier Ω).piecewise (inwardUnitNormal Ω) (fun _ ↦ 0) from
    funext fun x ↦ by
      by_cases hx : x ∈ frontier Ω
      · rw [piecewise_eq_of_mem _ _ _ hx]
      · rw [piecewise_eq_of_notMem _ _ _ hx, inwardUnitNormal_of_notMem_frontier hx]]
  exact (continuousOn_inwardUnitNormal hn hΩ).measurable_piecewise continuous_zero.continuousOn
    isClosed_frontier.measurableSet

/-- `(x, σ) ↦ ⟪σ, inwardUnitNormal Ω x⟫_ℝ` is Borel measurable on `ℝⁿ × ℝⁿ` (`n ≥ 2`). -/
theorem measurable_inner_inwardUnitNormal (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    Measurable (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ) :=
  continuous_inner.measurable.comp
    (measurable_snd.prodMk ((measurable_inwardUnitNormal hn hΩ).comp measurable_fst))

/-- In any smooth boundary graph chart `(e, g, a, b)`, the rotated inward unit normal
`e.linear (inwardUnitNormal Ω (e.symm (normalGraphEmbedding g y)))` equals the normalized graph
normal `(1 + ‖fderiv ℝ g y‖²)⁻¹/² • (1, -gradient g y)`. -/
theorem linear_inwardUnitNormal_eq_graphNormal (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))}
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {a b : ℝ}
    (hg_cd : ContDiff ℝ ∞ g)
    (hmem_Ω : ∀ z ∈ normalCylinder a b,
      e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1)
    (hmem_fr : ∀ z ∈ normalCylinder a b,
      e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2)
    {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : TauCeti.normalGraphEmbedding g y ∈ normalCylinder a b) :
    e.linear (inwardUnitNormal Ω (e.symm (TauCeti.normalGraphEmbedding g y))) =
      (Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 ((1 : ℝ), -gradient g y) := by
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, -, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hΩ
  let z₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) := TauCeti.normalGraphEmbedding g y
  let x₀ : EuclideanSpace ℝ (Fin n) := e.symm z₀
  have hx₀_fr : x₀ ∈ frontier Ω := (hmem_fr z₀ hy).mpr (by simp [z₀])
  rw [inwardUnitNormal_eq_gradient_of_definingFunction hn hΩ hρ_grad hx₀_fr]
  let ν : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) := e.linear (gradient ρ x₀)
  have hν_norm : ‖ν‖ = 1 := by
    change ‖e.linearIsometryEquiv (gradient ρ x₀)‖ = 1
    rw [e.linearIsometryEquiv.norm_map, (hρ_grad x₀ hx₀_fr).1]
  let ψ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) → ℝ := fun z ↦ ρ (e.symm z)
  have he_symm_fd : HasFDerivAt e.symm
      e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap z₀ := by
    rw [show (e.symm : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) → EuclideanSpace ℝ (Fin n)) =
      fun z ↦ e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap z + e.symm 0
      from funext fun z ↦ by simpa [vadd_eq_add] using e.symm.map_vadd 0 z]
    exact e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      |>.add_const (e.symm 0)
  have hψ_fd : HasFDerivAt ψ (InnerProductSpace.toDual ℝ _ ν) z₀ := by
    refine ((hasGradientAt_iff_hasFDerivAt.mp
      (hρ_cd.differentiable (by simp) x₀).hasGradientAt).comp z₀ he_symm_fd).congr_fderiv ?_
    ext w; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, ν]
    change ⟪gradient ρ x₀, e.linearIsometryEquiv.symm w⟫_ℝ =
      ⟪e.linearIsometryEquiv (gradient ρ x₀), w⟫_ℝ
    rw [← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  have hng_cont : Continuous (TauCeti.normalGraphEmbedding g) :=
    continuous_iff_continuousAt.mpr fun y' ↦
      (hg_cd.differentiable (by simp) y').hasFDerivAt.normalGraphEmbedding.continuousAt
  have hzero_ev : (fun y' ↦ ψ (TauCeti.normalGraphEmbedding g y')) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_normalCylinder a b).preimage hng_cont |>.mem_nhds hy] with y' hy'
    exact hρ_zero _ ((hmem_fr _ hy').mpr (by simp))
  have hfd_eq := (hψ_fd.comp y
    (hg_cd.differentiable (by simp) y).hasFDerivAt.normalGraphEmbedding).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hzero_ev)
  have hsnd : ν.snd = -(ν.fst • gradient g y) := by
    refine ext_inner_right ℝ fun w ↦ ?_
    have hw := congrArg (fun L : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ ↦ L w) hfd_eq
    simp only [ContinuousLinearMap.comp_apply, zero_apply, InnerProductSpace.toDual_apply_apply,
      WithLp.prod_inner_apply, ContinuousLinearMap.normalGraphL_apply] at hw
    have hf1 : (TauCeti.normalGraphEmbedding (fderiv ℝ g y) w).ofLp.1 = fderiv ℝ g y w :=
      TauCeti.normalGraphEmbedding_fst _ w
    have hf2 : (TauCeti.normalGraphEmbedding (fderiv ℝ g y) w).ofLp.2 = w :=
      TauCeti.normalGraphEmbedding_snd _ w
    have hg_fd : fderiv ℝ g y w = ⟪gradient g y, w⟫_ℝ := by
      rw [← InnerProductSpace.toDual_apply_apply]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ ↦ L w)
        (hasGradientAt_iff_hasFDerivAt.mp (hg_cd.differentiable (by simp) y).hasGradientAt).fderiv
    rw [hf1, hf2, hg_fd] at hw
    rw [inner_neg_left, real_inner_smul_left]
    simp only [RCLike.inner_apply, conj_trivial] at hw
    change ⟪gradient g y, w⟫_ℝ * ν.fst + ⟪ν.snd, w⟫_ℝ = 0 at hw; linarith
  have hν_eq : ν = ν.fst • WithLp.toLp 2 ((1 : ℝ), -gradient g y) :=
    WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp [hsnd, smul_neg]))
  have hfst_nn : 0 ≤ ν.fst := by
    have hz₀_eq : WithLp.toLp 2 (g y + (0 : ℝ), y) = z₀ :=
      WithLp.ofLp_injective 2 (Prod.ext
        (by change g y + 0 = z₀.fst; rw [add_zero]
            exact (TauCeti.normalGraphEmbedding_fst g y).symm)
        (TauCeti.normalGraphEmbedding_snd g y).symm)
    have hψ_fd' : HasFDerivAt ψ (InnerProductSpace.toDual ℝ _ ν)
        (WithLp.toLp 2 (g y + (0 : ℝ), y)) := by rwa [hz₀_eq]
    have hline_deriv : HasDerivAt (fun t : ℝ ↦ ψ (WithLp.toLp 2 (g y + t, y))) ν.fst 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (g y + t, y))
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1)))) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (g y)).prodMk (hasDerivAt_const 0 y)
      have hl : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (g y + t, y))
          (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1))))) 0 :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.hasFDerivAt.comp_hasDerivAt 0 h1
      have hval : (InnerProductSpace.toDual ℝ _) ν
          (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n - 1))))) = ν.fst := by
        simp [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
      simpa only [Function.comp_def, hval] using hψ_fd'.comp_hasDerivAt 0 hl
    have hcont_t : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (g y + t, y)) :=
      (WithLp.homeomorphProd 2 ℝ _).symm.continuous.comp
        ((continuous_const.add continuous_id).prodMk continuous_const)
    have h0_mem : WithLp.toLp 2 (g y + (0 : ℝ), y) ∈ normalCylinder a b := by rwa [hz₀_eq]
    have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ * ψ (WithLp.toLp 2 (g y + t, y)) := by
      filter_upwards [nhdsWithin_le_nhds
        ((isOpen_normalCylinder a b).preimage hcont_t |>.mem_nhds h0_mem),
        self_mem_nhdsWithin] with t ht htpos
      rw [mem_Ioi] at htpos
      exact mul_nonneg (inv_nonneg.mpr htpos.le)
        (hρ_pos _ ((hmem_Ω _ ht).mpr (by change g y < g y + t; linarith))).le
    have hψ0 : ψ (WithLp.toLp 2 (g y, y)) = 0 := by
      rw [show WithLp.toLp 2 (g y, y) = z₀ by simpa using hz₀_eq]; exact hρ_zero _ hx₀_fr
    exact ge_of_tendsto
      (by simpa [slope_def_module, hψ0] using hline_deriv.tendsto_slope_zero_right) hpos_ev
  have hnorm_grad_g : ‖gradient g y‖ = ‖fderiv ℝ g y‖ := by
    rw [(hasGradientAt_iff_hasFDerivAt.mp
      (hg_cd.differentiable (by simp) y).hasGradientAt).fderiv, LinearIsometryEquiv.norm_map]
  have hnorm_vec : ‖WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ =
      Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp [hnorm_grad_g]
  have hfst_eq : ν.fst = (Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ := by
    have hn1 := congrArg norm hν_eq
    rw [hν_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hfst_nn, hnorm_vec] at hn1
    exact eq_inv_of_mul_eq_one_left hn1.symm
  rw [show e.linear (gradient ρ x₀) = ν from rfl, hν_eq, hfst_eq]

/-- The **inward unit-sphere bundle** `U⁺ = {(x, σ) ∈ ∂Ω × S^{n-1} : ⟪σ, ν_Ω(x)⟫_ℝ > 0}`. -/
def inwardSphereBundle (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {u | u.1 ∈ frontier Ω ∧ u.2 ∈ Metric.sphere 0 1 ∧ 0 < ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ}

/-- Definitional unfolding of `inwardSphereBundle`. -/
theorem inwardSphereBundle_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    inwardSphereBundle Ω =
      {u | u.1 ∈ frontier Ω ∧ u.2 ∈ Metric.sphere 0 1 ∧ 0 < ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ} := by
  rw [inwardSphereBundle]

@[simp, grind =]
theorem mem_inwardSphereBundle_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    u ∈ inwardSphereBundle Ω ↔
      u.1 ∈ frontier Ω ∧ u.2 ∈ Metric.sphere 0 1 ∧ 0 < ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ := by
  rw [inwardSphereBundle_def]; rfl

/-- `inwardSphereBundle Ω` is Borel measurable for every smooth bounded domain `Ω` (`n ≥ 2`). -/
theorem measurableSet_inwardSphereBundle (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    MeasurableSet (inwardSphereBundle Ω) := by
  rw [inwardSphereBundle_def]
  exact (isClosed_frontier.measurableSet.preimage measurable_fst).inter <|
    (isClosed_sphere.measurableSet.preimage measurable_snd).inter <|
      measurableSet_lt measurable_const (measurable_inner_inwardUnitNormal hn hΩ)

/-- Cosine-weighted **Liouville inward bundle measure** `⟪σ, ν_Ω(x)⟫_ℝ dσ dℋ^{n-1}(x)` on `U⁺`. -/
def inwardBundleMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (((surfaceMeasure Ω).prod (unitSphereMeasure n)).restrict (inwardSphereBundle Ω)).withDensity
    (fun u ↦ ENNReal.ofReal ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ)

/-- Definitional unfolding of `inwardBundleMeasure`. -/
theorem inwardBundleMeasure_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    inwardBundleMeasure Ω =
      (((surfaceMeasure Ω).prod (unitSphereMeasure n)).restrict (inwardSphereBundle Ω)).withDensity
        (fun u ↦ ENNReal.ofReal ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ) := by
  rw [inwardBundleMeasure]

/-- Almost every element under `inwardBundleMeasure Ω` lies in `inwardSphereBundle Ω` (`n ≥ 2`). -/
theorem ae_inwardBundleMeasure_mem (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    ∀ᵐ u ∂(inwardBundleMeasure Ω), u ∈ inwardSphereBundle Ω := by
  rw [inwardBundleMeasure_def]
  exact withDensity_absolutelyContinuous _ _
    (ae_restrict_mem (measurableSet_inwardSphereBundle hn hΩ))

/-- `inwardBundleMeasure Ω` is a finite Borel measure for every smooth bounded `Ω` (`n ≥ 2`). -/
theorem isFiniteMeasure_inwardBundleMeasure (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    IsFiniteMeasure (inwardBundleMeasure Ω) := by
  have _ : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  refine ⟨?_⟩
  rw [inwardBundleMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine (setLIntegral_mono' (measurableSet_inwardSphereBundle hn hΩ) fun u hu ↦ ?_).trans_lt
    (by rw [setLIntegral_one]; exact measure_lt_top _ _)
  rw [mem_inwardSphereBundle_iff] at hu
  have hcs := real_inner_le_norm u.2 (inwardUnitNormal Ω u.1)
  rw [show ‖u.2‖ = 1 by simpa using hu.2.1, one_mul] at hcs
  exact ENNReal.ofReal_le_one.mpr (hcs.trans (norm_inwardUnitNormal_le_one hn hΩ u.1))

private lemma measurable_ofReal_inner_inwardUnitNormal (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) :
    Measurable (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ) :=
  ENNReal.measurable_ofReal.comp (measurable_inner_inwardUnitNormal hn hΩ)

/-- Lebesgue integral against `inwardBundleMeasure Ω` unfolded onto `inwardSphereBundle Ω`. -/
theorem lintegral_inwardBundleMeasure (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω)
    (F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ u, F u ∂(inwardBundleMeasure Ω) = ∫⁻ u in inwardSphereBundle Ω,
        ENNReal.ofReal ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ * F u
        ∂((surfaceMeasure Ω).prod (unitSphereMeasure n)) := by
  rw [inwardBundleMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_ofReal_inner_inwardUnitNormal hn hΩ)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) F]; rfl

/-- Bochner integral against `inwardBundleMeasure Ω` unfolded onto `inwardSphereBundle Ω`. -/
theorem integral_inwardBundleMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → F) :
    ∫ u, g u ∂(inwardBundleMeasure Ω) = ∫ u in inwardSphereBundle Ω,
        ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ • g u ∂((surfaceMeasure Ω).prod (unitSphereMeasure n)) := by
  rw [inwardBundleMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_ofReal_inner_inwardUnitNormal hn hΩ)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurableSet_inwardSphereBundle hn hΩ) fun u hu ↦ ?_
  rw [mem_inwardSphereBundle_iff] at hu; rw [ENNReal.toReal_ofReal hu.2.2.le]

/-- Integrability under `inwardBundleMeasure Ω` iff cosine-weighted integrability on `U⁺`. -/
theorem integrable_inwardBundleMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → F) :
    Integrable g (inwardBundleMeasure Ω) ↔
      IntegrableOn (fun u ↦ ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ • g u) (inwardSphereBundle Ω)
        ((surfaceMeasure Ω).prod (unitSphereMeasure n)) := by
  rw [inwardBundleMeasure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_ofReal_inner_inwardUnitNormal hn hΩ)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), IntegrableOn]
  exact integrable_congr ((ae_restrict_mem (measurableSet_inwardSphereBundle hn hΩ)).mono
    fun u hu ↦ by
      dsimp only; rw [mem_inwardSphereBundle_iff] at hu; rw [ENNReal.toReal_ofReal hu.2.2.le])

private lemma setIntegral_inwardSphereBundle_weight_fst (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hw_meas : Measurable w) (hw_bdd : ∀ u ∈ inwardSphereBundle Ω, ‖w u‖ ≤ 1)
    (hw_int : ∀ x ∈ frontier Ω,
      ∫ σ in {σ | 0 < ⟪σ, inwardUnitNormal Ω x⟫_ℝ}, w (x, σ) ∂(unitSphereMeasure n) = c)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Integrable h (surfaceMeasure Ω)) :
    ∫ u in inwardSphereBundle Ω, w u * h u.1
      ∂((surfaceMeasure Ω).prod (unitSphereMeasure n)) =
      c * ∫ x, h x ∂(surfaceMeasure Ω) := by
  have _ : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  rw [← integral_indicator (measurableSet_inwardSphereBundle hn hΩ)]
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    (inwardSphereBundle Ω).indicator fun u ↦ w u * h u.1
  have hG_int : Integrable G ((surfaceMeasure Ω).prod (unitSphereMeasure n)) := by
    refine (hh.norm.mul_prod (integrable_const (1 : ℝ))).mono'
      ((hw_meas.aestronglyMeasurable.mul hh.aestronglyMeasurable.comp_fst).indicator
        (measurableSet_inwardSphereBundle hn hΩ)) (Eventually.of_forall fun u ↦ ?_)
    dsimp only [G]
    by_cases hmem : u ∈ inwardSphereBundle Ω
    · rw [indicator_of_mem hmem, norm_mul, mul_one, mul_comm]
      exact mul_le_of_le_one_right (norm_nonneg (h u.1)) (hw_bdd u hmem)
    · simp [indicator_of_notMem hmem]
  rw [integral_prod G hG_int]
  have hae : ∀ᵐ x ∂(surfaceMeasure Ω), ∫ σ, G (x, σ) ∂(unitSphereMeasure n) = c * h x := by
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    let Sx : Set (EuclideanSpace ℝ (Fin n)) := {σ | 0 < ⟪σ, inwardUnitNormal Ω x⟫_ℝ}
    have hm_hem : MeasurableSet Sx :=
      (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
    have hcongr : ∀ᵐ σ ∂(unitSphereMeasure n),
        G (x, σ) = Sx.indicator (fun σ ↦ h x * w (x, σ)) σ := by
      filter_upwards [ae_unitSphereMeasure_mem_sphere n] with σ hσ
      dsimp only [G]
      by_cases hpos : σ ∈ Sx
      · have hmem : (x, σ) ∈ inwardSphereBundle Ω := mem_inwardSphereBundle_iff.mpr ⟨hx, hσ, hpos⟩
        rw [indicator_of_mem hmem, indicator_of_mem hpos, mul_comm]
      · have hnot : (x, σ) ∉ inwardSphereBundle Ω :=
          fun hm ↦ hpos (mem_inwardSphereBundle_iff.mp hm).2.2
        rw [indicator_of_notMem hnot, indicator_of_notMem hpos]
    rw [integral_congr_ae hcongr, integral_indicator hm_hem, integral_const_mul, hw_int x hx,
      mul_comm]
  rw [integral_congr_ae hae, integral_const_mul]

/-- **Cosine-weighted boundary projection identity**: integrating `h(x)` against
`inwardBundleMeasure Ω` yields `ω_{n-1} ∫_{∂Ω} h dℋ^{n-1}` (`n ≥ 2`). -/
theorem integral_inwardBundleMeasure_fst (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Integrable h (surfaceMeasure Ω)) :
    ∫ u, h u.1 ∂(inwardBundleMeasure Ω) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) *
        ∫ x, h x ∂(surfaceMeasure Ω) := by
  rw [integral_inwardBundleMeasure hn hΩ]; simp_rw [smul_eq_mul]
  refine setIntegral_inwardSphereBundle_weight_fst hn hΩ (measurable_inner_inwardUnitNormal hn hΩ)
    (fun u hu ↦ ?_) (fun x hx ↦ setIntegral_hemisphere_inner hn (norm_inwardUnitNormal hn hΩ hx)) hh
  rw [mem_inwardSphereBundle_iff] at hu
  have hu2 : ‖u.2‖ = 1 := by simpa using hu.2.1
  rw [Real.norm_eq_abs, abs_of_pos hu.2.2]
  have hcs := real_inner_le_norm u.2 (inwardUnitNormal Ω u.1)
  rwa [hu2, norm_inwardUnitNormal hn hΩ hu.1, mul_one] at hcs

/-- Explicit `inwardSphereBundle Ω` form of the cosine-weighted boundary projection identity. -/
theorem setIntegral_inwardSphereBundle_mul_inner (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Integrable h (surfaceMeasure Ω)) :
    ∫ u in inwardSphereBundle Ω, h u.1 * ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ
      ∂((surfaceMeasure Ω).prod (unitSphereMeasure n)) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) *
        ∫ x, h x ∂(surfaceMeasure Ω) := by
  have hcomm : (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      h u.1 * ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ) =
      fun u ↦ ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ • h u.1 := funext fun _ ↦ mul_comm _ _
  rw [hcomm, ← integral_inwardBundleMeasure hn hΩ, integral_inwardBundleMeasure_fst hn hΩ hh]

/-- In dimension `3`, integrating `h(x)` against `inwardBundleMeasure Ω` yields `π ∫_{∂Ω} h dℋ²`. -/
theorem integral_inwardBundleMeasure_fst_three {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsSmoothBoundedDomain Ω) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : Integrable h (surfaceMeasure Ω)) :
    ∫ u, h u.1 ∂(inwardBundleMeasure Ω) = Real.pi * ∫ x, h x ∂(surfaceMeasure Ω) := by
  rw [integral_inwardBundleMeasure_fst (by decide) hΩ hh, volume_real_unitBall_two]

/-- **Unweighted boundary projection identity**: integrating `h(x)` over `inwardSphereBundle Ω`
yields `(|S^{n-1}| / 2) ∫_{∂Ω} h dℋ^{n-1}` (`n ≥ 2`). -/
theorem setIntegral_inwardSphereBundle_fst (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Integrable h (surfaceMeasure Ω)) :
    ∫ u in inwardSphereBundle Ω, h u.1 ∂((surfaceMeasure Ω).prod (unitSphereMeasure n)) =
      ((unitSphereMeasure n).real univ / 2) * ∫ x, h x ∂(surfaceMeasure Ω) := by
  simpa only [one_mul] using setIntegral_inwardSphereBundle_weight_fst hn hΩ
    (w := fun _ ↦ 1) measurable_const (fun _ _ ↦ by simp)
    (fun x hx ↦ setIntegral_hemisphere_one (norm_inwardUnitNormal hn hΩ hx)) hh

/-- In dimension `3`, the unweighted integral of `h(x)` over `inwardSphereBundle Ω` equals
`2 π ∫_{∂Ω} h dℋ²`. -/
theorem setIntegral_inwardSphereBundle_fst_three {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsSmoothBoundedDomain Ω) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : Integrable h (surfaceMeasure Ω)) :
    ∫ u in inwardSphereBundle Ω, h u.1 ∂((surfaceMeasure Ω).prod (unitSphereMeasure 3)) =
      (2 * Real.pi) * ∫ x, h x ∂(surfaceMeasure Ω) := by
  rw [setIntegral_inwardSphereBundle_fst (by decide) hΩ hh, unitSphereMeasure_real_three_univ]; ring

/-- **Quadratic-cosine boundary projection identity**: integrating
`h(x) * ⟪σ, inwardUnitNormal Ω x⟫_ℝ ^ 2` over `inwardSphereBundle Ω` yields
`(|S^{n-1}| / (2 n)) ∫_{∂Ω} h dℋ^{n-1}` (`n ≥ 2`). -/
theorem setIntegral_inwardSphereBundle_mul_inner_sq (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Integrable h (surfaceMeasure Ω)) :
    ∫ u in inwardSphereBundle Ω, h u.1 * ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ ^ 2
      ∂((surfaceMeasure Ω).prod (unitSphereMeasure n)) =
      ((unitSphereMeasure n).real Set.univ / (2 * n)) * ∫ x, h x ∂(surfaceMeasure Ω) := by
  rw [show (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      h u.1 * ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ ^ 2) =
      fun u ↦ ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ ^ 2 * h u.1 from funext fun _ ↦ mul_comm _ _]
  refine setIntegral_inwardSphereBundle_weight_fst hn hΩ
    ((measurable_inner_inwardUnitNormal hn hΩ).pow_const 2) (fun u hu ↦ ?_) (fun x hx ↦ ?_) hh
  · rw [mem_inwardSphereBundle_iff] at hu
    have hu2 : ‖u.2‖ = 1 := by simpa using hu.2.1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs := abs_real_inner_le_norm u.2 (inwardUnitNormal Ω u.1)
    rw [hu2, norm_inwardUnitNormal hn hΩ hu.1, mul_one] at hcs
    nlinarith [abs_le.mp hcs]
  · exact setIntegral_hemisphere_inner_sq (by omega) (norm_inwardUnitNormal hn hΩ hx)

/-- In dimension `3`, integrating `h(x) * ⟪σ, inwardUnitNormal Ω x⟫_ℝ ^ 2` over
`inwardSphereBundle Ω` yields `(2 π / 3) ∫_{∂Ω} h dℋ²`. -/
theorem setIntegral_inwardSphereBundle_mul_inner_sq_three {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsSmoothBoundedDomain Ω) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : Integrable h (surfaceMeasure Ω)) :
    ∫ u in inwardSphereBundle Ω, h u.1 * ⟪u.2, inwardUnitNormal Ω u.1⟫_ℝ ^ 2
      ∂((surfaceMeasure Ω).prod (unitSphereMeasure 3)) =
      (2 * Real.pi / 3) * ∫ x, h x ∂(surfaceMeasure Ω) := by
  rw [setIntegral_inwardSphereBundle_mul_inner_sq (by decide) hΩ hh,
    unitSphereMeasure_real_three_univ]; ring

/-- **Negative witness for `inwardSphereBundle`**: `(x, -inwardUnitNormal Ω x)` lies in
`frontier Ω ×ˢ Metric.sphere 0 1` yet does not belong to `inwardSphereBundle Ω` (`n ≥ 2`). -/
theorem not_mem_inwardSphereBundle_neg_inwardUnitNormal (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    (x, -inwardUnitNormal Ω x) ∈ frontier Ω ×ˢ Metric.sphere 0 1 ∧
      (x, -inwardUnitNormal Ω x) ∉ inwardSphereBundle Ω := by
  have hn1 := norm_inwardUnitNormal hn hΩ hx
  refine ⟨⟨hx, by simp [hn1]⟩, fun hmem ↦ ?_⟩
  have hpos := (mem_inwardSphereBundle_iff.mp hmem).2.2
  rw [inner_neg_left, real_inner_self_eq_norm_sq, hn1] at hpos; norm_num at hpos

/-- Explicit inward unit normal on `Metric.ball c R` (`R > 0`, `n ≥ 2`). -/
theorem inwardUnitNormal_ball (hn : 2 ≤ n) {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere c R) :
    inwardUnitNormal (Metric.ball c R) x = -(R⁻¹ • (x - c)) := by
  have hΩ : IsSmoothBoundedDomain (Metric.ball c R) := isSmoothBoundedDomain_ball c hR
  have hx_norm : ‖x - c‖ = R := by simpa [dist_eq_norm] using hx
  have hx_fr : x ∈ frontier (Metric.ball c R) := by rwa [frontier_ball c hR.ne']
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y - c‖ ^ 2 - R ^ 2
  have hφ_cd : ContDiff ℝ ∞ φ := by
    rw [show φ = fun y ↦ ⟪y - c, y - c⟫_ℝ - R ^ 2 from funext fun y ↦ by simp [φ]]
    exact ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).sub
      contDiff_const
  have hgrad_φ : gradient φ x = (2 : ℝ) • (x - c) := by
    have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ ((2 : ℝ) • (x - c))) x := by
      have h1 : HasFDerivAt ((fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) ∘ fun y ↦ id y - c)
          ((2 • innerSL ℝ (x - c)).comp (ContinuousLinearMap.id ℝ _)) x :=
        (hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
      refine (h1.sub_const (R ^ 2)).congr_fderiv ?_
      ext w; simp [InnerProductSpace.toDual_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hgrad_ne : gradient φ x ≠ 0 := by
    rw [hgrad_φ]; exact smul_ne_zero two_ne_zero fun h0 ↦ by rw [h0, norm_zero] at hx_norm; linarith
  have hchart : (univ : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball c R =
      univ ∩ {y | φ y < 0} := by
    ext y; simp only [univ_inter, Metric.mem_ball, dist_eq_norm, mem_ofPred_eq, φ, sub_neg]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (y - c)], fun h ↦ by nlinarith [norm_nonneg (y - c)]⟩
  have hchar := (hasInwardUnitNormalAt_iff_of_definingFunction hn Metric.isOpen_ball isOpen_univ
    (mem_univ x) hx_fr hφ_cd hgrad_ne hchart (inwardUnitNormal (Metric.ball c R) x)).mp
    (hΩ.hasInwardUnitNormalAt_inwardUnitNormal hn hx_fr)
  rw [hchar, hgrad_φ, norm_smul, Real.norm_of_nonneg zero_le_two, hx_norm, smul_smul]
  congr 1; rw [show (2 * R)⁻¹ * 2 = R⁻¹ by field_simp [hR.ne']]

/-- **`[Nontrivial]` witness for `inwardSphereBundle`** on `Metric.ball c R` (`R > 0`, `n ≥ 2`). -/
theorem nontrivial_inwardSphereBundle_ball (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) : Nontrivial (inwardSphereBundle (Metric.ball c R)) := by
  have hmem : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      (c - R • e, e) ∈ inwardSphereBundle (Metric.ball c R) := fun e he ↦ by
    have hsph : c - R • e ∈ Metric.sphere c R := by
      simp [sub_eq_add_neg, norm_smul, Real.norm_of_nonneg hR.le, he]
    refine mem_inwardSphereBundle_iff.mpr ⟨by rwa [frontier_ball c hR.ne'], by simp [he], ?_⟩
    rw [inwardUnitNormal_ball hn hR hsph, sub_sub_cancel_left, smul_neg, neg_neg, smul_smul,
      inv_mul_cancel₀ hR.ne', one_smul, real_inner_self_eq_norm_sq, he]; norm_num
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨⟨(c - R • e₀, e₀), hmem e₀ he₀⟩, ⟨(c - R • (-e₀), -e₀), hmem (-e₀) (by simp [he₀])⟩,
    fun h ↦ ?_⟩
  have h2 : (e₀ : EuclideanSpace ℝ (Fin n)) = -e₀ := congrArg (fun p ↦ p.1.2) h
  have hnorm : ‖(2 : ℝ) • e₀‖ = 0 := by
    rw [two_smul]; have hsum : e₀ + e₀ = 0 := by nth_rw 2 [h2]; simp
    simp [hsum]
  rw [norm_smul, Real.norm_of_nonneg zero_le_two, he₀, mul_one] at hnorm; norm_num at hnorm

end InwardSphereBundle

end TauCeti.PDE
