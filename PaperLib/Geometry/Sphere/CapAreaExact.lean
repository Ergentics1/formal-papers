module

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.GreatSubsphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Exact Normalized Spherical Cap Measures in Dimensions Two and Three

Exact closed-form evaluations of the normalized uniform sphere probability measure
`TauCeti.Probability.uniformSphereMeasure E` and the unnormalized polar surface measure
`(volume : Measure E).toSphere` on closed spherical caps `Metric.closedSphericalCap`, open
spherical caps `Metric.openSphericalCap`, and intrinsic geodesic balls
`{x | PaperLib.Geometry.Sphere.sphericalDist 1 x a ≤ δ}` and
`{x | PaperLib.Geometry.Sphere.sphericalDist 1 x a < δ}` on the unit sphere
`Metric.sphere (0 : E) 1` in dimensions `2` and `3`:

1. **Intrinsic geodesic balls and level-set nullity**: for any unit vector `a` and angular radius
   `δ ∈ [0, π]`, the closed and open geodesic balls of radius `δ` around `a` coincide with
   `Metric.closedSphericalCap (a : E) (Real.cos δ)` and
   `Metric.openSphericalCap (a : E) (Real.cos δ)`. In every dimension `d ≥ 2`, every hyperplane
   slice `{x | ⟪x, v⟫ = t}` (`v ≠ 0`) has `uniformSphereMeasure E` equal to `0`, so closed and
   open spherical caps have identical measure, and every cap of positive angular radius
   `δ ∈ (0, π]` has strictly positive uniform measure.
2. **Exact circular arc / spherical cap formula in dimension `2`**: pulling
   `uniformSphereMeasure E` back through a linear isometric equivalence onto
   `EuclideanSpace ℝ (Fin 2)` and `TauCeti.circleSphereHomeomorph` on `AddCircle (2 * π)` yields
   `uniformSphereMeasure E (Metric.closedSphericalCap a (Real.cos δ)) = ENNReal.ofReal (δ / π)`
   (and the same value for open caps, intrinsic geodesic balls, and `ENNReal.ofReal (2 * δ)` for
   the unnormalized `2π`-length measure).
3. **Exact spherical cap area formula in dimension `3`**: specializing
   `TauCeti.Probability.map_inner_uniformSphereMeasure` and
   `TauCeti.Probability.betaMeasure_map_centered_eq_withDensity` to shape parameter
   `(3 - 1) / 2 = 1` shows that the inner-product projection `u ↦ ⟪a, u⟫` is uniformly
   distributed on `(-1, 1)` with density `1 / 2`, yielding
   `uniformSphereMeasure E (Metric.closedSphericalCap a t) = ENNReal.ofReal ((1 - t) / 2)` for
   `t ∈ [-1, 1]`, `ENNReal.ofReal (Real.sin (δ / 2) ^ 2)` in angular radius `δ ∈ [0, π]`, and
   `ENNReal.ofReal (4 * π * Real.sin (δ / 2) ^ 2)` for the unnormalized `4π` surface measure.
4. **Boundary evaluations and separation witnesses**: exact values `0`, `1 / 2`, and `1` at
   `δ = 0`, `δ = π / 2`, and `δ = π`, concrete interior evaluations on `EuclideanSpace ℝ (Fin 2)`
   and `EuclideanSpace ℝ (Fin 3)`, a dimension-`1` sharpness witness on `ℝ`, and an explicit
   separation witness on `EuclideanSpace ℝ (Fin 3)` showing that at `δ = π / 2` the normalized
   cap measure is `1 / 2 ≠ 3 / 2 = 3 * sin (π / 4) ^ 2`.

## Main declarations

* `MeasureTheory.setOf_sphericalDist_le_eq_closedSphericalCap`,
  `MeasureTheory.setOf_sphericalDist_lt_eq_openSphericalCap`: exact identifications between
  intrinsic geodesic balls on `Metric.sphere (0 : E) 1` and spherical caps.
* `MeasureTheory.uniformSphereMeasure_inner_eq_const_zero`,
  `MeasureTheory.uniformSphereMeasure_openSphericalCap_eq_closedSphericalCap`,
  `MeasureTheory.uniformSphereMeasure_sphericalDist_le_pos`,
  `MeasureTheory.uniformSphereMeasure_sphericalDist_lt_pos`: level-set nullity, equality of
  open and closed cap measures for `dim E ≥ 2`, and positivity for `δ ∈ (0, π]`.
* `MeasureTheory.uniformSphereMeasure_closedSphericalCap_finrank_two`,
  `MeasureTheory.uniformSphereMeasure_openSphericalCap_finrank_two`,
  `MeasureTheory.uniformSphereMeasure_sphericalDist_le_finrank_two`,
  `MeasureTheory.uniformSphereMeasure_sphericalDist_lt_finrank_two`,
  `MeasureTheory.toSphere_volume_closedSphericalCap_finrank_two`: exact normalized and
  unnormalized cap measures in dimension `2`.
* `MeasureTheory.map_inner_uniformSphereMeasure_finrank_three`,
  `MeasureTheory.uniformSphereMeasure_closedSphericalCap_finrank_three`,
  `MeasureTheory.uniformSphereMeasure_openSphericalCap_finrank_three`,
  `MeasureTheory.uniformSphereMeasure_closedSphericalCap_cos_finrank_three`,
  `MeasureTheory.uniformSphereMeasure_openSphericalCap_cos_finrank_three`,
  `MeasureTheory.uniformSphereMeasure_sphericalDist_le_finrank_three`,
  `MeasureTheory.uniformSphereMeasure_sphericalDist_lt_finrank_three`,
  `MeasureTheory.toSphere_volume_closedSphericalCap_cos_finrank_three`: exact normalized
  and unnormalized cap measures in dimension `3`.
* `MeasureTheory.uniformSphereMeasure_closedSphericalCap_pi_div_two_euclideanFinThree`,
  `MeasureTheory.uniformSphereMeasure_closedSphericalCap_pi_div_two_ne_three_sin_sq`,
  `MeasureTheory.uniformSphereMeasure_closedSphericalCap_pi_div_two_toReal_finThree`:
  boundary evaluations and concrete separation witnesses on `EuclideanSpace ℝ (Fin 3)`.

Every declaration in this module uses only standard Lean axioms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti.Probability PaperLib.Geometry.Sphere
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### Intrinsic Geodesic Balls and Spherical Cap Identifications -/

section GeodesicBallCap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma cos_sphericalDist_one (x a : sphere (0 : E) 1) :
    Real.cos (sphericalDist 1 x a) = ⟪(x : E), (a : E)⟫_ℝ := by
  rw [sphericalDist_one, InnerProductGeometry.cos_angle, norm_eq_of_mem_sphere x,
    norm_eq_of_mem_sphere a, mul_one, div_one]

private lemma sphericalDist_one_mem_Icc (x a : sphere (0 : E) 1) :
    sphericalDist 1 x a ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨sphericalDist_nonneg zero_le_one x a, by
    simpa only [one_mul] using sphericalDist_le_mul_pi zero_le_one x a⟩

/-- On the unit sphere `Metric.sphere (0 : E) 1`, for `δ ∈ [0, π]`, a point `x` lies within
intrinsic geodesic distance `δ` of `a` if and only if `x` belongs to the closed spherical cap
`Metric.closedSphericalCap (a : E) (Real.cos δ)`. -/
theorem sphericalDist_le_iff_mem_closedSphericalCap (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) (x : sphere (0 : E) 1) :
    sphericalDist 1 x a ≤ δ ↔ x ∈ Metric.closedSphericalCap (a : E) (Real.cos δ) := by
  rw [Metric.mem_closedSphericalCap, ← cos_sphericalDist_one x a]
  exact (Real.strictAntiOn_cos.le_iff_ge hδ (sphericalDist_one_mem_Icc x a)).symm

/-- For `a : sphere (0 : E) 1` and `δ ∈ [0, π]`, the closed intrinsic geodesic ball of radius `δ`
around `a` equals `Metric.closedSphericalCap (a : E) (Real.cos δ)`. -/
theorem setOf_sphericalDist_le_eq_closedSphericalCap (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    {x : sphere (0 : E) 1 | sphericalDist 1 x a ≤ δ} =
      Metric.closedSphericalCap (a : E) (Real.cos δ) :=
  Set.ext fun x ↦ sphericalDist_le_iff_mem_closedSphericalCap a hδ x

/-- On the unit sphere `Metric.sphere (0 : E) 1`, for `δ ∈ [0, π]`, a point `x` lies at strict
intrinsic geodesic distance `< δ` from `a` if and only if `x` belongs to the open spherical cap
`Metric.openSphericalCap (a : E) (Real.cos δ)`. -/
theorem sphericalDist_lt_iff_mem_openSphericalCap (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) (x : sphere (0 : E) 1) :
    sphericalDist 1 x a < δ ↔ x ∈ Metric.openSphericalCap (a : E) (Real.cos δ) := by
  rw [Metric.mem_openSphericalCap, ← cos_sphericalDist_one x a]
  exact (Real.strictAntiOn_cos.lt_iff_gt hδ (sphericalDist_one_mem_Icc x a)).symm

/-- For `a : sphere (0 : E) 1` and `δ ∈ [0, π]`, the open intrinsic geodesic ball of radius `δ`
around `a` equals `Metric.openSphericalCap (a : E) (Real.cos δ)`. -/
theorem setOf_sphericalDist_lt_eq_openSphericalCap (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    {x : sphere (0 : E) 1 | sphericalDist 1 x a < δ} =
      Metric.openSphericalCap (a : E) (Real.cos δ) :=
  Set.ext fun x ↦ sphericalDist_lt_iff_mem_openSphericalCap a hδ x

/-- Ambient unit-vector form of `setOf_sphericalDist_le_eq_closedSphericalCap`. -/
theorem setOf_sphericalDist_le_eq_closedSphericalCap_of_norm_eq_one {a : E} (ha : ‖a‖ = 1)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    {x : sphere (0 : E) 1 | sphericalDist 1 x ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩ ≤ δ} =
      Metric.closedSphericalCap a (Real.cos δ) :=
  setOf_sphericalDist_le_eq_closedSphericalCap ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩ hδ

/-- Ambient unit-vector form of `setOf_sphericalDist_lt_eq_openSphericalCap`. -/
theorem setOf_sphericalDist_lt_eq_openSphericalCap_of_norm_eq_one {a : E} (ha : ‖a‖ = 1)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    {x : sphere (0 : E) 1 | sphericalDist 1 x ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩ < δ} =
      Metric.openSphericalCap a (Real.cos δ) :=
  setOf_sphericalDist_lt_eq_openSphericalCap ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩ hδ

end GeodesicBallCap

/-! ### Level-Set Nullity, Open/Closed Cap Measure Equality, and Positivity -/

section LevelSetAndPositivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In dimension `d ≥ 2`, every affine hyperplane section `{x : sphere (0 : E) 1 | ⟪x, v⟫ = t}`
determined by a nonzero vector `v` has uniform sphere measure zero. -/
theorem uniformSphereMeasure_inner_eq_const_zero (hd : 2 ≤ Module.finrank ℝ E)
    {v : E} (hv : v ≠ 0) (t : ℝ) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | ⟪(x : E), v⟫_ℝ = t} = 0 := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) := by fun_prop
  have hset : {x : sphere (0 : E) 1 | ⟪(x : E), v⟫_ℝ = t} =
      (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) ⁻¹' {t} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, real_inner_comm]
  let c : ℝ := (t / ‖v‖ + 1) / 2
  have hpre : (fun y : ℝ ↦ ‖v‖ * (-1 + 2 * y)) ⁻¹' {t} = {c} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, c]
    constructor
    · intro hy
      have hy' : -1 + 2 * y = t / ‖v‖ := by
        rw [eq_div_iff hv_pos.ne']
        linarith
      linarith
    · intro hy
      rw [hy]
      field_simp [hv_pos.ne']
      ring
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton t),
    map_inner_uniformSphereMeasure hd v,
    Measure.map_apply (by fun_prop) (measurableSet_singleton t), hpre,
    betaMeasure_eq_withDensity_ofReal, withDensity_apply _ (measurableSet_singleton c),
    Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]

/-- In dimension `d ≥ 2`, open and closed spherical caps in any nonzero direction `v` at any
threshold `t` have the same uniform sphere measure. -/
theorem uniformSphereMeasure_openSphericalCap_eq_closedSphericalCap
    (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : v ≠ 0) (t : ℝ) :
    uniformSphereMeasure E (Metric.openSphericalCap v t) =
      uniformSphereMeasure E (Metric.closedSphericalCap v t) := by
  have hunion : Metric.closedSphericalCap v t =
      Metric.openSphericalCap v t ∪ {x : sphere (0 : E) 1 | ⟪(x : E), v⟫_ℝ = t} := by
    ext x
    simp only [Metric.mem_closedSphericalCap, mem_union, Metric.mem_openSphericalCap,
      mem_ofPred_eq, le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint (Metric.openSphericalCap v t)
      {x : sphere (0 : E) 1 | ⟪(x : E), v⟫_ℝ = t} :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Metric.mem_openSphericalCap.1 hx₁).ne' hx₂
  have hZ_meas : MeasurableSet {x : sphere (0 : E) 1 | ⟪(x : E), v⟫_ℝ = t} :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  rw [hunion, measure_union hdisj hZ_meas, uniformSphereMeasure_inner_eq_const_zero hd hv t,
    add_zero]

/-- In dimension `d ≥ 2`, open and closed intrinsic geodesic balls of radius `δ ∈ [0, π]` on the
unit sphere have identical uniform sphere measure. -/
theorem uniformSphereMeasure_sphericalDist_lt_eq_le (hd : 2 ≤ Module.finrank ℝ E)
    (a : sphere (0 : E) 1) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a < δ} =
      uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a ≤ δ} := by
  have ha_ne : (a : E) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero a
  rw [setOf_sphericalDist_lt_eq_openSphericalCap a hδ,
    setOf_sphericalDist_le_eq_closedSphericalCap a hδ]
  exact uniformSphereMeasure_openSphericalCap_eq_closedSphericalCap hd ha_ne (Real.cos δ)

/-- For any unit vector `a` and any `δ ∈ (0, π]`, the open spherical cap of angular radius `δ`
around `a` has strictly positive uniform sphere measure. -/
theorem uniformSphereMeasure_openSphericalCap_cos_pos (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) Real.pi) :
    0 < uniformSphereMeasure E (Metric.openSphericalCap (a : E) (Real.cos δ)) := by
  have ha_mem : a ∈ Metric.openSphericalCap (a : E) (Real.cos δ) := by
    rw [Metric.mem_openSphericalCap, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a, one_pow,
      ← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ.1.le, hδ.2⟩ hδ.1
  have ha_supp : a ∈ (uniformSphereMeasure E).support := by
    rw [support_uniformSphereMeasure]
    exact mem_univ a
  rw [Measure.support_eq_forall_isOpen] at ha_supp
  exact ha_supp (Metric.openSphericalCap (a : E) (Real.cos δ)) ha_mem
    (Metric.isOpen_openSphericalCap (a : E) (Real.cos δ))

/-- For any unit vector `a` and any `δ ∈ (0, π]`, the closed spherical cap of angular radius `δ`
around `a` has strictly positive uniform sphere measure. -/
theorem uniformSphereMeasure_closedSphericalCap_cos_pos (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) Real.pi) :
    0 < uniformSphereMeasure E (Metric.closedSphericalCap (a : E) (Real.cos δ)) :=
  (uniformSphereMeasure_openSphericalCap_cos_pos a hδ).trans_le
    (measure_mono (Metric.openSphericalCap_subset_closedSphericalCap (a : E) (Real.cos δ)))

/-- For any unit vector `a` and any `δ ∈ (0, π]`, the open intrinsic geodesic ball of radius `δ`
around `a` has strictly positive uniform sphere measure. -/
theorem uniformSphereMeasure_sphericalDist_lt_pos (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) Real.pi) :
    0 < uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a < δ} := by
  rw [setOf_sphericalDist_lt_eq_openSphericalCap a ⟨hδ.1.le, hδ.2⟩]
  exact uniformSphereMeasure_openSphericalCap_cos_pos a hδ

/-- For any unit vector `a` and any `δ ∈ (0, π]`, the closed intrinsic geodesic ball of radius `δ`
around `a` has strictly positive uniform sphere measure. -/
theorem uniformSphereMeasure_sphericalDist_le_pos (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) Real.pi) :
    0 < uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a ≤ δ} := by
  rw [setOf_sphericalDist_le_eq_closedSphericalCap a ⟨hδ.1.le, hδ.2⟩]
  exact uniformSphereMeasure_closedSphericalCap_cos_pos a hδ

private theorem toSphere_volume_eq_univ_mul_uniformSphereMeasure (s : Set (sphere (0 : E) 1)) :
    (volume : Measure E).toSphere s =
      (volume : Measure E).toSphere Set.univ * uniformSphereMeasure E s := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun x ↦ by simpa [Subsingleton.elim (x : E) 0] using x.2⟩
    simp [Set.eq_empty_of_isEmpty s]
  · have hσ₀ : (volume : Measure E).toSphere Set.univ ≠ 0 :=
      Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
    rw [uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hσ₀ (measure_ne_top _ _), one_mul]

end LevelSetAndPositivity

/-! ### Exact Normalized and Surface Measures in Dimension Two -/

section FinrankTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local instance factTwoPiPosCapArea : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_linearIsometryEquiv_finTwo_inner_eq (hd : Module.finrank ℝ E = 2)
    {a : E} (ha : ‖a‖ = 1) :
    ∃ ψ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ x : E, ⟪x, a⟫_ℝ = ψ x 0 := by
  let b : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  let g : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := b.repr
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hnorm : ‖g a‖ = ‖w‖ := by
    rw [g.norm_map, ha]
    simp [w]
  let ψ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    g.trans (Submodule.reflection (ℝ ∙ (g a - w))ᗮ)
  have hψa : ψ a = w := Submodule.reflection_sub hnorm
  refine ⟨ψ, fun x ↦ ?_⟩
  rw [← ψ.inner_map_map, hψa]
  simp [w, EuclideanSpace.inner_single_right]

private lemma cos_le_cos_iff_mem_Icc_of_mem_Ico {δ t : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) (ht : t ∈ Set.Ico (-Real.pi) Real.pi) :
    Real.cos δ ≤ Real.cos t ↔ t ∈ Set.Icc (-δ) δ := by
  rcases le_or_gt 0 t with ht0 | ht0
  · have ht_icc : t ∈ Set.Icc (0 : ℝ) Real.pi := ⟨ht0, ht.2.le⟩
    rw [Real.strictAntiOn_cos.le_iff_ge hδ ht_icc]
    exact ⟨fun h ↦ ⟨by linarith [hδ.1], h⟩, fun h ↦ h.2⟩
  · have hnt_icc : -t ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith [ht.1]⟩
    rw [← Real.cos_neg t, Real.strictAntiOn_cos.le_iff_ge hδ hnt_icc]
    exact ⟨fun h ↦ ⟨by linarith, by linarith [hδ.1]⟩, fun h ↦ by linarith [h.1]⟩

/-- **Exact circular-arc / spherical-cap measure in dimension `2`**: for a unit vector `a` in a
`2`-dimensional real inner product space `E` and any angular radius `δ ∈ [0, π]`, the normalized
uniform measure of `Metric.closedSphericalCap a (Real.cos δ)` equals `δ / π`. -/
theorem uniformSphereMeasure_closedSphericalCap_finrank_two
    (hd : Module.finrank ℝ E = 2) {a : E} (ha : ‖a‖ = 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    uniformSphereMeasure E (Metric.closedSphericalCap a (Real.cos δ)) =
      ENNReal.ofReal (δ / Real.pi) := by
  obtain ⟨ψ, hψ⟩ := exists_linearIsometryEquiv_finTwo_inner_eq hd ha
  let f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : E) 1 :=
    Subtype.map ψ.symm (fun x hx ↦ by simpa using hx)
  let φ : AddCircle (2 * Real.pi) → sphere (0 : E) 1 := f ∘ TauCeti.circleSphereHomeomorph
  have hf_meas : Measurable f := ψ.symm.continuous.measurable.subtype_map _
  have hφ_meas : Measurable φ := hf_meas.comp TauCeti.circleSphereHomeomorph.continuous.measurable
  have hmap_circle : Measure.map φ AddCircle.haarAddCircle = uniformSphereMeasure E := by
    dsimp only [φ]
    rw [← Measure.map_map hf_meas TauCeti.circleSphereHomeomorph.continuous.measurable,
      TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
      ψ.symm.map_uniformSphereMeasure]
  let chart : AddCircle (2 * Real.pi) → ℝ :=
    fun θ ↦ (AddCircle.equivIco (2 * Real.pi) (-Real.pi) θ : ℝ)
  have hchart_meas : Measurable chart :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) (-Real.pi)).measurable
  have hpre : φ ⁻¹' Metric.closedSphericalCap a (Real.cos δ) = chart ⁻¹' Set.Icc (-δ) δ := by
    ext θ
    simp only [mem_preimage, Metric.mem_closedSphericalCap]
    have hinner : ⟪(f (TauCeti.circleSphereHomeomorph θ) : E), a⟫_ℝ =
        Real.cos (chart θ) := by
      dsimp only [f]
      rw [Subtype.map_coe, hψ, ψ.apply_symm_apply]
      have hcoe : ((chart θ : ℝ) : AddCircle (2 * Real.pi)) = θ :=
        AddCircle.coe_equivIco
      conv_lhs => rw [← hcoe, TauCeti.circleSphereHomeomorph_coe]
      simp
    have hchart_mem : chart θ ∈ Set.Ico (-Real.pi) Real.pi := by
      have hp := (AddCircle.equivIco (2 * Real.pi) (-Real.pi) θ).property
      simpa only [mem_Ico, show -Real.pi + 2 * Real.pi = Real.pi by ring] using hp
    change Real.cos δ ≤ ⟪(f (TauCeti.circleSphereHomeomorph θ) : E), a⟫_ℝ ↔
      chart θ ∈ Set.Icc (-δ) δ
    rw [hinner]
    exact cos_le_cos_iff_mem_Icc_of_mem_Ico hδ hchart_mem
  have hmap_chart : Measure.map chart AddCircle.haarAddCircle =
      (volume.restrict (Set.Ico (-Real.pi) Real.pi)).withDensity
        (fun _ : ℝ ↦ (ENNReal.ofReal (2 * Real.pi))⁻¹) := by
    have h1 := AddCircle.map_coe_equivIco_withDensity_haarAddCircle (T := 2 * Real.pi)
      (-Real.pi) (f := 1)
    rw [withDensity_one] at h1
    simpa only [chart, Pi.one_apply, mul_one,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] using h1
  have hsub : Set.Icc (-δ) δ ⊆ Set.Icc (-Real.pi) Real.pi :=
    Set.Icc_subset_Icc (neg_le_neg hδ.2) hδ.2
  rw [← hmap_circle,
    Measure.map_apply hφ_meas (Metric.isClosed_closedSphericalCap a (Real.cos δ)).measurableSet,
    hpre, ← Measure.map_apply hchart_meas measurableSet_Icc, hmap_chart,
    withDensity_apply _ measurableSet_Icc, setLIntegral_const,
    Measure.restrict_congr_set Ico_ae_eq_Icc, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr hsub, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
    ← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos Real.two_pi_pos]
  congr 1
  field_simp [Real.pi_pos.ne']

/-- In dimension `2`, the open spherical cap `Metric.openSphericalCap a (Real.cos δ)` for a unit
vector `a` and `δ ∈ [0, π]` has normalized uniform measure `δ / π`. -/
theorem uniformSphereMeasure_openSphericalCap_finrank_two
    (hd : Module.finrank ℝ E = 2) {a : E} (ha : ‖a‖ = 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    uniformSphereMeasure E (Metric.openSphericalCap a (Real.cos δ)) =
      ENNReal.ofReal (δ / Real.pi) := by
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (ha ▸ one_ne_zero)
  rw [uniformSphereMeasure_openSphericalCap_eq_closedSphericalCap (by omega) ha_ne (Real.cos δ)]
  exact uniformSphereMeasure_closedSphericalCap_finrank_two hd ha hδ

/-- In dimension `2`, the closed intrinsic geodesic ball `{x | sphericalDist 1 x a ≤ δ}`
for `a : sphere (0 : E) 1` and `δ ∈ [0, π]` has normalized uniform measure `δ / π`. -/
theorem uniformSphereMeasure_sphericalDist_le_finrank_two
    (hd : Module.finrank ℝ E = 2) (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a ≤ δ} =
      ENNReal.ofReal (δ / Real.pi) := by
  rw [setOf_sphericalDist_le_eq_closedSphericalCap a hδ]
  exact uniformSphereMeasure_closedSphericalCap_finrank_two hd (norm_eq_of_mem_sphere a) hδ

/-- In dimension `2`, the open intrinsic geodesic ball `{x | sphericalDist 1 x a < δ}` for
`a : sphere (0 : E) 1` and `δ ∈ [0, π]` has normalized uniform measure `δ / π`. -/
theorem uniformSphereMeasure_sphericalDist_lt_finrank_two
    (hd : Module.finrank ℝ E = 2) (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a < δ} =
      ENNReal.ofReal (δ / Real.pi) := by
  rw [setOf_sphericalDist_lt_eq_openSphericalCap a hδ]
  exact uniformSphereMeasure_openSphericalCap_finrank_two hd (norm_eq_of_mem_sphere a) hδ

/-- Ambient unit-vector form of `uniformSphereMeasure_sphericalDist_le_finrank_two`. -/
theorem uniformSphereMeasure_sphericalDist_le_finrank_two_of_norm_eq_one
    (hd : Module.finrank ℝ E = 2) {a : E} (ha : ‖a‖ = 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    uniformSphereMeasure E
        {x : sphere (0 : E) 1 | sphericalDist 1 x ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩ ≤ δ} =
      ENNReal.ofReal (δ / Real.pi) :=
  uniformSphereMeasure_sphericalDist_le_finrank_two hd ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩ hδ

/-- Ambient unit-vector form of `uniformSphereMeasure_sphericalDist_lt_finrank_two`. -/
theorem uniformSphereMeasure_sphericalDist_lt_finrank_two_of_norm_eq_one
    (hd : Module.finrank ℝ E = 2) {a : E} (ha : ‖a‖ = 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    uniformSphereMeasure E
        {x : sphere (0 : E) 1 | sphericalDist 1 x ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩ < δ} =
      ENNReal.ofReal (δ / Real.pi) :=
  uniformSphereMeasure_sphericalDist_lt_finrank_two hd ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩ hδ

/-- Height-threshold form of the exact `d = 2` cap measure: for `t ∈ [-1, 1]`, the closed spherical
cap `Metric.closedSphericalCap a t` has normalized uniform measure `Real.arccos t / π`. -/
theorem uniformSphereMeasure_closedSphericalCap_arccos_finrank_two
    (hd : Module.finrank ℝ E = 2) {a : E} (ha : ‖a‖ = 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    uniformSphereMeasure E (Metric.closedSphericalCap a t) =
      ENNReal.ofReal (Real.arccos t / Real.pi) := by
  have h := uniformSphereMeasure_closedSphericalCap_finrank_two hd ha (δ := Real.arccos t)
    ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩
  rwa [Real.cos_arccos ht.1 ht.2] at h

/-- Height-threshold form of the exact `d = 2` open cap measure: for `t ∈ [-1, 1]`, the open
spherical cap `Metric.openSphericalCap a t` has normalized uniform measure `Real.arccos t / π`. -/
theorem uniformSphereMeasure_openSphericalCap_arccos_finrank_two
    (hd : Module.finrank ℝ E = 2) {a : E} (ha : ‖a‖ = 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    uniformSphereMeasure E (Metric.openSphericalCap a t) =
      ENNReal.ofReal (Real.arccos t / Real.pi) := by
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (ha ▸ one_ne_zero)
  rw [uniformSphereMeasure_openSphericalCap_eq_closedSphericalCap (by omega) ha_ne t]
  exact uniformSphereMeasure_closedSphericalCap_arccos_finrank_two hd ha ht

/-- In any `2`-dimensional real inner product space `E`, the total polar surface measure of the
unit circle `Metric.sphere (0 : E) 1` is `2π`. -/
theorem toSphere_volume_univ_of_finrank_two (hd : Module.finrank ℝ E = 2) :
    (volume : Measure E).toSphere Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, hd]
  congr 1
  norm_num [Real.Gamma_one]

/-- In dimension `2`, the unnormalized polar surface measure `(volume : Measure E).toSphere` of a
closed spherical cap of angular radius `δ ∈ [0, π]` equals `2δ`. -/
theorem toSphere_volume_closedSphericalCap_finrank_two
    (hd : Module.finrank ℝ E = 2) {a : E} (ha : ‖a‖ = 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    (volume : Measure E).toSphere (Metric.closedSphericalCap a (Real.cos δ)) =
      ENNReal.ofReal (2 * δ) := by
  rw [toSphere_volume_eq_univ_mul_uniformSphereMeasure, toSphere_volume_univ_of_finrank_two hd,
    uniformSphereMeasure_closedSphericalCap_finrank_two hd ha hδ,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [Real.pi_pos.ne']

/-- In dimension `2`, the unnormalized polar surface measure `(volume : Measure E).toSphere` of an
open spherical cap of angular radius `δ ∈ [0, π]` equals `2δ`. -/
theorem toSphere_volume_openSphericalCap_finrank_two
    (hd : Module.finrank ℝ E = 2) {a : E} (ha : ‖a‖ = 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    (volume : Measure E).toSphere (Metric.openSphericalCap a (Real.cos δ)) =
      ENNReal.ofReal (2 * δ) := by
  rw [toSphere_volume_eq_univ_mul_uniformSphereMeasure, toSphere_volume_univ_of_finrank_two hd,
    uniformSphereMeasure_openSphericalCap_finrank_two hd ha hδ,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [Real.pi_pos.ne']

/-- In dimension `2`, the closed intrinsic geodesic ball of radius `δ ∈ (0, π]` has strictly
positive uniform sphere measure. -/
theorem uniformSphereMeasure_sphericalDist_le_pos_finrank_two
    (hd : Module.finrank ℝ E = 2) (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) Real.pi) :
    0 < uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a ≤ δ} := by
  rw [uniformSphereMeasure_sphericalDist_le_finrank_two hd a ⟨hδ.1.le, hδ.2⟩]
  exact ENNReal.ofReal_pos.mpr (div_pos hδ.1 Real.pi_pos)

/-- In dimension `2`, the open intrinsic geodesic ball of radius `δ ∈ (0, π]` has strictly positive
uniform sphere measure. -/
theorem uniformSphereMeasure_sphericalDist_lt_pos_finrank_two
    (hd : Module.finrank ℝ E = 2) (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) Real.pi) :
    0 < uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a < δ} := by
  rw [uniformSphereMeasure_sphericalDist_lt_finrank_two hd a ⟨hδ.1.le, hδ.2⟩]
  exact ENNReal.ofReal_pos.mpr (div_pos hδ.1 Real.pi_pos)

end FinrankTwo

/-! ### Exact Normalized and Surface Measures in Dimension Three -/

section FinrankThree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Archimedes axial projection law in dimension `3`**: for any unit vector `a` in a
`3`-dimensional real inner product space `E`, the inner-product projection `u ↦ ⟪a, u⟫` of a
uniform point on `S²` is uniformly distributed on `(-1, 1)` with density `1 / 2`. -/
theorem map_inner_uniformSphereMeasure_finrank_three
    (hd : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) :
    (uniformSphereMeasure E).map (fun u : sphere (0 : E) 1 ↦ ⟪a, (u : E)⟫_ℝ) =
      volume.withDensity ((Set.Ioo (-1 : ℝ) 1).indicator fun _ ↦ ENNReal.ofReal (1 / 2)) := by
  have hd2 : 2 ≤ Module.finrank ℝ E := by omega
  have hbeta : ProbabilityTheory.beta (1 / 2) 1 = 2 := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, mul_one,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsqrt]
  rw [map_inner_uniformSphereMeasure hd2 a, ha, hd]
  have hshape : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  have haff : (fun x : ℝ ↦ (1 : ℝ) * (-1 + 2 * x)) = fun x : ℝ ↦ -1 + 2 * x := by
    ext x
    ring
  rw [hshape, haff, betaMeasure_map_centered_eq_withDensity]
  congr 1
  funext z
  by_cases hz : z ∈ Set.Ioo (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, sub_self, Real.rpow_zero, hbeta]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

/-- **Exact spherical-cap measure in dimension `3` (height threshold)**: for a unit vector `a` in a
`3`-dimensional real inner product space `E` and any threshold `t ∈ [-1, 1]`, the normalized
uniform measure of `Metric.closedSphericalCap a t` equals `(1 - t) / 2`. -/
theorem uniformSphereMeasure_closedSphericalCap_finrank_three
    (hd : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    uniformSphereMeasure E (Metric.closedSphericalCap a t) =
      ENNReal.ofReal ((1 - t) / 2) := by
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪a, (u : E)⟫_ℝ) := by fun_prop
  have hset : Metric.closedSphericalCap a t =
      (fun u : sphere (0 : E) 1 ↦ ⟪a, (u : E)⟫_ℝ) ⁻¹' Set.Ici t := by
    ext u
    simp only [Metric.mem_closedSphericalCap, mem_preimage, mem_Ici, real_inner_comm]
  have hinter : volume (Set.Ioo (-1 : ℝ) 1 ∩ Set.Ici t) = ENNReal.ofReal (1 - t) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · rw [Set.inter_eq_left.mpr fun _ h ↦ (Set.mem_Ioo.mp h).1.le, Real.volume_Ioo]
    · have heq : Set.Ioo (-1 : ℝ) 1 ∩ Set.Ici t = Set.Ico t 1 := by
        ext z
        simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
        exact ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨ht_gt.trans_le h1, h2⟩, h1⟩⟩
      rw [heq, Real.volume_Ico]
  rw [hset, ← Measure.map_apply hmeas measurableSet_Ici,
    map_inner_uniformSphereMeasure_finrank_three hd ha, withDensity_apply _ measurableSet_Ici,
    setLIntegral_indicator measurableSet_Ioo, setLIntegral_const, hinter,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- In dimension `3`, the open spherical cap `Metric.openSphericalCap a t` for a unit vector `a`
and `t ∈ [-1, 1]` has normalized uniform measure `(1 - t) / 2`. -/
theorem uniformSphereMeasure_openSphericalCap_finrank_three
    (hd : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    uniformSphereMeasure E (Metric.openSphericalCap a t) =
      ENNReal.ofReal ((1 - t) / 2) := by
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (ha ▸ one_ne_zero)
  rw [uniformSphereMeasure_openSphericalCap_eq_closedSphericalCap (by omega) ha_ne t]
  exact uniformSphereMeasure_closedSphericalCap_finrank_three hd ha ht

/-- **Exact spherical-cap measure in dimension `3` (angular radius)**: for a unit vector `a` in a
`3`-dimensional real inner product space `E` and any angular radius `δ ∈ [0, π]`, the normalized
uniform measure of `Metric.closedSphericalCap a (Real.cos δ)` equals `Real.sin (δ / 2) ^ 2`. -/
theorem uniformSphereMeasure_closedSphericalCap_cos_finrank_three
    (hd : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) {δ : ℝ}
    (_hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    uniformSphereMeasure E (Metric.closedSphericalCap a (Real.cos δ)) =
      ENNReal.ofReal (Real.sin (δ / 2) ^ 2) := by
  have hcos_mem : Real.cos δ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos δ, Real.cos_le_one δ⟩
  rw [uniformSphereMeasure_closedSphericalCap_finrank_three hd ha hcos_mem]
  congr 1
  have hcos : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
    conv_lhs => rw [show δ = 2 * (δ / 2) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (δ / 2)]
  linarith

/-- In dimension `3`, the open spherical cap `Metric.openSphericalCap a (Real.cos δ)` for a unit
vector `a` and `δ ∈ [0, π]` has normalized uniform measure `Real.sin (δ / 2) ^ 2`. -/
theorem uniformSphereMeasure_openSphericalCap_cos_finrank_three
    (hd : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    uniformSphereMeasure E (Metric.openSphericalCap a (Real.cos δ)) =
      ENNReal.ofReal (Real.sin (δ / 2) ^ 2) := by
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (ha ▸ one_ne_zero)
  rw [uniformSphereMeasure_openSphericalCap_eq_closedSphericalCap (by omega) ha_ne (Real.cos δ)]
  exact uniformSphereMeasure_closedSphericalCap_cos_finrank_three hd ha hδ

/-- In dimension `3`, the closed intrinsic geodesic ball `{x | sphericalDist 1 x a ≤ δ}`
for `a : sphere (0 : E) 1` and `δ ∈ [0, π]` has normalized uniform measure
`Real.sin (δ / 2) ^ 2`. -/
theorem uniformSphereMeasure_sphericalDist_le_finrank_three
    (hd : Module.finrank ℝ E = 3) (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a ≤ δ} =
      ENNReal.ofReal (Real.sin (δ / 2) ^ 2) := by
  rw [setOf_sphericalDist_le_eq_closedSphericalCap a hδ]
  exact uniformSphereMeasure_closedSphericalCap_cos_finrank_three hd (norm_eq_of_mem_sphere a) hδ

/-- In dimension `3`, the open intrinsic geodesic ball `{x | sphericalDist 1 x a < δ}` for
`a : sphere (0 : E) 1` and `δ ∈ [0, π]` has normalized uniform measure `Real.sin (δ / 2) ^ 2`. -/
theorem uniformSphereMeasure_sphericalDist_lt_finrank_three
    (hd : Module.finrank ℝ E = 3) (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a < δ} =
      ENNReal.ofReal (Real.sin (δ / 2) ^ 2) := by
  rw [setOf_sphericalDist_lt_eq_openSphericalCap a hδ]
  exact uniformSphereMeasure_openSphericalCap_cos_finrank_three hd (norm_eq_of_mem_sphere a) hδ

/-- Ambient unit-vector form of `uniformSphereMeasure_sphericalDist_le_finrank_three`. -/
theorem uniformSphereMeasure_sphericalDist_le_finrank_three_of_norm_eq_one
    (hd : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    uniformSphereMeasure E
        {x : sphere (0 : E) 1 | sphericalDist 1 x ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩ ≤ δ} =
      ENNReal.ofReal (Real.sin (δ / 2) ^ 2) :=
  uniformSphereMeasure_sphericalDist_le_finrank_three hd ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩ hδ

/-- Ambient unit-vector form of `uniformSphereMeasure_sphericalDist_lt_finrank_three`. -/
theorem uniformSphereMeasure_sphericalDist_lt_finrank_three_of_norm_eq_one
    (hd : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    uniformSphereMeasure E
        {x : sphere (0 : E) 1 | sphericalDist 1 x ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩ < δ} =
      ENNReal.ofReal (Real.sin (δ / 2) ^ 2) :=
  uniformSphereMeasure_sphericalDist_lt_finrank_three hd ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩ hδ

/-- In any `3`-dimensional real inner product space `E`, the total polar surface measure of the
unit `2`-sphere `Metric.sphere (0 : E) 1` is `4π`. -/
theorem toSphere_volume_univ_of_finrank_three (hd : Module.finrank ℝ E = 3) :
    (volume : Measure E).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, hd]
  congr 1
  have hG : Real.Gamma ((3 : ℝ) / 2) = √Real.pi / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hp : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Nat.cast_ofNat, hG, hp]
  field_simp [hsqrt]
  ring

/-- In dimension `3`, the unnormalized polar surface measure `(volume : Measure E).toSphere` of a
closed spherical cap `Metric.closedSphericalCap a t` (`t ∈ [-1, 1]`) equals `2π (1 - t)`. -/
theorem toSphere_volume_closedSphericalCap_finrank_three
    (hd : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (volume : Measure E).toSphere (Metric.closedSphericalCap a t) =
      ENNReal.ofReal (2 * Real.pi * (1 - t)) := by
  rw [toSphere_volume_eq_univ_mul_uniformSphereMeasure, toSphere_volume_univ_of_finrank_three hd,
    uniformSphereMeasure_closedSphericalCap_finrank_three hd ha ht,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- In dimension `3`, the unnormalized polar surface measure `(volume : Measure E).toSphere` of a
closed spherical cap of angular radius `δ ∈ [0, π]` equals `4π sin (δ / 2) ^ 2`. -/
theorem toSphere_volume_closedSphericalCap_cos_finrank_three
    (hd : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    (volume : Measure E).toSphere (Metric.closedSphericalCap a (Real.cos δ)) =
      ENNReal.ofReal (4 * Real.pi * Real.sin (δ / 2) ^ 2) := by
  rw [toSphere_volume_eq_univ_mul_uniformSphereMeasure, toSphere_volume_univ_of_finrank_three hd,
    uniformSphereMeasure_closedSphericalCap_cos_finrank_three hd ha hδ,
    ← ENNReal.ofReal_mul (by positivity)]

/-- In dimension `3`, the unnormalized polar surface measure `(volume : Measure E).toSphere` of an
open spherical cap of angular radius `δ ∈ [0, π]` equals `4π sin (δ / 2) ^ 2`. -/
theorem toSphere_volume_openSphericalCap_cos_finrank_three
    (hd : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) Real.pi) :
    (volume : Measure E).toSphere (Metric.openSphericalCap a (Real.cos δ)) =
      ENNReal.ofReal (4 * Real.pi * Real.sin (δ / 2) ^ 2) := by
  rw [toSphere_volume_eq_univ_mul_uniformSphereMeasure, toSphere_volume_univ_of_finrank_three hd,
    uniformSphereMeasure_openSphericalCap_cos_finrank_three hd ha hδ,
    ← ENNReal.ofReal_mul (by positivity)]

/-- In dimension `3`, the closed intrinsic geodesic ball of radius `δ ∈ (0, π]` has strictly
positive uniform sphere measure. -/
theorem uniformSphereMeasure_sphericalDist_le_pos_finrank_three
    (hd : Module.finrank ℝ E = 3) (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) Real.pi) :
    0 < uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a ≤ δ} := by
  rw [uniformSphereMeasure_sphericalDist_le_finrank_three hd a ⟨hδ.1.le, hδ.2⟩]
  have hsin : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ.1) (by linarith [hδ.2, Real.pi_pos])
  exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos hsin)

/-- In dimension `3`, the open intrinsic geodesic ball of radius `δ ∈ (0, π]` has strictly positive
uniform sphere measure. -/
theorem uniformSphereMeasure_sphericalDist_lt_pos_finrank_three
    (hd : Module.finrank ℝ E = 3) (a : sphere (0 : E) 1) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) Real.pi) :
    0 < uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a < δ} := by
  rw [uniformSphereMeasure_sphericalDist_lt_finrank_three hd a ⟨hδ.1.le, hδ.2⟩]
  have hsin : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ.1) (by linarith [hδ.2, Real.pi_pos])
  exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos hsin)

end FinrankThree

/-! ### Boundary Evaluations and Concrete Separation Witnesses -/

section BoundaryAndWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In dimension `2`, the closed spherical cap of angular radius `0` has uniform measure `0`. -/
theorem uniformSphereMeasure_closedSphericalCap_cos_zero_finrank_two
    (hd : Module.finrank ℝ E = 2) {a : E} (ha : ‖a‖ = 1) :
    uniformSphereMeasure E (Metric.closedSphericalCap a (Real.cos 0)) = 0 := by
  rw [uniformSphereMeasure_closedSphericalCap_finrank_two hd ha ⟨le_rfl, Real.pi_pos.le⟩]
  simp

/-- In dimension `2`, the closed spherical cap of angular radius `π / 2` (the closed hemisphere)
has uniform measure `1 / 2`. -/
theorem uniformSphereMeasure_closedSphericalCap_cos_pi_div_two_finrank_two
    (hd : Module.finrank ℝ E = 2) {a : E} (ha : ‖a‖ = 1) :
    uniformSphereMeasure E (Metric.closedSphericalCap a (Real.cos (Real.pi / 2))) = 1 / 2 := by
  rw [uniformSphereMeasure_closedSphericalCap_finrank_two hd ha
    ⟨half_pos Real.pi_pos |>.le, half_le_self Real.pi_pos.le⟩]
  have hdiv : (Real.pi / 2) / Real.pi = 1 / 2 := by field_simp [Real.pi_pos.ne']
  rw [hdiv, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- In dimension `2`, the closed spherical cap of angular radius `π` (the full sphere) has
uniform measure `1`. -/
theorem uniformSphereMeasure_closedSphericalCap_cos_pi_finrank_two
    (hd : Module.finrank ℝ E = 2) {a : E} (ha : ‖a‖ = 1) :
    uniformSphereMeasure E (Metric.closedSphericalCap a (Real.cos Real.pi)) = 1 := by
  rw [uniformSphereMeasure_closedSphericalCap_finrank_two hd ha ⟨Real.pi_pos.le, le_rfl⟩,
    div_self Real.pi_pos.ne', ENNReal.ofReal_one]

/-- In dimension `3`, the closed spherical cap of angular radius `0` has uniform measure `0`. -/
theorem uniformSphereMeasure_closedSphericalCap_cos_zero_finrank_three
    (hd : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) :
    uniformSphereMeasure E (Metric.closedSphericalCap a (Real.cos 0)) = 0 := by
  rw [uniformSphereMeasure_closedSphericalCap_cos_finrank_three hd ha ⟨le_rfl, Real.pi_pos.le⟩]
  simp

/-- In dimension `3`, the closed spherical cap of angular radius `π / 2` (the closed hemisphere)
has uniform measure `1 / 2`. -/
theorem uniformSphereMeasure_closedSphericalCap_cos_pi_div_two_finrank_three
    (hd : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) :
    uniformSphereMeasure E (Metric.closedSphericalCap a (Real.cos (Real.pi / 2))) = 1 / 2 := by
  rw [uniformSphereMeasure_closedSphericalCap_cos_finrank_three hd ha
    ⟨half_pos Real.pi_pos |>.le, half_le_self Real.pi_pos.le⟩]
  have hsin : Real.sin ((Real.pi / 2) / 2) ^ 2 = 1 / 2 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsin, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- In dimension `3`, the closed spherical cap of angular radius `π` (the full sphere) has
uniform measure `1`. -/
theorem uniformSphereMeasure_closedSphericalCap_cos_pi_finrank_three
    (hd : Module.finrank ℝ E = 3) {a : E} (ha : ‖a‖ = 1) :
    uniformSphereMeasure E (Metric.closedSphericalCap a (Real.cos Real.pi)) = 1 := by
  rw [uniformSphereMeasure_closedSphericalCap_cos_finrank_three hd ha ⟨Real.pi_pos.le, le_rfl⟩]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- At angular radius `δ = π / 2`, `Metric.closedSphericalCap a (Real.cos (Real.pi / 2))` equals
`Metric.closedHemisphere a`. -/
theorem closedSphericalCap_cos_pi_div_two_eq_closedHemisphere (a : E) :
    Metric.closedSphericalCap a (Real.cos (Real.pi / 2)) = Metric.closedHemisphere a := by
  rw [Real.cos_pi_div_two, Metric.closedHemisphere_def]

/-- In dimension `2`, the closed geodesic ball of radius `0` has uniform measure `0`. -/
theorem uniformSphereMeasure_sphericalDist_le_zero_finrank_two
    (hd : Module.finrank ℝ E = 2) (a : sphere (0 : E) 1) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a ≤ 0} = 0 := by
  rw [setOf_sphericalDist_le_eq_closedSphericalCap a ⟨le_rfl, Real.pi_pos.le⟩]
  exact uniformSphereMeasure_closedSphericalCap_cos_zero_finrank_two hd (norm_eq_of_mem_sphere a)

/-- In dimension `2`, the closed geodesic ball of radius `π / 2` has uniform measure `1 / 2`. -/
theorem uniformSphereMeasure_sphericalDist_le_pi_div_two_finrank_two
    (hd : Module.finrank ℝ E = 2) (a : sphere (0 : E) 1) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a ≤ Real.pi / 2} =
      1 / 2 := by
  rw [setOf_sphericalDist_le_eq_closedSphericalCap a
    ⟨half_pos Real.pi_pos |>.le, half_le_self Real.pi_pos.le⟩]
  exact uniformSphereMeasure_closedSphericalCap_cos_pi_div_two_finrank_two
    hd (norm_eq_of_mem_sphere a)

/-- In dimension `2`, the closed geodesic ball of radius `π` has uniform measure `1`. -/
theorem uniformSphereMeasure_sphericalDist_le_pi_finrank_two
    (hd : Module.finrank ℝ E = 2) (a : sphere (0 : E) 1) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a ≤ Real.pi} = 1 := by
  rw [setOf_sphericalDist_le_eq_closedSphericalCap a ⟨Real.pi_pos.le, le_rfl⟩]
  exact uniformSphereMeasure_closedSphericalCap_cos_pi_finrank_two hd (norm_eq_of_mem_sphere a)

/-- In dimension `3`, the closed geodesic ball of radius `0` has uniform measure `0`. -/
theorem uniformSphereMeasure_sphericalDist_le_zero_finrank_three
    (hd : Module.finrank ℝ E = 3) (a : sphere (0 : E) 1) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a ≤ 0} = 0 := by
  rw [setOf_sphericalDist_le_eq_closedSphericalCap a ⟨le_rfl, Real.pi_pos.le⟩]
  exact uniformSphereMeasure_closedSphericalCap_cos_zero_finrank_three hd (norm_eq_of_mem_sphere a)

/-- In dimension `3`, the closed geodesic ball of radius `π / 2` has uniform measure `1 / 2`. -/
theorem uniformSphereMeasure_sphericalDist_le_pi_div_two_finrank_three
    (hd : Module.finrank ℝ E = 3) (a : sphere (0 : E) 1) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a ≤ Real.pi / 2} =
      1 / 2 := by
  rw [setOf_sphericalDist_le_eq_closedSphericalCap a
    ⟨half_pos Real.pi_pos |>.le, half_le_self Real.pi_pos.le⟩]
  exact uniformSphereMeasure_closedSphericalCap_cos_pi_div_two_finrank_three
    hd (norm_eq_of_mem_sphere a)

/-- In dimension `3`, the closed geodesic ball of radius `π` has uniform measure `1`. -/
theorem uniformSphereMeasure_sphericalDist_le_pi_finrank_three
    (hd : Module.finrank ℝ E = 3) (a : sphere (0 : E) 1) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | sphericalDist 1 x a ≤ Real.pi} = 1 := by
  rw [setOf_sphericalDist_le_eq_closedSphericalCap a ⟨Real.pi_pos.le, le_rfl⟩]
  exact uniformSphereMeasure_closedSphericalCap_cos_pi_finrank_three hd (norm_eq_of_mem_sphere a)

/-- Concrete witness on `EuclideanSpace ℝ (Fin 3)`: at angular radius `δ = π / 2`, the normalized
uniform measure of the closed spherical cap around `e₀` equals `1 / 2`. -/
theorem uniformSphereMeasure_closedSphericalCap_pi_div_two_euclideanFinThree :
    let a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (Metric.closedSphericalCap (a : EuclideanSpace ℝ (Fin 3)) (Real.cos (Real.pi / 2))) =
      1 / 2 := by
  intro a
  exact uniformSphereMeasure_closedSphericalCap_cos_pi_div_two_finrank_three
    (by simp) (norm_eq_of_mem_sphere a)

/-- Explicit separation witness on `EuclideanSpace ℝ (Fin 3)` (`ℝ≥0∞` form): at `δ = π / 2`,
the normalized `d = 3` cap measure `1 / 2` is strictly distinct from the unnormalized prefactor
`3 * sin (δ / 2) ^ 2 = 3 / 2`. -/
theorem uniformSphereMeasure_closedSphericalCap_pi_div_two_ne_three_sin_sq :
    let a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (Metric.closedSphericalCap (a : EuclideanSpace ℝ (Fin 3)) (Real.cos (Real.pi / 2))) ≠
      ENNReal.ofReal (3 * Real.sin ((Real.pi / 2) / 2) ^ 2) := by
  intro a h
  rw [uniformSphereMeasure_closedSphericalCap_pi_div_two_euclideanFinThree] at h
  have hsin : 3 * Real.sin ((Real.pi / 2) / 2) ^ 2 = 3 / 2 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsin] at h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by norm_num)] at hreal
  norm_num at hreal

/-- Explicit separation witness on `EuclideanSpace ℝ (Fin 3)` (real-valued form): at `δ = π / 2`,
the normalized `d = 3` cap measure equals `1 / 2` whereas `3 * sin (δ / 2) ^ 2 = 3 / 2`. -/
theorem uniformSphereMeasure_closedSphericalCap_pi_div_two_toReal_finThree :
    let a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (Metric.closedSphericalCap
          (a : EuclideanSpace ℝ (Fin 3)) (Real.cos (Real.pi / 2)))).toReal = 1 / 2 ∧
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (Metric.closedSphericalCap
          (a : EuclideanSpace ℝ (Fin 3)) (Real.cos (Real.pi / 2)))).toReal ≠
        3 * Real.sin ((Real.pi / 2) / 2) ^ 2 := by
  intro a
  have hval : (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      (Metric.closedSphericalCap (a : EuclideanSpace ℝ (Fin 3)) (Real.cos (Real.pi / 2)))).toReal =
      1 / 2 := by
    rw [uniformSphereMeasure_closedSphericalCap_pi_div_two_euclideanFinThree,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  refine ⟨hval, ?_⟩
  rw [hval, show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Concrete interior cap evaluation on `EuclideanSpace ℝ (Fin 3)`: at angular radius `δ = π / 3`,
the normalized uniform measure of the closed spherical cap around `e₀` equals `1 / 4`. -/
theorem uniformSphereMeasure_closedSphericalCap_pi_div_three_euclideanFinThree :
    let a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (Metric.closedSphericalCap (a : EuclideanSpace ℝ (Fin 3)) (Real.cos (Real.pi / 3))) =
      1 / 4 := by
  intro a
  rw [uniformSphereMeasure_closedSphericalCap_cos_finrank_three (by simp)
    (norm_eq_of_mem_sphere a) ⟨by positivity, by linarith [Real.pi_pos]⟩]
  have hsin : Real.sin ((Real.pi / 3) / 2) ^ 2 = 1 / 4 := by
    rw [show (Real.pi / 3) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
    norm_num
  rw [hsin, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- Concrete interior cap evaluation on `EuclideanSpace ℝ (Fin 2)`: at angular radius `δ = π / 3`,
the normalized uniform measure of the closed spherical cap around `e₀` equals `1 / 3`. -/
theorem uniformSphereMeasure_closedSphericalCap_pi_div_three_euclideanFinTwo :
    let a : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
        (Metric.closedSphericalCap (a : EuclideanSpace ℝ (Fin 2)) (Real.cos (Real.pi / 3))) =
      1 / 3 := by
  intro a
  rw [uniformSphereMeasure_closedSphericalCap_finrank_two (by simp)
    (norm_eq_of_mem_sphere a) ⟨by positivity, by linarith [Real.pi_pos]⟩]
  have hdiv : (Real.pi / 3) / Real.pi = 1 / 3 := by field_simp [Real.pi_pos.ne']
  rw [hdiv, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- Dimension-`1` sharpness witness on `ℝ`: in `Module.finrank ℝ ℝ = 1`, the open and closed
spherical caps around `1 : ℝ` at `δ = 0` (`t = 1`) have distinct uniform measures (`0 ≠ 1 / 2`),
showing that `2 ≤ Module.finrank ℝ E` is sharp for equality of open and closed cap measures. -/
theorem uniformSphereMeasure_openSphericalCap_ne_closedSphericalCap_real :
    uniformSphereMeasure ℝ (Metric.openSphericalCap (1 : ℝ) (Real.cos 0)) ≠
      uniformSphereMeasure ℝ (Metric.closedSphericalCap (1 : ℝ) (Real.cos 0)) := by
  let e : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
  have hopen : Metric.openSphericalCap (1 : ℝ) (Real.cos 0) = ∅ := by
    rw [Real.cos_zero]
    exact Metric.openSphericalCap_eq_empty_of_one_le e le_rfl
  have hclosed : Metric.closedSphericalCap (1 : ℝ) (Real.cos 0) = {e} := by
    rw [Real.cos_zero]
    exact Metric.closedSphericalCap_one e
  rw [hopen, hclosed, measure_empty,
    uniformSphereMeasure_singleton_of_finrank_eq_one (by simp) e]
  intro h
  have hreal := congrArg ENNReal.toReal h
  norm_num at hreal

end BoundaryAndWitnesses

end MeasureTheory
