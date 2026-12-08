module

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.LinearIsometry
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Intrinsic Spherical Distance and Great Subspheres

Intrinsic geodesic (arc-length) distance `PaperLib.Geometry.Sphere.sphericalDist` on
origin-centered spheres `Metric.sphere (0 : E) R` in a real inner product space `E`, great
`k`-subspheres cut out by `(k + 1)`-dimensional linear subspaces, linear-span recovery, the
unrestricted bijection between great `k`-subspheres and `(k + 1)`-dimensional subspaces, intrinsic
and ambient isometric identifications of great `k`-subspheres with model `k`-spheres
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) R`, total geodesicity under parametrized great
circles, and concrete positive and negative witnesses on Euclidean spaces.

## Main declarations

* `PaperLib.Geometry.Sphere.sphericalDist`: intrinsic geodesic distance
  `R * InnerProductGeometry.angle (p : E) (q : E)` on `Metric.sphere (0 : E) R`, with
  `PaperLib.Geometry.Sphere.sphericalDist_def`, `PaperLib.Geometry.Sphere.sphericalDist_apply`,
  `PaperLib.Geometry.Sphere.sphericalDist_comm`, `PaperLib.Geometry.Sphere.sphericalDist_nonneg`,
  `PaperLib.Geometry.Sphere.sphericalDist_le_mul_pi`,
  `PaperLib.Geometry.Sphere.sphericalDist_self`,
  `PaperLib.Geometry.Sphere.sphericalDist_eq_zero_iff`,
  `PaperLib.Geometry.Sphere.sphericalDist_triangle`,
  `PaperLib.Geometry.Sphere.sphericalDist_sphereEquiv`,
  `PaperLib.Geometry.Sphere.sphericalDist_div_eq_angle`, and
  `PaperLib.Geometry.Sphere.sphericalDist_unitSphereRadial`.
* `Metric.IsGreatSubsphere`: predicate expressing that a subset `S : Set (Metric.sphere (0 : E) R)`
  is cut out by a `(k + 1)`-dimensional linear subspace `W : Submodule ℝ E`, with
  `Metric.isGreatSubsphere_def`, `Metric.isGreatSubsphere_iff`, and
  `Metric.isGreatSubsphere_image_sphereEquiv`.
* `Metric.span_coe_sphere_inter_submodule`: linear span recovery
  `Submodule.span ℝ ((↑) '' {p : sphere (0 : E) R | (p : E) ∈ W}) = W` for `0 < R`.
* `Metric.sphere_inter_submodule_inj`: injectivity of `W ↦ {p : sphere (0 : E) R | (p : E) ∈ W}`
  for `0 < R`.
* `Metric.greatSubsphereSubspaceEquiv`: canonical unrestricted bijection
  `{S : Set (sphere (0 : E) R) // IsGreatSubsphere R k S}` ≃
  `{W : Submodule ℝ E // finrank ℝ W = k + 1}` for `0 < R`.
* `Metric.greatSubsphereLinearIsometryEquiv`, `Metric.greatSubsphereEquivSphere`,
  `Metric.greatSubsphereIsometryEquivSphere`: linear isometric identification of a `(k + 1)`-plane
  `W` with `EuclideanSpace ℝ (Fin (k + 1))` and the induced equivalence and isometry equivalence
  `{p : sphere (0 : E) R // (p : E) ∈ W} ≃ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) R`
  preserving both ambient chordal distance `dist` and intrinsic geodesic distance `sphericalDist R`.
* `Metric.cos_smul_add_sin_smul_mem_sphere_and_submodule`,
  `Metric.greatCircle_mem_submodule`: total geodesicity of subspace sphere sections under
  parametrized great circles, connecting to `TauCeti.greatCircle` at radius `R = 1`.
* `Metric.isGreatSubsphere_euclideanCoordSubspace`,
  `Metric.not_isGreatSubsphere_smallCircle_euclideanFinThree`,
  `Metric.exists_isGreatSubsphere_and_not_isGreatSubsphere_euclideanFinThree`: concrete positive
  witness on `EuclideanSpace ℝ (Fin (n + 1))` for `k ≤ n`, `0 < R`, and negative small-circle
  witness on `EuclideanSpace ℝ (Fin 3)` at `R = 1`, `k = 1`.
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.Geometry.Sphere

open Metric

/-! ### Intrinsic Geodesic Distance on `Metric.sphere (0 : E) R` -/

section SphericalDist

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Intrinsic geodesic (arc-length) distance on `sphere (0 : E) R`, defined as
`R * InnerProductGeometry.angle (p : E) (q : E)`. -/
noncomputable def sphericalDist (R : ℝ) (p q : sphere (0 : E) R) : ℝ :=
  R * InnerProductGeometry.angle (p : E) (q : E)

/-- Definitional unfolding of `PaperLib.Geometry.Sphere.sphericalDist`. -/
theorem sphericalDist_def (R : ℝ) (p q : sphere (0 : E) R) :
    sphericalDist R p q = R * InnerProductGeometry.angle (p : E) (q : E) :=
  (rfl)

/-- Evaluation formula for `PaperLib.Geometry.Sphere.sphericalDist`. -/
@[simp, grind =]
theorem sphericalDist_apply (R : ℝ) (p q : sphere (0 : E) R) :
    sphericalDist R p q = R * InnerProductGeometry.angle (p : E) (q : E) :=
  (rfl)

/-- Symmetry of intrinsic spherical distance. -/
theorem sphericalDist_comm (R : ℝ) (p q : sphere (0 : E) R) :
    sphericalDist R p q = sphericalDist R q p := by
  simp only [sphericalDist_apply, InnerProductGeometry.angle_comm]

/-- Intrinsic spherical distance is nonnegative for nonnegative radius `0 ≤ R`. -/
theorem sphericalDist_nonneg {R : ℝ} (hR : 0 ≤ R) (p q : sphere (0 : E) R) :
    0 ≤ sphericalDist R p q :=
  mul_nonneg hR (InnerProductGeometry.angle_nonneg (p : E) (q : E))

/-- Intrinsic spherical distance is bounded above by `R * π` for `0 ≤ R`. -/
theorem sphericalDist_le_mul_pi {R : ℝ} (hR : 0 ≤ R) (p q : sphere (0 : E) R) :
    sphericalDist R p q ≤ R * Real.pi :=
  mul_le_mul_of_nonneg_left (InnerProductGeometry.angle_le_pi (p : E) (q : E)) hR

/-- Intrinsic spherical distance from a point to itself vanishes for `0 ≤ R`. -/
theorem sphericalDist_self {R : ℝ} (hR : 0 ≤ R) (p : sphere (0 : E) R) :
    sphericalDist R p p = 0 := by
  rcases hR.eq_or_lt with rfl | hpos
  · simp
  · have hp : (p : E) ≠ 0 := by
      intro h0
      have hnorm : ‖(p : E)‖ = R := mem_sphere_zero_iff_norm.1 p.2
      rw [h0, norm_zero] at hnorm
      exact hpos.ne hnorm
    simp [InnerProductGeometry.angle_self hp]

/-- On a sphere of positive radius `R > 0`, the intrinsic spherical distance between `p` and `q`
is zero if and only if `p = q`. -/
theorem sphericalDist_eq_zero_iff {R : ℝ} (hR : 0 < R) (p q : sphere (0 : E) R) :
    sphericalDist R p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sphericalDist_self hR.le p⟩
  rw [sphericalDist_apply, mul_eq_zero] at h
  have hang : InnerProductGeometry.angle (p : E) (q : E) = 0 :=
    h.resolve_left hR.ne'
  obtain ⟨_, r, hr, hq⟩ := InnerProductGeometry.angle_eq_zero_iff.1 hang
  have hp_norm : ‖(p : E)‖ = R := mem_sphere_zero_iff_norm.1 p.2
  have hq_norm : ‖(q : E)‖ = R := mem_sphere_zero_iff_norm.1 q.2
  have hr_eq : r = 1 := by
    rw [hq, norm_smul, Real.norm_of_nonneg hr.le, hp_norm] at hq_norm
    exact mul_right_cancel₀ hR.ne' (hq_norm.trans (one_mul R).symm)
  apply Subtype.ext
  rw [hq, hr_eq, one_smul]

/-- Intrinsic spherical distance satisfies the triangle inequality for `0 ≤ R`. -/
theorem sphericalDist_triangle {R : ℝ} (hR : 0 ≤ R) (p q r : sphere (0 : E) R) :
    sphericalDist R p r ≤ sphericalDist R p q + sphericalDist R q r := by
  simp only [sphericalDist_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (InnerProductGeometry.angle_le_angle_add_angle (p : E) (q : E) (r : E)) hR

/-- Intrinsic spherical distance is invariant under linear isometry restrictions
`LinearIsometry.sphereMap`. -/
theorem sphericalDist_sphereMap (f : E →ₗᵢ[ℝ] F) (R : ℝ) (p q : sphere (0 : E) R) :
    sphericalDist R (f.sphereMap R p) (f.sphereMap R q) = sphericalDist R p q := by
  simp [sphericalDist_apply, LinearIsometry.angle_map]

/-- Intrinsic spherical distance is invariant under linear isometry equivalences
`LinearIsometryEquiv.sphereEquiv`. -/
theorem sphericalDist_sphereEquiv (e : E ≃ₗᵢ[ℝ] F) (R : ℝ) (p q : sphere (0 : E) R) :
    sphericalDist R (e.sphereEquiv R p) (e.sphereEquiv R q) = sphericalDist R p q := by
  rw [sphericalDist_apply, sphericalDist_apply, LinearIsometryEquiv.coe_sphereEquiv_apply,
    LinearIsometryEquiv.coe_sphereEquiv_apply]
  congr 1
  exact e.toLinearIsometry.angle_map (p : E) (q : E)

/-- Dividing intrinsic spherical distance by a positive radius `R > 0` recovers the central angle
`InnerProductGeometry.angle (p : E) (q : E)`. -/
theorem sphericalDist_div_eq_angle {R : ℝ} (hR : 0 < R) (p q : sphere (0 : E) R) :
    sphericalDist R p q / R = InnerProductGeometry.angle (p : E) (q : E) := by
  rw [sphericalDist_apply, mul_div_cancel_left₀ _ hR.ne']

/-- Radial rescaling `Homeomorph.unitSphereRadial` scales intrinsic spherical distance by `R`. -/
theorem sphericalDist_unitSphereRadial {R : ℝ} (hR : 0 < R) (u v : sphere (0 : E) 1) :
    sphericalDist R (Homeomorph.unitSphereRadial E hR u) (Homeomorph.unitSphereRadial E hR v) =
      R * sphericalDist 1 u v := by
  simp [sphericalDist_apply, InnerProductGeometry.angle_smul_smul hR.ne']

/-- On the unit sphere (`R = 1`), `sphericalDist 1 p q` coincides with
`InnerProductGeometry.angle (p : E) (q : E)`. -/
theorem sphericalDist_one (p q : sphere (0 : E) 1) :
    sphericalDist 1 p q = InnerProductGeometry.angle (p : E) (q : E) := by
  simp [sphericalDist_apply]

end SphericalDist

end PaperLib.Geometry.Sphere

namespace Metric

open PaperLib.Geometry.Sphere

/-! ### Great `k`-Subspheres and Unrestricted `(k + 1)`-Subspace Bijection -/

section GreatSubsphere

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A subset `S` of `sphere (0 : E) R` is a great `k`-subsphere if it is the intersection of
`sphere (0 : E) R` with a `(k + 1)`-dimensional real linear subspace `W : Submodule ℝ E`. -/
def IsGreatSubsphere (R : ℝ) (k : ℕ) (S : Set (sphere (0 : E) R)) : Prop :=
  ∃ W : Submodule ℝ E, Module.finrank ℝ W = k + 1 ∧ S = {p : sphere (0 : E) R | (p : E) ∈ W}

/-- Definitional unfolding of `Metric.IsGreatSubsphere`. -/
theorem isGreatSubsphere_def (R : ℝ) (k : ℕ) (S : Set (sphere (0 : E) R)) :
    IsGreatSubsphere R k S ↔
      ∃ W : Submodule ℝ E, Module.finrank ℝ W = k + 1 ∧ S = {p : sphere (0 : E) R | (p : E) ∈ W} :=
  Iff.rfl

/-- Characterization of `Metric.IsGreatSubsphere`. -/
@[simp, grind =]
theorem isGreatSubsphere_iff {R : ℝ} {k : ℕ} {S : Set (sphere (0 : E) R)} :
    IsGreatSubsphere R k S ↔
      ∃ W : Submodule ℝ E, Module.finrank ℝ W = k + 1 ∧ S = {p : sphere (0 : E) R | (p : E) ∈ W} :=
  Iff.rfl

/-- Any `(k + 1)`-dimensional subspace `W : Submodule ℝ E` cuts out a great `k`-subsphere on
`sphere (0 : E) R`. -/
theorem isGreatSubsphere_of_finrank_eq (R : ℝ) {k : ℕ} {W : Submodule ℝ E}
    (hW : Module.finrank ℝ W = k + 1) :
    IsGreatSubsphere R k {p : sphere (0 : E) R | (p : E) ∈ W} :=
  ⟨W, hW, rfl⟩

/-- Linear span recovery: for `0 < R` and any subspace `W : Submodule ℝ E`, the linear span of
the ambient vectors in `{p : sphere (0 : E) R | (p : E) ∈ W}` recovers `W`. -/
theorem span_coe_sphere_inter_submodule {R : ℝ} (hR : 0 < R) (W : Submodule ℝ E) :
    Submodule.span ℝ ((Subtype.val : sphere (0 : E) R → E) ''
      {p : sphere (0 : E) R | (p : E) ∈ W}) = W := by
  refine le_antisymm ?_ fun w hw ↦ ?_
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  · by_cases hw0 : w = 0
    · subst hw0
      exact Submodule.zero_mem _
    · have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have hq_norm : (R / ‖w‖) • w ∈ sphere (0 : E) R := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (div_pos hR hnw).le,
          div_mul_cancel₀ _ hnw.ne']
      let q : sphere (0 : E) R := ⟨(R / ‖w‖) • w, hq_norm⟩
      have hq_mem : q ∈ {p : sphere (0 : E) R | (p : E) ∈ W} := W.smul_mem _ hw
      have hq_span : (q : E) ∈ Submodule.span ℝ ((Subtype.val : sphere (0 : E) R → E) ''
          {p : sphere (0 : E) R | (p : E) ∈ W}) :=
        Submodule.subset_span ⟨q, hq_mem, rfl⟩
      have hsmul := Submodule.smul_mem _ (‖w‖ / R) hq_span
      have hrew : (‖w‖ / R) • (q : E) = w := by
        change (‖w‖ / R) • ((R / ‖w‖) • w) = w
        rw [smul_smul, div_mul_div_cancel₀ hR.ne', div_self hnw.ne', one_smul]
      rwa [hrew] at hsmul

/-- For `0 < R`, two subspaces of `E` cut out the same subset of `sphere (0 : E) R` if and only
if they are equal. -/
theorem sphere_inter_submodule_inj {R : ℝ} (hR : 0 < R) {W₁ W₂ : Submodule ℝ E} :
    {p : sphere (0 : E) R | (p : E) ∈ W₁} = {p : sphere (0 : E) R | (p : E) ∈ W₂} ↔ W₁ = W₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← span_coe_sphere_inter_submodule hR W₁, ← span_coe_sphere_inter_submodule hR W₂, h]

/-- For `0 < R`, the linear span of the ambient image of a great `k`-subsphere has dimension
`k + 1`. -/
theorem finrank_span_coe_of_isGreatSubsphere {R : ℝ} (hR : 0 < R) {k : ℕ}
    {S : Set (sphere (0 : E) R)} (hS : IsGreatSubsphere R k S) :
    Module.finrank ℝ (Submodule.span ℝ ((Subtype.val : sphere (0 : E) R → E) '' S)) = k + 1 := by
  obtain ⟨W, hW, rfl⟩ := hS
  rwa [span_coe_sphere_inter_submodule hR W]

/-- For `0 < R`, every great `k`-subsphere is recovered by intersecting `sphere (0 : E) R` with
the linear span of its ambient image. -/
theorem sphere_inter_span_coe_of_isGreatSubsphere {R : ℝ} (hR : 0 < R) {k : ℕ}
    {S : Set (sphere (0 : E) R)} (hS : IsGreatSubsphere R k S) :
    {p : sphere (0 : E) R | (p : E) ∈
      Submodule.span ℝ ((Subtype.val : sphere (0 : E) R → E) '' S)} = S := by
  obtain ⟨W, _, rfl⟩ := hS
  rw [span_coe_sphere_inter_submodule hR W]

/-- For `0 < R` and any `k : ℕ`, linear span and sphere intersection give a canonical unrestricted
bijection between great `k`-subspheres of `sphere (0 : E) R` and all `(k + 1)`-dimensional linear
subspaces of `E`. -/
def greatSubsphereSubspaceEquiv {R : ℝ} (hR : 0 < R) (k : ℕ) :
    {S : Set (sphere (0 : E) R) // IsGreatSubsphere R k S} ≃
      {W : Submodule ℝ E // Module.finrank ℝ W = k + 1} where
  toFun S := ⟨Submodule.span ℝ ((Subtype.val : sphere (0 : E) R → E) '' S.1),
    finrank_span_coe_of_isGreatSubsphere hR S.2⟩
  invFun W := ⟨{p : sphere (0 : E) R | (p : E) ∈ W.1},
    isGreatSubsphere_of_finrank_eq R W.2⟩
  left_inv S := Subtype.ext (sphere_inter_span_coe_of_isGreatSubsphere hR S.2)
  right_inv W := Subtype.ext (span_coe_sphere_inter_submodule hR W.1)

/-- Definitional characterization of `Metric.greatSubsphereSubspaceEquiv`. -/
theorem greatSubsphereSubspaceEquiv_def {R : ℝ} (hR : 0 < R) (k : ℕ) :
    greatSubsphereSubspaceEquiv (E := E) hR k =
      { toFun := fun S ↦ ⟨Submodule.span ℝ ((Subtype.val : sphere (0 : E) R → E) '' S.1),
          finrank_span_coe_of_isGreatSubsphere hR S.2⟩
        invFun := fun W ↦ ⟨{p : sphere (0 : E) R | (p : E) ∈ W.1},
          isGreatSubsphere_of_finrank_eq R W.2⟩
        left_inv := fun S ↦ Subtype.ext (sphere_inter_span_coe_of_isGreatSubsphere hR S.2)
        right_inv := fun W ↦ Subtype.ext (span_coe_sphere_inter_submodule hR W.1) } :=
  (rfl)

/-- Forward evaluation of `Metric.greatSubsphereSubspaceEquiv` takes the linear span of the ambient
image. -/
@[simp, grind =]
theorem coe_greatSubsphereSubspaceEquiv_apply {R : ℝ} (hR : 0 < R) (k : ℕ)
    (S : {S : Set (sphere (0 : E) R) // IsGreatSubsphere R k S}) :
    (greatSubsphereSubspaceEquiv hR k S : Submodule ℝ E) =
      Submodule.span ℝ ((Subtype.val : sphere (0 : E) R → E) '' S.1) :=
  (rfl)

/-- Inverse evaluation of `Metric.greatSubsphereSubspaceEquiv` intersects the subspace with
`sphere (0 : E) R`. -/
@[simp, grind =]
theorem coe_greatSubsphereSubspaceEquiv_symm_apply {R : ℝ} (hR : 0 < R) (k : ℕ)
    (W : {W : Submodule ℝ E // Module.finrank ℝ W = k + 1}) :
    ((greatSubsphereSubspaceEquiv hR k).symm W : Set (sphere (0 : E) R)) =
      {p : sphere (0 : E) R | (p : E) ∈ W.1} :=
  (rfl)

/-- Linear isometry equivalences preserve the property of being a great `k`-subsphere. -/
theorem isGreatSubsphere_image_sphereEquiv (e : E ≃ₗᵢ[ℝ] F) (R : ℝ) (k : ℕ)
    {S : Set (sphere (0 : E) R)} :
    IsGreatSubsphere R k (e.sphereEquiv R '' S) ↔ IsGreatSubsphere R k S := by
  constructor
  · rintro ⟨W, hW, hS⟩
    refine ⟨W.comap e.toLinearMap, ?_, ?_⟩
    · have heq : (W.comap e.toLinearMap) ≃ₗ[ℝ] W :=
        e.toLinearEquiv.submoduleMap (W.comap e.toLinearMap) |>.trans
          (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_self (by
            rw [LinearMap.range_eq_top.2 e.surjective]; exact le_top)))
      rw [heq.finrank_eq, hW]
    · ext p
      have hmem : p ∈ S ↔ e.sphereEquiv R p ∈ e.sphereEquiv R '' S :=
        (e.sphereEquiv R).injective.mem_set_image.symm
      rw [hmem, hS]
      simp
  · rintro ⟨W, hW, rfl⟩
    refine ⟨W.map e.toLinearMap, ?_, ?_⟩
    · rw [(e.toLinearEquiv.submoduleMap W).symm.finrank_eq, hW]
    · ext q
      simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p : E), hp, LinearIsometryEquiv.coe_sphereEquiv_apply e R p |>.symm⟩
      · rintro ⟨v, hv, hveq⟩
        have hv' : e v = (q : F) := hveq
        refine ⟨⟨v, ?_⟩, hv, Subtype.ext ?_⟩
        · rw [← e.map_mem_sphere_iff R v, hv']
          exact q.2
        · rw [LinearIsometryEquiv.coe_sphereEquiv_apply]
          exact hv'

end GreatSubsphere

/-! ### Intrinsic Geodesic Isometry to `Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) R` -/

section GreatSubsphereIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any `(k + 1)`-dimensional subspace `W : Submodule ℝ E` is linearly isometric to
`EuclideanSpace ℝ (Fin (k + 1))`, constructed via `stdOrthonormalBasis ℝ W`. -/
noncomputable def greatSubsphereLinearIsometryEquiv {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k + 1) :
    W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_eq_succ hW
  ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr

/-- Definitional formula for `Metric.greatSubsphereLinearIsometryEquiv`. -/
theorem greatSubsphereLinearIsometryEquiv_def {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k + 1) :
    greatSubsphereLinearIsometryEquiv W hW =
      (have : FiniteDimensional ℝ W := Module.finite_of_finrank_eq_succ hW
      ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr) :=
  (rfl)

/-- Explicit equivalence between `{p : sphere (0 : E) R // (p : E) ∈ W}` and the model `k`-sphere
`sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) R` for any `(k + 1)`-dimensional subspace `W` and
radius `R`. -/
noncomputable def greatSubsphereEquivSphere (R : ℝ) {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k + 1) :
    {p : sphere (0 : E) R // (p : E) ∈ W} ≃ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) R where
  toFun p :=
    ⟨greatSubsphereLinearIsometryEquiv W hW ⟨(p.1 : E), p.2⟩, by
      rw [mem_sphere_zero_iff_norm, (greatSubsphereLinearIsometryEquiv W hW).norm_map]
      exact mem_sphere_zero_iff_norm.1 p.1.2⟩
  invFun y :=
    ⟨⟨((greatSubsphereLinearIsometryEquiv W hW).symm y.1 : E), by
      rw [mem_sphere_zero_iff_norm]
      calc
        ‖((greatSubsphereLinearIsometryEquiv W hW).symm y.1 : E)‖
            = ‖(greatSubsphereLinearIsometryEquiv W hW).symm y.1‖ := rfl
        _ = ‖(y : EuclideanSpace ℝ (Fin (k + 1)))‖ :=
            (greatSubsphereLinearIsometryEquiv W hW).symm.norm_map y.1
        _ = R := mem_sphere_zero_iff_norm.1 y.2⟩,
      ((greatSubsphereLinearIsometryEquiv W hW).symm y.1).2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    change (((greatSubsphereLinearIsometryEquiv W hW).symm
      (greatSubsphereLinearIsometryEquiv W hW ⟨(p.1 : E), p.2⟩) : W) : E) = (p.1 : E)
    simp
  right_inv y := by
    apply Subtype.ext
    change greatSubsphereLinearIsometryEquiv W hW
      ⟨(((greatSubsphereLinearIsometryEquiv W hW).symm y.1 : W) : E),
        ((greatSubsphereLinearIsometryEquiv W hW).symm y.1).2⟩ = y.1
    simp

/-- Ambient Euclidean coordinates of `Metric.greatSubsphereEquivSphere R W hW p`. -/
@[simp, grind =]
theorem coe_greatSubsphereEquivSphere_apply (R : ℝ) {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k + 1) (p : {p : sphere (0 : E) R // (p : E) ∈ W}) :
    (greatSubsphereEquivSphere R W hW p : EuclideanSpace ℝ (Fin (k + 1))) =
      greatSubsphereLinearIsometryEquiv W hW ⟨(p.1 : E), p.2⟩ :=
  (rfl)

/-- Ambient coordinates in `E` of `(Metric.greatSubsphereEquivSphere R W hW).symm y`. -/
@[simp, grind =]
theorem coe_greatSubsphereEquivSphere_symm_apply (R : ℝ) {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k + 1) (y : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) R) :
    (((greatSubsphereEquivSphere R W hW).symm y).1 : E) =
      ((greatSubsphereLinearIsometryEquiv W hW).symm y.1 : E) :=
  (rfl)

/-- `Metric.greatSubsphereEquivSphere` preserves ambient chordal distance `dist`. -/
theorem dist_greatSubsphereEquivSphere (R : ℝ) {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k + 1) (p q : {p : sphere (0 : E) R // (p : E) ∈ W}) :
    dist (greatSubsphereEquivSphere R W hW p) (greatSubsphereEquivSphere R W hW q) =
      dist p q := by
  rw [Subtype.dist_eq, coe_greatSubsphereEquivSphere_apply, coe_greatSubsphereEquivSphere_apply,
    (greatSubsphereLinearIsometryEquiv W hW).dist_map]
  rfl

/-- `Metric.greatSubsphereEquivSphere` is an `Isometry` for the ambient subspace metric. -/
theorem isometry_greatSubsphereEquivSphere (R : ℝ) {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k + 1) :
    Isometry (greatSubsphereEquivSphere R W hW) :=
  Isometry.of_dist_eq (dist_greatSubsphereEquivSphere R W hW)

/-- Bundled ambient isometric equivalence between `{p : sphere (0 : E) R // (p : E) ∈ W}` and
`sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) R`. -/
noncomputable def greatSubsphereIsometryEquivSphere (R : ℝ) {k : ℕ}
    (W : Submodule ℝ E) (hW : Module.finrank ℝ W = k + 1) :
    {p : sphere (0 : E) R // (p : E) ∈ W} ≃ᵢ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) R :=
  ⟨greatSubsphereEquivSphere R W hW, isometry_greatSubsphereEquivSphere R W hW⟩

/-- Definitional formula for `Metric.greatSubsphereIsometryEquivSphere`. -/
theorem greatSubsphereIsometryEquivSphere_def (R : ℝ) {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k + 1) :
    greatSubsphereIsometryEquivSphere R W hW =
      ⟨greatSubsphereEquivSphere R W hW, isometry_greatSubsphereEquivSphere R W hW⟩ :=
  (rfl)

/-- Forward evaluation of `Metric.greatSubsphereIsometryEquivSphere`. -/
@[simp, grind =]
theorem greatSubsphereIsometryEquivSphere_apply (R : ℝ) {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k + 1) (p : {p : sphere (0 : E) R // (p : E) ∈ W}) :
    greatSubsphereIsometryEquivSphere R W hW p = greatSubsphereEquivSphere R W hW p :=
  (rfl)

/-- Inverse evaluation of `Metric.greatSubsphereIsometryEquivSphere`. -/
@[simp, grind =]
theorem greatSubsphereIsometryEquivSphere_symm_apply (R : ℝ) {k : ℕ}
    (W : Submodule ℝ E) (hW : Module.finrank ℝ W = k + 1)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) R) :
    (greatSubsphereIsometryEquivSphere R W hW).symm y =
      (greatSubsphereEquivSphere R W hW).symm y :=
  (rfl)

/-- `Metric.greatSubsphereEquivSphere` preserves intrinsic geodesic distance `sphericalDist R`. -/
theorem sphericalDist_greatSubsphereEquivSphere (R : ℝ) {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k + 1) (p q : {p : sphere (0 : E) R // (p : E) ∈ W}) :
    sphericalDist R (greatSubsphereEquivSphere R W hW p) (greatSubsphereEquivSphere R W hW q) =
      sphericalDist R p.1 q.1 := by
  rw [sphericalDist_apply, sphericalDist_apply, coe_greatSubsphereEquivSphere_apply,
    coe_greatSubsphereEquivSphere_apply]
  congr 1
  exact ((greatSubsphereLinearIsometryEquiv W hW).toLinearIsometry.angle_map
    ⟨(p.1 : E), p.2⟩ ⟨(q.1 : E), q.2⟩).trans
    (Submodule.angle_coe (⟨(p.1 : E), p.2⟩ : W) (⟨(q.1 : E), q.2⟩ : W)).symm

/-- The inverse of `Metric.greatSubsphereEquivSphere` preserves intrinsic geodesic distance
`sphericalDist R`. -/
theorem sphericalDist_greatSubsphereEquivSphere_symm (R : ℝ) {k : ℕ}
    (W : Submodule ℝ E) (hW : Module.finrank ℝ W = k + 1)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) R) :
    sphericalDist R ((greatSubsphereEquivSphere R W hW).symm x).1
        ((greatSubsphereEquivSphere R W hW).symm y).1 =
      sphericalDist R x y := by
  have h := sphericalDist_greatSubsphereEquivSphere R W hW
    ((greatSubsphereEquivSphere R W hW).symm x) ((greatSubsphereEquivSphere R W hW).symm y)
  simpa using h.symm

end GreatSubsphereIsometry

/-! ### Total Geodesicity under Parametrized Great Circles -/

section TotalGeodesicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For orthogonal vectors `u, v` of norm `R ≥ 0`, the trigonometric combination
`cos θ • u + sin θ • v` has norm `R`. -/
theorem norm_cos_smul_add_sin_smul_of_norm_eq {R : ℝ} (hR : 0 ≤ R) {u v : E}
    (hu : ‖u‖ = R) (hv : ‖v‖ = R) (huv : ⟪u, v⟫ = 0) (θ : ℝ) :
    ‖Real.cos θ • u + Real.sin θ • v‖ = R := by
  have hvu : ⟪v, u⟫ = 0 := by rwa [real_inner_comm]
  have hu2 : ⟪u, u⟫ = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hu]
  have hv2 : ⟪v, v⟫ = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hv]
  have hsq : ‖Real.cos θ • u + Real.sin θ • v‖ ^ 2 = R ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hu2, hv2, huv, hvu]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  nlinarith [norm_nonneg (Real.cos θ • u + Real.sin θ • v)]

/-- Total geodesicity of linear subspace sections on `sphere (0 : E) R`: for `0 < R` and any
orthogonal pair `u, v ∈ W` with `‖u‖ = R`, `‖v‖ = R`, the great circle
`θ ↦ cos θ • u + sin θ • v` lies on `sphere (0 : E) R` and remains inside
`{p : sphere (0 : E) R | (p : E) ∈ W}` for every `θ : ℝ`. -/
theorem cos_smul_add_sin_smul_mem_sphere_and_submodule {R : ℝ} (hR : 0 < R) (W : Submodule ℝ E)
    {u v : E} (huW : u ∈ W) (hvW : v ∈ W) (hu : ‖u‖ = R) (hv : ‖v‖ = R) (huv : ⟪u, v⟫ = 0)
    (θ : ℝ) :
    ∃ hmem : Real.cos θ • u + Real.sin θ • v ∈ sphere (0 : E) R,
      (⟨Real.cos θ • u + Real.sin θ • v, hmem⟩ : sphere (0 : E) R) ∈
        {p : sphere (0 : E) R | (p : E) ∈ W} :=
  ⟨mem_sphere_zero_iff_norm.2 (norm_cos_smul_add_sin_smul_of_norm_eq hR.le hu hv huv θ),
    W.add_mem (W.smul_mem _ huW) (W.smul_mem _ hvW)⟩

/-- Total geodesicity at radius `1` via `TauCeti.greatCircle`: if `p, q : sphere (0 : E) 1` are
orthogonal unit vectors lying in a subspace `W : Submodule ℝ E`, then
`TauCeti.greatCircle p q hpq θ` stays in `{x : sphere (0 : E) 1 | (x : E) ∈ W}` for all `θ : ℝ`. -/
theorem greatCircle_mem_submodule (W : Submodule ℝ E) {p q : sphere (0 : E) 1}
    (hpW : (p : E) ∈ W) (hqW : (q : E) ∈ W) (hpq : ⟪(p : E), (q : E)⟫ = 0) (θ : ℝ) :
    TauCeti.greatCircle p q hpq θ ∈ {x : sphere (0 : E) 1 | (x : E) ∈ W} := by
  change (TauCeti.greatCircle p q hpq θ : E) ∈ W
  rw [TauCeti.coe_greatCircle_apply]
  exact W.add_mem (W.smul_mem _ hpW) (W.smul_mem _ hqW)

/-- Scaling a unit great circle `TauCeti.greatCircle p q hpq θ` radially by `R > 0` via
`Homeomorph.unitSphereRadial` stays in `{x : sphere (0 : E) R | (x : E) ∈ W}` whenever
`(p : E), (q : E) ∈ W`. -/
theorem unitSphereRadial_greatCircle_mem_submodule {R : ℝ} (hR : 0 < R) (W : Submodule ℝ E)
    {p q : sphere (0 : E) 1} (hpW : (p : E) ∈ W) (hqW : (q : E) ∈ W)
    (hpq : ⟪(p : E), (q : E)⟫ = 0) (θ : ℝ) :
    Homeomorph.unitSphereRadial E hR (TauCeti.greatCircle p q hpq θ) ∈
      {x : sphere (0 : E) R | (x : E) ∈ W} := by
  change (Homeomorph.unitSphereRadial E hR (TauCeti.greatCircle p q hpq θ) : E) ∈ W
  rw [Homeomorph.coe_unitSphereRadial_apply]
  exact W.smul_mem R (greatCircle_mem_submodule W hpW hqW hpq θ)

end TotalGeodesicity

/-! ### Non-Vacuity and Negative Witnesses on Euclidean Spaces -/

section Witnesses

/-- The `(k + 1)`-dimensional coordinate subspace of `EuclideanSpace ℝ (Fin (n + 1))` spanned by
the first `k + 1` standard basis vectors (for `k ≤ n`). -/
noncomputable def euclideanCoordSubspace (n k : ℕ) (hk : k ≤ n) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦
    EuclideanSpace.single (Fin.castLE (Nat.succ_le_succ hk) i) (1 : ℝ))

/-- Definitional formula for `Metric.euclideanCoordSubspace`. -/
theorem euclideanCoordSubspace_def (n k : ℕ) (hk : k ≤ n) :
    euclideanCoordSubspace n k hk =
      Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦
        EuclideanSpace.single (Fin.castLE (Nat.succ_le_succ hk) i) (1 : ℝ)) :=
  (rfl)

/-- The coordinate subspace `Metric.euclideanCoordSubspace n k hk` has dimension `k + 1`. -/
theorem finrank_euclideanCoordSubspace (n k : ℕ) (hk : k ≤ n) :
    Module.finrank ℝ (euclideanCoordSubspace n k hk) = k + 1 := by
  have hli : LinearIndependent ℝ (fun i : Fin (k + 1) ↦
      EuclideanSpace.single (Fin.castLE (Nat.succ_le_succ hk) i) (1 : ℝ)) := by
    have horth : Orthonormal ℝ (fun i : Fin (k + 1) ↦
        EuclideanSpace.single (Fin.castLE (Nat.succ_le_succ hk) i) (1 : ℝ)) := by
      refine ⟨fun i ↦ by simp, fun i j hij ↦ ?_⟩
      change ⟪EuclideanSpace.single (Fin.castLE (Nat.succ_le_succ hk) i) (1 : ℝ),
        EuclideanSpace.single (Fin.castLE (Nat.succ_le_succ hk) j) (1 : ℝ)⟫ = 0
      rw [EuclideanSpace.inner_single_left]
      have hne : Fin.castLE (Nat.succ_le_succ hk) i ≠ Fin.castLE (Nat.succ_le_succ hk) j :=
        fun h ↦ hij (Fin.castLE_injective (Nat.succ_le_succ hk) h)
      simp [hne]
    exact horth.linearIndependent
  rw [euclideanCoordSubspace_def, finrank_span_eq_card hli, Fintype.card_fin]

/-- Positive witness: on `EuclideanSpace ℝ (Fin (n + 1))` for `k ≤ n` and `0 < R`, the coordinate
subspace `Metric.euclideanCoordSubspace n k hk` cuts out a nonempty great `k`-subsphere on
`sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R`. -/
theorem isGreatSubsphere_euclideanCoordSubspace {n k : ℕ} (hk : k ≤ n) {R : ℝ} (hR : 0 < R) :
    IsGreatSubsphere R k
      {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R |
        (p : EuclideanSpace ℝ (Fin (n + 1))) ∈ euclideanCoordSubspace n k hk} ∧
    ({p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R |
        (p : EuclideanSpace ℝ (Fin (n + 1))) ∈ euclideanCoordSubspace n k hk}).Nonempty := by
  refine ⟨isGreatSubsphere_of_finrank_eq R (finrank_euclideanCoordSubspace n k hk), ?_⟩
  let e0 : EuclideanSpace ℝ (Fin (n + 1)) :=
    EuclideanSpace.single (Fin.castLE (Nat.succ_le_succ hk) (0 : Fin (k + 1))) (1 : ℝ)
  have he0_mem : e0 ∈ euclideanCoordSubspace n k hk :=
    Submodule.subset_span ⟨0, rfl⟩
  have hRe0_sphere : R • e0 ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR.le]
    simp [e0]
  exact ⟨⟨R • e0, hRe0_sphere⟩, Submodule.smul_mem _ R he0_mem⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 3)` (`R = 1`, `k = 1`): the small circle
`{p : sphere 0 1 | (p : EuclideanSpace ℝ (Fin 3)) 2 = 1 / 2}` is not a great `1`-subsphere,
since any great subsphere is symmetric under antipodal negation. -/
theorem not_isGreatSubsphere_smallCircle_euclideanFinThree :
    ¬ IsGreatSubsphere (1 : ℝ) 1
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (p : EuclideanSpace ℝ (Fin 3)) 2 = 1 / 2} := by
  rintro ⟨W, _, hS⟩
  let v : EuclideanSpace ℝ (Fin 3) :=
    (Real.sqrt 3 / 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (1 / 2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, v, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    nlinarith [norm_nonneg v]
  let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨v, mem_sphere_zero_iff_norm.2 hv_norm⟩
  have hp_mem : p ∈ {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      (q : EuclideanSpace ℝ (Fin 3)) 2 = 1 / 2} := by
    change v 2 = 1 / 2
    simp [v]
  have hpW : (p : EuclideanSpace ℝ (Fin 3)) ∈ W := by
    rw [hS] at hp_mem
    exact hp_mem
  have hneg_mem : (-p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈
      {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (q : EuclideanSpace ℝ (Fin 3)) 2 = 1 / 2} := by
    rw [hS]
    change ((-p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) ∈ W
    simpa using W.neg_mem hpW
  have hval : -(1 / 2 : ℝ) = 1 / 2 := by
    have h2 : ((-p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 2 =
        1 / 2 := hneg_mem
    rw [coe_neg_sphere, PiLp.neg_apply, show (p : EuclideanSpace ℝ (Fin 3)) 2 = 1 / 2 from hp_mem]
      at h2
    exact h2
  norm_num at hval

/-- Combined positive and negative witness on `EuclideanSpace ℝ (Fin 3)` at `R = 1`, `k = 1`:
there exist subsets of `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` that are and are not great
`1`-subspheres. -/
theorem exists_isGreatSubsphere_and_not_isGreatSubsphere_euclideanFinThree :
    ∃ S₁ S₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsGreatSubsphere 1 1 S₁ ∧ ¬ IsGreatSubsphere 1 1 S₂ :=
  ⟨{p | (p : EuclideanSpace ℝ (Fin 3)) ∈ euclideanCoordSubspace 2 1 (by decide)},
    {p | (p : EuclideanSpace ℝ (Fin 3)) 2 = 1 / 2},
    (isGreatSubsphere_euclideanCoordSubspace (n := 2) (k := 1) (by decide) one_pos).1,
    not_isGreatSubsphere_smallCircle_euclideanFinThree⟩

end Witnesses

end Metric
