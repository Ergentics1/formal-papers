module

public import PaperLib.Geometry.Sphere.GreatSubsphere
public import PaperLib.Geometry.Sphere.Slerp

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Projective Spherical Distance and Geodesic Lipschitzness

In a real inner product space `E`, identifying antipodal unit vectors `u` and `-u` on
`Metric.sphere (0 : E) 1` induces the projective spherical pseudo-distance
`Metric.projSphereDist u v = Real.arccos |⟪u, v⟫|`, taking values in `[0, π / 2]` and measuring the
acute angle between the lines spanned by `u` and `v`. On `Metric.sphere (0 : E) 1`,
`Metric.projSphereDist` coincides with `min (sphericalDist 1 u v) (sphericalDist 1 u (-v))`,
vanishes precisely on equal or antipodal pairs, and satisfies the triangle inequality. Comparing arc
length with Euclidean chords yields the acute-hemisphere lower bound `‖u - v‖ ≤ projSphereDist u v`,
the sharp global upper bounds `projSphereDist u v ≤ (π / (2 * √2)) * ‖u - v‖` and
`projSphereDist u v ≤ (π / (2 * √2)) * ‖u + v‖`, and the unit asymptotic ratio
`projSphereDist p.1 p.2 / ‖p.1 - p.2‖ → 1` along the punctured off-antipodal filter at `(u, u)`.
Along spherical linear interpolation `Metric.slerp`, projective distance scales linearly with
parameter distance on acute pairs, powering a local-to-global Lipschitz principle along geodesic
arcs with finitely many exceptional parameters and its global sphere corollary for antipodally even
functions.

## Main declarations

* `Metric.projSphereDist`: projective spherical pseudo-distance `Real.arccos |⟪u, v⟫|`, with
  `Metric.projSphereDist_def`, `Metric.projSphereDist_comm`, `Metric.projSphereDist_neg_left`,
  `Metric.projSphereDist_neg_right`, `Metric.projSphereDist_zero_left`,
  `Metric.projSphereDist_zero_right`, `Metric.projSphereDist_self`,
  `Metric.projSphereDist_coe_self`, `Metric.projSphereDist_nonneg`,
  `Metric.projSphereDist_le_pi_div_two`, `Metric.cos_projSphereDist`,
  `Metric.continuous_projSphereDist`, and `Metric.projSphereDist_linearIsometry`.
* `Metric.projSphereDist_eq_min_sphericalDist`,
  `Metric.projSphereDist_eq_sphericalDist_of_inner_nonneg`,
  `Metric.projSphereDist_eq_sphericalDist_neg_of_inner_nonpos`,
  `Metric.projSphereDist_eq_angle_of_inner_nonneg`, `Metric.projSphereDist_eq_zero_iff`,
  `Metric.projSphereDist_pos_iff`, `Metric.projSphereDist_triangle`,
  `Metric.abs_projSphereDist_sub_le`: antipodal-quotient connection to
  `PaperLib.Geometry.Sphere.sphericalDist`, vanishing/positivity characterizations, and triangle
  inequality on `Metric.sphere (0 : E) 1`.
* `Metric.norm_sub_eq_projSphereDist_mul_sinc_of_inner_nonneg`,
  `Metric.norm_sub_le_projSphereDist_of_inner_nonneg`,
  `Metric.projSphereDist_le_pi_div_two_sqrt_two_mul_norm_sub`,
  `Metric.projSphereDist_le_pi_div_two_sqrt_two_mul_norm_add`: `Real.sinc` chord identity and sharp
  two-sided chordal comparisons on `Metric.sphere (0 : E) 1`.
* `Metric.sphereOffAntipodalPairs`,
  `Metric.nhdsWithin_sphereOffAntipodalPairs_neBot_of_exists_ortho`,
  `Metric.nhdsWithin_sphereOffAntipodalPairs_neBot`, `Metric.tendsto_norm_sub_div_projSphereDist`,
  `Metric.tendsto_projSphereDist_div_norm_sub`: off-diagonal non-antipodal pair locus, punctured
  diagonal filter non-triviality when `2 ≤ Module.finrank ℝ E` (or in infinite dimension via an
  orthogonal unit vector), and unit asymptotic chord-to-geodesic ratios.
* `Metric.inner_slerp`, `Metric.sphericalDist_slerp`, `Metric.projSphereDist_slerp`,
  `Metric.abs_sub_le_mul_projSphereDist_of_slerp_local_bound`,
  `Metric.abs_sub_le_mul_projSphereDist_of_even_of_local_bound`: two-parameter `Metric.slerp`
  arc-length proportionality and local-to-global projective Lipschitz principles.
* `Metric.projSphereDist_euclideanFinTwo_ortho`,
  `Metric.nhdsWithin_sphereOffAntipodalPairs_euclideanFinTwo_neBot`,
  `Metric.abs_sq_sub_le_two_mul_projSphereDist_euclideanFinTwo`,
  `Metric.not_norm_sub_le_projSphereDist_antipodal_euclideanFinTwo`,
  `Metric.not_abs_sub_le_mul_projSphereDist_odd_euclideanFinTwo`,
  `Metric.sphereOffAntipodalPairs_euclideanFinOne_eq_empty`: concrete positive and sharpness
  benchmarks on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)`.
-/

public section

open Filter Set Topology PaperLib.Geometry.Sphere
open scoped RealInnerProductSpace

namespace Metric

/-! ### Projective Spherical Pseudo-Distance -/

section ProjSphereDist

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Projective spherical pseudo-distance `Real.arccos |⟪u, v⟫|` between ambient vectors `u, v : E`.
On the unit sphere `sphere (0 : E) 1`, this measures the acute geodesic angle in `[0, π / 2]`
between the antipodal pairs `{u, -u}` and `{v, -v}`. -/
noncomputable def projSphereDist (u v : E) : ℝ := Real.arccos |⟪u, v⟫|

/-- Definitional unfolding of `Metric.projSphereDist`. -/
theorem projSphereDist_def (u v : E) : projSphereDist u v = Real.arccos |⟪u, v⟫| := (rfl)

/-- Symmetry of `Metric.projSphereDist`. -/
theorem projSphereDist_comm (u v : E) : projSphereDist u v = projSphereDist v u := by
  rw [projSphereDist_def, projSphereDist_def, real_inner_comm]

/-- Left antipodal invariance of `Metric.projSphereDist`. -/
@[simp, grind =]
theorem projSphereDist_neg_left (u v : E) : projSphereDist (-u) v = projSphereDist u v := by
  rw [projSphereDist_def, projSphereDist_def, inner_neg_left, abs_neg]

/-- Right antipodal invariance of `Metric.projSphereDist`. -/
@[simp, grind =]
theorem projSphereDist_neg_right (u v : E) : projSphereDist u (-v) = projSphereDist u v := by
  rw [projSphereDist_def, projSphereDist_def, inner_neg_right, abs_neg]

/-- `projSphereDist 0 v` equals `π / 2`. -/
@[simp, grind =]
theorem projSphereDist_zero_left (v : E) : projSphereDist 0 v = Real.pi / 2 := by
  rw [projSphereDist_def, inner_zero_left, abs_zero, Real.arccos_zero]

/-- `projSphereDist u 0` equals `π / 2`. -/
@[simp, grind =]
theorem projSphereDist_zero_right (u : E) : projSphereDist u 0 = Real.pi / 2 := by
  rw [projSphereDist_def, inner_zero_right, abs_zero, Real.arccos_zero]

/-- For a unit vector `u ∈ sphere (0 : E) 1`, `projSphereDist u u = 0`. -/
theorem projSphereDist_self {u : E} (hu : u ∈ sphere (0 : E) 1) : projSphereDist u u = 0 := by
  rw [projSphereDist_def, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 hu, one_pow,
    abs_one, Real.arccos_one]

/-- Self-distance vanishes on `sphere (0 : E) 1`. -/
@[simp, grind =]
theorem projSphereDist_coe_self (u : sphere (0 : E) 1) : projSphereDist (u : E) (u : E) = 0 :=
  projSphereDist_self u.2

/-- `Metric.projSphereDist` is nonnegative for all `u, v : E`. -/
theorem projSphereDist_nonneg (u v : E) : 0 ≤ projSphereDist u v := Real.arccos_nonneg |⟪u, v⟫|

/-- `Metric.projSphereDist` is bounded above by `π / 2` for all `u, v : E`. -/
theorem projSphereDist_le_pi_div_two (u v : E) : projSphereDist u v ≤ Real.pi / 2 := by
  rw [projSphereDist_def, Real.arccos_le_pi_div_two]; exact abs_nonneg ⟪u, v⟫

/-- For unit vectors `u, v ∈ sphere (0 : E) 1`, `cos (projSphereDist u v) = |⟪u, v⟫|`. -/
theorem cos_projSphereDist {u v : E} (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1) :
    Real.cos (projSphereDist u v) = |⟪u, v⟫| := by
  have habs : |⟪u, v⟫| ≤ 1 := by
    simpa [mem_sphere_zero_iff_norm.1 hu, mem_sphere_zero_iff_norm.1 hv] using
      abs_real_inner_le_norm u v
  exact Real.cos_arccos (by linarith [abs_nonneg ⟪u, v⟫]) habs

/-- Joint continuity of `(u, v) ↦ projSphereDist u v` on `E × E`. -/
theorem continuous_projSphereDist : Continuous (fun p : E × E ↦ projSphereDist p.1 p.2) := by
  change Continuous (fun p : E × E ↦ Real.arccos |⟪p.1, p.2⟫|); fun_prop

/-- Linear isometries preserve `Metric.projSphereDist`. -/
@[simp, grind =]
theorem projSphereDist_linearIsometry (f : E →ₗᵢ[ℝ] F) (u v : E) :
    projSphereDist (f u) (f v) = projSphereDist u v := by
  rw [projSphereDist_def, projSphereDist_def, f.inner_map_map]

/-- When `0 ≤ ⟪u, v⟫`, `projSphereDist u v` reduces to `Real.arccos ⟪u, v⟫`. -/
theorem projSphereDist_of_inner_nonneg {u v : E} (huv : 0 ≤ ⟪u, v⟫) :
    projSphereDist u v = Real.arccos ⟪u, v⟫ := by
  rw [projSphereDist_def, abs_of_nonneg huv]

/-- When `⟪u, v⟫ ≤ 0`, `projSphereDist u v` reduces to `Real.arccos (-⟪u, v⟫)`. -/
theorem projSphereDist_of_inner_nonpos {u v : E} (huv : ⟪u, v⟫ ≤ 0) :
    projSphereDist u v = Real.arccos (-⟪u, v⟫) := by
  rw [projSphereDist_def, abs_of_nonpos huv]

/-- For unit vectors `u, v ∈ sphere (0 : E) 1` with `0 ≤ ⟪u, v⟫`, `projSphereDist u v` agrees with
the unoriented central angle `InnerProductGeometry.angle u v`. -/
theorem projSphereDist_eq_angle_of_inner_nonneg {u v : E} (hu : u ∈ sphere (0 : E) 1)
    (hv : v ∈ sphere (0 : E) 1) (huv : 0 ≤ ⟪u, v⟫) :
    projSphereDist u v = InnerProductGeometry.angle u v := by
  rw [projSphereDist_of_inner_nonneg huv, InnerProductGeometry.angle,
    mem_sphere_zero_iff_norm.1 hu, mem_sphere_zero_iff_norm.1 hv, mul_one, div_one]

/-- For `u, v : sphere (0 : E) 1` with `0 ≤ ⟪(u : E), (v : E)⟫`, `projSphereDist (u : E) (v : E)`
coincides with the intrinsic geodesic distance `sphericalDist 1 u v`. -/
theorem projSphereDist_eq_sphericalDist_of_inner_nonneg {u v : sphere (0 : E) 1}
    (huv : 0 ≤ ⟪(u : E), (v : E)⟫) :
    projSphereDist (u : E) (v : E) = sphericalDist 1 u v := by
  rw [sphericalDist_one, projSphereDist_eq_angle_of_inner_nonneg u.2 v.2 huv]

/-- For `u, v : sphere (0 : E) 1` with `⟪(u : E), (v : E)⟫ ≤ 0`, `projSphereDist (u : E) (v : E)`
coincides with `sphericalDist 1 u (-v)`. -/
theorem projSphereDist_eq_sphericalDist_neg_of_inner_nonpos {u v : sphere (0 : E) 1}
    (huv : ⟪(u : E), (v : E)⟫ ≤ 0) :
    projSphereDist (u : E) (v : E) = sphericalDist 1 u (-v) := by
  have hneg : 0 ≤ ⟪(u : E), ((-v : sphere (0 : E) 1) : E)⟫ := by
    rw [coe_neg_sphere, inner_neg_right]
    linarith
  rw [← projSphereDist_eq_sphericalDist_of_inner_nonneg hneg, coe_neg_sphere,
    projSphereDist_neg_right]

/-- On `sphere (0 : E) 1`, `projSphereDist (u : E) (v : E)` is the minimum of the intrinsic
spherical distances from `u` to `v` and `-v`. -/
theorem projSphereDist_eq_min_sphericalDist (u v : sphere (0 : E) 1) :
    projSphereDist (u : E) (v : E) = min (sphericalDist 1 u v) (sphericalDist 1 u (-v)) := by
  have hsum : sphericalDist 1 u (-v) = Real.pi - sphericalDist 1 u v := by
    rw [sphericalDist_one, sphericalDist_one, InnerProductGeometry.angle,
      InnerProductGeometry.angle, coe_neg_sphere, inner_neg_right, norm_neg,
      norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, mul_one, div_one, div_one, Real.arccos_neg]
  rcases le_total 0 ⟪(u : E), (v : E)⟫ with huv | huv
  · have heq := projSphereDist_eq_sphericalDist_of_inner_nonneg huv
    have hle : sphericalDist 1 u v ≤ Real.pi / 2 := by
      rw [← heq]
      exact projSphereDist_le_pi_div_two (u : E) (v : E)
    rw [heq, min_eq_left (by linarith)]
  · have heq := projSphereDist_eq_sphericalDist_neg_of_inner_nonpos huv
    have hle : sphericalDist 1 u (-v) ≤ Real.pi / 2 := by
      rw [← heq]
      exact projSphereDist_le_pi_div_two (u : E) (v : E)
    rw [heq, min_eq_right (by linarith)]

/-- On `sphere (0 : E) 1`, `projSphereDist u v = 0` if and only if `u = v` or `u = -v`. -/
theorem projSphereDist_eq_zero_iff {u v : E} (hu : u ∈ sphere (0 : E) 1)
    (hv : v ∈ sphere (0 : E) 1) :
    projSphereDist u v = 0 ↔ u = v ∨ u = -v := by
  let u' : sphere (0 : E) 1 := ⟨u, hu⟩
  let v' : sphere (0 : E) 1 := ⟨v, hv⟩
  change projSphereDist (u' : E) (v' : E) = 0 ↔ (u' : E) = (v' : E) ∨ (u' : E) = -(v' : E)
  rw [projSphereDist_eq_min_sphericalDist]
  have h1 := sphericalDist_nonneg zero_le_one u' v'
  have h2 := sphericalDist_nonneg zero_le_one u' (-v')
  have hmin : min (sphericalDist 1 u' v') (sphericalDist 1 u' (-v')) = 0 ↔
      sphericalDist 1 u' v' = 0 ∨ sphericalDist 1 u' (-v') = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases min_choice (sphericalDist 1 u' v') (sphericalDist 1 u' (-v')) with hm | hm
      · exact Or.inl (hm ▸ h)
      · exact Or.inr (hm ▸ h)
    · rcases h with h0 | h0
      · exact le_antisymm (h0 ▸ min_le_left _ _) (le_min h1 h2)
      · exact le_antisymm (h0 ▸ min_le_right _ _) (le_min h1 h2)
  rw [hmin, sphericalDist_eq_zero_iff one_pos, sphericalDist_eq_zero_iff one_pos,
    Subtype.ext_iff, Subtype.ext_iff, coe_neg_sphere]

/-- On `sphere (0 : E) 1`, `0 < projSphereDist u v` if and only if `u ≠ v` and `u ≠ -v`. -/
theorem projSphereDist_pos_iff {u v : E} (hu : u ∈ sphere (0 : E) 1)
    (hv : v ∈ sphere (0 : E) 1) :
    0 < projSphereDist u v ↔ u ≠ v ∧ u ≠ -v := by
  rw [(projSphereDist_nonneg u v).lt_iff_ne', ← not_or, ← projSphereDist_eq_zero_iff hu hv]

/-- Triangle inequality for `Metric.projSphereDist` on `sphere (0 : E) 1`, deduced from
`PaperLib.Geometry.Sphere.sphericalDist_triangle` by choosing acute antipodal representatives. -/
theorem projSphereDist_triangle {u v w : E} (hu : u ∈ sphere (0 : E) 1)
    (hv : v ∈ sphere (0 : E) 1) (hw : w ∈ sphere (0 : E) 1) :
    projSphereDist u w ≤ projSphereDist u v + projSphereDist v w := by
  let u' : sphere (0 : E) 1 := ⟨u, hu⟩
  let v₀ : sphere (0 : E) 1 := ⟨v, hv⟩
  let w₀ : sphere (0 : E) 1 := ⟨w, hw⟩
  obtain ⟨v₁, hv₁_dist, hv₁_proj⟩ : ∃ v₁ : sphere (0 : E) 1,
      projSphereDist u v = sphericalDist 1 u' v₁ ∧
      projSphereDist (v₁ : E) w = projSphereDist v w := by
    rcases le_total 0 ⟪u, v⟫ with h | h
    · exact ⟨v₀, projSphereDist_eq_sphericalDist_of_inner_nonneg (u := u') (v := v₀) h, rfl⟩
    · refine ⟨-v₀, projSphereDist_eq_sphericalDist_neg_of_inner_nonpos (u := u') (v := v₀) h, ?_⟩
      rw [coe_neg_sphere, projSphereDist_neg_left]
  obtain ⟨w₁, hw₁_dist, hw₁_proj⟩ : ∃ w₁ : sphere (0 : E) 1,
      projSphereDist (v₁ : E) w = sphericalDist 1 v₁ w₁ ∧
      projSphereDist u (w₁ : E) = projSphereDist u w := by
    rcases le_total 0 ⟪(v₁ : E), w⟫ with h | h
    · exact ⟨w₀, projSphereDist_eq_sphericalDist_of_inner_nonneg (u := v₁) (v := w₀) h, rfl⟩
    · refine ⟨-w₀, projSphereDist_eq_sphericalDist_neg_of_inner_nonpos (u := v₁) (v := w₀) h, ?_⟩
      rw [coe_neg_sphere, projSphereDist_neg_right]
  calc
    projSphereDist u w = projSphereDist (u' : E) (w₁ : E) := hw₁_proj.symm
    _ = min (sphericalDist 1 u' w₁) (sphericalDist 1 u' (-w₁)) :=
        projSphereDist_eq_min_sphericalDist u' w₁
    _ ≤ sphericalDist 1 u' w₁ := min_le_left _ _
    _ ≤ sphericalDist 1 u' v₁ + sphericalDist 1 v₁ w₁ :=
        sphericalDist_triangle zero_le_one u' v₁ w₁
    _ = projSphereDist u v + projSphereDist v w := by rw [← hv₁_dist, ← hw₁_dist, hv₁_proj]

/-- Reverse triangle inequality for `Metric.projSphereDist` on `sphere (0 : E) 1`. -/
theorem abs_projSphereDist_sub_le {u v w : E} (hu : u ∈ sphere (0 : E) 1)
    (hv : v ∈ sphere (0 : E) 1) (hw : w ∈ sphere (0 : E) 1) :
    |projSphereDist u w - projSphereDist v w| ≤ projSphereDist u v := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [projSphereDist_triangle hu hv hw], ?_⟩
  have h := projSphereDist_triangle hv hu hw
  rw [projSphereDist_comm v u] at h
  linarith

end ProjSphereDist

/-! ### Chordal Comparisons and Diagonal Asymptotic Equivalence -/

section ChordalComparisons

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On `sphere (0 : E) 1` with `0 ≤ ⟪u, v⟫`, the Euclidean chord length satisfies
`‖u - v‖ = projSphereDist u v * Real.sinc (projSphereDist u v / 2)`. -/
theorem norm_sub_eq_projSphereDist_mul_sinc_of_inner_nonneg {u v : E}
    (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1) (huv : 0 ≤ ⟪u, v⟫) :
    ‖u - v‖ = projSphereDist u v * Real.sinc (projSphereDist u v / 2) := by
  set θ := projSphereDist u v
  have hθ0 : 0 ≤ θ / 2 := div_nonneg (projSphereDist_nonneg u v) zero_le_two
  have hθpi : θ / 2 ≤ Real.pi := by
    linarith [projSphereDist_le_pi_div_two u v, Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  have hcos : ⟪u, v⟫ = Real.cos θ := by
    have hc := cos_projSphereDist hu hv
    rwa [abs_of_nonneg huv, eq_comm] at hc
  have h2sin : ‖u - v‖ = 2 * Real.sin (θ / 2) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg two_pos.le hsin_nn), norm_sub_sq_real,
      mem_sphere_zero_iff_norm.1 hu, mem_sphere_zero_iff_norm.1 hv, hcos]
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [h2sin, show θ * Real.sinc (θ / 2) = 2 * ((θ / 2) * Real.sinc (θ / 2)) by ring,
    Real.mul_sinc]

/-- On `sphere (0 : E) 1` with `0 ≤ ⟪u, v⟫`, Euclidean chord length is bounded above by projective
spherical distance: `‖u - v‖ ≤ projSphereDist u v`. -/
theorem norm_sub_le_projSphereDist_of_inner_nonneg {u v : E}
    (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1) (huv : 0 ≤ ⟪u, v⟫) :
    ‖u - v‖ ≤ projSphereDist u v := by
  rw [norm_sub_eq_projSphereDist_mul_sinc_of_inner_nonneg hu hv huv]
  exact mul_le_of_le_one_right (projSphereDist_nonneg u v) (Real.sinc_le_one _)

private lemma mul_sqrt_two_div_pi_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 4) :
    (2 * Real.sqrt 2 / Real.pi) * x ≤ Real.sin x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set t : ℝ := 4 * x / Real.pi
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (by norm_num) hx0) hpi.le
  have ht1 : t ≤ 1 := by
    rw [div_le_one hpi]
    linarith
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, hpi.le⟩)
    (show Real.pi / 4 ∈ Icc 0 Real.pi from ⟨by positivity, by linarith⟩)
    (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
  have hx_eq : (1 - t) • (0 : ℝ) + t • (Real.pi / 4) = x := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]
    field_simp [hpi.ne']
  rw [hx_eq, Real.sin_zero, Real.sin_pi_div_four, smul_eq_mul, smul_eq_mul, mul_zero,
    zero_add] at hconc
  calc
    (2 * Real.sqrt 2 / Real.pi) * x = t * (Real.sqrt 2 / 2) := by
      simp only [t]
      ring
    _ ≤ Real.sin x := hconc

/-- Sharp global chordal upper bound on `sphere (0 : E) 1`:
`projSphereDist u v ≤ (π / (2 * √2)) * ‖u - v‖` for all unit vectors `u, v`. -/
theorem projSphereDist_le_pi_div_two_sqrt_two_mul_norm_sub {u v : E}
    (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1) :
    projSphereDist u v ≤ (Real.pi / (2 * Real.sqrt 2)) * ‖u - v‖ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  rcases le_total 0 ⟪u, v⟫ with huv | huv
  · set θ := projSphereDist u v
    have hθ0 : 0 ≤ θ / 2 := div_nonneg (projSphereDist_nonneg u v) zero_le_two
    have hθ4 : θ / 2 ≤ Real.pi / 4 := by
      linarith [projSphereDist_le_pi_div_two u v]
    have hsec := mul_sqrt_two_div_pi_le_sin hθ0 hθ4
    have hnorm : ‖u - v‖ = 2 * Real.sin (θ / 2) := by
      rw [norm_sub_eq_projSphereDist_mul_sinc_of_inner_nonneg hu hv huv,
        show θ * Real.sinc (θ / 2) = 2 * ((θ / 2) * Real.sinc (θ / 2)) by ring, Real.mul_sinc]
    rw [hnorm]
    have hmul : (Real.pi / (2 * Real.sqrt 2)) * (2 * ((2 * Real.sqrt 2 / Real.pi) * (θ / 2))) ≤
        (Real.pi / (2 * Real.sqrt 2)) * (2 * Real.sin (θ / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsec zero_le_two) (by positivity)
    have hsimpl : (Real.pi / (2 * Real.sqrt 2)) *
        (2 * ((2 * Real.sqrt 2 / Real.pi) * (θ / 2))) = θ := by
      field_simp [hpi.ne', hsqrt.ne']
    linarith
  · have hnorm_sq : 2 ≤ ‖u - v‖ ^ 2 := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 hu, mem_sphere_zero_iff_norm.1 hv]
      linarith
    have hnorm_ge : Real.sqrt 2 ≤ ‖u - v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (u - v))]
      exact Real.sqrt_le_sqrt hnorm_sq
    calc
      projSphereDist u v ≤ Real.pi / 2 := projSphereDist_le_pi_div_two u v
      _ = (Real.pi / (2 * Real.sqrt 2)) * Real.sqrt 2 := by field_simp [hsqrt.ne']
      _ ≤ (Real.pi / (2 * Real.sqrt 2)) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_left hnorm_ge (by positivity)

/-- Sharp antipodal-chord upper bound on `sphere (0 : E) 1`:
`projSphereDist u v ≤ (π / (2 * √2)) * ‖u + v‖` for all unit vectors `u, v`. -/
theorem projSphereDist_le_pi_div_two_sqrt_two_mul_norm_add {u v : E}
    (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1) :
    projSphereDist u v ≤ (Real.pi / (2 * Real.sqrt 2)) * ‖u + v‖ := by
  have hneg : -v ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.1 hv
  simpa [sub_neg_eq_add] using projSphereDist_le_pi_div_two_sqrt_two_mul_norm_sub hu hneg

end ChordalComparisons

section OffAntipodalPairs

/-- Off-diagonal, off-antipodal pairs of unit vectors in a normed group `E`. -/
def sphereOffAntipodalPairs (E : Type*) [NormedAddCommGroup E] : Set (E × E) :=
  {p | p.1 ∈ sphere (0 : E) 1 ∧ p.2 ∈ sphere (0 : E) 1 ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2}

/-- Definitional unfolding of `Metric.sphereOffAntipodalPairs`. -/
theorem sphereOffAntipodalPairs_def (E : Type*) [NormedAddCommGroup E] :
    sphereOffAntipodalPairs E =
      {p | p.1 ∈ sphere (0 : E) 1 ∧ p.2 ∈ sphere (0 : E) 1 ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2} :=
  (rfl)

/-- Membership characterization for `Metric.sphereOffAntipodalPairs`. -/
@[simp, grind =]
theorem mem_sphereOffAntipodalPairs {E : Type*} [NormedAddCommGroup E] {p : E × E} :
    p ∈ sphereOffAntipodalPairs E ↔
      p.1 ∈ sphere (0 : E) 1 ∧ p.2 ∈ sphere (0 : E) 1 ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2 :=
  Iff.rfl

end OffAntipodalPairs

section DiagonalAsymptotic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Whenever `u ∈ sphere (0 : E) 1` admits a unit vector `w` orthogonal to `u` (valid in both
finite dimension `≥ 2` and infinite dimension), the punctured filter
`nhdsWithin (u, u) (sphereOffAntipodalPairs E)` is non-trivial. -/
theorem nhdsWithin_sphereOffAntipodalPairs_neBot_of_exists_ortho {u : E}
    (hu : u ∈ sphere (0 : E) 1) (hw : ∃ w : E, ‖w‖ = 1 ∧ ⟪u, w⟫ = 0) :
    (nhdsWithin (u, u) (sphereOffAntipodalPairs E)).NeBot := by
  obtain ⟨w, hw_norm, huw⟩ := hw
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  let γ : ℝ → E × E := fun t ↦ (u, Real.cos t • u + Real.sin t • w)
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = (u, u) := by simp [γ]
  have hmem_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ sphereOffAntipodalPairs E := by
    intro t ht
    have hvt_norm : ‖Real.cos t • u + Real.sin t • w‖ = 1 :=
      norm_cos_smul_add_sin_smul_of_norm_eq zero_le_one hu_norm hw_norm huw t
    have hinner : ⟪u, Real.cos t • u + Real.sin t • w⟫ = Real.cos t := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu_norm, huw]
      ring
    have hpi2 : t < Real.pi / 2 := by linarith [ht.2, Real.two_le_pi]
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.two_le_pi], hpi2⟩
    have hcos_lt : Real.cos t < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.two_le_pi]) ht.1
    refine ⟨hu, mem_sphere_zero_iff_norm.2 hvt_norm, ?_, ?_⟩
    · intro heq
      change u = Real.cos t • u + Real.sin t • w at heq
      have h1 : ⟪u, Real.cos t • u + Real.sin t • w⟫ = 1 := by
        rw [← heq, real_inner_self_eq_norm_sq, hu_norm, one_pow]
      linarith
    · intro heq
      change u = -(Real.cos t • u + Real.sin t • w) at heq
      have h1 : ⟪u, Real.cos t • u + Real.sin t • w⟫ = -1 := by
        have hneg : Real.cos t • u + Real.sin t • w = -u := neg_eq_iff_eq_neg.1 heq.symm
        rw [hneg, inner_neg_right, real_inner_self_eq_norm_sq, hu_norm, one_pow]
      linarith
  have hIoo_neBot : (nhdsWithin (0 : ℝ) (Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact left_mem_Icc.2 zero_le_one
  have hγ_tend : Tendsto γ (nhdsWithin 0 (Ioo 0 1)) (nhds (u, u)) := by
    rw [← hγ0]
    exact (hγ_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have htend : Tendsto γ (nhdsWithin 0 (Ioo 0 1))
      (nhdsWithin (u, u) (sphereOffAntipodalPairs E)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hγ_tend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using hmem_Ioo t ht
  exact htend.neBot

/-- When `2 ≤ Module.finrank ℝ E` and `u ∈ sphere (0 : E) 1`, the punctured off-antipodal filter
`nhdsWithin (u, u) (sphereOffAntipodalPairs E)` is non-trivial. -/
theorem nhdsWithin_sphereOffAntipodalPairs_neBot {u : E}
    (hdim : 2 ≤ Module.finrank ℝ E) (hu : u ∈ sphere (0 : E) 1) :
    (nhdsWithin (u, u) (sphereOffAntipodalPairs E)).NeBot := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  let K : Submodule ℝ E := ℝ ∙ u
  have hK_fin : Module.finrank ℝ K = 1 := finrank_span_singleton hu_ne
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  have horth_pos : 0 < Module.finrank ℝ Kᗮ := by omega
  have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos horth_pos
  obtain ⟨v, hv0⟩ := exists_ne (0 : Kᗮ)
  have hvE0 : (v : E) ≠ 0 := Submodule.coe_eq_zero.not.2 hv0
  have hvn : 0 < ‖(v : E)‖ := norm_pos_iff.2 hvE0
  refine nhdsWithin_sphereOffAntipodalPairs_neBot_of_exists_ortho hu
    ⟨‖(v : E)‖⁻¹ • (v : E), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']
  · rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2, mul_zero]

/-- Asymptotic equivalence `‖p.1 - p.2‖ / projSphereDist p.1 p.2 → 1` along
`nhdsWithin (u, u) (sphereOffAntipodalPairs E)` for `u ∈ sphere (0 : E) 1`. -/
theorem tendsto_norm_sub_div_projSphereDist {u : E} (hu : u ∈ sphere (0 : E) 1) :
    Filter.Tendsto (fun p : E × E ↦ ‖p.1 - p.2‖ / projSphereDist p.1 p.2)
      (nhdsWithin (u, u) (sphereOffAntipodalPairs E)) (nhds 1) := by
  have huu : 0 < ⟪u, u⟫ := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 hu]
    norm_num
  have hopen : IsOpen {p : E × E | 0 < ⟪p.1, p.2⟫} :=
    isOpen_lt continuous_const (continuous_fst.inner continuous_snd)
  have hpos_mem : {p : E × E | 0 < ⟪p.1, p.2⟫} ∈
      nhdsWithin (u, u) (sphereOffAntipodalPairs E) :=
    nhdsWithin_le_nhds (hopen.mem_nhds huu)
  have hev : (fun p : E × E ↦ Real.sinc (projSphereDist p.1 p.2 / 2)) =ᶠ[nhdsWithin (u, u)
      (sphereOffAntipodalPairs E)] (fun p : E × E ↦ ‖p.1 - p.2‖ / projSphereDist p.1 p.2) := by
    filter_upwards [self_mem_nhdsWithin, hpos_mem] with p hp hinner
    obtain ⟨hp1, hp2, hne, hneg⟩ := mem_sphereOffAntipodalPairs.1 hp
    have hd_pos : 0 < projSphereDist p.1 p.2 := (projSphereDist_pos_iff hp1 hp2).2 ⟨hne, hneg⟩
    rw [norm_sub_eq_projSphereDist_mul_sinc_of_inner_nonneg hp1 hp2 (le_of_lt hinner),
      mul_div_cancel_left₀ _ hd_pos.ne']
  have hcont : Continuous (fun p : E × E ↦ Real.sinc (projSphereDist p.1 p.2 / 2)) :=
    Real.continuous_sinc.comp (continuous_projSphereDist.div_const 2)
  have hval : Real.sinc (projSphereDist u u / 2) = 1 := by
    rw [projSphereDist_self hu, zero_div, Real.sinc_zero]
  have htend : Tendsto (fun p : E × E ↦ Real.sinc (projSphereDist p.1 p.2 / 2))
      (nhdsWithin (u, u) (sphereOffAntipodalPairs E)) (nhds 1) := by
    have hc_at : Tendsto (fun p : E × E ↦ Real.sinc (projSphereDist p.1 p.2 / 2))
        (nhds (u, u)) (nhds (Real.sinc (projSphereDist u u / 2))) :=
      (hcont.continuousAt (x := (u, u))).tendsto
    rw [hval] at hc_at
    exact hc_at.mono_left nhdsWithin_le_nhds
  exact htend.congr' hev

/-- Asymptotic equivalence `projSphereDist p.1 p.2 / ‖p.1 - p.2‖ → 1` along
`nhdsWithin (u, u) (sphereOffAntipodalPairs E)` for `u ∈ sphere (0 : E) 1`. -/
theorem tendsto_projSphereDist_div_norm_sub {u : E} (hu : u ∈ sphere (0 : E) 1) :
    Filter.Tendsto (fun p : E × E ↦ projSphereDist p.1 p.2 / ‖p.1 - p.2‖)
      (nhdsWithin (u, u) (sphereOffAntipodalPairs E)) (nhds 1) := by
  simpa only [inv_div, inv_one] using (tendsto_norm_sub_div_projSphereDist hu).inv₀ one_ne_zero

end DiagonalAsymptotic

/-! ### Great-Circle (`slerp`) Arc-Length Proportionality and Geodesic Lipschitzness -/

section SlerpLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two-parameter inner product formula along `Metric.slerp`: whenever `u ≠ -v`,
`⟪(slerp u v s : E), (slerp u v t : E)⟫ = Real.cos ((s - t) * Real.arccos ⟪(u : E), (v : E)⟫)`. -/
theorem inner_slerp {u v : sphere (0 : E) 1} (huv : u ≠ -v) (s t : ℝ) :
    ⟪(slerp u v s : E), (slerp u v t : E)⟫ =
      Real.cos ((s - t) * Real.arccos ⟪(u : E), (v : E)⟫) := by
  set θ := Real.arccos ⟪(u : E), (v : E)⟫
  have hit1 : ⟪(u : E), (slerp u v t : E)⟫ = Real.cos (t * θ) := by
    rw [real_inner_comm]
    exact inner_slerp_left huv t
  have hit2 : ⟪(v : E), (slerp u v t : E)⟫ = Real.cos ((1 - t) * θ) := by
    rw [real_inner_comm]
    exact inner_slerp_right huv t
  rw [coe_slerp_of_ne_neg huv s, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hit1, hit2]
  rcases eq_or_ne θ 0 with h0 | hne
  · have h0' : Real.arccos ⟪(u : E), (v : E)⟫ = 0 := h0
    simp [θ, h0']
  · have hsinc : Real.sinc θ ≠ 0 := (sinc_arccos_inner_pos_of_ne_neg huv).ne'
    have hsin : Real.sin θ ≠ 0 := by
      rw [← Real.mul_sinc]
      exact mul_ne_zero hne hsinc
    rw [slerpCoeff₀_eq_sin_div hne, slerpCoeff₁_eq_sin_div hne]
    have hnum : Real.sin ((1 - s) * θ) * Real.cos (t * θ) +
        Real.sin (s * θ) * Real.cos ((1 - t) * θ) =
        Real.sin θ * Real.cos ((s - t) * θ) := by
      rw [show (1 - s) * θ = θ - s * θ by ring, show (1 - t) * θ = θ - t * θ by ring,
        show (s - t) * θ = s * θ - t * θ by ring, Real.sin_sub, Real.cos_sub, Real.cos_sub]
      ring
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hnum, mul_div_cancel_left₀ _ hsin]

/-- Constant-speed intrinsic spherical distance along `Metric.slerp`: when `u ≠ -v` and
`s, t ∈ Set.Icc (0 : ℝ) 1`,
`sphericalDist 1 (slerp u v s) (slerp u v t) = |s - t| * sphericalDist 1 u v`. -/
theorem sphericalDist_slerp {u v : sphere (0 : E) 1} (huv : u ≠ -v)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sphericalDist 1 (slerp u v s) (slerp u v t) = |s - t| * sphericalDist 1 u v := by
  set θ := Real.arccos ⟪(u : E), (v : E)⟫
  have hθ : θ ∈ Ico 0 Real.pi := arccos_inner_mem_Ico_of_ne_neg huv
  have habs_le : |s - t| ≤ 1 :=
    abs_sub_le_iff.2 ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
  have hprod_nn : 0 ≤ |s - t| * θ := mul_nonneg (abs_nonneg _) hθ.1
  have hprod_le : |s - t| * θ ≤ Real.pi :=
    (mul_le_of_le_one_left hθ.1 habs_le).trans hθ.2.le
  have hsdist : ∀ p q : sphere (0 : E) 1, sphericalDist 1 p q = Real.arccos ⟪(p : E), (q : E)⟫ := by
    intro p q
    rw [sphericalDist_one, InnerProductGeometry.angle, norm_eq_of_mem_sphere p,
      norm_eq_of_mem_sphere q, mul_one, div_one]
  rw [hsdist, hsdist, inner_slerp huv s t, ← Real.cos_abs, abs_mul, abs_of_nonneg hθ.1]
  exact Real.arccos_cos hprod_nn hprod_le

/-- Constant-speed projective spherical distance along `Metric.slerp`: for `u, v : sphere (0 : E) 1`
with `0 ≤ ⟪(u : E), (v : E)⟫` and `s, t ∈ Set.Icc (0 : ℝ) 1`,
`projSphereDist (slerp u v s : E) (slerp u v t : E) = |s - t| * projSphereDist (u : E) (v : E)`. -/
theorem projSphereDist_slerp {u v : sphere (0 : E) 1} (huv : 0 ≤ ⟪(u : E), (v : E)⟫)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    projSphereDist (slerp u v s : E) (slerp u v t : E) =
      |s - t| * projSphereDist (u : E) (v : E) := by
  have hneg : u ≠ -v := by
    intro h
    have h1 := (inner_unitSphere_eq_neg_one_iff u v).2 h
    linarith
  set θ := Real.arccos ⟪(u : E), (v : E)⟫
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_pi2 : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 huv
  have habs_le : |s - t| ≤ 1 :=
    abs_sub_le_iff.2 ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
  have hprod_le : |s - t| * θ ≤ Real.pi / 2 :=
    (mul_le_of_le_one_left hθ0 habs_le).trans hθ_pi2
  have hinner_nn : 0 ≤ ⟪(slerp u v s : E), (slerp u v t : E)⟫ := by
    rw [inner_slerp hneg s t, ← Real.cos_abs, abs_mul, abs_of_nonneg hθ0]
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, hprod_le⟩
    linarith [mul_nonneg (abs_nonneg (s - t)) hθ0, Real.pi_pos]
  rw [projSphereDist_eq_sphericalDist_of_inner_nonneg hinner_nn,
    projSphereDist_eq_sphericalDist_of_inner_nonneg huv, sphericalDist_slerp hneg hs ht]

private lemma abs_sub_le_mul_of_local_lipschitz_Icc {g : ℝ → ℝ} {a b : ℝ} (K : NNReal)
    (hab : a ≤ b)
    (hloc : ∀ t ∈ Icc a b, ∃ δ > 0, ∀ t' ∈ Icc a b, ∀ t'' ∈ Icc a b,
      |t' - t| < δ → |t'' - t| < δ → |g t' - g t''| ≤ (K : ℝ) * |t' - t''|) :
    |g a - g b| ≤ (K : ℝ) * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · choose δ hδ_pos hδ_lip using fun x : Icc a b ↦ hloc x.1 x.2
    have hcov : Icc a b ⊆ ⋃ x : Icc a b, ball (x : ℝ) (δ x / 2) := by
      intro t ht
      refine mem_iUnion.2 ⟨⟨t, ht⟩, ?_⟩
      rw [mem_ball, Real.dist_eq, sub_self, abs_zero]
      exact half_pos (hδ_pos ⟨t, ht⟩)
    obtain ⟨J, hJcov⟩ := isCompact_Icc.elim_finite_subcover
      (fun x : Icc a b ↦ ball (x : ℝ) (δ x / 2)) (fun _ ↦ isOpen_ball) hcov
    have hJne : J.Nonempty := by
      by_contra hJempty
      rw [Finset.not_nonempty_iff_eq_empty] at hJempty
      subst hJempty
      have ha_mem := hJcov (left_mem_Icc.2 hab)
      simp at ha_mem
    let η : ℝ := J.inf' hJne (fun x ↦ δ x / 2)
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hJne).2 fun x _ ↦ half_pos (hδ_pos x)
    have hunif : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < η → |g x - g y| ≤ (K : ℝ) * |x - y| := by
      intro x hx y hy hxy
      have hx_cov := hJcov hx
      rw [mem_iUnion₂] at hx_cov
      obtain ⟨z, hzJ, hxz⟩ := hx_cov
      rw [mem_ball, Real.dist_eq] at hxz
      have hη_le : η ≤ δ z / 2 := Finset.inf'_le (fun w ↦ δ w / 2) hzJ
      have hxz' : |x - (z : ℝ)| < δ z := by linarith [hδ_pos z]
      have hyz' : |y - (z : ℝ)| < δ z := by
        have htri : |y - (z : ℝ)| ≤ |y - x| + |x - (z : ℝ)| := abs_sub_le y x z
        rw [abs_sub_comm y x] at htri
        linarith
      exact hδ_lip z x hx y hy hxz' hyz'
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / η)
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let h : ℝ := (b - a) / ((N : ℝ) + 1)
    have hh_pos : 0 < h := div_pos (sub_pos.2 hlt) hN1_pos
    have hh_lt : h < η := by
      rw [div_lt_iff₀ hN1_pos]
      have h1 : b - a < (N : ℝ) * η := (div_lt_iff₀ hη_pos).1 hN
      linarith
    let pts : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
    have hpts_mem : ∀ k ≤ N + 1, pts k ∈ Icc a b := by
      intro k hk
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk_le : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
      refine ⟨by linarith [mul_nonneg hk_nn hh_pos.le], ?_⟩
      have hmul : (k : ℝ) * h ≤ ((N : ℝ) + 1) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
      have htop : ((N : ℝ) + 1) * h = b - a := mul_div_cancel₀ (b - a) hN1_pos.ne'
      linarith
    have hstep : ∀ k ∈ Finset.range (N + 1),
        |g (pts k) - g (pts (k + 1))| ≤ (K : ℝ) * h := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk0 : k ≤ N + 1 := Nat.le_of_lt hk
      have hk1 : k + 1 ≤ N + 1 := hk
      have hdiff : pts k - pts (k + 1) = -h := by
        simp only [pts, Nat.cast_add, Nat.cast_one]
        ring
      have habs_diff : |pts k - pts (k + 1)| = h := by
        rw [hdiff, abs_neg, abs_of_pos hh_pos]
      have hlip := hunif (pts k) (hpts_mem k hk0) (pts (k + 1)) (hpts_mem (k + 1) hk1)
        (habs_diff.symm ▸ hh_lt)
      rwa [habs_diff] at hlip
    have htel : ∑ k ∈ Finset.range (N + 1), (g (pts k) - g (pts (k + 1))) =
        g (pts 0) - g (pts (N + 1)) :=
      Finset.sum_range_sub' (fun k ↦ g (pts k)) (N + 1)
    have hpts0 : pts 0 = a := by simp [pts]
    have hptsN : pts (N + 1) = b := by
      simp only [pts, Nat.cast_add, Nat.cast_one]
      have htop : ((N : ℝ) + 1) * h = b - a := mul_div_cancel₀ (b - a) hN1_pos.ne'
      linarith
    calc
      |g a - g b| = |g (pts 0) - g (pts (N + 1))| := by rw [hpts0, hptsN]
      _ = |∑ k ∈ Finset.range (N + 1), (g (pts k) - g (pts (k + 1)))| := by rw [htel]
      _ ≤ ∑ k ∈ Finset.range (N + 1), |g (pts k) - g (pts (k + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (N + 1), (K : ℝ) * h := Finset.sum_le_sum hstep
      _ = (K : ℝ) * (b - a) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          have htop : ((N : ℝ) + 1) * h = b - a := mul_div_cancel₀ (b - a) hN1_pos.ne'
          calc
            ((N : ℝ) + 1) * ((K : ℝ) * h) = (K : ℝ) * (((N : ℝ) + 1) * h) := by ring
            _ = (K : ℝ) * (b - a) := by rw [htop]

private lemma abs_sub_le_mul_of_local_lipschitz_Ioo_disjoint {g : ℝ → ℝ} {a b : ℝ} (K : NNReal)
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hloc : ∀ t ∈ Ioo a b, ∃ δ > 0, ∀ t' ∈ Icc a b, ∀ t'' ∈ Icc a b,
      |t' - t| < δ → |t'' - t| < δ → |g t' - g t''| ≤ (K : ℝ) * |t' - t''|) :
    |g a - g b| ≤ (K : ℝ) * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · let r : ℕ → ℝ := fun n ↦ (b - a) / (4 * ((n : ℝ) + 1))
    let aSeq : ℕ → ℝ := fun n ↦ a + r n
    let bSeq : ℕ → ℝ := fun n ↦ b - r n
    have hr_pos : ∀ n, 0 < r n := fun n ↦ div_pos (sub_pos.2 hlt) (by positivity)
    have hr_lt : ∀ n, r n < (b - a) / 2 := by
      intro n
      have h1 : (2 : ℝ) < 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_lt_div_of_pos_left (sub_pos.2 hlt) two_pos h1
    have hstep_n : ∀ n, |g (aSeq n) - g (bSeq n)| ≤ (K : ℝ) * (bSeq n - aSeq n) := by
      intro n
      have hab_n : aSeq n ≤ bSeq n := by linarith [hr_lt n]
      have hsub_Ioo : Icc (aSeq n) (bSeq n) ⊆ Ioo a b := by
        intro t ht
        exact ⟨by linarith [ht.1, hr_pos n], by linarith [ht.2, hr_pos n]⟩
      have hsub_Icc : Icc (aSeq n) (bSeq n) ⊆ Icc a b :=
        hsub_Ioo.trans Ioo_subset_Icc_self
      refine abs_sub_le_mul_of_local_lipschitz_Icc K hab_n ?_
      intro t ht
      obtain ⟨δ, hδ, hlip⟩ := hloc t (hsub_Ioo ht)
      exact ⟨δ, hδ, fun t' ht' t'' ht'' d1 d2 ↦
        hlip t' (hsub_Icc ht') t'' (hsub_Icc ht'') d1 d2⟩
    have hr_tend : Tendsto r atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((b - a) / 4) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine h1.congr fun n ↦ ?_
      simp only [r, div_div]
    have ha_tend : Tendsto aSeq atTop (nhdsWithin a (Icc a b)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within aSeq ?_ ?_
      · simpa [aSeq] using tendsto_const_nhds.add hr_tend
      · exact Eventually.of_forall fun n ↦
          ⟨by linarith [hr_pos n], by linarith [hr_lt n]⟩
    have hb_tend : Tendsto bSeq atTop (nhdsWithin b (Icc a b)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within bSeq ?_ ?_
      · simpa [bSeq] using tendsto_const_nhds.sub hr_tend
      · exact Eventually.of_forall fun n ↦
          ⟨by linarith [hr_lt n], by linarith [hr_pos n]⟩
    have hga : Tendsto (fun n ↦ g (aSeq n)) atTop (nhds (g a)) :=
      (hg.continuousWithinAt (left_mem_Icc.2 hab)).tendsto.comp ha_tend
    have hgb : Tendsto (fun n ↦ g (bSeq n)) atTop (nhds (g b)) :=
      (hg.continuousWithinAt (right_mem_Icc.2 hab)).tendsto.comp hb_tend
    have hlhs : Tendsto (fun n ↦ |g (aSeq n) - g (bSeq n)|) atTop (nhds |g a - g b|) :=
      (hga.sub hgb).abs
    have hrhs : Tendsto (fun n ↦ (K : ℝ) * (bSeq n - aSeq n)) atTop (nhds ((K : ℝ) * (b - a))) :=
      tendsto_const_nhds.mul ((hb_tend.mono_right nhdsWithin_le_nhds).sub
        (ha_tend.mono_right nhdsWithin_le_nhds))
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep_n)

private lemma abs_sub_le_mul_of_local_lipschitz_finite_exc {g : ℝ → ℝ} {F : Set ℝ} (K : NNReal)
    (hg : ContinuousOn g (Icc 0 1)) (hF : F.Finite)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1 \ F, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ t'' ∈ Icc (0 : ℝ) 1,
      |t' - t| < δ → |t'' - t| < δ → |g t' - g t''| ≤ (K : ℝ) * |t' - t''|) :
    |g 0 - g 1| ≤ (K : ℝ) := by
  suffices hmain : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → Icc a b ⊆ Icc 0 1 →
      (hF.inter_of_left (Ioo a b)).toFinset.card = n → |g a - g b| ≤ (K : ℝ) * (b - a) by
    simpa using hmain (hF.inter_of_left (Ioo 0 1)).toFinset.card 0 1 zero_le_one Subset.rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab hsub hcard
    let S : Finset ℝ := (hF.inter_of_left (Ioo a b)).toFinset
    by_cases hS : S.Nonempty
    · obtain ⟨c, hcS⟩ := hS
      have hc : c ∈ F ∩ Ioo a b := (Set.Finite.mem_toFinset _).1 hcS
      have hac : a ≤ c := hc.2.1.le
      have hcb : c ≤ b := hc.2.2.le
      have hsub_ac : Icc a c ⊆ Icc 0 1 := (Icc_subset_Icc_right hcb).trans hsub
      have hsub_cb : Icc c b ⊆ Icc 0 1 := (Icc_subset_Icc_left hac).trans hsub
      have hcard_ac : (hF.inter_of_left (Ioo a c)).toFinset.card < n := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hcontra ↦ ?_⟩
        · rw [Set.Finite.mem_toFinset] at hx ⊢
          exact ⟨hx.1, hx.2.1, hx.2.2.trans hc.2.2⟩
        · have hc_mem := hcontra hcS
          rw [Set.Finite.mem_toFinset] at hc_mem
          exact lt_irrefl c hc_mem.2.2
      have hcard_cb : (hF.inter_of_left (Ioo c b)).toFinset.card < n := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hcontra ↦ ?_⟩
        · rw [Set.Finite.mem_toFinset] at hx ⊢
          exact ⟨hx.1, hc.2.1.trans hx.2.1, hx.2.2⟩
        · have hc_mem := hcontra hcS
          rw [Set.Finite.mem_toFinset] at hc_mem
          exact lt_irrefl c hc_mem.2.1
      have h1 := ih _ hcard_ac a c hac hsub_ac rfl
      have h2 := ih _ hcard_cb c b hcb hsub_cb rfl
      calc
        |g a - g b| ≤ |g a - g c| + |g c - g b| := abs_sub_le (g a) (g c) (g b)
        _ ≤ (K : ℝ) * (c - a) + (K : ℝ) * (b - c) := add_le_add h1 h2
        _ = (K : ℝ) * (b - a) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine abs_sub_le_mul_of_local_lipschitz_Ioo_disjoint K hab (hg.mono hsub) ?_
      intro t ht
      have htF : t ∉ F := by
        intro ht_in
        have hmem : t ∈ S := (Set.Finite.mem_toFinset _).2 ⟨ht_in, ht⟩
        rw [hS] at hmem
        exact Finset.notMem_empty t hmem
      obtain ⟨δ, hδ, hlip⟩ := hloc t ⟨hsub (Ioo_subset_Icc_self ht), htF⟩
      exact ⟨δ, hδ, fun t' ht' t'' ht'' d1 d2 ↦
        hlip t' (hsub ht') t'' (hsub ht'') d1 d2⟩

/-- Local-to-global Lipschitz principle along a `Metric.slerp` geodesic arc with a finite
exceptional parameter set `F`: if `0 ≤ ⟪(u : E), (v : E)⟫`, `f` is continuous along the arc image
`(fun t ↦ (slerp u v t : E)) '' Set.Icc 0 1`, `F` is finite, `0 ≤ L`, and around every
`t ∈ Set.Icc 0 1 \ F` and every `ε > 0` the restriction of `f` to `slerp u v` satisfies a local
`(L + ε)`-Lipschitz bound in `projSphereDist`, then
`|f (u : E) - f (v : E)| ≤ L * projSphereDist (u : E) (v : E)`. -/
theorem abs_sub_le_mul_projSphereDist_of_slerp_local_bound {u v : sphere (0 : E) 1}
    (huv : 0 ≤ ⟪(u : E), (v : E)⟫) {f : E → ℝ}
    (hf : ContinuousOn f ((fun t : ℝ ↦ (slerp u v t : E)) '' Set.Icc 0 1))
    {F : Set ℝ} (hF : F.Finite) {L : ℝ} (hL : 0 ≤ L)
    (hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ F, ∀ ε > 0, ∃ δ > 0,
      ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ t'' ∈ Set.Icc (0 : ℝ) 1,
        |t' - t| < δ → |t'' - t| < δ →
          |f (slerp u v t' : E) - f (slerp u v t'' : E)| ≤
            (L + ε) * projSphereDist (slerp u v t' : E) (slerp u v t'' : E)) :
    |f (u : E) - f (v : E)| ≤ L * projSphereDist (u : E) (v : E) := by
  have hneg : u ≠ -v := by
    intro h
    have h1 := (inner_unitSphere_eq_neg_one_iff u v).2 h
    linarith
  have hmap : Continuous (fun s : ℝ ↦ (u, v, s)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  let γ : ℝ → E := fun t ↦ (slerp u v t : E)
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.2 fun t ↦
    ContinuousAt.comp (f := fun s : ℝ ↦ (u, v, s))
      (continuousAt_coe_slerp hneg t) (hmap.continuousAt (x := t))
  let g : ℝ → ℝ := fun t ↦ f (γ t)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    hf.comp hγ_cont.continuousOn (mapsTo_image γ (Icc 0 1))
  set D := projSphereDist (u : E) (v : E)
  have hD_nn : 0 ≤ D := projSphereDist_nonneg (u : E) (v : E)
  have hbound : ∀ ε > 0, |f (u : E) - f (v : E)| ≤ (L + ε) * D := by
    intro ε hε
    have hg0 : g 0 = f (u : E) := by simp [g, γ]
    have hg1 : g 1 = f (v : E) := by simp [g, γ, slerp_one hneg]
    rw [← hg0, ← hg1]
    let K : NNReal := ⟨(L + ε) * D, mul_nonneg (add_nonneg hL hε.le) hD_nn⟩
    refine abs_sub_le_mul_of_local_lipschitz_finite_exc K hg_cont hF ?_
    intro t ht
    obtain ⟨δ, hδ, hlip⟩ := hloc t ht ε hε
    refine ⟨δ, hδ, fun t' ht' t'' ht'' d1 d2 ↦ ?_⟩
    have hb := hlip t' ht' t'' ht'' d1 d2
    rw [projSphereDist_slerp huv ht' ht''] at hb
    calc
      |g t' - g t''| ≤ (L + ε) * (|t' - t''| * D) := hb
      _ = (K : ℝ) * |t' - t''| := by
        change _ = ((L + ε) * D) * |t' - t''|
        ring
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · have hb1 := hbound 1 one_pos
    rw [← hD0, mul_zero] at hb1 ⊢
    exact hb1
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hb := hbound (η / D) (div_pos hη hD_pos)
    have hrew : (L + η / D) * D = L * D + η := by
      rw [add_mul, div_mul_cancel₀ η hD_pos.ne']
    rwa [hrew] at hb

/-- Global projective Lipschitz corollary on `sphere (0 : E) 1` for antipodally even functions: if
`f` is continuous and antipodally invariant on `sphere (0 : E) 1`, `0 ≤ L`, and `f` satisfies a
local `(L + ε)`-Lipschitz bound in `projSphereDist` on chordal neighborhoods around every unit
vector, then `|f x - f y| ≤ L * projSphereDist x y` for all `x, y ∈ sphere (0 : E) 1`. -/
theorem abs_sub_le_mul_projSphereDist_of_even_of_local_bound {f : E → ℝ}
    (hf_cont : ContinuousOn f (sphere (0 : E) 1))
    (hf_even : ∀ w ∈ sphere (0 : E) 1, f (-w) = f w)
    {L : ℝ} (hL : 0 ≤ L)
    (hloc : ∀ w ∈ sphere (0 : E) 1, ∀ ε > 0, ∃ δ > 0,
      ∀ w' ∈ sphere (0 : E) 1, ∀ w'' ∈ sphere (0 : E) 1,
        ‖w' - w‖ < δ → ‖w'' - w‖ < δ →
          |f w' - f w''| ≤ (L + ε) * projSphereDist w' w'')
    {x y : E} (hx : x ∈ sphere (0 : E) 1) (hy : y ∈ sphere (0 : E) 1) :
    |f x - f y| ≤ L * projSphereDist x y := by
  have hacute : ∀ {a b : E} (ha : a ∈ sphere (0 : E) 1) (hb : b ∈ sphere (0 : E) 1),
      0 ≤ ⟪a, b⟫ → |f a - f b| ≤ L * projSphereDist a b := by
    intro a b ha hb hab
    let u : sphere (0 : E) 1 := ⟨a, ha⟩
    let v : sphere (0 : E) 1 := ⟨b, hb⟩
    have hneg : u ≠ -v := by
      intro h
      have h1 := (inner_unitSphere_eq_neg_one_iff u v).2 h
      linarith
    have himg : ((fun t : ℝ ↦ (slerp u v t : E)) '' Icc 0 1) ⊆ sphere (0 : E) 1 := by
      rintro _ ⟨t, _, rfl⟩
      exact (slerp u v t).2
    refine abs_sub_le_mul_projSphereDist_of_slerp_local_bound (u := u) (v := v) hab
      (hf_cont.mono himg) finite_empty hL ?_
    intro t _ ε hε
    obtain ⟨δ₀, hδ₀, hlip⟩ := hloc (slerp u v t : E) (slerp u v t).2 ε hε
    have hmap : Continuous (fun s : ℝ ↦ (u, v, s)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hcont_t : ContinuousAt (fun s : ℝ ↦ (slerp u v s : E)) t :=
      ContinuousAt.comp (f := fun s : ℝ ↦ (u, v, s))
        (continuousAt_coe_slerp hneg t) (hmap.continuousAt (x := t))
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont_t δ₀ hδ₀
    refine ⟨δ, hδ, fun t' ht' t'' ht'' d1 d2 ↦ ?_⟩
    have hw' : ‖(slerp u v t' : E) - (slerp u v t : E)‖ < δ₀ := by
      simpa [dist_eq_norm] using hball (by simpa [Real.dist_eq] using d1)
    have hw'' : ‖(slerp u v t'' : E) - (slerp u v t : E)‖ < δ₀ := by
      simpa [dist_eq_norm] using hball (by simpa [Real.dist_eq] using d2)
    exact hlip (slerp u v t' : E) (slerp u v t').2 (slerp u v t'' : E) (slerp u v t'').2 hw' hw''
  rcases le_total 0 ⟪x, y⟫ with hxy | hxy
  · exact hacute hx hy hxy
  · have hny : -y ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_neg]
      exact mem_sphere_zero_iff_norm.1 hy
    have hxy_neg : 0 ≤ ⟪x, -y⟫ := by
      rw [inner_neg_right]
      linarith
    have hb := hacute hx hny hxy_neg
    rwa [hf_even y hy, projSphereDist_neg_right] at hb

end SlerpLipschitz

/-! ### Concrete Benchmarks and Sharpness Counterexamples on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanBenchmarks

/-- Positive evaluations on `EuclideanSpace ℝ (Fin 2)`: for the standard orthonormal basis vectors
`e₀ = (1, 0)` and `e₁ = (0, 1)`, `(e₀, e₁) ∈ sphereOffAntipodalPairs (EuclideanSpace ℝ (Fin 2))`,
`projSphereDist e₀ e₁ = π / 2`, `projSphereDist e₀ (-e₀) = 0`, and equality holds in the global
chordal upper bound `projSphereDist e₀ e₁ = (π / (2 * √2)) * ‖e₀ - e₁‖`. -/
theorem projSphereDist_euclideanFinTwo_ortho :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    (e₀, e₁) ∈ sphereOffAntipodalPairs (EuclideanSpace ℝ (Fin 2)) ∧
      projSphereDist e₀ e₁ = Real.pi / 2 ∧
      projSphereDist e₀ (-e₀) = 0 ∧
      projSphereDist e₀ e₁ = (Real.pi / (2 * Real.sqrt 2)) * ‖e₀ - e₁‖ := by
  intro e₀ e₁
  have he₀ : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [e₀]
  have he₁ : e₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [e₁]
  have hinner : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have hdist : projSphereDist e₀ e₁ = Real.pi / 2 := by
    rw [projSphereDist_def, hinner, abs_zero, Real.arccos_zero]
  have hne : e₀ ≠ e₁ := by
    intro h
    have h0 : e₀ 0 = e₁ 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e₀, e₁] at h0
  have hneg : e₀ ≠ -e₁ := by
    intro h
    have h0 : e₀ 0 = (-e₁) 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e₀, e₁] at h0
  have hnorm : ‖e₀ - e₁‖ = Real.sqrt 2 := by
    have hsq : ‖e₀ - e₁‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 he₀, mem_sphere_zero_iff_norm.1 he₁, hinner]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg (e₀ - e₁)), hsq]
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  refine ⟨⟨he₀, he₁, hne, hneg⟩, hdist, ?_, ?_⟩
  · rw [projSphereDist_neg_right, projSphereDist_self he₀]
  · rw [hdist, hnorm]
    field_simp [hsqrt]

/-- Non-vacuity of the punctured diagonal filter on `EuclideanSpace ℝ (Fin 2)` at `e₀ = (1, 0)`. -/
theorem nhdsWithin_sphereOffAntipodalPairs_euclideanFinTwo_neBot :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (nhdsWithin (e₀, e₀) (sphereOffAntipodalPairs (EuclideanSpace ℝ (Fin 2)))).NeBot := by
  intro e₀
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  exact nhdsWithin_sphereOffAntipodalPairs_neBot hdim (by simp [e₀])

private lemma inner_nonneg_of_norm_sub_lt_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w w' w'' : E} (hw' : w' ∈ sphere (0 : E) 1)
    (hw'' : w'' ∈ sphere (0 : E) 1) (dw' : ‖w' - w‖ < 1 / 2) (dw'' : ‖w'' - w‖ < 1 / 2) :
    0 ≤ ⟪w', w''⟫ := by
  have hdiff_lt : ‖w' - w''‖ < 1 := by
    calc
      ‖w' - w''‖ = ‖(w' - w) - (w'' - w)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖w' - w‖ + ‖w'' - w‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add dw' dw''
      _ = 1 := by norm_num
  have hsq : ‖w' - w''‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w' - w'')]
  rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 hw', mem_sphere_zero_iff_norm.1 hw''] at hsq
  linarith

/-- Positive benchmark for `Metric.abs_sub_le_mul_projSphereDist_of_even_of_local_bound` on
`EuclideanSpace ℝ (Fin 2)`: the quadratic even functional `w ↦ (w 0) ^ 2` satisfies the full local
projective Lipschitz hypothesis bundle with constant `L = 2`, yielding
`|(x 0) ^ 2 - (y 0) ^ 2| ≤ 2 * projSphereDist x y` for all unit vectors `x, y` in `ℝ²`. -/
theorem abs_sq_sub_le_two_mul_projSphereDist_euclideanFinTwo
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    |(x 0) ^ 2 - (y 0) ^ 2| ≤ 2 * projSphereDist x y := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (w 0) ^ 2
  have hf_cont : ContinuousOn f (sphere 0 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).continuousOn
  refine abs_sub_le_mul_projSphereDist_of_even_of_local_bound (f := f) hf_cont
    (fun w _ ↦ by simp [f]) zero_le_two ?_ hx hy
  intro w _ ε hε
  refine ⟨1 / 2, by norm_num, fun w' hw' w'' hw'' dw' dw'' ↦ ?_⟩
  have hinner_nn := inner_nonneg_of_norm_sub_lt_half hw' hw'' dw' dw''
  have hc0' : |w' 0| ≤ 1 :=
    (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le w' 0).trans_eq
      (mem_sphere_zero_iff_norm.1 hw'))
  have hc0'' : |w'' 0| ≤ 1 :=
    (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le w'' 0).trans_eq
      (mem_sphere_zero_iff_norm.1 hw''))
  have hsum_le : |w' 0 + w'' 0| ≤ 2 := by linarith [abs_add_le (w' 0) (w'' 0)]
  have hsub_le : |w' 0 - w'' 0| ≤ ‖w' - w''‖ :=
    (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (w' - w'') 0)
  calc
    |f w' - f w''| = |w' 0 + w'' 0| * |w' 0 - w'' 0| := by
      rw [← abs_mul]; change |(w' 0) ^ 2 - (w'' 0) ^ 2| = _; congr 1; ring
    _ ≤ 2 * ‖w' - w''‖ := mul_le_mul hsum_le hsub_le (abs_nonneg _) zero_le_two
    _ ≤ 2 * projSphereDist w' w'' :=
      mul_le_mul_of_nonneg_left (norm_sub_le_projSphereDist_of_inner_nonneg hw' hw'' hinner_nn)
        zero_le_two
    _ ≤ (2 + ε) * projSphereDist w' w'' :=
      mul_le_mul_of_nonneg_right (by linarith) (projSphereDist_nonneg w' w'')

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: for the antipodal pair `(e₀, -e₀)`, one has
`(e₀, -e₀) ∉ sphereOffAntipodalPairs (EuclideanSpace ℝ (Fin 2))` and
`¬ (‖e₀ - (-e₀)‖ ≤ projSphereDist e₀ (-e₀))`, confirming that `0 ≤ ⟪u, v⟫` in
`Metric.norm_sub_le_projSphereDist_of_inner_nonneg` cannot be omitted. -/
theorem not_norm_sub_le_projSphereDist_antipodal_euclideanFinTwo :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (e₀, -e₀) ∉ sphereOffAntipodalPairs (EuclideanSpace ℝ (Fin 2)) ∧
      ¬ (‖e₀ - (-e₀)‖ ≤ projSphereDist e₀ (-e₀)) := by
  intro e₀
  have he₀ : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [e₀]
  refine ⟨fun h ↦ h.2.2.2 (neg_neg e₀).symm, ?_⟩
  rw [projSphereDist_neg_right, projSphereDist_self he₀, sub_neg_eq_add, ← two_smul ℝ e₀,
    norm_smul, Real.norm_of_nonneg zero_le_two, mem_sphere_zero_iff_norm.1 he₀, mul_one]
  norm_num

/-- Sharpness of antipodal parity in `Metric.abs_sub_le_mul_projSphereDist_of_even_of_local_bound`
on `EuclideanSpace ℝ (Fin 2)`: the linear coordinate functional `w ↦ w 0` is continuous on the unit
circle and locally `1`-Lipschitz in `projSphereDist` around every unit vector, yet fails the global
bound `|f e₀ - f (-e₀)| ≤ L * projSphereDist e₀ (-e₀)` for every `L : ℝ`. -/
theorem not_abs_sub_le_mul_projSphereDist_odd_euclideanFinTwo :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ w 0
    ContinuousOn f (sphere 0 1) ∧
      (∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ ε > 0, ∃ δ > 0,
        ∀ w' ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ w'' ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖w' - w‖ < δ → ‖w'' - w‖ < δ → |f w' - f w''| ≤ (1 + ε) * projSphereDist w' w'') ∧
      ∀ L : ℝ, ¬ (|f e₀ - f (-e₀)| ≤ L * projSphereDist e₀ (-e₀)) := by
  intro e₀ f
  have he₀ : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [e₀]
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn, ?_, ?_⟩
  · intro w _ ε hε
    refine ⟨1 / 2, by norm_num, fun w' hw' w'' hw'' dw' dw'' ↦ ?_⟩
    have hinner_nn := inner_nonneg_of_norm_sub_lt_half hw' hw'' dw' dw''
    calc
      |f w' - f w''| = ‖(w' - w'') 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖w' - w''‖ := PiLp.norm_apply_le (w' - w'') 0
      _ ≤ projSphereDist w' w'' :=
          norm_sub_le_projSphereDist_of_inner_nonneg hw' hw'' hinner_nn
      _ ≤ (1 + ε) * projSphereDist w' w'' := by nlinarith [projSphereDist_nonneg w' w'']
  · intro L
    rw [projSphereDist_neg_right, projSphereDist_self he₀, mul_zero]
    simp [f, e₀]

/-- Sharpness of `2 ≤ Module.finrank ℝ E` in `Metric.nhdsWithin_sphereOffAntipodalPairs_neBot`: on
`EuclideanSpace ℝ (Fin 1)` (`finrank = 1`), `sphereOffAntipodalPairs` is empty because every pair
of unit vectors is either equal or antipodal. -/
theorem sphereOffAntipodalPairs_euclideanFinOne_eq_empty :
    sphereOffAntipodalPairs (EuclideanSpace ℝ (Fin 1)) = ∅ := by
  ext ⟨u, v⟩
  simp only [mem_sphereOffAntipodalPairs, mem_empty_iff_false, iff_false, not_and]
  intro hu hv hne hneg
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
    sq_abs, Real.sqrt_sq_eq_abs] at hu hv
  rcases abs_eq (zero_le_one' ℝ) |>.1 hu with hu0 | hu0 <;>
    rcases abs_eq (zero_le_one' ℝ) |>.1 hv with hv0 | hv0
  · exact hne (PiLp.ext fun i ↦ by fin_cases i; exact hu0.trans hv0.symm)
  · exact hneg (PiLp.ext fun i ↦ by fin_cases i; simp [hu0, hv0])
  · exact hneg (PiLp.ext fun i ↦ by fin_cases i; simp [hu0, hv0])
  · exact hne (PiLp.ext fun i ↦ by fin_cases i; exact hu0.trans hv0.symm)

end EuclideanBenchmarks

end Metric
