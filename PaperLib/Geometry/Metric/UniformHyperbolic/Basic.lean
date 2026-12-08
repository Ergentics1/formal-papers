module

public import PaperLib.Geometry.Metric.ConicalBicombing.Basic
public import PaperLib.Geometry.Metric.HadamardProximal.UniformConvexBicombing
public import TauCeti.Analysis.Convex.Uniform.Modulus

/-!
# Uniformly Convex Conical Geodesic Bicombings

This module defines explicit-modulus uniform convexity without an a priori `≤ 1` cap
(`Metric.ConicalBicombing.IsUniformlyConvexWith`), proves its equivalence with the canonical
`Metric.ConicalBicombing.IsUniformlyConvex` predicate from
`HadamardProximal.UniformConvexBicombing`, proves uniqueness of metric ratio-$t$ points,
geodesic reparametrization and reversibility identities, and the general convex-combination modulus
inequality on metric spaces, establishes canonical models for uniformly convex real seminormed
spaces and $\mathrm{CAT}(0)$ metric spaces, and provides a non-normable hyperbolic witness
(`HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`) alongside a non-uniformly-convex negative
witness (`WithLp 1 (ℝ × ℝ)`).

## Main declarations

- `Metric.ConicalBicombing.IsUniformlyConvexWith`,
  `Metric.ConicalBicombing.IsUniformlyConvexWith.isModulusOfUniformConvexity_min_one`,
  `Metric.ConicalBicombing.IsUniformlyConvexWith.isUniformlyConvex`,
  `Metric.ConicalBicombing.IsModulusOfUniformConvexity.isUniformlyConvexWith`,
  `Metric.ConicalBicombing.isUniformlyConvex_iff_exists_isUniformlyConvexWith`:
  explicit-modulus uniform convexity and its equivalence with `IsUniformlyConvex`.
- `Metric.ConicalBicombing.eq_of_mem_ratioSet_of_isUniformlyConvex`,
  `Metric.ConicalBicombing.apply_eq_of_isGeodesicSegment`,
  `Metric.ConicalBicombing.eqOn_of_isUniformlyConvex`,
  `Metric.ConicalBicombing.isBusemannSpace_of_isUniformlyConvex`: uniqueness of ratio-$t$ points
  and geodesic segments, and Busemann convexity from uniform convexity.
- `Metric.ConicalBicombing.apply_eq_apply_half_left`,
  `Metric.ConicalBicombing.apply_eq_apply_half_right`,
  `Metric.ConicalBicombing.apply_one_sub_eq_symm`,
  `Metric.ConicalBicombing.dist_apply_le_of_isUniformlyConvexWith`: midpoint reparametrization,
  reversibility, and the general convex-combination modulus bound.
- `Metric.ConicalBicombing.isUniformlyConvexWith_ofNormedSpace`,
  `Metric.ConicalBicombing.isUniformlyConvex_ofNormedSpace`,
  `Metric.ConicalBicombing.isUniformlyConvexWith_ofCATZeroSpace`,
  `Metric.ConicalBicombing.isUniformlyConvex_ofCATZeroSpace`: canonical models on uniformly
  convex seminormed spaces and $\mathrm{CAT}(0)$ metric spaces.
- `Metric.ConicalBicombing.isUniformlyConvexWith_hyperboloidSpace_fin_two`,
  `Metric.ConicalBicombing.isUniformlyConvex_hyperboloidSpace_fin_two`,
  `Metric.not_exists_isometryEquiv_normedSpace_hyperboloidSpace_fin_two`,
  `Metric.ConicalBicombing.not_isUniformlyConvex_withLp_one_prod_real`,
  `Metric.ConicalBicombing.not_isUniformlyConvex_ofNormedSpace_withLp_one_prod_real`: positive
  non-normable witness ($\mathbb{H}^2$) and negative witness ($\ell^1_2$).
-/

public section
open PaperLib.Geometry.Hyperbolic PaperLib.Geometry.Metric
noncomputable section

open Filter Set

namespace Metric

namespace ConicalBicombing

/-! ### 1. Definition and Basic API for Uniformly Convex Bicombings -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A conical geodesic bicombing `σ` is *uniformly convex with modulus* `η : ℝ → ℝ → ℝ` if for
every `r > 0` and `ε ∈ (0, 2]`, we have `0 < η r ε` and every pair `x, y` in `closedBall a r`
with `r * ε ≤ dist x y` satisfies `dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r`. -/
def IsUniformlyConvexWith (σ : ConicalBicombing X) (η : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 →
    0 < η r ε ∧ ∀ ⦃x y a : X⦄, dist x a ≤ r → dist y a ≤ r → r * ε ≤ dist x y →
      dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r

theorem isUniformlyConvexWith_def (σ : ConicalBicombing X) (η : ℝ → ℝ → ℝ) :
    σ.IsUniformlyConvexWith η =
      (∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 →
        0 < η r ε ∧ ∀ ⦃x y a : X⦄, dist x a ≤ r → dist y a ≤ r → r * ε ≤ dist x y →
          dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r) := by
  rw [IsUniformlyConvexWith]

@[simp, grind =] theorem isUniformlyConvexWith_iff (σ : ConicalBicombing X) {η : ℝ → ℝ → ℝ} :
    σ.IsUniformlyConvexWith η ↔
      ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 →
        0 < η r ε ∧ ∀ ⦃x y a : X⦄, dist x a ≤ r → dist y a ≤ r → r * ε ≤ dist x y →
          dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r := by
  rw [IsUniformlyConvexWith]

/-- Positivity of a uniform convexity modulus `η r ε` for `r > 0` and `ε ∈ (0, 2]`. -/
theorem IsUniformlyConvexWith.pos {σ : ConicalBicombing X} {η : ℝ → ℝ → ℝ}
    (hη : σ.IsUniformlyConvexWith η) {r ε : ℝ} (hr : 0 < r) (hε : ε ∈ Ioc (0 : ℝ) 2) :
    0 < η r ε :=
  (hη hr hε).1

/-- Midpoint contraction inequality from `σ.IsUniformlyConvexWith η`. -/
theorem IsUniformlyConvexWith.dist_half_le {σ : ConicalBicombing X} {η : ℝ → ℝ → ℝ}
    (hη : σ.IsUniformlyConvexWith η) {r ε : ℝ} (hr : 0 < r) (hε : ε ∈ Ioc (0 : ℝ) 2)
    {x y a : X} (hx : dist x a ≤ r) (hy : dist y a ≤ r) (hxy : r * ε ≤ dist x y) :
    dist (σ x y (1 / 2)) a ≤ (1 - η r ε) * r :=
  (hη hr hε).2 hx hy hxy

/-- Pointwise smaller positive moduli also witness uniform convexity of `σ`. -/
theorem IsUniformlyConvexWith.mono {σ : ConicalBicombing X} {η η' : ℝ → ℝ → ℝ}
    (hη : σ.IsUniformlyConvexWith η)
    (hpos : ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → 0 < η' r ε)
    (hle : ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃ε : ℝ⦄, ε ∈ Ioc (0 : ℝ) 2 → η' r ε ≤ η r ε) :
    σ.IsUniformlyConvexWith η' := fun _ hr _ hε ↦
  ⟨hpos hr hε, fun _ _ _ hx hy hxy ↦ (hη.dist_half_le hr hε hx hy hxy).trans <|
    mul_le_mul_of_nonneg_right (sub_le_sub_left (hle hr hε) 1) hr.le⟩

/-- Clamping an explicit uniform-convexity modulus by `min 1` produces a bounded
`Metric.ConicalBicombing.IsModulusOfUniformConvexity`. -/
theorem IsUniformlyConvexWith.isModulusOfUniformConvexity_min_one {σ : ConicalBicombing X}
    {η : ℝ → ℝ → ℝ} (hη : σ.IsUniformlyConvexWith η) :
    σ.IsModulusOfUniformConvexity (fun r ε ↦ min 1 (η r ε)) := fun _ _ hr hε ↦
  ⟨lt_min zero_lt_one (hη.pos hr hε), min_le_left _ _, fun _ _ _ hx hy hxy ↦
    (hη.dist_half_le hr hε hx hy (by linarith)).trans <|
      mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right _ _) 1) hr.le⟩

/-- Existence of an explicit uniform convexity modulus `η` yields the canonical
`Metric.ConicalBicombing.IsUniformlyConvex` predicate. -/
theorem IsUniformlyConvexWith.isUniformlyConvex {σ : ConicalBicombing X} {η : ℝ → ℝ → ℝ}
    (hη : σ.IsUniformlyConvexWith η) : σ.IsUniformlyConvex :=
  ⟨_, hη.isModulusOfUniformConvexity_min_one⟩

/-- Any canonical `Metric.ConicalBicombing.IsModulusOfUniformConvexity` yields
`σ.IsUniformlyConvexWith η`. -/
theorem IsModulusOfUniformConvexity.isUniformlyConvexWith {σ : ConicalBicombing X}
    {η : ℝ → ℝ → ℝ} (hη : σ.IsModulusOfUniformConvexity η) :
    σ.IsUniformlyConvexWith η := fun _ hr _ hε ↦
  ⟨(hη hr hε).1, fun _ _ _ hx hy hxy ↦ (hη hr hε).2.2 hx hy (by linarith)⟩

/-- Canonical `IsUniformlyConvex` holds if and only if `σ` satisfies `IsUniformlyConvexWith η` for
some modulus `η`. -/
theorem isUniformlyConvex_iff_exists_isUniformlyConvexWith (σ : ConicalBicombing X) :
    σ.IsUniformlyConvex ↔ ∃ η : ℝ → ℝ → ℝ, σ.IsUniformlyConvexWith η :=
  ⟨fun ⟨η, hη⟩ ↦ ⟨η, hη.isUniformlyConvexWith⟩, fun ⟨_, hη⟩ ↦ hη.isUniformlyConvex⟩

end Definitions

/-! ### 2. Uniqueness of Ratio Points, Reparametrization, and General Modulus Bound -/

section Geometry

variable {X : Type*} [MetricSpace X]

private lemma dist_conical_right_eq_self (σ : ConicalBicombing X) (x y a : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (σ x y t) a ≤ (1 - t) * dist x a + t * dist y a := by
  simpa only [σ.apply_self a ht] using σ.dist_conical (x := x) (y := y) (x' := a) (y' := a) ht

/-- In a metric space carrying a uniformly convex conical bicombing, every metric ratio-`t` set
(`t ∈ [0, 1]`) contains at most one point. -/
theorem eq_of_mem_ratioSet_of_isUniformlyConvex (σ : ConicalBicombing X)
    (hσ : σ.IsUniformlyConvex) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x y z₁ z₂ : X}
    (hz₁ : z₁ ∈ ratioSet t x y) (hz₂ : z₂ ∈ ratioSet t x y) : z₁ = z₂ := by
  rw [mem_ratioSet_iff] at hz₁ hz₂
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hd
  · have h1 : dist x z₁ = 0 := by rw [hz₁.1, ← hd0, mul_zero]
    have h2 : dist x z₂ = 0 := by rw [hz₂.1, ← hd0, mul_zero]
    exact (dist_eq_zero.1 h1).symm.trans (dist_eq_zero.1 h2)
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have h1 : dist x z₁ = 0 := by rw [hz₁.1, zero_mul]
    have h2 : dist x z₂ = 0 := by rw [hz₂.1, zero_mul]
    exact (dist_eq_zero.1 h1).symm.trans (dist_eq_zero.1 h2)
  obtain ⟨η, hη⟩ := (isUniformlyConvex_iff_exists_isUniformlyConvexWith σ).1 hσ
  by_contra hne
  have h12 : 0 < dist z₁ z₂ := dist_pos.2 hne
  set r : ℝ := t * dist x y
  have hr : 0 < r := mul_pos ht0 hd
  have hm_half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set m : X := σ z₁ z₂ (1 / 2)
  have hmx : dist m x ≤ r := by
    have h := dist_conical_right_eq_self σ z₁ z₂ x hm_half
    rw [dist_comm z₁ x, dist_comm z₂ x, hz₁.1, hz₂.1] at h
    linarith
  have hmy : dist m y ≤ (1 - t) * dist x y := by
    have h := dist_conical_right_eq_self σ z₁ z₂ y hm_half
    rw [hz₁.2, hz₂.2] at h
    linarith
  have hmx_eq : dist m x = r := by
    have htri := dist_triangle x m y
    rw [dist_comm x m] at htri
    linarith
  have htri12 : dist z₁ z₂ ≤ 2 * r := by
    have htri := dist_triangle z₁ x z₂
    rw [dist_comm z₁ x, hz₁.1, hz₂.1] at htri
    linarith
  set ε : ℝ := dist z₁ z₂ / r
  have hε : ε ∈ Ioc (0 : ℝ) 2 := ⟨div_pos h12 hr, (div_le_iff₀ hr).2 (by linarith)⟩
  have hbound := hη.dist_half_le hr hε (by rw [dist_comm, hz₁.1]) (by rw [dist_comm, hz₂.1])
    (by rw [mul_div_cancel₀ _ hr.ne'])
  have hη_pos := hη.pos hr hε
  nlinarith

/-- In a metric space with a uniformly convex conical bicombing `σ`, every constant-speed
minimizing geodesic segment from `x` to `y` coincides with `σ x y` on `[0, 1]`. -/
theorem apply_eq_of_isGeodesicSegment (σ : ConicalBicombing X) (hσ : σ.IsUniformlyConvex)
    {γ : ℝ → X} {x y : X} (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : σ x y t = γ t :=
  σ.eq_of_mem_ratioSet_of_isUniformlyConvex hσ ht
    ((σ.isGeodesicSegment x y).apply_mem_ratioSet ht) (hγ.apply_mem_ratioSet ht)

/-- In a metric space admitting a uniformly convex conical bicombing, constant-speed minimizing
geodesic segments with the same endpoints agree on `[0, 1]`. -/
theorem eqOn_of_isUniformlyConvex (σ : ConicalBicombing X) (hσ : σ.IsUniformlyConvex)
    {γ₁ γ₂ : ℝ → X} {x y : X} (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y)
    (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y) : EqOn γ₁ γ₂ (Icc 0 1) := fun _ ht ↦
  (σ.apply_eq_of_isGeodesicSegment hσ hγ₁ ht).symm.trans
    (σ.apply_eq_of_isGeodesicSegment hσ hγ₂ ht)

/-- Every metric space admitting a uniformly convex conical bicombing is a Busemann space. -/
theorem isBusemannSpace_of_isUniformlyConvex (σ : ConicalBicombing X)
    (hσ : σ.IsUniformlyConvex) : IsBusemannSpace X where
  toIsGeodesicSpace := ⟨fun x y ↦ ⟨σ x y, σ.isGeodesicSegment x y⟩⟩
  dist_midpoint_le {x y z m₁ m₂} hm₁ hm₂ := by
    have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hm₁' : m₁ ∈ ratioSet (1 / 2) z x := by
      rw [mem_ratioSet_iff, hm₁.dist_left, hm₁.dist_right]; constructor <;> ring
    have hm₂' : m₂ ∈ ratioSet (1 / 2) z y := by
      rw [mem_ratioSet_iff, hm₂.dist_left, hm₂.dist_right]; constructor <;> ring
    have heq₁ := σ.eq_of_mem_ratioSet_of_isUniformlyConvex hσ hm hm₁'
      ((σ.isGeodesicSegment z x).apply_mem_ratioSet hm)
    have heq₂ := σ.eq_of_mem_ratioSet_of_isUniformlyConvex hσ hm hm₂'
      ((σ.isGeodesicSegment z y).apply_mem_ratioSet hm)
    rw [heq₁, heq₂]
    have hcon := σ.dist_conical (x := z) (y := x) (x' := z) (y' := y) hm
    rw [dist_self z, mul_zero, zero_add] at hcon
    linarith

/-- Left-half geodesic reparametrization for a uniformly convex conical bicombing: for
`t ∈ [0, 1 / 2]`, `σ x y t = σ x (σ x y (1 / 2)) (2 * t)`. -/
theorem apply_eq_apply_half_left (σ : ConicalBicombing X) (hσ : σ.IsUniformlyConvex)
    (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    σ x y t = σ x (σ x y (1 / 2)) (2 * t) := by
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have h2t : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set p : X := σ x (σ x y (1 / 2)) (2 * t)
  have hxp : dist x p = t * dist x y := by
    rw [σ.dist_source_apply x (σ x y (1 / 2)) h2t, σ.dist_source_apply x y hm]
    ring
  have hpy_le : dist p y ≤ (1 - t) * dist x y := by
    have htri := dist_triangle p (σ x y (1 / 2)) y
    rw [σ.dist_apply_target x (σ x y (1 / 2)) h2t, σ.dist_apply_target x y hm,
      σ.dist_source_apply x y hm] at htri
    linarith
  have hpy_ge : (1 - t) * dist x y ≤ dist p y := by
    have htri := dist_triangle x p y
    rw [hxp] at htri
    linarith
  exact σ.eq_of_mem_ratioSet_of_isUniformlyConvex hσ ht01
    ((σ.isGeodesicSegment x y).apply_mem_ratioSet ht01)
    (mem_ratioSet_iff.2 ⟨hxp, le_antisymm hpy_le hpy_ge⟩)

/-- Right-half geodesic reparametrization for a uniformly convex conical bicombing: for
`t ∈ [1 / 2, 1]`, `σ x y t = σ (σ x y (1 / 2)) y (2 * t - 1)`. -/
theorem apply_eq_apply_half_right (σ : ConicalBicombing X) (hσ : σ.IsUniformlyConvex)
    (x y : X) {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    σ x y t = σ (σ x y (1 / 2)) y (2 * t - 1) := by
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1, ht.2⟩
  have h2t : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set p : X := σ (σ x y (1 / 2)) y (2 * t - 1)
  have hpy : dist p y = (1 - t) * dist x y := by
    rw [σ.dist_apply_target (σ x y (1 / 2)) y h2t, σ.dist_apply_target x y hm]
    ring
  have hxp_le : dist x p ≤ t * dist x y := by
    have htri := dist_triangle x (σ x y (1 / 2)) p
    rw [σ.dist_source_apply x y hm, σ.dist_source_apply (σ x y (1 / 2)) y h2t,
      σ.dist_apply_target x y hm] at htri
    linarith
  have hxp_ge : t * dist x y ≤ dist x p := by
    have htri := dist_triangle x p y
    rw [hpy] at htri
    linarith
  exact σ.eq_of_mem_ratioSet_of_isUniformlyConvex hσ ht01
    ((σ.isGeodesicSegment x y).apply_mem_ratioSet ht01)
    (mem_ratioSet_iff.2 ⟨le_antisymm hxp_le hxp_ge, hpy⟩)

/-- Reversibility of a uniformly convex conical bicombing: for `t ∈ [0, 1]`,
`σ x y t = σ y x (1 - t)`. -/
theorem apply_one_sub_eq_symm (σ : ConicalBicombing X) (hσ : σ.IsUniformlyConvex)
    (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    σ x y t = σ y x (1 - t) := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  refine σ.eq_of_mem_ratioSet_of_isUniformlyConvex hσ ht
    ((σ.isGeodesicSegment x y).apply_mem_ratioSet ht) (mem_ratioSet_iff.2 ⟨?_, ?_⟩)
  · rw [dist_comm x, σ.dist_apply_target y x ht', dist_comm y x]; ring
  · rw [dist_comm _ y, σ.dist_source_apply y x ht', dist_comm y x]

/-- General convex-combination modulus inequality for a uniformly convex conical bicombing:
if `dist x a ≤ r`, `dist y a ≤ r`, and `r * ε ≤ dist x y` (`r > 0`, `ε ∈ (0, 2]`), then for every
`t ∈ [0, 1]`, `dist (σ x y t) a ≤ (1 - 2 * min t (1 - t) * η r ε) * r`. -/
theorem dist_apply_le_of_isUniformlyConvexWith (σ : ConicalBicombing X) {η : ℝ → ℝ → ℝ}
    (hη : σ.IsUniformlyConvexWith η) {r ε : ℝ} (hr : 0 < r) (hε : ε ∈ Ioc (0 : ℝ) 2)
    {x y a : X} (hx : dist x a ≤ r) (hy : dist y a ≤ r) (hxy : r * ε ≤ dist x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (σ x y t) a ≤ (1 - 2 * min t (1 - t) * η r ε) * r := by
  have hmid := hη.dist_half_le hr hε hx hy hxy
  rcases le_total t (1 / 2 : ℝ) with ht_half | ht_half
  · have hmin : min t (1 - t) = t := min_eq_left (by linarith)
    have h2t : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    rw [hmin, σ.apply_eq_apply_half_left hη.isUniformlyConvex x y ⟨ht.1, ht_half⟩]
    have hcon := dist_conical_right_eq_self σ x (σ x y (1 / 2)) a h2t
    have h1 := mul_le_mul_of_nonneg_left hx (sub_nonneg.2 h2t.2)
    have h2 := mul_le_mul_of_nonneg_left hmid h2t.1
    linarith
  · have hmin : min t (1 - t) = 1 - t := min_eq_right (by linarith)
    have h2t : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    rw [hmin, σ.apply_eq_apply_half_right hη.isUniformlyConvex x y ⟨ht_half, ht.2⟩]
    have hcon := dist_conical_right_eq_self σ (σ x y (1 / 2)) y a h2t
    have h1 := mul_le_mul_of_nonneg_left hmid (sub_nonneg.2 h2t.2)
    have h2 := mul_le_mul_of_nonneg_left hy h2t.1
    linarith

end Geometry

/-! ### 3. Canonical Models: Uniformly Convex Normed Spaces and CAT(0) Spaces -/

section Models

/-- The canonical affine conical bicombing on a uniformly convex real seminormed space `E` is
uniformly convex with $r$-independent modulus `fun _ ε ↦ TauCeti.modulusOfConvexity E ε`. -/
theorem isUniformlyConvexWith_ofNormedSpace (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] :
    (ofNormedSpace E).IsUniformlyConvexWith (fun _ ε ↦ TauCeti.modulusOfConvexity E ε) := by
  intro r hr ε hε
  refine ⟨TauCeti.modulusOfConvexity_pos E hε.1, fun x y a hx hy hxy ↦ ?_⟩
  rw [dist_eq_norm] at hx hy hxy
  rw [ofNormedSpace_apply, dist_eq_norm]
  set u : E := r⁻¹ • (x - a)
  set v : E := r⁻¹ • (y - a)
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact (inv_mul_le_iff₀ hr).2 (by simpa using hx)
  have hv : ‖v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact (inv_mul_le_iff₀ hr).2 (by simpa using hy)
  have huv : ε ≤ ‖u - v‖ := by
    rw [show u - v = r⁻¹ • (x - y) by simp only [u, v, ← smul_sub, sub_sub_sub_cancel_right],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact (le_inv_mul_iff₀ hr).2 (by linarith)
  have hmod := TauCeti.modulusOfConvexity_le E hu hv huv
  have hnorm : ‖(1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y - a‖ = r * (‖u + v‖ / 2) := by
    have hcomb : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y - a = (r / 2) • (u + v) := by
      simp only [u, v, ← smul_add, smul_smul]
      have hne : r ≠ 0 := hr.ne'
      calc (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y - a
          = (1 / 2 : ℝ) • ((x - a) + (y - a)) := by module
        _ = ((r / 2) * r⁻¹) • ((x - a) + (y - a)) := by
            rw [show (r / 2) * r⁻¹ = (1 / 2 : ℝ) by field_simp]
    rw [hcomb, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  rw [hnorm]
  nlinarith

/-- Every uniformly convex real seminormed space admits a uniformly convex conical bicombing. -/
theorem isUniformlyConvex_ofNormedSpace (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] : (ofNormedSpace E).IsUniformlyConvex :=
  (isUniformlyConvexWith_ofNormedSpace E).isUniformlyConvex

/-- The canonical geodesic bicombing `ofCATZeroSpace X` on a $\mathrm{CAT}(0)$ metric space is
uniformly convex with $r$-independent modulus `fun _ ε ↦ 1 - Real.sqrt (1 - ε ^ 2 / 4)`. -/
theorem isUniformlyConvexWith_ofCATZeroSpace (X : Type*) [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] :
    (ofCATZeroSpace X).IsUniformlyConvexWith (fun _ ε ↦ 1 - Real.sqrt (1 - ε ^ 2 / 4)) := by
  intro r hr ε hε
  have hε_sq : ε ^ 2 ≤ 4 := by nlinarith [hε.1, hε.2]
  have h1m : 0 ≤ 1 - ε ^ 2 / 4 := by linarith
  have hpos : 0 < 1 - Real.sqrt (1 - ε ^ 2 / 4) := by
    have hlt : 1 - ε ^ 2 / 4 < 1 := by nlinarith [hε.1]
    have hsq_lt : Real.sqrt (1 - ε ^ 2 / 4) < 1 := by
      simpa using Real.sqrt_lt_sqrt h1m hlt
    linarith
  refine ⟨hpos, fun x y a hx hy hxy ↦ ?_⟩
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hseg := TauCeti.isGeodesicSegment_catZeroGeodesic x y
  have hcn := hseg.dist_sq_le a hm
  rw [← ofCATZeroSpace_apply] at hcn
  have hax2 : dist a x ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hx 2
  have hay2 : dist a y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hxy2 : (r * ε) ^ 2 ≤ dist x y ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hr.le hε.1.le) hxy 2
  have hma_sq : dist (ofCATZeroSpace X x y (1 / 2)) a ^ 2 ≤
      (Real.sqrt (1 - ε ^ 2 / 4) * r) ^ 2 := by
    rw [dist_comm _ a, mul_pow, Real.sq_sqrt h1m]
    linarith
  have hnonneg : 0 ≤ Real.sqrt (1 - ε ^ 2 / 4) * r := mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hle : dist (ofCATZeroSpace X x y (1 / 2)) a ≤ Real.sqrt (1 - ε ^ 2 / 4) * r :=
    le_of_sq_le_sq hma_sq hnonneg
  linarith

/-- Every $\mathrm{CAT}(0)$ metric space carries a uniformly convex canonical conical bicombing. -/
theorem isUniformlyConvex_ofCATZeroSpace (X : Type*) [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] : (ofCATZeroSpace X).IsUniformlyConvex :=
  (isUniformlyConvexWith_ofCATZeroSpace X).isUniformlyConvex

end Models

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive non-normable witness: the canonical geodesic bicombing on the hyperbolic plane
`HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` is uniformly convex with modulus
`fun _ ε ↦ 1 - Real.sqrt (1 - ε ^ 2 / 4)`. -/
theorem isUniformlyConvexWith_hyperboloidSpace_fin_two :
    (ofCATZeroSpace (HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))).IsUniformlyConvexWith
      (fun _ ε ↦ 1 - Real.sqrt (1 - ε ^ 2 / 4)) :=
  isUniformlyConvexWith_ofCATZeroSpace (HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))

/-- Positive non-normable witness: the hyperbolic plane admits a uniformly convex conical
geodesic bicombing. -/
theorem isUniformlyConvex_hyperboloidSpace_fin_two :
    (ofCATZeroSpace (HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))).IsUniformlyConvex :=
  isUniformlyConvexWith_hyperboloidSpace_fin_two.isUniformlyConvex

end Witnesses

end ConicalBicombing

/-- The hyperbolic plane `HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` is genuinely
non-normable: it is not isometrically equivalent to any real normed vector space. -/
theorem not_exists_isometryEquiv_normedSpace_hyperboloidSpace_fin_two
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsEmpty (HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) ≃ᵢ E) := by
  refine ⟨fun e ↦ ?_⟩
  let H := HyperboloidSpace (EuclideanSpace ℝ (Fin 2))
  let _ : IsBusemannSpace E := (e.isBusemannSpace_iff).1
    (HyperboloidSpace.isBusemannSpace (E := EuclideanSpace ℝ (Fin 2)))
  let o : H := HyperboloidSpace.origin
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hmem (u : EuclideanSpace ℝ (Fin 2)) :
      ((0 : ℝ), u) ∈ TauCeti.Hyperboloid.tangent o.toHyperboloid := by
    rw [TauCeti.Hyperboloid.mem_tangent, HyperboloidSpace.snd_origin,
      HyperboloidSpace.fst_origin]
    simp
  have hl0 : TauCeti.lorentzForm ((0 : ℝ), e₀) ((0 : ℝ), e₀) = 1 := by
    rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀]
  have hl1 : TauCeti.lorentzForm ((0 : ℝ), e₁) ((0 : ℝ), e₁) = 1 := by
    rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₁]
  let v₀ : TauCeti.Hyperboloid.tangent o.toHyperboloid := ⟨(0, e₀), hmem e₀⟩
  let v₁ : TauCeti.Hyperboloid.tangent o.toHyperboloid := ⟨(0, e₁), hmem e₁⟩
  let u₁ : H := HyperboloidSpace.geodesicLine o v₀ hl0 1
  let w₁ : H := HyperboloidSpace.geodesicLine o v₀ hl0 2
  let u₂ : H := HyperboloidSpace.geodesicLine o v₁ hl1 1
  let w₂ : H := HyperboloidSpace.geodesicLine o v₁ hl1 2
  have hmid₁ : IsMetricMidpoint o u₁ w₁ := by
    rw [isMetricMidpoint_iff]
    have h0 : o = HyperboloidSpace.geodesicLine o v₀ hl0 0 :=
      (HyperboloidSpace.geodesicLine_zero o v₀ hl0).symm
    rw [h0, HyperboloidSpace.dist_geodesicLine,
      HyperboloidSpace.dist_geodesicLine, HyperboloidSpace.dist_geodesicLine]
    norm_num
  have hmid₂ : IsMetricMidpoint o u₂ w₂ := by
    rw [isMetricMidpoint_iff]
    have h0 : o = HyperboloidSpace.geodesicLine o v₁ hl1 0 :=
      (HyperboloidSpace.geodesicLine_zero o v₁ hl1).symm
    rw [h0, HyperboloidSpace.dist_geodesicLine,
      HyperboloidSpace.dist_geodesicLine, HyperboloidSpace.dist_geodesicLine]
    norm_num
  have hemid₁ : IsMetricMidpoint (e o) (e u₁) (e w₁) := e.isometry.isMetricMidpoint_iff.2 hmid₁
  have hemid₂ : IsMetricMidpoint (e o) (e u₂) (e w₂) := e.isometry.isMetricMidpoint_iff.2 hmid₂
  have hnorm_mid {a m b : E} (hm : IsMetricMidpoint a m b) : m = midpoint ℝ a b := by
    have ha : IsMetricMidpoint a (midpoint ℝ a b) b := isMetricMidpoint_iff.2
      ⟨by simp [dist_left_midpoint, div_eq_inv_mul],
       by simp [dist_midpoint_right, div_eq_inv_mul]⟩
    exact (IsBusemannSpace.isBusemannOn univ).subsingleton_midpointSet
      (mem_univ a) (mem_univ b) (mem_midpointSet_iff.2 hm) (mem_midpointSet_iff.2 ha)
  have hu1_eq : e u₁ - e o = (1 / 2 : ℝ) • (e w₁ - e o) := by
    rw [hnorm_mid hemid₁, midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hu2_eq : e u₂ - e o = (1 / 2 : ℝ) • (e w₂ - e o) := by
    rw [hnorm_mid hemid₂, midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hdist_double : dist w₁ w₂ = 2 * dist u₁ u₂ := by
    rw [← e.dist_eq u₁ u₂, ← e.dist_eq w₁ w₂, dist_eq_norm, dist_eq_norm,
      show e u₁ - e u₂ = (1 / 2 : ℝ) • (e w₁ - e w₂) by
        calc e u₁ - e u₂ = (e u₁ - e o) - (e u₂ - e o) := by abel
          _ = (1 / 2 : ℝ) • (e w₁ - e o) - (1 / 2 : ℝ) • (e w₂ - e o) := by rw [hu1_eq, hu2_eq]
          _ = (1 / 2 : ℝ) • (e w₁ - e w₂) := by module,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have hcosh_line (t : ℝ) :
      Real.cosh (dist (HyperboloidSpace.geodesicLine o v₀ hl0 t)
        (HyperboloidSpace.geodesicLine o v₁ hl1 t)) = Real.cosh t ^ 2 := by
    rw [HyperboloidSpace.cosh_dist, HyperboloidSpace.val_geodesicLine,
      HyperboloidSpace.val_geodesicLine, HyperboloidSpace.val_origin,
      TauCeti.lorentzForm_apply]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      mul_zero, smul_zero, zero_add, add_zero, v₀, v₁]
    rw [real_inner_smul_left, real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀, e₁, sq]
  have hcu := hcosh_line 1
  have hcw := hcosh_line 2
  change Real.cosh (dist u₁ u₂) = Real.cosh 1 ^ 2 at hcu
  change Real.cosh (dist w₁ w₂) = Real.cosh 2 ^ 2 at hcw
  have hcosh2 : Real.cosh 2 = 2 * Real.cosh 1 ^ 2 - 1 := by
    have h2 : Real.cosh 2 = Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2 := by
      simpa [two_mul] using Real.cosh_two_mul 1
    linarith [Real.cosh_sq_sub_sinh_sq 1]
  have hcosh_double : Real.cosh (dist w₁ w₂) = 2 * Real.cosh (dist u₁ u₂) ^ 2 - 1 := by
    rw [hdist_double]
    linarith [Real.cosh_two_mul (dist u₁ u₂), Real.cosh_sq_sub_sinh_sq (dist u₁ u₂)]
  rw [hcw, hcu, hcosh2] at hcosh_double
  have hsq : (Real.cosh 1 ^ 2 - 1) ^ 2 = 0 := by linarith
  have h1_lt : 1 < Real.cosh 1 := Real.one_lt_cosh.2 one_ne_zero
  nlinarith [sq_eq_zero_iff.1 hsq]

namespace ConicalBicombing

section NegativeWitnesses

/-- Negative witness: no conical geodesic bicombing on the $\ell^1$ plane `WithLp 1 (ℝ × ℝ)` can
be uniformly convex, because metric midpoints are nonunique. -/
theorem not_isUniformlyConvex_withLp_one_prod_real
    (σ : ConicalBicombing (WithLp 1 (ℝ × ℝ))) : ¬ σ.IsUniformlyConvex := by
  intro hσ
  have hd1 (u v : WithLp 1 (ℝ × ℝ)) : dist u v = |u.fst - v.fst| + |u.snd - v.snd| := by
    simpa [Real.dist_eq] using WithLp.prod_dist_eq_add (p := 1) (by norm_num) u v
  set x : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (1, 0)
  set y : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (0, 1)
  set z₁ : WithLp 1 (ℝ × ℝ) := 0
  set z₂ : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (1, 1)
  have hxy : dist x y = 2 := by rw [hd1]; norm_num [x, y]
  have hz₁ : z₁ ∈ ratioSet (1 / 2) x y := by
    rw [mem_ratioSet_iff, hxy, hd1, hd1]
    simp [x, y, z₁]
    norm_num
  have hz₂ : z₂ ∈ ratioSet (1 / 2) x y := by
    rw [mem_ratioSet_iff, hxy, hd1, hd1]
    simp [x, y, z₂]
    norm_num
  have heq := σ.eq_of_mem_ratioSet_of_isUniformlyConvex hσ ⟨by norm_num, by norm_num⟩ hz₁ hz₂
  have h0 : (0 : ℝ) = 1 := by simpa [z₁, z₂] using congrArg WithLp.fst heq
  norm_num at h0

/-- Negative witness: the canonical affine conical bicombing on `WithLp 1 (ℝ × ℝ)` is not
uniformly convex. -/
theorem not_isUniformlyConvex_ofNormedSpace_withLp_one_prod_real :
    ¬ (ofNormedSpace (WithLp 1 (ℝ × ℝ))).IsUniformlyConvex :=
  not_isUniformlyConvex_withLp_one_prod_real (ofNormedSpace (WithLp 1 (ℝ × ℝ)))

end NegativeWitnesses

end ConicalBicombing

end Metric
