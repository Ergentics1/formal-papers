module

public import PaperLib.Geometry.Metric.CATNegOne
public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Metric.HopfRinow
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.MeasureTheory.Function.Lp.StrictConvex
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Busemann Spaces, Local Busemann NPC Spaces, and Midpoint Geometry

Midpoint sets, ratio sets, three-point geodesic separation, subset-level and global/local Busemann
nonpositive curvature (`Metric.IsBusemannOn`, `Metric.IsFourPointBusemannOn`,
`Metric.IsBusemannSpace`, `Metric.IsUniformBusemannNPCSpace`, `Metric.IsBusemannNPCSpace`), the
canonical $\frac{1}{2}$-Lipschitz midpoint operator `Metric.busemannMidpoint`, geodesic distance
convexity and uniqueness, and canonical models and separation witnesses (strictly convex normed
spaces, `PiLp`, `MeasureTheory.Lp`, $\mathrm{CAT}(0)$ and hyperbolic spaces, metric trees, $\ell^2$
products, flat circles `AddCircle T`, the flat cylinder `WithLp 2 (AddCircle (2 * Real.pi) × ℝ)`,
and the $\ell^1$ plane `WithLp 1 (ℝ × ℝ)`).

## Main declarations

- `Metric.midpointSet`, `PaperLib.Geometry.Metric.ratioSet`, `Metric.exists_geodesic_separation`.
- `Metric.IsBusemannOn`, `Metric.IsFourPointBusemannOn`,
  `Metric.isFourPointBusemannOn_iff_isBusemannOn`,
  `Metric.IsBusemannOn.midpointSet_subset_closedBall`.
- `Metric.IsBusemannSpace`, `Metric.busemannMidpoint`, `Metric.IsUniformBusemannNPCSpace`,
  `Metric.IsBusemannNPCSpace`, `TauCeti.IsGeodesicSegment.dist_le_convex_comb`,
  `TauCeti.IsGeodesicSegment.eqOn_of_isBusemannSpace`,
  `Metric.IsBusemannOn.eqOn_Icc_of_isGeodesicSegment_closedBall`.
- `NormedSpace.instIsBusemannSpaceOfStrictConvexSpace`, `PiLp.strictConvexSpace`,
  `PiLp.isBusemannSpace`, `MeasureTheory.Lp.isBusemannSpace`,
  `TauCeti.IsCATZeroSpace.toIsBusemannSpace`, `HyperboloidSpace.isBusemannSpace`,
  `Metric.IsRealTree.toIsCATZeroSpace`, `Metric.IsRealTree.toIsBusemannSpace`,
  `Metric.IsRealTree.mem_geodesic_union_of_isGeodesicSegment`, `WithLp.instIsBusemannSpaceTwo`,
  `WithLp.instIsUniformBusemannNPCSpaceTwo`, `AddCircle.instIsGeodesicSpace`,
  `AddCircle.instIsUniformBusemannNPCSpace`, `AddCircle.not_isBusemannSpace`,
  `AddCircle.isUniformBusemannNPCSpace_cylinder`, `AddCircle.not_isBusemannSpace_cylinder`,
  `AddCircle.dist_midpoint_cylinder_eq`, `AddCircle.midpointSet_cylinder_zero_pi`,
  `Metric.not_isBusemannNPCSpace_withLp_one_prod_real`.
-/

public section
open PaperLib.Geometry.Hyperbolic
open Filter Set
open scoped Topology ENNReal
namespace Metric

/-! ### Midpoint Sets, Ratio Sets, and Three-Point Geodesic Separation -/
section MidpointAndRatioSets
variable {X : Type*} [PseudoMetricSpace X]
/-- The set of metric midpoints $M(x, y) = \{z \in X \mid d(x, z) = d(z, y) = d(x, y) / 2\}$. -/
def midpointSet (x y : X) : Set X := {z | IsMetricMidpoint x z y}

lemma midpointSet_def (x y : X) : midpointSet x y = {z | IsMetricMidpoint x z y} := by rfl

@[simp, grind =] lemma mem_midpointSet_iff {x y z : X} :
    z ∈ midpointSet x y ↔ IsMetricMidpoint x z y := by rfl

lemma mem_midpointSet_iff_dist {x y z : X} :
    z ∈ midpointSet x y ↔ dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 := by
  rw [mem_midpointSet_iff, isMetricMidpoint_iff]

lemma midpointSet_comm (x y : X) : midpointSet x y = midpointSet y x :=
  Set.ext fun _ ↦ isMetricMidpoint_comm

/-- Every midpoint set is closed in the pseudometric topology. -/
theorem isClosed_midpointSet (x y : X) : IsClosed (midpointSet x y) := by
  rw [show midpointSet x y =
      {z : X | dist x z = dist x y / 2} ∩ {z : X | dist z y = dist x y / 2} from
    Set.ext fun _ ↦ mem_midpointSet_iff_dist]
  exact (isClosed_eq (continuous_const.dist continuous_id) continuous_const).inter
    (isClosed_eq (continuous_id.dist continuous_const) continuous_const)

/-- In a geodesic space, every pair of points has a nonempty midpoint set. -/
theorem midpointSet_nonempty [TauCeti.IsGeodesicSpace X] (x y : X) :
    (midpointSet x y).Nonempty := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  exact ⟨γ (1 / 2), hγ.isMetricMidpoint_apply_half⟩

end MidpointAndRatioSets
end Metric

namespace PaperLib.Geometry.Metric
section RatioSets
variable {X : Type*} [PseudoMetricSpace X]

/-- The ratio-$r$ set $\{z \in X \mid d(x, z) = r \, d(x, y) \land d(z, y) = (1 - r) d(x, y)\}$. -/
def ratioSet (r : ℝ) (x y : X) : Set X :=
  {z | dist x z = r * dist x y ∧ dist z y = (1 - r) * dist x y}

lemma ratioSet_def (r : ℝ) (x y : X) :
    ratioSet r x y = {z | dist x z = r * dist x y ∧ dist z y = (1 - r) * dist x y} := by rfl

@[simp, grind =] lemma mem_ratioSet_iff {r : ℝ} {x y z : X} :
    z ∈ ratioSet r x y ↔ dist x z = r * dist x y ∧ dist z y = (1 - r) * dist x y := by rfl

@[simp, grind =] lemma ratioSet_half_eq_midpointSet (x y : X) :
    ratioSet (2 : ℝ)⁻¹ x y = _root_.Metric.midpointSet x y := by
  ext z; simp only [mem_ratioSet_iff, _root_.Metric.mem_midpointSet_iff_dist]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every point $\gamma(t)$ ($t \in [0, 1]$) on a geodesic segment lies in
`PaperLib.Geometry.Metric.ratioSet`. -/
theorem _root_.TauCeti.IsGeodesicSegment.apply_mem_ratioSet {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t ∈ ratioSet t x y := ⟨hγ.dist_source_apply ht, hγ.dist_apply_target ht⟩

/-- In a geodesic space, `PaperLib.Geometry.Metric.ratioSet r x y` is nonempty for all
$r \in [0, 1]$. -/
theorem ratioSet_nonempty [TauCeti.IsGeodesicSpace X] {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (x y : X) : (ratioSet r x y).Nonempty := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  exact ⟨γ r, hγ.apply_mem_ratioSet hr⟩
end RatioSets
end PaperLib.Geometry.Metric

namespace Metric
section GeodesicSeparation
variable {X : Type*} [PseudoMetricSpace X]

/-- If $d(y, z) \le d(x, y)$ in a geodesic space, there exists $w \in X$ on a geodesic from $x$ to
$y$ with $d(x, w) = d(y, z)$, $d(x, w) + d(w, y) = d(x, y)$, and $d(w, z) \le d(x, y)$. -/
theorem exists_mem_ratioSet_dist_le_of_le [TauCeti.IsGeodesicSpace X] {x y z : X}
    (h : dist y z ≤ dist x y) :
    ∃ w : X, dist x w = dist y z ∧ dist x w + dist w y = dist x y ∧
      dist w z ≤ dist x y := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · have hyz : dist y z = 0 := le_antisymm (h.trans h0.symm.le) dist_nonneg
    exact ⟨x, by simp [hyz], by simp [← h0], by linarith [dist_triangle x y z]⟩
  · obtain ⟨w, hw1, hw2⟩ := PaperLib.Geometry.Metric.ratioSet_nonempty
      ⟨div_nonneg dist_nonneg hpos.le, (div_le_one hpos).2 h⟩ x y
    have hxw : dist x w = dist y z := by rw [hw1]; exact div_mul_cancel₀ _ hpos.ne'
    exact ⟨w, hxw, by rw [hw1, hw2]; ring, by linarith [dist_triangle w y z]⟩

/-- Three-point geodesic separation: for any $x, y, z$ in a geodesic space, there exists $w \in X$
with $d(x, w) \le d(y, z)$, $d(w, z) \le d(x, y)$, and equality in at least one inequality. -/
theorem exists_geodesic_separation [TauCeti.IsGeodesicSpace X] (x y z : X) :
    ∃ w : X, dist x w ≤ dist y z ∧ dist w z ≤ dist x y ∧
      (dist x w = dist y z ∨ dist w z = dist x y) := by
  rcases le_total (dist y z) (dist x y) with h | h
  · obtain ⟨w, h1, -, h3⟩ := exists_mem_ratioSet_dist_le_of_le h; exact ⟨w, h1.le, h3, Or.inl h1⟩
  · obtain ⟨w, h1, -, h3⟩ :=
      exists_mem_ratioSet_dist_le_of_le (by simpa [dist_comm] using h : dist y x ≤ dist z y)
    rw [dist_comm z w, dist_comm y x] at h1; rw [dist_comm w x, dist_comm z y] at h3
    exact ⟨w, h3, h1.le, Or.inr h1⟩
end GeodesicSeparation
section MidpointSetMetric
variable {X : Type*} [MetricSpace X]
@[simp, grind =] lemma midpointSet_self (x : X) : midpointSet x x = {x} := by
  ext z; simp only [mem_midpointSet_iff_dist, dist_self, zero_div, mem_singleton_iff,
    dist_eq_zero, eq_comm (a := x)]; tauto

/-- In a proper metric space, every midpoint set is compact. -/
theorem isCompact_midpointSet [ProperSpace X] (x y : X) : IsCompact (midpointSet x y) :=
  (isCompact_closedBall x (dist x y / 2)).of_isClosed_subset (isClosed_midpointSet x y)
    fun _ hz ↦ by rw [mem_closedBall, dist_comm]; exact hz.dist_left.le
end MidpointSetMetric
/-! ### Three-Point and Four-Point Busemann Convexity on Subsets -/
section BusemannOn
variable {X : Type*} [PseudoMetricSpace X]
/-- Three-point Busemann midpoint inequality on $s \subseteq X$. -/
def IsBusemannOn (s : Set X) : Prop :=
  ∀ ⦃x y z m₁ m₂ : X⦄, x ∈ s → y ∈ s → z ∈ s →
    m₁ ∈ midpointSet x z → m₂ ∈ midpointSet y z → dist m₁ m₂ ≤ dist x y / 2

lemma isBusemannOn_def (s : Set X) :
    IsBusemannOn s = (∀ ⦃x y z m₁ m₂ : X⦄, x ∈ s → y ∈ s → z ∈ s →
      m₁ ∈ midpointSet x z → m₂ ∈ midpointSet y z →
      dist m₁ m₂ ≤ dist x y / 2) := by rfl

@[grind =] lemma isBusemannOn_iff {s : Set X} :
    IsBusemannOn s ↔ ∀ ⦃x y z m₁ m₂ : X⦄, x ∈ s → y ∈ s → z ∈ s →
      m₁ ∈ midpointSet x z → m₂ ∈ midpointSet y z →
      dist m₁ m₂ ≤ dist x y / 2 := by rfl

lemma IsBusemannOn.mono {s t : Set X} (hs : IsBusemannOn s) (hts : t ⊆ s) : IsBusemannOn t :=
  fun _ _ _ _ _ hx hy hz hm₁ hm₂ ↦ hs (hts hx) (hts hy) (hts hz) hm₁ hm₂

lemma IsBusemannOn.dist_le_left {s : Set X} (hs : IsBusemannOn s) {x y z m₁ m₂ : X}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hm₁ : m₁ ∈ midpointSet x z) (hm₂ : m₂ ∈ midpointSet y z) :
    dist m₁ m₂ ≤ dist x y / 2 := hs hx hy hz hm₁ hm₂

lemma IsBusemannOn.dist_le_right {s : Set X} (hs : IsBusemannOn s) {x y₁ y₂ m₁ m₂ : X}
    (hx : x ∈ s) (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s)
    (hm₁ : m₁ ∈ midpointSet x y₁) (hm₂ : m₂ ∈ midpointSet x y₂) :
    dist m₁ m₂ ≤ dist y₁ y₂ / 2 := by
  rw [midpointSet_comm] at hm₁ hm₂; exact hs hy₁ hy₂ hx hm₁ hm₂

/-- Four-point Busemann midpoint inequality on $s \subseteq X$. -/
def IsFourPointBusemannOn (s : Set X) : Prop :=
  ∀ ⦃x₁ x₂ y₁ y₂ m₁ m₂ : X⦄, x₁ ∈ s → x₂ ∈ s → y₁ ∈ s → y₂ ∈ s →
    m₁ ∈ midpointSet x₁ y₁ → m₂ ∈ midpointSet x₂ y₂ →
    dist m₁ m₂ ≤ (dist x₁ x₂ + dist y₁ y₂) / 2

lemma isFourPointBusemannOn_def (s : Set X) :
    IsFourPointBusemannOn s =
      (∀ ⦃x₁ x₂ y₁ y₂ m₁ m₂ : X⦄, x₁ ∈ s → x₂ ∈ s → y₁ ∈ s → y₂ ∈ s →
        m₁ ∈ midpointSet x₁ y₁ → m₂ ∈ midpointSet x₂ y₂ →
        dist m₁ m₂ ≤ (dist x₁ x₂ + dist y₁ y₂) / 2) := by rfl

@[grind =] lemma isFourPointBusemannOn_iff {s : Set X} :
    IsFourPointBusemannOn s ↔
      ∀ ⦃x₁ x₂ y₁ y₂ m₁ m₂ : X⦄, x₁ ∈ s → x₂ ∈ s → y₁ ∈ s → y₂ ∈ s →
        m₁ ∈ midpointSet x₁ y₁ → m₂ ∈ midpointSet x₂ y₂ →
        dist m₁ m₂ ≤ (dist x₁ x₂ + dist y₁ y₂) / 2 := by rfl

lemma IsFourPointBusemannOn.mono {s t : Set X} (hs : IsFourPointBusemannOn s) (hts : t ⊆ s) :
    IsFourPointBusemannOn t := fun _ _ _ _ _ _ hx₁ hx₂ hy₁ hy₂ hm₁ hm₂ ↦
  hs (hts hx₁) (hts hx₂) (hts hy₁) (hts hy₂) hm₁ hm₂

/-- Four-point Busemann convexity implies three-point Busemann convexity. -/
theorem IsFourPointBusemannOn.isBusemannOn {s : Set X} (hs : IsFourPointBusemannOn s) :
    IsBusemannOn s := fun _ _ _ _ _ hx hy hz hm₁ hm₂ ↦ by
  simpa only [dist_self, add_zero] using hs hx hy hz hz hm₁ hm₂

/-- If every pair in $s$ admits a midpoint in $X$, three-point implies four-point Busemann. -/
theorem IsBusemannOn.isFourPointBusemannOn {s : Set X} (hs : IsBusemannOn s)
    (hmid : ∀ u ∈ s, ∀ v ∈ s, (midpointSet u v).Nonempty) : IsFourPointBusemannOn s := by
  intro x₁ x₂ y₁ y₂ m₁ m₂ hx₁ hx₂ hy₁ hy₂ hm₁ hm₂
  obtain ⟨w, hw⟩ := hmid x₁ hx₁ y₂ hy₂
  linarith [dist_triangle m₁ w m₂, hs.dist_le_right hx₁ hy₁ hy₂ hm₁ hw,
    hs.dist_le_left hx₁ hx₂ hy₂ hw hm₂]

/-- In any geodesic space, three-point and four-point Busemann convexity coincide on every set. -/
theorem isFourPointBusemannOn_iff_isBusemannOn [TauCeti.IsGeodesicSpace X] {s : Set X} :
    IsFourPointBusemannOn s ↔ IsBusemannOn s :=
  ⟨IsFourPointBusemannOn.isBusemannOn,
    fun h ↦ h.isFourPointBusemannOn fun u _ v _ ↦ midpointSet_nonempty u v⟩

/-- In a geodesic space, any closed ball $\overline{B}(p, \delta)$ ($\delta \ge 0$) satisfying
`Metric.IsBusemannOn` is automatically midpoint-closed. -/
theorem IsBusemannOn.midpointSet_subset_closedBall [TauCeti.IsGeodesicSpace X] {p : X} {δ : ℝ}
    (hδ : 0 ≤ δ) (hB : IsBusemannOn (closedBall p δ)) {u v : X}
    (hu : u ∈ closedBall p δ) (hv : v ∈ closedBall p δ) :
    midpointSet u v ⊆ closedBall p δ := by
  intro m hm; obtain ⟨m', hm'⟩ := midpointSet_nonempty u p
  have hm'p : dist m' p ≤ δ / 2 := by
    rw [hm'.dist_right]; exact div_le_div_of_nonneg_right (mem_closedBall.1 hu) zero_le_two
  have hmm' : dist m m' ≤ δ / 2 := by
    have := hB.dist_le_right hu hv (mem_closedBall_self hδ) hm hm'
    have : dist v p ≤ δ := mem_closedBall.1 hv; linarith
  rw [mem_closedBall]; linarith [dist_triangle m m' p]

/-- On any subset carrying `Metric.IsBusemannOn`, any two points admit at most one midpoint. -/
theorem IsBusemannOn.subsingleton_midpointSet {Y : Type*} [MetricSpace Y] {s : Set Y}
    (hs : IsBusemannOn s) {x y : Y} (hx : x ∈ s) (hy : y ∈ s) :
    (midpointSet x y).Subsingleton := fun _ hm₁ _ hm₂ ↦ by
  have h := hs.dist_le_left hx hx hy hm₁ hm₂
  simp only [dist_self, zero_div] at h; exact dist_le_zero.1 h
end BusemannOn

/-! ### Global, Local, and Uniformly Local Busemann Spaces -/
section BusemannClasses
/-- A *Busemann space* is a geodesic metric space in which every pair of metric midpoints sharing
an endpoint satisfies $d(m_1, m_2) \le d(x, y) / 2$. -/
class IsBusemannSpace (X : Type*) [MetricSpace X] : Prop extends TauCeti.IsGeodesicSpace X where
  /-- Three-point Busemann midpoint convexity inequality. -/
  dist_midpoint_le : ∀ {x y z m₁ m₂ : X},
    IsMetricMidpoint z m₁ x → IsMetricMidpoint z m₂ y → dist m₁ m₂ ≤ dist x y / 2

/-- A *Busemann NPC space* is a geodesic metric space in which every point has a closed ball of
positive radius satisfying `Metric.IsBusemannOn`. -/
class IsBusemannNPCSpace (X : Type*) [MetricSpace X] : Prop extends TauCeti.IsGeodesicSpace X where
  /-- Local Busemann convexity on a closed ball around every point. -/
  exists_isBusemannOn_closedBall : ∀ p : X, ∃ δ > 0, IsBusemannOn (closedBall p δ)

/-- A *uniform Busemann NPC space* is a geodesic metric space admitting a single radius $\delta > 0$
such that `Metric.IsBusemannOn (closedBall p δ)` holds for every $p \in X$. -/
class IsUniformBusemannNPCSpace (X : Type*) [MetricSpace X] : Prop extends
    TauCeti.IsGeodesicSpace X where
  /-- Uniform radius $\delta > 0$ of local Busemann convexity across all centers $p \in X$. -/
  exists_forall_isBusemannOn_closedBall : ∃ δ > 0, ∀ p : X, IsBusemannOn (closedBall p δ)
variable {X : Type*} [MetricSpace X]
/-- Characterization of `Metric.IsBusemannSpace` via `Metric.IsBusemannOn Set.univ`. -/
theorem isBusemannSpace_iff :
    IsBusemannSpace X ↔ TauCeti.IsGeodesicSpace X ∧ IsBusemannOn (univ : Set X) :=
  ⟨fun h ↦ ⟨h.toIsGeodesicSpace, fun _ _ _ _ _ _ _ _ hm₁ hm₂ ↦
      h.dist_midpoint_le hm₁.symm hm₂.symm⟩,
    fun ⟨hgeo, hb⟩ ↦ by
      exact { toIsGeodesicSpace := hgeo, dist_midpoint_le := fun hm₁ hm₂ ↦
        hb.dist_le_right (mem_univ _) (mem_univ _) (mem_univ _) hm₁ hm₂ }⟩

/-- Characterization of `Metric.IsBusemannSpace` via `Metric.IsFourPointBusemannOn Set.univ`. -/
theorem isBusemannSpace_iff_isFourPointBusemannOn_univ :
    IsBusemannSpace X ↔ TauCeti.IsGeodesicSpace X ∧ IsFourPointBusemannOn (univ : Set X) := by
  rw [isBusemannSpace_iff]
  exact ⟨fun ⟨hg, hb⟩ ↦ ⟨hg, (@isFourPointBusemannOn_iff_isBusemannOn X _ hg univ).2 hb⟩,
    fun ⟨hg, hb⟩ ↦ ⟨hg, hb.isBusemannOn⟩⟩

theorem IsBusemannSpace.isBusemannOn [IsBusemannSpace X] (s : Set X) : IsBusemannOn s :=
  (isBusemannSpace_iff.1 ‹_›).2.mono (subset_univ s)

theorem IsBusemannSpace.isFourPointBusemannOn [IsBusemannSpace X] (s : Set X) :
    IsFourPointBusemannOn s := isFourPointBusemannOn_iff_isBusemannOn.2 (isBusemannOn s)

/-- Four-point midpoint inequality in a Busemann space. -/
theorem IsBusemannSpace.dist_midpoint_le_add_div_two [IsBusemannSpace X] {x₁ x₂ y₁ y₂ m₁ m₂ : X}
    (hm₁ : IsMetricMidpoint x₁ m₁ y₁) (hm₂ : IsMetricMidpoint x₂ m₂ y₂) :
    dist m₁ m₂ ≤ (dist x₁ x₂ + dist y₁ y₂) / 2 :=
  isFourPointBusemannOn univ (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) hm₁ hm₂

/-- Every pair of points in a Busemann space admits a unique metric midpoint. -/
theorem IsBusemannSpace.existsUnique_isMetricMidpoint [IsBusemannSpace X] (x y : X) :
    ∃! m : X, IsMetricMidpoint x m y := by
  obtain ⟨m, hm⟩ := midpointSet_nonempty x y
  exact ⟨m, hm, fun _ hm' ↦ (isBusemannOn univ).subsingleton_midpointSet (mem_univ _)
    (mem_univ _) hm' hm⟩

/-- Transport of `Metric.IsBusemannSpace` along an isometric equivalence. -/
theorem IsBusemannSpace.of_isometryEquiv {Y : Type*} [MetricSpace Y] [IsBusemannSpace X]
    (e : X ≃ᵢ Y) : IsBusemannSpace Y where
  toIsGeodesicSpace := TauCeti.IsGeodesicSpace.of_isometryEquiv e
  dist_midpoint_le hm₁ hm₂ := by
    simpa only [e.symm.dist_eq] using IsBusemannSpace.dist_midpoint_le
      (e.symm.isometry.isMetricMidpoint_iff.2 hm₁) (e.symm.isometry.isMetricMidpoint_iff.2 hm₂)

theorem _root_.IsometryEquiv.isBusemannSpace_iff {Y : Type*} [MetricSpace Y] (e : X ≃ᵢ Y) :
    IsBusemannSpace X ↔ IsBusemannSpace Y :=
  ⟨fun _ ↦ IsBusemannSpace.of_isometryEquiv e,
    fun _ ↦ IsBusemannSpace.of_isometryEquiv e.symm⟩

/-- Characterization of `Metric.IsBusemannNPCSpace`. -/
theorem isBusemannNPCSpace_iff :
    IsBusemannNPCSpace X ↔
      TauCeti.IsGeodesicSpace X ∧ ∀ p : X, ∃ δ > 0, IsBusemannOn (closedBall p δ) :=
  ⟨fun h ↦ ⟨h.toIsGeodesicSpace, h.exists_isBusemannOn_closedBall⟩, fun ⟨h1, h2⟩ ↦ by
    exact { toIsGeodesicSpace := h1, exists_isBusemannOn_closedBall := h2 }⟩

/-- Characterization of `Metric.IsUniformBusemannNPCSpace`. -/
theorem isUniformBusemannNPCSpace_iff :
    IsUniformBusemannNPCSpace X ↔
      TauCeti.IsGeodesicSpace X ∧ ∃ δ > 0, ∀ p : X, IsBusemannOn (closedBall p δ) :=
  ⟨fun h ↦ ⟨h.toIsGeodesicSpace, h.exists_forall_isBusemannOn_closedBall⟩, fun ⟨h1, h2⟩ ↦ by
    exact { toIsGeodesicSpace := h1, exists_forall_isBusemannOn_closedBall := h2 }⟩

/-- Pairwise distance characterization of `Metric.IsUniformBusemannNPCSpace`. -/
theorem isUniformBusemannNPCSpace_iff_exists_dist_le :
    IsUniformBusemannNPCSpace X ↔
      TauCeti.IsGeodesicSpace X ∧
        ∃ δ > 0, ∀ ⦃x y y' m₁ m₂ : X⦄, dist x y ≤ δ → dist x y' ≤ δ →
          m₁ ∈ midpointSet x y → m₂ ∈ midpointSet x y' →
          dist m₁ m₂ ≤ dist y y' / 2 := by
  rw [isUniformBusemannNPCSpace_iff]
  refine ⟨fun ⟨hg, δ, hδ, hB⟩ ↦ ⟨hg, δ, hδ, fun x y y' m₁ m₂ hxy hxy' hm₁ hm₂ ↦
    (hB x).dist_le_right (mem_closedBall_self hδ.le) (by rwa [mem_closedBall, dist_comm])
      (by rwa [mem_closedBall, dist_comm]) hm₁ hm₂⟩, fun ⟨hg, δ, hδ, hB⟩ ↦
    ⟨hg, δ / 2, half_pos hδ, fun p x y z m₁ m₂ hx hy hz hm₁ hm₂ ↦ ?_⟩⟩
  have hzx : dist z x ≤ δ := by linarith [dist_triangle z p x, mem_closedBall.1 hz,
    (by simpa [dist_comm] using mem_closedBall.1 hx : dist p x ≤ δ / 2)]
  have hzy : dist z y ≤ δ := by linarith [dist_triangle z p y, mem_closedBall.1 hz,
    (by simpa [dist_comm] using mem_closedBall.1 hy : dist p y ≤ δ / 2)]
  rw [midpointSet_comm] at hm₁ hm₂; exact hB hzx hzy hm₁ hm₂

/-- Every Busemann space is a uniform Busemann NPC space. -/
instance IsBusemannSpace.toIsUniformBusemannNPCSpace [IsBusemannSpace X] :
    IsUniformBusemannNPCSpace X where
  exists_forall_isBusemannOn_closedBall :=
    ⟨1, zero_lt_one, fun p ↦ IsBusemannSpace.isBusemannOn (closedBall p 1)⟩

/-- Every uniform Busemann NPC space is a Busemann NPC space. -/
instance IsUniformBusemannNPCSpace.toIsBusemannNPCSpace [IsUniformBusemannNPCSpace X] :
    IsBusemannNPCSpace X where
  exists_isBusemannOn_closedBall := by
    obtain ⟨δ, hδ, hB⟩ :=
      IsUniformBusemannNPCSpace.exists_forall_isBusemannOn_closedBall (X := X)
    exact fun p ↦ ⟨δ, hδ, hB p⟩

/-! ### Canonical Total Midpoint Operator -/
/-- Canonical total midpoint operator $m(x, y)$: chooses an element of `Metric.midpointSet x y`
when nonempty, and defaults to $x$ otherwise. -/
noncomputable def busemannMidpoint (x y : X) : X := by
  classical exact if h : (midpointSet x y).Nonempty then h.some else x

lemma busemannMidpoint_def (x y : X) :
    busemannMidpoint x y = @dite X ((midpointSet x y).Nonempty) (Classical.propDecidable _)
      (fun h ↦ h.some) (fun _ ↦ x) := by rfl

lemma busemannMidpoint_mem_midpointSet_of_nonempty {x y : X} (h : (midpointSet x y).Nonempty) :
    busemannMidpoint x y ∈ midpointSet x y := by
  rw [busemannMidpoint_def, dite_eq_left h]; exact h.some_mem

lemma busemannMidpoint_mem_midpointSet [TauCeti.IsGeodesicSpace X] (x y : X) :
    busemannMidpoint x y ∈ midpointSet x y :=
  busemannMidpoint_mem_midpointSet_of_nonempty (midpointSet_nonempty x y)

lemma isMetricMidpoint_busemannMidpoint [TauCeti.IsGeodesicSpace X] (x y : X) :
    IsMetricMidpoint x (busemannMidpoint x y) y := busemannMidpoint_mem_midpointSet x y

@[simp, grind =] lemma busemannMidpoint_self (x : X) : busemannMidpoint x x = x := by
  have h := busemannMidpoint_mem_midpointSet_of_nonempty ⟨x, isMetricMidpoint_self x⟩
  rwa [midpointSet_self, mem_singleton_iff] at h

lemma eq_busemannMidpoint_of_isMetricMidpoint [IsBusemannSpace X] {x m y : X}
    (hm : IsMetricMidpoint x m y) : m = busemannMidpoint x y :=
  (IsBusemannSpace.isBusemannOn univ).subsingleton_midpointSet (mem_univ x) (mem_univ y)
    hm (busemannMidpoint_mem_midpointSet x y)

lemma midpointSet_eq_singleton_busemannMidpoint [IsBusemannSpace X] (x y : X) :
    midpointSet x y = {busemannMidpoint x y} := by
  ext m; simp only [mem_midpointSet_iff, mem_singleton_iff]
  exact ⟨eq_busemannMidpoint_of_isMetricMidpoint,
    fun h ↦ h ▸ isMetricMidpoint_busemannMidpoint x y⟩

lemma busemannMidpoint_comm [IsBusemannSpace X] (x y : X) :
    busemannMidpoint x y = busemannMidpoint y x :=
  (eq_busemannMidpoint_of_isMetricMidpoint (isMetricMidpoint_busemannMidpoint y x).symm).symm

theorem dist_busemannMidpoint_le_left [IsBusemannSpace X] (x₁ x₂ y : X) :
    dist (busemannMidpoint x₁ y) (busemannMidpoint x₂ y) ≤ dist x₁ x₂ / 2 :=
  (IsBusemannSpace.isBusemannOn univ).dist_le_left (mem_univ _) (mem_univ _) (mem_univ _)
    (busemannMidpoint_mem_midpointSet x₁ y) (busemannMidpoint_mem_midpointSet x₂ y)

theorem dist_busemannMidpoint_le_right [IsBusemannSpace X] (x y₁ y₂ : X) :
    dist (busemannMidpoint x y₁) (busemannMidpoint x y₂) ≤ dist y₁ y₂ / 2 :=
  (IsBusemannSpace.isBusemannOn univ).dist_le_right (mem_univ _) (mem_univ _) (mem_univ _)
    (busemannMidpoint_mem_midpointSet x y₁) (busemannMidpoint_mem_midpointSet x y₂)

theorem dist_busemannMidpoint_le_add_div_two [IsBusemannSpace X] (x₁ x₂ y₁ y₂ : X) :
    dist (busemannMidpoint x₁ y₁) (busemannMidpoint x₂ y₂) ≤ (dist x₁ x₂ + dist y₁ y₂) / 2 :=
  IsBusemannSpace.dist_midpoint_le_add_div_two
    (isMetricMidpoint_busemannMidpoint x₁ y₁) (isMetricMidpoint_busemannMidpoint x₂ y₂)

/-- `x ↦ Metric.busemannMidpoint x y` is $\frac{1}{2}$-Lipschitz in a Busemann space. -/
theorem lipschitzWith_busemannMidpoint_left [IsBusemannSpace X] (y : X) :
    LipschitzWith (1 / 2) (fun x ↦ busemannMidpoint x y) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    simpa [NNReal.coe_div, div_eq_inv_mul] using dist_busemannMidpoint_le_left x₁ x₂ y

/-- `y ↦ Metric.busemannMidpoint x y` is $\frac{1}{2}$-Lipschitz in a Busemann space. -/
theorem lipschitzWith_busemannMidpoint_right [IsBusemannSpace X] (x : X) :
    LipschitzWith (1 / 2) (fun y ↦ busemannMidpoint x y) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    simpa [NNReal.coe_div, div_eq_inv_mul] using dist_busemannMidpoint_le_right x y₁ y₂

/-! ### Geodesic Distance Convexity and Global/Local Uniqueness -/
/-- In a Busemann space, $t \mapsto d(\gamma_1(t), \gamma_2(t))$ is convex on $[0, 1]$. -/
theorem _root_.TauCeti.IsGeodesicSegment.convexOn_dist_of_isBusemannSpace [IsBusemannSpace X]
    {γ₁ γ₂ : ℝ → X} {x₁ y₁ x₂ y₂ : X}
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x₁ y₁) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x₂ y₂) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ dist (γ₁ t) (γ₂ t)) := by
  have hcont : ContinuousOn (fun t ↦ dist (γ₁ t) (γ₂ t)) (Icc 0 1) :=
    continuous_dist.comp_continuousOn (hγ₁.continuousOn.prodMk hγ₂.continuousOn)
  exact TauCeti.convexOn_of_midpoint (convex_Icc 0 1) hcont.upperSemicontinuousOn
    fun _ hs _ ht ↦ IsBusemannSpace.dist_midpoint_le_add_div_two
      (isMetricMidpoint_iff.2
        ⟨hγ₁.dist_apply_apply_midpoint hs ht, hγ₁.dist_apply_midpoint_apply hs ht⟩)
      (isMetricMidpoint_iff.2
        ⟨hγ₂.dist_apply_apply_midpoint hs ht, hγ₂.dist_apply_midpoint_apply hs ht⟩)

/-- Linear distance convexity along geodesic segments in a Busemann space. -/
theorem _root_.TauCeti.IsGeodesicSegment.dist_le_convex_comb [IsBusemannSpace X]
    {γ₁ γ₂ : ℝ → X} {x₁ y₁ x₂ y₂ : X}
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x₁ y₁) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x₂ y₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ₁ t) (γ₂ t) ≤ (1 - t) * dist x₁ x₂ + t * dist y₁ y₂ := by
  have h := (hγ₁.convexOn_dist_of_isBusemannSpace hγ₂).2 (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, hγ₁.source, hγ₁.target,
    hγ₂.source, hγ₂.target] using h

/-- In a Busemann space, minimizing geodesic segments with the same endpoints agree on $[0, 1]$. -/
theorem _root_.TauCeti.IsGeodesicSegment.eqOn_of_isBusemannSpace [IsBusemannSpace X]
    {γ₁ γ₂ : ℝ → X} {x y : X}
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y) :
    EqOn γ₁ γ₂ (Icc 0 1) := fun _ ht ↦ by
  have h := hγ₁.dist_le_convex_comb hγ₂ ht
  simp only [dist_self, mul_zero, add_zero] at h; exact dist_le_zero.1 h

/-- Every closed ball in a Busemann space is geodesically convex. -/
theorem isGeodesicallyConvex_closedBall_of_isBusemannSpace [IsBusemannSpace X] (p : X) (r : ℝ) :
    IsGeodesicallyConvex (closedBall p r) := by
  rw [isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht
  have h := hγ.dist_le_convex_comb (TauCeti.isGeodesicSegment_const p) ht
  have hx' : dist x p ≤ r := mem_closedBall.1 hx; have hy' : dist y p ≤ r := mem_closedBall.1 hy
  rw [mem_closedBall]; nlinarith [ht.1, ht.2]

/-- Local midpoint uniqueness on a closed ball carrying `Metric.IsBusemannOn`. -/
theorem IsBusemannOn.existsUnique_isMetricMidpoint_closedBall [TauCeti.IsGeodesicSpace X]
    {p : X} {δ : ℝ} (hB : IsBusemannOn (closedBall p δ)) {x y : X}
    (hx : x ∈ closedBall p δ) (hy : y ∈ closedBall p δ) : ∃! m : X, IsMetricMidpoint x m y := by
  obtain ⟨m, hm⟩ := midpointSet_nonempty x y
  exact ⟨m, hm, fun _ hm' ↦ hB.subsingleton_midpointSet hx hy hm' hm⟩

/-- Local geodesic uniqueness on a closed ball $\overline{B}(p, \delta)$ ($\delta \ge 0$)
carrying `Metric.IsBusemannOn`. -/
theorem IsBusemannOn.eqOn_Icc_of_isGeodesicSegment_closedBall [TauCeti.IsGeodesicSpace X]
    {p : X} {δ : ℝ} (hδ : 0 ≤ δ) (hB : IsBusemannOn (closedBall p δ))
    {γ₁ γ₂ : ℝ → X} {x y : X} (hx : x ∈ closedBall p δ) (hy : y ∈ closedBall p δ)
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y) :
    EqOn γ₁ γ₂ (Icc 0 1) := by
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ₁ t ∈ closedBall p δ ∧ γ₁ t = γ₂ t}
  have hS : IsClosed S := by
    rw [show S = (Icc 0 1 ∩ γ₁ ⁻¹' closedBall p δ) ∩
        (Icc 0 1 ∩ (fun t ↦ dist (γ₁ t) (γ₂ t)) ⁻¹' {0}) by ext t; simp [S, dist_eq_zero]]
    exact (hγ₁.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBall).inter
      ((continuous_dist.comp_continuousOn (hγ₁.continuousOn.prodMk hγ₂.continuousOn))
        |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  have h0 : (0 : ℝ) ∈ S := ⟨left_mem_Icc.2 zero_le_one, by simpa [hγ₁.source] using hx,
    hγ₁.source.trans hγ₂.source.symm⟩
  have h1 : (1 : ℝ) ∈ S := ⟨right_mem_Icc.2 zero_le_one, by simpa [hγ₁.target] using hy,
    hγ₁.target.trans hγ₂.target.symm⟩
  have hmid {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) : (u + v) / 2 ∈ S := by
    have hmid_eq : (u + v) / 2 = midpoint ℝ u v := by
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]; ring
    have hm₁ : γ₁ (midpoint ℝ u v) ∈ midpointSet (γ₁ u) (γ₁ v) := mem_midpointSet_iff_dist.2
      ⟨hγ₁.dist_apply_apply_midpoint hu.1 hv.1, hγ₁.dist_apply_midpoint_apply hu.1 hv.1⟩
    have hm₂ : γ₂ (midpoint ℝ u v) ∈ midpointSet (γ₁ u) (γ₁ v) := by
      rw [hu.2.2, hv.2.2]; exact mem_midpointSet_iff_dist.2
        ⟨hγ₂.dist_apply_apply_midpoint hu.1 hv.1, hγ₂.dist_apply_midpoint_apply hu.1 hv.1⟩
    exact ⟨⟨by linarith [hu.1.1, hv.1.1], by linarith [hu.1.2, hv.1.2]⟩,
      hmid_eq ▸ hB.midpointSet_subset_closedBall hδ hu.2.1 hv.2.1 hm₁,
      hmid_eq ▸ hB.subsingleton_midpointSet hu.2.1 hv.2.1 hm₁ hm₂⟩
  intro t ht; by_contra hne
  have htS : t ∉ S := fun h ↦ hne h.2.2
  have ha := (hS.inter isClosed_Iic).csSup_mem ⟨0, h0, ht.1⟩ ⟨t, fun _ h ↦ h.2⟩
  have hb := (hS.inter isClosed_Ici).csInf_mem ⟨1, h1, ht.2⟩ ⟨t, fun _ h ↦ h.2⟩
  set a := sSup (S ∩ Iic t); set b := sInf (S ∩ Ici t)
  have hat : a < t := lt_of_le_of_ne ha.2 fun h ↦ htS (h ▸ ha.1)
  have htb : t < b := lt_of_le_of_ne hb.2 fun h ↦ htS (h.symm ▸ hb.1)
  rcases le_total ((a + b) / 2) t with hmt | htm
  · linarith [le_csSup (⟨t, fun _ h ↦ h.2⟩ : BddAbove (S ∩ Iic t)) ⟨hmid ha.1 hb.1, hmt⟩]
  · linarith [csInf_le (⟨t, fun _ h ↦ h.2⟩ : BddBelow (S ∩ Ici t)) ⟨hmid ha.1 hb.1, htm⟩]
end BusemannClasses

/-! ### Strictly Convex Normed Spaces, $\ell^p$, and $L^p$ -/
section StrictlyConvexModels
/-- Every strictly convex real normed space is a Busemann space. -/
instance _root_.NormedSpace.instIsBusemannSpaceOfStrictConvexSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E] : IsBusemannSpace E where
  toIsGeodesicSpace := TauCeti.instIsGeodesicSpace
  dist_midpoint_le hm₁ hm₂ := by
    obtain rfl := eq_midpoint_of_dist_eq_half hm₁.dist_left hm₁.dist_right
    obtain rfl := eq_midpoint_of_dist_eq_half hm₂.dist_left hm₂.dist_right
    rw [dist_eq_norm, dist_eq_norm, midpoint_eq_smul_add, midpoint_eq_smul_add,
      ← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp [invOf_eq_inv, div_eq_inv_mul]

/-- In a strictly convex normed space, `Metric.busemannMidpoint` coincides with `midpoint ℝ`. -/
theorem busemannMidpoint_eq_midpoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] (x y : E) : busemannMidpoint x y = midpoint ℝ x y :=
  (eq_busemannMidpoint_of_isMetricMidpoint (isMetricMidpoint_iff.2 <| by
    simp [dist_left_midpoint, dist_midpoint_right, div_eq_inv_mul])).symm

/-- Finite $\ell^p$ spaces `PiLp p (fun _ : ι ↦ E)` are strictly convex for $1 < p < \infty$. -/
theorem _root_.PiLp.strictConvexSpace {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) : StrictConvexSpace ℝ (PiLp p (fun _ : ι ↦ E)) := by
  refine StrictConvexSpace.of_norm_add_ne_two fun f g hf hg hfg h2 ↦ hfg ?_
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq
  have hsp (u : PiLp p (fun _ : ι ↦ E)) : ∑ i : ι, ‖u i‖ ^ p.toReal = ‖u‖ ^ p.toReal := by
    rw [PiLp.norm_eq_sum hq0, one_div,
      Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ ↦ by positivity) hq0.ne']
  have hmid : ‖(2⁻¹ : ℝ) • (f + g)‖ = 1 := by
    rw [norm_smul, h2, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hconv := TauCeti.strictConvexOn_norm_rpow (E := E) hq
  have hle_pt (i : ι) :
      ‖((2⁻¹ : ℝ) • (f + g)) i‖ ^ p.toReal ≤ 2⁻¹ * ‖f i‖ ^ p.toReal + 2⁻¹ * ‖g i‖ ^ p.toReal := by
    simpa only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] using
      hconv.convexOn.2 (mem_univ (f i)) (mem_univ (g i)) (by norm_num) (by norm_num) (by norm_num)
  have heq_pt := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle_pt i).1 <| by
    rw [hsp, hmid, Real.one_rpow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsp, hsp, hf, hg, Real.one_rpow]; norm_num
  ext i; by_contra hne
  have hlt := hconv.2 (mem_univ (f i)) (mem_univ (g i)) hne (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hpt := heq_pt i (Finset.mem_univ i)
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] at hpt hlt; linarith

/-- Finite $\ell^p$ spaces `PiLp p (fun _ : ι ↦ E)` are Busemann spaces for $1 < p < \infty$. -/
theorem _root_.PiLp.isBusemannSpace {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) : IsBusemannSpace (PiLp p (fun _ : ι ↦ E)) :=
  let _ := PiLp.strictConvexSpace (ι := ι) (E := E) hp hp_top
  NormedSpace.instIsBusemannSpaceOfStrictConvexSpace

/-- Bochner $L^p(\mu; E)$ spaces are Busemann spaces for $1 < p < \infty$. -/
theorem _root_.MeasureTheory.Lp.isBusemannSpace {α E : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    IsBusemannSpace (MeasureTheory.Lp E p μ) :=
  let _ := MeasureTheory.Lp.strictConvexSpace (μ := μ) (E := E) hp hp_top
  NormedSpace.instIsBusemannSpaceOfStrictConvexSpace
end StrictlyConvexModels

/-! ### $\mathrm{CAT}(0)$ Spaces, Hyperbolic Spaces, and Metric Trees -/
section CATZeroAndTrees
/-- Every $\mathrm{CAT}(0)$ metric space is a Busemann space. -/
theorem _root_.TauCeti.IsCATZeroSpace.toIsBusemannSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] : IsBusemannSpace X where
  toIsGeodesicSpace := inferInstance
  dist_midpoint_le {x y z m₁ m₂} hm₁ hm₂ := by
    obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment z x
    obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment z y
    have heq {w m : X} {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ z w)
        (hm : IsMetricMidpoint z m w) : m = γ (1 / 2) := by
      have hcn := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half hm.dist_left hm.dist_right
        (γ (1 / 2))
      rw [dist_comm (γ (1 / 2)) z, hγ.isMetricMidpoint_apply_half.dist_left,
        hγ.isMetricMidpoint_apply_half.dist_right] at hcn
      exact (dist_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm
    rw [heq hγ₁ hm₁, heq hγ₂ hm₂]
    simpa [div_eq_inv_mul] using hγ₁.dist_le_add hγ₂ (t := 1 / 2) ⟨by norm_num, by norm_num⟩

/-- Arbitrary-dimensional real hyperbolic spaces `HyperboloidSpace E` are Busemann. -/
theorem _root_.HyperboloidSpace.isBusemannSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsBusemannSpace (HyperboloidSpace E) :=
  TauCeti.IsCATZeroSpace.toIsBusemannSpace

/-- Every metric tree ($\mathbb{R}$-tree) is a $\mathrm{CAT}(0)$ metric space. -/
theorem IsRealTree.toIsCATZeroSpace {T : Type*} [MetricSpace T] [IsRealTree T] :
    TauCeti.IsCATZeroSpace T where
  toIsGeodesicSpace := inferInstance
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    have hgp := IsRealTree.min_le_gromovProduct m x z y
    rw [show gromovProduct m x y = 0 by rw [gromovProduct_eq, dist_comm m x, hx, hy]; ring,
      min_le_iff] at hgp
    have hstep {a b : T} (ha : dist a m = dist a b / 2) (hb : dist m b = dist a b / 2)
        (h : gromovProduct m a z ≤ 0) :
        dist z m ^ 2 ≤ (dist z a ^ 2 + dist z b ^ 2) / 2 - dist a b ^ 2 / 4 := by
      rw [gromovProduct_eq, dist_comm m a, ha, dist_comm m z, dist_comm a z] at h
      have h1 := dist_triangle z b m; have h2 := dist_triangle m z b
      rw [dist_comm b m, hb] at h1; rw [dist_comm m z, hb] at h2
      nlinarith [dist_nonneg (x := z) (y := a), dist_nonneg (x := z) (y := b),
        dist_nonneg (x := z) (y := m), dist_nonneg (x := a) (y := b)]
    rcases hgp with hxz | hzy
    · exact hstep hx hy hxz
    · rw [add_comm (dist z x ^ 2), dist_comm x y]
      exact hstep (by rwa [dist_comm y m, dist_comm y x]) (by rwa [dist_comm m x, dist_comm y x])
        (by rwa [gromovProduct_comm])

/-- Every metric tree ($\mathbb{R}$-tree) is a Busemann space. -/
theorem IsRealTree.toIsBusemannSpace {T : Type*} [MetricSpace T] [IsRealTree T] :
    IsBusemannSpace T :=
  let _ := IsRealTree.toIsCATZeroSpace (T := T)
  TauCeti.IsCATZeroSpace.toIsBusemannSpace

/-- Tripod distance degeneration in a metric tree. -/
theorem IsRealTree.dist_add_dist_eq_or_dist_add_dist_eq {T : Type*} [MetricSpace T] [IsRealTree T]
    {x y p : T} (hp : dist x p + dist p y = dist x y) (z : T) :
    dist x p + dist p z = dist x z ∨ dist z p + dist p y = dist z y := by
  have hgp := IsRealTree.min_le_gromovProduct p x z y
  rw [show gromovProduct p x y = 0 by rw [gromovProduct_eq, dist_comm p x]; linarith,
    min_le_iff] at hgp
  rcases hgp with h | h
  · rw [gromovProduct_eq, dist_comm p x] at h
    exact Or.inl (le_antisymm (by linarith) (dist_triangle x p z))
  · rw [gromovProduct_eq, dist_comm p z] at h
    exact Or.inr (le_antisymm (by linarith) (dist_triangle z p y))

/-- Geodesic triangle degeneration (0-slimness) in a metric tree. -/
theorem IsRealTree.mem_geodesic_union_of_isGeodesicSegment {T : Type*} [MetricSpace T]
    [IsRealTree T] {γxy γxz γzy : ℝ → T} {x y z : T}
    (hxy : TauCeti.IsGeodesicSegment γxy x y) (hxz : TauCeti.IsGeodesicSegment γxz x z)
    (hzy : TauCeti.IsGeodesicSegment γzy z y) :
    γxy '' Icc 0 1 ⊆ γxz '' Icc 0 1 ∪ γzy '' Icc 0 1 := by
  let _ := IsRealTree.toIsCATZeroSpace (T := T)
  have hmem {a b p : T} {γ : ℝ → T} (hγ : TauCeti.IsGeodesicSegment γ a b)
      (hp : dist a p + dist p b = dist a b) : p ∈ γ '' Icc 0 1 := by
    rcases eq_or_lt_of_le (dist_nonneg (x := a) (y := b)) with h0 | hpos
    · exact ⟨0, left_mem_Icc.2 zero_le_one, hγ.source.trans (dist_eq_zero.1
        (le_antisymm (by linarith [dist_nonneg (x := p) (y := b)]) dist_nonneg))⟩
    · set s : ℝ := dist a p / dist a b
      have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg dist_nonneg hpos.le,
        (div_le_one hpos).2 (by linarith [dist_nonneg (x := p) (y := b)])⟩
      have hcn := hγ.dist_sq_le p hs
      rw [show (1 - s) * dist p a ^ 2 + s * dist p b ^ 2 - s * (1 - s) * dist a b ^ 2 = 0 by
        rw [dist_comm p a]; simp only [s]; field_simp [hpos.ne']; rw [← hp]; ring] at hcn
      exact ⟨s, hs, (dist_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hcn (sq_nonneg _)))).symm⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (IsRealTree.dist_add_dist_eq_or_dist_add_dist_eq (by
    rw [hxy.dist_source_apply ht, hxy.dist_apply_target ht]; ring) z).imp (hmem hxz) (hmem hzy)
end CATZeroAndTrees

/-! ### $\ell^2$ Products of Busemann and Uniform Busemann NPC Spaces -/
section WithLpTwoProd
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
/-- Explicit square-root distance formula on the $\ell^2$ product `WithLp 2 (X × Y)`. -/
theorem _root_.WithLp.prod_dist_two_eq_sqrt (u v : WithLp 2 (X × Y)) :
    dist u v = Real.sqrt (dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow] using
    WithLp.prod_dist_eq_add (p := 2) (by norm_num) u v

/-- Coordinatewise characterization of metric midpoints in `WithLp 2 (X × Y)`. -/
theorem _root_.WithLp.isMetricMidpoint_two_iff {x m y : WithLp 2 (X × Y)} :
    IsMetricMidpoint x m y ↔
      IsMetricMidpoint x.fst m.fst y.fst ∧ IsMetricMidpoint x.snd m.snd y.snd := by
  rw [isMetricMidpoint_iff, isMetricMidpoint_iff, isMetricMidpoint_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ?_⟩
  · have hsq {u v : WithLp 2 (X × Y)} (h : dist u v = dist x y / 2) :
        dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2 =
          (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) / 4 := by
      have h' := congr_arg (fun r : ℝ ↦ r ^ 2) h
      rw [WithLp.prod_dist_two_eq_sqrt, WithLp.prod_dist_two_eq_sqrt, div_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h'; linarith
    have hc1 := pow_le_pow_left₀ dist_nonneg (dist_triangle x.fst m.fst y.fst) 2
    have hc2 := pow_le_pow_left₀ dist_nonneg (dist_triangle x.snd m.snd y.snd) 2
    have hsum : 2 * (dist x.fst m.fst ^ 2 + dist m.fst y.fst ^ 2) +
        2 * (dist x.snd m.snd ^ 2 + dist m.snd y.snd ^ 2) =
        dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by linarith [hsq h1, hsq h2]
    have hmid {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : c ≤ a + b)
        (hle : 2 * (a ^ 2 + b ^ 2) ≤ c ^ 2) : a = c / 2 ∧ b = c / 2 :=
      ⟨by nlinarith [sq_nonneg (a - b)], by nlinarith [sq_nonneg (a - b)]⟩
    exact ⟨hmid dist_nonneg dist_nonneg dist_nonneg (dist_triangle x.fst m.fst y.fst)
        (by nlinarith [sq_nonneg (dist x.snd m.snd - dist m.snd y.snd)]),
      hmid dist_nonneg dist_nonneg dist_nonneg (dist_triangle x.snd m.snd y.snd)
        (by nlinarith [sq_nonneg (dist x.fst m.fst - dist m.fst y.fst)])⟩
  · rw [WithLp.prod_dist_two_eq_sqrt, WithLp.prod_dist_two_eq_sqrt, WithLp.prod_dist_two_eq_sqrt,
      h1, h2, h3, h4, show ∀ a b : ℝ, (a / 2) ^ 2 + (b / 2) ^ 2 = (1 / 2) ^ 2 * (a ^ 2 + b ^ 2) by
        intro a b; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    constructor <;> ring

lemma _root_.WithLp.mem_midpointSet_two_iff {x m y : WithLp 2 (X × Y)} :
    m ∈ midpointSet x y ↔ m.fst ∈ midpointSet x.fst y.fst ∧ m.snd ∈ midpointSet x.snd y.snd :=
  WithLp.isMetricMidpoint_two_iff

/-- The $\ell^2$ product of two geodesic spaces is a geodesic space. -/
instance _root_.WithLp.instIsGeodesicSpaceTwo [TauCeti.IsGeodesicSpace X]
    [TauCeti.IsGeodesicSpace Y] : TauCeti.IsGeodesicSpace (WithLp 2 (X × Y)) where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x.fst y.fst
    obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x.snd y.snd
    refine ⟨fun t ↦ WithLp.toLp 2 (γ₁ t, γ₂ t),
      (WithLp.equiv 2 (X × Y)).injective (Prod.ext hγ₁.source hγ₂.source),
      (WithLp.equiv 2 (X × Y)).injective (Prod.ext hγ₁.target hγ₂.target), fun s hs t ht ↦ ?_⟩
    rw [WithLp.prod_dist_two_eq_sqrt, WithLp.prod_dist_two_eq_sqrt, WithLp.toLp_fst,
      WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd, hγ₁.dist_eq s hs t ht,
      hγ₂.dist_eq s hs t ht, show (|s - t| * dist x.fst y.fst) ^ 2 +
        (|s - t| * dist x.snd y.snd) ^ 2 = |s - t| ^ 2 * (dist x.fst y.fst ^ 2 +
        dist x.snd y.snd ^ 2) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

/-- Product stability of `Metric.IsBusemannOn` on rectangles in `WithLp 2 (X × Y)`. -/
theorem IsBusemannOn.withLp_two_prod {s : Set X} {t : Set Y}
    (hs : IsBusemannOn s) (ht : IsBusemannOn t) :
    IsBusemannOn (WithLp.ofLp ⁻¹' (s ×ˢ t) : Set (WithLp 2 (X × Y))) := by
  intro x y z m₁ m₂ hx hy hz hm₁ hm₂
  rw [WithLp.mem_midpointSet_two_iff] at hm₁ hm₂
  have hsq1 := pow_le_pow_left₀ dist_nonneg (hs hx.1 hy.1 hz.1 hm₁.1 hm₂.1) 2
  have hsq2 := pow_le_pow_left₀ dist_nonneg (ht hx.2 hy.2 hz.2 hm₁.2 hm₂.2) 2
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd] at hsq1 hsq2
  rw [WithLp.prod_dist_two_eq_sqrt, WithLp.prod_dist_two_eq_sqrt]
  refine (Real.sqrt_le_sqrt (y := (1 / 2 : ℝ) ^ 2 * (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2))
    (by linarith)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring

/-- The $\ell^2$ product of two Busemann spaces is a Busemann space. -/
instance _root_.WithLp.instIsBusemannSpaceTwo [IsBusemannSpace X] [IsBusemannSpace Y] :
    IsBusemannSpace (WithLp 2 (X × Y)) := by
  rw [isBusemannSpace_iff]; refine ⟨inferInstance, ?_⟩
  simpa [univ_prod_univ] using (IsBusemannSpace.isBusemannOn (univ : Set X)).withLp_two_prod
    (IsBusemannSpace.isBusemannOn (univ : Set Y))

/-- The $\ell^2$ product of two uniform Busemann NPC spaces is a uniform Busemann NPC space. -/
instance _root_.WithLp.instIsUniformBusemannNPCSpaceTwo [IsUniformBusemannNPCSpace X]
    [IsUniformBusemannNPCSpace Y] : IsUniformBusemannNPCSpace (WithLp 2 (X × Y)) where
  exists_forall_isBusemannOn_closedBall := by
    obtain ⟨δ₁, hδ₁, hB₁⟩ :=
      IsUniformBusemannNPCSpace.exists_forall_isBusemannOn_closedBall (X := X)
    obtain ⟨δ₂, hδ₂, hB₂⟩ :=
      IsUniformBusemannNPCSpace.exists_forall_isBusemannOn_closedBall (X := Y)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p ↦ ((hB₁ p.fst).withLp_two_prod (hB₂ p.snd)).mono
      fun u hu ↦ ⟨(WithLp.dist_fst_le u p).trans ((mem_closedBall.1 hu).trans (min_le_left _ _)),
        (WithLp.dist_snd_le u p).trans ((mem_closedBall.1 hu).trans (min_le_right _ _))⟩⟩

/-- The $\ell^2$ product of two Busemann NPC spaces is a Busemann NPC space. -/
instance _root_.WithLp.instIsBusemannNPCSpaceTwo [IsBusemannNPCSpace X] [IsBusemannNPCSpace Y] :
    IsBusemannNPCSpace (WithLp 2 (X × Y)) where
  exists_isBusemannOn_closedBall p := by
    obtain ⟨δ₁, hδ₁, hB₁⟩ := IsBusemannNPCSpace.exists_isBusemannOn_closedBall p.fst
    obtain ⟨δ₂, hδ₂, hB₂⟩ := IsBusemannNPCSpace.exists_isBusemannOn_closedBall p.snd
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (hB₁.withLp_two_prod hB₂).mono
      fun u hu ↦ ⟨(WithLp.dist_fst_le u p).trans ((mem_closedBall.1 hu).trans (min_le_left _ _)),
        (WithLp.dist_snd_le u p).trans ((mem_closedBall.1 hu).trans (min_le_right _ _))⟩⟩
end WithLpTwoProd

/-! ### Flat Torus `AddCircle T`, Flat Cylinder, and $\ell^1$ Plane Witnesses -/
section AddCircleAndCylinder
private lemma addCircle_dist_coe_le_abs (T a b : ℝ) :
    dist (a : AddCircle T) (b : AddCircle T) ≤ |a - b| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [AddCircle.norm_eq_of_zero]
  · rw [AddCircle.norm_eq]
    simpa only [Int.cast_zero, sub_zero, ← abs_mul,
      show (T⁻¹ * (a - b) - ↑(round (T⁻¹ * (a - b)))) * T =
        a - b - ↑(round (T⁻¹ * (a - b))) * T by field_simp [hT],
      show T⁻¹ * (a - b) * T = a - b by field_simp [hT]] using
      mul_le_mul_of_nonneg_right (round_le (T⁻¹ * (a - b)) 0) (abs_nonneg T)

private lemma addCircle_dist_coe_eq_abs_of_le {T : ℝ} (hT : T ≠ 0) {a b : ℝ}
    (h : |a - b| ≤ |T| / 2) : dist (a : AddCircle T) (b : AddCircle T) = |a - b| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_coe_eq_abs_iff T hT]; exact h

/-- Lifting $y \in \mathrm{AddCircle}\ T$ to a closest real representative from $\theta_1$. -/
theorem _root_.AddCircle.exists_rep_sub_eq_dist {T : ℝ} (θ₁ : ℝ) (y : AddCircle T) :
    ∃ θ₂ : ℝ, (θ₂ : AddCircle T) = y ∧ |θ₂ - θ₁| = dist (θ₁ : AddCircle T) y := by
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (y - (θ₁ : AddCircle T))
  rcases eq_or_ne T 0 with rfl | hT
  · exact ⟨θ₁ + u, by rw [QuotientAddGroup.mk_add, hu, add_sub_cancel],
      by rw [dist_comm, dist_eq_norm, ← hu, AddCircle.norm_eq_of_zero, add_sub_cancel_left]⟩
  · refine ⟨θ₁ + (u - round (T⁻¹ * u) * T), ?_, by
      rw [dist_comm, dist_eq_norm, ← hu, AddCircle.norm_eq, add_sub_cancel_left]⟩
    have hδ : ((u - round (T⁻¹ * u) * T : ℝ) : AddCircle T) = (u : AddCircle T) := by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      exact ⟨round (T⁻¹ * u), by simp [zsmul_eq_mul]⟩
    rw [QuotientAddGroup.mk_add, hδ, hu, add_sub_cancel]

/-- Every flat circle `AddCircle T` is a geodesic metric space. -/
instance _root_.AddCircle.instIsGeodesicSpace (T : ℝ) :
    TauCeti.IsGeodesicSpace (AddCircle T) where
  exists_isGeodesicSegment x y := by
    obtain ⟨θ₁, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨θ₂, rfl, hdist⟩ := AddCircle.exists_rep_sub_eq_dist θ₁ y
    refine ⟨fun t ↦ ((θ₁ + t * (θ₂ - θ₁) : ℝ) : AddCircle T),
      TauCeti.isGeodesicSegment_of_dist_le (by simp) (by simp) fun s _ t _ hst ↦
        (addCircle_dist_coe_le_abs T _ _).trans_eq ?_⟩
    rw [show θ₁ + s * (θ₂ - θ₁) - (θ₁ + t * (θ₂ - θ₁)) = -(t - s) * (θ₂ - θ₁) by ring,
      abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hst), hdist]

private lemma addCircle_eq_coe_avg_of_lt {T : ℝ} (hT : T ≠ 0) {a b : ℝ}
    (hab : |a - b| < |T| / 2) {m : AddCircle T}
    (hm : m ∈ midpointSet (a : AddCircle T) (b : AddCircle T)) :
    m = (((a + b) / 2 : ℝ) : AddCircle T) := by
  obtain ⟨c, rfl, hca⟩ := AddCircle.exists_rep_sub_eq_dist a m
  have hd_ab := addCircle_dist_coe_eq_abs_of_le hT hab.le
  have h1 : |c - a| = |a - b| / 2 := by rw [hca, hm.dist_left, hd_ab]
  have hcb_le : |c - b| ≤ |T| / 2 := by
    have htri : |c - b| ≤ |c - a| + |a - b| := by
      simpa [sub_add_sub_cancel] using abs_add_le (c - a) (a - b)
    by_contra! hgt; set n : ℤ := round (T⁻¹ * (c - b))
    have h2 : |c - b - n * T| = |a - b| / 2 := by
      rw [← (by rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq] :
        dist (c : AddCircle T) (b : AddCircle T) = |c - b - n * T|), hm.dist_right, hd_ab]
    rcases eq_or_ne n 0 with hn0 | hn0
    · simp only [hn0, Int.cast_zero, zero_mul, sub_zero] at h2; linarith
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have hnt : |T| ≤ |(n : ℝ) * T| := by rw [abs_mul]; nlinarith [abs_pos.2 hT]
      linarith [show |(n : ℝ) * T| - |c - b| ≤ |c - b - n * T| by
        simpa only [abs_sub_comm ((n : ℝ) * T) (c - b)] using
          abs_sub_abs_le_abs_sub ((n : ℝ) * T) (c - b)]
  have h2 : |c - b| = |a - b| / 2 := by
    rw [← addCircle_dist_coe_eq_abs_of_le hT hcb_le, hm.dist_right, hd_ab]
  rw [show c = (a + b) / 2 by
    have hsq : (c - a) ^ 2 = (c - b) ^ 2 := by rw [← sq_abs (c - a), ← sq_abs (c - b), h1, h2]
    rcases eq_or_ne a b with rfl | hab'
    · linarith [show c - a = 0 by simpa using h1]
    · have hmul : (a - b) * (2 * c - a - b) = 0 := by linarith
      linarith [(mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hab')]]

private lemma addCircle_dist_midpoint_eq {T : ℝ} (hT : T ≠ 0) {x y y' m m' : AddCircle T}
    (hxy : dist x y ≤ |T| / 4) (hxy' : dist x y' ≤ |T| / 4)
    (hm : m ∈ midpointSet x y) (hm' : m' ∈ midpointSet x y') : dist m m' = dist y y' / 2 := by
  obtain ⟨θ₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨θ₂, rfl, hd₂⟩ := AddCircle.exists_rep_sub_eq_dist θ₁ y
  obtain ⟨θ₃, rfl, hd₃⟩ := AddCircle.exists_rep_sub_eq_dist θ₁ y'
  have hTpos : 0 < |T| := abs_pos.2 hT
  have h23 : |θ₂ - θ₃| ≤ |T| / 2 := by
    have htri : |θ₂ - θ₃| ≤ |θ₂ - θ₁| + |θ₃ - θ₁| := by
      simpa only [sub_sub_sub_cancel_right] using abs_sub (θ₂ - θ₁) (θ₃ - θ₁)
    linarith
  have hmd : (θ₁ + θ₂) / 2 - (θ₁ + θ₃) / 2 = (θ₂ - θ₃) / 2 := by ring
  rw [addCircle_eq_coe_avg_of_lt hT (by rw [abs_sub_comm, hd₂]; linarith) hm,
    addCircle_eq_coe_avg_of_lt hT (by rw [abs_sub_comm, hd₃]; linarith) hm',
    addCircle_dist_coe_eq_abs_of_le hT
      (by rw [hmd, abs_div, abs_two]; linarith [abs_nonneg (θ₂ - θ₃)]),
    addCircle_dist_coe_eq_abs_of_le hT h23, hmd, abs_div, abs_two]

/-- On `AddCircle T` ($T \ne 0$), every closed ball of radius $\delta < |T| / 4$ satisfies
`Metric.IsBusemannOn`. -/
theorem _root_.AddCircle.isBusemannOn_closedBall {T : ℝ} (hT : T ≠ 0) (p : AddCircle T)
    {δ : ℝ} (hδ : δ < |T| / 4) : IsBusemannOn (closedBall p δ) := by
  obtain ⟨p₀, rfl⟩ := QuotientAddGroup.mk_surjective p
  intro x y z m₁ m₂ hx hy hz hm₁ hm₂
  obtain ⟨x₀, rfl, hxp⟩ := AddCircle.exists_rep_sub_eq_dist p₀ x
  obtain ⟨y₀, rfl, hyp⟩ := AddCircle.exists_rep_sub_eq_dist p₀ y
  obtain ⟨z₀, rfl, hzp⟩ := AddCircle.exists_rep_sub_eq_dist p₀ z
  rw [mem_closedBall, dist_comm] at hx hy hz
  have htri (a b : ℝ) : |a - b| ≤ |a - p₀| + |b - p₀| := by
    simpa only [sub_sub_sub_cancel_right] using abs_sub (a - p₀) (b - p₀)
  rw [addCircle_eq_coe_avg_of_lt hT (by linarith [htri x₀ z₀]) hm₁,
    addCircle_eq_coe_avg_of_lt hT (by linarith [htri y₀ z₀]) hm₂,
    addCircle_dist_coe_eq_abs_of_le hT (a := x₀) (b := y₀) (by linarith [htri x₀ y₀])]
  exact (addCircle_dist_coe_le_abs T _ _).trans_eq <| by
    rw [show (x₀ + z₀) / 2 - (y₀ + z₀) / 2 = (x₀ - y₀) / 2 by ring, abs_div, abs_two]

/-- Every flat circle `AddCircle T` ($T \ne 0$) is a uniform Busemann NPC space. -/
theorem _root_.AddCircle.isUniformBusemannNPCSpace {T : ℝ} (hT : T ≠ 0) :
    IsUniformBusemannNPCSpace (AddCircle T) where
  exists_forall_isBusemannOn_closedBall :=
    ⟨|T| / 8, by positivity, fun p ↦ AddCircle.isBusemannOn_closedBall hT p (by
      have := abs_pos.2 hT; linarith)⟩

/-- Typeclass instance: `AddCircle T` with $0 < T$ is a uniform Busemann NPC space. -/
instance _root_.AddCircle.instIsUniformBusemannNPCSpace (T : ℝ) [Fact (0 < T)] :
    IsUniformBusemannNPCSpace (AddCircle T) :=
  AddCircle.isUniformBusemannNPCSpace (Fact.out : 0 < T).ne'

private lemma addCircle_midpointSet_zero_half {T : ℝ} (hT : T ≠ 0) :
    midpointSet (0 : AddCircle T) (↑(T / 2) : AddCircle T) =
      {(↑(T / 4) : AddCircle T), (↑(3 * T / 4) : AddCircle T)} ∧
      (↑(T / 4) : AddCircle T) ≠ (↑(3 * T / 4) : AddCircle T) := by
  have hTpos : 0 < |T| := abs_pos.2 hT
  have hd0 : dist (0 : AddCircle T) (↑(T / 2) : AddCircle T) = |T| / 2 := by
    rw [dist_zero_left, AddCircle.norm_half_period_eq]
  have h3eq : (↑(3 * T / 4) : AddCircle T) = (↑(-(T / 4)) : AddCircle T) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]; exact ⟨-1, by simp; ring⟩
  have habs4 : |T / 4| = |T| / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine ⟨Set.ext fun w ↦ ?_, fun heq ↦ ?_⟩
  · simp only [mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · obtain ⟨z₀, rfl, hdist⟩ := AddCircle.exists_rep_sub_eq_dist 0 w
      rw [sub_zero, QuotientAddGroup.mk_zero] at hdist
      have habs : |z₀| = |T| / 4 := by have := hw.dist_left; rw [← hdist, hd0] at this; linarith
      rcases (abs_eq (by positivity)).1 habs with hz | hz <;> rcases le_or_gt 0 T with hT0 | hT0
      · exact Or.inl (by rw [hz, abs_of_nonneg hT0])
      · exact Or.inr (by rw [hz, abs_of_neg hT0, neg_div, h3eq])
      · exact Or.inr (by rw [hz, abs_of_nonneg hT0, h3eq])
      · exact Or.inl (by rw [hz, abs_of_neg hT0, neg_div, neg_neg])
    · have hd (a b : ℝ) (hab : |a - b| = |T| / 4) :
          dist (a : AddCircle T) (b : AddCircle T) = |T| / 2 / 2 := by
        rw [addCircle_dist_coe_eq_abs_of_le hT (by linarith), hab]; ring
      rintro (rfl | rfl) <;> rw [mem_midpointSet_iff_dist, hd0]
      · exact ⟨by simpa using hd 0 (T / 4) (by rw [zero_sub, abs_neg, habs4]),
          hd (T / 4) (T / 2) (by rw [show T / 4 - T / 2 = -(T / 4) by ring, abs_neg, habs4])⟩
      · exact ⟨by rw [h3eq]; simpa using hd 0 (-(T / 4)) (by rw [sub_neg_eq_add, zero_add, habs4]),
          hd (3 * T / 4) (T / 2) (by rw [show 3 * T / 4 - T / 2 = T / 4 by ring, habs4])⟩
  · have hsub : T / 4 - 3 * T / 4 = -(T / 2) := by ring
    have hd := addCircle_dist_coe_eq_abs_of_le hT (a := T / 4) (b := 3 * T / 4)
      (by rw [hsub, abs_neg, abs_div, abs_two])
    rw [heq, dist_self, hsub, abs_neg, abs_div, abs_two] at hd; linarith

/-- `AddCircle T` ($T \ne 0$) is not a Busemann space. -/
theorem _root_.AddCircle.not_isBusemannSpace {T : ℝ} (hT : T ≠ 0) :
    ¬ IsBusemannSpace (AddCircle T) := fun _ ↦ by
  obtain ⟨hset, hne⟩ := addCircle_midpointSet_zero_half hT
  have hsub := (IsBusemannSpace.isBusemannOn univ).subsingleton_midpointSet
    (mem_univ (0 : AddCircle T)) (mem_univ (↑(T / 2) : AddCircle T))
  rw [hset] at hsub; exact hne (hsub (mem_insert _ _) (mem_insert_of_mem _ rfl))

/-- Upper bound for the intrinsic distance on the flat cylinder for any winding number $n$. -/
theorem _root_.AddCircle.dist_cylinder_le_sqrt (θ₁ θ₂ x₃ y₃ : ℝ) (n : ℤ) :
    dist (WithLp.toLp 2 ((θ₁ : AddCircle (2 * Real.pi)), x₃))
      (WithLp.toLp 2 ((θ₂ : AddCircle (2 * Real.pi)), y₃)) ≤
        Real.sqrt ((θ₂ - θ₁ + 2 * Real.pi * n) ^ 2 + (y₃ - x₃) ^ 2) := by
  rw [WithLp.prod_dist_two_eq_sqrt, WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.toLp_snd, dist_comm x₃ y₃, Real.dist_eq, sq_abs]
  have hcoe : ((θ₂ + n * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) =
      (θ₂ : AddCircle (2 * Real.pi)) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]; exact ⟨-n, by simp [zsmul_eq_mul]⟩
  have hfst : dist (θ₁ : AddCircle (2 * Real.pi)) (θ₂ : AddCircle (2 * Real.pi)) ≤
      |θ₂ - θ₁ + 2 * Real.pi * n| := by
    rw [← hcoe, dist_comm]; exact (addCircle_dist_coe_le_abs (2 * Real.pi) _ _).trans_eq
      (by congr 1; ring)
  have hsq1 := pow_le_pow_left₀ dist_nonneg hfst 2; rw [sq_abs] at hsq1
  exact Real.sqrt_le_sqrt (by linarith)

/-- Minimizing-integer attainment for the flat cylinder distance. -/
theorem _root_.AddCircle.exists_int_dist_cylinder_eq_sqrt (θ₁ θ₂ x₃ y₃ : ℝ) :
    ∃ n : ℤ,
      dist (WithLp.toLp 2 ((θ₁ : AddCircle (2 * Real.pi)), x₃))
        (WithLp.toLp 2 ((θ₂ : AddCircle (2 * Real.pi)), y₃)) =
          Real.sqrt ((θ₂ - θ₁ + 2 * Real.pi * n) ^ 2 + (y₃ - x₃) ^ 2) := by
  obtain ⟨y₀, hy₀, hdist⟩ := AddCircle.exists_rep_sub_eq_dist θ₁ (θ₂ : AddCircle (2 * Real.pi))
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hy₀.symm)
  rw [zsmul_eq_mul] at hn
  exact ⟨n, by rw [WithLp.prod_dist_two_eq_sqrt, WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.toLp_snd, ← hdist, sq_abs, dist_comm x₃ y₃, Real.dist_eq, sq_abs,
    show y₀ - θ₁ = θ₂ - θ₁ + 2 * Real.pi * n by linarith]⟩

/-- Exact local Busemann equality on the flat cylinder at scale $\pi / 2$. -/
theorem _root_.AddCircle.dist_midpoint_cylinder_eq
    {x y y' z z' : WithLp 2 (AddCircle (2 * Real.pi) × ℝ)}
    (hxy : dist x y ≤ Real.pi / 2) (hxy' : dist x y' ≤ Real.pi / 2)
    (hz : z ∈ midpointSet x y) (hz' : z' ∈ midpointSet x y') : dist z z' = dist y y' / 2 := by
  rw [WithLp.mem_midpointSet_two_iff] at hz hz'
  have h2pi : |2 * Real.pi| / 4 = Real.pi / 2 := by
    rw [abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]; ring
  have hdf := addCircle_dist_midpoint_eq (mul_ne_zero two_ne_zero Real.pi_pos.ne')
    ((WithLp.dist_fst_le x y).trans (hxy.trans_eq h2pi.symm))
    ((WithLp.dist_fst_le x y').trans (hxy'.trans_eq h2pi.symm)) hz.1 hz'.1
  have hrm {a b c : ℝ} (h : c ∈ midpointSet a b) : c = (a + b) / 2 := by
    simpa [midpoint_eq_smul_add, invOf_eq_inv, div_eq_inv_mul] using
      eq_midpoint_of_dist_eq_half h.dist_left h.dist_right
  have hds : dist z.snd z'.snd = dist y.snd y'.snd / 2 := by
    rw [hrm hz.2, hrm hz'.2, Real.dist_eq, Real.dist_eq,
      show (x.snd + y.snd) / 2 - (x.snd + y'.snd) / 2 = (y.snd - y'.snd) / 2 by ring,
      abs_div, abs_two]
  rw [WithLp.prod_dist_two_eq_sqrt, WithLp.prod_dist_two_eq_sqrt, hdf, hds,
    show (dist y.fst y'.fst / 2) ^ 2 + (dist y.snd y'.snd / 2) ^ 2 =
      (1 / 2 : ℝ) ^ 2 * (dist y.fst y'.fst ^ 2 + dist y.snd y'.snd ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring

/-- The flat cylinder `WithLp 2 (AddCircle (2 * Real.pi) × ℝ)` is a uniform Busemann NPC space. -/
theorem _root_.AddCircle.isUniformBusemannNPCSpace_cylinder :
    IsUniformBusemannNPCSpace (WithLp 2 (AddCircle (2 * Real.pi) × ℝ)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨mul_pos zero_lt_two Real.pi_pos⟩; infer_instance

/-- On the flat cylinder, $M((\bar 0, 0), (\bar\pi, 0)) =
\{(\overline{\pi / 2}, 0), (\overline{3\pi / 2}, 0)\}$. -/
theorem _root_.AddCircle.midpointSet_cylinder_zero_pi :
    midpointSet (WithLp.toLp 2 ((0 : AddCircle (2 * Real.pi)), (0 : ℝ)))
      (WithLp.toLp 2 ((↑Real.pi : AddCircle (2 * Real.pi)), (0 : ℝ))) =
        {WithLp.toLp 2 ((↑(Real.pi / 2) : AddCircle (2 * Real.pi)), (0 : ℝ)),
          WithLp.toLp 2 ((↑(3 * Real.pi / 2) : AddCircle (2 * Real.pi)), (0 : ℝ))} := by
  have hset := (addCircle_midpointSet_zero_half (mul_ne_zero two_ne_zero Real.pi_pos.ne')).1
  rw [show 2 * Real.pi / 2 = Real.pi by ring, show 2 * Real.pi / 4 = Real.pi / 2 by ring,
    show 3 * (2 * Real.pi) / 4 = 3 * Real.pi / 2 by ring] at hset
  ext w; simp only [WithLp.mem_midpointSet_two_iff, WithLp.toLp_fst, WithLp.toLp_snd, hset,
    midpointSet_self, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.imp (fun h ↦ (WithLp.equiv 2 _).injective (Prod.ext h h2))
    (fun h ↦ (WithLp.equiv 2 _).injective (Prod.ext h h2)), by rintro (rfl | rfl) <;> simp⟩

/-- The flat cylinder `WithLp 2 (AddCircle (2 * Real.pi) × ℝ)` is not a Busemann space. -/
theorem _root_.AddCircle.not_isBusemannSpace_cylinder :
    ¬ IsBusemannSpace (WithLp 2 (AddCircle (2 * Real.pi) × ℝ)) := fun _ ↦ by
  have hne := (addCircle_midpointSet_zero_half (mul_ne_zero two_ne_zero Real.pi_pos.ne')).2
  rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring,
    show 3 * (2 * Real.pi) / 4 = 3 * Real.pi / 2 by ring] at hne
  have hsub := (IsBusemannSpace.isBusemannOn univ).subsingleton_midpointSet
    (mem_univ (WithLp.toLp 2 ((0 : AddCircle (2 * Real.pi)), (0 : ℝ))))
    (mem_univ (WithLp.toLp 2 ((↑Real.pi : AddCircle (2 * Real.pi)), (0 : ℝ))))
  rw [AddCircle.midpointSet_cylinder_zero_pi] at hsub
  exact hne (congr_arg WithLp.fst (hsub (mem_insert _ _) (mem_insert_of_mem _ rfl)))

/-- The $\ell^1$ plane `WithLp 1 (ℝ × ℝ)` is not even a local Busemann NPC space. -/
theorem not_isBusemannNPCSpace_withLp_one_prod_real :
    ¬ IsBusemannNPCSpace (WithLp 1 (ℝ × ℝ)) := fun hNPC ↦ by
  obtain ⟨δ, hδ, hB⟩ := hNPC.exists_isBusemannOn_closedBall 0
  set r : ℝ := δ / 2; have hr : 0 < r := half_pos hδ
  have hd1 (u v : WithLp 1 (ℝ × ℝ)) : dist u v = |u.fst - v.fst| + |u.snd - v.snd| := by
    simpa [Real.dist_eq] using WithLp.prod_dist_eq_add (p := 1) (by norm_num) u v
  set x : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (0, 0); set y : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (r, r)
  have hx : x ∈ closedBall (0 : WithLp 1 (ℝ × ℝ)) δ := by rw [mem_closedBall, hd1]; simp [x, hδ.le]
  have hy : y ∈ closedBall (0 : WithLp 1 (ℝ × ℝ)) δ := by
    rw [mem_closedBall, hd1]; simp [y, abs_of_pos hr, r]
  have hm (u : WithLp 1 (ℝ × ℝ)) (hu : u = WithLp.toLp 1 (r, 0) ∨ u = WithLp.toLp 1 (0, r)) :
      u ∈ midpointSet x y := by
    rcases hu with rfl | rfl <;> rw [mem_midpointSet_iff_dist, hd1, hd1, hd1] <;>
      · simp only [x, y, WithLp.toLp_fst, WithLp.toLp_snd, zero_sub, sub_self, abs_zero, abs_neg,
          abs_of_pos hr, add_zero, zero_add]; constructor <;> ring
  linarith [show r = 0 from congr_arg WithLp.fst
    (hB.subsingleton_midpointSet hx hy (hm _ (Or.inl rfl)) (hm _ (Or.inr rfl)))]
end AddCircleAndCylinder
end Metric
