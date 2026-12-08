module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import TauCeti.Analysis.PDE.Spectrum.Interval

/-!
# Polytopal Cell and Facet Geometry Helpers for HHO Meshes

Auxiliary Euclidean geometry lemmas supporting `PaperLib.NumericalAnalysis.HybridHighOrder.Mesh`:

* Orthogonal open boxes (`TauCeti.polyhedronBox`): half-space representation
  `polyhedronBox_exists_openPolyhedron`, exact Euclidean diameter `diam_polyhedronBox`, inscribed
  ball inclusion `ball_subset_polyhedronBox`, and frontier characterization
  `mem_frontier_polyhedronBox_iff` / `frontier_rect2D`.
* 1D open intervals (`TauCeti.PDE.intervalDomain`): exact diameter `diam_intervalDomain` and
  frontier `frontier_intervalDomain`.
* 2D axis-aligned closed edge segments `verticalSegment2D` and `horizontalSegment2D`:
  nonemptiness, boundedness, and exact Euclidean diameters.
* 2D open thin rhombus `thinRhombusDomain ε = {(x, y) ∈ ℝ² | ε |x| + |y| < ε}` (`0 < ε ≤ 1`):
  exact cell diameter `2` and exact facet diameters `√(1 + ε²)`.
-/

@[expose] public section

noncomputable section

open TopologicalSpace
open scoped RealInnerProductSpace Pointwise

namespace HybridHighOrder

/-! ### 1. Orthogonal Boxes, Intervals, and 2D Segments -/

section BoxAndSegmentGeometry

/-- Every `d`-dimensional orthogonal open box `TauCeti.polyhedronBox a b` is cut out by `2 * d`
strict half-spaces indexed by `Fin (d + d)`. -/
theorem polyhedronBox_exists_openPolyhedron {d : ℕ} (a b : Fin d → ℝ) :
    ∃ (n : ℕ) (ν : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℝ),
      (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) =
        TauCeti.openPolyhedron ν c := by
  refine ⟨d + d, TauCeti.polyhedronBoxNormal ∘ finSumFinEquiv.symm,
    TauCeti.polyhedronBoxThreshold a b ∘ finSumFinEquiv.symm, ?_⟩
  rw [← TauCeti.openPolyhedron_polyhedronBox]
  ext x
  simp only [TauCeti.mem_openPolyhedron_iff, Function.comp_apply]
  exact ⟨fun h i ↦ h (finSumFinEquiv.symm i), fun h s ↦ by simpa using h (finSumFinEquiv s)⟩

/-- Exact Euclidean diameter of a nonempty `d`-dimensional open orthogonal box
`TauCeti.polyhedronBox a b`. -/
theorem diam_polyhedronBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ m, a m < b m) :
    Metric.diam (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) =
      Real.sqrt (∑ m : Fin d, (b m - a m) ^ 2) := by
  set S : ℝ := Real.sqrt (∑ m : Fin d, (b m - a m) ^ 2)
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le hS_nonneg fun x hx y hy ↦ ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun m _ ↦ ?_)
    have hxm := hx m
    have hym := hy m
    have habs : |x m - y m| ≤ b m - a m := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  · by_cases hS0 : S = 0
    · rw [hS0]; exact Metric.diam_nonneg
    have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    by_contra hlt
    push Not at hlt
    set D : ℝ := Metric.diam (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d)))
    set t : ℝ := min (1 / 4) ((S - D) / (4 * S))
    have htpos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have ht_lt_half : t < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun m ↦ a m + t * (b m - a m)
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun m ↦ b m - t * (b m - a m)
    have hx : x ∈ (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
      intro m
      have hba : 0 < b m - a m := sub_pos.mpr (hab m)
      change a m < a m + t * (b m - a m) ∧ a m + t * (b m - a m) < b m
      constructor <;> nlinarith
    have hy : y ∈ (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
      intro m
      have hba : 0 < b m - a m := sub_pos.mpr (hab m)
      change a m < b m - t * (b m - a m) ∧ b m - t * (b m - a m) < b m
      constructor <;> nlinarith
    have hdist_le : dist y x ≤ D :=
      Metric.dist_le_diam_of_mem (TauCeti.isBounded_polyhedronBox a b) hy hx
    have hdist_eq : dist y x = (1 - 2 * t) * S := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsub : ∑ m : Fin d, ‖(y - x) m‖ ^ 2 =
          (1 - 2 * t) ^ 2 * ∑ m : Fin d, (b m - a m) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hba : 0 ≤ b m - a m := (sub_pos.mpr (hab m)).le
        have h12 : 0 ≤ 1 - 2 * t := by linarith
        have hcoord : (y - x) m = (1 - 2 * t) * (b m - a m) := by
          change (b m - t * (b m - a m)) - (a m + t * (b m - a m)) = (1 - 2 * t) * (b m - a m)
          ring
        rw [hcoord, Real.norm_of_nonneg (mul_nonneg h12 hba), mul_pow]
      rw [hsub, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have ht_le : t ≤ (S - D) / (4 * S) := min_le_right _ _
    have h2tS : 2 * t * S ≤ (S - D) / 2 := by
      have := mul_le_mul_of_nonneg_right ht_le (by positivity : 0 ≤ 2 * S)
      have hcancel : (S - D) / (4 * S) * (2 * S) = (S - D) / 2 := by
        field_simp [hSpos.ne']; ring
      linarith
    linarith

/-- Any open Euclidean ball centered at the midpoint of `TauCeti.polyhedronBox a b` with radius at
most half every side length lies inside `TauCeti.polyhedronBox a b`. -/
theorem ball_subset_polyhedronBox {d : ℕ} {a b : Fin d → ℝ} {r : ℝ}
    (hr : ∀ m, r ≤ (b m - a m) / 2) :
    Metric.ball (WithLp.toLp 2 fun m ↦ (a m + b m) / 2) r ⊆
      (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
  intro y hy m
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hcoord : ‖(y - WithLp.toLp 2 fun k ↦ (a k + b k) / 2) m‖ < r :=
    (PiLp.norm_apply_le _ m).trans_lt hy
  rw [Real.norm_eq_abs] at hcoord
  have habs : |y m - (a m + b m) / 2| < (b m - a m) / 2 := hcoord.trans_le (hr m)
  rw [abs_lt] at habs
  exact ⟨by linarith, by linarith⟩

/-- Coordinate characterization of the topological frontier of a nonempty open orthogonal box
`TauCeti.polyhedronBox a b`. -/
theorem mem_frontier_polyhedronBox_iff {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ m, a m < b m)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ frontier (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) ↔
      (∀ m, a m ≤ x m ∧ x m ≤ b m) ∧ ∃ m, x m = a m ∨ x m = b m := by
  rw [← TauCeti.openPolyhedron_polyhedronBox,
    TauCeti.frontier_openPolyhedron_eq_iUnion_polyhedronFacet]
  have hne : (TauCeti.openPolyhedron (TauCeti.polyhedronBoxNormal (ι := Fin d))
      (TauCeti.polyhedronBoxThreshold a b)).Nonempty := by
    rw [TauCeti.openPolyhedron_polyhedronBox]
    exact TauCeti.nonempty_polyhedronBox hab
  simp only [Set.mem_iUnion, TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne,
    Set.mem_inter_iff, TauCeti.mem_closedPolyhedron_iff, TauCeti.mem_polyhedronHyperplane_iff,
    Sum.forall, Sum.exists, TauCeti.polyhedronBoxNormal_inl, TauCeti.polyhedronBoxNormal_inr,
    TauCeti.polyhedronBoxThreshold_inl, TauCeti.polyhedronBoxThreshold_inr,
    EuclideanSpace.inner_single_right, inner_neg_right, one_mul, neg_le_neg_iff, neg_inj]
  constructor
  · rintro (⟨m, ⟨hupper, hlower⟩, hm⟩ | ⟨m, ⟨hupper, hlower⟩, hm⟩)
    · exact ⟨fun k ↦ ⟨hlower k, hupper k⟩, m, Or.inr hm⟩
    · exact ⟨fun k ↦ ⟨hlower k, hupper k⟩, m, Or.inl hm⟩
  · rintro ⟨hbounds, m, hma | hmb⟩
    · exact Or.inr ⟨m, ⟨fun k ↦ (hbounds k).2, fun k ↦ (hbounds k).1⟩, hma⟩
    · exact Or.inl ⟨m, ⟨fun k ↦ (hbounds k).2, fun k ↦ (hbounds k).1⟩, hmb⟩

/-- Closed vertical line segment `{x₀} × [y₀, y₁]` in `ℝ²`. -/
def verticalSegment2D (x₀ y₀ y₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 = x₀ ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₁}

/-- Closed horizontal line segment `[x₀, x₁] × {y₀}` in `ℝ²`. -/
def horizontalSegment2D (x₀ x₁ y₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ p 1 = y₀}

/-- Evaluation of `Fin.cases a (fun _ ↦ b)` on `1 : Fin 2`. -/
theorem fin_cases_two_one {α : Type*} (a b : α) :
    (Fin.cases a (fun _ ↦ b) : Fin 2 → α) 1 = b := rfl

/-- A vertical segment `{x₀} × [y₀, y₁]` is nonempty when `y₀ ≤ y₁`. -/
theorem nonempty_verticalSegment2D {x₀ y₀ y₁ : ℝ} (hy : y₀ ≤ y₁) :
    (verticalSegment2D x₀ y₀ y₁).Nonempty :=
  ⟨WithLp.toLp 2 ![x₀, y₀], ⟨rfl, le_rfl, hy⟩⟩

/-- Every vertical segment `{x₀} × [y₀, y₁]` is bounded in `ℝ²`. -/
theorem isBounded_verticalSegment2D (x₀ y₀ y₁ : ℝ) :
    Bornology.IsBounded (verticalSegment2D x₀ y₀ y₁) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨|x₀| + (|y₀| + |y₁|), fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hp1 : |p 1| ≤ |y₀| + |y₁| := abs_le.mpr
    ⟨by linarith [neg_abs_le y₀, abs_nonneg y₁, hp.2.1],
     by linarith [abs_nonneg y₀, le_abs_self y₁, hp.2.2]⟩
  have hsq : ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 ≤ (|x₀| + (|y₀| + |y₁|)) ^ 2 := by
    rw [hp.1, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |p 1| ^ 2 ≤ (|y₀| + |y₁|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp1 2
    nlinarith [abs_nonneg x₀, abs_nonneg y₀, abs_nonneg y₁]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Exact Euclidean diameter of the vertical segment `{x₀} × [y₀, y₁]`. -/
theorem diam_verticalSegment2D {x₀ y₀ y₁ : ℝ} (hy : y₀ ≤ y₁) :
    Metric.diam (verticalSegment2D x₀ y₀ y₁) = y₁ - y₀ := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hy) fun p hp q hq ↦ ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : (p - q) 0 = 0 := by change p 0 - q 0 = 0; rw [hp.1, hq.1, sub_self]
    have h1 : |p 1 - q 1| ≤ y₁ - y₀ :=
      abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩
    simpa [h0, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using h1
  · let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, y₀]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, y₁]
    have hle := Metric.dist_le_diam_of_mem (isBounded_verticalSegment2D x₀ y₀ y₁)
      (x := q) (y := p) ⟨rfl, hy, le_rfl⟩ ⟨rfl, le_rfl, hy⟩
    have hdist : dist q p = y₁ - y₀ := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (q - p) 0 = 0 := by change x₀ - x₀ = 0; ring
      have h1 : (q - p) 1 = y₁ - y₀ := rfl
      rw [h0, h1, norm_zero, zero_pow two_ne_zero, zero_add,
        Real.norm_of_nonneg (sub_nonneg.mpr hy), Real.sqrt_sq (sub_nonneg.mpr hy)]
    linarith

/-- A horizontal segment `[x₀, x₁] × {y₀}` is nonempty when `x₀ ≤ x₁`. -/
theorem nonempty_horizontalSegment2D {x₀ x₁ y₀ : ℝ} (hx : x₀ ≤ x₁) :
    (horizontalSegment2D x₀ x₁ y₀).Nonempty :=
  ⟨WithLp.toLp 2 ![x₀, y₀], ⟨le_rfl, hx, rfl⟩⟩

/-- Every horizontal segment `[x₀, x₁] × {y₀}` is bounded in `ℝ²`. -/
theorem isBounded_horizontalSegment2D (x₀ x₁ y₀ : ℝ) :
    Bornology.IsBounded (horizontalSegment2D x₀ x₁ y₀) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨(|x₀| + |x₁|) + |y₀|, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hp0 : |p 0| ≤ |x₀| + |x₁| := abs_le.mpr
    ⟨by linarith [neg_abs_le x₀, abs_nonneg x₁, hp.1],
     by linarith [abs_nonneg x₀, le_abs_self x₁, hp.2.1]⟩
  have hsq : ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 ≤ ((|x₀| + |x₁|) + |y₀|) ^ 2 := by
    rw [hp.2.2, Real.norm_eq_abs, Real.norm_eq_abs]
    have h0 : |p 0| ^ 2 ≤ (|x₀| + |x₁|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp0 2
    nlinarith [abs_nonneg x₀, abs_nonneg x₁, abs_nonneg y₀]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Exact Euclidean diameter of the horizontal segment `[x₀, x₁] × {y₀}`. -/
theorem diam_horizontalSegment2D {x₀ x₁ y₀ : ℝ} (hx : x₀ ≤ x₁) :
    Metric.diam (horizontalSegment2D x₀ x₁ y₀) = x₁ - x₀ := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hx) fun p hp q hq ↦ ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h1 : (p - q) 1 = 0 := by change p 1 - q 1 = 0; rw [hp.2.2, hq.2.2, sub_self]
    have h0 : |p 0 - q 0| ≤ x₁ - x₀ :=
      abs_le.mpr ⟨by linarith [hp.1, hq.2.1], by linarith [hp.2.1, hq.1]⟩
    simpa [h1, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using h0
  · let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, y₀]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, y₀]
    have hle := Metric.dist_le_diam_of_mem (isBounded_horizontalSegment2D x₀ x₁ y₀)
      (x := q) (y := p) ⟨hx, le_rfl, rfl⟩ ⟨le_rfl, hx, rfl⟩
    have hdist : dist q p = x₁ - x₀ := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (q - p) 0 = x₁ - x₀ := rfl
      have h1 : (q - p) 1 = 0 := by change y₀ - y₀ = 0; ring
      rw [h0, h1, norm_zero, zero_pow two_ne_zero, add_zero,
        Real.norm_of_nonneg (sub_nonneg.mpr hx), Real.sqrt_sq (sub_nonneg.mpr hx)]
    linarith

/-- Frontier decomposition of a 2D open rectangle `(a₀, b₀) × (a₁, b₁)` into its four closed
boundary segments. -/
theorem frontier_rect2D {a₀ b₀ a₁ b₁ : ℝ} (hx : a₀ < b₀) (hy : a₁ < b₁) :
    frontier (TauCeti.polyhedronBox (Fin.cases a₀ (fun _ ↦ a₁) : Fin 2 → ℝ)
      (Fin.cases b₀ (fun _ ↦ b₁) : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2))) =
      verticalSegment2D a₀ a₁ b₁ ∪ verticalSegment2D b₀ a₁ b₁ ∪
        horizontalSegment2D a₀ b₀ a₁ ∪ horizontalSegment2D a₀ b₀ b₁ := by
  have hab : ∀ m : Fin 2, (Fin.cases a₀ (fun _ ↦ a₁) m : ℝ) < Fin.cases b₀ (fun _ ↦ b₁) m := by
    intro m; fin_cases m <;> [exact hx; exact hy]
  ext p
  rw [mem_frontier_polyhedronBox_iff hab]
  simp only [Fin.forall_fin_two, Fin.exists_fin_two, Fin.cases_zero, fin_cases_two_one,
    Set.mem_union, verticalSegment2D, horizontalSegment2D, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, (h0 | h0) | (h1 | h1)⟩
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h1l, h1u⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h0, h1l, h1u⟩))
    · exact Or.inl (Or.inr ⟨h0l, h0u, h1⟩)
    · exact Or.inr ⟨h0l, h0u, h1⟩
  · rintro (((⟨h0, h1l, h1u⟩ | ⟨h0, h1l, h1u⟩) | ⟨h0l, h0u, h1⟩) | ⟨h0l, h0u, h1⟩)
    · exact ⟨⟨⟨h0.ge, h0.le.trans hx.le⟩, h1l, h1u⟩, Or.inl (Or.inl h0)⟩
    · exact ⟨⟨⟨hx.le.trans h0.ge, h0.le⟩, h1l, h1u⟩, Or.inl (Or.inr h0)⟩
    · exact ⟨⟨⟨h0l, h0u⟩, h1.ge, h1.le.trans hy.le⟩, Or.inr (Or.inl h1)⟩
    · exact ⟨⟨⟨h0l, h0u⟩, hy.le.trans h1.ge, h1.le⟩, Or.inr (Or.inr h1)⟩

/-- Identification of `TauCeti.PDE.intervalDomain a b` with `TauCeti.polyhedronBox`. -/
theorem intervalDomain_eq_polyhedronBox (a b : ℝ) :
    TauCeti.PDE.intervalDomain a b =
      TauCeti.polyhedronBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) := by
  ext x; simp [TauCeti.PDE.mem_intervalDomain, Set.mem_Ioo]

/-- Identification of `TauCeti.PDE.intervalDomain a b` with `TauCeti.openPolyhedronOpens`. -/
theorem intervalDomain_eq_openPolyhedronOpens (a b : ℝ) :
    TauCeti.PDE.intervalDomain a b =
      TauCeti.openPolyhedronOpens (TauCeti.polyhedronBoxNormal (ι := Fin 1))
        (TauCeti.polyhedronBoxThreshold (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) := by
  rw [intervalDomain_eq_polyhedronBox, TauCeti.openPolyhedronOpens_polyhedronBox]

/-- Exact Euclidean diameter of a nonempty 1D open interval domain `(a, b)`. -/
theorem diam_intervalDomain {a b : ℝ} (hab : a < b) :
    Metric.diam (TauCeti.PDE.intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) = b - a := by
  rw [intervalDomain_eq_polyhedronBox, diam_polyhedronBox (fun _ ↦ hab), Fin.sum_univ_one,
    Real.sqrt_sq (sub_nonneg.mpr hab.le)]

/-- Exact topological frontier of a nonempty 1D open interval domain `(a, b)`. -/
theorem frontier_intervalDomain {a b : ℝ} (hab : a < b) :
    frontier (TauCeti.PDE.intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) =
      {WithLp.toLp 2 fun _ : Fin 1 ↦ a} ∪ {WithLp.toLp 2 fun _ : Fin 1 ↦ b} := by
  rw [intervalDomain_eq_polyhedronBox]
  ext x
  rw [mem_frontier_polyhedronBox_iff (fun _ ↦ hab)]
  simp only [Set.mem_union, Set.mem_singleton_iff, Fin.forall_fin_one, Fin.exists_fin_one]
  constructor
  · rintro ⟨_, hxa | hxb⟩
    · left; ext m; fin_cases m; exact hxa
    · right; ext m; fin_cases m; exact hxb
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, hab.le⟩, Or.inl rfl⟩
    · exact ⟨⟨hab.le, le_rfl⟩, Or.inr rfl⟩

end BoxAndSegmentGeometry

/-! ### 2. 2D Open Thin Rhombus Geometry -/

section ThinRhombusGeometry

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Outer normal vectors `(±ε, ±1)` cutting out the open rhombus
`{(x, y) ∈ ℝ² | ε |x| + |y| < ε}`. -/
def thinRhombusNormal (ε : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![ε, (1 : ℝ)]
  | 1 => WithLp.toLp 2 ![ε, (-1 : ℝ)]
  | 2 => WithLp.toLp 2 ![-ε, (1 : ℝ)]
  | 3 => WithLp.toLp 2 ![-ε, (-1 : ℝ)]

/-- Constant threshold `ε` for the four bounding half-spaces of the open rhombus
`{(x, y) ∈ ℝ² | ε |x| + |y| < ε}`. -/
def thinRhombusThreshold (ε : ℝ) : Fin 4 → ℝ := fun _ ↦ ε

/-- Open rhombus domain `{(x, y) ∈ ℝ² | ε |x| + |y| < ε}` realized via
`TauCeti.openPolyhedronOpens`. -/
def thinRhombusDomain (ε : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.openPolyhedronOpens (thinRhombusNormal ε) (thinRhombusThreshold ε)

private lemma inner_thinRhombusNormal (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, thinRhombusNormal ε 0⟫ = p 0 * ε + p 1 ∧
      ⟪p, thinRhombusNormal ε 1⟫ = p 0 * ε - p 1 ∧
      ⟪p, thinRhombusNormal ε 2⟫ = -(p 0 * ε) + p 1 ∧
      ⟪p, thinRhombusNormal ε 3⟫ = -(p 0 * ε) - p 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    thinRhombusNormal, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Membership characterization `p ∈ thinRhombusDomain ε ↔ ε |p 0| + |p 1| < ε` for `0 ≤ ε`. -/
theorem mem_thinRhombusDomain_iff {ε : ℝ} (hε : 0 ≤ ε) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (thinRhombusDomain ε : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ε * |p 0| + |p 1| < ε := by
  change p ∈ TauCeti.openPolyhedron (thinRhombusNormal ε) (thinRhombusThreshold ε) ↔ _
  rw [TauCeti.mem_openPolyhedron_iff, forall_fin_four]
  obtain ⟨h0, h1, h2, h3⟩ := inner_thinRhombusNormal ε p
  simp only [thinRhombusThreshold, h0, h1, h2, h3]
  rcases le_total 0 (p 0) with hx | hx <;> rcases le_total 0 (p 1) with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    constructor <;> intro h <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;> nlinarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]
    constructor <;> intro h <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;> nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    constructor <;> intro h <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;> nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    constructor <;> intro h <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;> nlinarith

private lemma mem_closedPolyhedron_thinRhombus_iff {ε : ℝ} (hε : 0 ≤ ε)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ TauCeti.closedPolyhedron (thinRhombusNormal ε) (thinRhombusThreshold ε) ↔
      ε * |p 0| + |p 1| ≤ ε := by
  rw [TauCeti.mem_closedPolyhedron_iff, forall_fin_four]
  obtain ⟨h0, h1, h2, h3⟩ := inner_thinRhombusNormal ε p
  simp only [thinRhombusThreshold, h0, h1, h2, h3]
  rcases le_total 0 (p 0) with hx | hx <;> rcases le_total 0 (p 1) with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    constructor <;> intro h <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;> nlinarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]
    constructor <;> intro h <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;> nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    constructor <;> intro h <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;> nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    constructor <;> intro h <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;> nlinarith

/-- The open thin rhombus `thinRhombusDomain ε` contains the origin whenever `0 < ε`. -/
theorem nonempty_thinRhombusDomain {ε : ℝ} (hε0 : 0 < ε) :
    (thinRhombusDomain ε : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, by rw [mem_thinRhombusDomain_iff hε0.le]; simpa using hε0⟩

/-- The open thin rhombus `thinRhombusDomain ε` is bounded for `0 < ε ≤ 1`. -/
theorem isBounded_thinRhombusDomain {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Bornology.IsBounded (thinRhombusDomain ε : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [mem_thinRhombusDomain_iff hε0.le] at hp
  have hp0 : |p 0| ≤ 1 := by nlinarith [abs_nonneg (p 1)]
  have hp1 : |p 1| ≤ 1 := by nlinarith [abs_nonneg (p 0)]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsq : |p 0| ^ 2 + |p 1| ^ 2 ≤ 2 ^ 2 := by
    have h0 : |p 0| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p 0)]
    have h1 : |p 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p 1)]
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))

/-- Exact Euclidean diameter `2` of the open thin rhombus `thinRhombusDomain ε` for `0 < ε ≤ 1`. -/
theorem diam_thinRhombusDomain {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Metric.diam (thinRhombusDomain ε : Set (EuclideanSpace ℝ (Fin 2))) = 2 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun p hp q hq ↦ ?_
    rw [mem_thinRhombusDomain_iff hε0.le] at hp hq
    have hsum : ε * (|p 0| + |q 0|) + (|p 1| + |q 1|) ≤ 2 * ε := by linarith
    have hu : |p 0 - q 0| ≤ |p 0| + |q 0| := abs_sub (p 0) (q 0)
    have hv : |p 1 - q 1| ≤ |p 1| + |q 1| := abs_sub (p 1) (q 1)
    have hcomb : |p 0 - q 0| + |p 1 - q 1| ≤ 2 := by
      have h1 : ε * |p 0 - q 0| + |p 1 - q 1| ≤ 2 * ε := by nlinarith
      have h2 : ε * |p 1 - q 1| ≤ |p 1 - q 1| := by nlinarith [abs_nonneg (p 1 - q 1)]
      nlinarith
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : ‖(p - q) 0‖ ^ 2 + ‖(p - q) 1‖ ^ 2 ≤ 2 ^ 2 := by
      change |p 0 - q 0| ^ 2 + |p 1 - q 1| ^ 2 ≤ 2 ^ 2
      nlinarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
  · by_contra hlt
    push Not at hlt
    set D : ℝ := Metric.diam (thinRhombusDomain ε : Set (EuclideanSpace ℝ (Fin 2)))
    set t : ℝ := (D / 2 + 1) / 2
    have hD0 : 0 ≤ D := Metric.diam_nonneg
    have ht0 : 0 < t := by dsimp [t]; linarith
    have ht1 : t < 1 := by dsimp [t]; linarith
    have h2t : D < 2 * t := by dsimp [t]; linarith
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-t, 0]
    have hp : p ∈ (thinRhombusDomain ε : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [mem_thinRhombusDomain_iff hε0.le]
      change ε * |t| + |0| < ε
      rw [abs_of_pos ht0, abs_zero, add_zero]
      nlinarith
    have hq : q ∈ (thinRhombusDomain ε : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [mem_thinRhombusDomain_iff hε0.le]
      change ε * |-t| + |0| < ε
      rw [abs_neg, abs_of_pos ht0, abs_zero, add_zero]
      nlinarith
    have hle := Metric.dist_le_diam_of_mem (isBounded_thinRhombusDomain hε0 hε1) hp hq
    have hdist : dist p q = 2 * t := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (p - q) 0 = 2 * t := by change t - (-t) = 2 * t; ring
      have h1 : (p - q) 1 = 0 := by change (0 : ℝ) - 0 = 0; ring
      rw [h0, h1, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_of_nonneg (by linarith),
        Real.sqrt_sq (by linarith)]
    linarith

/-- Each of the four facets of `thinRhombusDomain ε` contains two vertices at distance
`√(1 + ε²)`. -/
theorem thinRhombusFacet_endpoints {ε : ℝ} (hε0 : 0 < ε) (i : Fin 4) :
    ∃ a b : EuclideanSpace ℝ (Fin 2),
      a ∈ TauCeti.polyhedronFacet (thinRhombusNormal ε) (thinRhombusThreshold ε) i ∧
      b ∈ TauCeti.polyhedronFacet (thinRhombusNormal ε) (thinRhombusThreshold ε) i ∧
      dist a b = Real.sqrt (1 + ε ^ 2) := by
  have hne : (TauCeti.openPolyhedron (thinRhombusNormal ε) (thinRhombusThreshold ε)).Nonempty :=
    nonempty_thinRhombusDomain hε0
  rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne i]
  fin_cases i
  · refine ⟨WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), ε], ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [mem_closedPolyhedron_thinRhombus_iff hε0.le]; change ε * |1| + |0| ≤ ε; simp
      · change ⟪_, thinRhombusNormal ε 0⟫ = thinRhombusThreshold ε 0
        rw [(inner_thinRhombusNormal ε _).1]; change 1 * ε + 0 = ε; ring
    · refine ⟨?_, ?_⟩
      · rw [mem_closedPolyhedron_thinRhombus_iff hε0.le]
        change ε * |0| + |ε| ≤ ε; simp [abs_of_pos hε0]
      · change ⟪_, thinRhombusNormal ε 0⟫ = thinRhombusThreshold ε 0
        rw [(inner_thinRhombusNormal ε _).1]; change 0 * ε + ε = ε; ring
    · rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      change Real.sqrt (‖(1 : ℝ) - 0‖ ^ 2 + ‖(0 : ℝ) - ε‖ ^ 2) = Real.sqrt (1 + ε ^ 2)
      congr 1; simp [Real.norm_eq_abs, sq_abs]
  · refine ⟨WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), -ε], ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [mem_closedPolyhedron_thinRhombus_iff hε0.le]; change ε * |1| + |0| ≤ ε; simp
      · change ⟪_, thinRhombusNormal ε 1⟫ = thinRhombusThreshold ε 1
        rw [(inner_thinRhombusNormal ε _).2.1]; change 1 * ε - 0 = ε; ring
    · refine ⟨?_, ?_⟩
      · rw [mem_closedPolyhedron_thinRhombus_iff hε0.le]
        change ε * |0| + |-ε| ≤ ε; simp [abs_of_pos hε0]
      · change ⟪_, thinRhombusNormal ε 1⟫ = thinRhombusThreshold ε 1
        rw [(inner_thinRhombusNormal ε _).2.1]; change 0 * ε - (-ε) = ε; ring
    · rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      change Real.sqrt (‖(1 : ℝ) - 0‖ ^ 2 + ‖(0 : ℝ) - (-ε)‖ ^ 2) = Real.sqrt (1 + ε ^ 2)
      congr 1; simp [Real.norm_eq_abs, sq_abs]
  · refine ⟨WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), ε], ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [mem_closedPolyhedron_thinRhombus_iff hε0.le]; change ε * |-1| + |0| ≤ ε; simp
      · change ⟪_, thinRhombusNormal ε 2⟫ = thinRhombusThreshold ε 2
        rw [(inner_thinRhombusNormal ε _).2.2.1]; change -((-1) * ε) + 0 = ε; ring
    · refine ⟨?_, ?_⟩
      · rw [mem_closedPolyhedron_thinRhombus_iff hε0.le]
        change ε * |0| + |ε| ≤ ε; simp [abs_of_pos hε0]
      · change ⟪_, thinRhombusNormal ε 2⟫ = thinRhombusThreshold ε 2
        rw [(inner_thinRhombusNormal ε _).2.2.1]; change -(0 * ε) + ε = ε; ring
    · rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      change Real.sqrt (‖(-1 : ℝ) - 0‖ ^ 2 + ‖(0 : ℝ) - ε‖ ^ 2) = Real.sqrt (1 + ε ^ 2)
      congr 1; simp [Real.norm_eq_abs, sq_abs]
  · refine ⟨WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), -ε], ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [mem_closedPolyhedron_thinRhombus_iff hε0.le]; change ε * |-1| + |0| ≤ ε; simp
      · change ⟪_, thinRhombusNormal ε 3⟫ = thinRhombusThreshold ε 3
        rw [(inner_thinRhombusNormal ε _).2.2.2]; change -((-1) * ε) - 0 = ε; ring
    · refine ⟨?_, ?_⟩
      · rw [mem_closedPolyhedron_thinRhombus_iff hε0.le]
        change ε * |0| + |-ε| ≤ ε; simp [abs_of_pos hε0]
      · change ⟪_, thinRhombusNormal ε 3⟫ = thinRhombusThreshold ε 3
        rw [(inner_thinRhombusNormal ε _).2.2.2]; change -(0 * ε) - (-ε) = ε; ring
    · rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      change Real.sqrt (‖(-1 : ℝ) - 0‖ ^ 2 + ‖(0 : ℝ) - (-ε)‖ ^ 2) = Real.sqrt (1 + ε ^ 2)
      congr 1; simp [Real.norm_eq_abs, sq_abs]

/-- Each facet of `thinRhombusDomain ε` is bounded for `0 < ε ≤ 1`. -/
theorem isBounded_thinRhombusFacet {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin 4) :
    Bornology.IsBounded
      (TauCeti.polyhedronFacet (thinRhombusNormal ε) (thinRhombusThreshold ε) i) :=
  (isBounded_thinRhombusDomain hε0 hε1).closure.subset
    (Set.inter_subset_left.trans frontier_subset_closure)

/-- Exact Euclidean diameter `√(1 + ε²)` of each facet of `thinRhombusDomain ε` for `0 < ε ≤ 1`. -/
theorem diam_thinRhombusFacet {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin 4) :
    Metric.diam (TauCeti.polyhedronFacet (thinRhombusNormal ε) (thinRhombusThreshold ε) i) =
      Real.sqrt (1 + ε ^ 2) := by
  have hne : (TauCeti.openPolyhedron (thinRhombusNormal ε) (thinRhombusThreshold ε)).Nonempty :=
    nonempty_thinRhombusDomain hε0
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun p hp q hq ↦ ?_
    rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne i] at hp hq
    have hp_cl := (mem_closedPolyhedron_thinRhombus_iff hε0.le).mp hp.1
    have hq_cl := (mem_closedPolyhedron_thinRhombus_iff hε0.le).mp hq.1
    have hp_eq := hp.2
    have hq_eq := hq.2
    rw [TauCeti.mem_polyhedronHyperplane_iff] at hp_eq hq_eq
    have hbounds : |p 0 - q 0| ≤ 1 ∧ (p 1 - q 1) ^ 2 = ε ^ 2 * (p 0 - q 0) ^ 2 := by
      fin_cases i
      · change ⟪p, thinRhombusNormal ε 0⟫ = ε at hp_eq
        change ⟪q, thinRhombusNormal ε 0⟫ = ε at hq_eq
        rw [(inner_thinRhombusNormal ε p).1] at hp_eq
        rw [(inner_thinRhombusNormal ε q).1] at hq_eq
        have hp0 : 0 ≤ p 0 ∧ p 0 ≤ 1 := by
          constructor
          · by_contra hneg; push Not at hneg
            have habs : |p 0| = -p 0 := abs_of_neg hneg
            nlinarith [le_abs_self (p 1)]
          · nlinarith [abs_nonneg (p 1), le_abs_self (p 0)]
        have hq0 : 0 ≤ q 0 ∧ q 0 ≤ 1 := by
          constructor
          · by_contra hneg; push Not at hneg
            have habs : |q 0| = -q 0 := abs_of_neg hneg
            nlinarith [le_abs_self (q 1)]
          · nlinarith [abs_nonneg (q 1), le_abs_self (q 0)]
        refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
        have hy : p 1 - q 1 = -(ε * (p 0 - q 0)) := by linarith
        rw [hy]; ring
      · change ⟪p, thinRhombusNormal ε 1⟫ = ε at hp_eq
        change ⟪q, thinRhombusNormal ε 1⟫ = ε at hq_eq
        rw [(inner_thinRhombusNormal ε p).2.1] at hp_eq
        rw [(inner_thinRhombusNormal ε q).2.1] at hq_eq
        have hp0 : 0 ≤ p 0 ∧ p 0 ≤ 1 := by
          constructor
          · by_contra hneg; push Not at hneg
            have habs : |p 0| = -p 0 := abs_of_neg hneg
            nlinarith [neg_abs_le (p 1)]
          · nlinarith [abs_nonneg (p 1), le_abs_self (p 0)]
        have hq0 : 0 ≤ q 0 ∧ q 0 ≤ 1 := by
          constructor
          · by_contra hneg; push Not at hneg
            have habs : |q 0| = -q 0 := abs_of_neg hneg
            nlinarith [neg_abs_le (q 1)]
          · nlinarith [abs_nonneg (q 1), le_abs_self (q 0)]
        refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
        have hy : p 1 - q 1 = ε * (p 0 - q 0) := by linarith
        rw [hy]; ring
      · change ⟪p, thinRhombusNormal ε 2⟫ = ε at hp_eq
        change ⟪q, thinRhombusNormal ε 2⟫ = ε at hq_eq
        rw [(inner_thinRhombusNormal ε p).2.2.1] at hp_eq
        rw [(inner_thinRhombusNormal ε q).2.2.1] at hq_eq
        have hp0 : -1 ≤ p 0 ∧ p 0 ≤ 0 := by
          constructor
          · nlinarith [abs_nonneg (p 1), neg_abs_le (p 0)]
          · by_contra hpos; push Not at hpos
            have habs : |p 0| = p 0 := abs_of_pos hpos
            nlinarith [le_abs_self (p 1)]
        have hq0 : -1 ≤ q 0 ∧ q 0 ≤ 0 := by
          constructor
          · nlinarith [abs_nonneg (q 1), neg_abs_le (q 0)]
          · by_contra hpos; push Not at hpos
            have habs : |q 0| = q 0 := abs_of_pos hpos
            nlinarith [le_abs_self (q 1)]
        refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
        have hy : p 1 - q 1 = ε * (p 0 - q 0) := by linarith
        rw [hy]; ring
      · change ⟪p, thinRhombusNormal ε 3⟫ = ε at hp_eq
        change ⟪q, thinRhombusNormal ε 3⟫ = ε at hq_eq
        rw [(inner_thinRhombusNormal ε p).2.2.2] at hp_eq
        rw [(inner_thinRhombusNormal ε q).2.2.2] at hq_eq
        have hp0 : -1 ≤ p 0 ∧ p 0 ≤ 0 := by
          constructor
          · nlinarith [abs_nonneg (p 1), neg_abs_le (p 0)]
          · by_contra hpos; push Not at hpos
            have habs : |p 0| = p 0 := abs_of_pos hpos
            nlinarith [neg_abs_le (p 1)]
        have hq0 : -1 ≤ q 0 ∧ q 0 ≤ 0 := by
          constructor
          · nlinarith [abs_nonneg (q 1), neg_abs_le (q 0)]
          · by_contra hpos; push Not at hpos
            have habs : |q 0| = q 0 := abs_of_pos hpos
            nlinarith [neg_abs_le (q 1)]
        refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
        have hy : p 1 - q 1 = -(ε * (p 0 - q 0)) := by linarith
        rw [hy]; ring
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_sqrt ?_
    change |p 0 - q 0| ^ 2 + |p 1 - q 1| ^ 2 ≤ 1 + ε ^ 2
    rw [sq_abs, sq_abs, hbounds.2]
    have hxsq : (p 0 - q 0) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg (p 0 - q 0)) hbounds.1 2
      simpa [sq_abs] using this
    nlinarith [sq_nonneg ε]
  · obtain ⟨a, b, ha, hb, hab⟩ := thinRhombusFacet_endpoints hε0 i
    rw [← hab]
    exact Metric.dist_le_diam_of_mem (isBounded_thinRhombusFacet hε0 hε1 i) ha hb

end ThinRhombusGeometry

section GridHelpers

/-- Adjacency count of a 1D grid vertex `j : Fin (N + 1)` among the `N` intervals `[i, i + 1]`:
`2` for interior vertices `0 < j < N` and `1` for the two boundary vertices `j ∈ {0, N}`. -/
theorem card_fin_succ_adj {N : ℕ} (hN : 0 < N) (j : Fin (N + 1)) :
    (Finset.univ.filter fun i : Fin N ↦ j = i.castSucc ∨ j = i.succ).card =
      if 0 < j.1 ∧ j.1 < N then 2 else 1 := by
  have hj_lt := j.isLt
  split_ifs with h
  · let i₁ : Fin N := ⟨j.1 - 1, by omega⟩
    let i₂ : Fin N := ⟨j.1, h.2⟩
    have hne : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]; omega
    have hs : Finset.univ.filter (fun i : Fin N ↦ j = i.castSucc ∨ j = i.succ) = {i₁, i₂} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, i₁, i₂]
      omega
    rw [hs, Finset.card_pair hne]
  · have h0N : j.1 = 0 ∨ j.1 = N := by omega
    rcases h0N with hj0 | hjN
    · have hs : Finset.univ.filter (fun i : Fin N ↦ j = i.castSucc ∨ j = i.succ) =
          {⟨0, hN⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
      rw [hs, Finset.card_singleton]
    · have hs : Finset.univ.filter (fun i : Fin N ↦ j = i.castSucc ∨ j = i.succ) =
          {⟨N - 1, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
      rw [hs, Finset.card_singleton]

/-- Open `4 × 1` stretched rectangular cell `(4i, 4(i + 1)) × (j, j + 1)` of
`anisotropicRectMesh`. -/
def anisotropicRectCellDomain (c : Fin 2 × Fin 2) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.polyhedronBox
    (Fin.cases (4 * (c.1 : ℝ)) (fun _ ↦ (c.2 : ℝ)))
    (Fin.cases (4 * ((c.1 : ℝ) + 1)) (fun _ ↦ ((c.2 : ℝ) + 1)))

/-- Closed edge segment of the `2 × 2` stretched `4 × 1` rectangle mesh `anisotropicRectMesh`. -/
def anisotropicRectFaceDomain :
    (Fin 3 × Fin 2) ⊕ (Fin 2 × Fin 3) → Set (EuclideanSpace ℝ (Fin 2))
  | Sum.inl (p, j) => verticalSegment2D (4 * (p : ℝ)) (j : ℝ) ((j : ℝ) + 1)
  | Sum.inr (i, q) => horizontalSegment2D (4 * (i : ℝ)) (4 * ((i : ℝ) + 1)) (q : ℝ)

end GridHelpers

section EuclideanScalingHelpers

/-- Canonical linear isometry equivalence between `EuclideanSpace ℝ (Fin m)` and
`EuclideanSpace ℝ (Fin n)` induced by `m = n`. -/
def euclidCongr {m n : ℕ} (h : m = n) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  h ▸ LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))

/-- Nonzero scalar dilation preserves open sets in `EuclideanSpace ℝ (Fin m)`. -/
theorem isOpen_smul_pos {m : ℕ} {μ : ℝ} (hμ : μ ≠ 0) {s : Set (EuclideanSpace ℝ (Fin m))}
    (hs : IsOpen s) : IsOpen (μ • s) := by
  have h : μ • s = Homeomorph.smulOfNeZero μ hμ '' s := rfl
  rw [h]
  exact (Homeomorph.smulOfNeZero μ hμ).isOpenMap s hs

/-- Nonzero scalar dilation preserves disjointness of sets in `EuclideanSpace ℝ (Fin m)`. -/
theorem disjoint_smul_pos {m : ℕ} {μ : ℝ} (hμ : μ ≠ 0) {s₁ s₂ : Set (EuclideanSpace ℝ (Fin m))}
    (hd : Disjoint s₁ s₂) : Disjoint (μ • s₁) (μ • s₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hμ] at hx₁ hx₂
  exact Set.disjoint_left.mp hd hx₁ hx₂

/-- Topological frontier commutes with nonzero scalar dilation in `EuclideanSpace ℝ (Fin m)`. -/
theorem frontier_smul_pos {m : ℕ} {μ : ℝ} (hμ : μ ≠ 0) (s : Set (EuclideanSpace ℝ (Fin m))) :
    frontier (μ • s) = μ • frontier s := by
  have h : ∀ t : Set (EuclideanSpace ℝ (Fin m)),
      Homeomorph.smulOfNeZero μ hμ '' t = μ • t := fun _ ↦ rfl
  rw [← h s, ← (Homeomorph.smulOfNeZero μ hμ).image_frontier, h]

/-- Positive scalar dilation of an open convex polyhedron scales all half-space thresholds by
`μ`. -/
theorem smul_openPolyhedron {m n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (ν : Fin n → EuclideanSpace ℝ (Fin m)) (c : Fin n → ℝ) :
    μ • (TauCeti.openPolyhedron ν c : Set (EuclideanSpace ℝ (Fin m))) =
      TauCeti.openPolyhedron ν (fun i ↦ μ * c i) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hμ.ne', TauCeti.mem_openPolyhedron_iff,
    TauCeti.mem_openPolyhedron_iff]
  refine forall_congr' fun i ↦ ?_
  rw [real_inner_smul_left, inv_mul_lt_iff₀ hμ]

/-- Scalar dilation commutes with image under `euclidCongr`. -/
theorem smul_image_euclidCongr {m d : ℕ} (h : m = d) (μ : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    μ • (euclidCongr h '' s) = euclidCongr h '' (μ • s) := by
  ext y
  simp only [Set.mem_smul_set, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨μ • x, ⟨x, hx, rfl⟩, map_smul _ _ _⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨euclidCongr h x, ⟨x, hx, rfl⟩, (map_smul _ _ _).symm⟩

/-- Transferring a homothetic scaling relation across `euclidCongr` to a homeomorphism image. -/
theorem eq_image_smul_of_euclidCongr_eq {m₁ m₂ d : ℕ} {h₁ : m₁ = d} {h₂ : m₂ = d} {μ : ℝ}
    (hμ : μ ≠ 0) {s₁ : Set (EuclideanSpace ℝ (Fin m₁))} {s₂ : Set (EuclideanSpace ℝ (Fin m₂))}
    (hs : euclidCongr h₂ '' s₂ = μ • (euclidCongr h₁ '' s₁)) :
    s₂ = (((euclidCongr h₁).trans (euclidCongr h₂).symm).toHomeomorph.trans
      (Homeomorph.smulOfNeZero μ hμ)) '' s₁ := by
  ext y
  simp only [Homeomorph.trans_apply, LinearIsometryEquiv.coe_toHomeomorph,
    Homeomorph.smulOfNeZero_apply, LinearIsometryEquiv.trans_apply, Set.mem_image]
  constructor
  · intro hy
    have hy' : euclidCongr h₂ y ∈ μ • (euclidCongr h₁ '' s₁) := hs ▸ ⟨y, hy, rfl⟩
    rw [Set.mem_smul_set] at hy'
    rcases hy' with ⟨_, ⟨x, hx, rfl⟩, hxy⟩
    refine ⟨x, hx, (euclidCongr h₂).injective ?_⟩
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, hxy]
  · rintro ⟨x, hx, rfl⟩
    have hmem : euclidCongr h₂ (μ • (euclidCongr h₂).symm (euclidCongr h₁ x)) ∈
        euclidCongr h₂ '' s₂ := by
      rw [hs, map_smul, LinearIsometryEquiv.apply_symm_apply, Set.mem_smul_set]
      exact ⟨euclidCongr h₁ x, ⟨x, hx, rfl⟩, rfl⟩
    rcases hmem with ⟨z, hz, hz_eq⟩
    exact (euclidCongr h₂).injective hz_eq ▸ hz

/-- Transferring an inscribed Euclidean ball across `euclidCongr` and positive scaling `μ > 0`. -/
theorem ball_subset_of_euclidCongr_smul_eq {m₁ m₂ d : ℕ} {h₁ : m₁ = d} {h₂ : m₂ = d} {μ r : ℝ}
    (hμ : 0 < μ) {s₁ : Set (EuclideanSpace ℝ (Fin m₁))} {s₂ : Set (EuclideanSpace ℝ (Fin m₂))}
    {x : EuclideanSpace ℝ (Fin m₁)} (hs : euclidCongr h₂ '' s₂ = μ • (euclidCongr h₁ '' s₁))
    (hball : Metric.ball x r ⊆ s₁) :
    Metric.ball (μ • ((euclidCongr h₁).trans (euclidCongr h₂).symm) x) (μ * r) ⊆ s₂ := by
  let φ := (euclidCongr h₁).trans (euclidCongr h₂).symm
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hx' : φ.symm (μ⁻¹ • y) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : φ.symm (μ⁻¹ • y) - x = μ⁻¹ • φ.symm (y - μ • φ x) := by
      rw [map_sub, map_smul, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_sub, smul_smul,
        inv_mul_cancel₀ hμ.ne', one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le),
      LinearIsometryEquiv.norm_map]
    have hlt := mul_lt_mul_of_pos_left hy (inv_pos.mpr hμ)
    rwa [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul] at hlt
  have hmem : euclidCongr h₂ y ∈ euclidCongr h₂ '' s₂ := by
    rw [hs, Set.mem_smul_set]
    refine ⟨euclidCongr h₁ (φ.symm (μ⁻¹ • y)), ⟨_, hball hx', rfl⟩, ?_⟩
    simp [φ, smul_inv_smul₀ hμ.ne']
  rcases hmem with ⟨z, hz, hz_eq⟩
  exact (euclidCongr h₂).injective hz_eq ▸ hz

end EuclideanScalingHelpers

end HybridHighOrder

end
