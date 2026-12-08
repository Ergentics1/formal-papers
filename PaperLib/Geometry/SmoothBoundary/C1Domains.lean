module

public import PaperLib.Geometry.SmoothBoundary.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# `C¹`-Boundary Euclidean Domains, Regularity, and Criteria

This module develops the geometric API for bounded open `C¹` Euclidean domains `Ω ⊆ ℝⁿ` in
arbitrary ambient dimension `n : ℕ` (including `n = 1`), extending the smooth-domain framework of
`PaperLib.Geometry.SmoothBoundary.Basic`:

1. **`C¹`-bounded and `C¹`-connected domains** (`EuclideanDomain.IsC1BoundedDomain`,
   `EuclideanDomain.IsC1ConnectedDomain`): open bounded sets locally cut out along `frontier Ω` as
   strict sublevel sets `{y | φ y < 0}` of `C¹` defining functions with nonvanishing gradient,
   proving compact closure, compact frontier, regular openness (`interior (closure Ω) = Ω`),
   frontier invariance (`frontier (interior Ω) = frontier Ω`), and positive finite Lebesgue measure
   in the connected case.
2. **Smooth bridges, criteria, invariance, and witnesses**: inclusions
   `isC1BoundedDomain_of_isSmoothBoundedDomain` and
   `isC1ConnectedDomain_of_isSmoothConnectedDomain`, global `C¹` sublevel criterion
   (`isC1BoundedDomain_of_sublevel`), Euclidean balls, 1D open intervals, spherical shells,
   disjoint-closure unions, affine-isometry invariance, negative witnesses (`∅` for
   `IsC1ConnectedDomain`; closed balls and open half-spaces for `IsC1BoundedDomain`), and the
   explicit `C¹`-connected planar domain `c1NonSmoothDomain`.

Dimension-free `C¹` inward and outward unit normals along `frontier Ω`, explicit normal formulas on
balls and 1D intervals, and the strict separation theorem
`not_isSmoothBoundedDomain_c1NonSmoothDomain` showing `¬ IsSmoothBoundedDomain c1NonSmoothDomain`
are proved in the companion module `PaperLib.Geometry.SmoothBoundary.C1Normals`.

## Main declarations

* `EuclideanDomain.IsC1BoundedDomain`, `EuclideanDomain.IsC1ConnectedDomain`
* `EuclideanDomain.IsC1BoundedDomain.interior_closure`,
  `EuclideanDomain.IsC1BoundedDomain.frontier_interior`
* `EuclideanDomain.isC1BoundedDomain_of_isSmoothBoundedDomain`,
  `EuclideanDomain.isC1ConnectedDomain_of_isSmoothConnectedDomain`
* `EuclideanDomain.isC1BoundedDomain_of_sublevel`, `EuclideanDomain.isC1BoundedDomain_ball`,
  `EuclideanDomain.isC1ConnectedDomain_ball`, `EuclideanDomain.isC1ConnectedDomain_Ioo_oneDim`,
  `EuclideanDomain.isC1BoundedDomain_ball_diff_closedBall`
* `EuclideanDomain.isC1BoundedDomain_union_of_disjoint_closures`,
  `EuclideanDomain.IsC1BoundedDomain.affineIsometryEquiv_image`,
  `EuclideanDomain.isC1BoundedDomain_affineIsometryEquiv_image_iff`
* `EuclideanDomain.not_isC1ConnectedDomain_empty`,
  `EuclideanDomain.not_isC1BoundedDomain_closedBall`,
  `EuclideanDomain.not_isC1BoundedDomain_halfSpace`
* `EuclideanDomain.c1NonSmoothDomain`, `EuclideanDomain.isC1ConnectedDomain_c1NonSmoothDomain`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Gradient InnerProductSpace Real

open TauCeti.PDE

namespace EuclideanDomain

/-! ### `C¹`-Bounded and `C¹`-Connected Domains -/

section C1Domains

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- A subset `Ω` of `EuclideanSpace ℝ (Fin n)` is a **`C¹`-bounded domain** if it is open,
bounded, and every `x₀ ∈ frontier Ω` admits an open neighborhood `V` and a `C¹` defining function
`φ : EuclideanSpace ℝ (Fin n) → ℝ` with `φ x₀ = 0`, `gradient φ x₀ ≠ 0`, and
`V ∩ Ω = V ∩ {x | φ x < 0}`. -/
def IsC1BoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ 1 φ ∧ φ x₀ = 0 ∧
          gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0}

/-- Definitional unfolding of `IsC1BoundedDomain`. -/
theorem isC1BoundedDomain_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC1BoundedDomain Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ 1 φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0}) := by
  rw [IsC1BoundedDomain]

/-- Equivalence characterization of `IsC1BoundedDomain` in terms of openness, boundedness, and
local `C¹` defining charts along `frontier Ω`. -/
@[grind =]
theorem isC1BoundedDomain_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsC1BoundedDomain Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ 1 φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0} := by
  rw [isC1BoundedDomain_def]

/-- A `C¹`-bounded domain is open. -/
theorem IsC1BoundedDomain.isOpen (hΩ : IsC1BoundedDomain Ω) : IsOpen Ω :=
  (isC1BoundedDomain_iff.mp hΩ).1

/-- A `C¹`-bounded domain is bounded. -/
theorem IsC1BoundedDomain.isBounded (hΩ : IsC1BoundedDomain Ω) : Bornology.IsBounded Ω :=
  (isC1BoundedDomain_iff.mp hΩ).2.1

/-- The closure of a `C¹`-bounded domain in Euclidean space is compact. -/
theorem IsC1BoundedDomain.isCompact_closure (hΩ : IsC1BoundedDomain Ω) :
    IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure

/-- The topological frontier of a `C¹`-bounded domain in Euclidean space is compact. -/
theorem IsC1BoundedDomain.isCompact_frontier (hΩ : IsC1BoundedDomain Ω) :
    IsCompact (frontier Ω) :=
  hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- Every `C¹`-bounded domain equals its own interior. -/
theorem IsC1BoundedDomain.interior_eq (hΩ : IsC1BoundedDomain Ω) : interior Ω = Ω :=
  hΩ.isOpen.interior_eq

/-- Local `C¹` defining functions prevent any boundary point of `Ω` from lying in the interior of
`closure Ω`, so every `C¹`-bounded domain is regular open: `interior (closure Ω) = Ω`. -/
theorem IsC1BoundedDomain.interior_closure (hΩ : IsC1BoundedDomain Ω) :
    interior (closure Ω) = Ω := by
  rcases isC1BoundedDomain_iff.mp hΩ with ⟨hΩopen, _, hcharts⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure hΩopen)
  by_contra hxΩ
  have hxfr : x ∈ frontier Ω := ⟨interior_subset hx, by rwa [hΩopen.interior_eq]⟩
  obtain ⟨V, φ, hV, hxV, hφ, hφx, hgrad, hchart⟩ := hcharts x hxfr
  have hgrad_at : HasGradientAt φ (gradient φ x) x :=
    (hφ.differentiable one_ne_zero x).hasGradientAt
  have hd : HasDerivAt (fun t : ℝ ↦ φ (x + t • gradient φ x)) (‖gradient φ x‖ ^ 2) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • gradient φ x) (gradient φ x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (gradient φ x)).const_add x
    have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x))
        (x + (0 : ℝ) • gradient φ x) := by
      simpa using hasGradientAt_iff_hasFDerivAt.mp hgrad_at
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ (x + t • gradient φ x))
        (InnerProductSpace.toDual ℝ _ (gradient φ x) (gradient φ x)) 0 :=
      hφ_at.comp_hasDerivAt 0 hline
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] using hcomp
  have hpos : 0 < ‖gradient φ x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hev_open : ∀ᶠ t : ℝ in 𝓝 0, x + t • gradient φ x ∈ V ∩ interior (closure Ω) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • gradient φ x) := by fun_prop
    have hxmem : (fun t : ℝ ↦ x + t • gradient φ x) 0 ∈ V ∩ interior (closure Ω) := by
      simpa using ⟨hxV, hx⟩
    exact hcont.continuousAt.preimage_mem_nhds ((hV.inter isOpen_interior).mem_nhds hxmem)
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), φ x < φ (x + t • gradient φ x) := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos),
      self_mem_nhdsWithin] with t ht ht_pos
    rw [mem_Ioi] at ht_pos
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
    have hdiff_pos : 0 < φ (x + t • gradient φ x) - φ x := by
      have hmul := mul_pos ht_pos ht
      rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    linarith
  have hev_both : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (x + t • gradient φ x ∈ V ∩ interior (closure Ω)) ∧
      φ x < φ (x + t • gradient φ x) :=
    (hev_open.filter_mono nhdsWithin_le_nhds).and hev_pos
  obtain ⟨t, ⟨⟨htV, ht_int⟩, ht_φ⟩, _⟩ := (hev_both.and self_mem_nhdsWithin).exists
  rw [hφx] at ht_φ
  have hW : IsOpen (V ∩ {y | 0 < φ y}) :=
    hV.inter (isOpen_lt continuous_const hφ.continuous)
  obtain ⟨z, ⟨hzV, hzφ⟩, hzΩ⟩ := mem_closure_iff.mp (interior_subset ht_int) _ hW ⟨htV, ht_φ⟩
  have hzφ' : φ z < 0 := (Set.ext_iff.mp hchart z |>.mp ⟨hzV, hzΩ⟩).2
  change 0 < φ z at hzφ
  linarith

/-- For any `C¹`-bounded domain `Ω`, `frontier (interior Ω) = frontier Ω`. -/
theorem IsC1BoundedDomain.frontier_interior (hΩ : IsC1BoundedDomain Ω) :
    frontier (interior Ω) = frontier Ω := by
  rw [hΩ.interior_eq]

/-- A `C¹`-bounded domain has finite Lebesgue measure. -/
theorem IsC1BoundedDomain.measure_lt_top (hΩ : IsC1BoundedDomain Ω) :
    MeasureTheory.volume Ω < ⊤ :=
  hΩ.isBounded.measure_lt_top

/-- A subset `Ω` of `EuclideanSpace ℝ (Fin n)` is a **`C¹`-connected domain** if it is both a
`C¹`-bounded domain and connected. -/
def IsC1ConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsC1BoundedDomain Ω ∧ IsConnected Ω

/-- Definitional unfolding of `IsC1ConnectedDomain`. -/
theorem isC1ConnectedDomain_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC1ConnectedDomain Ω = (IsC1BoundedDomain Ω ∧ IsConnected Ω) := by
  rw [IsC1ConnectedDomain]

/-- `Ω` is a `C¹`-connected domain if and only if it is a `C¹`-bounded domain and connected. -/
@[simp, grind =]
theorem isC1ConnectedDomain_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsC1ConnectedDomain Ω ↔ IsC1BoundedDomain Ω ∧ IsConnected Ω := by
  rw [isC1ConnectedDomain_def]

/-- Every `C¹`-connected domain is a `C¹`-bounded domain. -/
theorem IsC1ConnectedDomain.isC1BoundedDomain (hΩ : IsC1ConnectedDomain Ω) :
    IsC1BoundedDomain Ω :=
  (isC1ConnectedDomain_iff.mp hΩ).1

/-- A `C¹`-connected domain is connected. -/
theorem IsC1ConnectedDomain.isConnected (hΩ : IsC1ConnectedDomain Ω) : IsConnected Ω :=
  (isC1ConnectedDomain_iff.mp hΩ).2

/-- A `C¹`-connected domain is open. -/
theorem IsC1ConnectedDomain.isOpen (hΩ : IsC1ConnectedDomain Ω) : IsOpen Ω :=
  hΩ.isC1BoundedDomain.isOpen

/-- A `C¹`-connected domain is bounded. -/
theorem IsC1ConnectedDomain.isBounded (hΩ : IsC1ConnectedDomain Ω) : Bornology.IsBounded Ω :=
  hΩ.isC1BoundedDomain.isBounded

/-- A `C¹`-connected domain is nonempty. -/
theorem IsC1ConnectedDomain.nonempty (hΩ : IsC1ConnectedDomain Ω) : Ω.Nonempty :=
  hΩ.isConnected.nonempty

/-- A `C¹`-connected domain has strictly positive Lebesgue measure. -/
theorem IsC1ConnectedDomain.measure_pos (hΩ : IsC1ConnectedDomain Ω) :
    0 < MeasureTheory.volume Ω :=
  hΩ.isOpen.measure_pos MeasureTheory.volume hΩ.nonempty

/-- A `C¹`-connected domain has finite Lebesgue measure. -/
theorem IsC1ConnectedDomain.measure_lt_top (hΩ : IsC1ConnectedDomain Ω) :
    MeasureTheory.volume Ω < ⊤ :=
  hΩ.isC1BoundedDomain.measure_lt_top

/-- Lebesgue measure restricted to a `C¹`-connected domain is a finite measure. -/
theorem IsC1ConnectedDomain.isFiniteMeasure_restrict (hΩ : IsC1ConnectedDomain Ω) :
    MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict Ω) :=
  ⟨by simpa using hΩ.measure_lt_top⟩

end C1Domains

/-! ### Smooth Bridges, Sublevel Criteria, Invariance, and Witnesses -/

section BridgesAndWitnesses

variable {n : ℕ}

/-- Every smooth bounded domain is a `C¹`-bounded domain. -/
theorem isC1BoundedDomain_of_isSmoothBoundedDomain {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) : IsC1BoundedDomain Ω := by
  rcases isSmoothBoundedDomain_iff.mp hΩ with ⟨hopen, hbdd, hcharts⟩
  refine isC1BoundedDomain_iff.mpr ⟨hopen, hbdd, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ := hcharts x₀ hx₀
  exact ⟨V, φ, hV, hx₀V, hφ.of_le (by simp), hφ0, hgrad, hchart⟩

/-- Every smooth connected domain is a `C¹`-connected domain. -/
theorem isC1ConnectedDomain_of_isSmoothConnectedDomain {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) : IsC1ConnectedDomain Ω :=
  isC1ConnectedDomain_iff.mpr
    ⟨isC1BoundedDomain_of_isSmoothBoundedDomain hΩ.isSmoothBoundedDomain, hΩ.isConnected⟩

/-- Global `C¹` sublevel criterion: if `φ` is `C¹`, `{x | φ x < c}` is bounded, and every point
with `φ x = c` has nonzero gradient, then `{x | φ x < c}` is a `C¹`-bounded domain. -/
theorem isC1BoundedDomain_of_sublevel {φ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hbdd : Bornology.IsBounded {x | φ x < c}) (hφ : ContDiff ℝ 1 φ)
    (hreg : ∀ x, φ x = c → gradient φ x ≠ 0) :
    IsC1BoundedDomain {x | φ x < c} := by
  have hopen : IsOpen {x | φ x < c} := isOpen_lt hφ.continuous continuous_const
  refine isC1BoundedDomain_iff.mpr ⟨hopen, hbdd, fun x₀ hx₀ ↦ ?_⟩
  have hnot : ¬ φ x₀ < c := by simpa [frontier, hopen.interior_eq] using hx₀.2
  have hle : φ x₀ ≤ c :=
    closure_minimal (fun x hx ↦ show φ x ≤ c from le_of_lt hx)
      (isClosed_le hφ.continuous continuous_const) hx₀.1
  have hval : φ x₀ = c := le_antisymm hle (not_lt.mp hnot)
  refine ⟨Set.univ, fun x ↦ φ x - c, isOpen_univ, Set.mem_univ x₀, hφ.sub contDiff_const,
    sub_eq_zero.mpr hval, ?_, by ext x; simp⟩
  have hgrad : gradient (fun x ↦ φ x - c) x₀ = gradient φ x₀ := by
    have hsub : (fun x ↦ φ x - c) = φ - fun _ ↦ c := rfl
    rw [hsub, TauCeti.gradient_sub (hφ.differentiable one_ne_zero x₀) (differentiableAt_const c)]
    simp [gradient]
  rw [hgrad]
  exact hreg x₀ hval

/-- Every open Euclidean ball of positive radius is a `C¹`-bounded domain. -/
theorem isC1BoundedDomain_ball (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IsC1BoundedDomain (Metric.ball x₀ R) :=
  isC1BoundedDomain_of_isSmoothBoundedDomain (isSmoothBoundedDomain_ball x₀ hR)

/-- Every open Euclidean ball of positive radius is a `C¹`-connected domain. -/
theorem isC1ConnectedDomain_ball (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IsC1ConnectedDomain (Metric.ball x₀ R) :=
  isC1ConnectedDomain_of_isSmoothConnectedDomain (isSmoothConnectedDomain_ball x₀ hR)

/-- Every nonempty bounded open interval `(a, b)` in `EuclideanSpace ℝ (Fin 1)` is a
`C¹`-connected domain. -/
theorem isC1ConnectedDomain_Ioo_oneDim {a b : ℝ} (hab : a < b) :
    IsC1ConnectedDomain {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} :=
  isC1ConnectedDomain_of_isSmoothConnectedDomain (isSmoothConnectedDomain_Ioo_oneDim hab)

/-- Every open spherical shell `Metric.ball c r₂ \ Metric.closedBall c r₁` (`0 < r₁ < r₂`) in
`ℝⁿ` is a `C¹`-bounded domain. -/
theorem isC1BoundedDomain_ball_diff_closedBall (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    IsC1BoundedDomain (Metric.ball c r₂ \ Metric.closedBall c r₁) :=
  isC1BoundedDomain_of_isSmoothBoundedDomain (isSmoothBoundedDomain_ball_diff_closedBall c hr₁ hr)

/-- The union of two `C¹`-bounded domains with disjoint closures is a `C¹`-bounded domain. -/
theorem isC1BoundedDomain_union_of_disjoint_closures
    {Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsC1BoundedDomain Q₁) (h₂ : IsC1BoundedDomain Q₂)
    (hdisj : Disjoint (closure Q₁) (closure Q₂)) :
    IsC1BoundedDomain (Q₁ ∪ Q₂) := by
  have chart_of_left :
      ∀ {A B : Set (EuclideanSpace ℝ (Fin n))},
        IsC1BoundedDomain A → Disjoint (closure A) (closure B) →
        ∀ x₀ ∈ frontier A,
          ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ 1 φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ (A ∪ B) = V ∩ {x | φ x < 0} := by
    intro A B hA hAB x₀ hx₀
    obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      (isC1BoundedDomain_iff.mp hA).2.2 x₀ hx₀
    have hx₀notB : x₀ ∉ closure B := Set.disjoint_left.mp hAB hx₀.1
    refine ⟨V ∩ (closure B)ᶜ, φ, hV.inter isClosed_closure.isOpen_compl,
      ⟨hx₀V, hx₀notB⟩, hφ, hφ0, hgrad, ?_⟩
    ext x
    constructor
    · rintro ⟨⟨hxV, hxnotB⟩, hxA | hxB⟩
      · have hxφ : x ∈ V ∩ {y | φ y < 0} := hchart ▸ ⟨hxV, hxA⟩
        exact ⟨⟨hxV, hxnotB⟩, hxφ.2⟩
      · exact (hxnotB (subset_closure hxB)).elim
    · rintro ⟨⟨hxV, hxnotB⟩, hxφ⟩
      have hxA : x ∈ V ∩ A := hchart.symm ▸ ⟨hxV, hxφ⟩
      exact ⟨⟨hxV, hxnotB⟩, Or.inl hxA.2⟩
  refine isC1BoundedDomain_iff.mpr
    ⟨h₁.isOpen.union h₂.isOpen, h₁.isBounded.union h₂.isBounded, fun x₀ hx₀ ↦ ?_⟩
  rcases frontier_union_subset Q₁ Q₂ hx₀ with hx₁ | hx₂
  · exact chart_of_left h₁ hdisj x₀ hx₁.1
  · obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      chart_of_left h₂ hdisj.symm x₀ hx₂.2
    exact ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, by simpa [Set.union_comm] using hchart⟩

/-- Affine isometries preserve `IsC1BoundedDomain`. -/
theorem IsC1BoundedDomain.affineIsometryEquiv_image
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedDomain Ω)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsC1BoundedDomain (e '' Ω) := by
  rcases isC1BoundedDomain_iff.mp hΩ with ⟨hopen, hbdd, hcharts⟩
  refine isC1BoundedDomain_iff.mpr
    ⟨e.toHomeomorph.isOpenMap _ hopen, e.lipschitzWith.isBounded_image hbdd, fun y hy ↦ ?_⟩
  have hy' : e.symm y ∈ frontier Ω := by
    have hfr : frontier (e '' Ω) = e '' frontier Ω := (e.toHomeomorph.image_frontier Ω).symm
    rw [hfr] at hy
    rcases hy with ⟨x, hx, rfl⟩
    simpa using hx
  obtain ⟨V, φ, hV, hxV, hφ, hφ0, hgrad, hchart⟩ := hcharts (e.symm y) hy'
  have he_symm_eq : (e.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun z ↦ e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap z +
        e.symm 0 := by
    ext z i
    have hv := e.symm.map_vadd (0 : EuclideanSpace ℝ (Fin n)) z
    rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
    exact congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) hv
  have he_symm_cd : ContDiff ℝ 1 e.symm := by
    rw [he_symm_eq]
    exact e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add
      contDiff_const
  refine ⟨e '' V, fun z ↦ φ (e.symm z), e.toHomeomorph.isOpenMap _ hV,
    ⟨e.symm y, hxV, e.apply_symm_apply y⟩, hφ.comp he_symm_cd, hφ0, ?_, ?_⟩
  · intro hgrad0
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ (e.symm z)
    have hψ_cd : ContDiff ℝ 1 ψ := hφ.comp he_symm_cd
    have hfderiv0 : fderiv ℝ ψ y = 0 := by
      have hfd :=
        hasGradientAt_iff_hasFDerivAt.mp (hψ_cd.differentiable one_ne_zero y).hasGradientAt
      change gradient ψ y = 0 at hgrad0
      rw [hgrad0, map_zero] at hfd
      exact hfd.fderiv
    have he_fderiv : HasFDerivAt e.symm
        e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y := by
      rw [he_symm_eq]
      exact (e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
        |>.hasFDerivAt).add_const (e.symm 0)
    have hφ_fd : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ (e.symm y)))
        (e.symm y) :=
      hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable one_ne_zero (e.symm y)).hasGradientAt
    have hcomp : HasFDerivAt ψ
        ((InnerProductSpace.toDual ℝ _ (gradient φ (e.symm y))).comp
          e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap) y :=
      hφ_fd.comp y he_fderiv
    have hzero : (InnerProductSpace.toDual ℝ _ (gradient φ (e.symm y))).comp
        e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap = 0 := by
      rw [← hcomp.fderiv, hfderiv0]
    have happ := DFunLike.congr_fun hzero
      (e.symm.linearIsometryEquiv.symm (gradient φ (e.symm y)))
    simp only [ContinuousLinearMap.comp_apply, zero_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
      inner_self_eq_zero] at happ
    exact hgrad happ
  · ext z
    constructor
    · rintro ⟨⟨w, hwV, rfl⟩, ⟨u, huΩ, huw⟩⟩
      have huw' : u = w := e.injective huw
      subst huw'
      have hφw : φ u < 0 := (Set.ext_iff.mp hchart u |>.mp ⟨hwV, huΩ⟩).2
      exact ⟨⟨u, hwV, rfl⟩, by simpa using hφw⟩
    · rintro ⟨⟨w, hwV, rfl⟩, hφw⟩
      have hw : w ∈ Ω := (Set.ext_iff.mp hchart w |>.mpr ⟨hwV, by simpa using hφw⟩).2
      exact ⟨⟨w, hwV, rfl⟩, ⟨w, hw, rfl⟩⟩

@[simp, grind =]
theorem isC1BoundedDomain_affineIsometryEquiv_image_iff
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsC1BoundedDomain (e '' Ω) ↔ IsC1BoundedDomain Ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.affineIsometryEquiv_image e⟩
  have h' := h.affineIsometryEquiv_image e.symm
  convert h' using 1
  ext x
  simp

/-- Negative witness: the empty set is not a `C¹`-connected domain. -/
theorem not_isC1ConnectedDomain_empty :
    ¬ IsC1ConnectedDomain (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- Negative witness: a closed Euclidean ball of positive radius in positive dimension is not a
`C¹`-bounded domain (it is not open). -/
theorem not_isC1BoundedDomain_closedBall (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ¬ IsC1BoundedDomain (Metric.closedBall x₀ R) := by
  intro hdom
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let y : EuclideanSpace ℝ (Fin n) := x₀ + R • e
  have hy : y ∈ Metric.closedBall x₀ R := by
    simp only [Metric.mem_closedBall, dist_eq_norm, y, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hR, he, mul_one, le_rfl]
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hdom.isOpen y hy
  let z : EuclideanSpace ℝ (Fin n) := x₀ + (R + ε / 2) • e
  have hzball : z ∈ Metric.ball y ε := by
    have hzy : z - y = (ε / 2) • e := by
      simp only [z, y]; rw [add_sub_add_left_eq_sub, ← sub_smul]; ring_nf
    rw [Metric.mem_ball, dist_eq_norm, hzy, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hε), he, mul_one]
    linarith
  have hzcl : ‖z - x₀‖ ≤ R := by simpa [dist_eq_norm] using hsub hzball
  have hznorm : ‖z - x₀‖ = R + ε / 2 := by
    simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < R + ε / 2), he, mul_one]
  linarith

/-- Negative witness: the open half-space `{x : ℝⁿ | 0 < x 0}` (`n > 0`) is open with smooth
boundary charts, yet fails `IsC1BoundedDomain` because it is unbounded. -/
theorem not_isC1BoundedDomain_halfSpace (hn : 0 < n) :
    ¬ IsC1BoundedDomain {x : EuclideanSpace ℝ (Fin n) | (0 : ℝ) < x ⟨0, hn⟩} := by
  intro h
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp h.isBounded
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_coord : e₀ ⟨0, hn⟩ = 1 := by simp [e₀]
  let v : EuclideanSpace ℝ (Fin n) := (max R 0 + 1) • e₀
  have hv_mem : v ∈ {x : EuclideanSpace ℝ (Fin n) | (0 : ℝ) < x ⟨0, hn⟩} := by
    change 0 < ((max R 0 + 1) • e₀) ⟨0, hn⟩
    rw [PiLp.smul_apply, smul_eq_mul, he₀_coord, mul_one]
    linarith [le_max_right R 0]
  have hv_ball : ‖v‖ ≤ R := by simpa [mem_closedBall] using hR hv_mem
  have hv_norm : ‖v‖ = max R 0 + 1 := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg]
    linarith [le_max_right R 0]
  linarith [le_max_left R 0]

end BridgesAndWitnesses


/-! ### Separating Witness: A `C¹`-Connected Non-Smooth Planar Domain -/

section NonSmoothWitness

/-- An explicit `C¹`-connected planar domain `{x ∈ ℝ² | 2 x₀² + x₀ |x₀| + x₁² < 1}` whose
boundary fails to be `C²` at `(0, 1)`, separating `IsC1BoundedDomain` from `IsSmoothBoundedDomain`
(proved as `not_isSmoothBoundedDomain_c1NonSmoothDomain` in
`PaperLib.Geometry.SmoothBoundary.C1Normals`). -/
def c1NonSmoothDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 2 * x 0 ^ 2 + x 0 * |x 0| + x 1 ^ 2 - 1 < 0}

/-- Membership characterization for `c1NonSmoothDomain`. -/
@[simp, grind =]
theorem mem_c1NonSmoothDomain {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ c1NonSmoothDomain ↔ 2 * x 0 ^ 2 + x 0 * |x 0| + x 1 ^ 2 - 1 < 0 := Iff.rfl

private lemma contDiff_one_mul_abs : ContDiff ℝ 1 (fun t : ℝ ↦ t * |t|) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s * |s|) (2 * |t|) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] fun s ↦ -(s ^ 2) := by
        filter_upwards [gt_mem_nhds ht] with s hs
        rw [abs_of_neg hs]
        ring
      have hd : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-(2 * t)) t := by
        convert (hasDerivAt_pow 2 t).neg using 1
        ring
      rw [abs_of_neg ht]
      exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)
    · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
      have hev : (fun s : ℝ ↦ slope (fun r : ℝ ↦ r * |r|) 0 s) =ᶠ[𝓝[≠] (0 : ℝ)] abs := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [mem_compl_iff, mem_singleton_iff] at hs
        simp [slope_def_field, hs]
      rw [tendsto_congr' hev]
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · have hev : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
        filter_upwards [lt_mem_nhds ht] with s hs
        rw [abs_of_pos hs]
        ring
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      rw [abs_of_pos ht]
      exact hd.congr_of_eventuallyEq hev
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
  have hdeq : deriv (fun s : ℝ ↦ s * |s|) = fun t ↦ 2 * |t| :=
    funext fun t ↦ (hderiv t).deriv
  rw [hdeq]
  exact continuous_const.mul continuous_abs

private def c1NonSmoothPhi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * x 0 ^ 2 + x 0 * |x 0| + x 1 ^ 2 - 1

private lemma contDiff_c1NonSmoothPhi : ContDiff ℝ 1 c1NonSmoothPhi := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * p0 x ^ 2) :=
    contDiff_const.mul (p0.contDiff.pow 2)
  have h2 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ p0 x * |p0 x|) :=
    contDiff_one_mul_abs.comp p0.contDiff
  have h3 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ p1 x ^ 2) :=
    p1.contDiff.pow 2
  exact ((h1.add h2).add h3).sub contDiff_const

private lemma hasGradientAt_c1NonSmoothPhi (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt c1NonSmoothPhi
      ((4 * x 0 + 2 * |x 0|) • EuclideanSpace.single (0 : Fin 2) 1 +
        (2 * x 1) • EuclideanSpace.single (1 : Fin 2) 1) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0 ^ 2)
      ((4 * x 0) • p0) x := by
    have h := ((p0.hasFDerivAt (x := x)).pow 2).const_mul 2
    refine h.congr_fderiv ?_
    ext v
    simp [p0, smul_eq_mul]
    ring
  have hmul_abs : HasDerivAt (fun s : ℝ ↦ s * |s|) (2 * |x 0|) (x 0) :=
    (contDiff_one_mul_abs.differentiable one_ne_zero (x 0)).hasDerivAt.congr_deriv <| by
      have hev : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s * |s|) (2 * |t|) t := fun t ↦ by
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · have hev' : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] fun s ↦ -(s ^ 2) := by
            filter_upwards [gt_mem_nhds ht] with s hs; rw [abs_of_neg hs]; ring
          rw [abs_of_neg ht]
          exact (((hasDerivAt_pow 2 t).neg.congr_of_eventuallyEq hev')).congr_deriv (by simp)
        · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
          have hev' : (fun s : ℝ ↦ slope (fun r : ℝ ↦ r * |r|) 0 s) =ᶠ[𝓝[≠] (0 : ℝ)] abs := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            rw [mem_compl_iff, mem_singleton_iff] at hs; simp [slope_def_field, hs]
          rw [tendsto_congr' hev']
          simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        · have hev' : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
            filter_upwards [lt_mem_nhds ht] with s hs; rw [abs_of_pos hs]; ring
          rw [abs_of_pos ht]
          exact ((hasDerivAt_pow 2 t).congr_of_eventuallyEq hev').congr_deriv (by simp)
      exact (hev (x 0)).deriv
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * |y 0|)
      ((2 * |x 0|) • p0) x := by
    convert hmul_abs.comp_hasFDerivAt x (p0.hasFDerivAt (x := x))
    rfl
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2)
      ((2 * x 1) • p1) x := by
    have h := (p1.hasFDerivAt (x := x)).pow 2
    refine h.congr_fderiv ?_
    ext v
    simp [p1, smul_eq_mul]
  have htot := ((h1.add h2).add h3).sub_const 1
  rw [hasGradientAt_iff_hasFDerivAt]
  refine htot.congr_fderiv ?_
  ext v
  simp [p0, p1, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  ring

/-- `c1NonSmoothDomain` is a genuine `C¹`-connected domain in `ℝ²`. -/
theorem isC1ConnectedDomain_c1NonSmoothDomain : IsC1ConnectedDomain c1NonSmoothDomain := by
  have hbdd : Bornology.IsBounded c1NonSmoothDomain := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq]
    have hge : x 0 ^ 2 ≤ 2 * x 0 ^ 2 + x 0 * |x 0| := by
      have hab : -(x 0 ^ 2) ≤ x 0 * |x 0| := by
        have h1 : abs (x 0 * abs (x 0)) = x 0 ^ 2 := by
          rw [abs_mul, abs_abs, ← sq, sq_abs]
        linarith [neg_abs_le (x 0 * abs (x 0))]
      linarith
    have hxlt : 2 * x 0 ^ 2 + x 0 * |x 0| + x 1 ^ 2 < 1 := by
      change 2 * x 0 ^ 2 + x 0 * |x 0| + x 1 ^ 2 - 1 < 0 at hx
      linarith
    have hsum : ∑ i : Fin 2, ‖x i‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [Fin.sum_univ_two]; simp
    linarith
  have hdom : IsC1BoundedDomain c1NonSmoothDomain := by
    change IsC1BoundedDomain {x | c1NonSmoothPhi x < 0}
    refine isC1BoundedDomain_of_sublevel hbdd contDiff_c1NonSmoothPhi fun x hx hgrad ↦ ?_
    have hg := (hasGradientAt_c1NonSmoothPhi x).gradient
    rw [hgrad] at hg
    have h0 : (0 : ℝ) = 4 * x 0 + 2 * |x 0| := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have h1 : (0 : ℝ) = 2 * x 1 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    have hx1 : x 1 = 0 := by linarith
    have hx0 : x 0 = 0 := by
      rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
      · rw [abs_of_neg hlt] at h0; linarith
      · exact heq
      · rw [abs_of_pos hgt] at h0; linarith
    simp [c1NonSmoothPhi, hx0, hx1] at hx
  have hpath : IsPathConnected c1NonSmoothDomain := by
    refine ⟨0, by simp [c1NonSmoothDomain], fun x hx ↦ ?_⟩
    refine JoinedIn.of_segment_subset ?_
    rintro _ ⟨u, v, hu, hv, huv, rfl⟩
    have hxlt : 2 * x 0 ^ 2 + x 0 * |x 0| + x 1 ^ 2 < 1 := by
      change 2 * x 0 ^ 2 + x 0 * |x 0| + x 1 ^ 2 - 1 < 0 at hx; linarith
    have hv_le : v ≤ 1 := by linarith
    have hnonneg : 0 ≤ 2 * x 0 ^ 2 + x 0 * |x 0| + x 1 ^ 2 := by
      have hab : -(x 0 ^ 2) ≤ x 0 * |x 0| := by
        have h1 : abs (x 0 * abs (x 0)) = x 0 ^ 2 := by rw [abs_mul, abs_abs, ← sq, sq_abs]
        linarith [neg_abs_le (x 0 * abs (x 0))]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hscale : (v * x 0) * |v * x 0| = v ^ 2 * (x 0 * |x 0|) := by
      rw [abs_mul, abs_of_nonneg hv]; ring
    change 2 * (u • (0 : EuclideanSpace ℝ (Fin 2)) + v • x) 0 ^ 2 +
        (u • (0 : EuclideanSpace ℝ (Fin 2)) + v • x) 0 *
          |(u • (0 : EuclideanSpace ℝ (Fin 2)) + v • x) 0| +
        (u • (0 : EuclideanSpace ℝ (Fin 2)) + v • x) 1 ^ 2 - 1 < 0
    simp only [PiLp.smul_apply, smul_zero, zero_add, smul_eq_mul]
    rw [hscale]
    have hvsq : v ^ 2 ≤ 1 := by nlinarith
    have hmul : v ^ 2 * (2 * x 0 ^ 2 + x 0 * |x 0| + x 1 ^ 2) ≤
        1 * (2 * x 0 ^ 2 + x 0 * |x 0| + x 1 ^ 2) :=
      mul_le_mul_of_nonneg_right hvsq hnonneg
    linarith
  exact isC1ConnectedDomain_iff.mpr ⟨hdom, hpath.isConnected⟩

end NonSmoothWitness

end EuclideanDomain

end
