module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Polygon.EarClipping

import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Polyhedral Subdivisions, Hyperplane Refinement, and Simple-Polygon Triangulation

Finite polyhedral subdivisions in real normed spaces, transport along continuous linear
equivalences, single-hyperplane and finite hyperplane-arrangement refinement, the closed Jordan
region of a planar polygon, splitting decomposition along an internal diagonal, triangulation of
every simple planar polygon, and concrete positive and negative witnesses.

## Main declarations

* `PaperLib.Polygon.IsPolyhedralSubdivision`, `isPolyhedralSubdivision_{def,iff}`,
  `IsPolyhedralSubdivision.{isFace_inter,filter_nonempty,image_continuousLinearEquiv}`,
  `IsPolyhedralSubdivision.{refineByHyperplane,refineByHyperplanes}`.
* `Polygon.closedRegion`, `closedRegion_{def,rotate,reverse}`, `mem_closedRegion_iff`,
  `{boundary,interiorRegion}_subset_closedRegion`, `closedRegion_eq_boundary_union_interiorRegion`,
  `{isClosed,isCompact}_closedRegion`.
* `Polygon.IsPositivelyOriented.{closedRegion_eq_convexHull_three,closedRegion_split}`,
  `Polygon.IsPositivelyOriented.closedRegion_split_inter`,
  `Polygon.IsSimple.exists_polyhedralSubdivision_closedRegion`,
  `Polygon.IsSimple.exists_biUnion_isPolytope_closedRegion`.
* `Polygon.exists_polyhedralSubdivision_{unitSquareComplex,dartComplex}`,
  `PaperLib.Polygon.exists_refineByHyperplane_unitSquare`,
  `PaperLib.Polygon.not_isPolyhedralSubdivision_overlapping_rectangles`.
-/

public section

open Complex Filter Metric Set Topology TauCeti
open scoped Real

/-! ### Section 1: Finite Polyhedral Subdivisions and Hyperplane Refinement -/

namespace PaperLib.Polygon
open Convex
section PolyhedralSubdivision

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A finite collection `cells : Finset (Set E)` is a **polyhedral subdivision** of `P : Set E`
if every cell is a convex polytope, the cells cover `P`, and distinct cells meet in a face. -/
@[expose] def IsPolyhedralSubdivision (P : Set E) (cells : Finset (Set E)) : Prop :=
  (∀ C ∈ cells, Convex.IsPolytope C) ∧ (⋃ C ∈ cells, C) = P ∧
  ∀ C₁ ∈ cells, ∀ C₂ ∈ cells, C₁ ≠ C₂ →
    Convex.IsFace C₁ (C₁ ∩ C₂) ∧ Convex.IsFace C₂ (C₁ ∩ C₂)

/-- Definitional unfolding of `PaperLib.Polygon.IsPolyhedralSubdivision`. -/
theorem isPolyhedralSubdivision_def (P : Set E) (cells : Finset (Set E)) :
    IsPolyhedralSubdivision P cells =
      ((∀ C ∈ cells, Convex.IsPolytope C) ∧ (⋃ C ∈ cells, C) = P ∧
        ∀ C₁ ∈ cells, ∀ C₂ ∈ cells, C₁ ≠ C₂ →
          Convex.IsFace C₁ (C₁ ∩ C₂) ∧ Convex.IsFace C₂ (C₁ ∩ C₂)) := rfl

/-- Characterization of `PaperLib.Polygon.IsPolyhedralSubdivision`. -/
@[simp, grind =] theorem isPolyhedralSubdivision_iff {P : Set E} {cells : Finset (Set E)} :
    IsPolyhedralSubdivision P cells ↔
      (∀ C ∈ cells, Convex.IsPolytope C) ∧ (⋃ C ∈ cells, C) = P ∧
      ∀ C₁ ∈ cells, ∀ C₂ ∈ cells, C₁ ≠ C₂ →
        Convex.IsFace C₁ (C₁ ∩ C₂) ∧ Convex.IsFace C₂ (C₁ ∩ C₂) := Iff.rfl

/-- Any two cells of a polyhedral subdivision meet in a face of the first cell. -/
theorem IsPolyhedralSubdivision.isFace_inter {P : Set E} {cells : Finset (Set E)}
    (h : IsPolyhedralSubdivision P cells) {C₁ C₂ : Set E}
    (h₁ : C₁ ∈ cells) (h₂ : C₂ ∈ cells) : IsFace C₁ (C₁ ∩ C₂) :=
  if he : C₁ = C₂ then he ▸ (inter_self C₁).symm ▸ isFace_self C₁ else (h.2.2 C₁ h₁ C₂ h₂ he).1

/-- Dropping empty cells from a polyhedral subdivision preserves the subdivision. -/
theorem IsPolyhedralSubdivision.filter_nonempty [DecidablePred (Set.Nonempty (α := E))]
    {P : Set E} {cells : Finset (Set E)} (h : IsPolyhedralSubdivision P cells) :
    IsPolyhedralSubdivision P (cells.filter Set.Nonempty) := by
  refine ⟨fun C hC => h.1 C (Finset.mem_filter.mp hC).1, ?_, fun C₁ h₁ C₂ h₂ hne =>
    h.2.2 C₁ (Finset.mem_filter.mp h₁).1 C₂ (Finset.mem_filter.mp h₂).1 hne⟩
  rw [← h.2.1]; ext x; simp only [mem_iUnion, Finset.mem_filter, exists_prop]
  exact ⟨fun ⟨C, ⟨hC, _⟩, hx⟩ => ⟨C, hC, hx⟩, fun ⟨C, hC, hx⟩ => ⟨C, ⟨hC, ⟨x, hx⟩⟩, hx⟩⟩

private theorem isFace_image_cle {P F : Set E} (hF : IsFace P F) (e : E ≃L[ℝ] E') :
    IsFace (e '' P) (e '' F) := by
  rintro ⟨_, ⟨x₀, hx₀F, rfl⟩⟩; obtain ⟨l, hl⟩ := hF ⟨x₀, hx₀F⟩
  refine ⟨l.comp e.symm.toContinuousLinearMap, Set.ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hxF, rfl⟩; rw [hl] at hxF
    exact ⟨⟨x, hxF.1, rfl⟩, fun _ ⟨z, hzP, hze⟩ => by subst hze; simpa using hxF.2 z hzP⟩
  · rintro ⟨⟨x, hxP, rfl⟩, hmax⟩
    exact ⟨x, hl ▸ ⟨hxP, fun z hzP => by simpa using hmax (e z) ⟨z, hzP, rfl⟩⟩, rfl⟩

/-- Transport of a polyhedral subdivision along a continuous linear equivalence. -/
theorem IsPolyhedralSubdivision.image_continuousLinearEquiv [DecidableEq (Set E')]
    {P : Set E} {cells : Finset (Set E)} (h : IsPolyhedralSubdivision P cells)
    (e : E ≃L[ℝ] E') :
    IsPolyhedralSubdivision (e '' P) (cells.image (fun C => e '' C)) := by
  refine ⟨fun D hD => let ⟨C, hC, hEq⟩ := Finset.mem_image.mp hD
      hEq ▸ (h.1 C hC).image_linearMap e.toLinearMap, ?_, fun D₁ hD₁ D₂ hD₂ _ => ?_⟩
  · rw [← h.2.1]; ext y; simp only [mem_iUnion, Finset.mem_image, exists_prop, mem_image]
    constructor
    · rintro ⟨_, ⟨C, hC, rfl⟩, x, hxC, rfl⟩
      exact ⟨x, ⟨C, hC, hxC⟩, rfl⟩
    · rintro ⟨x, ⟨C, hC, hxC⟩, rfl⟩
      exact ⟨e '' C, ⟨C, hC, rfl⟩, x, hxC, rfl⟩
  · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hD₁
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hD₂
    rw [← Set.image_inter e.injective]
    exact ⟨isFace_image_cle (h.isFace_inter hC₁ hC₂) e,
      by rw [inter_comm]; exact isFace_image_cle (h.isFace_inter hC₂ hC₁) e⟩

private def halfSide (ℓ : StrongDual ℝ E) (c : ℝ) (s : Bool) : Set E :=
  if s then ℓ.supportingHalfspace c else (-ℓ).supportingHalfspace (-c)

private theorem isPolytope_inter_halfspace [FiniteDimensional ℝ E] {C : Set E} (hC : IsPolytope C)
    (ℓ : StrongDual ℝ E) (c : ℝ) (hne : (C ∩ ℓ.supportingHalfspace c).Nonempty) :
    IsPolytope (C ∩ ℓ.supportingHalfspace c) := by
  have hCcp := isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hne.mono inter_subset_left, hC⟩
  let g : E →ᴬ[ℝ] ℝ :=
    ⟨⟨fun x => ℓ x - c, ℓ.toLinearMap, fun p v => by
      simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring⟩,
      ℓ.continuous.sub continuous_const⟩
  have hhs : ℓ.supportingHalfspace c = {x : E | g x ≤ 0} :=
    Set.ext fun x => sub_nonpos.symm
  exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne,
    hCcp.isCompact.inter_right (ℓ.isClosed_supportingHalfspace c), hCcp.isConvexPolyhedron.inter
      (hhs.symm ▸ TauCeti.isConvexPolyhedron_setOf_le g)⟩).2

private theorem isExtreme_inter_halfspace {C₁ C₂ : Set E} (hF : IsFace C₁ (C₁ ∩ C₂))
    (ℓ : StrongDual ℝ E) (c : ℝ) (s₁ s₂ : Bool) :
    IsExtreme ℝ (C₁ ∩ halfSide ℓ c s₁) ((C₁ ∩ halfSide ℓ c s₁) ∩ (C₂ ∩ halfSide ℓ c s₂)) := by
  refine ⟨inter_subset_left, fun x hx y hy z hz ⟨a, b, ha, hb, hab, hz_eq⟩ =>
    ⟨hx, (hF.isExtreme.left_mem_of_mem_openSegment hx.1 hy.1 ⟨hz.1.1, hz.2.1⟩
      ⟨a, b, ha, hb, hab, hz_eq⟩).2, ?_⟩⟩
  have hℓz : ℓ z = a * ℓ x + b * ℓ y := by
    rw [← hz_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hlc : a * c + b * c = c := by linear_combination c * hab
  cases s₁ <;> cases s₂
  · exact hx.2
  · have := mul_nonneg ha.le (sub_nonneg.mpr (by simpa [halfSide] using hx.2))
    have := mul_nonneg hb.le (sub_nonneg.mpr (by simpa [halfSide] using hy.2))
    have : ℓ z ≤ c := by simpa [halfSide] using hz.2.2
    simpa [halfSide] using (by nlinarith : ℓ x ≤ c)
  · have := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (by simpa [halfSide] using hx.2))
    have := mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr (by simpa [halfSide] using hy.2))
    have : c ≤ ℓ z := by simpa [halfSide] using hz.2.2
    simpa [halfSide] using (by nlinarith : c ≤ ℓ x)
  · exact hx.2

/-- **Single-hyperplane refinement**: slicing every cell along `{x | ℓ x ≤ c}` and
`{x | c ≤ ℓ x}` and discarding empty pieces yields a finer subdivision into nonempty polytopes. -/
theorem IsPolyhedralSubdivision.refineByHyperplane [FiniteDimensional ℝ E]
    {P : Set E} {cells : Finset (Set E)} (h : IsPolyhedralSubdivision P cells)
    (ℓ : StrongDual ℝ E) (c : ℝ) :
    ∃ cells' : Finset (Set E),
      IsPolyhedralSubdivision P cells' ∧ (∀ D ∈ cells', D.Nonempty) ∧
      (∀ D ∈ cells', ∃ C ∈ cells, D ⊆ C) ∧
      (∀ D ∈ cells', (∀ x ∈ D, ℓ x ≤ c) ∨ (∀ x ∈ D, c ≤ ℓ x)) := by
  classical
  let cells' := (cells.image (· ∩ halfSide ℓ c true) ∪
    cells.image (· ∩ halfSide ℓ c false)).filter Set.Nonempty
  have hmem : ∀ D ∈ cells',
      ∃ C ∈ cells, ∃ s : Bool, D = C ∩ halfSide ℓ c s ∧ D.Nonempty := fun D hD => by
    obtain ⟨hraw, hne⟩ := Finset.mem_filter.mp hD
    rcases Finset.mem_union.mp hraw with h1 | h2
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp h1; exact ⟨C, hC, true, rfl, hne⟩
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp h2; exact ⟨C, hC, false, rfl, hne⟩
  have hpoly : ∀ D ∈ cells', IsPolytope D := fun D hD => by
    obtain ⟨C, hC, (_ | _), rfl, hne⟩ := hmem D hD
    · exact isPolytope_inter_halfspace (h.1 C hC) (-ℓ) (-c) hne
    · exact isPolytope_inter_halfspace (h.1 C hC) ℓ c hne
  refine ⟨cells', ⟨hpoly, ?_, fun D₁ hD₁ D₂ hD₂ _ => ?_⟩,
    fun D hD => (Finset.mem_filter.mp hD).2,
    fun D hD => by obtain ⟨C, hC, _, rfl, _⟩ := hmem D hD; exact ⟨C, hC, inter_subset_left⟩,
    fun D hD => by
      obtain ⟨_, _, (_ | _), rfl, _⟩ := hmem D hD
      · exact Or.inr fun x hx => by simpa [halfSide] using hx.2
      · exact Or.inl fun x hx => by simpa [halfSide] using hx.2⟩
  · ext x; rw [← h.2.1]; simp only [mem_iUnion, exists_prop]
    refine ⟨fun ⟨D, hD, hxD⟩ => let ⟨C, hC, _, hEq, _⟩ := hmem D hD; ⟨C, hC, (hEq ▸ hxD).1⟩,
      fun ⟨C, hC, hxC⟩ => (le_total (ℓ x) c).elim (fun hle => ⟨C ∩ halfSide ℓ c true,
        Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hC),
          ⟨x, hxC, hle⟩⟩, hxC, hle⟩) fun hge => by
        have hge' : x ∈ halfSide ℓ c false := by simp [halfSide, hge]
        exact ⟨C ∩ halfSide ℓ c false, Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hC), ⟨x, hxC, hge'⟩⟩, hxC, hge'⟩⟩
  · obtain ⟨C₁, hC₁, s₁, rfl, _⟩ := hmem D₁ hD₁
    obtain ⟨C₂, hC₂, s₂, rfl, _⟩ := hmem D₂ hD₂
    have hconv := (hpoly _ hD₁).convex.inter (hpoly _ hD₂).convex
    refine ⟨(hpoly _ hD₁).isFace_iff_convex_and_isExtreme.mpr
        ⟨hconv, isExtreme_inter_halfspace (h.isFace_inter hC₁ hC₂) ℓ c s₁ s₂⟩,
      (hpoly _ hD₂).isFace_iff_convex_and_isExtreme.mpr ⟨hconv, ?_⟩⟩
    rw [inter_comm (C₁ ∩ halfSide ℓ c s₁)]
    exact isExtreme_inter_halfspace (h.isFace_inter hC₂ hC₁) ℓ c s₂ s₁

/-- **Finite hyperplane-arrangement refinement**: iteratively slicing by a finite list of
hyperplanes yields nonempty polytopes inside original cells, each on one closed side per cut. -/
theorem IsPolyhedralSubdivision.refineByHyperplanes [FiniteDimensional ℝ E]
    {P : Set E} {cells : Finset (Set E)} (h : IsPolyhedralSubdivision P cells)
    (H : List (StrongDual ℝ E × ℝ)) :
    ∃ cells' : Finset (Set E),
      IsPolyhedralSubdivision P cells' ∧ (∀ D ∈ cells', D.Nonempty) ∧
      (∀ D ∈ cells', ∃ C ∈ cells, D ⊆ C) ∧
      ∀ D ∈ cells', ∀ p ∈ H, (∀ x ∈ D, p.1 x ≤ p.2) ∨ (∀ x ∈ D, p.2 ≤ p.1 x) := by
  classical
  induction H with
  | nil => exact ⟨cells.filter Set.Nonempty, h.filter_nonempty,
      fun D hD => (Finset.mem_filter.mp hD).2,
      fun D hD => ⟨D, (Finset.mem_filter.mp hD).1, Subset.rfl⟩, fun _ _ _ hp => nomatch hp⟩
  | cons p H' ih =>
    obtain ⟨cells₁, hsub₁, _, hcont₁, hside₁⟩ := ih
    obtain ⟨cells₂, hsub₂, hne₂, hcont₂, hside₂⟩ := hsub₁.refineByHyperplane p.1 p.2
    refine ⟨cells₂, hsub₂, hne₂, fun D hD =>
      let ⟨D₁, hD₁, hDD₁⟩ := hcont₂ D hD; let ⟨C, hC, hD₁C⟩ := hcont₁ D₁ hD₁
      ⟨C, hC, hDD₁.trans hD₁C⟩, fun D hD q hq => (List.mem_cons.mp hq).elim
        (fun hqp => hqp ▸ hside₂ D hD) fun hq' =>
          let ⟨D₁, hD₁, hDD₁⟩ := hcont₂ D hD
          (hside₁ D₁ hD₁ q hq').imp (fun hle x hx => hle x (hDD₁ hx))
            (fun hge x hx => hge x (hDD₁ hx))⟩

end PolyhedralSubdivision
end PaperLib.Polygon

/-! ### Section 2: Closed Region of a Planar Polygon and Triangle Characterization -/

namespace Polygon
section ClosedRegion
variable {n : ℕ}

/-- The closed Jordan region `TauCeti.filledHull (poly.boundary ℝ)` of a planar polygon. -/
@[expose] noncomputable def closedRegion (poly : Polygon ℂ n) : Set ℂ :=
  TauCeti.filledHull (poly.boundary ℝ)

/-- Definitional unfolding of `Polygon.closedRegion`. -/
theorem closedRegion_def (poly : Polygon ℂ n) :
    poly.closedRegion = TauCeti.filledHull (poly.boundary ℝ) := rfl

/-- Membership criterion for `Polygon.closedRegion`. -/
@[simp, grind =] theorem mem_closedRegion_iff {poly : Polygon ℂ n} {z : ℂ} :
    z ∈ poly.closedRegion ↔ z ∈ TauCeti.filledHull (poly.boundary ℝ) := Iff.rfl

/-- The polygonal boundary lies in `poly.closedRegion`. -/
theorem boundary_subset_closedRegion (poly : Polygon ℂ n) :
    poly.boundary ℝ ⊆ poly.closedRegion := TauCeti.subset_filledHull

/-- The open Jordan interior region lies in `poly.closedRegion`. -/
theorem interiorRegion_subset_closedRegion (poly : Polygon ℂ n) :
    poly.interiorRegion ⊆ poly.closedRegion :=
  interiorRegion_def poly ▸ closedRegion_def poly ▸ Set.sdiff_subset

/-- Decomposition of `poly.closedRegion` into boundary and interior region. -/
theorem closedRegion_eq_boundary_union_interiorRegion (poly : Polygon ℂ n) :
    poly.closedRegion = poly.boundary ℝ ∪ poly.interiorRegion := by
  rw [closedRegion_def, interiorRegion_def, union_sdiff_cancel TauCeti.subset_filledHull]

/-- Cyclic relabelling preserves `Polygon.closedRegion`. -/
@[simp, grind =] theorem closedRegion_rotate (poly : Polygon ℂ n) :
    poly.rotate.closedRegion = poly.closedRegion := by simp [closedRegion_def]

/-- Orientation reversal preserves `Polygon.closedRegion`. -/
@[simp, grind =] theorem closedRegion_reverse (poly : Polygon ℂ n) :
    poly.reverse.closedRegion = poly.closedRegion := by simp [closedRegion_def]

private theorem isCompact_boundary (poly : Polygon ℂ n) : IsCompact (poly.boundary ℝ) :=
  isCompact_iUnion fun _ => isCompact_Icc.image AffineMap.lineMap_continuous

/-- The closed region of any planar polygon is closed. -/
theorem isClosed_closedRegion (poly : Polygon ℂ n) : IsClosed poly.closedRegion :=
  (isCompact_boundary poly).isClosed.isClosed_filledHull

/-- The closed region of any planar polygon is compact. -/
theorem isCompact_closedRegion (poly : Polygon ℂ n) : IsCompact poly.closedRegion :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closedRegion poly,
    TauCeti.isBounded_filledHull.mpr (isCompact_boundary poly).isBounded⟩

private theorem closedRegion_iterate_rotate (poly : Polygon ℂ n) :
    ∀ t : ℕ, (Polygon.rotate^[t] poly).closedRegion = poly.closedRegion
  | 0 => rfl
  | t + 1 => by
      rw [Function.iterate_succ_apply', closedRegion_rotate, closedRegion_iterate_rotate poly t]

private theorem interiorRegion_iterate_rotate' (poly : Polygon ℂ n) :
    ∀ t : ℕ, (Polygon.rotate^[t] poly).interiorRegion = poly.interiorRegion
  | 0 => rfl
  | t + 1 => by
      rw [Function.iterate_succ_apply', interiorRegion_rotate,
        interiorRegion_iterate_rotate' poly t]

private theorem IsSimple.interior_closedRegion [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) : interior poly.closedRegion = poly.interiorRegion :=
  closedRegion_def poly ▸ interiorRegion_def poly ▸ h.isJordanCurve_boundary.interior_filledHull

private theorem IsSimple.isConnected_interiorRegion [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) : IsConnected poly.interiorRegion :=
  interiorRegion_def poly ▸ h.isJordanCurve_boundary.isConnected_filledHull_sdiff

private theorem IsSimple.isOpen_interiorRegion [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) : IsOpen poly.interiorRegion :=
  interiorRegion_def poly ▸ h.isJordanCurve_boundary.isClosed.isOpen_filledHull_sdiff

private theorem filledHull_idem' {K : Set ℂ} : filledHull (filledHull K) ⊆ filledHull K :=
  fun _ hx => by
    by_contra hnot
    exact hnot (mem_filledHull_iff.mpr ((mem_filledHull_iff.mp hx).subset
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn fun h => hnot (subset_filledHull h))
        fun _ hy hyf => hnot ((mem_filledHull_iff_of_mem_connectedComponentIn hy).mp hyf))))

private noncomputable def triDet (p b a : ℂ) : ℝ :=
  (b - p).re * (a - p).im - (b - p).im * (a - p).re

private noncomputable def bβ (p b a w : ℂ) : ℝ :=
  ((w - p).re * (a - p).im - (w - p).im * (a - p).re) / triDet p b a

private noncomputable def bγ (p b a w : ℂ) : ℝ :=
  ((b - p).re * (w - p).im - (b - p).im * (w - p).re) / triDet p b a

private noncomputable def bα (p b a w : ℂ) : ℝ := 1 - bβ p b a w - bγ p b a w

private theorem triDet_cycle (p b a : ℂ) : triDet b a p = triDet p b a := by
  simp only [triDet, sub_re, sub_im]; ring

private theorem triDet_swap (p b a : ℂ) : triDet p a b = -triDet p b a := by
  simp only [triDet, sub_re, sub_im]; ring

private theorem bcoords_verts {p b a : ℂ} (hD : triDet p b a ≠ 0) :
    (bα p b a p = 1 ∧ bβ p b a p = 0 ∧ bγ p b a p = 0) ∧
    (bα p b a b = 0 ∧ bβ p b a b = 1 ∧ bγ p b a b = 0) ∧
    (bα p b a a = 0 ∧ bβ p b a a = 0 ∧ bγ p b a a = 1) := by
  have h1 : bβ p b a b = 1 := div_self hD
  have h2 : bγ p b a b = 0 := by simp only [bγ]; ring
  have h3 : bβ p b a a = 0 := by simp only [bβ]; ring
  have h4 : bγ p b a a = 1 := div_self hD
  exact ⟨⟨by simp [bα, bβ, bγ], by simp [bβ], by simp [bγ]⟩,
    ⟨by simp [bα, h1, h2], h1, h2⟩, ⟨by simp [bα, h3, h4], h3, h4⟩⟩

private theorem bcoords_aff {p b a : ℂ} {s t : ℝ} (hst : s + t = 1) (u v : ℂ) :
    bα p b a (s • u + t • v) = s * bα p b a u + t * bα p b a v ∧
    bβ p b a (s • u + t • v) = s * bβ p b a u + t * bβ p b a v ∧
    bγ p b a (s • u + t • v) = s * bγ p b a u + t * bγ p b a v := by
  obtain rfl : s = 1 - t := by linarith
  have hβ : bβ p b a ((1 - t) • u + t • v) = (1 - t) * bβ p b a u + t * bβ p b a v := by
    simp only [bβ, add_re, add_im, sub_re, sub_im, real_smul, mul_re, mul_im, ofReal_re,
      ofReal_im, zero_mul, sub_zero, add_zero]; ring
  have hγ : bγ p b a ((1 - t) • u + t • v) = (1 - t) * bγ p b a u + t * bγ p b a v := by
    simp only [bγ, add_re, add_im, sub_re, sub_im, real_smul, mul_re, mul_im, ofReal_re,
      ofReal_im, zero_mul, sub_zero, add_zero]; ring
  exact ⟨by simp only [bα, hβ, hγ]; ring, hβ, hγ⟩

private theorem bcoords_rec {p b a : ℂ} (hD : triDet p b a ≠ 0) (w : ℂ) :
    w = bα p b a w • p + bβ p b a w • b + bγ p b a w • a := by
  have hβ : bβ p b a w * triDet p b a =
      (w.re - p.re) * (a.im - p.im) - (w.im - p.im) * (a.re - p.re) := by
    rw [bβ, div_mul_cancel₀ _ hD]; simp [sub_re, sub_im]
  have hγ : bγ p b a w * triDet p b a =
      (b.re - p.re) * (w.im - p.im) - (b.im - p.im) * (w.re - p.re) := by
    rw [bγ, div_mul_cancel₀ _ hD]; simp [sub_re, sub_im]
  have hD' : triDet p b a = (b.re - p.re) * (a.im - p.im) - (b.im - p.im) * (a.re - p.re) := by
    simp [triDet, sub_re, sub_im]
  apply Complex.ext <;> apply mul_right_cancel₀ hD <;>
    simp only [bα, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_zero, add_mul, sub_mul, one_mul]
  · linear_combination (p.re - b.re) * hβ + (p.re - a.re) * hγ + (w.re - p.re) * hD'
  · linear_combination (p.im - b.im) * hβ + (p.im - a.im) * hγ + (w.im - p.im) * hD'

private theorem mem_convexHull_three_iff {p b a w : ℂ} (hD : triDet p b a ≠ 0) :
    w ∈ convexHull ℝ ({p, b, a} : Set ℂ) ↔
      0 ≤ bα p b a w ∧ 0 ≤ bβ p b a w ∧ 0 ≤ bγ p b a w := by
  refine ⟨fun hw => ?_, fun ⟨hα, hβ, hγ⟩ => ?_⟩
  · obtain ⟨hv1, hv2, hv3⟩ := bcoords_verts hD
    have hsub : convexHull ℝ ({p, b, a} : Set ℂ) ⊆
        {z : ℂ | 0 ≤ bα p b a z ∧ 0 ≤ bβ p b a z ∧ 0 ≤ bγ p b a z} :=
      convexHull_min
        (fun z hz => by rcases hz with rfl | rfl | rfl <;> simp [hv1, hv2, hv3])
        (fun x hx y hy s t hs ht hst => by
          obtain ⟨h1, h2, h3⟩ := bcoords_aff (p := p) (b := b) (a := a) hst x y
          exact ⟨by rw [h1]; nlinarith [hx.1, hy.1], by rw [h2]; nlinarith [hx.2.1, hy.2.1],
            by rw [h3]; nlinarith [hx.2.2, hy.2.2]⟩)
    exact hsub hw
  · rw [bcoords_rec hD w]
    simpa [Fin.sum_univ_three, add_assoc] using
      (convex_convexHull ℝ ({p, b, a} : Set ℂ)).sum_mem
        (t := ({0, 1, 2} : Finset (Fin 3))) (w := ![bα p b a w, bβ p b a w, bγ p b a w])
        (z := ![p, b, a]) (fun i _ => by fin_cases i <;> assumption) (by simp [bα])
        (fun i _ => by fin_cases i <;> exact subset_convexHull ℝ _ (by simp))

private theorem mem_convexHull_three_edges_of_not_pos {a b c z : ℂ} (hD : triDet a b c ≠ 0)
    (hz : z ∈ convexHull ℝ ({a, b, c} : Set ℂ))
    (hnot : ¬ (0 < bα a b c z ∧ 0 < bβ a b c z ∧ 0 < bγ a b c z)) :
    z ∈ segment ℝ a b ∨ z ∈ segment ℝ b c ∨ z ∈ segment ℝ c a := by
  obtain ⟨hα, hβ, hγ⟩ := (mem_convexHull_three_iff hD).mp hz
  have hsum : bα a b c z + bβ a b c z + bγ a b c z = 1 := by simp only [bα]; ring
  by_cases hγ0 : bγ a b c z = 0
  · exact Or.inl ⟨bα a b c z, bβ a b c z, hα, hβ, by linarith, by
      conv_rhs => rw [bcoords_rec hD z, hγ0, zero_smul, add_zero]⟩
  · by_cases hβ0 : bβ a b c z = 0
    · exact Or.inr (Or.inr (segment_symm ℝ c a ▸ ⟨bα a b c z, bγ a b c z, hα, hγ,
        by linarith, by conv_rhs => rw [bcoords_rec hD z, hβ0, zero_smul, add_zero]⟩))
    · have hα0 : bα a b c z = 0 := by
        by_contra hne; exact hnot ⟨hα.lt_of_ne' hne, hβ.lt_of_ne' hβ0, hγ.lt_of_ne' hγ0⟩
      exact Or.inr (Or.inl ⟨bβ a b c z, bγ a b c z, hβ, hγ, by linarith, by
        conv_rhs => rw [bcoords_rec hD z, hα0, zero_smul, zero_add]⟩)

private theorem isFace_convexHull_three_segment {p b a : ℂ} (hD : triDet p b a ≠ 0) :
    Convex.IsFace (convexHull ℝ ({p, b, a} : Set ℂ)) (segment ℝ p b) := by
  classical
  have hpoly : Convex.IsPolytope (convexHull ℝ ({p, b, a} : Set ℂ)) :=
    ⟨{p, b, a}, by simp⟩
  refine hpoly.isFace_iff_convex_and_isExtreme.mpr
    ⟨convex_segment p b, (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)),
      fun x hx y hy z hz hseg => ?_⟩
  obtain ⟨u, v, _, _, huv, rfl⟩ := hz; obtain ⟨s, t, hs, ht, hst, hz_eq⟩ := hseg
  obtain ⟨hxα, hxβ, hxγ⟩ := (mem_convexHull_three_iff hD).mp hx
  obtain ⟨_, _, hyγ⟩ := (mem_convexHull_three_iff hD).mp hy
  obtain ⟨hv1, hv2, _⟩ := bcoords_verts hD
  have hc := (bcoords_aff (p := p) (b := b) (a := a) hst x y).2.2
  have hzγ := (bcoords_aff (p := p) (b := b) (a := a) huv p b).2.2
  rw [hv1.2.2, hv2.2.2, mul_zero, mul_zero, add_zero] at hzγ; rw [hz_eq, hzγ] at hc
  have hxγ0 : bγ p b a x = 0 := by nlinarith
  exact ⟨bα p b a x, bβ p b a x, hxα, hxβ, by simp only [bα] at *; linarith, by
    conv_rhs => rw [bcoords_rec hD x, hxγ0, zero_smul, add_zero]⟩

private theorem isFace_convexHull_three_vertex {p b a : ℂ} (hD : triDet p b a ≠ 0) :
    Convex.IsFace (convexHull ℝ ({p, b, a} : Set ℂ)) {p} := by
  have h2 : Convex.IsFace (convexHull ℝ ({p, b, a} : Set ℂ)) (segment ℝ p a) := by
    rw [show ({p, b, a} : Set ℂ) = {p, a, b} by ext; simp; tauto]
    exact isFace_convexHull_three_segment (by rw [triDet_swap]; exact neg_ne_zero.mpr hD)
  suffices segment ℝ p b ∩ segment ℝ p a = {p} from
    this ▸ (isFace_convexHull_three_segment hD).inter h2
  refine Subset.antisymm (fun w ⟨hw1, hw2⟩ => ?_)
    (singleton_subset_iff.mpr ⟨left_mem_segment _ _ _, left_mem_segment _ _ _⟩)
  obtain ⟨s, t, _, _, hst, rfl⟩ := hw1; obtain ⟨u, v, _, _, huv, heq⟩ := hw2
  obtain ⟨hv1, hv2, hv3⟩ := bcoords_verts hD
  have hβ1 := (bcoords_aff (p := p) (b := b) (a := a) hst p b).2.1
  have hβ2 := (bcoords_aff (p := p) (b := b) (a := a) huv p a).2.1
  rw [hv1.2.1, hv2.2.1] at hβ1; rw [hv1.2.1, hv3.2.1, heq] at hβ2
  simp [show t = 0 by linarith, show s = 1 by linarith]

private theorem triDet_pos_of_three {poly : Polygon ℂ 3} (hpos : poly.IsPositivelyOriented) :
    0 < triDet (poly 0) (poly 1) (poly 2) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin 3 => toLex ((poly k).re, (poly k).im)) Finset.univ_nonempty
  have him := hpos.im_div_pos_of_lexMin (i := i) fun k =>
    (Prod.Lex.le_iff.mp (hi k (Finset.mem_univ k))).elim
      (fun hlt => ⟨hlt.le, fun h => absurd h hlt.ne'⟩) fun ⟨heq, h⟩ => ⟨heq.le, fun _ => h⟩
  rw [inVec_def, outVec_def, Complex.div_im, ← sub_div] at him
  have hnum := (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr
    (outVec_def poly i ▸ hpos.isSimple.outVec_ne_zero i))).mp him
  have hrot : finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 ∧
      (finRotate 3).symm 0 = 2 ∧ (finRotate 3).symm 1 = 0 ∧ (finRotate 3).symm 2 = 1 :=
    ⟨rfl, rfl, rfl, (finRotate 3).symm_apply_eq.mpr rfl,
      (finRotate 3).symm_apply_eq.mpr rfl, (finRotate 3).symm_apply_eq.mpr rfl⟩
  have heq : triDet (poly i) (poly (finRotate 3 i)) (poly ((finRotate 3).symm i)) =
      triDet (poly 0) (poly 1) (poly 2) := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, hrot]
    · exact triDet_cycle _ _ _
    · rw [← triDet_cycle (poly 0) (poly 1) (poly 2), triDet_cycle]
  rw [← heq, triDet]; linarith

private theorem interior_convexHull_three_bcoords {a b c z : ℂ} (hD : triDet a b c ≠ 0)
    (hpos : 0 < bα a b c z ∧ 0 < bβ a b c z ∧ 0 < bγ a b c z) :
    z ∈ interior (convexHull ℝ ({a, b, c} : Set ℂ)) := by
  have cβ : Continuous (bβ a b c) := by unfold bβ; fun_prop
  have cγ : Continuous (bγ a b c) := by unfold bγ; fun_prop
  have hsub : {w : ℂ | 0 < bα a b c w ∧ 0 < bβ a b c w ∧ 0 < bγ a b c w} ⊆
      convexHull ℝ ({a, b, c} : Set ℂ) :=
    fun _ hw => (mem_convexHull_three_iff hD).mpr ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
  exact interior_maximal hsub
    ((isOpen_lt continuous_const ((continuous_const.sub cβ).sub cγ)).inter
      ((isOpen_lt continuous_const cβ).inter (isOpen_lt continuous_const cγ))) hpos

/-- **Triangle closed region**: the closed Jordan region of a positively oriented planar triangle
equals the convex hull of its three vertices. -/
theorem IsPositivelyOriented.closedRegion_eq_convexHull_three {poly : Polygon ℂ 3}
    (hpos : poly.IsPositivelyOriented) :
    poly.closedRegion = convexHull ℝ ({poly 0, poly 1, poly 2} : Set ℂ) := by
  have hD : triDet (poly 0) (poly 1) (poly 2) ≠ 0 := (triDet_pos_of_three hpos).ne'
  have hTcomp := (Set.toFinite ({poly 0, poly 1, poly 2} : Set ℂ)).isCompact_convexHull ℝ
  have hbd : poly.boundary ℝ ⊆ convexHull ℝ ({poly 0, poly 1, poly 2} : Set ℂ) := by
    intro z hz; obtain ⟨k, hk⟩ := mem_iUnion.mp hz; rw [edgeSet, affineSegment_eq_segment] at hk
    refine (convex_convexHull ℝ _).segment_subset ?_ ?_ hk <;>
      exact subset_convexHull ℝ _ (by fin_cases k <;> simp [finRotate_apply])
  refine Subset.antisymm ((filledHull_subset_closedConvexHull ⟨poly 0,
      poly.apply_mem_boundary ℝ 0⟩).trans (closedConvexHull_min hbd (convex_convexHull ℝ _)
      hTcomp.isClosed)) (subset_filledHull_of_frontier_subset hTcomp.isBounded fun w hw => ?_)
  have hwT : w ∈ convexHull ℝ ({poly 0, poly 1, poly 2} : Set ℂ) := by
    have := hw.1; rwa [hTcomp.isClosed.closure_eq] at this
  rcases mem_convexHull_three_edges_of_not_pos hD hwT
      (fun h => hw.2 (interior_convexHull_three_bcoords hD h)) with h | h | h
  · exact mem_iUnion.mpr ⟨0, by rwa [edgeSet, affineSegment_eq_segment, show finRotate 3 0 = 1
      from rfl]⟩
  · exact mem_iUnion.mpr ⟨1, by rwa [edgeSet, affineSegment_eq_segment, show finRotate 3 1 = 2
      from rfl]⟩
  · exact mem_iUnion.mpr ⟨2, by rwa [edgeSet, affineSegment_eq_segment, show finRotate 3 2 = 0
      from rfl]⟩
end ClosedRegion

/-! ### Section 3: Closed Region Splitting Decomposition along an Internal Diagonal -/

section SplitDecomposition
variable {n : ℕ}

private theorem finRotate_eq_add_one' {m : ℕ} (k : Fin m) (hk : k.val + 1 < m) :
    finRotate m k = ⟨k.val + 1, hk⟩ := Fin.ext (Fin.coe_finRotate_of_add_one_lt hk)

private theorem finRotate_eq_zero_of_last {m : ℕ} [NeZero m] (k : Fin m)
    (hk : ¬ k.val + 1 < m) : finRotate m k = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  exact (Fin.ext (by have := k.isLt; simp; omega) : k = Fin.last r) ▸ finRotate_last

private theorem splitLeft_edgeSet_of_lt' {poly : Polygon ℂ n} {j : Fin n}
    {k : Fin (j.val + 1)} (hk : k.val < j.val) :
    (poly.splitLeft j).edgeSet ℝ k = poly.edgeSet ℝ ⟨k.val, by have := j.isLt; omega⟩ := by
  have := j.isLt; simp [edgeSet, finRotate_eq_add_one' k (by omega),
    finRotate_eq_add_one' (⟨k.val, by omega⟩ : Fin n) (by dsimp; omega)]

private theorem splitLeft_edgeSet_last' (poly : Polygon ℂ n) (j : Fin n) :
    (poly.splitLeft j).edgeSet ℝ (Fin.last j.val) =
      segment ℝ (poly j) (poly ⟨0, by have := j.isLt; omega⟩) := by
  rw [edgeSet, finRotate_last, affineSegment_eq_segment]; simp

private theorem splitRight_edgeSet_of_lt' {poly : Polygon ℂ n} {j : Fin n}
    {k : Fin (n - j.val + 1)} (hk : k.val < n - j.val) :
    (poly.splitRight j).edgeSet ℝ k = poly.edgeSet ℝ ⟨j.val + k.val, by omega⟩ := by
  have : NeZero n := ⟨by omega⟩; rw [edgeSet, edgeSet, finRotate_eq_add_one' k (by omega)]
  by_cases hk1 : k.val + 1 < n - j.val
  · rw [finRotate_eq_add_one' (⟨j.val + k.val, by omega⟩ : Fin n) (by dsimp; omega)]
    simp [splitRight_apply, hk, hk1, add_assoc]
  · rw [finRotate_eq_zero_of_last ⟨j.val + k.val, by omega⟩ (by dsimp; omega)]
    simp [splitRight_apply, hk, hk1]

private theorem splitRight_edgeSet_last' (poly : Polygon ℂ n) (j : Fin n) :
    (poly.splitRight j).edgeSet ℝ (Fin.last (n - j.val)) =
      segment ℝ (poly ⟨0, by have := j.isLt; omega⟩) (poly j) := by
  have := j.isLt; rw [edgeSet, finRotate_last, affineSegment_eq_segment]
  simp [splitRight_apply, show 0 < n - j.val by omega]

private theorem splitLeft_bd_in_int {poly : Polygon ℂ n} {j : Fin n} {z : ℂ}
    (hzP : z ∈ poly.interiorRegion) (hzL : z ∈ (poly.splitLeft j).boundary ℝ) :
    z ∈ segment ℝ (poly ⟨0, by have := j.isLt; omega⟩) (poly j) := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hzL
  by_cases hlt : k.val < j.val
  · exact absurd (mem_iUnion.mpr ⟨_, splitLeft_edgeSet_of_lt' hlt ▸ hk⟩)
      (mem_interiorRegion_iff.mp hzP).2
  · rwa [show k = Fin.last j.val from Fin.ext (by have := k.isLt; simp; omega),
      splitLeft_edgeSet_last', segment_symm] at hk

private theorem splitRight_bd_in_int {poly : Polygon ℂ n} {j : Fin n} {z : ℂ}
    (hzP : z ∈ poly.interiorRegion) (hzR : z ∈ (poly.splitRight j).boundary ℝ) :
    z ∈ segment ℝ (poly ⟨0, by have := j.isLt; omega⟩) (poly j) := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hzR
  by_cases hlt : k.val < n - j.val
  · exact absurd (mem_iUnion.mpr ⟨_, splitRight_edgeSet_of_lt' hlt ▸ hk⟩)
      (mem_interiorRegion_iff.mp hzP).2
  · rwa [show k = Fin.last (n - j.val) from Fin.ext (by have := k.isLt; simp; omega),
      splitRight_edgeSet_last'] at hk

private theorem mem_segment_cases {x y z : ℂ} (hz : z ∈ segment ℝ x y) :
    z ∈ openSegment ℝ x y ∨ z = x ∨ z = y := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  rcases hs.eq_or_lt with rfl | hs'
  · exact Or.inr (Or.inr (by simp [show t = 1 by linarith]))
  · exact ht.eq_or_lt.elim (fun h => Or.inr (Or.inl (by subst h; simp [show s = 1 by linarith])))
      fun ht' => Or.inl ⟨s, t, hs', ht', hst, rfl⟩

private theorem split_closedRegion_subset {poly : Polygon ℂ n} {j : Fin n} (hjn : j.val + 2 ≤ n)
    (hdiag : openSegment ℝ (poly ⟨0, by omega⟩) (poly j) ⊆ poly.interiorRegion) :
    (poly.splitLeft j).closedRegion ⊆ poly.closedRegion ∧
      (poly.splitRight j).closedRegion ⊆ poly.closedRegion := by
  have hseg : segment ℝ (poly ⟨0, by omega⟩) (poly j) ⊆ poly.closedRegion := fun z hz => by
    rcases mem_segment_cases hz with ho | rfl | rfl
    · exact (mem_interiorRegion_iff.mp (hdiag ho)).1
    · exact poly.boundary_subset_closedRegion (poly.apply_mem_boundary ℝ _)
    · exact poly.boundary_subset_closedRegion (poly.apply_mem_boundary ℝ j)
  refine ⟨(filledHull_mono fun z hz => ?_).trans filledHull_idem',
    (filledHull_mono fun z hz => ?_).trans filledHull_idem'⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    by_cases hlt : k.val < j.val
    · exact poly.boundary_subset_closedRegion
        (mem_iUnion.mpr ⟨_, splitLeft_edgeSet_of_lt' hlt ▸ hk⟩)
    · rw [show k = Fin.last j.val from Fin.ext (by have := k.isLt; simp; omega),
        splitLeft_edgeSet_last', segment_symm] at hk; exact hseg hk
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    by_cases hlt : k.val < n - j.val
    · exact poly.boundary_subset_closedRegion
        (mem_iUnion.mpr ⟨_, splitRight_edgeSet_of_lt' hlt ▸ hk⟩)
    · rw [show k = Fin.last (n - j.val) from Fin.ext (by have := k.isLt; simp; omega),
        splitRight_edgeSet_last'] at hk; exact hseg hk

private theorem split_boundary_inter {poly : Polygon ℂ n} (h : poly.IsSimple ℝ)
    {j : Fin n} (hj2 : 2 ≤ j.val) (hjn : j.val + 2 ≤ n) :
    (poly.splitLeft j).boundary ℝ ∩ (poly.splitRight j).boundary ℝ =
      segment ℝ (poly ⟨0, by omega⟩) (poly j) := by
  have : NeZero n := ⟨by omega⟩
  refine Subset.antisymm (fun z ⟨hzL, hzR⟩ => ?_) fun z hz =>
    ⟨mem_iUnion.mpr ⟨Fin.last j.val, by rwa [splitLeft_edgeSet_last', segment_symm]⟩,
      mem_iUnion.mpr ⟨Fin.last (n - j.val), by rwa [splitRight_edgeSet_last']⟩⟩
  obtain ⟨k₁, hk₁⟩ := mem_iUnion.mp hzL; obtain ⟨k₂, hk₂⟩ := mem_iUnion.mp hzR
  by_cases h1 : k₁.val < j.val
  · by_cases h2 : k₂.val < n - j.val
    · rw [splitLeft_edgeSet_of_lt' h1] at hk₁; rw [splitRight_edgeSet_of_lt' h2] at hk₂
      have hne : (⟨k₁.val, by omega⟩ : Fin n) ≠ ⟨j.val + k₂.val, by omega⟩ :=
        fun he => by have := congrArg Fin.val he; dsimp at this; omega
      rcases h.eq_vertex_of_mem_edgeSet hne hk₁ hk₂ with ⟨he, rfl⟩ | ⟨he, rfl⟩
      · have hval := congrArg Fin.val he
        rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)] at hval
        have hkj : j.val + k₂.val = j.val := by dsimp at hval; omega
        rw [show (⟨j.val + k₂.val, by omega⟩ : Fin n) = j from Fin.ext hkj]
        exact right_mem_segment _ _ _
      · by_cases hlt2 : j.val + k₂.val + 1 < n
        · have hval := congrArg Fin.val he
          rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)] at hval; dsimp at hval; omega
        · rw [finRotate_eq_zero_of_last ⟨j.val + k₂.val, by omega⟩ (by dsimp; omega)] at he
          rw [show (⟨k₁.val, by omega⟩ : Fin n) = ⟨0, by omega⟩ from he]
          exact left_mem_segment _ _ _
    · rwa [show k₂ = Fin.last (n - j.val) from Fin.ext (by have := k₂.isLt; simp; omega),
        splitRight_edgeSet_last'] at hk₂
  · rwa [show k₁ = Fin.last j.val from Fin.ext (by have := k₁.isLt; simp; omega),
      splitLeft_edgeSet_last', segment_symm] at hk₁

private theorem disjoint_int_closed_of_opp_edge {m₁ m₂ : ℕ} [NeZero m₁]
    {P₁ : Polygon ℂ m₁} {P₂ : Polygon ℂ m₂} (h1 : P₁.IsPositivelyOriented)
    (h2 : P₂.IsPositivelyOriented) (e₁ : Fin m₁) (e₂ : Fin m₂)
    (hmid : P₁.edgePath ℝ e₁ (1 / 2) = P₂.edgePath ℝ e₂ (1 / 2))
    (hout : P₁.outVec e₁ = -P₂.outVec e₂) (hdisj : Disjoint P₁.interiorRegion (P₂.boundary ℝ))
    {z : ℂ} (hz1 : z ∈ P₁.interiorRegion) : z ∉ P₂.closedRegion := fun hz2 => by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨ε, hε1, hε2⟩ := ((h1.left_eventually_mem_interiorRegion e₁ (1 / 2) hh).and
    (h2.right_eventually_notMem_filledHull e₂ hh)).exists
  refine hε2 (h1.isSimple.isConnected_interiorRegion.isPreconnected.subset_filledHull hdisj
    ⟨z, hz1, hz2⟩ ?_)
  have h' := hε1; rw [hmid, hout] at h'; simpa [mul_neg, smul_neg, sub_eq_add_neg] using h'

/-- **Splitting intersection**: the closed regions of the two subpolygons obtained by splitting
along an internal diagonal `(0, j)` meet precisely along the closed diagonal segment. -/
theorem IsPositivelyOriented.closedRegion_split_inter {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) {j : Fin n} (hj2 : 2 ≤ j.val) (hjn : j.val + 2 ≤ n)
    (hdiag : openSegment ℝ (poly ⟨0, by omega⟩) (poly j) ⊆ poly.interiorRegion) :
    (poly.splitLeft j).closedRegion ∩ (poly.splitRight j).closedRegion =
      segment ℝ (poly ⟨0, by omega⟩) (poly j) := by
  have : NeZero n := ⟨by omega⟩
  set L := poly.splitLeft j; set R := poly.splitRight j
  obtain ⟨hLpos, hRpos⟩ := hpos.split_isPositivelyOriented hj2 hjn hdiag
  obtain ⟨hLsub, hRsub⟩ := split_closedRegion_subset hjn hdiag
  have hLint : L.interiorRegion ⊆ poly.interiorRegion := by
    rw [← hLpos.isSimple.interior_closedRegion, ← hpos.isSimple.interior_closedRegion]
    exact interior_mono hLsub
  have hRint : R.interiorRegion ⊆ poly.interiorRegion := by
    rw [← hRpos.isSimple.interior_closedRegion, ← hpos.isSimple.interior_closedRegion]
    exact interior_mono hRsub
  have hmid : L.edgePath ℝ (Fin.last j.val) (1 / 2) =
      R.edgePath ℝ (Fin.last (n - j.val)) (1 / 2) := by
    simp only [edgePath, finRotate_last, AffineMap.lineMap_apply_module', L, R, splitLeft_apply,
      splitRight_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_zero,
      show 0 < n - j.val by omega, add_zero, real_smul]; push_cast; ring
  have hout : L.outVec (Fin.last j.val) = -R.outVec (Fin.last (n - j.val)) := by
    simp only [outVec_def, finRotate_last, L, R, splitLeft_apply, splitRight_apply, Fin.val_last,
      lt_self_iff_false, ↓reduceDIte, Fin.val_zero, show 0 < n - j.val by omega, add_zero]; ring
  have hnotL : ∀ z ∈ L.interiorRegion, z ∉ R.closedRegion := fun z hz =>
    disjoint_int_closed_of_opp_edge hLpos hRpos _ _ hmid hout
      (disjoint_left.mpr fun w hwL hwRb => (mem_interiorRegion_iff.mp hwL).2
        (mem_iUnion.mpr ⟨Fin.last j.val, by
          rw [splitLeft_edgeSet_last', segment_symm]
          exact splitRight_bd_in_int (hLint hwL) hwRb⟩)) hz
  have hnotR : ∀ z ∈ R.interiorRegion, z ∉ L.closedRegion := fun z hz =>
    disjoint_int_closed_of_opp_edge hRpos hLpos _ _ hmid.symm (by rw [hout, neg_neg])
      (disjoint_left.mpr fun w hwR hwLb => (mem_interiorRegion_iff.mp hwR).2
        (mem_iUnion.mpr ⟨Fin.last (n - j.val), by
          rw [splitRight_edgeSet_last']; exact splitLeft_bd_in_int (hRint hwR) hwLb⟩)) hz
  rw [← split_boundary_inter hpos.isSimple hj2 hjn]
  exact Subset.antisymm (fun z ⟨hzL, hzR⟩ =>
    ⟨(closedRegion_eq_boundary_union_interiorRegion L ▸ hzL).resolve_right (hnotL z · hzR),
     (closedRegion_eq_boundary_union_interiorRegion R ▸ hzR).resolve_right (hnotR z · hzL)⟩)
    (inter_subset_inter (boundary_subset_closedRegion _) (boundary_subset_closedRegion _))

private theorem mem_closedRegion_of_left_halfball {m : ℕ} {P : Polygon ℂ m}
    (hP : P.IsPositivelyOriented) (e : Fin m) {t₀ δ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    {z w v : ℂ} (hv : v ≠ 0) (he : P.edgePath ℝ e t₀ = z) (ho : P.outVec e = v)
    (hw : w ∈ ball z δ) (hwpos : 0 < (v⁻¹ * (w - z)).im)
    (hdisj : Disjoint {y ∈ ball z δ | 0 < (v⁻¹ * (y - z)).im} (P.boundary ℝ)) :
    w ∈ P.closedRegion := by
  have h1 : Convex ℝ {y : ℂ | 0 < (v⁻¹ * (y - z)).im} := fun x hx y hy a b ha hb hab => by
    have hx' : 0 < (v⁻¹ * (x - z)).im := hx; have hy' : 0 < (v⁻¹ * (y - z)).im := hy
    change 0 < (v⁻¹ * (a • x + b • y - z)).im
    rw [show a • x + b • y - z = a • (x - z) + b • (y - z) by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul], mul_add, add_im,
      real_smul, real_smul, mul_left_comm v⁻¹ (a : ℂ), mul_left_comm v⁻¹ (b : ℂ),
      im_ofReal_mul, im_ofReal_mul]
    rcases ha.eq_or_lt with rfl | _
    · rw [zero_mul, zero_add, show b = 1 by linarith, one_mul]; exact hy'
    · nlinarith
  obtain ⟨ε, hεP, hεioo⟩ := ((hP.left_eventually_mem_interiorRegion e t₀ ht₀).and
    (Ioo_mem_nhdsGT (div_pos hδ (norm_pos_iff.mpr hv)))).exists
  rw [he, ho] at hεP
  refine ((convex_ball z δ).inter h1).isPreconnected.subset_filledHull hdisj
    ⟨z + ε • (I * v), ⟨?_, ?_⟩, (mem_interiorRegion_iff.mp hεP).1⟩ ⟨hw, hwpos⟩
  · simpa [dist_eq_norm, norm_smul, abs_of_pos hεioo.1] using
      (lt_div_iff₀ (norm_pos_iff.mpr hv)).mp hεioo.2
  · change 0 < (v⁻¹ * (z + ε • (I * v) - z)).im
    rw [add_sub_cancel_left, real_smul, show v⁻¹ * ((ε : ℂ) * (I * v)) = (ε : ℂ) * I by
      field_simp [hv]]; simpa using hεioo.1

/-- **Splitting union**: splitting a positively oriented simple polygon along an internal diagonal
`(0, j)` partitions its closed region into the union of the two subpolygons' closed regions. -/
theorem IsPositivelyOriented.closedRegion_split {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) {j : Fin n} (hj2 : 2 ≤ j.val) (hjn : j.val + 2 ≤ n)
    (hdiag : openSegment ℝ (poly ⟨0, by omega⟩) (poly j) ⊆ poly.interiorRegion) :
    poly.closedRegion = (poly.splitLeft j).closedRegion ∪ (poly.splitRight j).closedRegion := by
  classical
  have : NeZero n := ⟨by omega⟩
  set p0 : Fin n := ⟨0, by omega⟩; set L := poly.splitLeft j; set R := poly.splitRight j
  set U := L.closedRegion ∪ R.closedRegion
  obtain ⟨hLpos, hRpos⟩ := hpos.split_isPositivelyOriented hj2 hjn hdiag
  obtain ⟨hLsub, hRsub⟩ := split_closedRegion_subset hjn hdiag
  have hLint : L.interiorRegion ⊆ poly.interiorRegion := by
    rw [← hLpos.isSimple.interior_closedRegion, ← hpos.isSimple.interior_closedRegion]
    exact interior_mono hLsub
  have hRint : R.interiorRegion ⊆ poly.interiorRegion := by
    rw [← hRpos.isSimple.interior_closedRegion, ← hpos.isSimple.interior_closedRegion]
    exact interior_mono hRsub
  have hbd : poly.boundary ℝ ⊆ U := fun z hz => by
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    by_cases hlt : k.val < j.val
    · exact Or.inl (L.boundary_subset_closedRegion (mem_iUnion.mpr
        ⟨⟨k.val, by omega⟩, by rwa [splitLeft_edgeSet_of_lt' hlt]⟩))
    · have hklt : k.val - j.val < n - j.val := by have := k.isLt; omega
      have hk' : j.val + (k.val - j.val) = k.val := by omega
      exact Or.inr (R.boundary_subset_closedRegion (mem_iUnion.mpr ⟨⟨k.val - j.val, by omega⟩,
        by rw [splitRight_edgeSet_of_lt' hklt]; simpa [hk'] using hk⟩))
  have hWopen : IsOpen (poly.interiorRegion ∩ U) := by
    rw [isOpen_iff_mem_nhds]; rintro z ⟨hzP, hzU⟩
    by_cases hzL : z ∈ L.interiorRegion
    · exact mem_of_superset (hLpos.isSimple.isOpen_interiorRegion.mem_nhds hzL)
        fun w hw => ⟨hLint hw, Or.inl (L.interiorRegion_subset_closedRegion hw)⟩
    · by_cases hzR : z ∈ R.interiorRegion
      · exact mem_of_superset (hRpos.isSimple.isOpen_interiorRegion.mem_nhds hzR)
          fun w hw => ⟨hRint hw, Or.inr (R.interiorRegion_subset_closedRegion hw)⟩
      · have hzseg : z ∈ segment ℝ (poly p0) (poly j) := hzU.elim
          (fun h => splitLeft_bd_in_int hzP
            ((closedRegion_eq_boundary_union_interiorRegion L ▸ h).resolve_right hzL))
          (fun h => splitRight_bd_in_int hzP
            ((closedRegion_eq_boundary_union_interiorRegion R ▸ h).resolve_right hzR))
        have hzopen : z ∈ openSegment ℝ (poly p0) (poly j) :=
          (mem_segment_cases hzseg).resolve_right fun h => (mem_interiorRegion_iff.mp hzP).2
            (h.elim (· ▸ poly.apply_mem_boundary ℝ p0) (· ▸ poly.apply_mem_boundary ℝ j))
        obtain ⟨t₀, ht₀, htz⟩ := (openSegment_eq_image' ℝ (poly p0) (poly j)) ▸ hzopen
        set u := poly p0 - poly j
        have hu : u ≠ 0 := sub_ne_zero.mpr fun he => by
          have := congrArg Fin.val (hpos.isSimple.injective he); dsimp [p0] at this; omega
        have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
        obtain ⟨δ₁, hδ₁, hball₁⟩ := isOpen_iff.mp hpos.isSimple.isOpen_interiorRegion z hzP
        set δ := min δ₁ (min (t₀ * ‖u‖) ((1 - t₀) * ‖u‖))
        have hδ : 0 < δ :=
          lt_min hδ₁ (lt_min (mul_pos ht₀.1 hun) (mul_pos (sub_pos.mpr ht₀.2) hun))
        refine mem_of_superset (ball_mem_nhds z hδ) fun w hw =>
          ⟨hball₁ (ball_subset_ball (min_le_left _ _) hw), ?_⟩
        have hf0 : ∀ y ∈ segment ℝ (poly p0) (poly j), (u⁻¹ * (y - z)).im = 0 := by
          rintro y ⟨a, b, _, _, hab, rfl⟩
          rw [show a • poly p0 + b • poly j - z = (t₀ - b) • u by
            rw [← htz, show a = 1 - b by linarith]; simp only [u, real_smul, ofReal_sub,
              ofReal_one]; ring, real_smul, mul_left_comm, inv_mul_cancel₀ hu, mul_one, ofReal_im]
        rcases lt_trichotomy (u⁻¹ * (w - z)).im 0 with hneg | hzero | hpos_f
        · refine Or.inr (mem_closedRegion_of_left_halfball hRpos (Fin.last (n - j.val)) ht₀ hδ
            (neg_ne_zero.mpr hu) (by rw [← htz, edgePath, finRotate_last,
              AffineMap.lineMap_apply_module']; simp [splitRight_apply,
              show 0 < n - j.val by omega, add_comm]; rfl) (by simp [outVec_def,
              splitRight_apply, show 0 < n - j.val by omega, u, p0]) hw
            (by rw [inv_neg, neg_mul, neg_im]; exact neg_pos.mpr hneg)
            (disjoint_left.mpr fun y ⟨hyb, hyf⟩ hyRb => by
              have h0 := hf0 y (splitRight_bd_in_int
                (hball₁ (ball_subset_ball (min_le_left _ _) hyb)) hyRb)
              simp only [inv_neg, neg_mul, neg_im, neg_pos] at hyf; linarith))
        · set r := (u⁻¹ * (w - z)).re
          have hwr : w - z = r • u := by
            rw [real_smul, ← (Complex.ext rfl (by simpa using hzero) : u⁻¹ * (w - z) = r),
              mul_comm, mul_inv_cancel_left₀ hu]
          have hr_abs : |r| * ‖u‖ < min (t₀ * ‖u‖) ((1 - t₀) * ‖u‖) := by
            simpa [dist_eq_norm, hwr, norm_smul] using (mem_ball.mp hw).trans_le (min_le_right _ _)
          have hr1 := abs_lt.mp ((mul_lt_mul_iff_left₀ hun).mp (hr_abs.trans_le (min_le_left _ _)))
          have hr2 := abs_lt.mp ((mul_lt_mul_iff_left₀ hun).mp (hr_abs.trans_le (min_le_right _ _)))
          refine Or.inl (L.boundary_subset_closedRegion (mem_iUnion.mpr ⟨Fin.last j.val, ?_⟩))
          rw [splitLeft_edgeSet_last', segment_symm]
          refine ⟨1 - (t₀ - r), t₀ - r, by linarith, by linarith, by ring, ?_⟩
          rw [show w = z + r • u by linear_combination hwr, ← htz]
          simp only [u, real_smul, ofReal_sub, ofReal_one]; ring
        · exact Or.inl (mem_closedRegion_of_left_halfball hLpos (Fin.last j.val)
            ⟨sub_pos.mpr ht₀.2, sub_lt_self 1 ht₀.1⟩ hδ hu (by
              rw [← htz, edgePath, finRotate_last, AffineMap.lineMap_apply_module']
              simp only [splitLeft_apply, Fin.val_last, Fin.val_zero, real_smul, ofReal_sub,
                ofReal_one]; ring) (by simp [outVec_def, splitLeft_apply, u, p0]) hw hpos_f
            (disjoint_left.mpr fun y ⟨hyb, hyf⟩ hyLb => by
              linarith [hf0 y (splitLeft_bd_in_int
                (hball₁ (ball_subset_ball (min_le_left _ _) hyb)) hyLb)]))
  have hmo : (1 / 2 : ℝ) • poly p0 + (1 / 2 : ℝ) • poly j ∈ openSegment ℝ (poly p0) (poly j) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmU : (1 / 2 : ℝ) • poly p0 + (1 / 2 : ℝ) • poly j ∈ U := Or.inl
    (L.boundary_subset_closedRegion (mem_iUnion.mpr ⟨Fin.last j.val, by
      rw [splitLeft_edgeSet_last', segment_symm]; exact openSegment_subset_segment _ _ _ hmo⟩))
  refine Subset.antisymm (fun z hz =>
    (closedRegion_eq_boundary_union_interiorRegion poly ▸ hz).elim (hbd ·) fun hzP => ?_)
    (union_subset hLsub hRsub)
  by_contra hzU
  obtain ⟨_, _, hwW, hwUc⟩ := hpos.isSimple.isConnected_interiorRegion.isPreconnected
    (poly.interiorRegion ∩ U) Uᶜ hWopen ((isClosed_closedRegion L).union
      (isClosed_closedRegion R)).isOpen_compl
    (fun x hx => if hxU : x ∈ U then Or.inl ⟨hx, hxU⟩ else Or.inr hxU)
    ⟨_, hdiag hmo, hdiag hmo, hmU⟩ ⟨z, hzP, hzU⟩
  exact hwUc hwW.2
end SplitDecomposition

/-! ### Section 4: Simple-Polygon Triangulation and Polyhedral Subdivision -/

section Triangulation

private def IsConformingTriangle {n : ℕ} (poly : Polygon ℂ n) (T : Set ℂ) : Prop :=
  ∃ a b c : ℂ, a ∈ Set.range poly ∧ b ∈ Set.range poly ∧ c ∈ Set.range poly ∧
    triDet a b c ≠ 0 ∧ T = convexHull ℝ ({a, b, c} : Set ℂ) ∧ T ⊆ poly.closedRegion ∧
    ∀ u v : ℂ, (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a) →
      (∃ k : Fin n, openSegment ℝ u v = openSegment ℝ (poly k) (poly (finRotate n k))) ∨
        openSegment ℝ u v ⊆ poly.interiorRegion

private theorem left_notMem_openSegment' {u v : ℂ} (huv : u ≠ v) : u ∉ openSegment ℝ u v := by
  rintro ⟨s, t, _, ht, hst, heq⟩
  exact (smul_eq_zero.mp (show t • (v - u) = 0 by
    rw [show t • (v - u) = s • u + t • v - u by
      rw [show s = 1 - t by linarith]; simp only [real_smul, ofReal_sub, ofReal_one]; ring,
      heq, sub_self])).elim ht.ne' (sub_ne_zero.mpr huv.symm)

private theorem openSegment_eq_endpoints {u v x y : ℂ} (huv : u ≠ v)
    (heq : openSegment ℝ u v = openSegment ℝ x y) : (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have hcl : segment ℝ u v = segment ℝ x y := by
    rw [← closure_openSegment, ← closure_openSegment, heq]
  have hu : u = x ∨ u = y := (mem_segment_cases (hcl ▸ left_mem_segment ℝ u v)).resolve_left
    (heq ▸ left_notMem_openSegment' huv)
  have hv : v = x ∨ v = y := (mem_segment_cases (hcl ▸ right_mem_segment ℝ u v)).resolve_left
    (heq ▸ openSegment_symm ℝ u v ▸ left_notMem_openSegment' huv.symm)
  rcases hu with rfl | rfl <;> rcases hv with h | h <;>
    first | exact absurd h.symm huv | exact Or.inl ⟨rfl, h⟩ | exact Or.inr ⟨rfl, h⟩

private def EdgeCase (T : Set ℂ) (p q : ℂ) : Prop :=
  T ∩ segment ℝ p q = ∅ ∨ (T ∩ segment ℝ p q = {p} ∧ Convex.IsFace T {p}) ∨
  (T ∩ segment ℝ p q = {q} ∧ Convex.IsFace T {q}) ∨
  (T ∩ segment ℝ p q = segment ℝ p q ∧ Convex.IsFace T (segment ℝ p q) ∧
    Convex.IsFace T {p} ∧ Convex.IsFace T {q})

private theorem edgeCase_symm {T : Set ℂ} {p q : ℂ} (h : EdgeCase T p q) : EdgeCase T q p := by
  unfold EdgeCase at *; rw [segment_symm]
  rcases h with h | h | h | ⟨h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h4, h3⟩))

private theorem isFace_three_pair {a b c u v : ℂ} (hD : triDet a b c ≠ 0)
    (hu : u = a ∨ u = b ∨ u = c) (hv : v = a ∨ v = b ∨ v = c) (huv : u ≠ v) :
    Convex.IsFace (convexHull ℝ ({a, b, c} : Set ℂ)) (segment ℝ u v) := by
  have hbc : Convex.IsFace (convexHull ℝ ({a, b, c} : Set ℂ)) (segment ℝ b c) := by
    rw [show ({a, b, c} : Set ℂ) = {b, c, a} by ext; simp; tauto]
    exact isFace_convexHull_three_segment (by rwa [triDet_cycle])
  have hac : Convex.IsFace (convexHull ℝ ({a, b, c} : Set ℂ)) (segment ℝ a c) := by
    rw [show ({a, b, c} : Set ℂ) = {a, c, b} by ext; simp; tauto]
    exact isFace_convexHull_three_segment (by rw [triDet_swap]; exact neg_ne_zero.mpr hD)
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> first
    | exact absurd rfl huv | exact isFace_convexHull_three_segment hD | exact hac | exact hbc
    | (rw [segment_symm]; first | exact isFace_convexHull_three_segment hD | exact hac | exact hbc)

private theorem isConformingTriangle_edgeCase {m : ℕ} [NeZero m] {P : Polygon ℂ m}
    (hP : P.IsSimple ℝ) (e : Fin m) {T : Set ℂ} (hT : IsConformingTriangle P T) :
    EdgeCase T (P e) (P (finRotate m e)) := by
  set p := P e; set q := P (finRotate m e); set d := segment ℝ p q
  obtain ⟨a, b, c, ha, hb, hc, hD, rfl, hTsub, hedges⟩ := hT
  have hpq : p ≠ q := hP.hasNondegenerateEdges e
  have hbd_v : ∀ w ∈ Set.range P, w ∈ d → w = p ∨ w = q := by
    rintro _ ⟨k, rfl⟩ hwd
    by_cases h1 : k = e; · exact Or.inl (congrArg P h1)
    · by_cases h2 : k = finRotate m e; · exact Or.inr (congrArg P h2)
      · exact absurd (by rwa [edgeSet, affineSegment_eq_segment] : P k ∈ P.edgeSet ℝ e)
          (hP.apply_notMem_edgeSet h1 h2)
  have hopen_eq : ∀ u v, ((u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a)) →
      ∀ z ∈ openSegment ℝ u v, z ∈ d → (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
    intro u v huv z hzo hzd
    have hne : u ≠ v := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro h <;> subst h
      · exact hD (by simp [triDet])
      · exact hD (by simp [triDet]; ring)
      · exact hD (by simp [triDet])
    rcases hedges u v huv with ⟨k, hk⟩ | hint
    · have hke : k = e := by
        by_contra hkne
        have hzk : z ∈ P.edgeSet ℝ k := by
          rw [edgeSet, affineSegment_eq_segment]; exact openSegment_subset_segment _ _ _ (hk ▸ hzo)
        rcases hP.eq_vertex_of_mem_edgeSet hkne hzk (by rwa [edgeSet, affineSegment_eq_segment])
          with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
        · exact left_notMem_openSegment' (hP.hasNondegenerateEdges k).symm
            (by rw [openSegment_symm, ← hk]; exact hzo)
        · exact left_notMem_openSegment' (hP.hasNondegenerateEdges k) (hk ▸ hzo)
      subst hke; exact openSegment_eq_endpoints hne hk
    · exact absurd (mem_iUnion.mpr ⟨e, by rwa [edgeSet, affineSegment_eq_segment]⟩)
        (mem_interiorRegion_iff.mp (hint hzo)).2
  have hfv : ∀ w, (w = a ∨ w = b ∨ w = c) →
      Convex.IsFace (convexHull ℝ ({a, b, c} : Set ℂ)) {w} := by
    rintro w (rfl | rfl | rfl)
    · exact isFace_convexHull_three_vertex hD
    · rw [show ({a, w, c} : Set ℂ) = {w, c, a} by ext; simp; tauto]
      exact isFace_convexHull_three_vertex (by rwa [triDet_cycle])
    · rw [show ({a, b, w} : Set ℂ) = {w, a, b} by ext; simp; tauto]
      exact isFace_convexHull_three_vertex (by rwa [← triDet_cycle w a b])
  by_cases hpq_in : (p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c)
  · exact Or.inr (Or.inr (Or.inr ⟨inter_eq_right.mpr ((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by rcases hpq_in.1 with rfl | rfl | rfl <;> simp))
      (subset_convexHull ℝ _ (by rcases hpq_in.2 with rfl | rfl | rfl <;> simp))),
      isFace_three_pair hD hpq_in.1 hpq_in.2 hpq, hfv p hpq_in.1, hfv q hpq_in.2⟩))
  · have hverts : ∀ z ∈ convexHull ℝ ({a, b, c} : Set ℂ) ∩ d,
        (z = a ∨ z = b ∨ z = c) ∧ (z = p ∨ z = q) := fun z ⟨hzT, hzd⟩ => by
      have hnot : ¬ (0 < bα a b c z ∧ 0 < bβ a b c z ∧ 0 < bγ a b c z) := fun hpos =>
        (mem_interiorRegion_iff.mp (hP.interior_closedRegion ▸ interior_mono hTsub
          (interior_convexHull_three_bcoords hD hpos))).2
          (mem_iUnion.mpr ⟨e, by rwa [edgeSet, affineSegment_eq_segment]⟩)
      have hzV : z = a ∨ z = b ∨ z = c := by
        rcases mem_convexHull_three_edges_of_not_pos hD hzT hnot with hs | hs | hs
        · rcases mem_segment_cases hs with ho | rfl | rfl
          · rcases hopen_eq a b (Or.inl ⟨rfl, rfl⟩) z ho hzd with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd (by simp) hpq_in
          · simp
          · simp
        · rcases mem_segment_cases hs with ho | rfl | rfl
          · rcases hopen_eq b c (Or.inr (Or.inl ⟨rfl, rfl⟩)) z ho hzd with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd (by simp) hpq_in
          · simp
          · simp
        · rcases mem_segment_cases hs with ho | rfl | rfl
          · rcases hopen_eq c a (Or.inr (Or.inr ⟨rfl, rfl⟩)) z ho hzd with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd (by simp) hpq_in
          · simp
          · simp
      exact ⟨hzV, by rcases hzV with rfl | rfl | rfl <;> exact hbd_v z ‹_› hzd⟩
    by_cases hp : p = a ∨ p = b ∨ p = c
    · exact Or.inr (Or.inl ⟨Subset.antisymm (fun z hz => (hverts z hz).2.resolve_right fun hzq =>
          hpq_in ⟨hp, hzq ▸ (hverts z hz).1⟩) (singleton_subset_iff.mpr
          ⟨subset_convexHull ℝ _ (by rcases hp with rfl | rfl | rfl <;> simp),
            left_mem_segment _ _ _⟩), hfv p hp⟩)
    · by_cases hq : q = a ∨ q = b ∨ q = c
      · exact Or.inr (Or.inr (Or.inl ⟨Subset.antisymm (fun z hz =>
            (hverts z hz).2.resolve_left fun hzp => hp (hzp ▸ (hverts z hz).1))
            (singleton_subset_iff.mpr ⟨subset_convexHull ℝ _
              (by rcases hq with rfl | rfl | rfl <;> simp),
              right_mem_segment _ _ _⟩), hfv q hq⟩))
      · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun z hz =>
          (hverts z hz).2.elim (fun h => hp (h ▸ (hverts z hz).1))
            (fun h => hq (h ▸ (hverts z hz).1)))

private theorem isFace_inter_of_edgeCase {p q : ℂ} (hpq : p ≠ q) {T₁ T₂ : Set ℂ}
    (hsub : T₁ ∩ T₂ ⊆ segment ℝ p q) (h1 : EdgeCase T₁ p q) (h2 : EdgeCase T₂ p q) :
    Convex.IsFace T₁ (T₁ ∩ T₂) ∧ Convex.IsFace T₂ (T₁ ∩ T₂) := by
  rw [show T₁ ∩ T₂ = (T₁ ∩ segment ℝ p q) ∩ (T₂ ∩ segment ℝ p q) from Set.ext fun x =>
    ⟨fun hx => ⟨⟨hx.1, hsub hx⟩, ⟨hx.2, hsub hx⟩⟩, fun hx => ⟨hx.1.1, hx.2.1⟩⟩]
  have hp_m : {p} ∩ segment ℝ p q = {p} :=
    inter_eq_left.mpr (singleton_subset_iff.mpr (left_mem_segment _ _ _))
  have hq_m : {q} ∩ segment ℝ p q = {q} :=
    inter_eq_left.mpr (singleton_subset_iff.mpr (right_mem_segment _ _ _))
  have hpq_d : ({p} : Set ℂ) ∩ {q} = ∅ := by ext x; simp [hpq]
  have hqp_d : ({q} : Set ℂ) ∩ {p} = ∅ := by ext x; simp [hpq.symm]
  rcases h1 with h1 | ⟨h1, hf1⟩ | ⟨h1, hf1⟩ | ⟨h1, hfd1, hfp1, hfq1⟩ <;>
    rcases h2 with h2 | ⟨h2, hf2⟩ | ⟨h2, hf2⟩ | ⟨h2, hfd2, hfp2, hfq2⟩ <;> rw [h1, h2]
  all_goals first
    | (rw [empty_inter]; exact ⟨Convex.isFace_empty _, Convex.isFace_empty _⟩)
    | (rw [inter_empty]; exact ⟨Convex.isFace_empty _, Convex.isFace_empty _⟩)
    | (rw [inter_self]; exact ⟨hf1, hf2⟩) | (rw [inter_self]; exact ⟨hfd1, hfd2⟩)
    | (rw [hpq_d]; exact ⟨Convex.isFace_empty _, Convex.isFace_empty _⟩)
    | (rw [hqp_d]; exact ⟨Convex.isFace_empty _, Convex.isFace_empty _⟩)
    | (rw [hp_m]; exact ⟨hf1, hfp2⟩) | (rw [hq_m]; exact ⟨hf1, hfq2⟩)
    | (rw [inter_comm, hp_m]; exact ⟨hfp1, hf2⟩) | (rw [inter_comm, hq_m]; exact ⟨hfq1, hf2⟩)

private theorem isConformingTriangle_iterate_rotate {n : ℕ} {poly : Polygon ℂ n}
    (t : ℕ) {T : Set ℂ} (hT : IsConformingTriangle (Polygon.rotate^[t] poly) T) :
    IsConformingTriangle poly T := by
  have hiter : ∀ (k : ℕ) (P : Polygon ℂ n) (i : Fin n),
      (Polygon.rotate^[k] P) i = P ((finRotate n)^[k] i) := fun k => by
    induction k with
    | zero => intro _ _; rfl
    | succ k ihk => intro P i; rw [Function.iterate_succ_apply, ihk, rotate_apply,
        Function.iterate_succ_apply']
  obtain ⟨a, b, c, ha, hb, hc, hD, hTeq, hTsub, hedges⟩ := hT
  have hrg : Set.range (Polygon.rotate^[t] poly) ⊆ Set.range poly := fun _ ⟨k, hk⟩ =>
    ⟨_, (hiter t poly k).symm.trans hk⟩
  refine ⟨a, b, c, hrg ha, hrg hb, hrg hc, hD, hTeq, closedRegion_iterate_rotate poly t ▸ hTsub,
    fun u v huv => (hedges u v huv).imp (fun ⟨k, hk⟩ => ⟨(finRotate n)^[t] k, ?_⟩)
      (interiorRegion_iterate_rotate' poly t ▸ ·)⟩
  rw [hk, hiter, hiter, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

private theorem isConformingTriangle_split {n : ℕ} {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) {j : Fin n} (hj2 : 2 ≤ j.val) (hjn : j.val + 2 ≤ n)
    (hdiag : openSegment ℝ (poly ⟨0, by omega⟩) (poly j) ⊆ poly.interiorRegion) {T : Set ℂ} :
    (IsConformingTriangle (poly.splitLeft j) T → IsConformingTriangle poly T) ∧
    (IsConformingTriangle (poly.splitRight j) T → IsConformingTriangle poly T) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hLpos, hRpos⟩ := hpos.split_isPositivelyOriented hj2 hjn hdiag
  obtain ⟨hLsub, hRsub⟩ := split_closedRegion_subset hjn hdiag
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hD, hTeq, hTsub, hedges⟩
    have hrg : Set.range (poly.splitLeft j) ⊆ Set.range poly := fun _ ⟨k, hk⟩ =>
      ⟨⟨k.val, by have := k.isLt; omega⟩, (splitLeft_apply _ _ _).symm.trans hk⟩
    refine ⟨a, b, c, hrg ha, hrg hb, hrg hc, hD, hTeq, hTsub.trans hLsub, fun u v huv => ?_⟩
    rcases hedges u v huv with ⟨k, hk⟩ | hint
    · by_cases hlt : k.val < j.val
      · refine Or.inl ⟨⟨k.val, by omega⟩, ?_⟩
        rw [hk, finRotate_eq_add_one' k (by omega),
          finRotate_eq_add_one' (⟨k.val, by omega⟩ : Fin n) (by dsimp; omega)]
        simp [splitLeft_apply]
      · rw [show k = Fin.last j.val from Fin.ext (by have := k.isLt; simp; omega),
          finRotate_last] at hk
        refine Or.inr ?_; rw [hk, openSegment_symm]; simpa [splitLeft_apply] using hdiag
    · exact Or.inr (hint.trans (hLpos.isSimple.interior_closedRegion ▸
        hpos.isSimple.interior_closedRegion ▸ interior_mono hLsub))
  · rintro ⟨a, b, c, ha, hb, hc, hD, hTeq, hTsub, hedges⟩
    have hrg : Set.range (poly.splitRight j) ⊆ Set.range poly := by
      rintro _ ⟨k, rfl⟩; rw [splitRight_apply]; split_ifs <;> exact mem_range_self _
    refine ⟨a, b, c, hrg ha, hrg hb, hrg hc, hD, hTeq, hTsub.trans hRsub, fun u v huv => ?_⟩
    rcases hedges u v huv with ⟨k, hk⟩ | hint
    · by_cases hlt : k.val < n - j.val
      · refine Or.inl ⟨⟨j.val + k.val, by omega⟩, ?_⟩
        rw [hk, finRotate_eq_add_one' k (by omega)]
        by_cases hk1 : k.val + 1 < n - j.val
        · rw [finRotate_eq_add_one' (⟨j.val + k.val, by omega⟩ : Fin n) (by dsimp; omega)]
          simp [splitRight_apply, hlt, hk1, add_assoc]
        · rw [finRotate_eq_zero_of_last ⟨j.val + k.val, by omega⟩ (by dsimp; omega)]
          simp [splitRight_apply, hlt, hk1]
      · rw [show k = Fin.last (n - j.val) from Fin.ext (by have := k.isLt; simp; omega),
          finRotate_last] at hk
        refine Or.inr ?_; rw [hk]
        simpa [splitRight_apply, show 0 < n - j.val by omega] using hdiag
    · exact Or.inr (hint.trans (hRpos.isSimple.interior_closedRegion ▸
        hpos.isSimple.interior_closedRegion ▸ interior_mono hRsub))

private theorem IsPositivelyOriented.exists_conformingTriangulation {n : ℕ} {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) :
    ∃ cells : Finset (Set ℂ), PaperLib.Polygon.IsPolyhedralSubdivision poly.closedRegion cells ∧
      ∀ C ∈ cells, IsConformingTriangle poly C := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h3 := hpos.three_le; have : NeZero n := ⟨by omega⟩
    rcases eq_or_lt_of_le h3 with rfl | h4
    · refine ⟨{poly.closedRegion}, ⟨fun C hC => Finset.mem_singleton.mp hC ▸
          hpos.closedRegion_eq_convexHull_three.symm ▸ ⟨{poly 0, poly 1, poly 2}, by simp⟩,
        by simp, fun C₁ h₁ C₂ h₂ hne => absurd ((Finset.mem_singleton.mp h₁).trans
          (Finset.mem_singleton.mp h₂).symm) hne⟩, fun C hC => Finset.mem_singleton.mp hC ▸
        ⟨poly 0, poly 1, poly 2, mem_range_self 0, mem_range_self 1, mem_range_self 2,
          (triDet_pos_of_three hpos).ne', hpos.closedRegion_eq_convexHull_three, Subset.rfl,
          fun u v huv => Or.inl ?_⟩⟩
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, by rw [show finRotate 3 0 = 1 from rfl]⟩
      · exact ⟨1, by rw [show finRotate 3 1 = 2 from rfl]⟩
      · exact ⟨2, by rw [show finRotate 3 2 = 0 from rfl]⟩
    · obtain ⟨i₀, j₀, hdiag0⟩ := hpos.exists_internalDiagonal h4
      set Q : Polygon ℂ n := Polygon.rotate^[i₀.val] poly
      have hQpos : Q.IsPositivelyOriented := hpos.iterate_rotate i₀.val
      set j : Fin n := ((finRotate n).symm)^[i₀.val] j₀
      have hfv : ∀ (t : ℕ) (x : Fin n), ((finRotate n)^[t] x).val = (x.val + t) % n := fun t => by
        induction t with
        | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
        | succ t iht =>
          intro x; rw [Function.iterate_succ_apply']
          have hstep : ∀ y : Fin n, (finRotate n y).val = (y.val + 1) % n := fun y => by
            by_cases hy : y.val + 1 < n
            · rw [Fin.coe_finRotate_of_add_one_lt hy, Nat.mod_eq_of_lt hy]
            · rw [finRotate_eq_zero_of_last y hy, Fin.val_zero,
                show y.val + 1 = n by have := y.isLt; omega, Nat.mod_self]
          rw [hstep, iht, Nat.mod_add_mod, add_assoc]
      have hj_diag : Q.IsInternalDiagonal ⟨0, by omega⟩ j := by
        have hinv : ∀ (t : ℕ) (P : Polygon ℂ n) (a b : Fin n),
            P.IsInternalDiagonal ((finRotate n)^[t] a) ((finRotate n)^[t] b) →
            (Polygon.rotate^[t] P).IsInternalDiagonal a b := fun t => by
          induction t with
          | zero => exact fun _ _ _ h => h
          | succ t iht =>
            intro P a b h; rw [Function.iterate_succ_apply]
            refine iht P.rotate a b ((isInternalDiagonal_rotate_iff P _ _).mpr ?_)
            simpa [Function.iterate_succ_apply'] using h
        refine hinv i₀.val poly ⟨0, by omega⟩ j ?_
        rwa [show (finRotate n)^[i₀.val] ⟨0, by omega⟩ = i₀ from Fin.ext
            (by rw [hfv]; dsimp; rw [zero_add, Nat.mod_eq_of_lt i₀.isLt]),
          show (finRotate n)^[i₀.val] j = j₀ from ((finRotate n).right_inv.iterate i₀.val) j₀]
      obtain ⟨hne0, hne1, hnel, hdiagQ⟩ := isInternalDiagonal_iff.mp hj_diag
      have hj2 : 2 ≤ j.val := by
        have h0 : j.val ≠ 0 := fun h => hne0.symm (Fin.ext h)
        rw [finRotate_eq_add_one' ⟨0, by omega⟩ (by dsimp; omega)] at hne1
        have h1 : j.val ≠ 1 := fun h => hne1 (Fin.ext h); omega
      have hjn : j.val + 2 ≤ n := by
        have hl : j.val ≠ n - 1 := fun h => hnel (Fin.ext (by
          have := hfv 1 j; simp only [Function.iterate_one] at this
          rw [this, h, show n - 1 + 1 = n by omega, Nat.mod_self])).symm
        have := j.isLt; omega
      obtain ⟨hLpos, hRpos⟩ := hQpos.split_isPositivelyOriented hj2 hjn hdiagQ
      obtain ⟨cellsL, hsubL, hconfL⟩ := ih (j.val + 1) (by omega) hLpos
      obtain ⟨cellsR, hsubR, hconfR⟩ := ih (n - j.val + 1) (by omega) hRpos
      refine ⟨cellsL ∪ cellsR,
        ⟨fun C hC => (Finset.mem_union.mp hC).elim (hsubL.1 C) (hsubR.1 C),
          ?_, fun C₁ h₁ C₂ h₂ hne => ?_⟩, fun C hC =>
          isConformingTriangle_iterate_rotate i₀.val <| (Finset.mem_union.mp hC).elim
            (fun hL => (isConformingTriangle_split hQpos hj2 hjn hdiagQ).1 (hconfL C hL))
            (fun hR => (isConformingTriangle_split hQpos hj2 hjn hdiagQ).2 (hconfR C hR))⟩
      · rw [← closedRegion_iterate_rotate poly i₀.val, hQpos.closedRegion_split hj2 hjn hdiagQ,
          ← hsubL.2.1, ← hsubR.2.1]
        ext z; simp only [mem_union, mem_iUnion, Finset.mem_union, exists_prop]
        exact ⟨fun ⟨C, hC, hz⟩ => hC.elim (Or.inl ⟨C, ·, hz⟩) (Or.inr ⟨C, ·, hz⟩),
          fun h => h.elim (fun ⟨C, hC, hz⟩ => ⟨C, Or.inl hC, hz⟩)
            (fun ⟨C, hC, hz⟩ => ⟨C, Or.inr hC, hz⟩)⟩
      · have hpq : Q ⟨0, by omega⟩ ≠ Q j := fun he => by
          have := congrArg Fin.val (hQpos.isSimple.injective he); dsimp at this; omega
        have hcross : ∀ {T₁ T₂}, T₁ ∈ cellsL → T₂ ∈ cellsR →
            Convex.IsFace T₁ (T₁ ∩ T₂) ∧ Convex.IsFace T₂ (T₁ ∩ T₂) := by
          intro T₁ T₂ hT₁ hT₂
          have hcL := edgeCase_symm
            (isConformingTriangle_edgeCase hLpos.isSimple (Fin.last j.val) (hconfL _ hT₁))
          have hcR := isConformingTriangle_edgeCase hRpos.isSimple (Fin.last (n - j.val))
            (hconfR _ hT₂)
          rw [finRotate_last, show Q.splitLeft j 0 = Q ⟨0, by omega⟩ by simp [splitLeft_apply],
            show Q.splitLeft j (Fin.last j.val) = Q j by simp [splitLeft_apply]] at hcL
          rw [finRotate_last, show Q.splitRight j (Fin.last (n - j.val)) = Q ⟨0, by omega⟩ by
              simp [splitRight_apply],
            show Q.splitRight j 0 = Q j by simp [splitRight_apply, show 0 < n - j.val by omega]]
            at hcR
          exact isFace_inter_of_edgeCase hpq (hQpos.closedRegion_split_inter hj2 hjn hdiagQ ▸
            inter_subset_inter (hsubL.2.1 ▸ subset_biUnion_of_mem (u := id) hT₁)
              (hsubR.2.1 ▸ subset_biUnion_of_mem (u := id) hT₂)) hcL hcR
        rcases Finset.mem_union.mp h₁ with h1L | h1R <;>
          rcases Finset.mem_union.mp h₂ with h2L | h2R
        · exact hsubL.2.2 C₁ h1L C₂ h2L hne
        · exact hcross h1L h2R
        · rw [inter_comm]; exact (hcross h2L h1R).symm
        · exact hsubR.2.2 C₁ h1R C₂ h2R hne

/-- **Simple-polygon triangulation theorem**: the closed region of every simple planar polygon
admits a finite polyhedral subdivision into nonempty triangles with vertices among `poly`'s. -/
theorem IsSimple.exists_polyhedralSubdivision_closedRegion {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) :
    ∃ cells : Finset (Set ℂ), PaperLib.Polygon.IsPolyhedralSubdivision poly.closedRegion cells ∧
      ∀ C ∈ cells, ∃ a b c : ℂ, a ∈ Set.range poly ∧ b ∈ Set.range poly ∧
        c ∈ Set.range poly ∧ C = convexHull ℝ ({a, b, c} : Set ℂ) ∧ C.Nonempty := by
  have go : ∀ {P : Polygon ℂ n}, P.IsPositivelyOriented → P.closedRegion = poly.closedRegion →
      Set.range P ⊆ Set.range poly →
      ∃ cells : Finset (Set ℂ), PaperLib.Polygon.IsPolyhedralSubdivision poly.closedRegion cells ∧
        ∀ C ∈ cells, ∃ a b c : ℂ, a ∈ Set.range poly ∧ b ∈ Set.range poly ∧
          c ∈ Set.range poly ∧ C = convexHull ℝ ({a, b, c} : Set ℂ) ∧ C.Nonempty :=
    fun hP hcr hrg => by
      obtain ⟨cells, hsub, hconf⟩ := hP.exists_conformingTriangulation
      refine ⟨cells, hcr ▸ hsub, fun C hC => ?_⟩
      obtain ⟨a, b, c, ha, hb, hc, _, rfl, _, _⟩ := hconf C hC
      exact ⟨a, b, c, hrg ha, hrg hb, hrg hc, rfl, ⟨a, subset_convexHull ℝ _ (by simp)⟩⟩
  refine h.isPositivelyOriented_or_reverse.elim (fun hp => go hp rfl Subset.rfl)
    (fun hr => go hr (closedRegion_reverse poly) fun _ ⟨k, hk⟩ =>
      ⟨-k, (reverse_apply poly k).symm.trans hk⟩)

/-- **Finite polytope cover of a simple polygon**: `poly.closedRegion` is a finite union of
nonempty convex polytopes. -/
theorem IsSimple.exists_biUnion_isPolytope_closedRegion {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) :
    ∃ cells : Finset (Set ℂ), (∀ C ∈ cells, Convex.IsPolytope C ∧ C.Nonempty) ∧
      (⋃ C ∈ cells, C) = poly.closedRegion := by
  obtain ⟨cells, hsub, htri⟩ := h.exists_polyhedralSubdivision_closedRegion
  exact ⟨cells,
    fun C hC => ⟨hsub.1 C hC, let ⟨_, _, _, _, _, _, _, hne⟩ := htri C hC; hne⟩, hsub.2.1⟩
end Triangulation

/-! ### Section 5: Concrete Nontrivial Positive and Negative Witnesses -/

section PolygonWitnesses

/-- Positive convex witness: `unitSquareComplex.closedRegion` admits a finite triangulation. -/
theorem exists_polyhedralSubdivision_unitSquareComplex :
    ∃ cells : Finset (Set ℂ),
      PaperLib.Polygon.IsPolyhedralSubdivision unitSquareComplex.closedRegion cells ∧
      ∀ C ∈ cells, ∃ a b c : ℂ, a ∈ Set.range unitSquareComplex ∧
        b ∈ Set.range unitSquareComplex ∧ c ∈ Set.range unitSquareComplex ∧
        C = convexHull ℝ ({a, b, c} : Set ℂ) ∧ C.Nonempty :=
  isSimple_unitSquareComplex.exists_polyhedralSubdivision_closedRegion

/-- Positive non-convex witness: `dartComplex.closedRegion` admits a finite triangulation. -/
theorem exists_polyhedralSubdivision_dartComplex :
    ∃ cells : Finset (Set ℂ),
      PaperLib.Polygon.IsPolyhedralSubdivision dartComplex.closedRegion cells ∧
      ∀ C ∈ cells, ∃ a b c : ℂ, a ∈ Set.range dartComplex ∧
        b ∈ Set.range dartComplex ∧ c ∈ Set.range dartComplex ∧
        C = convexHull ℝ ({a, b, c} : Set ℂ) ∧ C.Nonempty :=
  isSimple_dartComplex.exists_polyhedralSubdivision_closedRegion

end PolygonWitnesses
end Polygon

namespace PaperLib.Polygon
section SubdivisionWitnesses

/-- Positive hyperplane-refinement witness: slicing the unit square polytope by `Re(z) = 1/2`. -/
theorem exists_refineByHyperplane_unitSquare :
    let Q : Set ℂ := convexHull ℝ ({0, 1, 1 + I, I} : Set ℂ)
    ∃ cells : Finset (Set ℂ), IsPolyhedralSubdivision Q cells ∧
      (∀ D ∈ cells, D.Nonempty) ∧
      (∀ D ∈ cells, (∀ z ∈ D, z.re ≤ 1 / 2) ∨ (∀ z ∈ D, 1 / 2 ≤ z.re)) := by
  intro Q
  have hQ : IsPolyhedralSubdivision Q {Q} :=
    ⟨fun C hC => Finset.mem_singleton.mp hC ▸ ⟨{0, 1, 1 + I, I}, by simp [Q]⟩, by simp,
      fun _ h₁ _ h₂ hne => absurd ((Finset.mem_singleton.mp h₁).trans
        (Finset.mem_singleton.mp h₂).symm) hne⟩
  obtain ⟨cells, hsub, hne, _, hside⟩ := hQ.refineByHyperplane Complex.reCLM (1 / 2)
  exact ⟨cells, hsub, hne, hside⟩

/-- Negative witness: overlapping rectangles `[0, 2] × [0, 1]` and `[1, 3] × [0, 1]` fail
`PaperLib.Polygon.IsPolyhedralSubdivision`. -/
theorem not_isPolyhedralSubdivision_overlapping_rectangles :
    let R₁ : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 2 ∧ 0 ≤ z.im ∧ z.im ≤ 1}
    let R₂ : Set ℂ := {z | 1 ≤ z.re ∧ z.re ≤ 3 ∧ 0 ≤ z.im ∧ z.im ≤ 1}
    ¬ IsPolyhedralSubdivision (R₁ ∪ R₂) ({R₁, R₂} : Finset (Set ℂ)) := by
  intro R₁ R₂ hsub
  have hne : R₁ ≠ R₂ := fun he => by
    have h0 : (0 : ℂ) ∈ R₂ := he ▸ (by simp [R₁] : (0 : ℂ) ∈ R₁); simp [R₂] at h0; linarith
  have hseg : (1 : ℂ) ∈ openSegment ℝ ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [real_smul]; ring⟩
  have hx := (hsub.2.2 R₁ (by simp) R₂ (by simp) hne).1.isExtreme.left_mem_of_mem_openSegment
    (by simp [R₁]; norm_num) (by simp [R₁]; norm_num) ⟨by simp [R₁], by simp [R₂]⟩ hseg
  have hre : 1 ≤ ((1 / 2 : ℝ) : ℂ).re := hx.2.1; simp at hre; linarith

end SubdivisionWitnesses
end PaperLib.Polygon
