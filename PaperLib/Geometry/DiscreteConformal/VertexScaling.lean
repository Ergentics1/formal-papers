module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.LinkCycle
public import PaperLib.Geometry.DiscreteConformal.EuclideanTriangle
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Piecewise-Linear Surface Metrics, Vertex Scaling, and One-Ring Maximum Principle

This module develops Luo's vertex-scaling discrete conformal geometry on triangulated
two-dimensional surfaces `AbstractSimplicialComplex V` over an arbitrary (possibly infinite) vertex
type `V`, building on `TauCeti` weak geometric realizations, `SurfaceTriangulation` link cycles,
and `PaperLib.Geometry.DiscreteConformal.EuclideanTriangle`.

## Main declarations

- `DiscreteConformal.IsTriangle`, `DiscreteConformal.IsLocallyFiniteSurface`,
  `DiscreteConformal.IsInnerVertex`, `DiscreteConformal.innerVertices`,
  `DiscreteConformal.boundaryVertices`, `DiscreteConformal.closedSimplex`.
- `DiscreteConformal.IsPLMetric`, `DiscreteConformal.conformalScale`,
  `DiscreteConformal.IsDiscretelyConformal`, `DiscreteConformal.triCosAngle`,
  `DiscreteConformal.triAngle`, `DiscreteConformal.triArea`,
  `DiscreteConformal.IsUniformlyNondegenerate`, `DiscreteConformal.IsDelaunay`,
  `DiscreteConformal.IsUniformlyDelaunay`.
- `DiscreteConformal.discreteCurvature`, `DiscreteConformal.cotanWeight`,
  `DiscreteConformal.IsStarAdmissible`, `DiscreteConformal.hasDerivAt_discreteCurvature`,
  `DiscreteConformal.contDiffAt_discreteCurvature`.
- `DiscreteConformal.oneRing_max_principle`, `DiscreteConformal.oneRing_min_principle`,
  `DiscreteConformal.oneRing_exists_ge_and_le`, `DiscreteConformal.isLinkCycle_max_principle`,
  `DiscreteConformal.isLinkCycle_min_principle`.
-/

@[expose] public section

namespace DiscreteConformal

open scoped ContDiff Real
open PreAbstractSimplicialComplex

/-! ### 1. Triangulated Surfaces, $1$-Rings, and Realized Closed Simplices -/

section SurfaceCombinatorics
open AbstractSimplicialComplex
variable {V : Type*}

/-- Three pairwise distinct vertices `i, j, k : V` form a combinatorial triangle of `T` if
`{i, j, k}` is a $2$-simplex of `T` (defined without `[DecidableEq V]`). -/
def IsTriangle (T : AbstractSimplicialComplex V) (i j k : V) : Prop :=
  i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ ∃ σ ∈ T, (σ : Set V) = {i, j, k}
lemma isTriangle_def (T : AbstractSimplicialComplex V) (i j k : V) : IsTriangle T i j k ↔
    i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ ∃ σ ∈ T, (σ : Set V) = {i, j, k} := Iff.rfl
@[simp, grind =] lemma isTriangle_iff [DecidableEq V] {T : AbstractSimplicialComplex V}
    {i j k : V} : IsTriangle T i j k ↔ i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ ({i, j, k} : Finset V) ∈ T :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨σ, hσ, hs⟩ ↦ by rwa [← Finset.coe_inj.mp (by simpa using hs :
      (σ : Set V) = (({i, j, k} : Finset V) : Set V))], fun h ↦ ⟨{i, j, k}, h, by simp⟩⟩

lemma IsTriangle.swap_23 {T : AbstractSimplicialComplex V} {i j k : V} (h : IsTriangle T i j k) :
    IsTriangle T i k j := ⟨h.2.2.1.symm, h.2.1.symm, h.1.symm,
  let ⟨σ, hσ, hs⟩ := h.2.2.2; ⟨σ, hσ, by rw [hs]; ext; simp; tauto⟩⟩
lemma IsTriangle.swap_12 {T : AbstractSimplicialComplex V} {i j k : V} (h : IsTriangle T i j k) :
    IsTriangle T j i k := ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm,
  let ⟨σ, hσ, hs⟩ := h.2.2.2; ⟨σ, hσ, by rw [hs]; ext; simp; tauto⟩⟩
lemma IsTriangle.rot {T : AbstractSimplicialComplex V} {i j k : V} (h : IsTriangle T i j k) :
    IsTriangle T j k i := h.swap_12.swap_23
lemma IsTriangle.rot' {T : AbstractSimplicialComplex V} {i j k : V} (h : IsTriangle T i j k) :
    IsTriangle T k i j := h.swap_23.swap_12

/-- Adjacency of `j` and `k` in `T.vertexLink i` is equivalent to `IsTriangle T i j k`. -/
theorem vertexLink_oneSkeleton_adj_iff_isTriangle {T : AbstractSimplicialComplex V} {i j k : V} :
    (T.vertexLink i).oneSkeleton.Adj j k ↔ IsTriangle T i j k := by
  classical
  rw [T.oneSkeleton_vertexLink_adj_iff, isTriangle_iff]; tauto

lemma IsTriangle.adj_12 {T : AbstractSimplicialComplex V} {i j k : V} (h : IsTriangle T i j k) :
    T.oneSkeleton.Adj i j := by
  classical
  rw [AbstractSimplicialComplex.oneSkeleton_adj]; rw [isTriangle_iff] at h
  exact ⟨h.1, (T.isRelLowerSet_faces h.2.2.2).2 (by simp [Finset.insert_subset_iff])
    (Finset.insert_nonempty _ _)⟩
lemma IsTriangle.adj_13 {T : AbstractSimplicialComplex V} {i j k : V} (h : IsTriangle T i j k) :
    T.oneSkeleton.Adj i k := h.swap_23.adj_12
lemma IsTriangle.adj_23 {T : AbstractSimplicialComplex V} {i j k : V} (h : IsTriangle T i j k) :
    T.oneSkeleton.Adj j k := h.rot.adj_12

/-- A complex `T` on an arbitrary vertex type `V` is a locally finite triangulated surface if it
is pure of dimension `2` and every vertex link is a finite link cycle or finite link path. -/
def IsLocallyFiniteSurface (T : AbstractSimplicialComplex V) : Prop :=
  T.IsPure 2 ∧ ∀ i : V, (T.vertexLink i).IsLinkCycle ∨ (T.vertexLink i).IsLinkPath
lemma isLocallyFiniteSurface_def (T : AbstractSimplicialComplex V) : IsLocallyFiniteSurface T ↔
    T.IsPure 2 ∧ ∀ i : V, (T.vertexLink i).IsLinkCycle ∨ (T.vertexLink i).IsLinkPath := Iff.rfl
@[simp, grind =] lemma isLocallyFiniteSurface_iff {T : AbstractSimplicialComplex V} :
    IsLocallyFiniteSurface T ↔
      T.IsPure 2 ∧ ∀ i : V, (T.vertexLink i).IsLinkCycle ∨ (T.vertexLink i).IsLinkPath := Iff.rfl

/-- Every finite combinatorial surface triangulation is a locally finite triangulated surface. -/
theorem isLocallyFiniteSurface_of_isSurfaceTriangulation {T : AbstractSimplicialComplex V}
    (h : T.IsSurfaceTriangulation) : IsLocallyFiniteSurface T :=
  ⟨h.isPure_two, h.vertexLink_isLinkCycle_or_isLinkPath⟩

/-- A vertex `i` is an inner vertex of `V₀ ⊆ V` if `i ∈ V₀`, its vertex link is a link cycle, and
all of its $1$-skeleton neighbors belong to `V₀`. -/
def IsInnerVertex (T : AbstractSimplicialComplex V) (V₀ : Set V) (i : V) : Prop :=
  i ∈ V₀ ∧ (T.vertexLink i).IsLinkCycle ∧ ∀ j : V, T.oneSkeleton.Adj i j → j ∈ V₀
lemma isInnerVertex_def (T : AbstractSimplicialComplex V) (V₀ : Set V) (i : V) :
    IsInnerVertex T V₀ i ↔
      i ∈ V₀ ∧ (T.vertexLink i).IsLinkCycle ∧ ∀ j : V, T.oneSkeleton.Adj i j → j ∈ V₀ := Iff.rfl
@[simp, grind =] lemma isInnerVertex_iff {T : AbstractSimplicialComplex V} {V₀ : Set V} {i : V} :
    IsInnerVertex T V₀ i ↔
      i ∈ V₀ ∧ (T.vertexLink i).IsLinkCycle ∧ ∀ j : V, T.oneSkeleton.Adj i j → j ∈ V₀ := Iff.rfl
lemma isInnerVertex_univ_iff {T : AbstractSimplicialComplex V} {i : V} :
    IsInnerVertex T Set.univ i ↔ (T.vertexLink i).IsLinkCycle := by simp [isInnerVertex_iff]

/-- The set of inner vertices of `V₀` in `T`. -/
def innerVertices (T : AbstractSimplicialComplex V) (V₀ : Set V) : Set V :=
  {i : V | IsInnerVertex T V₀ i}
lemma innerVertices_def (T : AbstractSimplicialComplex V) (V₀ : Set V) :
    innerVertices T V₀ = {i : V | IsInnerVertex T V₀ i} := rfl
@[simp, grind =] lemma mem_innerVertices_iff {T : AbstractSimplicialComplex V} {V₀ : Set V}
    {i : V} : i ∈ innerVertices T V₀ ↔ IsInnerVertex T V₀ i := Iff.rfl

/-- The relative boundary vertices `V₀ \ innerVertices T V₀` of `V₀` in `T`. -/
def boundaryVertices (T : AbstractSimplicialComplex V) (V₀ : Set V) : Set V :=
  V₀ \ innerVertices T V₀
lemma boundaryVertices_def (T : AbstractSimplicialComplex V) (V₀ : Set V) :
    boundaryVertices T V₀ = V₀ \ innerVertices T V₀ := rfl
@[simp, grind =] lemma mem_boundaryVertices_iff {T : AbstractSimplicialComplex V} {V₀ : Set V}
    {i : V} : i ∈ boundaryVertices T V₀ ↔ i ∈ V₀ ∧ ¬ IsInnerVertex T V₀ i := Iff.rfl
@[simp] lemma innerVertices_union_boundaryVertices (T : AbstractSimplicialComplex V) (V₀ : Set V) :
    innerVertices T V₀ ∪ boundaryVertices T V₀ = V₀ :=
  Set.union_sdiff_cancel' (fun _ ↦ id) fun _ h ↦ h.1
lemma disjoint_innerVertices_boundaryVertices (T : AbstractSimplicialComplex V) (V₀ : Set V) :
    Disjoint (innerVertices T V₀) (boundaryVertices T V₀) := disjoint_sdiff_self_right

/-- The realized closed simplex in `T.Realization` spanned by `σ : Finset V`. -/
def closedSimplex (T : AbstractSimplicialComplex V) (σ : Finset V) : Set T.Realization :=
  {x : T.Realization | x.1.support ⊆ σ}
lemma closedSimplex_def (T : AbstractSimplicialComplex V) (σ : Finset V) :
    closedSimplex T σ = {x : T.Realization | x.1.support ⊆ σ} := rfl
@[simp, grind =] lemma mem_closedSimplex_iff {T : AbstractSimplicialComplex V} {σ : Finset V}
    {x : T.Realization} : x ∈ closedSimplex T σ ↔ x.1.support ⊆ σ := Iff.rfl
@[grind =] lemma vertex_mem_closedSimplex_iff {T : AbstractSimplicialComplex V} {σ : Finset V}
    {v : V} : T.vertex v ∈ closedSimplex T σ ↔ v ∈ σ := by simp [closedSimplex_def]
lemma closedSimplex_mono {T : AbstractSimplicialComplex V} {σ τ : Finset V} (h : σ ⊆ τ) :
    closedSimplex T σ ⊆ closedSimplex T τ := fun _ hx ↦ hx.trans h

/-- For a face `σ ∈ T`, `closedSimplex T σ` is the range of `T.faceInclusion ⟨σ, hσ⟩`. -/
lemma range_faceInclusion_eq_closedSimplex {T : AbstractSimplicialComplex V} {σ : Finset V}
    (hσ : σ ∈ T) : Set.range (T.faceInclusion ⟨σ, hσ⟩) = closedSimplex T σ := by
  classical
  ext x; simp only [Set.mem_range, mem_closedSimplex_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ by simpa [← hy] using StandardSimplex.support_subset y,
    fun hx ↦ ⟨⟨x.1, by rw [Finset.coe_image, mem_standardSimplex_iff]; exact
      ⟨Realization.nonneg T x, Realization.sum_eq_one T x, hx⟩⟩,
      Subtype.ext (T.faceInclusion_val ⟨σ, hσ⟩ _)⟩⟩

/-- For any face `σ ∈ T`, `closedSimplex T σ` is compact in `T.Realization`. -/
lemma isCompact_closedSimplex {T : AbstractSimplicialComplex V} {σ : Finset V} (hσ : σ ∈ T) :
    IsCompact (closedSimplex T σ) :=
  (range_faceInclusion_eq_closedSimplex hσ) ▸ isCompact_range (T.continuous_faceInclusion ⟨σ, hσ⟩)

end SurfaceCombinatorics

/-! ### 2. Piecewise-Linear Metrics, Vertex Scaling, Angles, and Single-Triangle Estimates -/

section PLMetricsAndTriangles
variable {V : Type*}

/-- A piecewise-linear (PL) metric `l : V → V → ℝ` on `T` is symmetric, strictly positive on
$1$-skeleton edges, and satisfies strict Euclidean triangle inequalities on all triangles of `T`. -/
def IsPLMetric (T : AbstractSimplicialComplex V) (l : V → V → ℝ) : Prop :=
  (∀ i j : V, l i j = l j i) ∧ (∀ i j : V, T.oneSkeleton.Adj i j → 0 < l i j) ∧
    (∀ i j k : V, IsTriangle T i j k → l j k < l i j + l i k)
lemma isPLMetric_def (T : AbstractSimplicialComplex V) (l : V → V → ℝ) : IsPLMetric T l ↔
    (∀ i j : V, l i j = l j i) ∧ (∀ i j : V, T.oneSkeleton.Adj i j → 0 < l i j) ∧
      (∀ i j k : V, IsTriangle T i j k → l j k < l i j + l i k) := Iff.rfl
@[simp, grind =] lemma isPLMetric_iff {T : AbstractSimplicialComplex V} {l : V → V → ℝ} :
    IsPLMetric T l ↔ (∀ i j : V, l i j = l j i) ∧ (∀ i j : V, T.oneSkeleton.Adj i j → 0 < l i j) ∧
      (∀ i j k : V, IsTriangle T i j k → l j k < l i j + l i k) := Iff.rfl
lemma IsPLMetric.symm {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) (i j : V) : l i j = l j i := hl.1 i j
lemma IsPLMetric.pos_of_adj {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {i j : V} (h : T.oneSkeleton.Adj i j) : 0 < l i j := hl.2.1 i j h
lemma IsPLMetric.triangle_ineq {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {i j k : V} (h : IsTriangle T i j k) : l j k < l i j + l i k :=
  hl.2.2 i j k h
lemma IsPLMetric.pos_12 {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {i j k : V} (h : IsTriangle T i j k) : 0 < l i j := hl.pos_of_adj h.adj_12
lemma IsPLMetric.pos_13 {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {i j k : V} (h : IsTriangle T i j k) : 0 < l i k := hl.pos_of_adj h.adj_13
lemma IsPLMetric.pos_23 {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {i j k : V} (h : IsTriangle T i j k) : 0 < l j k := hl.pos_of_adj h.adj_23

/-- Luo's vertex-scaling conformal deformation `(u * l)(i, j) = exp((u i + u j) / 2) * l i j`. -/
noncomputable def conformalScale (u : V → ℝ) (l : V → V → ℝ) (i j : V) : ℝ :=
  Real.exp ((u i + u j) / 2) * l i j
lemma conformalScale_def (u : V → ℝ) (l : V → V → ℝ) :
    conformalScale u l = fun i j ↦ Real.exp ((u i + u j) / 2) * l i j := rfl
@[simp, grind =] lemma conformalScale_apply (u : V → ℝ) (l : V → V → ℝ) (i j : V) :
    conformalScale u l i j = Real.exp ((u i + u j) / 2) * l i j := rfl
@[simp] lemma conformalScale_zero (l : V → V → ℝ) : conformalScale 0 l = l := by
  ext; simp [conformalScale]
lemma conformalScale_conformalScale (u v : V → ℝ) (l : V → V → ℝ) :
    conformalScale u (conformalScale v l) = conformalScale (u + v) l := by
  ext; simp only [conformalScale_apply, Pi.add_apply, ← mul_assoc, ← Real.exp_add]; congr 2; ring
lemma conformalScale_neg_eq {u : V → ℝ} {l l' : V → V → ℝ} {a b : V}
    (h : l' a b = conformalScale u l a b) : l a b = conformalScale (-u) l' a b := by
  rw [conformalScale_apply, h, conformalScale_apply, Pi.neg_apply, Pi.neg_apply, ← mul_assoc,
    ← Real.exp_add, show (-u a + -u b) / 2 + (u a + u b) / 2 = 0 by ring, Real.exp_zero, one_mul]
lemma conformalScale_symm {l : V → V → ℝ} (hl : ∀ i j, l i j = l j i) (u : V → ℝ) (i j : V) :
    conformalScale u l i j = conformalScale u l j i := by
  rw [conformalScale_apply, conformalScale_apply, add_comm (u i), hl i j]
lemma conformalScale_pos_iff {u : V → ℝ} {l : V → V → ℝ} {i j : V} :
    0 < conformalScale u l i j ↔ 0 < l i j := mul_pos_iff_of_pos_left (Real.exp_pos _)

/-- Two edge-length functions `l, l'` on `T` are discretely conformal in Luo's sense if `l'`
agrees with `conformalScale u l` on all $1$-skeleton edges of `T` for some `u : V → ℝ`. -/
def IsDiscretelyConformal (T : AbstractSimplicialComplex V) (l l' : V → V → ℝ) : Prop :=
  ∃ u : V → ℝ, ∀ i j : V, T.oneSkeleton.Adj i j → l' i j = conformalScale u l i j
lemma isDiscretelyConformal_def (T : AbstractSimplicialComplex V) (l l' : V → V → ℝ) :
    IsDiscretelyConformal T l l' ↔
      ∃ u : V → ℝ, ∀ i j : V, T.oneSkeleton.Adj i j → l' i j = conformalScale u l i j := Iff.rfl
@[simp, grind =] lemma isDiscretelyConformal_iff {T : AbstractSimplicialComplex V}
    {l l' : V → V → ℝ} : IsDiscretelyConformal T l l' ↔
      ∃ u : V → ℝ, ∀ i j : V, T.oneSkeleton.Adj i j → l' i j = conformalScale u l i j := Iff.rfl
lemma IsDiscretelyConformal.refl (T : AbstractSimplicialComplex V) (l : V → V → ℝ) :
    IsDiscretelyConformal T l l := ⟨0, fun _ _ _ ↦ by simp⟩
lemma IsDiscretelyConformal.symm {T : AbstractSimplicialComplex V} {l l' : V → V → ℝ}
    (h : IsDiscretelyConformal T l l') : IsDiscretelyConformal T l' l :=
  let ⟨u, hu⟩ := h; ⟨-u, fun i j hadj ↦ conformalScale_neg_eq (hu i j hadj)⟩
lemma IsDiscretelyConformal.trans {T : AbstractSimplicialComplex V} {l₁ l₂ l₃ : V → V → ℝ}
    (h12 : IsDiscretelyConformal T l₁ l₂) (h23 : IsDiscretelyConformal T l₂ l₃) :
    IsDiscretelyConformal T l₁ l₃ := let ⟨u, hu⟩ := h12; let ⟨v, hv⟩ := h23
  ⟨v + u, fun i j hadj ↦ by rw [hv i j hadj, conformalScale_apply, hu i j hadj,
    ← conformalScale_apply, ← conformalScale_conformalScale]⟩

/-- Cosine-law ratio `(l i j ^ 2 + l i k ^ 2 - l j k ^ 2) / (2 * l i j * l i k)`. -/
noncomputable def triCosAngle (l : V → V → ℝ) (i j k : V) : ℝ :=
  (l i j ^ 2 + l i k ^ 2 - l j k ^ 2) / (2 * l i j * l i k)
lemma triCosAngle_def (l : V → V → ℝ) (i j k : V) :
    triCosAngle l i j k = (l i j ^ 2 + l i k ^ 2 - l j k ^ 2) / (2 * l i j * l i k) := rfl
@[simp, grind =] lemma triCosAngle_apply (l : V → V → ℝ) (i j k : V) :
    triCosAngle l i j k = (l i j ^ 2 + l i k ^ 2 - l j k ^ 2) / (2 * l i j * l i k) := rfl

/-- Interior angle at vertex `i` opposite edge `{j, k}` via the Euclidean law of cosines. -/
noncomputable def triAngle (l : V → V → ℝ) (i j k : V) : ℝ := Real.arccos (triCosAngle l i j k)
lemma triAngle_def (l : V → V → ℝ) (i j k : V) :
    triAngle l i j k = Real.arccos (triCosAngle l i j k) := rfl

/-- Euclidean triangle area `(1 / 2) * l i j * l i k * sin (triAngle l i j k)`. -/
noncomputable def triArea (l : V → V → ℝ) (i j k : V) : ℝ :=
  1 / 2 * l i j * l i k * Real.sin (triAngle l i j k)
lemma triArea_def (l : V → V → ℝ) (i j k : V) :
    triArea l i j k = 1 / 2 * l i j * l i k * Real.sin (triAngle l i j k) := rfl
lemma triCosAngle_swap {l : V → V → ℝ} {i j k : V} (hjk : l j k = l k j) :
    triCosAngle l i j k = triCosAngle l i k j := by rw [triCosAngle_def, triCosAngle_def, hjk]; ring
lemma triAngle_swap {l : V → V → ℝ} {i j k : V} (hjk : l j k = l k j) :
    triAngle l i j k = triAngle l i k j := by rw [triAngle_def, triAngle_def, triCosAngle_swap hjk]
lemma triArea_swap {l : V → V → ℝ} {i j k : V} (hjk : l j k = l k j) :
    triArea l i j k = triArea l i k j := by rw [triArea_def, triArea_def, triAngle_swap hjk]; ring
lemma triCosAngle_const_mul {l : V → V → ℝ} {c : ℝ} (hc : c ≠ 0) (i j k : V) :
    triCosAngle (fun a b ↦ c * l a b) i j k = triCosAngle l i j k := by
  rw [triCosAngle_def, triCosAngle_def]; field_simp
lemma triAngle_const_mul {l : V → V → ℝ} {c : ℝ} (hc : c ≠ 0) (i j k : V) :
    triAngle (fun a b ↦ c * l a b) i j k = triAngle l i j k := by
  rw [triAngle_def, triAngle_def, triCosAngle_const_mul hc]

/-! #### Exact Bridge to `DiscreteConformal.euclidAngle` -/

private noncomputable abbrev vsη (l : V → V → ℝ) (i j k : V) : Fin 3 → ℝ :=
  ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2]

private lemma euclidEdgeLen_vertexScaling (l : V → V → ℝ) (u : V → ℝ) {i j k : V}
    (hij : 0 ≤ l i j) (hik : 0 ≤ l i k) (hjk : 0 ≤ l j k) :
    euclidEdgeLen (fun _ ↦ 0) (vsη l i j k) ![u i, u j, u k] 0 = conformalScale u l j k ∧
      euclidEdgeLen (fun _ ↦ 0) (vsη l i j k) ![u i, u j, u k] 1 = conformalScale u l i k ∧
      euclidEdgeLen (fun _ ↦ 0) (vsη l i j k) ![u i, u j, u k] 2 = conformalScale u l i j := by
  have hsq (a b c : ℝ) (hc : 0 ≤ c) : √(2 * (c ^ 2 / 2) * Real.exp (a + b)) =
      Real.exp ((a + b) / 2) * c := by
    rw [show 2 * (c ^ 2 / 2) * Real.exp (a + b) = (Real.exp ((a + b) / 2) * c) ^ 2 by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]; ring,
      Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le hc)]
  exact ⟨by simpa [euclidEdgeLen_def, euclidEdgeLenSq_def] using hsq (u j) (u k) (l j k) hjk,
    by simpa [euclidEdgeLen_def, euclidEdgeLenSq_def, add_comm (u i) (u k)] using
      hsq (u k) (u i) (l i k) hik,
    by simpa [euclidEdgeLen_def, euclidEdgeLenSq_def] using hsq (u i) (u j) (l i j) hij⟩

/-- Vertex-scaling weights `η = ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2]` with `ε ≡ 0`
satisfy `EuclidTriStructCond` whenever the three edge lengths are strictly positive. -/
private lemma euclidTriStructCond_vertexScaling {l : V → V → ℝ} {i j k : V}
    (hij : 0 < l i j) (hik : 0 < l i k) (hjk : 0 < l j k) :
    EuclidTriStructCond (fun _ ↦ 0) ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] := by
  rw [euclidTriStructCond_iff]; refine ⟨fun _ ↦ Or.inl rfl, fun m ↦ ?_, fun m ↦ ?_⟩ <;>
    (fin_cases m <;> dsimp <;> positivity)

/-- For positive edge lengths on `{i, j, k}`, `IsEuclidTriAdmissible` for `ε ≡ 0` and
`η = ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2]` at `![u i, u j, u k]` is equivalent to all
three strict triangle inequalities for `conformalScale u l` on `{i, j, k}`. -/
theorem isEuclidTriAdmissible_vertexScaling_iff {l : V → V → ℝ} {i j k : V}
    (hij : 0 < l i j) (hik : 0 < l i k) (hjk : 0 < l j k) (u : V → ℝ) :
    IsEuclidTriAdmissible (fun _ ↦ 0) ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2]
        ![u i, u j, u k] ↔
      conformalScale u l j k < conformalScale u l i k + conformalScale u l i j ∧
        conformalScale u l i k < conformalScale u l i j + conformalScale u l j k ∧
        conformalScale u l i j < conformalScale u l j k + conformalScale u l i k := by
  obtain ⟨h0, h1, h2⟩ := euclidEdgeLen_vertexScaling l u hij.le hik.le hjk.le
  rw [isEuclidTriAdmissible_iff,
    and_iff_right (fun m ↦ (euclidTriStructCond_vertexScaling hij hik hjk).edgeLenSq_pos _ m)]
  exact ⟨fun h ↦ ⟨by simpa [h0, h1, h2] using h 0, by simpa [h0, h1, h2] using h 1,
    by simpa [h0, h1, h2] using h 2⟩, fun ⟨a0, a1, a2⟩ m ↦ by fin_cases m <;> simpa [h0, h1, h2]⟩

private lemma triAngle_conformalScale_eq_euclidAngle_all {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i j k : V} (hij : 0 ≤ l i j) (hik : 0 ≤ l i k)
    (hjk : 0 ≤ l j k) {u : V → ℝ} (hadm : IsEuclidTriAdmissible (fun _ ↦ 0)
      (vsη l i j k) ![u i, u j, u k]) :
    triAngle (conformalScale u l) i j k = euclidAngle (fun _ ↦ 0) (vsη l i j k) ![u i, u j, u k] 0 ∧
      triAngle (conformalScale u l) j k i =
        euclidAngle (fun _ ↦ 0) (vsη l i j k) ![u i, u j, u k] 1 ∧
      triAngle (conformalScale u l) k i j =
        euclidAngle (fun _ ↦ 0) (vsη l i j k) ![u i, u j, u k] 2 := by
  obtain ⟨h0, h1, h2⟩ := euclidEdgeLen_vertexScaling l u hij hik hjk
  refine ⟨?_, ?_, ?_⟩ <;> [rw [triAngle_def, euclidAngle_eq_arccos hadm 0, triCosAngle_def,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, h0, h1, h2];
    rw [triAngle_def, euclidAngle_eq_arccos hadm 1, triCosAngle_def,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, h0, h1, h2,
      conformalScale_symm hl_symm u j i, conformalScale_symm hl_symm u k i];
    rw [triAngle_def, euclidAngle_eq_arccos hadm 2, triCosAngle_def,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, h0, h1, h2,
      conformalScale_symm hl_symm u k i, conformalScale_symm hl_symm u k j]] <;> (congr 1; ring)

/-- Exact bridge from `triAngle (conformalScale u l) i j k` to `euclidAngle` at vertex
`0 : Fin 3`. -/
theorem triAngle_conformalScale_eq_euclidAngle {l : V → V → ℝ} {i j k : V}
    (hij : 0 ≤ l i j) (hik : 0 ≤ l i k) (hjk : 0 ≤ l j k) {u : V → ℝ}
    (hadm : IsEuclidTriAdmissible (fun _ ↦ 0) ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2]
      ![u i, u j, u k]) :
    triAngle (conformalScale u l) i j k =
      euclidAngle (fun _ ↦ 0) ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2]
        ![u i, u j, u k] 0 := by
  obtain ⟨h0, h1, h2⟩ := euclidEdgeLen_vertexScaling l u hij hik hjk
  rw [triAngle_def, euclidAngle_eq_arccos hadm 0, triCosAngle_def,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, h0, h1, h2]; congr 1; ring

private lemma isEuclidTriAdmissible_of_isPLMetric {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl : IsPLMetric T l) {i j k : V} (htri : IsTriangle T i j k) :
    IsEuclidTriAdmissible (fun _ ↦ 0) (vsη l i j k)
      ![(0 : V → ℝ) i, (0 : V → ℝ) j, (0 : V → ℝ) k] := by
  rw [isEuclidTriAdmissible_vertexScaling_iff (hl.pos_12 htri) (hl.pos_13 htri) (hl.pos_23 htri)]
  simp only [conformalScale_zero]
  exact ⟨by rw [add_comm]; exact hl.triangle_ineq htri,
    by rw [hl.symm i j, hl.symm i k, add_comm]; exact hl.triangle_ineq htri.rot,
    by rw [hl.symm i k, hl.symm j k, add_comm]; exact hl.triangle_ineq htri.rot'⟩

private lemma triAngle_eq_euclidAngle_zero {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {i j k : V} (htri : IsTriangle T i j k) :
    triAngle l i j k = euclidAngle (fun _ ↦ 0) (vsη l i j k)
      ![(0 : V → ℝ) i, (0 : V → ℝ) j, (0 : V → ℝ) k] 0 := by
  simpa only [conformalScale_zero] using triAngle_conformalScale_eq_euclidAngle
    (hl.pos_12 htri).le (hl.pos_13 htri).le (hl.pos_23 htri).le
    (isEuclidTriAdmissible_of_isPLMetric hl htri)

/-- Every interior angle of a triangle under a PL metric is strictly positive. -/
theorem triAngle_pos {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {i j k : V} (htri : IsTriangle T i j k) : 0 < triAngle l i j k :=
  triAngle_eq_euclidAngle_zero hl htri ▸
    euclidAngle_pos (isEuclidTriAdmissible_of_isPLMetric hl htri) 0

/-- Every interior angle of a triangle under a PL metric is strictly less than $\pi$. -/
theorem triAngle_lt_pi {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {i j k : V} (htri : IsTriangle T i j k) : triAngle l i j k < Real.pi :=
  triAngle_eq_euclidAngle_zero hl htri ▸
    euclidAngle_lt_pi (isEuclidTriAdmissible_of_isPLMetric hl htri) 0

/-- Cosine of `triAngle l i j k` recovers `triCosAngle l i j k` on any triangle under a PL
metric. -/
theorem cos_triAngle {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {i j k : V} (htri : IsTriangle T i j k) :
    Real.cos (triAngle l i j k) = triCosAngle l i j k := by
  have hij := hl.pos_12 htri; have hik := hl.pos_13 htri; have hden : 0 < 2 * l i j * l i k := by
    positivity
  have h1 := hl.triangle_ineq htri
  have h2 : l i k < l i j + l j k := by
    have h := hl.triangle_ineq htri.rot; rw [hl.symm j i, hl.symm k i] at h; linarith
  have h3 : l i j < l i k + l j k := by
    have h := hl.triangle_ineq htri.rot'; rw [hl.symm k i, hl.symm k j] at h; linarith
  rw [triAngle_def, Real.cos_arccos
    (by rw [triCosAngle_def, le_div_iff₀ hden]; nlinarith [sq_nonneg (l i j + l i k - l j k)])
    (by rw [triCosAngle_def, div_le_iff₀ hden]; nlinarith [sq_nonneg (l i j - l i k),
      mul_nonneg (sub_pos.mpr h2).le (sub_pos.mpr h3).le])]

/-- The three interior angles of any triangle under a PL metric sum to $\pi$. -/
theorem triAngle_sum_eq_pi {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {i j k : V} (htri : IsTriangle T i j k) :
    triAngle l i j k + triAngle l j k i + triAngle l k i j = Real.pi := by
  have hadm := isEuclidTriAdmissible_of_isPLMetric hl htri
  have hsum := euclidAngleSum_eq_pi hadm; rw [Fin.sum_univ_three] at hsum
  obtain ⟨h0, h1, h2⟩ := triAngle_conformalScale_eq_euclidAngle_all hl.symm
    (hl.pos_12 htri).le (hl.pos_13 htri).le (hl.pos_23 htri).le hadm
  simp only [conformalScale_zero] at h0 h1 h2; rw [h0, h1, h2, hsum]

/-- Cyclic permutation invariance of `triArea` on a triangle under a PL metric. -/
lemma triArea_rot {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {i j k : V} (htri : IsTriangle T i j k) :
    triArea l i j k = triArea l j k i := by
  have hadm := isEuclidTriAdmissible_of_isPLMetric hl htri
  obtain ⟨h0, h1, _⟩ := triAngle_conformalScale_eq_euclidAngle_all hl.symm
    (hl.pos_12 htri).le (hl.pos_13 htri).le (hl.pos_23 htri).le hadm
  obtain ⟨hL0, hL1, hL2⟩ := euclidEdgeLen_vertexScaling l 0
    (hl.pos_12 htri).le (hl.pos_13 htri).le (hl.pos_23 htri).le
  simp only [conformalScale_zero] at h0 h1 hL0 hL1 hL2
  rw [triArea_def, triArea_def, h0, h1, sin_euclidAngle hadm 0, sin_euclidAngle hadm 1,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, hL0, hL1, hL2]
  have hij := (hl.pos_12 htri).ne'; have hik := (hl.pos_13 htri).ne'
  have hjk := (hl.pos_23 htri).ne'; rw [hl.symm j i]; field_simp

/-- Euclidean law of sines: `l i j * sin (triAngle l j k i) = l i k * sin (triAngle l k i j)`. -/
theorem triAngle_sine_law {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {i j k : V} (htri : IsTriangle T i j k) :
    l i j * Real.sin (triAngle l j k i) = l i k * Real.sin (triAngle l k i j) := by
  have harea := triArea_rot hl htri.rot
  rw [triArea_def, triArea_def, hl.symm j i, hl.symm k i, hl.symm k j] at harea
  exact mul_left_cancel₀ (hl.pos_23 htri).ne' (by linarith)

private lemma sin_ge_of_mem_Icc_pi_sub {ε θ : ℝ} (hε : 0 < ε) (h1 : ε ≤ θ)
    (h2 : θ ≤ Real.pi - ε) : Real.sin ε ≤ Real.sin θ := by
  by_cases hhalf : θ ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf h1
  · push Not at hhalf; rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- Sine-law side-length comparability: if all three interior angles of `{i, j, k}` are at least
`ε > 0`, then `sin ε ≤ l i j / l i k ≤ (sin ε)⁻¹`. -/
theorem sin_le_div_and_div_le_inv_sin_of_angles_ge {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl : IsPLMetric T l) {i j k : V} (htri : IsTriangle T i j k)
    {ε : ℝ} (hε : 0 < ε) (hθi : ε ≤ triAngle l i j k) (hθj : ε ≤ triAngle l j k i)
    (hθk : ε ≤ triAngle l k i j) : Real.sin ε ≤ l i j / l i k ∧ l i j / l i k ≤ (Real.sin ε)⁻¹ := by
  have hsum := triAngle_sum_eq_pi hl htri
  have hsinε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hsinj := lt_of_lt_of_le hsinε (sin_ge_of_mem_Icc_pi_sub hε hθj (by linarith))
  have hsink := sin_ge_of_mem_Icc_pi_sub hε hθk (by linarith)
  rw [show l i j / l i k = Real.sin (triAngle l k i j) / Real.sin (triAngle l j k i) by
    rw [div_eq_div_iff (hl.pos_13 htri).ne' hsinj.ne']; linarith [triAngle_sine_law hl htri]]
  refine ⟨(le_div_iff₀ hsinj).mpr (by nlinarith [Real.sin_le_one (triAngle l j k i)]),
    (div_le_iff₀ hsinj).mpr ?_⟩
  rw [le_inv_mul_iff₀ hsinε]; have := sin_ge_of_mem_Icc_pi_sub hε hθj (by linarith)
  nlinarith [Real.sin_le_one (triAngle l k i j)]

/-- Two-sided area bounds on an `ε`-nondegenerate triangle:
`(sin ε ^ 2 / 2) * l i j ^ 2 ≤ triArea l i j k ≤ (1 / (2 * sin ε)) * l i j ^ 2`. -/
theorem triArea_bounds_of_angles_ge {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl : IsPLMetric T l) {i j k : V} (htri : IsTriangle T i j k)
    {ε : ℝ} (hε : 0 < ε) (hθi : ε ≤ triAngle l i j k) (hθj : ε ≤ triAngle l j k i)
    (hθk : ε ≤ triAngle l k i j) :
    Real.sin ε ^ 2 / 2 * l i j ^ 2 ≤ triArea l i j k ∧
      triArea l i j k ≤ 1 / (2 * Real.sin ε) * l i j ^ 2 := by
  have hij := hl.pos_12 htri; have hik := hl.pos_13 htri; have hsum := triAngle_sum_eq_pi hl htri
  have hsinε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hsini := sin_ge_of_mem_Icc_pi_sub hε hθi (by linarith)
  have hrat := sin_le_div_and_div_le_inv_sin_of_angles_ge hl htri.swap_23 hε
    (by rwa [← triAngle_swap (hl.symm j k)]) (by rw [← triAngle_swap (hl.symm i j)]; exact hθk)
    (by rw [← triAngle_swap (hl.symm k i)]; exact hθj)
  have hik_ge := (le_div_iff₀ hij).mp hrat.1; have hik_le := (div_le_iff₀ hij).mp hrat.2
  rw [triArea_def]; refine ⟨?_, ?_⟩
  · linarith [mul_le_mul (mul_le_mul_of_nonneg_left hik_ge (by positivity : 0 ≤ 1 / 2 * l i j))
      hsini hsinε.le (by positivity : 0 ≤ 1 / 2 * l i j * l i k)]
  · calc 1 / 2 * l i j * l i k * Real.sin (triAngle l i j k)
      _ ≤ 1 / 2 * l i j * ((Real.sin ε)⁻¹ * l i j) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hik_le (by positivity : 0 ≤ 1 / 2 * l i j))
            (Real.sin_le_one _) (lt_of_lt_of_le hsinε hsini).le
            (mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hsinε.le) hij.le))
      _ = 1 / (2 * Real.sin ε) * l i j ^ 2 := by field_simp

/-! #### Uniform Nondegeneracy, Delaunay Conditions, and Cotangent Sum Bounds -/

/-- A PL metric `l` on `T` is `ε`-uniformly nondegenerate if `0 < ε` and every interior angle of
every triangle in `T` is at least `ε`. -/
def IsUniformlyNondegenerate (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ i j k : V, IsTriangle T i j k → ε ≤ triAngle l i j k
lemma isUniformlyNondegenerate_def (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (ε : ℝ) :
    IsUniformlyNondegenerate T l ε ↔
      0 < ε ∧ ∀ i j k : V, IsTriangle T i j k → ε ≤ triAngle l i j k := Iff.rfl
@[simp, grind =] lemma isUniformlyNondegenerate_iff {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} {ε : ℝ} : IsUniformlyNondegenerate T l ε ↔
      0 < ε ∧ ∀ i j k : V, IsTriangle T i j k → ε ≤ triAngle l i j k := Iff.rfl

/-- An edge-length function `l` on `T` is Delaunay if the sum of opposite angles across every
interior edge `{i, j}` shared by two distinct triangles `{i, j, k₁}` and `{i, j, k₂}` is `≤ π`. -/
def IsDelaunay (T : AbstractSimplicialComplex V) (l : V → V → ℝ) : Prop :=
  ∀ i j k₁ k₂ : V, k₁ ≠ k₂ → IsTriangle T i j k₁ → IsTriangle T i j k₂ →
    triAngle l k₁ i j + triAngle l k₂ i j ≤ Real.pi
lemma isDelaunay_def (T : AbstractSimplicialComplex V) (l : V → V → ℝ) :
    IsDelaunay T l ↔ ∀ i j k₁ k₂ : V, k₁ ≠ k₂ → IsTriangle T i j k₁ → IsTriangle T i j k₂ →
      triAngle l k₁ i j + triAngle l k₂ i j ≤ Real.pi := Iff.rfl
@[simp, grind =] lemma isDelaunay_iff {T : AbstractSimplicialComplex V} {l : V → V → ℝ} :
    IsDelaunay T l ↔ ∀ i j k₁ k₂ : V, k₁ ≠ k₂ → IsTriangle T i j k₁ → IsTriangle T i j k₂ →
      triAngle l k₁ i j + triAngle l k₂ i j ≤ Real.pi := Iff.rfl

/-- An edge-length function `l` on `T` is `ε`-uniformly Delaunay if `0 < ε` and the sum of
opposite angles across every shared edge is at most `π - ε`. -/
def IsUniformlyDelaunay (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ i j k₁ k₂ : V, k₁ ≠ k₂ → IsTriangle T i j k₁ → IsTriangle T i j k₂ →
    triAngle l k₁ i j + triAngle l k₂ i j ≤ Real.pi - ε
lemma isUniformlyDelaunay_def (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (ε : ℝ) :
    IsUniformlyDelaunay T l ε ↔ 0 < ε ∧
      ∀ i j k₁ k₂ : V, k₁ ≠ k₂ → IsTriangle T i j k₁ → IsTriangle T i j k₂ →
        triAngle l k₁ i j + triAngle l k₂ i j ≤ Real.pi - ε := Iff.rfl
@[simp, grind =] lemma isUniformlyDelaunay_iff {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    {ε : ℝ} : IsUniformlyDelaunay T l ε ↔ 0 < ε ∧
      ∀ i j k₁ k₂ : V, k₁ ≠ k₂ → IsTriangle T i j k₁ → IsTriangle T i j k₂ →
        triAngle l k₁ i j + triAngle l k₂ i j ≤ Real.pi - ε := Iff.rfl
lemma IsUniformlyDelaunay.isDelaunay {T : AbstractSimplicialComplex V} {l : V → V → ℝ} {ε : ℝ}
    (h : IsUniformlyDelaunay T l ε) : IsDelaunay T l :=
  fun i j k₁ k₂ hne h1 h2 ↦ (h.2 i j k₁ k₂ hne h1 h2).trans (by linarith [h.1])

private lemma cot_add_cot_eq {α β : ℝ} (hα : Real.sin α ≠ 0) (hβ : Real.sin β ≠ 0) :
    Real.cot α + Real.cot β = Real.sin (α + β) / (Real.sin α * Real.sin β) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_add]; field_simp; ring

/-- For `α, β ∈ (0, π)` with `α + β ≤ π`, we have `0 ≤ cot α + cot β`. -/
theorem cotanSum_nonneg_of_add_le_pi {α β : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hβ0 : 0 < β) (hβπ : β < Real.pi) (hsum : α + β ≤ Real.pi) :
    0 ≤ Real.cot α + Real.cot β := by
  have hsα := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ; have hsβ := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
  rw [cot_add_cot_eq hsα.ne' hsβ.ne']
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hsum) (mul_pos hsα hsβ).le

/-- For `α, β ∈ (0, π)`, `cot α + cot β = 0` if and only if `α + β = π`. -/
theorem cotanSum_eq_zero_iff {α β : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hβ0 : 0 < β) (hβπ : β < Real.pi) : Real.cot α + Real.cot β = 0 ↔ α + β = Real.pi := by
  have hsα := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ; have hsβ := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
  rw [cot_add_cot_eq hsα.ne' hsβ.ne', div_eq_zero_iff, or_iff_left (mul_pos hsα hsβ).ne']
  refine ⟨fun hsin ↦ ?_, fun h ↦ by rw [h, Real.sin_pi]⟩
  rcases lt_trichotomy (α + β) Real.pi with hlt | heq | hgt
  · exact absurd hsin (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt).ne'
  · exact heq
  · have hp := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α + β - Real.pi) (by linarith)
    rw [Real.sin_sub_pi] at hp; linarith

/-- Uniform Delaunay cotangent sum lower bound: for `α, β ∈ (0, π)` and `0 < ε` with
`α + β ≤ π - ε`, we have `2 * tan (ε / 2) ≤ cot α + cot β`. -/
theorem cotanSum_ge_of_add_le_pi_sub {α β ε : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hβ0 : 0 < β) (hβπ : β < Real.pi) (hε : 0 < ε) (hsum : α + β ≤ Real.pi - ε) :
    2 * Real.tan (ε / 2) ≤ Real.cot α + Real.cot β := by
  have hsα := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ; have hsβ := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
  let s := (α + β) / 2; have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_le : s ≤ Real.pi / 2 - ε / 2 := by dsimp [s]; linarith
  have hsin_s := Real.sin_pos_of_pos_of_lt_pi hs_pos (by linarith [Real.pi_pos])
  have hcos_s := Real.cos_pos_of_mem_Ioo (x := s) ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_ε := Real.cos_pos_of_mem_Ioo (x := ε / 2) ⟨by linarith [Real.pi_pos], by linarith⟩
  have hprod_le : Real.sin α * Real.sin β ≤ Real.sin s ^ 2 := by
    have hc1 : Real.cos (α - β) - Real.cos (2 * s) = 2 * Real.sin α * Real.sin β := by
      rw [show 2 * s = α + β by dsimp [s]; ring, Real.cos_sub, Real.cos_add]; ring
    have hc2 : 1 - Real.cos (2 * s) = 2 * Real.sin s ^ 2 := by
      rw [Real.cos_two_mul', Real.cos_sq']; ring
    linarith [Real.cos_le_one (α - β)]
  rw [cot_add_cot_eq hsα.ne' hsβ.ne', show α + β = 2 * s by dsimp [s]; ring, Real.sin_two_mul]
  have hstep1 : 2 * (Real.cos s / Real.sin s) ≤
      2 * Real.sin s * Real.cos s / (Real.sin α * Real.sin β) := by
    rw [show 2 * (Real.cos s / Real.sin s) = 2 * Real.sin s * Real.cos s / Real.sin s ^ 2 by
      field_simp]; exact div_le_div_of_nonneg_left (by positivity) (mul_pos hsα hsβ) hprod_le
  have hstep2 : Real.tan (ε / 2) ≤ Real.cos s / Real.sin s := by
    rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos_ε hsin_s]
    refine mul_le_mul ?_ ?_ hsin_s.le hcos_s.le
    · rw [← Real.cos_pi_div_two_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hs_pos.le (by linarith [Real.pi_pos]) hs_le
    · rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hs_le
  linarith

end PLMetricsAndTriangles

/-! ### 3. Discrete Curvature, Cotangent Weights, and Curvature Variation Formula -/

section CurvatureVariation
variable {V : Type*}

/-- Discrete Gaussian curvature at vertex `i : V`:
$K_i(l) = 2\pi - \frac{1}{2} \sum_{(j, k)} \theta_l^i(j, k)$ over triangles `{i, j, k}` of `T`. -/
noncomputable def discreteCurvature (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (i : V) : ℝ :=
  2 * Real.pi - (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2}, triAngle l i p.1.1 p.1.2
lemma discreteCurvature_def (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (i : V) :
    discreteCurvature T l i = 2 * Real.pi -
      (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2}, triAngle l i p.1.1 p.1.2 := rfl

/-- Symmetric cotangent weight $w_{ij}(l) = \frac{1}{2} \sum_{k} \cot \theta_l^k(i, j)$. -/
noncomputable def cotanWeight (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (i j : V) : ℝ :=
  (1 / 2 : ℝ) * ∑ᶠ k : {k : V // IsTriangle T i j k}, Real.cot (triAngle l k.1 i j)
lemma cotanWeight_def (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (i j : V) :
    cotanWeight T l i j =
      (1 / 2 : ℝ) * ∑ᶠ k : {k : V // IsTriangle T i j k}, Real.cot (triAngle l k.1 i j) := rfl

/-- Symmetry of `cotanWeight` in `(i, j)` whenever `l` is symmetric. -/
theorem cotanWeight_symm (T : AbstractSimplicialComplex V) {l : V → V → ℝ}
    (hl : ∀ a b, l a b = l b a) (i j : V) : cotanWeight T l i j = cotanWeight T l j i := by
  rw [cotanWeight_def, cotanWeight_def, ← finsum_comp_equiv (⟨fun k ↦ ⟨k.1, k.2.swap_12⟩,
    fun k ↦ ⟨k.1, k.2.swap_12⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      {k : V // IsTriangle T i j k} ≃ {k : V // IsTriangle T j i k})]
  congr 1; exact finsum_congr fun k ↦ by dsimp; rw [triAngle_swap (hl i j)]

lemma cotanWeight_eq_zero_of_not_adj {T : AbstractSimplicialComplex V} (l : V → V → ℝ) {i j : V}
    (h : ¬ T.oneSkeleton.Adj i j) : cotanWeight T l i j = 0 := by
  have : IsEmpty {k : V // IsTriangle T i j k} := ⟨fun k ↦ h k.2.adj_12⟩
  rw [cotanWeight_def, finsum_of_isEmpty, mul_zero]

/-- When `{i, j}` has exactly two distinct opposite vertices `k₁ ≠ k₂` in `T`,
`cotanWeight T l i j = (1 / 2) * (cot (triAngle l k₁ i j) + cot (triAngle l k₂ i j))`. -/
theorem cotanWeight_eq_half_add_of_two_opp {T : AbstractSimplicialComplex V} (l : V → V → ℝ)
    {i j k₁ k₂ : V} (hne : k₁ ≠ k₂) (hopp : ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂) :
    cotanWeight T l i j =
      (1 / 2 : ℝ) * (Real.cot (triAngle l k₁ i j) + Real.cot (triAngle l k₂ i j)) := by
  classical
  let e : Fin 2 ≃ {k : V // IsTriangle T i j k} :=
    ⟨fun m ↦ if m = 0 then ⟨k₁, (hopp k₁).mpr (Or.inl rfl)⟩ else ⟨k₂, (hopp k₂).mpr (Or.inr rfl)⟩,
     fun k ↦ if k.1 = k₁ then 0 else 1, fun m ↦ by fin_cases m <;> simp [hne.symm],
     fun k ↦ Subtype.ext <| by rcases (hopp k.1).mp k.2 with h | h <;> simp [h, hne.symm]⟩
  rw [cotanWeight_def, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fin.sum_univ_two]; simp [e]

lemma cycPrev_ne_cycNext {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    cycPrev (by omega) r ≠ cycNext (by omega) r := by
  intro heq; have hv := congrArg Fin.val heq; simp only [cycPrev_val, cycNext_val] at hv
  rcases eq_or_ne r.val 0 with h0 | h0
  · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · rw [show (r.val + m - 1) % m = r.val - 1 by rw [show r.val + m - 1 = r.val - 1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hv
    rcases eq_or_ne (r.val + 1) m with h1 | h1
    · rw [h1, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

private def cycNextEquiv {m : ℕ} (hm0 : 0 < m) : Fin m ≃ Fin m :=
  ⟨cycNext hm0, cycPrev hm0, cycPrev_cycNext hm0, cycNext_cycPrev hm0⟩

private lemma isTriangle_of_cyclic_enum {T : AbstractSimplicialComplex V} {i : V} {m : ℕ}
    (hm0 : 0 < m) {c : Fin m → V} (hadj : ∀ r s : Fin m,
      (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s) (r : Fin m) :
    IsTriangle T i (c r) (c (cycNext hm0 r)) := vertexLink_oneSkeleton_adj_iff_isTriangle.mp
  ((hadj r _).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (Or.inl rfl)))

/-- Cyclic enumeration of an interior vertex's link cycle together with `1`-skeleton spoke
adjacencies and cyclic triangles. -/
lemma exists_cyclic_enum_triangles {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) :
    ∃ (m : ℕ) (hm : 3 ≤ m) (c : Fin m → V), Function.Injective c ∧
      (T.vertexLink i).vertices = Set.range c ∧
      (∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s) ∧
      (∀ r : Fin m, T.oneSkeleton.Adj i (c r)) ∧
      (∀ r : Fin m, IsTriangle T i (c r) (c (cycNext (by omega) r))) := by
  obtain ⟨c, h1, h2, h3⟩ := hlink.exists_cyclic_enum; have hm := hlink.three_le_ncard_vertices
  exact ⟨_, hm, c, h1, h2, h3, fun r ↦ T.mem_vertices_vertexLink_iff.mp
    (h2 ▸ Set.mem_range_self r), isTriangle_of_cyclic_enum (by omega) h3⟩

/-- Cyclic enumeration formula for `discreteCurvature` at an interior vertex `i`. -/
theorem discreteCurvature_eq_two_pi_sub_sum_cyclic {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl_symm : ∀ a b, l a b = l b a) {i : V} {m : ℕ} (hm : 3 ≤ m)
    (c : Fin m → V) (hc_inj : Function.Injective c)
    (hverts : (T.vertexLink i).vertices = Set.range c)
    (hadj : ∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s) :
    discreteCurvature T l i = 2 * Real.pi -
      ∑ r : Fin m, triAngle l i (c r) (c (cycNext (by omega) r)) := by
  classical
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0; let prv := cycPrev hm0
  have htri_fwd := isTriangle_of_cyclic_enum hm0 hadj
  have hmem (p : {p : V × V // IsTriangle T i p.1 p.2}) :
      (∃ r : Fin m, p.1 = (c r, c (nxt r))) ∨ (∃ r : Fin m, p.1 = (c (nxt r), c r)) := by
    have hp := vertexLink_oneSkeleton_adj_iff_isTriangle.mpr p.2
    obtain ⟨r, hr⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hp.symm
    obtain ⟨s, hs⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hp
    rcases (cycAdj_iff_eq_next_or_prev hm0 r s).mp ((hadj r s).mp (hr ▸ hs ▸ hp)) with rfl | rfl
    · exact Or.inl ⟨r, Prod.ext hr.symm hs.symm⟩
    · exact Or.inr ⟨prv r, Prod.ext (by dsimp only [nxt, prv]; rw [cycNext_cycPrev, hr]) hs.symm⟩
  have hdisj (r s : Fin m) (heq : (c r, c (nxt r)) = (c (nxt s), c s)) : False :=
    cycPrev_ne_cycNext hm s <| by
      have h1 := hc_inj (congrArg Prod.fst heq); have h2 := hc_inj (congrArg Prod.snd heq)
      dsimp only [nxt] at h1 h2; rw [← h1, ← h2, cycPrev_cycNext]
  let e : Fin m ⊕ Fin m ≃ {p : V × V // IsTriangle T i p.1 p.2} :=
    ⟨Sum.elim (fun r ↦ ⟨(c r, c (nxt r)), htri_fwd r⟩) (fun r ↦ ⟨(c (nxt r), c r),
      (htri_fwd r).swap_23⟩), fun p ↦ if h : ∃ r : Fin m, p.1 = (c r, c (nxt r)) then
      Sum.inl h.choose else Sum.inr ((hmem p).resolve_left h).choose, fun x ↦ by
      rcases x with r | r <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs with hex
      · exact congrArg Sum.inl (hc_inj (congrArg Prod.fst hex.choose_spec).symm)
      · exact absurd ⟨r, rfl⟩ hex
      · exact absurd hex.choose_spec.symm (hdisj _ r)
      · exact congrArg Sum.inr (hc_inj (congrArg Prod.snd ((hmem ⟨(c (nxt r), c r),
          (htri_fwd r).swap_23⟩).resolve_left hex).choose_spec).symm),
     fun p ↦ Subtype.ext <| by dsimp only; split_ifs with h <;> [exact h.choose_spec.symm;
      exact ((hmem p).resolve_left h).choose_spec.symm]⟩
  rw [discreteCurvature_def, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, e]
  rw [show (∑ r : Fin m, triAngle l i (c (nxt r)) (c r)) = ∑ r : Fin m, triAngle l i (c r)
      (c (nxt r)) from Finset.sum_congr rfl fun r _ ↦ triAngle_swap (hl_symm _ _)]; ring

/-- Cotangent weight formula on a cyclic link. -/
lemma cotanWeight_eq_half_add_cyclic {T : AbstractSimplicialComplex V} (l : V → V → ℝ)
    {i : V} {m : ℕ} (hm : 3 ≤ m) (c : Fin m → V) (hc_inj : Function.Injective c)
    (hverts : (T.vertexLink i).vertices = Set.range c)
    (hadj : ∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s)
    (r : Fin m) :
    cotanWeight T l i (c r) = (1 / 2 : ℝ) *
      (Real.cot (triAngle l (c (cycPrev (by omega) r)) i (c r)) +
        Real.cot (triAngle l (c (cycNext (by omega) r)) i (c r))) := by
  have hm0 : 0 < m := by omega
  refine cotanWeight_eq_half_add_of_two_opp l (hc_inj.ne (cycPrev_ne_cycNext hm r)) fun k ↦ ?_
  rw [← vertexLink_oneSkeleton_adj_iff_isTriangle]; refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hk
    rcases (cycAdj_iff_eq_next_or_prev hm0 r s).mp ((hadj r s).mp hk) with rfl | rfl <;> tauto
  · rcases hk with rfl | rfl <;>
      exact (hadj r _).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (by tauto))

/-- Local star admissibility of a conformal factor `u : V → ℝ` at vertex `i : V` for `l`. -/
def IsStarAdmissible (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (i : V) (u : V → ℝ) : Prop :=
  ∀ j k : V, IsTriangle T i j k → 0 < l i j ∧ 0 < l i k ∧ 0 < l j k ∧
    IsEuclidTriAdmissible (fun _ ↦ 0) ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2]
      ![u i, u j, u k]
lemma isStarAdmissible_def (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (i : V) (u : V → ℝ) :
    IsStarAdmissible T l i u ↔ ∀ j k : V, IsTriangle T i j k → 0 < l i j ∧ 0 < l i k ∧ 0 < l j k ∧
      IsEuclidTriAdmissible (fun _ ↦ 0) ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2]
        ![u i, u j, u k] := Iff.rfl
@[simp, grind =] lemma isStarAdmissible_iff {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    {i : V} {u : V → ℝ} : IsStarAdmissible T l i u ↔ ∀ j k : V, IsTriangle T i j k →
      0 < l i j ∧ 0 < l i k ∧ 0 < l j k ∧ IsEuclidTriAdmissible (fun _ ↦ 0)
        ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u i, u j, u k] := Iff.rfl

/-- If `IsPLMetric T l` and `IsPLMetric T (conformalScale u l)`, then `IsStarAdmissible T l i u`. -/
lemma isStarAdmissible_of_isPLMetric {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {u : V → ℝ} (hlu : IsPLMetric T (conformalScale u l)) (i : V) :
    IsStarAdmissible T l i u := fun j k htri ↦ by
  refine ⟨hl.pos_12 htri, hl.pos_13 htri, hl.pos_23 htri, ?_⟩
  rw [isEuclidTriAdmissible_vertexScaling_iff (hl.pos_12 htri) (hl.pos_13 htri) (hl.pos_23 htri)]
  exact ⟨by rw [add_comm]; exact hlu.triangle_ineq htri,
    by rw [hlu.symm i j, hlu.symm i k, add_comm]; exact hlu.triangle_ineq htri.rot,
    by rw [hlu.symm i k, hlu.symm j k, add_comm]; exact hlu.triangle_ineq htri.rot'⟩

/-- When `(T.vertexLink i).IsFinite`, `{u : V → ℝ | IsStarAdmissible T l i u}` is open in
`V → ℝ`. -/
theorem isOpen_starAdmissible {T : AbstractSimplicialComplex V} (l : V → V → ℝ) {i : V}
    (hfin : (T.vertexLink i).IsFinite) : IsOpen {u : V → ℝ | IsStarAdmissible T l i u} := by
  by_cases hpos : ∀ j k : V, IsTriangle T i j k → 0 < l i j ∧ 0 < l i k ∧ 0 < l j k
  · have hSfin : {p : V × V | IsTriangle T i p.1 p.2}.Finite := (hfin.prod hfin).subset fun p hp ↦
      let hadj := vertexLink_oneSkeleton_adj_iff_isTriangle.mpr hp
      ⟨mem_vertices_of_oneSkeleton_adj hadj.symm, mem_vertices_of_oneSkeleton_adj hadj⟩
    let _ : Finite {p : V × V // IsTriangle T i p.1 p.2} := hSfin.to_subtype
    rw [show {u : V → ℝ | IsStarAdmissible T l i u} = ⋂ p : {p : V × V // IsTriangle T i p.1 p.2},
        (fun u : V → ℝ ↦ ![u i, u p.1.1, u p.1.2]) ⁻¹' {w : Fin 3 → ℝ | IsEuclidTriAdmissible
          (fun _ ↦ 0) ![l p.1.1 p.1.2 ^ 2 / 2, l i p.1.2 ^ 2 / 2, l i p.1.1 ^ 2 / 2] w} by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, isStarAdmissible_iff]
      exact ⟨fun h p ↦ (h p.1.1 p.1.2 p.2).2.2.2, fun h j k hjk ↦
        ⟨(hpos j k hjk).1, (hpos j k hjk).2.1, (hpos j k hjk).2.2, h ⟨(j, k), hjk⟩⟩⟩]
    exact isOpen_iInter_of_finite fun p ↦ (isOpen_euclidTriAdmissible _ _).preimage
      (continuous_pi fun m ↦ by fin_cases m <;> simpa using continuous_apply _)
  · rw [show {u : V → ℝ | IsStarAdmissible T l i u} = ∅ from Set.eq_empty_of_forall_notMem
      fun u hu ↦ hpos fun j k hjk ↦ ⟨(hu j k hjk).1, (hu j k hjk).2.1, (hu j k hjk).2.2.1⟩]
    exact isOpen_empty

private lemma hasDerivAt_euclidAngle_zero_curve {η : Fin 3 → ℝ} {w₀ w₁ w₂ : ℝ → ℝ}
    {d₀ d₁ d₂ t₀ : ℝ} (hadm : IsEuclidTriAdmissible (fun _ ↦ 0) η ![w₀ t₀, w₁ t₀, w₂ t₀])
    (h0 : HasDerivAt w₀ d₀ t₀) (h1 : HasDerivAt w₁ d₁ t₀) (h2 : HasDerivAt w₂ d₂ t₀) :
    HasDerivAt (fun t ↦ euclidAngle (fun _ ↦ 0) η ![w₀ t, w₁ t, w₂ t] 0)
      ((1 / 2 : ℝ) * Real.cot (euclidAngle (fun _ ↦ 0) η ![w₀ t₀, w₁ t₀, w₂ t₀] 2) * (d₁ - d₀) +
        (1 / 2 : ℝ) * Real.cot (euclidAngle (fun _ ↦ 0) η ![w₀ t₀, w₁ t₀, w₂ t₀] 1) *
          (d₂ - d₀)) t₀ := by
  let u₀ := ![w₀ t₀, w₁ t₀, w₂ t₀]; let J := euclidTriJacobian (fun _ ↦ 0) η u₀
  let φ : Fin 3 → ℝ →L[ℝ] ℝ := ![ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d₀,
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d₁,
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d₂]
  have hw : HasFDerivAt (fun t : ℝ ↦ (![w₀ t, w₁ t, w₂ t] : Fin 3 → ℝ))
      (ContinuousLinearMap.pi φ) t₀ := hasFDerivAt_pi.mpr fun m ↦ by
    fin_cases m <;> [exact h0.hasFDerivAt; exact h1.hasFDerivAt; exact h2.hasFDerivAt]
  refine (((hasFDerivAt_euclidAngle hadm 0).comp t₀ hw).hasDerivAt).congr_deriv ?_
  have hd_eq : ((-∑ r : Fin 3, J 0 r • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r).comp
      (ContinuousLinearMap.pi φ)) 1 = -(J 0 0 * d₀ + J 0 1 * d₁ + J 0 2 * d₂) := by
    simp [φ, Fin.sum_univ_three]
  have hrow : J 0 0 + J 0 1 + J 0 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, J] using
      congrFun (euclidTriJacobian_mulVec_one (fun _ ↦ 0) η u₀) 0
  have h01 := euclidTriJacobian_vertexScaling_offDiag hadm (by decide : (0 : Fin 3) ≠ 1)
  have h02 := euclidTriJacobian_vertexScaling_offDiag hadm (by decide : (0 : Fin 3) ≠ 2)
  rw [show -((0 : Fin 3) + 1) = 2 from rfl] at h01
  rw [show -((0 : Fin 3) + 2) = 1 from rfl] at h02
  rw [hd_eq, show J 0 0 = -J 0 1 - J 0 2 by linarith]; dsimp only [J, u₀]; rw [h01, h02]; ring

private lemma hasDerivAt_triAngle_conformalScale {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i j k : V} (hij : 0 < l i j) (hik : 0 < l i k)
    (hjk : 0 < l j k) {u : ℝ → V → ℝ} {di dj dk t₀ : ℝ}
    (hadm : IsEuclidTriAdmissible (fun _ ↦ 0) (vsη l i j k) ![u t₀ i, u t₀ j, u t₀ k])
    (hdi : HasDerivAt (fun t ↦ u t i) di t₀) (hdj : HasDerivAt (fun t ↦ u t j) dj t₀)
    (hdk : HasDerivAt (fun t ↦ u t k) dk t₀) :
    HasDerivAt (fun t ↦ triAngle (conformalScale (u t) l) i j k)
      ((1 / 2 : ℝ) * Real.cot (triAngle (conformalScale (u t₀) l) k i j) * (dj - di) +
        (1 / 2 : ℝ) * Real.cot (triAngle (conformalScale (u t₀) l) j i k) * (dk - di)) t₀ := by
  have hw : ContinuousAt (fun t : ℝ ↦ (![u t i, u t j, u t k] : Fin 3 → ℝ)) t₀ :=
    continuousAt_pi.mpr fun m ↦ by
      fin_cases m <;> [exact hdi.continuousAt; exact hdj.continuousAt; exact hdk.continuousAt]
  have heveq : (fun t ↦ triAngle (conformalScale (u t) l) i j k) =ᶠ[nhds t₀]
      (fun t ↦ euclidAngle (fun _ ↦ 0) (vsη l i j k) ![u t i, u t j, u t k] 0) := by
    filter_upwards [hw.preimage_mem_nhds ((isOpen_euclidTriAdmissible (fun _ ↦ 0) (vsη l i j k))
      |>.mem_nhds hadm)] with t ht
    exact triAngle_conformalScale_eq_euclidAngle hij.le hik.le hjk.le ht
  obtain ⟨_, ha1, ha2⟩ :=
    triAngle_conformalScale_eq_euclidAngle_all hl_symm hij.le hik.le hjk.le hadm
  rw [triAngle_swap (conformalScale_symm hl_symm (u t₀) k i)] at ha1; rw [ha1, ha2]
  exact (hasDerivAt_euclidAngle_zero_curve hadm hdi hdj hdk).congr_of_eventuallyEq heveq

/-- Cotangent variation formula for discrete Gaussian curvature at an interior vertex `i`. -/
theorem hasDerivAt_discreteCurvature {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i : V} (hlink : (T.vertexLink i).IsLinkCycle)
    {u : ℝ → V → ℝ} {u' : V → ℝ} {t₀ : ℝ} (hadm : IsStarAdmissible T l i (u t₀))
    (hdi : HasDerivAt (fun t ↦ u t i) (u' i) t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivAt (fun t ↦ u t j) (u' j) t₀) :
    HasDerivAt (fun t ↦ discreteCurvature T (conformalScale (u t) l) i)
      (- ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        cotanWeight T (conformalScale (u t₀) l) i j.1 * (u' j.1 - u' i)) t₀ := by
  classical
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, hc_adj, htri_c⟩ := exists_cyclic_enum_triangles hlink
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0; let prv := cycPrev hm0
  have hfun : (fun t ↦ discreteCurvature T (conformalScale (u t) l) i) = (fun _ ↦ 2 * Real.pi) -
      ∑ r : Fin m, fun t ↦ triAngle (conformalScale (u t) l) i (c r) (c (nxt r)) := by
    ext t; simp only [Pi.sub_apply, Finset.sum_apply]
    exact discreteCurvature_eq_two_pi_sub_sum_cyclic (conformalScale_symm hl_symm (u t)) hm c
      hc_inj hverts hadj_cyc
  have hsum_pi := HasDerivAt.sum (u := Finset.univ) fun r _ ↦ by
    obtain ⟨h1, h2, h3, hadm_r⟩ := hadm (c r) (c (nxt r)) (htri_c r)
    exact hasDerivAt_triAngle_conformalScale hl_symm h1 h2 h3 hadm_r hdi
      (hdj (c r) (hc_adj r)) (hdj (c (nxt r)) (hc_adj (nxt r)))
  rw [hfun]; refine ((hasDerivAt_const t₀ (2 * Real.pi)).sub hsum_pi).congr_deriv ?_
  rw [zero_sub]; congr 1; rw [Finset.sum_add_distrib]
  have hshift : (∑ r : Fin m, (1 / 2 : ℝ) * Real.cot (triAngle (conformalScale (u t₀) l) (c r) i
      (c (nxt r))) * (u' (c (nxt r)) - u' i)) = ∑ s : Fin m, (1 / 2 : ℝ) * Real.cot
      (triAngle (conformalScale (u t₀) l) (c (prv s)) i (c s)) * (u' (c s) - u' i) := by
    rw [← Equiv.sum_comp (cycNextEquiv hm0).symm]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [cycNextEquiv, prv, nxt, cycNext_cycPrev]
  rw [hshift, ← Finset.sum_add_distrib, show (∑ s : Fin m, ((1 / 2 : ℝ) * Real.cot
      (triAngle (conformalScale (u t₀) l) (c (nxt s)) i (c s)) * (u' (c s) - u' i) +
      (1 / 2 : ℝ) * Real.cot (triAngle (conformalScale (u t₀) l) (c (prv s)) i (c s)) *
      (u' (c s) - u' i))) = ∑ s : Fin m, cotanWeight T (conformalScale (u t₀) l) i (c s) *
      (u' (c s) - u' i) from Finset.sum_congr rfl fun s _ ↦ by
    rw [cotanWeight_eq_half_add_cyclic (conformalScale (u t₀) l) hm c hc_inj hverts hadj_cyc s]
    ring]
  let eAdj : Fin m ≃ {j : V // T.oneSkeleton.Adj i j} :=
    ⟨fun s ↦ ⟨c s, hc_adj s⟩, fun j ↦ (Set.mem_range.mp (hverts ▸
      T.mem_vertices_vertexLink_iff.mpr j.2)).choose, fun s ↦ hc_inj (Set.mem_range.mp
      (hverts ▸ T.mem_vertices_vertexLink_iff.mpr (hc_adj s))).choose_spec, fun j ↦ Subtype.ext
      (Set.mem_range.mp (hverts ▸ T.mem_vertices_vertexLink_iff.mpr j.2)).choose_spec⟩
  rw [← finsum_comp_equiv eAdj, finsum_eq_sum_of_fintype]; rfl

/-- Smoothness (`ContDiffAt ℝ n` for all `n : ℕ∞ω`) of `discreteCurvature` on `S → ℝ`. -/
theorem contDiffAt_discreteCurvature {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i : V} (hlink : (T.vertexLink i).IsLinkCycle)
    {S : Finset V} (hi : i ∈ S) (hS : ∀ j : V, T.oneSkeleton.Adj i j → j ∈ S)
    {w₀ : S → ℝ} (hadm : IsStarAdmissible T l i (Function.extend Subtype.val w₀ 0)) {n : ℕ∞ω} :
    ContDiffAt ℝ n
      (fun w : S → ℝ ↦ discreteCurvature T (conformalScale (Function.extend Subtype.val w 0) l) i)
      w₀ := by
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, hc_adj, htri_c⟩ := exists_cyclic_enum_triangles hlink
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0; have hc_mem (r : Fin m) : c r ∈ S := hS (c r) (hc_adj r)
  have hext (w : S → ℝ) (v : V) (hv : v ∈ S) : Function.extend Subtype.val w 0 v = w ⟨v, hv⟩ :=
    Subtype.val_injective.extend_apply w 0 ⟨v, hv⟩
  let η : Fin m → Fin 3 → ℝ := fun r ↦ vsη l i (c r) (c (nxt r))
  let proj : Fin m → (S → ℝ) → (Fin 3 → ℝ) := fun r w ↦
    ![w ⟨i, hi⟩, w ⟨c r, hc_mem r⟩, w ⟨c (nxt r), hc_mem (nxt r)⟩]
  have hproj_cd (r : Fin m) {k : ℕ∞ω} : ContDiff ℝ k (proj r) :=
    contDiff_pi.mpr fun a ↦ by fin_cases a <;> exact contDiff_apply ℝ (fun _ : S ↦ ℝ) _
  have hadm_r₀ (r : Fin m) : IsEuclidTriAdmissible (fun _ ↦ 0) (η r) (proj r w₀) := by
    obtain ⟨_, _, _, h⟩ := hadm (c r) (c (nxt r)) (htri_c r)
    rwa [hext w₀ i hi, hext w₀ (c r) (hc_mem r), hext w₀ (c (nxt r)) (hc_mem (nxt r))] at h
  have heveq : (fun w : S → ℝ ↦ 2 * Real.pi - ∑ r : Fin m, euclidAngle (fun _ ↦ 0) (η r)
      (proj r w) 0) =ᶠ[nhds w₀] fun w : S → ℝ ↦ discreteCurvature T (conformalScale
        (Function.extend Subtype.val w 0) l) i := by
    filter_upwards [Filter.eventually_all.mpr fun r ↦ (hproj_cd r (k := 0)).continuous.continuousAt
      |>.preimage_mem_nhds ((isOpen_euclidTriAdmissible (fun _ ↦ 0) (η r)).mem_nhds
      (hadm_r₀ r))] with w hw
    rw [discreteCurvature_eq_two_pi_sub_sum_cyclic (conformalScale_symm hl_symm _) hm c hc_inj
      hverts hadj_cyc]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    obtain ⟨h1, h2, h3, _⟩ := hadm (c r) (c (nxt r)) (htri_c r)
    have hwa : IsEuclidTriAdmissible (fun _ ↦ 0) (η r) ![Function.extend Subtype.val w 0 i,
        Function.extend Subtype.val w 0 (c r), Function.extend Subtype.val w 0 (c (nxt r))] := by
      rw [hext w i hi, hext w (c r) (hc_mem r), hext w (c (nxt r)) (hc_mem (nxt r))]; exact hw r
    rw [triAngle_conformalScale_eq_euclidAngle h1.le h2.le h3.le hwa,
      hext w i hi, hext w (c r) (hc_mem r), hext w (c (nxt r)) (hc_mem (nxt r))]
  refine (ContDiffAt.sub contDiffAt_const (ContDiffAt.sum fun r _ ↦ ?_)).congr_of_eventuallyEq
    heveq.symm
  exact (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).contDiffAt.comp (proj r w₀)
    ((contDiffOn_euclidAngle (fun _ ↦ 0) (η r)).contDiffAt ((isOpen_euclidTriAdmissible
      (fun _ ↦ 0) (η r)).mem_nhds (hadm_r₀ r))))).comp w₀ (hproj_cd r).contDiffAt

end CurvatureVariation

/-! ### 4. Luo--Sun--Wu $1$-Ring Euclidean Maximum Principle -/

section OneRingMaxPrinciple
variable {V : Type*}

private noncomputable abbrev oneRingη (a : ℝ) : Fin 3 → ℝ := ![a ^ 2 / 2, 1 / 2, 1 / 2]
private noncomputable abbrev oneRingW (y₁ y₂ : ℝ) : Fin 3 → ℝ := ![0, -Real.log y₁, -Real.log y₂]
private noncomputable abbrev oneRingAdm (a y₁ y₂ : ℝ) : Prop :=
  IsEuclidTriAdmissible (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂)
private noncomputable abbrev oneRingAng (a y₁ y₂ : ℝ) (k : Fin 3) : ℝ :=
  euclidAngle (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) k

private lemma oneRing_xt_pos {y y' t : ℝ} (hy : 0 < y) (hy' : 0 < y') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < (1 - t) * y + t * y' := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using hy
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) hy.le) (mul_pos ht0 hy')

private lemma add_le_pi_iff_cos_add_nonneg {α β : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hβ0 : 0 < β) (hβπ : β < Real.pi) : α + β ≤ Real.pi ↔ 0 ≤ Real.cos α + Real.cos β := by
  calc α + β ≤ Real.pi ↔ α ≤ Real.pi - β := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    _ ↔ Real.cos (Real.pi - β) ≤ Real.cos α :=
      (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩ ⟨hα0.le, hαπ.le⟩).symm
    _ ↔ 0 ≤ Real.cos α + Real.cos β := by rw [Real.cos_pi_sub]; constructor <;> intro <;> linarith

private lemma cos_euclidAngle_eq_edgeLenSq {ε η u : Fin 3 → ℝ}
    (hu : IsEuclidTriAdmissible ε η u) (m : Fin 3) : Real.cos (euclidAngle ε η u m) =
      (euclidEdgeLenSq ε η u (m + 1) + euclidEdgeLenSq ε η u (m + 2) - euclidEdgeLenSq ε η u m) /
        (2 * euclidEdgeLen ε η u (m + 1) * euclidEdgeLen ε η u (m + 2)) := by
  have hsin := (Real.sin_pos_of_pos_of_lt_pi (euclidAngle_pos hu m) (euclidAngle_lt_pi hu m)).ne'
  have hA := (Real.sqrt_pos.mpr hu.heronSq_pos).ne'
  have hl1 := (hu.edgeLen_pos (m + 1)).ne'; have hl2 := (hu.edgeLen_pos (m + 2)).ne'
  rw [← mul_div_cancel_right₀ (Real.cos (euclidAngle ε η u m)) hsin, mul_div_right_comm,
    ← Real.cot_eq_cos_div_sin, cot_euclidAngle hu m, sin_euclidAngle hu m]; field_simp

private lemma cycNext_iterate_val {m : ℕ} (hm0 : 0 < m) (r₀ : Fin m) (k : ℕ) :
    ((cycNext hm0)^[k] r₀).val = (r₀.val + k) % m := by
  induction k with | zero => simp [Nat.mod_eq_of_lt r₀.isLt] | succ k ih =>
    rw [Function.iterate_succ_apply', cycNext_val, ih, Nat.mod_add_mod, Nat.add_assoc]

private lemma oneRing_uVec_lens {a y₁ y₂ : ℝ} (ha : 0 < a) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    euclidEdgeLenSq (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) 0 = a ^ 2 / (y₁ * y₂) ∧
      euclidEdgeLenSq (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) 1 = y₂⁻¹ ∧
      euclidEdgeLenSq (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) 2 = y₁⁻¹ ∧
      euclidEdgeLen (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) 0 = a / (√y₁ * √y₂) ∧
      euclidEdgeLen (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) 1 = (√y₂)⁻¹ ∧
      euclidEdgeLen (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) 2 = (√y₁)⁻¹ ∧
      (oneRingAdm a y₁ y₂ ↔ 0 < 2 * a ^ 2 * (y₁ + y₂) - (y₁ - y₂) ^ 2 - a ^ 4) := by
  have hs0 : euclidEdgeLenSq (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) 0 = a ^ 2 / (y₁ * y₂) := by
    rw [euclidEdgeLenSq_def]; dsimp
    rw [Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hy₁, Real.exp_log hy₂]; ring
  have hs1 : euclidEdgeLenSq (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) 1 = y₂⁻¹ := by
    rw [euclidEdgeLenSq_def]; dsimp; rw [add_zero, Real.exp_neg, Real.exp_log hy₂]; ring
  have hs2 : euclidEdgeLenSq (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) 2 = y₁⁻¹ := by
    rw [euclidEdgeLenSq_def]; dsimp; rw [zero_add, Real.exp_neg, Real.exp_log hy₁]; ring
  have hl0 : euclidEdgeLen (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) 0 = a / (√y₁ * √y₂) := by
    rw [euclidEdgeLen_def, hs0, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ha.le,
      Real.sqrt_mul hy₁.le]
  refine ⟨hs0, hs1, hs2, hl0, by rw [euclidEdgeLen_def, hs1, Real.sqrt_inv],
    by rw [euclidEdgeLen_def, hs2, Real.sqrt_inv], ?_⟩
  have hpos : ∀ k : Fin 3, 0 < euclidEdgeLenSq (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) k :=
    fun k ↦ by fin_cases k <;> dsimp <;> [rw [hs0]; rw [hs1]; rw [hs2]] <;> positivity
  rw [oneRingAdm, isEuclidTriAdmissible_iff_heronSq_pos, and_iff_right hpos,
    euclidHeronSq_eq_mul fun k ↦ (hpos k).le, show ∀ l0 l1 l2 : ℝ, (l0 + l1 + l2) * (l1 + l2 - l0) *
      (l2 + l0 - l1) * (l0 + l1 - l2) / 4 = (2 * l0 ^ 2 * l1 ^ 2 + 2 * l0 ^ 2 * l2 ^ 2 +
        2 * l1 ^ 2 * l2 ^ 2 - (l0 ^ 2) ^ 2 - (l1 ^ 2) ^ 2 - (l2 ^ 2) ^ 2) / 4 from fun _ _ _ ↦ by
      ring, sq_euclidEdgeLen (hpos 0).le, sq_euclidEdgeLen (hpos 1).le,
    sq_euclidEdgeLen (hpos 2).le, hs0, hs1, hs2]
  have h1 := hy₁.ne'; have h2 := hy₂.ne'
  rw [show (2 * (a ^ 2 / (y₁ * y₂)) * y₂⁻¹ + 2 * (a ^ 2 / (y₁ * y₂)) * y₁⁻¹ + 2 * y₂⁻¹ * y₁⁻¹ -
      (a ^ 2 / (y₁ * y₂)) ^ 2 - (y₂⁻¹) ^ 2 - (y₁⁻¹) ^ 2) / 4 =
      (2 * a ^ 2 * (y₁ + y₂) - (y₁ - y₂) ^ 2 - a ^ 4) / (4 * y₁ ^ 2 * y₂ ^ 2) by field_simp; ring]
  exact div_pos_iff_of_pos_right (by positivity)

private lemma oneRing_uVec_match {T : AbstractSimplicialComplex V} {i j₁ j₂ : V}
    (htri : IsTriangle T i j₁ j₂) {L : V → V → ℝ} (hL : IsPLMetric T L) {a y₁ y₂ : ℝ}
    (ha : a = L j₁ j₂ / (L i j₁ * L i j₂)) (hy₁ : y₁ = (L i j₁)⁻¹ ^ 2) (hy₂ : y₂ = (L i j₂)⁻¹ ^ 2) :
    oneRingAdm a y₁ y₂ ∧ oneRingAng a y₁ y₂ 0 = triAngle L i j₁ j₂ ∧
      oneRingAng a y₁ y₂ 1 = triAngle L j₁ i j₂ ∧ oneRingAng a y₁ y₂ 2 = triAngle L j₂ i j₁ := by
  have hsp1 := hL.pos_12 htri; have hsp2 := hL.pos_13 htri; have hlk := hL.pos_23 htri
  obtain ⟨_, _, _, hl0, hl1, hl2, _⟩ := oneRing_uVec_lens (ha ▸ div_pos hlk (mul_pos hsp1 hsp2))
    (hy₁ ▸ sq_pos_of_pos (inv_pos.mpr hsp1)) (hy₂ ▸ sq_pos_of_pos (inv_pos.mpr hsp2))
  have hsq1 : √y₁ = (L i j₁)⁻¹ := by rw [hy₁, Real.sqrt_sq (inv_nonneg.mpr hsp1.le)]
  have hsq2 : √y₂ = (L i j₂)⁻¹ := by rw [hy₂, Real.sqrt_sq (inv_nonneg.mpr hsp2.le)]
  have he0 : euclidEdgeLen (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) 0 = L j₁ j₂ := by
    rw [hl0, hsq1, hsq2, ha]; field_simp
  have he1 : euclidEdgeLen (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) 1 = L i j₂ := by
    rw [hl1, hsq2, inv_inv]
  have he2 : euclidEdgeLen (fun _ ↦ 0) (oneRingη a) (oneRingW y₁ y₂) 2 = L i j₁ := by
    rw [hl2, hsq1, inv_inv]
  have hadm : oneRingAdm a y₁ y₂ := by
    rw [oneRingAdm, isEuclidTriAdmissible_iff]; refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [← euclidEdgeLen_pos_iff]; fin_cases k <;> dsimp <;>
        [rw [he0]; rw [he1]; rw [he2]] <;> assumption
    · fin_cases k <;> [change euclidEdgeLen _ _ _ 0 < euclidEdgeLen _ _ _ 1 +
          euclidEdgeLen _ _ _ 2; change euclidEdgeLen _ _ _ 1 < euclidEdgeLen _ _ _ 2 +
          euclidEdgeLen _ _ _ 0; change euclidEdgeLen _ _ _ 2 < euclidEdgeLen _ _ _ 0 +
          euclidEdgeLen _ _ _ 1]
      · rw [he0, he1, he2, add_comm]; exact hL.triangle_ineq htri
      · rw [he1, he2, he0, ← hL.symm j₁ i, ← hL.symm j₂ i, add_comm]
        exact hL.triangle_ineq htri.rot
      · rw [he2, he0, he1, ← hL.symm j₂ i, ← hL.symm j₂ j₁, add_comm]
        exact hL.triangle_ineq htri.rot'
  refine ⟨hadm, ?_, ?_, ?_⟩ <;> [
    rw [oneRingAng, euclidAngle_eq_arccos hadm 0, triAngle_def, triCosAngle_def,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, he0, he1, he2];
    rw [oneRingAng, euclidAngle_eq_arccos hadm 1, triAngle_def, triCosAngle_def,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, he0, he1, he2,
      hL.symm j₁ i];
    rw [oneRingAng, euclidAngle_eq_arccos hadm 2, triAngle_def, triCosAngle_def,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, he0, he1, he2,
      hL.symm j₂ i, hL.symm j₂ j₁]] <;> (congr 1; ring)

private lemma oneRing_cos_sum {ap an yp y yn : ℝ} (hap : 0 < ap) (han : 0 < an) (hyp : 0 < yp)
    (hy : 0 < y) (hyn : 0 < yn) (hadm_p : oneRingAdm ap yp y) (hadm_n : oneRingAdm an y yn) :
    2 * √y * (Real.cos (oneRingAng ap yp y 1) + Real.cos (oneRingAng an y yn 2)) =
      (y + ap ^ 2 - yp) / ap + (y + an ^ 2 - yn) / an := by
  obtain ⟨hs0_n, hs1_n, hs2_n, hl0_n, hl1_n, _, _⟩ := oneRing_uVec_lens han hy hyn
  obtain ⟨hs0_p, hs1_p, hs2_p, hl0_p, _, hl2_p, _⟩ := oneRing_uVec_lens hap hyp hy
  have hsy := (Real.sqrt_pos.mpr hy).ne'; have hsn := (Real.sqrt_pos.mpr hyn).ne'
  have hsp := (Real.sqrt_pos.mpr hyp).ne'; have hap0 := hap.ne'; have han0 := han.ne'
  rw [oneRingAng, oneRingAng, cos_euclidAngle_eq_edgeLenSq hadm_p 1,
    cos_euclidAngle_eq_edgeLenSq hadm_n 2, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, hs0_p, hs1_p, hs2_p, hl0_p, hl2_p,
    hs0_n, hs1_n, hs2_n, hl0_n, hl1_n]
  field_simp; rw [Real.sq_sqrt hy.le, Real.sq_sqrt hyn.le, Real.sq_sqrt hyp.le]; ring

private lemma oneRing_heron_interp_adm {a x₁ x₂ x₁' x₂' t : ℝ} (ha : 0 < a) (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (hx₁' : 0 < x₁') (hx₂' : 0 < x₂') (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hadm : oneRingAdm a x₁ x₂) (hadm' : oneRingAdm a x₁' x₂') :
    oneRingAdm a ((1 - t) * x₁ + t * x₁') ((1 - t) * x₂ + t * x₂') := by
  rw [(oneRing_uVec_lens ha (oneRing_xt_pos hx₁ hx₁' ht) (oneRing_xt_pos hx₂ hx₂' ht)).2.2.2.2.2.2]
  have hHx := (oneRing_uVec_lens ha hx₁ hx₂).2.2.2.2.2.2.mp hadm
  have hHx' := (oneRing_uVec_lens ha hx₁' hx₂').2.2.2.2.2.2.mp hadm'
  rw [show 2 * a ^ 2 * (((1 - t) * x₁ + t * x₁') + ((1 - t) * x₂ + t * x₂')) -
      (((1 - t) * x₁ + t * x₁') - ((1 - t) * x₂ + t * x₂')) ^ 2 - a ^ 4 =
      (1 - t) * (2 * a ^ 2 * (x₁ + x₂) - (x₁ - x₂) ^ 2 - a ^ 4) + t * (2 * a ^ 2 * (x₁' + x₂') -
        (x₁' - x₂') ^ 2 - a ^ 4) + t * (1 - t) * ((x₁' - x₂') - (x₁ - x₂)) ^ 2 by ring]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · linarith
  · linarith [mul_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) hHx.le, mul_pos ht0 hHx',
      mul_nonneg (mul_nonneg ht0.le (by linarith [ht.2] : 0 ≤ 1 - t))
        (sq_nonneg ((x₁' - x₂') - (x₁ - x₂)))]

private noncomputable def oneRingD {m : ℕ} (hm0 : 0 < m) (a y : Fin m → ℝ) (r : Fin m) : ℝ :=
  (y r + a (cycPrev hm0 r) ^ 2 - y (cycPrev hm0 r)) / a (cycPrev hm0 r) +
    (y r + a r ^ 2 - y (cycNext hm0 r)) / a r

private lemma oneRing_D_sum_pos {m : ℕ} (hm0 : 0 < m) {a x : Fin m → ℝ} (ha : ∀ r, 0 < a r) :
    (∑ r : Fin m, oneRingD hm0 a x r) = 2 * ∑ s : Fin m, a s := by
  simp only [oneRingD]; rw [Finset.sum_add_distrib]
  have hreidx : (∑ r : Fin m, (x r + a (cycPrev hm0 r) ^ 2 - x (cycPrev hm0 r)) /
        a (cycPrev hm0 r)) = ∑ s : Fin m, (x (cycNext hm0 s) + a s ^ 2 - x s) / a s := by
    rw [← Equiv.sum_comp (cycNextEquiv hm0)]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [cycNextEquiv, cycPrev_cycNext]
  rw [hreidx, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by have := (ha s).ne'; field_simp; ring

private lemma oneRing_D_nn_of {i : V} {m : ℕ} (hm0 : 0 < m) (j : Fin m → V) {a y : Fin m → ℝ}
    (ha : ∀ r, 0 < a r) (hy : ∀ s, 0 < y s) {L : V → V → ℝ}
    (hend : ∀ r, oneRingAdm (a r) (y r) (y (cycNext hm0 r)) ∧
      oneRingAng (a r) (y r) (y (cycNext hm0 r)) 0 = triAngle L i (j r) (j (cycNext hm0 r)) ∧
      oneRingAng (a r) (y r) (y (cycNext hm0 r)) 1 = triAngle L (j r) i (j (cycNext hm0 r)) ∧
      oneRingAng (a r) (y r) (y (cycNext hm0 r)) 2 = triAngle L (j (cycNext hm0 r)) i (j r))
    (hL_del : ∀ r, triAngle L (j (cycPrev hm0 r)) i (j r) +
      triAngle L (j (cycNext hm0 r)) i (j r) ≤ Real.pi) (r : Fin m) : 0 ≤ oneRingD hm0 a y r := by
  have hp := (hend (cycPrev hm0 r)).1; simp only [cycNext_cycPrev] at hp
  have hbm := (hend (cycPrev hm0 r)).2.2.1; simp only [cycNext_cycPrev] at hbm
  rw [oneRingD, ← oneRing_cos_sum (ha _) (ha r) (hy _) (hy r) (hy _) hp (hend r).1]
  exact mul_nonneg (by positivity) ((add_le_pi_iff_cos_add_nonneg (euclidAngle_pos hp 1)
    (euclidAngle_lt_pi hp 1) (euclidAngle_pos (hend r).1 2) (euclidAngle_lt_pi (hend r).1 2)).mp
    (by
      change oneRingAng (a (cycPrev hm0 r)) (y (cycPrev hm0 r)) (y r) 1 +
        oneRingAng (a r) (y r) (y (cycNext hm0 r)) 2 ≤ Real.pi
      rw [hbm, (hend r).2.2.2]; exact hL_del r))

private lemma oneRing_Θ_deriv {m : ℕ} (hm0 : 0 < m) {a x x' : Fin m → ℝ}
    (hx : ∀ r, 0 < x r) (hx' : ∀ r, 0 < x' r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hadm : ∀ r, oneRingAdm (a r)
      ((1 - t) * x r + t * x' r) ((1 - t) * x (cycNext hm0 r) + t * x' (cycNext hm0 r))) :
    let xt := fun τ r ↦ (1 - τ) * x r + τ * x' r
    HasDerivAt (fun τ ↦ ∑ r : Fin m, oneRingAng (a r) (xt τ r) (xt τ (cycNext hm0 r)) 0)
      (- ∑ s : Fin m, (1 / (2 * xt t s)) *
        (Real.cot (oneRingAng (a (cycPrev hm0 s)) (xt t (cycPrev hm0 s)) (xt t s) 1) +
        Real.cot (oneRingAng (a s) (xt t s) (xt t (cycNext hm0 s)) 2)) * (x' s - x s)) t := by
  intro xt; let nxt := cycNext hm0; let prv := cycPrev hm0
  have hxt (r : Fin m) := oneRing_xt_pos (hx r) (hx' r) ht
  have hlog (r : Fin m) : HasDerivAt (fun τ ↦ -Real.log (xt τ r)) (-((x' r - x r) / xt t r)) t := by
    have hlin : HasDerivAt (fun τ ↦ xt τ r) (x' r - x r) t :=
      ((((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const (x r)).add
        ((hasDerivAt_id t).mul_const (x' r))).congr_deriv (by ring)
    refine ((Real.hasDerivAt_log (hxt r).ne').comp t hlin).neg.congr_deriv ?_; ring
  refine ((HasDerivAt.sum (u := Finset.univ) fun r _ ↦ hasDerivAt_euclidAngle_zero_curve
    (hadm r) (hasDerivAt_const t 0) (hlog r) (hlog (nxt r))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by rw [Finset.sum_apply])).congr_deriv ?_
  rw [Finset.sum_add_distrib, show (∑ r : Fin m, (1 / 2 : ℝ) *
      Real.cot (oneRingAng (a r) (xt t r) (xt t (nxt r)) 1) *
      (-((x' (nxt r) - x (nxt r)) / xt t (nxt r)) - 0)) = ∑ s : Fin m, (1 / 2 : ℝ) *
      Real.cot (oneRingAng (a (prv s)) (xt t (prv s)) (xt t s) 1) * (-((x' s - x s) / xt t s)) by
    rw [← Equiv.sum_comp (cycNextEquiv hm0).symm]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [cycNextEquiv, prv, nxt, cycNext_cycPrev]]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by
    have := (hxt s).ne'; dsimp only [nxt, prv]; field_simp; ring

private lemma oneRing_max_step {m : ℕ} (hm0 : 0 < m) {a x x' : Fin m → ℝ} (ha_pos : ∀ r, 0 < a r)
    (hx_pos : ∀ r, 0 < x r) (hx'_pos : ∀ r, 0 < x' r) (hDx_nn : ∀ r, 0 ≤ oneRingD hm0 a x r)
    (hDx'_nn : ∀ r, 0 ≤ oneRingD hm0 a x' r)
    (hadm_half : ∀ r, oneRingAdm (a r) ((1 - 1 / 2) * x r + (1 / 2) * x' r)
      ((1 - 1 / 2) * x (cycNext hm0 r) + (1 / 2) * x' (cycNext hm0 r)))
    (hcos_half : ∀ r, 2 * √((1 - 1 / 2) * x r + (1 / 2) * x' r) *
      (Real.cos (oneRingAng (a (cycPrev hm0 r)) ((1 - 1 / 2) * x (cycPrev hm0 r) +
          (1 / 2) * x' (cycPrev hm0 r)) ((1 - 1 / 2) * x r + (1 / 2) * x' r) 1) +
        Real.cos (oneRingAng (a r) ((1 - 1 / 2) * x r + (1 / 2) * x' r)
          ((1 - 1 / 2) * x (cycNext hm0 r) + (1 / 2) * x' (cycNext hm0 r)) 2)) =
      oneRingD hm0 a (fun s ↦ (1 - 1 / 2) * x s + (1 / 2) * x' s) r)
    (hD_aff : ∀ r, oneRingD hm0 a (fun s ↦ (1 - 1 / 2) * x s + (1 / 2) * x' s) r =
      (1 - 1 / 2) * oneRingD hm0 a x r + (1 / 2) * oneRingD hm0 a x' r)
    {r₀ s : Fin m} (hv_pos : 0 < x' r₀ - x r₀) (hvs : x' s - x s = x' r₀ - x r₀)
    (hrmax : ∀ q : Fin m, x' q - x q ≤ x' r₀ - x r₀)
    (hterm : 1 / (2 * ((1 - 1 / 2) * x s + (1 / 2) * x' s)) *
      (Real.cot (oneRingAng (a (cycPrev hm0 s)) ((1 - 1 / 2) * x (cycPrev hm0 s) +
          (1 / 2) * x' (cycPrev hm0 s)) ((1 - 1 / 2) * x s + (1 / 2) * x' s) 1) +
        Real.cot (oneRingAng (a s) ((1 - 1 / 2) * x s + (1 / 2) * x' s)
          ((1 - 1 / 2) * x (cycNext hm0 s) + (1 / 2) * x' (cycNext hm0 s)) 2)) *
      (x' s - x s) = 0) :
    oneRingD hm0 a x s = 0 ∧ x' (cycNext hm0 s) - x (cycNext hm0 s) = x' r₀ - x r₀ := by
  let nxt := cycNext hm0; let prv := cycPrev hm0
  let xh : Fin m → ℝ := fun q ↦ (1 - 1 / 2) * x q + (1 / 2) * x' q
  have hxh_pos : 0 < xh s := oneRing_xt_pos (hx_pos s) (hx'_pos s) ⟨by norm_num, by norm_num⟩
  have hadm_p : oneRingAdm (a (prv s)) (xh (prv s)) (xh s) := by
    simpa only [nxt, prv, cycNext_cycPrev] using hadm_half (prv s)
  have hcot0 : Real.cot (oneRingAng (a (prv s)) (xh (prv s)) (xh s) 1) +
      Real.cot (oneRingAng (a s) (xh s) (xh (nxt s)) 2) = 0 :=
    ((mul_eq_zero.mp hterm).resolve_right (hvs ▸ hv_pos).ne' |> mul_eq_zero.mp).resolve_left
      (one_div_pos.mpr (mul_pos two_pos hxh_pos)).ne'
  have hsum_pi : oneRingAng (a (prv s)) (xh (prv s)) (xh s) 1 +
      oneRingAng (a s) (xh s) (xh (nxt s)) 2 = Real.pi :=
    (cotanSum_eq_zero_iff (euclidAngle_pos hadm_p 1) (euclidAngle_lt_pi hadm_p 1)
      (euclidAngle_pos (hadm_half s) 2) (euclidAngle_lt_pi (hadm_half s) 2)).mp hcot0
  have hD_half : oneRingD hm0 a xh s = 0 := by
    rw [← hcos_half s, show Real.cos (oneRingAng (a (prv s)) (xh (prv s)) (xh s) 1) +
      Real.cos (oneRingAng (a s) (xh s) (xh (nxt s)) 2) = 0 by
        rw [show oneRingAng (a (prv s)) (xh (prv s)) (xh s) 1 =
          Real.pi - oneRingAng (a s) (xh s) (xh (nxt s)) 2 by linarith, Real.cos_pi_sub]; ring,
      mul_zero]
  rw [hD_aff s] at hD_half
  have hDs_x : oneRingD hm0 a x s = 0 := by linarith [hDx_nn s, hDx'_nn s]
  have hDs_x' : oneRingD hm0 a x' s = 0 := by linarith [hDx_nn s, hDx'_nn s]
  have hsub : ((x' s - x s) - (x' (prv s) - x (prv s))) / a (prv s) +
      ((x' s - x s) - (x' (nxt s) - x (nxt s))) / a s = 0 := by
    rw [show ((x' s - x s) - (x' (prv s) - x (prv s))) / a (prv s) +
        ((x' s - x s) - (x' (nxt s) - x (nxt s))) / a s =
      oneRingD hm0 a x' s - oneRingD hm0 a x s by simp only [oneRingD]; ring,
      hDs_x', hDs_x, sub_self]
  have hn := (add_eq_zero_iff_of_nonneg
    (div_nonneg (sub_nonneg.mpr (hvs ▸ hrmax (prv s))) (ha_pos (prv s)).le)
    (div_nonneg (sub_nonneg.mpr (hvs ▸ hrmax (nxt s))) (ha_pos s).le)).mp hsub
  have hdiv0 := (div_eq_zero_iff.mp hn.2).resolve_right (ha_pos s).ne'
  exact ⟨hDs_x, by dsimp only [nxt] at hdiv0; linarith⟩

private lemma oneRing_max_principle_zero {T : AbstractSimplicialComplex V} {i : V} {m : ℕ}
    (hm : 3 ≤ m) (j : Fin m → V) (htri : ∀ r, IsTriangle T i (j r) (j (cycNext (by omega) r)))
    {l l' : V → V → ℝ} (hl : IsPLMetric T l) (hl' : IsPLMetric T l')
    (hdel : ∀ r, triAngle l (j (cycPrev (by omega) r)) i (j r) +
      triAngle l (j (cycNext (by omega) r)) i (j r) ≤ Real.pi)
    (hdel' : ∀ r, triAngle l' (j (cycPrev (by omega) r)) i (j r) +
      triAngle l' (j (cycNext (by omega) r)) i (j r) ≤ Real.pi)
    (hsum : ∑ r, triAngle l i (j r) (j (cycNext (by omega) r)) = 2 * Real.pi)
    (hsum' : ∑ r, triAngle l' i (j r) (j (cycNext (by omega) r)) = 2 * Real.pi)
    {u : V → ℝ} (hui : u i = 0) (hsp : ∀ r, l' i (j r) = conformalScale u l i (j r))
    (hlk : ∀ r, l' (j r) (j (cycNext (by omega) r)) =
      conformalScale u l (j r) (j (cycNext (by omega) r)))
    (hle : ∀ r, u (j r) ≤ 0) : ∀ r, u (j r) = 0 := by
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0; let prv := cycPrev hm0
  let a : Fin m → ℝ := fun r ↦ l (j r) (j (nxt r)) / (l i (j r) * l i (j (nxt r)))
  have ha_pos (r : Fin m) : 0 < a r :=
    div_pos (hl.pos_23 (htri r)) (mul_pos (hl.pos_12 (htri r)) (hl.pos_13 (htri r)))
  have ha_eq (r : Fin m) : a r = l' (j r) (j (nxt r)) / (l' i (j r) * l' i (j (nxt r))) := by
    dsimp only [a]; rw [hlk r, hsp r, hsp (nxt r)]; simp only [conformalScale_apply, hui, zero_add]
    rw [show Real.exp ((u (j r) + u (j (nxt r))) / 2) =
      Real.exp (u (j r) / 2) * Real.exp (u (j (nxt r)) / 2) by rw [← Real.exp_add]; congr 1; ring]
    have h1 := (hl.pos_12 (htri r)).ne'; have h2 := (hl.pos_12 (htri (nxt r))).ne'
    dsimp only [nxt] at h2 ⊢; field_simp
  let x : Fin m → ℝ := fun r ↦ (l i (j r))⁻¹ ^ 2
  let x' : Fin m → ℝ := fun r ↦ (l' i (j r))⁻¹ ^ 2
  have hx_pos (r : Fin m) : 0 < x r := sq_pos_of_pos (inv_pos.mpr (hl.pos_12 (htri r)))
  have hx'_pos (r : Fin m) : 0 < x' r := sq_pos_of_pos (inv_pos.mpr (hl'.pos_12 (htri r)))
  have hx'_eq (r : Fin m) : x' r = Real.exp (-u (j r)) * x r := by
    dsimp only [x, x']; rw [hsp r, conformalScale_apply, hui, zero_add, mul_inv, mul_pow,
      show (Real.exp (u (j r) / 2))⁻¹ ^ 2 = Real.exp (-u (j r)) by
        rw [← Real.exp_neg, sq, ← Real.exp_add]; congr 1; ring]
  have hx_le (r : Fin m) : x r ≤ x' r :=
    hx'_eq r ▸ le_mul_of_one_le_left (hx_pos r).le (Real.one_le_exp (by linarith [hle r]))
  let xt : ℝ → Fin m → ℝ := fun t r ↦ (1 - t) * x r + t * x' r
  have hxt_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (r : Fin m) :=
    oneRing_xt_pos (hx_pos r) (hx'_pos r) ht
  have hend_x := fun r ↦ oneRing_uVec_match (htri r) hl rfl rfl rfl
  have hend_x' := fun r ↦ oneRing_uVec_match (htri r) hl' (ha_eq r) rfl rfl
  have hadm_xt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (r : Fin m) :=
    oneRing_heron_interp_adm (ha_pos r) (hx_pos r) (hx_pos (nxt r))
      (hx'_pos r) (hx'_pos (nxt r)) ht (hend_x r).1 (hend_x' r).1
  have hadm_xt_prv {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (s : Fin m) :
      oneRingAdm (a (prv s)) (xt t (prv s)) (xt t s) := by
    simpa only [nxt, prv, cycNext_cycPrev] using hadm_xt ht (prv s)
  have hcos_sum {y : Fin m → ℝ} (hy : ∀ s, 0 < y s)
      (hadm_y : ∀ s, oneRingAdm (a s) (y s) (y (nxt s))) (r : Fin m) :
      2 * √(y r) * (Real.cos (oneRingAng (a (prv r)) (y (prv r)) (y r) 1) +
        Real.cos (oneRingAng (a r) (y r) (y (nxt r)) 2)) = oneRingD hm0 a y r := by
    have hp := hadm_y (prv r); dsimp only [nxt, prv] at hp; rw [cycNext_cycPrev hm0 r] at hp
    exact oneRing_cos_sum (ha_pos (prv r)) (ha_pos r) (hy (prv r)) (hy r) (hy (nxt r)) hp (hadm_y r)
  have hDx_nn := oneRing_D_nn_of hm0 j ha_pos hx_pos hend_x hdel
  have hDx'_nn := oneRing_D_nn_of hm0 j ha_pos hx'_pos hend_x' hdel'
  have hD_aff (t : ℝ) (r : Fin m) :
      oneRingD hm0 a (xt t) r = (1 - t) * oneRingD hm0 a x r + t * oneRingD hm0 a x' r := by
    simp only [oneRingD, xt]; have h1 := (ha_pos (prv r)).ne'; have h2 := (ha_pos r).ne'
    field_simp; ring
  let v : Fin m → ℝ := fun r ↦ x' r - x r
  have hv_nn (r : Fin m) : 0 ≤ v r := sub_nonneg.mpr (hx_le r)
  let Θ : ℝ → ℝ := fun t ↦ ∑ r : Fin m, oneRingAng (a r) (xt t r) (xt t (nxt r)) 0
  let Θ' : ℝ → ℝ := fun t ↦ - ∑ s : Fin m, (1 / (2 * xt t s)) *
    (Real.cot (oneRingAng (a (prv s)) (xt t (prv s)) (xt t s) 1) +
      Real.cot (oneRingAng (a s) (xt t s) (xt t (nxt s)) 2)) * v s
  have hΘ_deriv {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt Θ (Θ' t) t :=
    oneRing_Θ_deriv hm0 hx_pos hx'_pos ht (hadm_xt ht)
  have hcot_nn {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (s : Fin m) :
      0 ≤ Real.cot (oneRingAng (a (prv s)) (xt t (prv s)) (xt t s) 1) +
        Real.cot (oneRingAng (a s) (xt t s) (xt t (nxt s)) 2) := by
    have hD_nn : 0 ≤ oneRingD hm0 a (xt t) s := by
      rw [hD_aff t s]
      exact add_nonneg (mul_nonneg (by linarith [ht.2]) (hDx_nn s)) (mul_nonneg ht.1 (hDx'_nn s))
    have hsr : 0 < 2 * √(xt t s) := mul_pos two_pos (Real.sqrt_pos.mpr (hxt_pos ht s))
    exact cotanSum_nonneg_of_add_le_pi (euclidAngle_pos (hadm_xt_prv ht s) 1)
      (euclidAngle_lt_pi (hadm_xt_prv ht s) 1) (euclidAngle_pos (hadm_xt ht s) 2)
      (euclidAngle_lt_pi (hadm_xt ht s) 2) ((add_le_pi_iff_cos_add_nonneg
        (euclidAngle_pos (hadm_xt_prv ht s) 1) (euclidAngle_lt_pi (hadm_xt_prv ht s) 1)
        (euclidAngle_pos (hadm_xt ht s) 2) (euclidAngle_lt_pi (hadm_xt ht s) 2)).mpr
        (by have := hcos_sum (hxt_pos ht) (hadm_xt ht) s; nlinarith))
  have hΘ_0 : Θ 0 = 2 * Real.pi := by
    dsimp only [Θ]; rw [show xt 0 = x by ext r; simp [xt], ← hsum]
    exact Finset.sum_congr rfl fun r _ ↦ (hend_x r).2.1
  have hΘ_1 : Θ 1 = 2 * Real.pi := by
    dsimp only [Θ]; rw [show xt 1 = x' by ext r; simp [xt], ← hsum']
    exact Finset.sum_congr rfl fun r _ ↦ (hend_x' r).2.1
  have hΘ_anti : AntitoneOn Θ (Set.Icc (0 : ℝ) 1) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc 0 1) (fun t ht ↦ (hΘ_deriv ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hΘ_deriv (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ neg_nonpos.mpr
    (Finset.sum_nonneg fun s _ ↦ mul_nonneg (mul_nonneg (one_div_nonneg.mpr (mul_pos two_pos
      (hxt_pos (interior_subset ht) s)).le) (hcot_nn (interior_subset ht) s)) (hv_nn s))
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hΘ'_half : Θ' (1 / 2) = 0 := ((hΘ_deriv hhalf).congr_of_eventuallyEq (by
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with t ht; linarith [hΘ_anti ⟨by norm_num, by norm_num⟩ ht ht.1,
        hΘ_anti ht ⟨by norm_num, by norm_num⟩ ht.2, hΘ_0, hΘ_1])).unique
    (hasDerivAt_const (1 / 2 : ℝ) (2 * Real.pi))
  have hterm_zero (s : Fin m) := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_nonneg (mul_nonneg
    (one_div_nonneg.mpr (mul_pos two_pos (hxt_pos hhalf q)).le) (hcot_nn hhalf q))
    (hv_nn q)).mp (neg_eq_zero.mp hΘ'_half) s (Finset.mem_univ s)
  have hv_zero : ∀ r : Fin m, v r = 0 := by
    by_contra! hne; obtain ⟨r₁, hr₁⟩ := hne
    obtain ⟨r₀, _, hr₀_max⟩ := Finset.univ.exists_max_image v ⟨r₁, Finset.mem_univ r₁⟩
    have hv_r0_pos : 0 < v r₀ :=
      lt_of_lt_of_le (lt_of_le_of_ne (hv_nn r₁) hr₁.symm) (hr₀_max r₁ (Finset.mem_univ r₁))
    have hstep (s : Fin m) (hvs : v s = v r₀) := oneRing_max_step hm0 ha_pos hx_pos hx'_pos
      hDx_nn hDx'_nn (hadm_xt hhalf) (hcos_sum (hxt_pos hhalf) (hadm_xt hhalf)) (hD_aff (1 / 2))
      hv_r0_pos hvs (fun q ↦ hr₀_max q (Finset.mem_univ _)) (hterm_zero s)
    have hiter : ∀ k : ℕ, v (nxt^[k] r₀) = v r₀ := fun k ↦ by
      induction k with | zero => rfl | succ k ih =>
        rw [Function.iterate_succ_apply']; exact (hstep _ ih).2
    have hD_sum_zero : ∑ r : Fin m, oneRingD hm0 a x r = 0 := Finset.sum_eq_zero fun r _ ↦
      (hstep r (by rw [show r = nxt^[r.val + m - r₀.val] r₀ from Fin.ext <| by
        rw [cycNext_iterate_val hm0 r₀, show r₀.val + (r.val + m - r₀.val) = r.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]]; exact hiter _)).1
    have hD_sum_pos := oneRing_D_sum_pos hm0 ha_pos (x := x)
    linarith [Finset.sum_pos (fun s _ ↦ ha_pos s) ⟨⟨0, hm0⟩, Finset.mem_univ _⟩]
  intro r; have heq : x' r = x r := sub_eq_zero.mp (hv_zero r); rw [hx'_eq r] at heq
  exact neg_eq_zero.mp (Real.exp_injective
    ((mul_right_cancel₀ (hx_pos r).ne' (by linarith)).trans Real.exp_zero.symm))

/-- Luo--Sun--Wu $1$-ring Euclidean maximum principle: if two PL metrics `l, l'` on a cyclic
$1$-ring around `i` satisfy spoke-Delaunay inequalities, total apex angle `2π`, and
`l' = conformalScale u l` on the $1$-ring edges, then `∀ r, u (j r) ≤ u i` forces
`∀ r, u (j r) = u i`. -/
theorem oneRing_max_principle {T : AbstractSimplicialComplex V} {i : V} {m : ℕ} (hm : 3 ≤ m)
    (j : Fin m → V) (htri : ∀ r : Fin m, IsTriangle T i (j r) (j (cycNext (by omega) r)))
    {l l' : V → V → ℝ} (hl : IsPLMetric T l) (hl' : IsPLMetric T l')
    (hdel : ∀ r : Fin m, triAngle l (j (cycPrev (by omega) r)) i (j r) +
      triAngle l (j (cycNext (by omega) r)) i (j r) ≤ Real.pi)
    (hdel' : ∀ r : Fin m, triAngle l' (j (cycPrev (by omega) r)) i (j r) +
      triAngle l' (j (cycNext (by omega) r)) i (j r) ≤ Real.pi)
    (hsum : ∑ r : Fin m, triAngle l i (j r) (j (cycNext (by omega) r)) = 2 * Real.pi)
    (hsum' : ∑ r : Fin m, triAngle l' i (j r) (j (cycNext (by omega) r)) = 2 * Real.pi)
    {u : V → ℝ} (hconf_spoke : ∀ r : Fin m, l' i (j r) = conformalScale u l i (j r))
    (hconf_link : ∀ r : Fin m, l' (j r) (j (cycNext (by omega) r)) = conformalScale u l (j r)
      (j (cycNext (by omega) r))) (hle : ∀ r : Fin m, u (j r) ≤ u i) :
    ∀ r : Fin m, u (j r) = u i := by
  let l₀ : V → V → ℝ := fun p q ↦ Real.exp (u i) * l p q
  have hl₀ : IsPLMetric T l₀ := ⟨fun p q ↦ by dsimp [l₀]; rw [hl.symm p q],
    fun p q hpq ↦ mul_pos (Real.exp_pos _) (hl.pos_of_adj hpq),
    fun p q w hpqw ↦ by dsimp [l₀]; nlinarith [hl.triangle_ineq hpqw, Real.exp_pos (u i)]⟩
  have htri_l₀ : ∀ p q w, triAngle l₀ p q w = triAngle l p q w :=
    fun p q w ↦ triAngle_const_mul (Real.exp_pos (u i)).ne' p q w
  have hconf : ∀ a b, conformalScale (fun v ↦ u v - u i) l₀ a b = conformalScale u l a b :=
    fun a b ↦ by simp only [conformalScale_apply, l₀, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  exact fun r ↦ sub_eq_zero.mp (oneRing_max_principle_zero hm j htri hl₀ hl'
    (fun s ↦ by simpa only [htri_l₀] using hdel s) hdel'
    (by simpa only [htri_l₀] using hsum) hsum' (u := fun v ↦ u v - u i) (sub_self (u i))
    (fun s ↦ by rw [hconf, hconf_spoke s]) (fun s ↦ by rw [hconf, hconf_link s])
    (fun s ↦ sub_nonpos.mpr (hle s)) r)

/-- Luo--Sun--Wu $1$-ring Euclidean minimum principle: under the hypotheses of
`oneRing_max_principle`, `∀ r, u i ≤ u (j r)` forces `∀ r, u (j r) = u i`. -/
theorem oneRing_min_principle {T : AbstractSimplicialComplex V} {i : V} {m : ℕ} (hm : 3 ≤ m)
    (j : Fin m → V) (htri : ∀ r : Fin m, IsTriangle T i (j r) (j (cycNext (by omega) r)))
    {l l' : V → V → ℝ} (hl : IsPLMetric T l) (hl' : IsPLMetric T l')
    (hdel : ∀ r : Fin m, triAngle l (j (cycPrev (by omega) r)) i (j r) +
      triAngle l (j (cycNext (by omega) r)) i (j r) ≤ Real.pi)
    (hdel' : ∀ r : Fin m, triAngle l' (j (cycPrev (by omega) r)) i (j r) +
      triAngle l' (j (cycNext (by omega) r)) i (j r) ≤ Real.pi)
    (hsum : ∑ r : Fin m, triAngle l i (j r) (j (cycNext (by omega) r)) = 2 * Real.pi)
    (hsum' : ∑ r : Fin m, triAngle l' i (j r) (j (cycNext (by omega) r)) = 2 * Real.pi)
    {u : V → ℝ} (hconf_spoke : ∀ r : Fin m, l' i (j r) = conformalScale u l i (j r))
    (hconf_link : ∀ r : Fin m, l' (j r) (j (cycNext (by omega) r)) = conformalScale u l (j r)
      (j (cycNext (by omega) r))) (hge : ∀ r : Fin m, u i ≤ u (j r)) :
    ∀ r : Fin m, u (j r) = u i := fun r ↦
  neg_inj.mp (oneRing_max_principle hm j htri hl' hl hdel' hdel hsum' hsum (u := -u)
    (fun s ↦ conformalScale_neg_eq (hconf_spoke s))
    (fun s ↦ conformalScale_neg_eq (hconf_link s)) (fun s ↦ neg_le_neg (hge s)) r)

/-- Under the hypotheses of `oneRing_max_principle`,
`(∃ r, u i ≤ u (j r)) ∧ (∃ r, u (j r) ≤ u i)`. -/
theorem oneRing_exists_ge_and_le {T : AbstractSimplicialComplex V} {i : V} {m : ℕ} (hm : 3 ≤ m)
    (j : Fin m → V) (htri : ∀ r : Fin m, IsTriangle T i (j r) (j (cycNext (by omega) r)))
    {l l' : V → V → ℝ} (hl : IsPLMetric T l) (hl' : IsPLMetric T l')
    (hdel : ∀ r : Fin m, triAngle l (j (cycPrev (by omega) r)) i (j r) +
      triAngle l (j (cycNext (by omega) r)) i (j r) ≤ Real.pi)
    (hdel' : ∀ r : Fin m, triAngle l' (j (cycPrev (by omega) r)) i (j r) +
      triAngle l' (j (cycNext (by omega) r)) i (j r) ≤ Real.pi)
    (hsum : ∑ r : Fin m, triAngle l i (j r) (j (cycNext (by omega) r)) = 2 * Real.pi)
    (hsum' : ∑ r : Fin m, triAngle l' i (j r) (j (cycNext (by omega) r)) = 2 * Real.pi)
    {u : V → ℝ} (hconf_spoke : ∀ r : Fin m, l' i (j r) = conformalScale u l i (j r))
    (hconf_link : ∀ r : Fin m, l' (j r) (j (cycNext (by omega) r)) =
      conformalScale u l (j r) (j (cycNext (by omega) r))) :
    (∃ r : Fin m, u i ≤ u (j r)) ∧ (∃ r : Fin m, u (j r) ≤ u i) := by
  have hm0 : 0 < m := by omega
  refine ⟨?_, ?_⟩
  · by_contra! hlt; exact (hlt ⟨0, hm0⟩).ne (oneRing_max_principle hm j htri hl hl' hdel hdel'
      hsum hsum' hconf_spoke hconf_link (fun r ↦ (hlt r).le) ⟨0, hm0⟩)
  · by_contra! hgt; exact (hgt ⟨0, hm0⟩).ne' (oneRing_min_principle hm j htri hl hl' hdel hdel'
      hsum hsum' hconf_spoke hconf_link (fun r ↦ (hgt r).le) ⟨0, hm0⟩)

/-- Coordinate-free `IsLinkCycle` formulation of the $1$-ring maximum principle at an interior
vertex `i` with `discreteCurvature T l i = 0 = discreteCurvature T l' i`. -/
theorem isLinkCycle_max_principle {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) {l l' : V → V → ℝ} (hl : IsPLMetric T l)
    (hl' : IsPLMetric T l') (hdel : IsDelaunay T l) (hdel' : IsDelaunay T l')
    (hcurv : discreteCurvature T l i = 0) (hcurv' : discreteCurvature T l' i = 0) {u : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b → l' a b = conformalScale u l a b)
    (hle : ∀ j : V, T.oneSkeleton.Adj i j → u j ≤ u i) :
    ∀ j : V, T.oneSkeleton.Adj i j → u j = u i := by
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, hc_adj, htri_c⟩ := exists_cyclic_enum_triangles hlink
  have hm0 : 0 < m := by omega
  have hsum : ∑ r : Fin m, triAngle l i (c r) (c (cycNext hm0 r)) = 2 * Real.pi := by
    linarith [discreteCurvature_eq_two_pi_sub_sum_cyclic hl.symm hm c hc_inj hverts hadj_cyc]
  have hsum' : ∑ r : Fin m, triAngle l' i (c r) (c (cycNext hm0 r)) = 2 * Real.pi := by
    linarith [discreteCurvature_eq_two_pi_sub_sum_cyclic hl'.symm hm c hc_inj hverts hadj_cyc]
  have htri_prv (r : Fin m) : IsTriangle T i (c r) (c (cycPrev hm0 r)) := by
    have ht := (htri_c (cycPrev hm0 r)).swap_23; rwa [cycNext_cycPrev hm0 r] at ht
  have heq_c := oneRing_max_principle hm c htri_c hl hl'
    (fun r ↦ hdel i (c r) _ _ (hc_inj.ne (cycPrev_ne_cycNext hm r)) (htri_prv r) (htri_c r))
    (fun r ↦ hdel' i (c r) _ _ (hc_inj.ne (cycPrev_ne_cycNext hm r)) (htri_prv r) (htri_c r))
    hsum hsum' (fun r ↦ hconf _ _ (hc_adj r)) (fun r ↦ hconf _ _ (htri_c r).adj_23)
    fun r ↦ hle (c r) (hc_adj r)
  intro w hw; obtain ⟨r, rfl⟩ := hverts ▸ T.mem_vertices_vertexLink_iff.mpr hw; exact heq_c r

/-- Coordinate-free `IsLinkCycle` formulation of the $1$-ring minimum principle at an interior
vertex `i` with `discreteCurvature T l i = 0 = discreteCurvature T l' i`. -/
theorem isLinkCycle_min_principle {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) {l l' : V → V → ℝ} (hl : IsPLMetric T l)
    (hl' : IsPLMetric T l') (hdel : IsDelaunay T l) (hdel' : IsDelaunay T l')
    (hcurv : discreteCurvature T l i = 0) (hcurv' : discreteCurvature T l' i = 0) {u : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b → l' a b = conformalScale u l a b)
    (hge : ∀ j : V, T.oneSkeleton.Adj i j → u i ≤ u j) :
    ∀ j : V, T.oneSkeleton.Adj i j → u j = u i := fun j hj ↦
  neg_inj.mp (isLinkCycle_max_principle hlink hl' hl hdel' hdel hcurv' hcurv (u := -u)
    (fun a b hab ↦ conformalScale_neg_eq (hconf a b hab)) (fun w hw ↦ neg_le_neg (hge w hw)) j hj)

end OneRingMaxPrinciple

/-! ### 5. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section NontrivialWitnesses
open AbstractSimplicialComplex

private lemma triAngle_unit_eq_pi_div_three {V : Type*} (i j k : V) :
    triAngle (fun _ _ : V ↦ (1 : ℝ)) i j k = Real.pi / 3 := by
  rw [triAngle_def, triCosAngle_def, show ((1 : ℝ) ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * 1 * 1) =
    Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three]; norm_num,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- Positive witness: constant unit edge lengths on `sphereTetrahedron` (`Fin 4`) form an active
PL metric that is `(π / 3)`-uniformly nondegenerate, Delaunay, and `(π / 3)`-uniformly Delaunay. -/
theorem unit_sphereTetrahedron_witnesses :
    IsPLMetric sphereTetrahedron (fun _ _ ↦ 1) ∧
      IsUniformlyNondegenerate sphereTetrahedron (fun _ _ ↦ 1) (Real.pi / 3) ∧
      IsDelaunay sphereTetrahedron (fun _ _ ↦ 1) ∧
      IsUniformlyDelaunay sphereTetrahedron (fun _ _ ↦ 1) (Real.pi / 3) := by
  have hudel : IsUniformlyDelaunay sphereTetrahedron (fun _ _ ↦ 1) (Real.pi / 3) :=
    ⟨div_pos Real.pi_pos (by norm_num), fun i j k₁ k₂ _ _ _ ↦ by
      rw [triAngle_unit_eq_pi_div_three, triAngle_unit_eq_pi_div_three]; linarith⟩
  exact ⟨⟨fun _ _ ↦ rfl, fun _ _ _ ↦ zero_lt_one, fun _ _ _ _ ↦ by norm_num⟩,
    ⟨div_pos Real.pi_pos (by norm_num), fun i j k _ ↦ by rw [triAngle_unit_eq_pi_div_three]⟩,
    hudel.isDelaunay, hudel⟩

/-- Positive and negative witnesses for `IsDiscretelyConformal` on `diskSingleTriangle`
(`Fin 3`). -/
theorem isDiscretelyConformal_witnesses :
    IsDiscretelyConformal diskSingleTriangle (fun _ _ ↦ 1) (fun _ _ ↦ Real.exp 1) ∧
      ¬ IsDiscretelyConformal diskSingleTriangle (fun _ _ ↦ 1) (fun _ _ ↦ 0) := by
  refine ⟨⟨fun _ ↦ 1, fun _ _ _ ↦ by rw [conformalScale_apply]; norm_num⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  have hadj : diskSingleTriangle.oneSkeleton.Adj 0 1 := by
    rw [AbstractSimplicialComplex.oneSkeleton_adj]
    change 0 ≠ 1 ∧ ({0, 1} : Finset (Fin 3)) ∈ diskSingleTriangle.faces
    rw [diskSingleTriangle_def]; exact ⟨by decide, by decide⟩
  have heq := hu 0 1 hadj; rw [conformalScale_apply, mul_one] at heq; exact (Real.exp_pos _).ne heq

/-- Negative witnesses on `[Nontrivial]` surfaces: zero lengths fail `IsPLMetric`, `π` fails
`IsUniformlyNondegenerate` on the unit tetrahedron, and stretching edge `{0, 1}` of
`sphereTetrahedron` to `19 / 10` preserves `IsPLMetric` while violating `IsDelaunay` and
`IsUniformlyDelaunay`. -/
theorem negative_vertexScaling_witnesses :
    ¬ IsPLMetric sphereTetrahedron (fun _ _ ↦ 0) ∧
      ¬ IsUniformlyNondegenerate sphereTetrahedron (fun _ _ ↦ 1) Real.pi ∧
      (let l : Fin 4 → Fin 4 → ℝ := fun a b ↦
        if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 19 / 10 else 1
      IsPLMetric sphereTetrahedron l ∧ ¬ IsDelaunay sphereTetrahedron l ∧
        ¬ IsUniformlyDelaunay sphereTetrahedron l (Real.pi / 3)) := by
  have hadj01 : sphereTetrahedron.oneSkeleton.Adj 0 1 := by
    rw [AbstractSimplicialComplex.oneSkeleton_adj, sphereTetrahedron_def,
      mem_standardSuccSimplexBoundary_iff]; exact ⟨by decide, by decide⟩
  have htri012 : IsTriangle sphereTetrahedron 0 1 2 := by
    rw [isTriangle_iff, sphereTetrahedron_def, mem_standardSuccSimplexBoundary_iff]; decide
  have htri013 : IsTriangle sphereTetrahedron 0 1 3 := by
    rw [isTriangle_iff, sphereTetrahedron_def, mem_standardSuccSimplexBoundary_iff]; decide
  refine ⟨fun h ↦ (h.pos_of_adj hadj01).false, fun h ↦ ?_, ?_⟩
  · have hle := h.2 0 1 2 htri012; rw [triAngle_unit_eq_pi_div_three] at hle; linarith [Real.pi_pos]
  let l : Fin 4 → Fin 4 → ℝ := fun a b ↦ if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 19 / 10 else 1
  have hl : IsPLMetric sphereTetrahedron l := ⟨fun i j ↦ by simp only [l]; split_ifs <;> tauto,
    fun i j _ ↦ by simp only [l]; split_ifs <;> norm_num,
    fun i j k _ ↦ by simp only [l]; split_ifs <;> norm_num⟩
  have hgt (v : Fin 4) (hv : v = 2 ∨ v = 3) : Real.pi / 2 < triAngle l v 0 1 := by
    have hne0 : v ≠ 0 := by rcases hv with rfl | rfl <;> decide
    have hne1 : v ≠ 1 := by rcases hv with rfl | rfl <;> decide
    rw [triAngle_def, ← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      (by linarith [Real.pi_pos])]
    exact Real.strictAntiOn_arccos (by rw [triCosAngle_def]; simp only [l, hne0, hne1, false_and,
      or_self, ↓reduceIte, true_and, true_or]; constructor <;> norm_num)
      ⟨by norm_num [Real.cos_pi_div_two], by norm_num [Real.cos_pi_div_two]⟩
      (by rw [Real.cos_pi_div_two, triCosAngle_def]; simp only [l, hne0, hne1, false_and, or_self,
        ↓reduceIte, true_and, true_or]; norm_num)
  have hndel : ¬ IsDelaunay sphereTetrahedron l := fun h ↦ by
    have h1 := h 0 1 2 3 (by decide) htri012 htri013
    linarith [hgt 2 (Or.inl rfl), hgt 3 (Or.inr rfl)]
  exact ⟨hl, hndel, fun hu ↦ hndel hu.isDelaunay⟩

end NontrivialWitnesses

end DiscreteConformal
