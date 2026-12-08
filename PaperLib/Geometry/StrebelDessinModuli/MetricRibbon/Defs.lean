module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Duality
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
public import PaperLib.Combinatorics.RibbonGraph.DegreeFormula
public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic

/-!
# Metric Ribbon Graphs: Degrees, Trivalence, and Linear Perimeter Operators

Core definitions and linear-algebraic conservation laws for metric uncolored ribbon graphs on
`PaperLib.RibbonGraph`:

1. **Vertex and face degree identities and trivalence**: Poincaré duality and Tutte subdivision
   degree identities, decidable predicates `HasMinVertexDegreeThree` and `IsTrivalent`, and `Iso`
   invariance.
2. **Metric operators, double-length conservation, and Poincaré duality**: `dartWeight`,
   `totalLength`, `vertexPerimeterLinearMap`, `facePerimeterLinearMap`, the transpose
   `faceEdgeIncidenceLinearMap` (`sum_facePerimeterLinearMap_mul`), double-length conservation
   (`sum_dartWeight`, `sum_vertexPerimeterLinearMap`, `sum_facePerimeterLinearMap`), strictly
   positive metrics (`IsMetric`, `metricCone`), positivity of face/vertex perimeters and total
   length, and Poincaré duality identities on `M.dual`.

## Main declarations

* `PaperLib.RibbonGraph.HasMinVertexDegreeThree`, `PaperLib.RibbonGraph.IsTrivalent`:
  minimum-degree-three and trivalent predicates on uncolored ribbon graphs.
* `PaperLib.RibbonGraph.dartWeight`, `PaperLib.RibbonGraph.totalLength`,
  `PaperLib.RibbonGraph.vertexPerimeterLinearMap`, `PaperLib.RibbonGraph.facePerimeterLinearMap`,
  `PaperLib.RibbonGraph.faceEdgeIncidenceLinearMap`: edge-weight operators and their transpose.
* `PaperLib.RibbonGraph.IsMetric`, `PaperLib.RibbonGraph.metricCone`: strictly positive edge metrics
  and the open metric orthant.
-/

public section

universe u

namespace PaperLib.RibbonGraph
open TauCeti

/-! ### Vertex and face degree helpers and trivalence on uncolored ribbon graphs -/

section Degrees

variable (M : RibbonGraph.{u})

/-- Vertex degrees on the Poincaré dual `M.dual` coincide with face degrees on `M`. -/
@[simp, grind =]
theorem vertexDegree_dual (f : M.Face) : M.dual.vertexDegree f = M.faceDegree f := (rfl)

/-- Face degrees on the Poincaré dual `M.dual` transport along `dualFaceEquivVertex` to vertex
degrees on `M`. -/
theorem faceDegree_dual (f : M.dual.Face) :
    M.dual.faceDegree f = M.vertexDegree (M.dualFaceEquivVertex f) :=
  M.dual_faceDegree f

/-- Black vertex degrees on Tutte's clean bipartite subdivision `M.toBipartite` coincide with
vertex degrees on `M`. -/
@[simp, grind =]
theorem blackDegree_toBipartite (v : M.Vertex) :
    M.toBipartite.blackDegree v = M.vertexDegree v := by
  let v' : M.toBipartite.B := v
  change M.toBipartite.blackDegree v' = M.vertexDegree v
  rw [M.toBipartite.blackDegree_def, M.vertexDegree_def, ← Fintype.card_subtype]
  rfl

/-- Face degrees on Tutte's clean bipartite subdivision `M.toBipartite` coincide with face degrees
on `M`. -/
@[simp, grind =]
theorem faceDegree_toBipartite (f : M.Face) :
    M.toBipartite.faceDegree f = M.faceDegree f := by
  let f' : M.toBipartite.Face := f
  change M.toBipartite.faceDegree f' = M.faceDegree f
  rw [M.toBipartite.faceDegree_def, M.faceDegree_def, ← Fintype.card_subtype]
  exact Fintype.card_congr <| (Equiv.refl M.D : M.toBipartite.E ≃ M.D).subtypeEquiv fun d ↦
    Iff.of_eq (congrArg (fun x : M.Face ↦ x = f) (M.toBipartite.faceOf_def d))

/-- An uncolored ribbon graph has minimum vertex degree at least `3` when every vertex has valency
at least `3`. -/
def HasMinVertexDegreeThree : Prop :=
  ∀ v : M.Vertex, 3 ≤ M.vertexDegree v

/-- Characterization of `RibbonGraph.HasMinVertexDegreeThree`. -/
@[simp, grind =]
theorem hasMinVertexDegreeThree_iff :
    M.HasMinVertexDegreeThree ↔ ∀ v : M.Vertex, 3 ≤ M.vertexDegree v := Iff.rfl

/-- Computable decidability of `RibbonGraph.HasMinVertexDegreeThree`. -/
instance instDecidableHasMinVertexDegreeThree : Decidable M.HasMinVertexDegreeThree :=
  inferInstanceAs (Decidable (∀ v : M.Vertex, 3 ≤ M.vertexDegree v))

/-- An uncolored ribbon graph is **trivalent** (or cubic) when every vertex has valency `3`. -/
def IsTrivalent : Prop :=
  ∀ v : M.Vertex, M.vertexDegree v = 3

/-- Characterization of `RibbonGraph.IsTrivalent`. -/
@[simp, grind =]
theorem isTrivalent_iff : M.IsTrivalent ↔ ∀ v : M.Vertex, M.vertexDegree v = 3 := Iff.rfl

/-- Computable decidability of `RibbonGraph.IsTrivalent`. -/
instance instDecidableIsTrivalent : Decidable M.IsTrivalent :=
  inferInstanceAs (Decidable (∀ v : M.Vertex, M.vertexDegree v = 3))

/-- Every trivalent ribbon graph has minimum vertex degree at least `3`. -/
theorem IsTrivalent.hasMinVertexDegreeThree {M : RibbonGraph.{u}} (hM : M.IsTrivalent) :
    M.HasMinVertexDegreeThree :=
  fun v ↦ (hM v).ge

end Degrees

namespace Iso

variable {M N : RibbonGraph.{u}}

/-- Minimum vertex degree at least `3` is invariant under ribbon-graph isomorphism. -/
theorem hasMinVertexDegreeThree_iff (φ : M.Iso N) :
    M.HasMinVertexDegreeThree ↔ N.HasMinVertexDegreeThree := by
  rw [M.hasMinVertexDegreeThree_iff, N.hasMinVertexDegreeThree_iff]
  exact ⟨fun h v ↦ by rw [← φ.vertexEquiv.apply_symm_apply v, φ.vertexDegree_eq]; exact h _,
    fun h v ↦ by rw [← φ.vertexDegree_eq]; exact h _⟩

/-- Trivalence is invariant under ribbon-graph isomorphism. -/
theorem isTrivalent_iff (φ : M.Iso N) : M.IsTrivalent ↔ N.IsTrivalent := by
  rw [M.isTrivalent_iff, N.isTrivalent_iff]
  exact ⟨fun h v ↦ by rw [← φ.vertexEquiv.apply_symm_apply v, φ.vertexDegree_eq]; exact h _,
    fun h v ↦ by rw [← φ.vertexDegree_eq]; exact h _⟩

end Iso

/-! ### Metric ribbon graphs, linear perimeter/incidence operators, and double-length laws -/

section MetricOperators

variable (M : RibbonGraph.{u})

/-- The `edgeRev`-invariant dart weight induced by an edge weight `w : M.Edge → ℝ`. -/
def dartWeight (w : M.Edge → ℝ) (d : M.D) : ℝ := w (M.edgeOf d)

/-- Definitional characterization of `RibbonGraph.dartWeight`. -/
theorem dartWeight_def (w : M.Edge → ℝ) (d : M.D) : M.dartWeight w d = w (M.edgeOf d) := (rfl)

/-- Reversing a dart preserves its induced dart weight. -/
@[simp, grind =]
theorem dartWeight_edgeRev (w : M.Edge → ℝ) (d : M.D) :
    M.dartWeight w (M.edgeRev d) = M.dartWeight w d := by
  rw [dartWeight_def, dartWeight_def, M.edgeOf_edgeRev]

/-- The total edge weight `∑ e : M.Edge, w e` of `w : M.Edge → ℝ` on `M`. -/
def totalLength (w : M.Edge → ℝ) : ℝ := ∑ e : M.Edge, w e

/-- Definitional characterization of `RibbonGraph.totalLength`. -/
theorem totalLength_def (w : M.Edge → ℝ) : M.totalLength w = ∑ e : M.Edge, w e := (rfl)

/-- The total length of the zero edge-weight assignment is `0`. -/
@[simp, grind =]
theorem totalLength_zero : M.totalLength 0 = 0 := by simp [totalLength_def]

/-- Total edge length is additive in the edge-weight function. -/
@[simp, grind =]
theorem totalLength_add (w₁ w₂ : M.Edge → ℝ) :
    M.totalLength (w₁ + w₂) = M.totalLength w₁ + M.totalLength w₂ := by
  simp [totalLength_def, Finset.sum_add_distrib]

/-- Total edge length is homogeneous under real scalar multiplication. -/
@[simp, grind =]
theorem totalLength_smul (c : ℝ) (w : M.Edge → ℝ) :
    M.totalLength (c • w) = c * M.totalLength w := by
  simp [totalLength_def, Finset.mul_sum]

/-- The `ℝ`-linear vertex incident-weight (perimeter) operator sending `w : M.Edge → ℝ` to the
function `v ↦ ∑ d with M.vertexOf d = v, w (M.edgeOf d)`. -/
def vertexPerimeterLinearMap : (M.Edge → ℝ) →ₗ[ℝ] (M.Vertex → ℝ) where
  toFun w v := ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = v), M.dartWeight w d
  map_add' w₁ w₂ := by ext v; simp [dartWeight_def, Finset.sum_add_distrib]
  map_smul' c w := by ext v; simp [dartWeight_def, Finset.mul_sum]

/-- Evaluation of `RibbonGraph.vertexPerimeterLinearMap` at an edge weight `w` and vertex `v`. -/
@[simp, grind =]
theorem vertexPerimeterLinearMap_apply (w : M.Edge → ℝ) (v : M.Vertex) :
    M.vertexPerimeterLinearMap w v =
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = v), M.dartWeight w d := (rfl)

/-- The `ℝ`-linear face perimeter operator `Π_M` sending `w : M.Edge → ℝ` to the function
`f ↦ ∑ d with M.faceOf d = f, w (M.edgeOf d)`. -/
def facePerimeterLinearMap : (M.Edge → ℝ) →ₗ[ℝ] (M.Face → ℝ) where
  toFun w f := ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f), M.dartWeight w d
  map_add' w₁ w₂ := by ext f; simp [dartWeight_def, Finset.sum_add_distrib]
  map_smul' c w := by ext f; simp [dartWeight_def, Finset.mul_sum]

/-- Evaluation of `RibbonGraph.facePerimeterLinearMap` at an edge weight `w` and face `f`. -/
@[simp, grind =]
theorem facePerimeterLinearMap_apply (w : M.Edge → ℝ) (f : M.Face) :
    M.facePerimeterLinearMap w f =
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f), M.dartWeight w d := (rfl)

/-- The `ℝ`-linear face-edge incidence operator `Π_Mᵀ : (M.Face → ℝ) →ₗ[ℝ] (M.Edge → ℝ)`,
summing a face potential `u` over the two darts constituting each unoriented edge. -/
def faceEdgeIncidenceLinearMap : (M.Face → ℝ) →ₗ[ℝ] (M.Edge → ℝ) where
  toFun u e := ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.edgeOf d = e), u (M.faceOf d)
  map_add' u₁ u₂ := by ext e; simp [Finset.sum_add_distrib]
  map_smul' c u := by ext e; simp [Finset.mul_sum]

/-- Evaluation of `RibbonGraph.faceEdgeIncidenceLinearMap` at a face potential `u` and edge `e`. -/
@[simp, grind =]
theorem faceEdgeIncidenceLinearMap_apply (u : M.Face → ℝ) (e : M.Edge) :
    M.faceEdgeIncidenceLinearMap u e =
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.edgeOf d = e), u (M.faceOf d) := (rfl)

private theorem filter_edgeOf_eq_pair (d : M.D) :
    Finset.univ.filter (fun x : M.D ↦ M.edgeOf x = M.edgeOf d) = {d, M.edgeRev d} := by
  ext x
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, M.edgeOf_eq_edgeOf_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ x, h⟩⟩

/-- On the edge `M.edgeOf d` of a dart `d`, the transpose incidence operator `Π_Mᵀ` sums the face
values on the two sides `M.faceOf d` and `M.faceOf (M.edgeRev d)` of the edge. -/
@[grind =]
theorem faceEdgeIncidenceLinearMap_edgeOf (u : M.Face → ℝ) (d : M.D) :
    M.faceEdgeIncidenceLinearMap u (M.edgeOf d) =
      u (M.faceOf d) + u (M.faceOf (M.edgeRev d)) := by
  rw [faceEdgeIncidenceLinearMap_apply, M.filter_edgeOf_eq_pair d,
    Finset.sum_pair (M.edgeRev_ne d).symm]

/-- Exact pairing transpose identity between `facePerimeterLinearMap` and
`faceEdgeIncidenceLinearMap` with respect to the standard coordinate dot products on `M.Face → ℝ`
and `M.Edge → ℝ`. -/
theorem sum_facePerimeterLinearMap_mul (w : M.Edge → ℝ) (u : M.Face → ℝ) :
    ∑ f : M.Face, M.facePerimeterLinearMap w f * u f =
      ∑ e : M.Edge, w e * M.faceEdgeIncidenceLinearMap u e := by
  have hL : ∑ f : M.Face, M.facePerimeterLinearMap w f * u f =
      ∑ d : M.D, M.dartWeight w d * u (M.faceOf d) := by
    calc
      ∑ f : M.Face, M.facePerimeterLinearMap w f * u f
        = ∑ f : M.Face, ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f),
            M.dartWeight w d * u (M.faceOf d) :=
          Finset.sum_congr rfl fun f _ ↦ by
            rw [facePerimeterLinearMap_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
      _ = ∑ d : M.D, M.dartWeight w d * u (M.faceOf d) := by
            simpa using Finset.sum_fiberwise_of_maps_to (g := M.faceOf)
              (fun d _ ↦ Finset.mem_univ (M.faceOf d)) (fun d ↦ M.dartWeight w d * u (M.faceOf d))
  have hR : ∑ e : M.Edge, w e * M.faceEdgeIncidenceLinearMap u e =
      ∑ d : M.D, M.dartWeight w d * u (M.faceOf d) := by
    calc
      ∑ e : M.Edge, w e * M.faceEdgeIncidenceLinearMap u e
        = ∑ e : M.Edge, ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.edgeOf d = e),
            M.dartWeight w d * u (M.faceOf d) :=
          Finset.sum_congr rfl fun e _ ↦ by
            rw [faceEdgeIncidenceLinearMap_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d hd ↦ by
              rw [dartWeight_def, (Finset.mem_filter.mp hd).2]
      _ = ∑ d : M.D, M.dartWeight w d * u (M.faceOf d) := by
            simpa using Finset.sum_fiberwise_of_maps_to (g := M.edgeOf)
              (fun d _ ↦ Finset.mem_univ (M.edgeOf d)) (fun d ↦ M.dartWeight w d * u (M.faceOf d))
  rw [hL, hR]

/-- Summing induced dart weights over all darts yields twice the total edge weight. -/
theorem sum_dartWeight (w : M.Edge → ℝ) :
    ∑ d : M.D, M.dartWeight w d = 2 * M.totalLength w := by
  have hpart : ∑ d : M.D, M.dartWeight w d =
      ∑ e : M.Edge, ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.edgeOf d = e), M.dartWeight w d := by
    symm
    simpa using Finset.sum_fiberwise_of_maps_to (g := M.edgeOf)
      (fun d _ ↦ Finset.mem_univ (M.edgeOf d)) (M.dartWeight w)
  rw [hpart, totalLength_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
  rw [M.filter_edgeOf_eq_pair d, Finset.sum_pair (M.edgeRev_ne d).symm,
    M.dartWeight_edgeRev, dartWeight_def, two_mul]

/-- Double-length conservation for vertex incident weights: summing `vertexPerimeterLinearMap w`
over all vertices yields `2 * M.totalLength w`. -/
theorem sum_vertexPerimeterLinearMap (w : M.Edge → ℝ) :
    ∑ v : M.Vertex, M.vertexPerimeterLinearMap w v = 2 * M.totalLength w := by
  have hfib : ∑ v : M.Vertex, M.vertexPerimeterLinearMap w v = ∑ d : M.D, M.dartWeight w d := by
    simpa only [vertexPerimeterLinearMap_apply] using
      Finset.sum_fiberwise_of_maps_to (g := M.vertexOf)
        (fun d _ ↦ Finset.mem_univ (M.vertexOf d)) (M.dartWeight w)
  exact hfib.trans (M.sum_dartWeight w)

/-- Double-length conservation for face perimeters: summing `facePerimeterLinearMap w` over all
faces yields `2 * M.totalLength w`. -/
theorem sum_facePerimeterLinearMap (w : M.Edge → ℝ) :
    ∑ f : M.Face, M.facePerimeterLinearMap w f = 2 * M.totalLength w := by
  have hfib : ∑ f : M.Face, M.facePerimeterLinearMap w f = ∑ d : M.D, M.dartWeight w d := by
    simpa only [facePerimeterLinearMap_apply] using
      Finset.sum_fiberwise_of_maps_to (g := M.faceOf)
        (fun d _ ↦ Finset.mem_univ (M.faceOf d)) (M.dartWeight w)
  exact hfib.trans (M.sum_dartWeight w)

/-- At the constant-`1` edge weight, `vertexPerimeterLinearMap` evaluates to `vertexDegree`. -/
theorem vertexPerimeterLinearMap_const_one (v : M.Vertex) :
    M.vertexPerimeterLinearMap (fun _ ↦ (1 : ℝ)) v = M.vertexDegree v := by
  rw [vertexPerimeterLinearMap_apply, vertexDegree_def]
  simp [dartWeight_def]

/-- At the constant-`1` edge weight, `facePerimeterLinearMap` evaluates to `faceDegree`. -/
theorem facePerimeterLinearMap_const_one (f : M.Face) :
    M.facePerimeterLinearMap (fun _ ↦ (1 : ℝ)) f = M.faceDegree f := by
  rw [facePerimeterLinearMap_apply, faceDegree_def]
  simp [dartWeight_def]

/-- A metric on an uncolored ribbon graph `M` is a strictly positive edge-length assignment
`ℓ : M.Edge → ℝ`. -/
def IsMetric (ℓ : M.Edge → ℝ) : Prop := ∀ e : M.Edge, 0 < ℓ e

/-- Characterization of `RibbonGraph.IsMetric`. -/
@[simp, grind =]
theorem isMetric_iff (ℓ : M.Edge → ℝ) : M.IsMetric ℓ ↔ ∀ e : M.Edge, 0 < ℓ e := Iff.rfl

/-- The open metric cone `𝒞₊(M) = {ℓ : M.Edge → ℝ | M.IsMetric ℓ}` of strictly positive edge
metrics on `M`. -/
def metricCone : Set (M.Edge → ℝ) := {ℓ | M.IsMetric ℓ}

/-- Definitional characterization of `RibbonGraph.metricCone`. -/
theorem metricCone_def : M.metricCone = {ℓ | M.IsMetric ℓ} := (rfl)

/-- Membership characterization for `RibbonGraph.metricCone`. -/
@[simp, grind =]
theorem mem_metricCone_iff (ℓ : M.Edge → ℝ) : ℓ ∈ M.metricCone ↔ M.IsMetric ℓ := Iff.rfl

/-- Under a strictly positive metric `ℓ`, every dart has strictly positive length. -/
theorem IsMetric.dartWeight_pos {M : RibbonGraph.{u}} {ℓ : M.Edge → ℝ} (hℓ : M.IsMetric ℓ)
    (d : M.D) : 0 < M.dartWeight ℓ d := hℓ (M.edgeOf d)

/-- Under a strictly positive metric `ℓ`, every face has strictly positive perimeter. -/
theorem IsMetric.facePerimeter_pos {M : RibbonGraph.{u}} {ℓ : M.Edge → ℝ} (hℓ : M.IsMetric ℓ)
    (f : M.Face) : 0 < M.facePerimeterLinearMap ℓ f := by
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  rw [facePerimeterLinearMap_apply]
  exact Finset.sum_pos (fun x _ ↦ hℓ.dartWeight_pos x)
    ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩⟩

/-- Under a strictly positive metric `ℓ`, every vertex has strictly positive incident weight. -/
theorem IsMetric.vertexPerimeter_pos {M : RibbonGraph.{u}} {ℓ : M.Edge → ℝ} (hℓ : M.IsMetric ℓ)
    (v : M.Vertex) : 0 < M.vertexPerimeterLinearMap ℓ v := by
  obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
  rw [vertexPerimeterLinearMap_apply]
  exact Finset.sum_pos (fun x _ ↦ hℓ.dartWeight_pos x)
    ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩⟩

/-- Every metric on `M` has nonnegative total length (including on the empty ribbon graph). -/
theorem IsMetric.totalLength_nonneg {M : RibbonGraph.{u}} {ℓ : M.Edge → ℝ} (hℓ : M.IsMetric ℓ) :
    0 ≤ M.totalLength ℓ :=
  Finset.sum_nonneg fun e _ ↦ (hℓ e).le

/-- Under a metric `ℓ`, the total length `M.totalLength ℓ` is strictly positive if and only if the
dart type `M.D` is nonempty. -/
theorem IsMetric.totalLength_pos_iff_nonempty {M : RibbonGraph.{u}} {ℓ : M.Edge → ℝ}
    (hℓ : M.IsMetric ℓ) : 0 < M.totalLength ℓ ↔ Nonempty M.D := by
  refine ⟨fun hpos ↦ ?_, fun ⟨d⟩ ↦ ?_⟩
  · by_contra hE
    rw [not_nonempty_iff] at hE
    have hD0 : Fintype.card M.D = 0 := Fintype.card_eq_zero
    have hE0 : Fintype.card M.Edge = 0 := by
      have h2 := M.two_mul_edgeCount
      rw [M.edgeCount_def, hD0] at h2
      omega
    have hempty : IsEmpty M.Edge := Fintype.card_eq_zero_iff.mp hE0
    rw [totalLength_def, Finset.univ_eq_empty, Finset.sum_empty] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  · rw [totalLength_def]
    exact Finset.sum_pos (fun e _ ↦ hℓ e) ⟨M.edgeOf d, Finset.mem_univ _⟩

/-! ### Poincaré duality identities for vertex and face perimeters -/

/-- Under orientation-preserving Poincaré duality `M.dual` (which shares `D` and `edgeRev` with `M`
and has `M.dual.Vertex = M.Face`), the vertex perimeter operator on `M.dual` equals the face
perimeter operator on `M`. -/
@[simp, grind =]
theorem vertexPerimeterLinearMap_dual :
    M.dual.vertexPerimeterLinearMap = M.facePerimeterLinearMap := (rfl)

/-- Under orientation-preserving Poincaré duality `M.dual`, the dual face perimeter of `f` equals
the vertex incident weight on `M` at `M.dualFaceEquivVertex f`. -/
@[simp, grind =]
theorem facePerimeterLinearMap_dual (w : M.Edge → ℝ) (f : M.dual.Face) :
    M.dual.facePerimeterLinearMap w f =
      M.vertexPerimeterLinearMap w (M.dualFaceEquivVertex f) := by
  let w' : M.dual.Edge → ℝ := w
  change M.dual.facePerimeterLinearMap w' f =
    M.vertexPerimeterLinearMap w (M.dualFaceEquivVertex f)
  rw [M.dual.facePerimeterLinearMap_apply, M.vertexPerimeterLinearMap_apply]
  refine Finset.sum_equiv (M.edgeRev : M.dual.D ≃ M.D) (fun d ↦ ?_) (fun d _ ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    change M.dual.faceOf d = f ↔ M.vertexOf (M.edgeRev d) = M.dualFaceEquivVertex f
    rw [← M.dualFaceEquivVertex_faceOf d, M.dualFaceEquivVertex.injective.eq_iff]
  · let d' : M.D := d
    change w (M.edgeOf d') = w (M.edgeOf (M.edgeRev d'))
    rw [M.edgeOf_edgeRev]

end MetricOperators

end PaperLib.RibbonGraph
