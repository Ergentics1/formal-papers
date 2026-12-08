module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import PaperLib.NumericalAnalysis.HybridHighOrder.MeshGeometry
public import TauCeti.Analysis.PDE.Spectrum.Interval
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Polytopal Meshes, HHO Polynomial Spaces, and Broken Sobolev Spaces

Reusable Layer 3 foundations for Hybrid High-Order (HHO) methods on Euclidean polytopal meshes:

* **Geometric polytopal meshes**: `HybridHighOrder.PolytopalMesh` carrying an ambient dimension
  `ambientDim ≥ 1`, pairwise disjoint nonempty bounded open convex polyhedral cells
  `cellDomain K ⊂ ℝ^d` (`TauCeti.openPolyhedron`), nonempty bounded faces
  `faceDomain F ⊆ frontier (cellDomain K)`, metric diameters
  `cellDiam K = Metric.diam (cellDomain K)` (and `faceDiam F = Metric.diam (faceDomain F)` in
  dimension `d ≥ 2`), interior/boundary face partitions, global mesh size `meshSize`, shape
  regularity `IsShapeRegular` (both inscribed-ball chunkiness `B(x, ρ h_K / 2) ⊆ K` and
  face-to-cell diameter bounds `ρ h_K ≤ h_F ≤ h_K`), cell adjacency `faceCells`, and geometric
  conforming partitions `IsConformingPartition` (adjacency counts plus exact frontier coverage
  `frontier K = ⋃ F ∈ cellFaces K, F`).
* **Canonical realizations & witnesses**: 1D `uniformIntervalMesh` (directly realized by
  `uniformIntervalCellDomain` and `uniformIntervalFacePoint`), 2D `cartesianSquareMesh` (directly
  realized by `cartesianSquareCellDomain` and `cartesianSquareFaceDomain`), anisotropic stretched
  `4 × 1` rectangle mesh `anisotropicRectMesh`, thin-rhombus separation witness `thinRhombusMesh`
  (satisfying `(1 / 2) h_K ≤ h_F ≤ h_K` while failing inscribed-ball shape regularity as `ε → 0`),
  and nonconforming witness `nonconformingEmptyFaceMesh`.
* **HHO polynomial spaces & degrees**: `polySpace d k` via `MvPolynomial.restrictTotalDegree`,
  dimension `(d + k).choose k` via `MvPolynomial.finrank_restrictTotalDegree`,
  `FiniteDimensional`, monotonicity, `d = 0, 1, 2, 3` formulas, and `IsAdmissibleHHODegree`.
* **Broken `ℓ^2` aggregation and broken Sobolev spaces**: `brokenNormSq` and `brokenNorm` for
  `ℓ^2`-aggregating cellwise quantities (`brokenNorm_le_of_pointwise`,
  `brokenNorm_le_mul_meshSize_rpow`), together with the genuine broken Sobolev space
  `BrokenW12 M := ∀ K, TauCeti.W1p volume (M.cellDomain K) 2`, broken `L^2`, `H^1`, and `W^{1,2}`
  norms/seminorms (`brokenL2Norm`, `brokenH1Seminorm`, `brokenW12Norm`), Pythagorean identity, and
  isometric restriction from `H^1(Ω)` (`restrictToBrokenW12`).

## Main declarations

* `HybridHighOrder.PolytopalMesh`, `HybridHighOrder.PolytopalMesh.isInteriorFace`,
  `HybridHighOrder.PolytopalMesh.boundaryFaces`, `HybridHighOrder.PolytopalMesh.meshSize`,
  `HybridHighOrder.PolytopalMesh.IsShapeRegular`, `HybridHighOrder.PolytopalMesh.faceCells`,
  `HybridHighOrder.PolytopalMesh.IsConformingPartition`.
* `HybridHighOrder.uniformIntervalMesh`, `HybridHighOrder.cartesianSquareMesh`,
  `HybridHighOrder.anisotropicRectMesh`, `HybridHighOrder.thinRhombusMesh`,
  `HybridHighOrder.nonconformingEmptyFaceMesh`.
* `HybridHighOrder.polySpace`, `HybridHighOrder.finrank_polySpace`,
  `HybridHighOrder.finiteDimensional_polySpace`, `HybridHighOrder.polySpace_mono`,
  `HybridHighOrder.IsAdmissibleHHODegree`.
* `HybridHighOrder.brokenNormSq`, `HybridHighOrder.brokenNorm`,
  `HybridHighOrder.brokenNorm_le_of_pointwise`,
  `HybridHighOrder.brokenNorm_le_mul_meshSize_rpow`,
  `HybridHighOrder.BrokenW12`, `HybridHighOrder.brokenL2Norm`,
  `HybridHighOrder.brokenH1Seminorm`, `HybridHighOrder.brokenW12Norm`,
  `HybridHighOrder.restrictToBrokenW12`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module TopologicalSpace
open scoped RealInnerProductSpace

namespace HybridHighOrder

/-! ### 1. Polytopal Mesh Geometry and Combinatorics -/

/-- A geometric finite polytopal mesh on cell and face index types `Cell` and `Face` in
`ℝ^{ambientDim}` (`ambientDim ≥ 1`), carrying pairwise disjoint nonempty bounded open convex
polyhedral cell domains, nonempty bounded face subsets of cell frontiers, cell-to-face incidence,
interior face classification, and metric cell/face diameters. -/
structure PolytopalMesh (Cell Face : Type*) where
  /-- Ambient Euclidean dimension `d ≥ 1` of the mesh. -/
  ambientDim : ℕ
  /-- The ambient Euclidean dimension is at least `1`. -/
  ambientDim_pos : 1 ≤ ambientDim
  /-- The open bounded convex polyhedral cell domain `K ⊂ ℝ^d` for each cell index. -/
  cellDomain : Cell → Opens (EuclideanSpace ℝ (Fin ambientDim))
  /-- The nonempty bounded geometric face subset `F ⊂ ℝ^d` for each face index. -/
  faceDomain : Face → Set (EuclideanSpace ℝ (Fin ambientDim))
  /-- Every cell domain is nonempty. -/
  cellDomain_nonempty :
    ∀ K, (cellDomain K : Set (EuclideanSpace ℝ (Fin ambientDim))).Nonempty
  /-- Every cell domain is bounded. -/
  cellDomain_isBounded :
    ∀ K, Bornology.IsBounded (cellDomain K : Set (EuclideanSpace ℝ (Fin ambientDim)))
  /-- Distinct cell domains are pairwise disjoint. -/
  cellDomain_disjoint : Pairwise fun K₁ K₂ ↦
    Disjoint (cellDomain K₁ : Set (EuclideanSpace ℝ (Fin ambientDim)))
      (cellDomain K₂ : Set (EuclideanSpace ℝ (Fin ambientDim)))
  /-- Every cell domain is a convex open polyhedron cut out by finitely many strict half-spaces. -/
  cellDomain_isPolyhedron : ∀ K, ∃ (n : ℕ)
    (ν : Fin n → EuclideanSpace ℝ (Fin ambientDim)) (c : Fin n → ℝ),
    (cellDomain K : Set (EuclideanSpace ℝ (Fin ambientDim))) = TauCeti.openPolyhedron ν c
  /-- Every face domain is nonempty. -/
  faceDomain_nonempty : ∀ F, (faceDomain F).Nonempty
  /-- Every face domain is bounded. -/
  faceDomain_isBounded : ∀ F, Bornology.IsBounded (faceDomain F)
  /-- The finite subset of interior mesh faces (interfaces). -/
  interiorFaces : Finset Face
  /-- The finite set of faces bounding each mesh cell `K`. -/
  cellFaces : Cell → Finset Face
  /-- Every face incident to a cell lies in the topological frontier of that cell. -/
  faceDomain_subset_frontier : ∀ K, ∀ F ∈ cellFaces K,
    faceDomain F ⊆ frontier (cellDomain K : Set (EuclideanSpace ℝ (Fin ambientDim)))
  /-- Positive Euclidean diameter `h_K` of each cell `K`. -/
  cellDiam : Cell → ℝ
  /-- Positive Euclidean diameter (or 1D local mesh scale) `h_F` of each face `F`. -/
  faceDiam : Face → ℝ
  /-- Every cell diameter equals `Metric.diam (cellDomain K)`. -/
  cellDiam_eq :
    ∀ K, cellDiam K = Metric.diam (cellDomain K : Set (EuclideanSpace ℝ (Fin ambientDim)))
  /-- In dimension `d ≥ 2`, every face diameter equals `Metric.diam (faceDomain F)`. -/
  faceDiam_eq_of_two_le : 2 ≤ ambientDim → ∀ F, faceDiam F = Metric.diam (faceDomain F)
  /-- Every cell diameter is strictly positive. -/
  cellDiam_pos : ∀ K, 0 < cellDiam K
  /-- Every face diameter is strictly positive. -/
  faceDiam_pos : ∀ F, 0 < faceDiam F

namespace PolytopalMesh

section MeshAPI

variable {Cell Face : Type*}

/-- Every cell domain of a polytopal mesh is convex. -/
theorem cellDomain_convex (M : PolytopalMesh Cell Face) (K : Cell) :
    Convex ℝ (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))) := by
  obtain ⟨_, ν, c, hK⟩ := M.cellDomain_isPolyhedron K
  rw [hK]
  exact TauCeti.convex_openPolyhedron ν c

/-- Predicate holding when `F` is an interior face (interface) of `M`. -/
def isInteriorFace (M : PolytopalMesh Cell Face) (F : Face) : Prop :=
  F ∈ M.interiorFaces

/-- Definitional unfolding of `PolytopalMesh.isInteriorFace`. -/
theorem isInteriorFace_def (M : PolytopalMesh Cell Face) (F : Face) :
    M.isInteriorFace F = (F ∈ M.interiorFaces) := rfl

@[simp, grind =]
theorem isInteriorFace_iff (M : PolytopalMesh Cell Face) {F : Face} :
    M.isInteriorFace F ↔ F ∈ M.interiorFaces := Iff.rfl

/-- Decidability of `PolytopalMesh.isInteriorFace` from decidable equality on `Face`. -/
instance instDecidablePredIsInteriorFace [DecidableEq Face] (M : PolytopalMesh Cell Face) :
    DecidablePred M.isInteriorFace :=
  fun F ↦ inferInstanceAs (Decidable (F ∈ M.interiorFaces))

/-- The finite set of boundary faces of `M`, defined as `Finset.univ \ M.interiorFaces`. -/
def boundaryFaces [Fintype Face] [DecidableEq Face] (M : PolytopalMesh Cell Face) :
    Finset Face :=
  Finset.univ \ M.interiorFaces

/-- Definitional unfolding of `PolytopalMesh.boundaryFaces`. -/
theorem boundaryFaces_def [Fintype Face] [DecidableEq Face] (M : PolytopalMesh Cell Face) :
    M.boundaryFaces = Finset.univ \ M.interiorFaces := rfl

@[simp, grind =]
theorem mem_boundaryFaces_iff [Fintype Face] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) {F : Face} :
    F ∈ M.boundaryFaces ↔ ¬ M.isInteriorFace F := by
  simp [boundaryFaces, isInteriorFace]

/-- Interior and boundary faces of a polytopal mesh are disjoint. -/
theorem disjoint_interiorFaces_boundaryFaces [Fintype Face] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) :
    Disjoint M.interiorFaces M.boundaryFaces :=
  disjoint_sdiff_self_right

/-- Interior and boundary faces partition `Finset.univ`. -/
@[simp]
theorem interiorFaces_union_boundaryFaces [Fintype Face] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) :
    M.interiorFaces ∪ M.boundaryFaces = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- Total face count decomposition `|F| = |F^i| + |F^b|`. -/
theorem card_faces_eq_add [Fintype Face] [DecidableEq Face] (M : PolytopalMesh Cell Face) :
    Fintype.card Face = M.interiorFaces.card + M.boundaryFaces.card := by
  rw [← Finset.card_univ, ← M.interiorFaces_union_boundaryFaces,
    Finset.card_union_of_disjoint M.disjoint_interiorFaces_boundaryFaces]

/-- Global mesh size `h = max_{K} h_K` of a nonempty finite polytopal mesh. -/
def meshSize [Fintype Cell] [Nonempty Cell] (M : PolytopalMesh Cell Face) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty M.cellDiam

/-- Definitional unfolding of `PolytopalMesh.meshSize`. -/
theorem meshSize_def [Fintype Cell] [Nonempty Cell] (M : PolytopalMesh Cell Face) :
    M.meshSize = Finset.univ.sup' Finset.univ_nonempty M.cellDiam := rfl

/-- Every cell diameter is bounded above by `M.meshSize`. -/
theorem cellDiam_le_meshSize [Fintype Cell] [Nonempty Cell]
    (M : PolytopalMesh Cell Face) (K : Cell) : M.cellDiam K ≤ M.meshSize :=
  Finset.le_sup' M.cellDiam (Finset.mem_univ K)

/-- The global mesh size of a nonempty polytopal mesh is strictly positive. -/
theorem meshSize_pos [Fintype Cell] [Nonempty Cell] (M : PolytopalMesh Cell Face) :
    0 < M.meshSize := by
  obtain ⟨K⟩ := ‹Nonempty Cell›
  exact (M.cellDiam_pos K).trans_le (M.cellDiam_le_meshSize K)

/-- Characterization of upper bounds on `M.meshSize`. -/
theorem meshSize_le_iff [Fintype Cell] [Nonempty Cell] (M : PolytopalMesh Cell Face) {h : ℝ} :
    M.meshSize ≤ h ↔ ∀ K, M.cellDiam K ≤ h := by
  simp [meshSize_def]

/-- Shape regularity with constant `ρ > 0`: every cell `K` contains an inscribed Euclidean ball of
diameter `ρ * h_K` (radius `ρ * h_K / 2`), and every incident face `F ∈ M.cellFaces K` satisfies
`ρ * h_K ≤ h_F ≤ h_K`. -/
def IsShapeRegular (M : PolytopalMesh Cell Face) (ρ : ℝ) : Prop :=
  0 < ρ ∧
    (∀ K, ∃ x : EuclideanSpace ℝ (Fin M.ambientDim),
      Metric.ball x (ρ * M.cellDiam K / 2) ⊆
        (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim)))) ∧
    (∀ K, ∀ F ∈ M.cellFaces K,
      ρ * M.cellDiam K ≤ M.faceDiam F ∧ M.faceDiam F ≤ M.cellDiam K)

/-- Definitional unfolding of `PolytopalMesh.IsShapeRegular`. -/
theorem isShapeRegular_def (M : PolytopalMesh Cell Face) (ρ : ℝ) :
    M.IsShapeRegular ρ =
      (0 < ρ ∧
        (∀ K, ∃ x : EuclideanSpace ℝ (Fin M.ambientDim),
          Metric.ball x (ρ * M.cellDiam K / 2) ⊆
            (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim)))) ∧
        (∀ K, ∀ F ∈ M.cellFaces K,
          ρ * M.cellDiam K ≤ M.faceDiam F ∧ M.faceDiam F ≤ M.cellDiam K)) := rfl

@[simp, grind =]
theorem isShapeRegular_iff (M : PolytopalMesh Cell Face) {ρ : ℝ} :
    M.IsShapeRegular ρ ↔
      0 < ρ ∧
        (∀ K, ∃ x : EuclideanSpace ℝ (Fin M.ambientDim),
          Metric.ball x (ρ * M.cellDiam K / 2) ⊆
            (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim)))) ∧
        (∀ K, ∀ F ∈ M.cellFaces K,
          ρ * M.cellDiam K ≤ M.faceDiam F ∧ M.faceDiam F ≤ M.cellDiam K) := Iff.rfl

/-- Shape regularity entails `0 < ρ`. -/
theorem IsShapeRegular.pos {M : PolytopalMesh Cell Face} {ρ : ℝ} (h : M.IsShapeRegular ρ) :
    0 < ρ := h.1

/-- Inscribed-ball chunkiness condition extracted from shape regularity. -/
theorem IsShapeRegular.exists_inscribed_ball {M : PolytopalMesh Cell Face} {ρ : ℝ}
    (h : M.IsShapeRegular ρ) (K : Cell) :
    ∃ x : EuclideanSpace ℝ (Fin M.ambientDim),
      Metric.ball x (ρ * M.cellDiam K / 2) ⊆
        (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))) :=
  h.2.1 K

/-- Lower face-to-cell diameter bound `ρ * h_K ≤ h_F` from shape regularity. -/
theorem IsShapeRegular.mul_cellDiam_le_faceDiam {M : PolytopalMesh Cell Face} {ρ : ℝ}
    (h : M.IsShapeRegular ρ) {K : Cell} {F : Face} (hF : F ∈ M.cellFaces K) :
    ρ * M.cellDiam K ≤ M.faceDiam F := (h.2.2 K F hF).1

/-- Upper face-to-cell diameter bound `h_F ≤ h_K` from shape regularity. -/
theorem IsShapeRegular.faceDiam_le_cellDiam {M : PolytopalMesh Cell Face} {ρ : ℝ}
    (h : M.IsShapeRegular ρ) {K : Cell} {F : Face} (hF : F ∈ M.cellFaces K) :
    M.faceDiam F ≤ M.cellDiam K := (h.2.2 K F hF).2

/-- Monotonicity of shape regularity in `ρ ∈ (0, ρ₀]`. -/
theorem IsShapeRegular.mono {M : PolytopalMesh Cell Face} {ρ ρ' : ℝ}
    (hρ' : 0 < ρ') (hle : ρ' ≤ ρ) (h : M.IsShapeRegular ρ) : M.IsShapeRegular ρ' := by
  refine ⟨hρ', fun K ↦ ?_, fun K _ hF ↦
    ⟨(mul_le_mul_of_nonneg_right hle (M.cellDiam_pos K).le).trans (h.mul_cellDiam_le_faceDiam hF),
      h.faceDiam_le_cellDiam hF⟩⟩
  obtain ⟨x, hx⟩ := h.exists_inscribed_ball K
  refine ⟨x, (Metric.ball_subset_ball ?_).trans hx⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (M.cellDiam_pos K).le)
    (by norm_num)

/-- Any shape-regularity constant on a nonempty mesh satisfies `ρ ≤ 1` because an inscribed ball
of diameter `ρ * h_K` cannot exceed `h_K = Metric.diam (M.cellDomain K)`. -/
theorem IsShapeRegular.le_one [Nonempty Cell] {M : PolytopalMesh Cell Face} {ρ : ℝ}
    (h : M.IsShapeRegular ρ) : ρ ≤ 1 := by
  obtain ⟨K⟩ := ‹Nonempty Cell›
  obtain ⟨x, hx⟩ := h.exists_inscribed_ball K
  have hKpos : 0 < M.cellDiam K := M.cellDiam_pos K
  by_contra hgt
  push Not at hgt
  set r : ℝ := ρ * M.cellDiam K / 2
  have h2r : M.cellDiam K < 2 * r := by
    dsimp [r]; nlinarith
  set δ : ℝ := (M.cellDiam K / 2 + r) / 2
  have hδpos : 0 < δ := by dsimp [δ, r]; nlinarith [h.pos]
  have hδlt : δ < r := by dsimp [δ]; linarith
  have hKlt : M.cellDiam K < 2 * δ := by dsimp [δ]; linarith
  let e : EuclideanSpace ℝ (Fin M.ambientDim) := EuclideanSpace.single ⟨0, M.ambientDim_pos⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hp : x + δ • e ∈ (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))) := by
    refine hx ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδpos.le,
      he, mul_one]
    exact hδlt
  have hm : x - δ • e ∈ (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))) := by
    refine hx ?_
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδpos.le, he, mul_one]
    exact hδlt
  have hdist : dist (x + δ • e) (x - δ • e) ≤ M.cellDiam K := by
    rw [M.cellDiam_eq K]
    exact Metric.dist_le_diam_of_mem (M.cellDomain_isBounded K) hp hm
  have hdist_eq : dist (x + δ • e) (x - δ • e) = 2 * δ := by
    rw [dist_eq_norm, show (x + δ • e) - (x - δ • e) = (2 * δ) • e by module, norm_smul,
      Real.norm_of_nonneg (by linarith), he, mul_one]
  linarith

/-- The finite set of mesh cells adjacent to face `F`. -/
def faceCells [Fintype Cell] [DecidableEq Face] (M : PolytopalMesh Cell Face) (F : Face) :
    Finset Cell :=
  Finset.univ.filter fun K ↦ F ∈ M.cellFaces K

/-- Definitional unfolding of `PolytopalMesh.faceCells`. -/
theorem faceCells_def [Fintype Cell] [DecidableEq Face] (M : PolytopalMesh Cell Face) (F : Face) :
    M.faceCells F = Finset.univ.filter fun K ↦ F ∈ M.cellFaces K := rfl

@[simp, grind =]
theorem mem_faceCells_iff [Fintype Cell] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) {F : Face} {K : Cell} :
    K ∈ M.faceCells F ↔ F ∈ M.cellFaces K := by
  simp [faceCells]

/-- A polytopal mesh is a conforming partition when every interior face belongs to `2` cells,
every boundary face belongs to `1` cell, every cell has at least `1` face, and the topological
frontier of every cell is covered by its incident faces. -/
def IsConformingPartition [Fintype Cell] [Fintype Face] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) : Prop :=
  (∀ F ∈ M.interiorFaces, (M.faceCells F).card = 2) ∧
    (∀ F ∈ M.boundaryFaces, (M.faceCells F).card = 1) ∧
    (∀ K, 1 ≤ (M.cellFaces K).card) ∧
    (∀ K, frontier (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))) =
      ⋃ F ∈ M.cellFaces K, M.faceDomain F)

/-- Definitional unfolding of `PolytopalMesh.IsConformingPartition`. -/
theorem isConformingPartition_def [Fintype Cell] [Fintype Face] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) :
    M.IsConformingPartition =
      ((∀ F ∈ M.interiorFaces, (M.faceCells F).card = 2) ∧
        (∀ F ∈ M.boundaryFaces, (M.faceCells F).card = 1) ∧
        (∀ K, 1 ≤ (M.cellFaces K).card) ∧
        (∀ K, frontier (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))) =
          ⋃ F ∈ M.cellFaces K, M.faceDomain F)) := rfl

@[simp, grind =]
theorem isConformingPartition_iff [Fintype Cell] [Fintype Face] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) :
    M.IsConformingPartition ↔
      (∀ F ∈ M.interiorFaces, (M.faceCells F).card = 2) ∧
        (∀ F ∈ M.boundaryFaces, (M.faceCells F).card = 1) ∧
        (∀ K, 1 ≤ (M.cellFaces K).card) ∧
        (∀ K, frontier (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))) =
          ⋃ F ∈ M.cellFaces K, M.faceDomain F) := Iff.rfl

/-- Under `IsConformingPartition`, every face `F` is adjacent to at least one cell. -/
theorem IsConformingPartition.faceCells_nonempty [Fintype Cell] [Fintype Face] [DecidableEq Face]
    {M : PolytopalMesh Cell Face} (h : M.IsConformingPartition) (F : Face) :
    (M.faceCells F).Nonempty := by
  have hmem : F ∈ M.interiorFaces ∪ M.boundaryFaces := by
    rw [M.interiorFaces_union_boundaryFaces]; exact Finset.mem_univ F
  rcases Finset.mem_union.mp hmem with hi | hb
  · exact Finset.card_pos.mp (by rw [h.1 F hi]; norm_num)
  · exact Finset.card_pos.mp (by rw [h.2.1 F hb]; norm_num)

/-- Under `IsConformingPartition`, the topological frontier of each cell equals the union of its
incident geometric faces. -/
theorem IsConformingPartition.frontier_eq [Fintype Cell] [Fintype Face] [DecidableEq Face]
    {M : PolytopalMesh Cell Face} (h : M.IsConformingPartition) (K : Cell) :
    frontier (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))) =
      ⋃ F ∈ M.cellFaces K, M.faceDomain F :=
  h.2.2.2 K

/-- Every interior face of a conforming partition lies in the intersection of the frontiers of two
distinct adjacent cells. -/
theorem IsConformingPartition.interiorFace_subset_inter_frontier [Fintype Cell] [Fintype Face]
    [DecidableEq Face] {M : PolytopalMesh Cell Face} (h : M.IsConformingPartition)
    {F : Face} (hF : F ∈ M.interiorFaces) :
    ∃ K₁ K₂ : Cell, K₁ ≠ K₂ ∧ F ∈ M.cellFaces K₁ ∧ F ∈ M.cellFaces K₂ ∧
      M.faceDomain F ⊆
        frontier (M.cellDomain K₁ : Set (EuclideanSpace ℝ (Fin M.ambientDim))) ∩
          frontier (M.cellDomain K₂ : Set (EuclideanSpace ℝ (Fin M.ambientDim))) := by
  classical
  obtain ⟨K₁, K₂, hne, hpair⟩ := Finset.card_eq_two.mp (h.1 F hF)
  have hK₁ : F ∈ M.cellFaces K₁ := by
    rw [← M.mem_faceCells_iff, hpair]; simp
  have hK₂ : F ∈ M.cellFaces K₂ := by
    rw [← M.mem_faceCells_iff, hpair]; simp
  exact ⟨K₁, K₂, hne, hK₁, hK₂, Set.subset_inter
    (M.faceDomain_subset_frontier K₁ F hK₁) (M.faceDomain_subset_frontier K₂ F hK₂)⟩

end MeshAPI

end PolytopalMesh

/-! ### 2. Canonical Polytopal Mesh Realizations and Separation Witnesses -/

section CanonicalRealizations

/-- Open cell `(i / N, (i + 1) / N)` of the uniform `N`-cell partition of `(0, 1)`. -/
def uniformIntervalCellDomain (N : ℕ) (i : Fin N) : Opens (EuclideanSpace ℝ (Fin 1)) :=
  TauCeti.PDE.intervalDomain ((i : ℝ) / N) (((i : ℝ) + 1) / N)

/-- Each uniform 1D cell domain coincides with `TauCeti.openPolyhedronOpens`. -/
theorem uniformIntervalCellDomain_eq_openPolyhedronOpens (N : ℕ) (i : Fin N) :
    uniformIntervalCellDomain N i =
      TauCeti.openPolyhedronOpens (TauCeti.polyhedronBoxNormal (ι := Fin 1))
        (TauCeti.polyhedronBoxThreshold (fun _ : Fin 1 ↦ (i : ℝ) / N)
          (fun _ : Fin 1 ↦ ((i : ℝ) + 1) / N)) :=
  intervalDomain_eq_openPolyhedronOpens _ _

/-- Coordinate `j / N` of the `j`-th vertex face of the uniform `N`-cell partition of `[0, 1]`. -/
def uniformIntervalFacePoint (N : ℕ) (j : Fin (N + 1)) : ℝ := (j : ℝ) / N

/-- Canonical 1D uniform interval mesh on `(0, 1)` with `N ≥ 1` cells `uniformIntervalCellDomain N`
and `N + 1` vertex faces `{uniformIntervalFacePoint N j}`. -/
def uniformIntervalMesh (N : ℕ) (hN : 0 < N) : PolytopalMesh (Fin N) (Fin (N + 1)) where
  ambientDim := 1
  ambientDim_pos := le_rfl
  cellDomain := uniformIntervalCellDomain N
  faceDomain j := {WithLp.toLp 2 fun _ : Fin 1 ↦ uniformIntervalFacePoint N j}
  cellDomain_nonempty i := by
    rw [uniformIntervalCellDomain, intervalDomain_eq_polyhedronBox]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact TauCeti.nonempty_polyhedronBox fun _ ↦ div_lt_div_of_pos_right (by linarith) hNpos
  cellDomain_isBounded i := by
    rw [uniformIntervalCellDomain, intervalDomain_eq_polyhedronBox]
    exact TauCeti.isBounded_polyhedronBox _ _
  cellDomain_disjoint i₁ i₂ hne := by
    dsimp only
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [SetLike.mem_coe, uniformIntervalCellDomain, TauCeti.PDE.mem_intervalDomain] at hx₁ hx₂
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((i₁ : ℝ) + 1) / N ≤ (i₂ : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ hNpos.le
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith [hx₁.2, hx₂.1]
    · have hle : ((i₂ : ℝ) + 1) / N ≤ (i₁ : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ hNpos.le
        exact_mod_cast (Nat.succ_le_of_lt hgt)
      linarith [hx₂.2, hx₁.1]
  cellDomain_isPolyhedron i := by
    rw [uniformIntervalCellDomain, intervalDomain_eq_polyhedronBox]
    exact polyhedronBox_exists_openPolyhedron _ _
  faceDomain_nonempty j := Set.singleton_nonempty _
  faceDomain_isBounded j := Bornology.isBounded_singleton
  interiorFaces := Finset.univ.filter fun j : Fin (N + 1) ↦ 0 < j.1 ∧ j.1 < N
  cellFaces i := {i.castSucc, i.succ}
  faceDomain_subset_frontier i j hj := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlt : (i : ℝ) / N < ((i : ℝ) + 1) / N := div_lt_div_of_pos_right (by linarith) hNpos
    rw [uniformIntervalCellDomain, frontier_intervalDomain hlt]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Set.subset_union_left
    · simp only [uniformIntervalFacePoint, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      exact Set.subset_union_right
  cellDiam := fun _ ↦ 1 / (N : ℝ)
  faceDiam := fun _ ↦ 1 / (N : ℝ)
  cellDiam_eq i := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlt : (i : ℝ) / N < ((i : ℝ) + 1) / N := div_lt_div_of_pos_right (by linarith) hNpos
    rw [uniformIntervalCellDomain, diam_intervalDomain hlt]
    ring
  faceDiam_eq_of_two_le h := by omega
  cellDiam_pos := fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr hN)
  faceDiam_pos := fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr hN)

@[simp]
theorem cellDomain_uniformIntervalMesh (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (uniformIntervalMesh N hN).cellDomain i = uniformIntervalCellDomain N i := rfl

@[simp]
theorem faceDomain_uniformIntervalMesh (N : ℕ) (hN : 0 < N) (j : Fin (N + 1)) :
    (uniformIntervalMesh N hN).faceDomain j =
      {WithLp.toLp 2 fun _ : Fin 1 ↦ uniformIntervalFacePoint N j} := rfl

@[simp, grind =]
theorem mem_interiorFaces_uniformIntervalMesh_iff (N : ℕ) (hN : 0 < N) (j : Fin (N + 1)) :
    j ∈ (uniformIntervalMesh N hN).interiorFaces ↔ 0 < j.1 ∧ j.1 < N := by
  simp [uniformIntervalMesh]

theorem isInteriorFace_uniformIntervalMesh_iff (N : ℕ) (hN : 0 < N) (j : Fin (N + 1)) :
    (uniformIntervalMesh N hN).isInteriorFace j ↔ 0 < j.1 ∧ j.1 < N := by
  simp [PolytopalMesh.isInteriorFace, uniformIntervalMesh]

theorem mem_boundaryFaces_uniformIntervalMesh_iff (N : ℕ) (hN : 0 < N) (j : Fin (N + 1)) :
    j ∈ (uniformIntervalMesh N hN).boundaryFaces ↔ j.1 = 0 ∨ j.1 = N := by
  rw [PolytopalMesh.mem_boundaryFaces_iff, isInteriorFace_uniformIntervalMesh_iff]
  omega

@[simp]
theorem cellFaces_uniformIntervalMesh (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (uniformIntervalMesh N hN).cellFaces i = {i.castSucc, i.succ} := rfl

@[simp]
theorem cellDiam_uniformIntervalMesh (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (uniformIntervalMesh N hN).cellDiam i = 1 / (N : ℝ) := rfl

@[simp]
theorem faceDiam_uniformIntervalMesh (N : ℕ) (hN : 0 < N) (j : Fin (N + 1)) :
    (uniformIntervalMesh N hN).faceDiam j = 1 / (N : ℝ) := rfl

/-- The global mesh size of `uniformIntervalMesh N hN` equals `1 / N`. -/
theorem meshSize_uniformIntervalMesh {N : ℕ} (hN : 0 < N) [Nonempty (Fin N)] :
    (uniformIntervalMesh N hN).meshSize = 1 / (N : ℝ) := by
  rw [PolytopalMesh.meshSize_def]
  exact Finset.sup'_const (Finset.univ_nonempty (α := Fin N)) (1 / (N : ℝ))

/-- Every uniform 1D interval mesh is shape-regular with optimal constant `ρ = 1`. -/
theorem isShapeRegular_uniformIntervalMesh (N : ℕ) (hN : 0 < N) :
    (uniformIntervalMesh N hN).IsShapeRegular 1 := by
  refine ⟨one_pos, fun i ↦ ?_, fun i F _ ↦ by
    simp [cellDiam_uniformIntervalMesh, faceDiam_uniformIntervalMesh]⟩
  refine ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ ((i : ℝ) / N + ((i : ℝ) + 1) / N) / 2, ?_⟩
  change Metric.ball (WithLp.toLp 2 fun _ : Fin 1 ↦ ((i : ℝ) / N + ((i : ℝ) + 1) / N) / 2)
      (1 * (1 / (N : ℝ)) / 2) ⊆ (uniformIntervalCellDomain N i : Set (EuclideanSpace ℝ (Fin 1)))
  rw [uniformIntervalCellDomain, intervalDomain_eq_polyhedronBox]
  refine ball_subset_polyhedronBox fun _ ↦ ?_
  exact le_of_eq (by ring)

/-- `uniformIntervalMesh N hN` has `N - 1` interior faces. -/
theorem card_interiorFaces_uniformIntervalMesh (N : ℕ) (hN : 0 < N) :
    (uniformIntervalMesh N hN).interiorFaces.card = N - 1 := by
  have hlast0 : (Fin.last N : Fin (N + 1)) ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    simp [hN.ne'] at this
  have heq : (uniformIntervalMesh N hN).interiorFaces =
      ((Finset.univ : Finset (Fin (N + 1))).erase 0).erase (Fin.last N) := by
    ext j
    have hj := j.isLt
    rw [← PolytopalMesh.isInteriorFace_iff, isInteriorFace_uniformIntervalMesh_iff]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
      Fin.val_zero, Fin.val_last]
    omega
  rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hlast0, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- `uniformIntervalMesh N hN` has `2` boundary faces. -/
theorem card_boundaryFaces_uniformIntervalMesh (N : ℕ) (hN : 0 < N) :
    (uniformIntervalMesh N hN).boundaryFaces.card = 2 := by
  have hne : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro heq
    have := congrArg Fin.val heq
    simp [hN.ne] at this
  have heq : (uniformIntervalMesh N hN).boundaryFaces = {0, Fin.last N} := by
    rw [Finset.ext_iff]; intro j
    rw [mem_boundaryFaces_uniformIntervalMesh_iff, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.ext_iff]
    rfl
  rw [heq, Finset.card_pair hne]

/-- Every uniform 1D interval mesh is a conforming partition. -/
theorem isConformingPartition_uniformIntervalMesh (N : ℕ) (hN : 0 < N) :
    (uniformIntervalMesh N hN).IsConformingPartition := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hfc : (uniformIntervalMesh N hN).faceCells j =
        Finset.univ.filter fun i : Fin N ↦ j = i.castSucc ∨ j = i.succ := by
      ext i; simp [PolytopalMesh.mem_faceCells_iff]
    rw [hfc, card_fin_succ_adj hN j,
      ite_eq_left ((isInteriorFace_uniformIntervalMesh_iff N hN j).mp hj)]
  · have hfc : (uniformIntervalMesh N hN).faceCells j =
        Finset.univ.filter fun i : Fin N ↦ j = i.castSucc ∨ j = i.succ := by
      ext i; simp [PolytopalMesh.mem_faceCells_iff]
    have hnot : ¬ (0 < j.1 ∧ j.1 < N) := by
      have := (mem_boundaryFaces_uniformIntervalMesh_iff N hN j).mp hj; omega
    rw [hfc, card_fin_succ_adj hN j, ite_eq_right hnot]
  · exact Finset.card_pos.mpr ⟨i.castSucc, by simp⟩
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlt : (i : ℝ) / N < ((i : ℝ) + 1) / N := div_lt_div_of_pos_right (by linarith) hNpos
    change frontier (uniformIntervalCellDomain N i : Set (EuclideanSpace ℝ (Fin 1))) = _
    rw [uniformIntervalCellDomain, frontier_intervalDomain hlt]
    ext x
    simp [uniformIntervalMesh, uniformIntervalFacePoint]

/-- Rectangular grid conforming-partition theorem factored over `card_fin_succ_adj`. -/
private lemma isConformingPartition_of_rectGrid {Nx Ny : ℕ} (hx : 0 < Nx) (hy : 0 < Ny)
    (M : PolytopalMesh (Fin Nx × Fin Ny) ((Fin (Nx + 1) × Fin Ny) ⊕ (Fin Nx × Fin (Ny + 1))))
    (hi_inl : ∀ p j, Sum.inl (p, j) ∈ M.interiorFaces ↔ 0 < p.1 ∧ p.1 < Nx)
    (hi_inr : ∀ i q, Sum.inr (i, q) ∈ M.interiorFaces ↔ 0 < q.1 ∧ q.1 < Ny)
    (hc : ∀ c, M.cellFaces c =
      {Sum.inl (c.1.castSucc, c.2), Sum.inl (c.1.succ, c.2),
        Sum.inr (c.1, c.2.castSucc), Sum.inr (c.1, c.2.succ)})
    (hfr : ∀ c, frontier (M.cellDomain c : Set (EuclideanSpace ℝ (Fin M.ambientDim))) =
      ⋃ F ∈ M.cellFaces c, M.faceDomain F) :
    M.IsConformingPartition := by
  have hcard_inl : ∀ p j, (M.faceCells (Sum.inl (p, j))).card =
      if 0 < p.1 ∧ p.1 < Nx then 2 else 1 := by
    intro p j
    have hfc : M.faceCells (Sum.inl (p, j)) =
        (Finset.univ.filter fun i : Fin Nx ↦ p = i.castSucc ∨ p = i.succ) ×ˢ {j} := by
      ext ⟨i', j'⟩
      simp only [PolytopalMesh.mem_faceCells_iff, hc, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, reduceCtorEq, or_false, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.ext_iff]
      tauto
    rw [hfc, Finset.card_product, Finset.card_singleton, mul_one, card_fin_succ_adj hx p]
  have hcard_inr : ∀ i q, (M.faceCells (Sum.inr (i, q))).card =
      if 0 < q.1 ∧ q.1 < Ny then 2 else 1 := by
    intro i q
    have hfc : M.faceCells (Sum.inr (i, q)) =
        {i} ×ˢ (Finset.univ.filter fun j : Fin Ny ↦ q = j.castSucc ∨ q = j.succ) := by
      ext ⟨i', j'⟩
      simp only [PolytopalMesh.mem_faceCells_iff, hc, Finset.mem_insert, Finset.mem_singleton,
        Sum.inr.injEq, reduceCtorEq, false_or, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.ext_iff]
      tauto
    rw [hfc, Finset.card_product, Finset.card_singleton, one_mul, card_fin_succ_adj hy q]
  refine ⟨fun F hF ↦ ?_, fun F hF ↦ ?_, fun c ↦ ?_, hfr⟩
  · rcases F with ⟨p, j⟩ | ⟨i, q⟩
    · rw [hcard_inl, ite_eq_left ((hi_inl p j).mp hF)]
    · rw [hcard_inr, ite_eq_left ((hi_inr i q).mp hF)]
  · rw [PolytopalMesh.mem_boundaryFaces_iff, PolytopalMesh.isInteriorFace_iff] at hF
    rcases F with ⟨p, j⟩ | ⟨i, q⟩
    · rw [hcard_inl, ite_eq_right (mt (hi_inl p j).mpr hF)]
    · rw [hcard_inr, ite_eq_right (mt (hi_inr i q).mpr hF)]
  · exact Finset.card_pos.mpr ⟨Sum.inl (c.1.castSucc, c.2), by rw [hc]; simp⟩

/-- Open square cell `(i / N, (i + 1) / N) × (j / N, (j + 1) / N)` of the uniform `N × N`
Cartesian grid on `(0, 1)^2`, realized via `TauCeti.polyhedronBox`. -/
def cartesianSquareCellDomain (N : ℕ) (c : Fin N × Fin N) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.polyhedronBox
    (Fin.cases ((c.1 : ℝ) / N) (fun _ ↦ (c.2 : ℝ) / N))
    (Fin.cases (((c.1 : ℝ) + 1) / N) (fun _ ↦ ((c.2 : ℝ) + 1) / N))

/-- Each 2D Cartesian square cell domain coincides with `TauCeti.openPolyhedronOpens`. -/
theorem cartesianSquareCellDomain_eq_openPolyhedronOpens (N : ℕ) (c : Fin N × Fin N) :
    cartesianSquareCellDomain N c =
      TauCeti.openPolyhedronOpens (TauCeti.polyhedronBoxNormal (ι := Fin 2))
        (TauCeti.polyhedronBoxThreshold
          (Fin.cases ((c.1 : ℝ) / N) (fun _ ↦ (c.2 : ℝ) / N))
          (Fin.cases (((c.1 : ℝ) + 1) / N) (fun _ ↦ ((c.2 : ℝ) + 1) / N))) :=
  (TauCeti.openPolyhedronOpens_polyhedronBox _ _).symm

/-- Closed edge segment of the `N × N` Cartesian square grid on `[0, 1]^2`: vertical edges
`{p / N} × [j / N, (j + 1) / N]` on `Sum.inl (p, j)` and horizontal edges
`[i / N, (i + 1) / N] × {q / N}` on `Sum.inr (i, q)`. -/
def cartesianSquareFaceDomain (N : ℕ) :
    (Fin (N + 1) × Fin N) ⊕ (Fin N × Fin (N + 1)) → Set (EuclideanSpace ℝ (Fin 2))
  | Sum.inl (p, j) => verticalSegment2D ((p : ℝ) / N) ((j : ℝ) / N) (((j : ℝ) + 1) / N)
  | Sum.inr (i, q) => horizontalSegment2D ((i : ℝ) / N) (((i : ℝ) + 1) / N) ((q : ℝ) / N)

/-- Canonical `N × N` Cartesian square grid mesh on `(0, 1)^2`, directly realized by
`cartesianSquareCellDomain N` and `cartesianSquareFaceDomain N`, with cell diameter `√2 / N` and
face diameter `1 / N`. -/
def cartesianSquareMesh (N : ℕ) (hN : 0 < N) :
    PolytopalMesh (Fin N × Fin N) ((Fin (N + 1) × Fin N) ⊕ (Fin N × Fin (N + 1))) where
  ambientDim := 2
  ambientDim_pos := by norm_num
  cellDomain := cartesianSquareCellDomain N
  faceDomain := cartesianSquareFaceDomain N
  cellDomain_nonempty c := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    refine TauCeti.nonempty_polyhedronBox fun m ↦ ?_
    fin_cases m <;> exact div_lt_div_of_pos_right (by linarith) hNpos
  cellDomain_isBounded c := TauCeti.isBounded_polyhedronBox _ _
  cellDomain_disjoint c₁ c₂ hne := by
    dsimp only
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hdisj_coord : ∀ (k₁ k₂ : Fin N) (x : ℝ), k₁ ≠ k₂ →
        (k₁ : ℝ) / N < x → x < ((k₁ : ℝ) + 1) / N →
        (k₂ : ℝ) / N < x → x < ((k₂ : ℝ) + 1) / N → False := by
      intro k₁ k₂ x hk hx₁ hx₂ hy₁ hy₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
      · have hle : ((k₁ : ℝ) + 1) / N ≤ (k₂ : ℝ) / N := by
          apply div_le_div_of_nonneg_right _ hNpos.le
          exact_mod_cast (Nat.succ_le_of_lt hlt)
        linarith
      · have hle : ((k₂ : ℝ) + 1) / N ≤ (k₁ : ℝ) / N := by
          apply div_le_div_of_nonneg_right _ hNpos.le
          exact_mod_cast (Nat.succ_le_of_lt hgt)
        linarith
    by_cases h1 : c₁.1 = c₂.1
    · have h2 : c₁.2 ≠ c₂.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact hdisj_coord c₁.2 c₂.2 (p 1) h2 (hp₁ 1).1 (hp₁ 1).2 (hp₂ 1).1 (hp₂ 1).2
    · exact hdisj_coord c₁.1 c₂.1 (p 0) h1 (hp₁ 0).1 (hp₁ 0).2 (hp₂ 0).1 (hp₂ 0).2
  cellDomain_isPolyhedron c := polyhedronBox_exists_openPolyhedron _ _
  faceDomain_nonempty F := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rcases F with ⟨p, j⟩ | ⟨i, q⟩
    · exact nonempty_verticalSegment2D (div_le_div_of_nonneg_right (by linarith) hNpos.le)
    · exact nonempty_horizontalSegment2D (div_le_div_of_nonneg_right (by linarith) hNpos.le)
  faceDomain_isBounded F := by
    rcases F with ⟨p, j⟩ | ⟨i, q⟩
    · exact isBounded_verticalSegment2D _ _ _
    · exact isBounded_horizontalSegment2D _ _ _
  interiorFaces :=
    (Finset.univ.filter fun p : Fin (N + 1) × Fin N ↦ 0 < p.1.1 ∧ p.1.1 < N).disjSum
      (Finset.univ.filter fun q : Fin N × Fin (N + 1) ↦ 0 < q.2.1 ∧ q.2.1 < N)
  cellFaces c :=
    {Sum.inl (c.1.castSucc, c.2), Sum.inl (c.1.succ, c.2),
      Sum.inr (c.1, c.2.castSucc), Sum.inr (c.1, c.2.succ)}
  faceDomain_subset_frontier c F hF := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hx : (c.1 : ℝ) / N < ((c.1 : ℝ) + 1) / N := div_lt_div_of_pos_right (by linarith) hNpos
    have hy : (c.2 : ℝ) / N < ((c.2 : ℝ) + 1) / N := div_lt_div_of_pos_right (by linarith) hNpos
    rw [cartesianSquareCellDomain, frontier_rect2D hx hy]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl | rfl <;>
      simp only [cartesianSquareFaceDomain, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
        Nat.cast_one]
    · exact Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
    · exact Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)
    · exact Set.subset_union_right.trans Set.subset_union_left
    · exact Set.subset_union_right
  cellDiam := fun _ ↦ Real.sqrt 2 / (N : ℝ)
  faceDiam := fun _ ↦ 1 / (N : ℝ)
  cellDiam_eq c := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [cartesianSquareCellDomain, diam_polyhedronBox (fun m ↦ by
      fin_cases m <;> exact div_lt_div_of_pos_right (by linarith) hNpos), Fin.sum_univ_two]
    simp only [Fin.cases_zero, fin_cases_two_one]
    have h1 : (((c.1 : ℝ) + 1) / N - (c.1 : ℝ) / N) ^ 2 +
        (((c.2 : ℝ) + 1) / N - (c.2 : ℝ) / N) ^ 2 = 2 / (N : ℝ) ^ 2 := by
      field_simp [hNpos.ne']; ring
    rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_sq hNpos.le]
  faceDiam_eq_of_two_le _ F := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rcases F with ⟨p, j⟩ | ⟨i, q⟩
    · rw [cartesianSquareFaceDomain,
        diam_verticalSegment2D (div_le_div_of_nonneg_right (by linarith) hNpos.le)]
      ring
    · rw [cartesianSquareFaceDomain,
        diam_horizontalSegment2D (div_le_div_of_nonneg_right (by linarith) hNpos.le)]
      ring
  cellDiam_pos := fun _ ↦ div_pos (Real.sqrt_pos.mpr zero_lt_two) (Nat.cast_pos.mpr hN)
  faceDiam_pos := fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr hN)

@[simp]
theorem cellDomain_cartesianSquareMesh (N : ℕ) (hN : 0 < N) (c : Fin N × Fin N) :
    (cartesianSquareMesh N hN).cellDomain c = cartesianSquareCellDomain N c := rfl

@[simp]
theorem faceDomain_cartesianSquareMesh (N : ℕ) (hN : 0 < N)
    (F : (Fin (N + 1) × Fin N) ⊕ (Fin N × Fin (N + 1))) :
    (cartesianSquareMesh N hN).faceDomain F = cartesianSquareFaceDomain N F := rfl

@[simp]
theorem cellDiam_cartesianSquareMesh (N : ℕ) (hN : 0 < N) (c : Fin N × Fin N) :
    (cartesianSquareMesh N hN).cellDiam c = Real.sqrt 2 / (N : ℝ) := rfl

@[simp]
theorem faceDiam_cartesianSquareMesh (N : ℕ) (hN : 0 < N)
    (F : (Fin (N + 1) × Fin N) ⊕ (Fin N × Fin (N + 1))) :
    (cartesianSquareMesh N hN).faceDiam F = 1 / (N : ℝ) := rfl

/-- The global mesh size of `cartesianSquareMesh N hN` equals `√2 / N`. -/
theorem meshSize_cartesianSquareMesh {N : ℕ} (hN : 0 < N) [Nonempty (Fin N)] :
    (cartesianSquareMesh N hN).meshSize = Real.sqrt 2 / (N : ℝ) := by
  rw [PolytopalMesh.meshSize_def]
  exact Finset.sup'_const (Finset.univ_nonempty (α := Fin N × Fin N)) (Real.sqrt 2 / (N : ℝ))

/-- Every `N × N` Cartesian square mesh is shape-regular with constant `ρ = 1 / √2`. -/
theorem isShapeRegular_cartesianSquareMesh (N : ℕ) (hN : 0 < N) :
    (cartesianSquareMesh N hN).IsShapeRegular (1 / Real.sqrt 2) := by
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨div_pos one_pos hsqrt, fun c ↦ ?_, fun K F _ ↦ ⟨?_, ?_⟩⟩
  · refine ⟨WithLp.toLp 2 fun m : Fin 2 ↦
      (Fin.cases ((c.1 : ℝ) / N) (fun _ ↦ (c.2 : ℝ) / N) m +
        Fin.cases (((c.1 : ℝ) + 1) / N) (fun _ ↦ ((c.2 : ℝ) + 1) / N) m) / 2, ?_⟩
    change Metric.ball _ (1 / Real.sqrt 2 * (Real.sqrt 2 / (N : ℝ)) / 2) ⊆
      (cartesianSquareCellDomain N c : Set (EuclideanSpace ℝ (Fin 2)))
    rw [cartesianSquareCellDomain]
    refine ball_subset_polyhedronBox fun m ↦ ?_
    fin_cases m
    · change 1 / Real.sqrt 2 * (Real.sqrt 2 / (N : ℝ)) / 2 ≤
        (((c.1 : ℝ) + 1) / N - (c.1 : ℝ) / N) / 2
      exact le_of_eq (by field_simp [hsqrt.ne', hNpos.ne']; ring)
    · change 1 / Real.sqrt 2 * (Real.sqrt 2 / (N : ℝ)) / 2 ≤
        (((c.2 : ℝ) + 1) / N - (c.2 : ℝ) / N) / 2
      exact le_of_eq (by field_simp [hsqrt.ne', hNpos.ne']; ring)
  · simp only [cellDiam_cartesianSquareMesh, faceDiam_cartesianSquareMesh]
    field_simp; norm_num
  · simp only [cellDiam_cartesianSquareMesh, faceDiam_cartesianSquareMesh]
    have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact div_le_div_of_nonneg_right h1le hNpos.le

/-- Every `N × N` Cartesian square mesh is a conforming partition. -/
theorem isConformingPartition_cartesianSquareMesh (N : ℕ) (hN : 0 < N) :
    (cartesianSquareMesh N hN).IsConformingPartition :=
  isConformingPartition_of_rectGrid hN hN (cartesianSquareMesh N hN)
    (fun p j ↦ by simp [cartesianSquareMesh]) (fun i q ↦ by simp [cartesianSquareMesh])
    (fun _ ↦ rfl) fun c ↦ by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hx : (c.1 : ℝ) / N < ((c.1 : ℝ) + 1) / N := div_lt_div_of_pos_right (by linarith) hNpos
      have hy : (c.2 : ℝ) / N < ((c.2 : ℝ) + 1) / N := div_lt_div_of_pos_right (by linarith) hNpos
      change frontier (cartesianSquareCellDomain N c : Set (EuclideanSpace ℝ (Fin 2))) = _
      rw [cartesianSquareCellDomain, frontier_rect2D hx hy]
      ext p
      simp only [Set.mem_union, Set.mem_iUnion, cartesianSquareMesh, Finset.mem_insert,
        Finset.mem_singleton, exists_prop, exists_eq_or_imp, exists_eq_left,
        cartesianSquareFaceDomain, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      tauto

/-- Anisotropic `2 × 2` stretched rectangle mesh of `4 × 1` cells (`cellDiam = √17`, vertical
`faceDiam = 1`, horizontal `faceDiam = 4`), failing `IsShapeRegular (1 / 2)`. -/
def anisotropicRectMesh :
    PolytopalMesh (Fin 2 × Fin 2) ((Fin 3 × Fin 2) ⊕ (Fin 2 × Fin 3)) where
  ambientDim := 2
  ambientDim_pos := by norm_num
  cellDomain := anisotropicRectCellDomain
  faceDomain := anisotropicRectFaceDomain
  cellDomain_nonempty c :=
    TauCeti.nonempty_polyhedronBox fun m ↦ by
      fin_cases m
      · change 4 * (c.1 : ℝ) < 4 * ((c.1 : ℝ) + 1); linarith
      · change (c.2 : ℝ) < (c.2 : ℝ) + 1; linarith
  cellDomain_isBounded c := TauCeti.isBounded_polyhedronBox _ _
  cellDomain_disjoint c₁ c₂ hne := by
    dsimp only
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    by_cases h1 : c₁.1 = c₂.1
    · have h2 : c₁.2 ≠ c₂.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      have hp1 : (c₁.2 : ℝ) < p 1 ∧ p 1 < (c₁.2 : ℝ) + 1 := hp₁ 1
      have hp2 : (c₂.2 : ℝ) < p 1 ∧ p 1 < (c₂.2 : ℝ) + 1 := hp₂ 1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h2) with hlt | hgt
      · have : ((c₁.2 : ℝ) + 1) ≤ (c₂.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · have : ((c₂.2 : ℝ) + 1) ≤ (c₁.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
    · have hp1 : 4 * (c₁.1 : ℝ) < p 0 ∧ p 0 < 4 * ((c₁.1 : ℝ) + 1) := hp₁ 0
      have hp2 : 4 * (c₂.1 : ℝ) < p 0 ∧ p 0 < 4 * ((c₂.1 : ℝ) + 1) := hp₂ 0
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hgt
      · have : ((c₁.1 : ℝ) + 1) ≤ (c₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · have : ((c₂.1 : ℝ) + 1) ≤ (c₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
  cellDomain_isPolyhedron c := polyhedronBox_exists_openPolyhedron _ _
  faceDomain_nonempty F := by
    rcases F with ⟨p, j⟩ | ⟨i, q⟩
    · exact nonempty_verticalSegment2D (by linarith)
    · exact nonempty_horizontalSegment2D (by linarith)
  faceDomain_isBounded F := by
    rcases F with ⟨p, j⟩ | ⟨i, q⟩
    · exact isBounded_verticalSegment2D _ _ _
    · exact isBounded_horizontalSegment2D _ _ _
  interiorFaces :=
    (Finset.univ.filter fun p : Fin 3 × Fin 2 ↦ 0 < p.1.1 ∧ p.1.1 < 2).disjSum
      (Finset.univ.filter fun q : Fin 2 × Fin 3 ↦ 0 < q.2.1 ∧ q.2.1 < 2)
  cellFaces c :=
    {Sum.inl (c.1.castSucc, c.2), Sum.inl (c.1.succ, c.2),
      Sum.inr (c.1, c.2.castSucc), Sum.inr (c.1, c.2.succ)}
  faceDomain_subset_frontier c F hF := by
    rw [anisotropicRectCellDomain, frontier_rect2D (by linarith) (by linarith)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl | rfl <;>
      simp only [anisotropicRectFaceDomain, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
        Nat.cast_one]
    · exact Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
    · exact Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)
    · exact Set.subset_union_right.trans Set.subset_union_left
    · exact Set.subset_union_right
  cellDiam := fun _ ↦ Real.sqrt 17
  faceDiam := Sum.elim (fun _ ↦ 1) (fun _ ↦ 4)
  cellDiam_eq c := by
    have hab : ∀ m : Fin 2,
        (Fin.cases (4 * (c.1 : ℝ)) (fun _ ↦ (c.2 : ℝ)) m : ℝ) <
          Fin.cases (4 * ((c.1 : ℝ) + 1)) (fun _ ↦ ((c.2 : ℝ) + 1)) m := by
      intro m; fin_cases m
      · change 4 * (c.1 : ℝ) < 4 * ((c.1 : ℝ) + 1); linarith
      · change (c.2 : ℝ) < (c.2 : ℝ) + 1; linarith
    rw [anisotropicRectCellDomain, diam_polyhedronBox hab, Fin.sum_univ_two]
    simp only [Fin.cases_zero, fin_cases_two_one]
    congr 1; ring
  faceDiam_eq_of_two_le _ F := by
    rcases F with ⟨p, j⟩ | ⟨i, q⟩
    · rw [Sum.elim_inl, anisotropicRectFaceDomain, diam_verticalSegment2D (by linarith)]; ring
    · rw [Sum.elim_inr, anisotropicRectFaceDomain, diam_horizontalSegment2D (by linarith)]; ring
  cellDiam_pos := fun _ ↦ Real.sqrt_pos.mpr (by norm_num)
  faceDiam_pos := fun F ↦ by cases F <;> simp

/-- `anisotropicRectMesh` is a conforming partition. -/
theorem isConformingPartition_anisotropicRectMesh :
    anisotropicRectMesh.IsConformingPartition :=
  isConformingPartition_of_rectGrid (by norm_num) (by norm_num) anisotropicRectMesh
    (fun p j ↦ by simp [anisotropicRectMesh]) (fun i q ↦ by simp [anisotropicRectMesh])
    (fun _ ↦ rfl) fun c ↦ by
      change frontier (anisotropicRectCellDomain c : Set (EuclideanSpace ℝ (Fin 2))) = _
      rw [anisotropicRectCellDomain, frontier_rect2D (by linarith) (by linarith)]
      ext p
      simp only [Set.mem_union, Set.mem_iUnion, anisotropicRectMesh, Finset.mem_insert,
        Finset.mem_singleton, exists_prop, exists_eq_or_imp, exists_eq_left,
        anisotropicRectFaceDomain, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      tauto

/-- Negative shape-regularity witness: `anisotropicRectMesh` fails `IsShapeRegular (1 / 2)`. -/
theorem not_isShapeRegular_anisotropicRectMesh :
    ¬ anisotropicRectMesh.IsShapeRegular (1 / 2) := by
  intro h
  have hmem : Sum.inl (0, 0) ∈ anisotropicRectMesh.cellFaces (0, 0) := by
    simp [anisotropicRectMesh]
  have hle := h.mul_cellDiam_le_faceDiam hmem
  simp only [anisotropicRectMesh, Sum.elim_inl] at hle
  have hgt : (2 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- Single-cell conforming 2D polytopal mesh on the thin rhombus
`{(x, y) ∈ ℝ² | ε |x| + |y| < ε}` (`0 < ε ≤ 1`), with cell diameter `h_K = 2` and four equal edges
of diameter `h_F = √(1 + ε²)`. Every face satisfies `(1 / 2) h_K ≤ h_F ≤ h_K`, yet the inscribed
inradius is at most `ε`, separating face-to-cell diameter ratios from true shape regularity. -/
def thinRhombusMesh (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) : PolytopalMesh Unit (Fin 4) where
  ambientDim := 2
  ambientDim_pos := by norm_num
  cellDomain _ := thinRhombusDomain ε
  faceDomain i := TauCeti.polyhedronFacet (thinRhombusNormal ε) (thinRhombusThreshold ε) i
  cellDomain_nonempty _ := nonempty_thinRhombusDomain hε0
  cellDomain_isBounded _ := isBounded_thinRhombusDomain hε0 hε1
  cellDomain_disjoint K₁ K₂ hne := absurd (Subsingleton.elim K₁ K₂) hne
  cellDomain_isPolyhedron _ := ⟨4, thinRhombusNormal ε, thinRhombusThreshold ε, rfl⟩
  faceDomain_nonempty i := by
    obtain ⟨a, _, ha, _, _⟩ := thinRhombusFacet_endpoints hε0 i
    exact ⟨a, ha⟩
  faceDomain_isBounded i := isBounded_thinRhombusFacet hε0 hε1 i
  interiorFaces := ∅
  cellFaces _ := Finset.univ
  faceDomain_subset_frontier _ _ _ := Set.inter_subset_left
  cellDiam _ := 2
  faceDiam _ := Real.sqrt (1 + ε ^ 2)
  cellDiam_eq _ := (diam_thinRhombusDomain hε0 hε1).symm
  faceDiam_eq_of_two_le _ i := (diam_thinRhombusFacet hε0 hε1 i).symm
  cellDiam_pos _ := by norm_num
  faceDiam_pos _ := Real.sqrt_pos.mpr (by positivity)

/-- Every thin rhombus mesh `thinRhombusMesh ε` (`0 < ε ≤ 1`) is a conforming 2D partition. -/
theorem isConformingPartition_thinRhombusMesh {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (thinRhombusMesh ε hε0 hε1).IsConformingPartition := by
  refine ⟨fun F hF ↦ by simp [thinRhombusMesh] at hF, fun F _ ↦ ?_, fun _ ↦ by
    simp [thinRhombusMesh], fun _ ↦ ?_⟩
  · have hfc : (thinRhombusMesh ε hε0 hε1).faceCells F = {()} := by
      ext u; cases u; simp [PolytopalMesh.mem_faceCells_iff, thinRhombusMesh]
    rw [hfc, Finset.card_singleton]
  · change frontier (TauCeti.openPolyhedron (thinRhombusNormal ε) (thinRhombusThreshold ε)) = _
    rw [TauCeti.frontier_openPolyhedron_eq_iUnion_polyhedronFacet]
    simp [thinRhombusMesh]

/-- Every face of `thinRhombusMesh ε` (`0 < ε ≤ 1`) satisfies the face-to-cell diameter bounds
`(1 / 2) * h_K ≤ h_F ≤ h_K` uniformly in `ε ∈ (0, 1]`. -/
theorem thinRhombusMesh_faceDiam_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (K : Unit) (F : Fin 4) :
    (1 / 2 : ℝ) * (thinRhombusMesh ε hε0 hε1).cellDiam K ≤
        (thinRhombusMesh ε hε0 hε1).faceDiam F ∧
      (thinRhombusMesh ε hε0 hε1).faceDiam F ≤ (thinRhombusMesh ε hε0 hε1).cellDiam K := by
  simp only [thinRhombusMesh]
  constructor
  · have h1 : (1 : ℝ) ≤ Real.sqrt (1 + ε ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  · calc Real.sqrt (1 + ε ^ 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 := Real.sqrt_sq (by norm_num)

/-- Because the thin rhombus `thinRhombusMesh ε` cannot contain any ball of radius exceeding `ε`,
it fails `IsShapeRegular ρ` whenever `ε < ρ`. -/
theorem not_isShapeRegular_thinRhombusMesh {ε ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hερ : ε < ρ) :
    ¬ (thinRhombusMesh ε hε0 hε1).IsShapeRegular ρ := by
  intro hsr
  dsimp only [PolytopalMesh.IsShapeRegular, thinRhombusMesh] at hsr
  obtain ⟨p, hp⟩ := hsr.2.1 ()
  set δ : ℝ := (ε + ρ) / 2
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have hδlt : δ < ρ := by dsimp [δ]; linarith
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hplus : p + δ • e₁ ∈ (thinRhombusDomain ε : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine hp ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδpos.le,
      he₁, mul_one]
    linarith
  have hminus : p - δ • e₁ ∈ (thinRhombusDomain ε : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine hp ?_
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδpos.le, he₁, mul_one]
    linarith
  rw [mem_thinRhombusDomain_iff hε0.le] at hplus hminus
  have h1 : |p 1 + δ| < ε := by
    have hcoord : (p + δ • e₁) 1 = p 1 + δ := by simp [e₁]
    rw [hcoord] at hplus
    nlinarith [abs_nonneg ((p + δ • e₁) 0)]
  have h2 : |p 1 - δ| < ε := by
    have hcoord : (p - δ • e₁) 1 = p 1 - δ := by simp [e₁]
    rw [hcoord] at hminus
    nlinarith [abs_nonneg ((p - δ • e₁) 0)]
  rw [abs_lt] at h1 h2
  dsimp [δ] at h1 h2
  linarith

/-- Concrete separation witness at `ε = 1 / 4`, `ρ = 1 / 2`: the conforming thin rhombus mesh
satisfies `(1 / 2) h_K ≤ h_F ≤ h_K` on every face, yet fails `IsShapeRegular (1 / 2)`. -/
theorem thinRhombus_separates_faceDiam_ratio_from_isShapeRegular :
    let M := thinRhombusMesh (1 / 4) (by norm_num) (by norm_num)
    M.IsConformingPartition ∧
      (∀ K, ∀ F ∈ M.cellFaces K, (1 / 2 : ℝ) * M.cellDiam K ≤ M.faceDiam F ∧
        M.faceDiam F ≤ M.cellDiam K) ∧
      ¬ M.IsShapeRegular (1 / 2) :=
  ⟨isConformingPartition_thinRhombusMesh (by norm_num) (by norm_num),
    fun K F _ ↦ thinRhombusMesh_faceDiam_bounds (by norm_num) (by norm_num) K F,
    not_isShapeRegular_thinRhombusMesh (by norm_num) (by norm_num) (by norm_num)⟩

/-- Nonconforming mesh witness on `Nontrivial` carriers `Fin 2` and `Fin 2`, realized on the two
disjoint unit intervals `(0, 1)` and `(1, 2)` with empty cell-to-face incidence. -/
def nonconformingEmptyFaceMesh : PolytopalMesh (Fin 2) (Fin 2) where
  ambientDim := 1
  ambientDim_pos := le_rfl
  cellDomain i := TauCeti.PDE.intervalDomain (i : ℝ) ((i : ℝ) + 1)
  faceDomain j := {WithLp.toLp 2 fun _ : Fin 1 ↦ (j : ℝ)}
  cellDomain_nonempty i := by
    rw [intervalDomain_eq_polyhedronBox]
    exact TauCeti.nonempty_polyhedronBox fun _ ↦ by linarith
  cellDomain_isBounded i := by
    rw [intervalDomain_eq_polyhedronBox]
    exact TauCeti.isBounded_polyhedronBox _ _
  cellDomain_disjoint i₁ i₂ hne := by
    dsimp only
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [SetLike.mem_coe, TauCeti.PDE.mem_intervalDomain] at hx₁ hx₂
    fin_cases i₁ <;> fin_cases i₂ <;> simp at hne hx₁ hx₂ <;> linarith
  cellDomain_isPolyhedron i := by
    rw [intervalDomain_eq_polyhedronBox]
    exact polyhedronBox_exists_openPolyhedron _ _
  faceDomain_nonempty _ := Set.singleton_nonempty _
  faceDomain_isBounded _ := Bornology.isBounded_singleton
  interiorFaces := ∅
  cellFaces := fun _ ↦ ∅
  faceDomain_subset_frontier _ _ hF := absurd hF (Finset.notMem_empty _)
  cellDiam := fun _ ↦ 1
  faceDiam := fun _ ↦ 1
  cellDiam_eq i := by
    rw [diam_intervalDomain (by linarith)]; ring
  faceDiam_eq_of_two_le h := by omega
  cellDiam_pos := fun _ ↦ one_pos
  faceDiam_pos := fun _ ↦ one_pos

/-- Negative partition witness: `nonconformingEmptyFaceMesh` fails `IsConformingPartition`. -/
theorem not_isConformingPartition_nonconformingEmptyFaceMesh :
    ¬ nonconformingEmptyFaceMesh.IsConformingPartition := by
  intro h; have h1 := h.2.2.1 0; simp [nonconformingEmptyFaceMesh] at h1

end CanonicalRealizations

/-! ### 4. HHO Local Polynomial Spaces and Degree Configurations -/

section PolynomialSpaces

/-- Local space `ℙ_d^k` of `d`-variate real polynomials of total degree at most `k`. -/
def polySpace (d k : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin d) ℝ k

/-- Definitional unfolding of `HybridHighOrder.polySpace`. -/
theorem polySpace_def (d k : ℕ) :
    polySpace d k = MvPolynomial.restrictTotalDegree (Fin d) ℝ k := rfl

@[simp, grind =]
theorem mem_polySpace_iff {d k : ℕ} {p : MvPolynomial (Fin d) ℝ} :
    p ∈ polySpace d k ↔ p.totalDegree ≤ k :=
  MvPolynomial.mem_restrictTotalDegree (Fin d) k p

/-- Exact dimension `dim ℝ (polySpace d k) = (d + k).choose k`. -/
theorem finrank_polySpace (d k : ℕ) :
    finrank ℝ (polySpace d k) = (d + k).choose k :=
  MvPolynomial.finrank_restrictTotalDegree d k

/-- Every local HHO polynomial space `polySpace d k` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_polySpace (d k : ℕ) : FiniteDimensional ℝ (polySpace d k) :=
  Module.finite_of_finrank_pos <| by
    rw [finrank_polySpace]; exact Nat.choose_pos (Nat.le_add_left k d)

/-- Degree monotonicity `k₁ ≤ k₂ → polySpace d k₁ ≤ polySpace d k₂`. -/
theorem polySpace_mono (d : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    polySpace d k₁ ≤ polySpace d k₂ :=
  MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ h

@[simp]
theorem finrank_polySpace_zero (k : ℕ) : finrank ℝ (polySpace 0 k) = 1 := by
  rw [finrank_polySpace, zero_add, Nat.choose_self]

@[simp]
theorem finrank_polySpace_one (k : ℕ) : finrank ℝ (polySpace 1 k) = k + 1 := by
  rw [finrank_polySpace, add_comm, Nat.choose_succ_self_right]

/-- Dimension in `2` variables: `dim ℝ (polySpace 2 k) = (k + 2) * (k + 1) / 2`. -/
theorem finrank_polySpace_two (k : ℕ) :
    finrank ℝ (polySpace 2 k) = (k + 2) * (k + 1) / 2 := by
  rw [finrank_polySpace, add_comm 2 k, Nat.choose_symm_add, Nat.choose_two_right]; simp

/-- Dimension in `3` variables: `dim ℝ (polySpace 3 k) = (k + 3) * (k + 2) * (k + 1) / 6`. -/
theorem finrank_polySpace_three (k : ℕ) :
    finrank ℝ (polySpace 3 k) = (k + 3) * (k + 2) * (k + 1) / 6 := by
  rw [finrank_polySpace, add_comm 3 k, Nat.choose_symm_add]
  have h2 : 2 * (k + 3).choose 2 = (k + 3) * (k + 2) := by
    rw [Nat.choose_two_right, show k + 3 - 1 = k + 2 by omega]
    exact Nat.mul_div_cancel' (by
      simpa [mul_comm] using (Nat.even_mul_succ_self (k + 2)).two_dvd)
  have h3 : 3 * (k + 3).choose 3 = (k + 3).choose 2 * (k + 1) := by
    have hrec := Nat.choose_succ_right_eq (k + 3) 2
    rw [show k + 3 - 2 = k + 1 by omega] at hrec
    linarith
  have h6 : (k + 3) * (k + 2) * (k + 1) = 6 * (k + 3).choose 3 := by nlinarith [h2, h3]
  rw [h6, Nat.mul_div_cancel_left _ (by norm_num)]

/-- Admissible HHO `(faceDegree, cellDegree)` pair `l ∈ {k - 1, k, k + 1}` (requiring `1 ≤ k`
when `l = k - 1`). -/
def IsAdmissibleHHODegree (k l : ℕ) : Prop :=
  l = k ∨ (1 ≤ k ∧ l = k - 1) ∨ l = k + 1

/-- Definitional unfolding of `HybridHighOrder.IsAdmissibleHHODegree`. -/
theorem isAdmissibleHHODegree_def (k l : ℕ) :
    IsAdmissibleHHODegree k l = (l = k ∨ (1 ≤ k ∧ l = k - 1) ∨ l = k + 1) := rfl

@[simp, grind =]
theorem isAdmissibleHHODegree_iff {k l : ℕ} :
    IsAdmissibleHHODegree k l ↔ l = k ∨ (1 ≤ k ∧ l = k - 1) ∨ l = k + 1 := Iff.rfl

/-- Equal-order HHO configuration `(k, k)` is admissible. -/
theorem isAdmissibleHHODegree_self (k : ℕ) : IsAdmissibleHHODegree k k := Or.inl rfl

/-- Higher-order cell configuration `(k, k + 1)` is admissible. -/
theorem isAdmissibleHHODegree_succ (k : ℕ) : IsAdmissibleHHODegree k (k + 1) := Or.inr (Or.inr rfl)

/-- Reduced-order cell configuration `(k, k - 1)` is admissible when `1 ≤ k`. -/
theorem isAdmissibleHHODegree_pred {k : ℕ} (hk : 1 ≤ k) : IsAdmissibleHHODegree k (k - 1) :=
  Or.inr (Or.inl ⟨hk, rfl⟩)

/-- Negative witness: `(0, 2)` is not an admissible HHO degree pair. -/
theorem not_isAdmissibleHHODegree_zero_two : ¬ IsAdmissibleHHODegree 0 2 := by simp

/-- Negative witness: `(1, 3)` is not an admissible HHO degree pair. -/
theorem not_isAdmissibleHHODegree_one_three : ¬ IsAdmissibleHHODegree 1 3 := by simp

end PolynomialSpaces

/-! ### 5. Broken `ℓ^2` Seminorm Aggregation and Broken Sobolev Spaces `H¹(T_h)` -/

section BrokenNorm

/-- Squared `ℓ^2`-aggregated norm `∑ i, (localNorm i)^2` of cellwise or facewise quantities over a
finite index type `ι`. -/
def brokenNormSq {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) : ℝ :=
  ∑ i : ι, (localNorm i) ^ 2

/-- `ℓ^2`-aggregated norm `√(∑ i, (localNorm i)^2)` of local seminorms/norms over a finite index
type `ι`. -/
def brokenNorm {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) : ℝ :=
  Real.sqrt (brokenNormSq localNorm)

/-- Definitional unfolding of `HybridHighOrder.brokenNormSq`. -/
theorem brokenNormSq_def {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) :
    brokenNormSq localNorm = ∑ i : ι, (localNorm i) ^ 2 := rfl

/-- Definitional unfolding of `HybridHighOrder.brokenNorm`. -/
theorem brokenNorm_def {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) :
    brokenNorm localNorm = Real.sqrt (brokenNormSq localNorm) := rfl

/-- The squared broken norm is nonnegative. -/
theorem brokenNormSq_nonneg {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) :
    0 ≤ brokenNormSq localNorm :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The broken norm is nonnegative. -/
theorem brokenNorm_nonneg {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) :
    0 ≤ brokenNorm localNorm :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem brokenNorm_sq {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) :
    brokenNorm localNorm ^ 2 = brokenNormSq localNorm :=
  Real.sq_sqrt (brokenNormSq_nonneg localNorm)

@[simp]
theorem brokenNormSq_zero {ι : Type*} [Fintype ι] : brokenNormSq (0 : ι → ℝ) = 0 := by
  simp [brokenNormSq]

@[simp]
theorem brokenNorm_zero {ι : Type*} [Fintype ι] : brokenNorm (0 : ι → ℝ) = 0 := by
  simp [brokenNorm]

private lemma norm_toLp_eq_brokenNorm {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) :
    ‖(WithLp.toLp 2 localNorm : EuclideanSpace ℝ ι)‖ = brokenNorm localNorm := by
  rw [EuclideanSpace.norm_eq, brokenNorm_def, brokenNormSq_def]
  simp [Real.norm_eq_abs, sq_abs]

/-- Every absolute local component is bounded by the broken norm. -/
theorem abs_localNorm_le_brokenNorm {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) (i : ι) :
    |localNorm i| ≤ brokenNorm localNorm := by
  rw [← Real.sqrt_sq_eq_abs, brokenNorm_def, brokenNormSq_def]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (localNorm j)) (Finset.mem_univ i))

/-- Every local component is bounded above by the broken norm. -/
theorem localNorm_le_brokenNorm {ι : Type*} [Fintype ι] (localNorm : ι → ℝ) (i : ι) :
    localNorm i ≤ brokenNorm localNorm :=
  (le_abs_self (localNorm i)).trans (abs_localNorm_le_brokenNorm localNorm i)

/-- Triangle inequality for the broken norm. -/
theorem brokenNorm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    brokenNorm (u + v) ≤ brokenNorm u + brokenNorm v := by
  rw [← norm_toLp_eq_brokenNorm, ← norm_toLp_eq_brokenNorm, ← norm_toLp_eq_brokenNorm]
  exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

@[simp]
theorem brokenNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (localNorm : ι → ℝ) :
    brokenNorm (c • localNorm) = |c| * brokenNorm localNorm := by
  rw [← norm_toLp_eq_brokenNorm, ← norm_toLp_eq_brokenNorm,
    show (WithLp.toLp 2 (c • localNorm) : EuclideanSpace ℝ ι) =
      c • WithLp.toLp 2 localNorm from rfl,
    norm_smul, Real.norm_eq_abs]

@[simp, grind =]
theorem brokenNorm_eq_zero_iff {ι : Type*} [Fintype ι] {localNorm : ι → ℝ} :
    brokenNorm localNorm = 0 ↔ ∀ i, localNorm i = 0 := by
  rw [brokenNorm_def, Real.sqrt_eq_zero (brokenNormSq_nonneg localNorm), brokenNormSq_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

/-- Monotonicity of `brokenNorm` under pointwise absolute-value domination. -/
theorem brokenNorm_le_of_abs_le {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (h : ∀ i, |u i| ≤ |v i|) : brokenNorm u ≤ brokenNorm v := by
  rw [brokenNorm_def, brokenNorm_def, brokenNormSq_def, brokenNormSq_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

/-- Pointwise-to-global broken norm aggregation: if `0 ≤ C` and `∀ i, |u i| ≤ C * |w i|`, then
`brokenNorm u ≤ C * brokenNorm w`. -/
theorem brokenNorm_le_of_pointwise {ι : Type*} [Fintype ι] {u w : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, |u i| ≤ C * |w i|) :
    brokenNorm u ≤ C * brokenNorm w := by
  calc brokenNorm u
      ≤ brokenNorm (C • w) := brokenNorm_le_of_abs_le fun i ↦ by
        simpa [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hC] using h i
    _ = C * brokenNorm w := by rw [brokenNorm_smul, abs_of_nonneg hC]

/-- Cellwise-to-global `h^p` error aggregation over `M`: if `0 ≤ C`, `0 ≤ p`, and
`∀ K, |e K| ≤ C * M.cellDiam K ^ p * |g K|`, then
`brokenNorm e ≤ C * M.meshSize ^ p * brokenNorm g`. -/
theorem brokenNorm_le_mul_meshSize_rpow {Cell Face : Type*} [Fintype Cell] [Nonempty Cell]
    (M : PolytopalMesh Cell Face) {e g : Cell → ℝ} {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p)
    (h : ∀ K, |e K| ≤ C * M.cellDiam K ^ p * |g K|) :
    brokenNorm e ≤ C * M.meshSize ^ p * brokenNorm g := by
  refine brokenNorm_le_of_pointwise (mul_nonneg hC (Real.rpow_nonneg M.meshSize_pos.le p))
    fun K ↦ (h K).trans ?_
  have hpow : M.cellDiam K ^ p ≤ M.meshSize ^ p :=
    Real.rpow_le_rpow (M.cellDiam_pos K).le (M.cellDiam_le_meshSize K) hp
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (abs_nonneg (g K))

end BrokenNorm

section BrokenSobolev

variable {Cell Face : Type*}

/-- The broken Sobolev space `H¹(T_h) = ∏_{K ∈ T_h} W^{1,2}(K)` over the open convex polyhedral
cells `M.cellDomain K` of a polytopal mesh `M`. -/
abbrev BrokenW12 (M : PolytopalMesh Cell Face) : Type _ :=
  ∀ K : Cell, TauCeti.W1p MeasureTheory.volume (M.cellDomain K) 2

/-- Broken `L²(T_h)` norm `(∑_K ‖u|_K‖_{L²(K)}²)^{1/2}` on `BrokenW12 M`. -/
def brokenL2Norm [Fintype Cell] (M : PolytopalMesh Cell Face) (u : BrokenW12 M) : ℝ :=
  brokenNorm fun K ↦ ‖TauCeti.W1p.value (u K)‖

/-- Broken `H¹(T_h)` seminorm `|u|_{H¹(T_h)} = (∑_K ‖∇(u|_K)‖_{L²(K)}²)^{1/2}` on
`BrokenW12 M`. -/
def brokenH1Seminorm [Fintype Cell] (M : PolytopalMesh Cell Face) (u : BrokenW12 M) : ℝ :=
  brokenNorm fun K ↦ ‖TauCeti.W1p.gradient (u K)‖

/-- Full broken `W^{1,2}(T_h)` Hilbert norm `(∑_K ‖u|_K‖_{W^{1,2}(K)}²)^{1/2}` on
`BrokenW12 M`. -/
def brokenW12Norm [Fintype Cell] (M : PolytopalMesh Cell Face) (u : BrokenW12 M) : ℝ :=
  brokenNorm fun K ↦ ‖u K‖

/-- Canonical cellwise restriction `H¹(Ω) → H¹(T_h)` when every cell `M.cellDomain K` lies in
the ambient open domain `Ω`. -/
def restrictToBrokenW12 (M : PolytopalMesh Cell Face)
    {Ω : Opens (EuclideanSpace ℝ (Fin M.ambientDim))} (hsub : ∀ K, M.cellDomain K ≤ Ω)
    (u : TauCeti.W1p MeasureTheory.volume Ω 2) : BrokenW12 M :=
  fun K ↦ TauCeti.W1p.restrictL (hsub K) u

theorem brokenL2Norm_nonneg [Fintype Cell] (M : PolytopalMesh Cell Face) (u : BrokenW12 M) :
    0 ≤ brokenL2Norm M u := brokenNorm_nonneg _

theorem brokenH1Seminorm_nonneg [Fintype Cell] (M : PolytopalMesh Cell Face) (u : BrokenW12 M) :
    0 ≤ brokenH1Seminorm M u := brokenNorm_nonneg _

theorem brokenW12Norm_nonneg [Fintype Cell] (M : PolytopalMesh Cell Face) (u : BrokenW12 M) :
    0 ≤ brokenW12Norm M u := brokenNorm_nonneg _

@[simp]
theorem brokenL2Norm_zero [Fintype Cell] (M : PolytopalMesh Cell Face) :
    brokenL2Norm M 0 = 0 := by
  simp [brokenL2Norm]

@[simp]
theorem brokenH1Seminorm_zero [Fintype Cell] (M : PolytopalMesh Cell Face) :
    brokenH1Seminorm M 0 = 0 := by
  simp [brokenH1Seminorm]

@[simp]
theorem brokenW12Norm_zero [Fintype Cell] (M : PolytopalMesh Cell Face) :
    brokenW12Norm M 0 = 0 := by
  simp [brokenW12Norm]

@[simp]
theorem brokenL2Norm_smul [Fintype Cell] (M : PolytopalMesh Cell Face) (c : ℝ)
    (u : BrokenW12 M) : brokenL2Norm M (c • u) = |c| * brokenL2Norm M u := by
  have heq : (fun K ↦ ‖TauCeti.W1p.value ((c • u) K)‖) =
      |c| • (fun K ↦ ‖TauCeti.W1p.value (u K)‖) := by
    ext K; simp [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  rw [brokenL2Norm, heq, brokenNorm_smul, abs_abs]; rfl

@[simp]
theorem brokenH1Seminorm_smul [Fintype Cell] (M : PolytopalMesh Cell Face) (c : ℝ)
    (u : BrokenW12 M) : brokenH1Seminorm M (c • u) = |c| * brokenH1Seminorm M u := by
  have heq : (fun K ↦ ‖TauCeti.W1p.gradient ((c • u) K)‖) =
      |c| • (fun K ↦ ‖TauCeti.W1p.gradient (u K)‖) := by
    ext K; simp [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  rw [brokenH1Seminorm, heq, brokenNorm_smul, abs_abs]; rfl

@[simp]
theorem brokenW12Norm_smul [Fintype Cell] (M : PolytopalMesh Cell Face) (c : ℝ)
    (u : BrokenW12 M) : brokenW12Norm M (c • u) = |c| * brokenW12Norm M u := by
  have heq : (fun K ↦ ‖(c • u) K‖) = |c| • (fun K ↦ ‖u K‖) := by
    ext K; simp [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  rw [brokenW12Norm, heq, brokenNorm_smul, abs_abs]; rfl

/-- Triangle inequality for the broken `L²(T_h)` norm. -/
theorem brokenL2Norm_add_le [Fintype Cell] (M : PolytopalMesh Cell Face) (u v : BrokenW12 M) :
    brokenL2Norm M (u + v) ≤ brokenL2Norm M u + brokenL2Norm M v := by
  refine (brokenNorm_le_of_abs_le fun K ↦ ?_).trans (brokenNorm_add_le _ _)
  dsimp only [Pi.add_apply]
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  simpa [map_add] using norm_add_le (TauCeti.W1p.value (u K)) (TauCeti.W1p.value (v K))

/-- Triangle inequality for the broken `H¹(T_h)` seminorm. -/
theorem brokenH1Seminorm_add_le [Fintype Cell] (M : PolytopalMesh Cell Face) (u v : BrokenW12 M) :
    brokenH1Seminorm M (u + v) ≤ brokenH1Seminorm M u + brokenH1Seminorm M v := by
  refine (brokenNorm_le_of_abs_le fun K ↦ ?_).trans (brokenNorm_add_le _ _)
  dsimp only [Pi.add_apply]
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  simpa [map_add] using norm_add_le (TauCeti.W1p.gradient (u K)) (TauCeti.W1p.gradient (v K))

/-- Triangle inequality for the broken `W^{1,2}(T_h)` norm. -/
theorem brokenW12Norm_add_le [Fintype Cell] (M : PolytopalMesh Cell Face) (u v : BrokenW12 M) :
    brokenW12Norm M (u + v) ≤ brokenW12Norm M u + brokenW12Norm M v := by
  refine (brokenNorm_le_of_abs_le fun K ↦ ?_).trans (brokenNorm_add_le _ _)
  dsimp only [Pi.add_apply]
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact norm_add_le (u K) (v K)

/-- Integral formula `‖u‖_{L²(T_h)}² = ∑_K ∫_K (u_K(x))² dx`. -/
theorem brokenL2Norm_sq_eq_sum_setIntegral [Fintype Cell] (M : PolytopalMesh Cell Face)
    (u : BrokenW12 M) :
    brokenL2Norm M u ^ 2 =
      ∑ K : Cell, ∫ x in (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))),
        (TauCeti.W1p.value (u K) x) ^ 2 := by
  rw [brokenL2Norm, brokenNorm_sq, brokenNormSq_def]
  exact Finset.sum_congr rfl fun K _ ↦ (TauCeti.W1p.integral_value_sq_eq_norm_value_sq (u K)).symm

/-- Integral formula `|u|_{H¹(T_h)}² = ∑_K ∫_K ‖∇ u_K(x)‖² dx`. -/
theorem brokenH1Seminorm_sq_eq_sum_setIntegral [Fintype Cell] (M : PolytopalMesh Cell Face)
    (u : BrokenW12 M) :
    brokenH1Seminorm M u ^ 2 =
      ∑ K : Cell, ∫ x in (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))),
        ‖TauCeti.W1p.gradient (u K) x‖ ^ 2 := by
  rw [brokenH1Seminorm, brokenNorm_sq, brokenNormSq_def]
  exact Finset.sum_congr rfl fun K _ ↦
    (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (u K)).symm

/-- Pythagorean decomposition `‖u‖_{W^{1,2}(T_h)}² = ‖u‖_{L²(T_h)}² + |u|_{H¹(T_h)}²`. -/
theorem brokenW12Norm_sq_eq [Fintype Cell] (M : PolytopalMesh Cell Face) (u : BrokenW12 M) :
    brokenW12Norm M u ^ 2 = brokenL2Norm M u ^ 2 + brokenH1Seminorm M u ^ 2 := by
  rw [brokenW12Norm, brokenL2Norm, brokenH1Seminorm, brokenNorm_sq, brokenNorm_sq, brokenNorm_sq,
    brokenNormSq_def, brokenNormSq_def, brokenNormSq_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun K _ ↦
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u K)

/-- Definiteness of the broken `W^{1,2}(T_h)` norm: `‖u‖_{W^{1,2}(T_h)} = 0 ↔ u = 0`. -/
@[simp, grind =]
theorem brokenW12Norm_eq_zero_iff [Fintype Cell] (M : PolytopalMesh Cell Face) {u : BrokenW12 M} :
    brokenW12Norm M u = 0 ↔ u = 0 := by
  rw [brokenW12Norm, brokenNorm_eq_zero_iff]
  simp [funext_iff]

private lemma sum_setIntegral_cellDomain_eq [Fintype Cell] (M : PolytopalMesh Cell Face)
    {Ω : Opens (EuclideanSpace ℝ (Fin M.ambientDim))} (hsub : ∀ K, M.cellDomain K ≤ Ω)
    (hcover : (Ω : Set (EuclideanSpace ℝ (Fin M.ambientDim))) =ᵐ[volume]
      ⋃ K : Cell, (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))))
    {f : EuclideanSpace ℝ (Fin M.ambientDim) → ℝ}
    (hint : Integrable f (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin M.ambientDim))))) :
    ∑ K : Cell, ∫ x in (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))), f x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin M.ambientDim))), f x := by
  have hintOn : IntegrableOn f (Ω : Set (EuclideanSpace ℝ (Fin M.ambientDim))) volume := hint
  rw [← integral_biUnion_finset Finset.univ
    (fun K _ ↦ (M.cellDomain K).isOpen.measurableSet)
    (fun K₁ _ K₂ _ hne ↦ M.cellDomain_disjoint hne)
    (fun K _ ↦ hintOn.mono_set (SetLike.coe_subset_coe.mpr (hsub K)))]
  have hunion : (⋃ K ∈ (Finset.univ : Finset Cell),
      (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim)))) =
      ⋃ K : Cell, (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))) := by simp
  rw [hunion]
  exact (setIntegral_congr_set hcover).symm

/-- Restriction of a global `H¹(Ω)` function to an a.e.-covering polytopal mesh preserves the `L²`
norm identically. -/
theorem brokenL2Norm_restrictToBrokenW12 [Fintype Cell] (M : PolytopalMesh Cell Face)
    {Ω : Opens (EuclideanSpace ℝ (Fin M.ambientDim))} (hsub : ∀ K, M.cellDomain K ≤ Ω)
    (hcover : (Ω : Set (EuclideanSpace ℝ (Fin M.ambientDim))) =ᵐ[volume]
      ⋃ K : Cell, (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))))
    (u : TauCeti.W1p volume Ω 2) :
    brokenL2Norm M (restrictToBrokenW12 M hsub u) = ‖TauCeti.W1p.value u‖ := by
  have hsq : brokenL2Norm M (restrictToBrokenW12 M hsub u) ^ 2 = ‖TauCeti.W1p.value u‖ ^ 2 := by
    rw [brokenL2Norm_sq_eq_sum_setIntegral, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq u]
    have hcongr : ∀ K : Cell,
        ∫ x in (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))),
          (TauCeti.W1p.value (restrictToBrokenW12 M hsub u K) x) ^ 2 =
        ∫ x in (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))),
          (TauCeti.W1p.value u x) ^ 2 := fun K ↦ by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_restrictL_ae (hsub K) u] with x hx
      dsimp only [restrictToBrokenW12]; rw [hx]
    simp_rw [hcongr]
    exact sum_setIntegral_cellDomain_eq M hsub hcover <| by
      have hmem := Lp.memLp (TauCeti.W1p.value u)
      simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  nlinarith [brokenL2Norm_nonneg M (restrictToBrokenW12 M hsub u),
    norm_nonneg (TauCeti.W1p.value u)]

/-- Restriction of a global `H¹(Ω)` function to an a.e.-covering polytopal mesh preserves the `H¹`
seminorm identically. -/
theorem brokenH1Seminorm_restrictToBrokenW12 [Fintype Cell] (M : PolytopalMesh Cell Face)
    {Ω : Opens (EuclideanSpace ℝ (Fin M.ambientDim))} (hsub : ∀ K, M.cellDomain K ≤ Ω)
    (hcover : (Ω : Set (EuclideanSpace ℝ (Fin M.ambientDim))) =ᵐ[volume]
      ⋃ K : Cell, (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))))
    (u : TauCeti.W1p volume Ω 2) :
    brokenH1Seminorm M (restrictToBrokenW12 M hsub u) = ‖TauCeti.W1p.gradient u‖ := by
  have hsq : brokenH1Seminorm M (restrictToBrokenW12 M hsub u) ^ 2 =
      ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    rw [brokenH1Seminorm_sq_eq_sum_setIntegral,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
    have hcongr : ∀ K : Cell,
        ∫ x in (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))),
          ‖TauCeti.W1p.gradient (restrictToBrokenW12 M hsub u K) x‖ ^ 2 =
        ∫ x in (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))),
          ‖TauCeti.W1p.gradient u x‖ ^ 2 := fun K ↦ by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.gradient_restrictL_ae (hsub K) u] with x hx
      dsimp only [restrictToBrokenW12]; rw [hx]
    simp_rw [hcongr]
    exact sum_setIntegral_cellDomain_eq M hsub hcover <| by
      have hmem := Lp.memLp (TauCeti.W1p.gradient u)
      simpa using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  nlinarith [brokenH1Seminorm_nonneg M (restrictToBrokenW12 M hsub u),
    norm_nonneg (TauCeti.W1p.gradient u)]

/-- Restriction of a global `H¹(Ω)` function to an a.e.-covering polytopal mesh is an isometry
into `BrokenW12 M`. -/
theorem brokenW12Norm_restrictToBrokenW12 [Fintype Cell] (M : PolytopalMesh Cell Face)
    {Ω : Opens (EuclideanSpace ℝ (Fin M.ambientDim))} (hsub : ∀ K, M.cellDomain K ≤ Ω)
    (hcover : (Ω : Set (EuclideanSpace ℝ (Fin M.ambientDim))) =ᵐ[volume]
      ⋃ K : Cell, (M.cellDomain K : Set (EuclideanSpace ℝ (Fin M.ambientDim))))
    (u : TauCeti.W1p volume Ω 2) :
    brokenW12Norm M (restrictToBrokenW12 M hsub u) = ‖u‖ := by
  have hsq : brokenW12Norm M (restrictToBrokenW12 M hsub u) ^ 2 = ‖u‖ ^ 2 := by
    rw [brokenW12Norm_sq_eq, brokenL2Norm_restrictToBrokenW12 M hsub hcover u,
      brokenH1Seminorm_restrictToBrokenW12 M hsub hcover u,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  nlinarith [brokenW12Norm_nonneg M (restrictToBrokenW12 M hsub u), norm_nonneg u]

/-- Cellwise-to-global `h^p` aggregation for the broken `H¹(T_h)` seminorm. -/
theorem brokenH1Seminorm_le_mul_meshSize_rpow [Fintype Cell] [Nonempty Cell]
    (M : PolytopalMesh Cell Face) (u : BrokenW12 M) {g : Cell → ℝ} {C p : ℝ}
    (hC : 0 ≤ C) (hp : 0 ≤ p)
    (h : ∀ K, ‖TauCeti.W1p.gradient (u K)‖ ≤ C * M.cellDiam K ^ p * |g K|) :
    brokenH1Seminorm M u ≤ C * M.meshSize ^ p * brokenNorm g :=
  brokenNorm_le_mul_meshSize_rpow M hC hp fun K ↦ by
    simpa [abs_of_nonneg (norm_nonneg _)] using h K

end BrokenSobolev

end HybridHighOrder

end
