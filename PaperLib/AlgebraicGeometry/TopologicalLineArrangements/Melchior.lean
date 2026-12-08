module

public import Mathlib.Logic.Relation
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.CellularDecomposition
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Incidence
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Pseudoline

import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.CoordinateTriangleTopology

/-!
# Melchior's Inequality, Levi's Triangle Theorem, and the Roberts–Zaslavsky Formula

This module establishes the cellular and arrangement-level Euler–Cauchy extremal theorems for
projective arrangement cellulations and topological line arrangements, culminating in Melchior's
inequality, Levi's triangle theorem, the topological Sylvester–Gallai theorem, the
Roberts–Zaslavsky region count formula (both cellularly and on topological complement regions), and
simultaneous sharpness together with an exact topological octant-and-segment cellulation of the
coordinate-line triangle arrangement by the hemi-octahedron.

## Main declarations

- `TauCeti.SurfaceModel.melchior_eq`,
  `TauCeti.SurfaceModel.three_add_sum_le_vertexCountOfMultiplicity_two`,
  `TauCeti.SurfaceModel.vertexCountOfMultiplicity_two_eq_three_iff`,
  `TauCeti.SurfaceModel.levi_triangle_eq`,
  `TauCeti.SurfaceModel.four_add_two_mul_sum_le_faceCountOfSides_three`,
  `TauCeti.SurfaceModel.faceCountOfSides_three_eq_four_iff`: cellular Melchior and Levi identities,
  inequalities, and sharpness characterizations.
- `LineArrangement.regions`, `LineArrangement.openEdges`,
  `LineArrangement.IsArrangementCellulationMap`, `LineArrangement.HasProjectiveCellulation`,
  `LineArrangement.HasTopologicalProjectiveCellulation`: complement regions, open edge components,
  full combinatorial arrangement cellulation maps (edge-to-line labeling, looplessness, endpoint
  incidence, `2`-regular connected pseudoline cycles, and face-boundary line injectivity), and
  topological cellulations matching open edges and regions with exact closures and frontiers.
- `TopologicalSpace.IsTopologicalLineArrangement.isLineArrangement`,
  `LineArrangement.melchior_inequality`,
  `LineArrangement.ordinaryVertices_nonempty_of_hasProjectiveCellulation`,
  `LineArrangement.card_face_eq_one_add_finsum_multiplicity_sub_one_of_hasProjectiveCellulation`,
  `LineArrangement.card_face_eq_one_add_sum_pointCountOfMultiplicity`,
  `LineArrangement.card_face_eq_one_add_choose_two_of_isSimple`,
  `LineArrangement.euler_characteristic_of_hasTopologicalProjectiveCellulation`,
  `LineArrangement.ncard_regions_eq_one_add_finsum_multiplicity_sub_one`,
  `LineArrangement.ncard_regions_eq_one_add_sum_pointCountOfMultiplicity`,
  `LineArrangement.ncard_regions_eq_one_add_choose_two_of_isSimple`: arrangement Melchior
  inequality,
  Sylvester–Gallai theorem, and cellular/topological Roberts–Zaslavsky region formulas.
- `LineArrangement.coordinatePoint`, `LineArrangement.coordinateTriangleArrangement`,
  `hasTopologicalProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron`,
  `LineArrangement.hasProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron`,
  `LineArrangement.ncard_regions_coordinateTriangleArrangement`,
  `LineArrangement.not_hasProjectiveCellulation_empty_hemiOctahedron`,
  `LineArrangement.exists_hasProjectiveCellulation_and_not_hasTopologicalProjectiveCellulation`:
  coordinate-line triangle arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$, exact
  topological octant/segment realization, simultaneous sharpness witness, and negative separation
  witnesses.
-/

public section

open scoped LinearAlgebra.Projectivization

universe u v w

private lemma sum_range_ite_ge (a B : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ Finset.range (B + 1), if a ≤ k then f k else 0) = ∑ k ∈ Finset.Icc a B, f k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

private lemma sum_Icc_sub_mul_ncard_eq_zero_iff {α : Type*} [Finite α] (g : α → ℕ) {B : ℕ}
    (hg : ∀ x : α, g x ≤ B) (c : ℕ) :
    (∑ k ∈ Finset.Icc (c + 1) B, (k - c) * {x : α | g x = k}.ncard) = 0 ↔
      ∀ x : α, g x ≤ c := by
  rw [Finset.sum_eq_zero_iff]
  refine ⟨fun h x ↦ ?_, fun h k hk ↦ ?_⟩
  · by_contra! hgt
    have hmem : g x ∈ Finset.Icc (c + 1) B := Finset.mem_Icc.mpr ⟨by omega, hg x⟩
    have hzero := h (g x) hmem
    have hncard : {y : α | g y = g x}.ncard ≠ 0 :=
      Set.ncard_ne_zero_of_mem (Set.mem_ofPred.mpr rfl) (Set.toFinite _)
    rcases mul_eq_zero.mp hzero with hsub | hcard
    · omega
    · exact hncard hcard
  · have hk_ge : c + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hempty : {x : α | g x = k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by
        have hxle := h x
        rw [Set.mem_ofPred_eq] at hx
        omega
    rw [hempty, Set.ncard_empty, mul_zero]

namespace TauCeti.SurfaceModel

section CellularMelchiorAndLevi

private lemma card_vertex_add_card_face_eq {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    Nat.card S.graph.V + Nat.card S.Face = 1 + Nat.card S.graph.GeomEdge := by
  have heuler : (Nat.card S.graph.V : ℤ) - Nat.card S.graph.GeomEdge + Nat.card S.Face = 1 :=
    S.eulerChar_def.symm.trans hS.eulerChar_eq_one
  omega

private lemma nonempty_vertex_of_cellulation {S : SurfaceModel.{u, v, w}} :
    Nonempty S.graph.V :=
  (S.graph.connected_iff.mp S.connected).1

private lemma nonempty_face_of_cellulation {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    Nonempty S.Face := by
  classical
  cases nonempty_fintype S.graph.V
  obtain ⟨v₀⟩ := nonempty_vertex_of_cellulation (S := S)
  by_contra hF
  rw [not_nonempty_iff] at hF
  have hsides : (∑ᶠ f : S.Face, S.sides f) = 0 := finsum_of_isEmpty S.sides
  have hedge0 : Nat.card S.graph.GeomEdge = 0 := by
    have h2 := S.finsum_sides_eq_two_mul_card_geomEdge hS.boundaryDarts_eq_empty
    omega
  have hsum0 : ∑ v : S.graph.V, S.lineMultiplicity v = 0 := by
    rw [← finsum_eq_sum_of_fintype, ← card_geomEdge_eq_finsum_lineMultiplicity hS, hedge0]
  have hv₀_le : S.lineMultiplicity v₀ ≤ ∑ v : S.graph.V, S.lineMultiplicity v :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀)
  have hv₀_ge := two_le_lineMultiplicity hS v₀
  omega

/-- Melchior's exact cellular identity: on a projective arrangement cellulation `S` with vertex
line multiplicities bounded by `M` and face side counts bounded by `N`,
$t_2(S) = 3 + \sum_{k=4}^M (k - 3) t_k(S) + \sum_{m=4}^N (m - 3) p_m(S)$. -/
theorem melchior_eq {S : SurfaceModel.{u, v, w}} (hS : S.IsProjectiveArrangementCellulation)
    {M N : ℕ} (hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M)
    (hN : ∀ f : S.Face, S.sides f ≤ N) :
    S.vertexCountOfMultiplicity 2 =
      3 + (∑ k ∈ Finset.Icc 4 M, (k - 3) * S.vertexCountOfMultiplicity k) +
        ∑ m ∈ Finset.Icc 4 N, (m - 3) * S.faceCountOfSides m := by
  obtain ⟨v₀⟩ := nonempty_vertex_of_cellulation (S := S)
  have h2M : 2 ≤ M := (two_le_lineMultiplicity hS v₀).trans (hM v₀)
  have h2sum : S.vertexCountOfMultiplicity 2 =
      ∑ k ∈ Finset.range (M + 1), if k = 2 then S.vertexCountOfMultiplicity k else 0 := by
    have h2mem : 2 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite_eq']
    split_ifs
    rfl
  have hV_split :
      3 * (∑ k ∈ Finset.range (M + 1), S.vertexCountOfMultiplicity k) +
        (∑ k ∈ Finset.Icc 4 M, (k - 3) * S.vertexCountOfMultiplicity k) =
      S.vertexCountOfMultiplicity 2 +
        ∑ k ∈ Finset.range (M + 1), k * S.vertexCountOfMultiplicity k := by
    rw [Finset.mul_sum, ← sum_range_ite_ge 4 M, ← Finset.sum_add_distrib, h2sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | _ | _ | _ | k
    · simp [vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by omega : 0 < 2)]
    · simp [vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by omega : 1 < 2)]
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs
      · omega
      · rw [zero_add, ← Nat.add_mul]
        exact congrArg (· * _) (by omega)
      · omega
      · omega
  have hF_split :
      3 * (∑ m ∈ Finset.range (N + 1), S.faceCountOfSides m) +
        (∑ m ∈ Finset.Icc 4 N, (m - 3) * S.faceCountOfSides m) =
      ∑ m ∈ Finset.range (N + 1), m * S.faceCountOfSides m := by
    rw [Finset.mul_sum, ← sum_range_ite_ge 4 N, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases m with _ | _ | _ | _ | m
    · simp
    · simp [faceCountOfSides_eq_zero_of_lt_three hS (by omega : 1 < 3)]
    · simp [faceCountOfSides_eq_zero_of_lt_three hS (by omega : 2 < 3)]
    · split_ifs <;> omega
    · split_ifs
      · rw [← Nat.add_mul]
        exact congrArg (· * _) (by omega)
      · omega
  rw [← S.card_vertex_eq_sum_vertexCountOfMultiplicity hM,
    ← S.finsum_lineMultiplicity_eq_sum_mul_vertexCountOfMultiplicity hM,
    ← card_geomEdge_eq_finsum_lineMultiplicity hS] at hV_split
  rw [← S.card_face_eq_sum_faceCountOfSides hN,
    ← S.finsum_sides_eq_sum_mul_faceCountOfSides hN,
    S.finsum_sides_eq_two_mul_card_geomEdge hS.boundaryDarts_eq_empty] at hF_split
  have heuler := card_vertex_add_card_face_eq hS
  omega

/-- Melchior's cellular inequality: on a projective arrangement cellulation `S` with vertex line
multiplicities bounded by `M`,
$3 + \sum_{k=4}^M (k - 3) t_k(S) \le t_2(S)$. -/
theorem three_add_sum_le_vertexCountOfMultiplicity_two {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) {M : ℕ}
    (hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M) :
    3 + ∑ k ∈ Finset.Icc 4 M, (k - 3) * S.vertexCountOfMultiplicity k ≤
      S.vertexCountOfMultiplicity 2 := by
  classical
  cases nonempty_fintype S.Face
  let N : ℕ := Finset.univ.sup S.sides
  have hN : ∀ f : S.Face, S.sides f ≤ N := fun f ↦ Finset.le_sup (Finset.mem_univ f)
  have heq := melchior_eq hS hM hN
  omega

/-- Every projective arrangement cellulation has at least `3` ordinary (multiplicity-`2`)
vertices. -/
theorem three_le_vertexCountOfMultiplicity_two {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    3 ≤ S.vertexCountOfMultiplicity 2 := by
  classical
  cases nonempty_fintype S.graph.V
  let M : ℕ := Finset.univ.sup S.lineMultiplicity
  have hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M :=
    fun v ↦ Finset.le_sup (Finset.mem_univ v)
  have hle := three_add_sum_le_vertexCountOfMultiplicity_two hS hM
  omega

/-- Every projective arrangement cellulation has at least `3` vertices. -/
theorem three_le_card_vertex {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    3 ≤ Nat.card S.graph.V := by
  have h3 := three_le_vertexCountOfMultiplicity_two hS
  rw [vertexCountOfMultiplicity_def] at h3
  have hle : {v : S.graph.V | S.lineMultiplicity v = 2}.ncard ≤ Nat.card S.graph.V := by
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  omega

/-- Sharpness rigidity for Melchior's cellular inequality: on a projective arrangement cellulation
`S`, $t_2(S) = 3$ holds if and only if every vertex has line multiplicity at most `3` and every
face is a triangle (`S.sides f = 3`). -/
theorem vertexCountOfMultiplicity_two_eq_three_iff {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    S.vertexCountOfMultiplicity 2 = 3 ↔
      (∀ v : S.graph.V, S.lineMultiplicity v ≤ 3) ∧ ∀ f : S.Face, S.sides f = 3 := by
  classical
  cases nonempty_fintype S.graph.V
  cases nonempty_fintype S.Face
  let M : ℕ := Finset.univ.sup S.lineMultiplicity
  let N : ℕ := Finset.univ.sup S.sides
  have hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M :=
    fun v ↦ Finset.le_sup (Finset.mem_univ v)
  have hN : ∀ f : S.Face, S.sides f ≤ N := fun f ↦ Finset.le_sup (Finset.mem_univ f)
  rw [melchior_eq hS hM hN]
  have hzero_iff :
      3 + (∑ k ∈ Finset.Icc 4 M, (k - 3) * S.vertexCountOfMultiplicity k) +
          (∑ m ∈ Finset.Icc 4 N, (m - 3) * S.faceCountOfSides m) = 3 ↔
        (∑ k ∈ Finset.Icc 4 M, (k - 3) * S.vertexCountOfMultiplicity k) = 0 ∧
          (∑ m ∈ Finset.Icc 4 N, (m - 3) * S.faceCountOfSides m) = 0 := by
    omega
  rw [hzero_iff]
  simp_rw [vertexCountOfMultiplicity_def, PolygonalComplex.faceCountOfSides_def]
  rw [sum_Icc_sub_mul_ncard_eq_zero_iff S.lineMultiplicity hM 3,
    sum_Icc_sub_mul_ncard_eq_zero_iff S.sides hN 3]
  refine and_congr_right' (forall_congr' fun f ↦ ?_)
  have h3 := hS.three_le_sides f
  omega

/-- Levi's exact cellular triangle identity: on a projective arrangement cellulation `S` with
vertex line multiplicities bounded by `M` and face side counts bounded by `N`,
$p_3(S) = 4 + 2 \sum_{k=3}^M (k - 2) t_k(S) + \sum_{m=5}^N (m - 4) p_m(S)$. -/
theorem levi_triangle_eq {S : SurfaceModel.{u, v, w}} (hS : S.IsProjectiveArrangementCellulation)
    {M N : ℕ} (hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M)
    (hN : ∀ f : S.Face, S.sides f ≤ N) :
    S.faceCountOfSides 3 =
      4 + 2 * (∑ k ∈ Finset.Icc 3 M, (k - 2) * S.vertexCountOfMultiplicity k) +
        ∑ m ∈ Finset.Icc 5 N, (m - 4) * S.faceCountOfSides m := by
  obtain ⟨f₀⟩ := nonempty_face_of_cellulation hS
  have h3N : 3 ≤ N := (hS.three_le_sides f₀).trans (hN f₀)
  have h3sum : S.faceCountOfSides 3 =
      ∑ m ∈ Finset.range (N + 1), if m = 3 then S.faceCountOfSides m else 0 := by
    have h3mem : 3 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite_eq']
    split_ifs
    rfl
  have hV_split :
      4 * (∑ k ∈ Finset.range (M + 1), S.vertexCountOfMultiplicity k) +
        2 * (∑ k ∈ Finset.Icc 3 M, (k - 2) * S.vertexCountOfMultiplicity k) =
      2 * ∑ k ∈ Finset.range (M + 1), k * S.vertexCountOfMultiplicity k := by
    rw [Finset.mul_sum, ← sum_range_ite_ge 3 M, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | _ | _ | k
    · simp [vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by omega : 0 < 2)]
    · simp [vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by omega : 1 < 2)]
    · split_ifs <;> omega
    · split_ifs
      · rw [← mul_assoc, ← Nat.add_mul, ← mul_assoc]
        exact congrArg (· * _) (by omega)
      · omega
  have hF_split :
      4 * (∑ m ∈ Finset.range (N + 1), S.faceCountOfSides m) +
        (∑ m ∈ Finset.Icc 5 N, (m - 4) * S.faceCountOfSides m) =
      S.faceCountOfSides 3 + ∑ m ∈ Finset.range (N + 1), m * S.faceCountOfSides m := by
    rw [Finset.mul_sum, ← sum_range_ite_ge 5 N, ← Finset.sum_add_distrib, h3sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases m with _ | _ | _ | _ | _ | m
    · simp
    · simp [faceCountOfSides_eq_zero_of_lt_three hS (by omega : 1 < 3)]
    · simp [faceCountOfSides_eq_zero_of_lt_three hS (by omega : 2 < 3)]
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs
      · omega
      · rw [zero_add, ← Nat.add_mul]
        exact congrArg (· * _) (by omega)
      · omega
      · omega
  rw [← S.card_vertex_eq_sum_vertexCountOfMultiplicity hM,
    ← S.finsum_lineMultiplicity_eq_sum_mul_vertexCountOfMultiplicity hM,
    ← card_geomEdge_eq_finsum_lineMultiplicity hS] at hV_split
  rw [← S.card_face_eq_sum_faceCountOfSides hN,
    ← S.finsum_sides_eq_sum_mul_faceCountOfSides hN,
    S.finsum_sides_eq_two_mul_card_geomEdge hS.boundaryDarts_eq_empty] at hF_split
  have heuler := card_vertex_add_card_face_eq hS
  omega

/-- Levi's cellular triangle inequality: on a projective arrangement cellulation `S` with vertex
line multiplicities bounded by `M`,
$4 + 2 \sum_{k=3}^M (k - 2) t_k(S) \le p_3(S)$. -/
theorem four_add_two_mul_sum_le_faceCountOfSides_three {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) {M : ℕ}
    (hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M) :
    4 + 2 * ∑ k ∈ Finset.Icc 3 M, (k - 2) * S.vertexCountOfMultiplicity k ≤
      S.faceCountOfSides 3 := by
  classical
  cases nonempty_fintype S.Face
  let N : ℕ := Finset.univ.sup S.sides
  have hN : ∀ f : S.Face, S.sides f ≤ N := fun f ↦ Finset.le_sup (Finset.mem_univ f)
  have heq := levi_triangle_eq hS hM hN
  omega

/-- Every projective arrangement cellulation has at least `4` triangular (`3`-gonal) faces. -/
theorem four_le_faceCountOfSides_three {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    4 ≤ S.faceCountOfSides 3 := by
  classical
  cases nonempty_fintype S.graph.V
  let M : ℕ := Finset.univ.sup S.lineMultiplicity
  have hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M :=
    fun v ↦ Finset.le_sup (Finset.mem_univ v)
  have hle := four_add_two_mul_sum_le_faceCountOfSides_three hS hM
  omega

/-- Every projective arrangement cellulation has at least `4` faces. -/
theorem four_le_card_face {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    4 ≤ Nat.card S.Face := by
  have h4 := four_le_faceCountOfSides_three hS
  rw [PolygonalComplex.faceCountOfSides_def] at h4
  have hle : {f : S.Face | S.sides f = 3}.ncard ≤ Nat.card S.Face := by
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  omega

/-- Sharpness rigidity for Levi's triangle inequality: on a projective arrangement cellulation `S`,
$p_3(S) = 4$ holds if and only if every vertex has line multiplicity `2` and every face has at most
`4` sides. -/
theorem faceCountOfSides_three_eq_four_iff {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    S.faceCountOfSides 3 = 4 ↔
      (∀ v : S.graph.V, S.lineMultiplicity v = 2) ∧ ∀ f : S.Face, S.sides f ≤ 4 := by
  classical
  cases nonempty_fintype S.graph.V
  cases nonempty_fintype S.Face
  let M : ℕ := Finset.univ.sup S.lineMultiplicity
  let N : ℕ := Finset.univ.sup S.sides
  have hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M :=
    fun v ↦ Finset.le_sup (Finset.mem_univ v)
  have hN : ∀ f : S.Face, S.sides f ≤ N := fun f ↦ Finset.le_sup (Finset.mem_univ f)
  rw [levi_triangle_eq hS hM hN]
  have hzero_iff :
      4 + 2 * (∑ k ∈ Finset.Icc 3 M, (k - 2) * S.vertexCountOfMultiplicity k) +
          (∑ m ∈ Finset.Icc 5 N, (m - 4) * S.faceCountOfSides m) = 4 ↔
        (∑ k ∈ Finset.Icc 3 M, (k - 2) * S.vertexCountOfMultiplicity k) = 0 ∧
          (∑ m ∈ Finset.Icc 5 N, (m - 4) * S.faceCountOfSides m) = 0 := by
    omega
  rw [hzero_iff]
  simp_rw [vertexCountOfMultiplicity_def, PolygonalComplex.faceCountOfSides_def]
  rw [sum_Icc_sub_mul_ncard_eq_zero_iff S.lineMultiplicity hM 2,
    sum_Icc_sub_mul_ncard_eq_zero_iff S.sides hN 4]
  refine and_congr_left' (forall_congr' fun v ↦ ?_)
  have h2 := two_le_lineMultiplicity hS v
  omega

end CellularMelchiorAndLevi

end TauCeti.SurfaceModel

namespace LineArrangement

section TopologicalBridgeAndCellulation

variable {X : Type*} [TopologicalSpace X]

/-- Every topological line arrangement in a topological space `X` is an incidence line arrangement
in `X`. -/
theorem _root_.TopologicalSpace.IsTopologicalLineArrangement.isLineArrangement
    {𝒜 : Set (Set X)} (h : TopologicalSpace.IsTopologicalLineArrangement 𝒜) :
    IsLineArrangement 𝒜 := by
  rw [isLineArrangement_iff]
  exact fun _ hL₁ _ hL₂ hne ↦ h.existsUnique_inter hL₁ hL₂ hne

/-- The set of topological regions (connected components of the arrangement complement
$(\bigcup_{L \in \mathcal{A}} L)^c$) of a subset family `𝒜 : Set (Set X)`. -/
def regions (𝒜 : Set (Set X)) : Set (Set X) :=
  {R : Set X | ∃ x ∈ (⋃ L ∈ 𝒜, L)ᶜ, R = connectedComponentIn (⋃ L ∈ 𝒜, L)ᶜ x}

/-- Membership characterization for `LineArrangement.regions`. -/
@[grind =]
lemma mem_regions_iff {𝒜 : Set (Set X)} {R : Set X} :
    R ∈ regions 𝒜 ↔ ∃ x ∈ (⋃ L ∈ 𝒜, L)ᶜ, R = connectedComponentIn (⋃ L ∈ 𝒜, L)ᶜ x := Iff.rfl

/-- The set of topological open edges (connected components of $L \setminus V(\mathcal{A})$
across all $L \in \mathcal{A}$) of a subset family `𝒜 : Set (Set X)`. -/
def openEdges (𝒜 : Set (Set X)) : Set (Set X) :=
  {E : Set X | ∃ L ∈ 𝒜, ∃ x ∈ L \ vertices 𝒜, E = connectedComponentIn (L \ vertices 𝒜) x}

/-- Membership characterization for `LineArrangement.openEdges`. -/
@[grind =]
lemma mem_openEdges_iff {𝒜 : Set (Set X)} {E : Set X} :
    E ∈ openEdges 𝒜 ↔
      ∃ L ∈ 𝒜, ∃ x ∈ L \ vertices 𝒜, E = connectedComponentIn (L \ vertices 𝒜) x := Iff.rfl

/-- Combinatorial realization of the 1-skeleton and face boundaries of `𝒜` on a surface model `S`
via a vertex bijection `φ : ↥(vertices 𝒜) ≃ S.graph.V` and dart-to-line map `ℓ : S.graph.E → ↥𝒜`:
reversal invariance, looplessness, endpoint incidence, `2`-regularity per incident line,
connectivity of each pseudoline's edge subgraph, and face-boundary line injectivity. -/
def IsArrangementCellulationMap (𝒜 : Set (Set X)) (S : TauCeti.SurfaceModel.{u, v, w})
    (φ : ↥(vertices 𝒜) ≃ S.graph.V) (ℓ : S.graph.E → ↥𝒜) : Prop :=
  (∀ e : S.graph.E, ℓ (S.graph.rev e) = ℓ e) ∧
    (∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e) ∧
    (∀ e : S.graph.E, (φ.symm (S.graph.src e)).1 ∈ (ℓ e).1) ∧
    (∀ (p : ↥(vertices 𝒜)) (L : ↥𝒜), p.1 ∈ L.1 →
      Nat.card {e : S.graph.E // S.graph.src e = φ p ∧ ℓ e = L} = 2) ∧
    (∀ (L : ↥𝒜) (p q : ↥(vertices 𝒜)), p.1 ∈ L.1 → q.1 ∈ L.1 →
      Relation.ReflTransGen
        (fun u v ↦ ∃ e : S.graph.E, ℓ e = L ∧ S.graph.src e = u ∧ S.graph.tgt e = v)
        (φ p) (φ q)) ∧
    (∀ f : S.Face, Function.Injective fun i : Fin (S.sides f) ↦ ℓ (S.side f i))

omit [TopologicalSpace X] in
/-- Logical characterization of `LineArrangement.IsArrangementCellulationMap`. -/
@[grind =]
lemma isArrangementCellulationMap_iff {𝒜 : Set (Set X)} {S : TauCeti.SurfaceModel.{u, v, w}}
    {φ : ↥(vertices 𝒜) ≃ S.graph.V} {ℓ : S.graph.E → ↥𝒜} :
    IsArrangementCellulationMap 𝒜 S φ ℓ ↔
      (∀ e : S.graph.E, ℓ (S.graph.rev e) = ℓ e) ∧
        (∀ e : S.graph.E, S.graph.src e ≠ S.graph.tgt e) ∧
        (∀ e : S.graph.E, (φ.symm (S.graph.src e)).1 ∈ (ℓ e).1) ∧
        (∀ (p : ↥(vertices 𝒜)) (L : ↥𝒜), p.1 ∈ L.1 →
          Nat.card {e : S.graph.E // S.graph.src e = φ p ∧ ℓ e = L} = 2) ∧
        (∀ (L : ↥𝒜) (p q : ↥(vertices 𝒜)), p.1 ∈ L.1 → q.1 ∈ L.1 →
          Relation.ReflTransGen
            (fun u v ↦ ∃ e : S.graph.E, ℓ e = L ∧ S.graph.src e = u ∧ S.graph.tgt e = v)
            (φ p) (φ q)) ∧
        (∀ f : S.Face, Function.Injective fun i : Fin (S.sides f) ↦ ℓ (S.side f i)) := Iff.rfl

omit [TopologicalSpace X] in
/-- Vertex multiplicity preservation is *derived* (not assumed) from the 1-skeleton incidence and
`2`-regularity axioms of `IsArrangementCellulationMap`. -/
theorem IsArrangementCellulationMap.lineMultiplicity_eq_multiplicity {𝒜 : Set (Set X)}
    {S : TauCeti.SurfaceModel.{u, v, w}} {φ : ↥(vertices 𝒜) ≃ S.graph.V} {ℓ : S.graph.E → ↥𝒜}
    (hS : S.IsProjectiveArrangementCellulation) (hmap : IsArrangementCellulationMap 𝒜 S φ ℓ)
    (p : ↥(vertices 𝒜)) :
    S.lineMultiplicity (φ p) = multiplicity 𝒜 p.1 := by
  classical
  let outDarts := {e : S.graph.E // S.graph.src e = φ p}
  let incLines := {L : ↥𝒜 // p.1 ∈ L.1}
  let proj : outDarts → incLines := fun e ↦
    ⟨ℓ e.1, by have h := hmap.2.2.1 e.1; rw [e.2, φ.symm_apply_apply] at h; exact h⟩
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨L, hL⟩
    have hcard := hmap.2.2.2.1 p L hL
    obtain ⟨⟨e, hsrc, hl⟩⟩ := (Nat.card_pos_iff.mp (hcard.symm ▸ Nat.two_pos)).1
    exact ⟨⟨e, hsrc⟩, Subtype.ext hl⟩
  have : Finite incLines := Finite.of_surjective proj hproj_surj
  have : Fintype incLines := Fintype.ofFinite incLines
  have : ∀ L : incLines, Fintype {e : S.graph.E // S.graph.src e = φ p ∧ ℓ e = L.1} :=
    fun _ ↦ Fintype.ofFinite _
  let eSigma : outDarts ≃ Σ L : incLines, {e : S.graph.E // S.graph.src e = φ p ∧ ℓ e = L.1} :=
    { toFun := fun e ↦ ⟨proj e, ⟨e.1, e.2, rfl⟩⟩
      invFun := fun x ↦ ⟨x.2.1, x.2.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨⟨L, hL⟩, ⟨e, hsrc, hl⟩⟩; dsimp only at hl; subst hl; rfl }
  have hdeg : S.graph.vertexDegree (φ p) = 2 * Nat.card incLines := by
    rw [S.graph.vertexDegree_def, Nat.card_congr eSigma, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    have hfib : ∀ L : incLines,
        Fintype.card {e : S.graph.E // S.graph.src e = φ p ∧ ℓ e = L.1} = 2 := fun L ↦ by
      rw [← Nat.card_eq_fintype_card]; exact hmap.2.2.2.1 p L.1 L.2
    simp_rw [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    omega
  have hmul : multiplicity 𝒜 p.1 = Nat.card incLines := by
    rw [multiplicity_def, ← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun L ↦ ⟨⟨L.1, L.2.1⟩, L.2.2⟩
        invFun := fun L ↦ ⟨L.1.1, L.1.2, L.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have h2 := S.two_mul_lineMultiplicity hS (φ p)
  omega

/-- A surface model `S` is a *projective cellulation* of a subset family `𝒜 : Set (Set X)` if `𝒜`
is a topological line arrangement in `X`, `S` is a projective arrangement cellulation, and there
exist a vertex bijection `φ : ↥(vertices 𝒜) ≃ S.graph.V` and a dart-to-line labeling
`ℓ : S.graph.E → ↥𝒜` realizing the 1-skeleton, connected `2`-regular pseudoline cycles, and
face-boundary line injectivity of `𝒜` (`IsArrangementCellulationMap 𝒜 S φ ℓ`). -/
def HasProjectiveCellulation (𝒜 : Set (Set X)) (S : TauCeti.SurfaceModel.{u, v, w}) : Prop :=
  TopologicalSpace.IsTopologicalLineArrangement 𝒜 ∧
    S.IsProjectiveArrangementCellulation ∧
    ∃ (φ : ↥(vertices 𝒜) ≃ S.graph.V) (ℓ : S.graph.E → ↥𝒜),
      IsArrangementCellulationMap 𝒜 S φ ℓ

/-- Definitional equality for `LineArrangement.HasProjectiveCellulation`. -/
lemma hasProjectiveCellulation_def (𝒜 : Set (Set X)) (S : TauCeti.SurfaceModel.{u, v, w}) :
    HasProjectiveCellulation 𝒜 S =
      (TopologicalSpace.IsTopologicalLineArrangement 𝒜 ∧
        S.IsProjectiveArrangementCellulation ∧
        ∃ (φ : ↥(vertices 𝒜) ≃ S.graph.V) (ℓ : S.graph.E → ↥𝒜),
          IsArrangementCellulationMap 𝒜 S φ ℓ) := (rfl)

/-- Logical characterization of `LineArrangement.HasProjectiveCellulation`. -/
@[grind =]
lemma hasProjectiveCellulation_iff {𝒜 : Set (Set X)} {S : TauCeti.SurfaceModel.{u, v, w}} :
    HasProjectiveCellulation 𝒜 S ↔
      TopologicalSpace.IsTopologicalLineArrangement 𝒜 ∧
        S.IsProjectiveArrangementCellulation ∧
        ∃ (φ : ↥(vertices 𝒜) ≃ S.graph.V) (ℓ : S.graph.E → ↥𝒜),
          IsArrangementCellulationMap 𝒜 S φ ℓ := Iff.rfl

/-- Every family admitting a projective cellulation is a topological line arrangement. -/
lemma HasProjectiveCellulation.isTopologicalLineArrangement {𝒜 : Set (Set X)}
    {S : TauCeti.SurfaceModel.{u, v, w}} (hcell : HasProjectiveCellulation 𝒜 S) :
    TopologicalSpace.IsTopologicalLineArrangement 𝒜 := hcell.1

/-- Every family admitting a projective cellulation is an incidence line arrangement. -/
lemma HasProjectiveCellulation.isLineArrangement {𝒜 : Set (Set X)}
    {S : TauCeti.SurfaceModel.{u, v, w}} (hcell : HasProjectiveCellulation 𝒜 S) :
    IsLineArrangement 𝒜 := hcell.isTopologicalLineArrangement.isLineArrangement

/-- The surface model of a projective cellulation is a projective arrangement cellulation. -/
lemma HasProjectiveCellulation.isProjectiveArrangementCellulation {𝒜 : Set (Set X)}
    {S : TauCeti.SurfaceModel.{u, v, w}} (hcell : HasProjectiveCellulation 𝒜 S) :
    S.IsProjectiveArrangementCellulation := hcell.2.1

/-- Every projective cellulation induces a multiplicity-preserving vertex bijection
`φ : ↥(vertices 𝒜) ≃ S.graph.V`, derived from its 1-skeleton incidence and `2`-regularity. -/
theorem HasProjectiveCellulation.exists_vertexEquiv_lineMultiplicity {𝒜 : Set (Set X)}
    {S : TauCeti.SurfaceModel.{u, v, w}} (hcell : HasProjectiveCellulation 𝒜 S) :
    ∃ φ : ↥(vertices 𝒜) ≃ S.graph.V,
      ∀ p : ↥(vertices 𝒜), S.lineMultiplicity (φ p) = multiplicity 𝒜 p.1 := by
  obtain ⟨φ, ℓ, hmap⟩ := hcell.2.2
  exact ⟨φ, hmap.lineMultiplicity_eq_multiplicity hcell.isProjectiveArrangementCellulation⟩

/-- Every topological line arrangement admitting a projective cellulation is automatically
finite. -/
theorem HasProjectiveCellulation.finite {𝒜 : Set (Set X)}
    {S : TauCeti.SurfaceModel.{u, v, w}} (hcell : HasProjectiveCellulation 𝒜 S) :
    𝒜.Finite := by
  obtain ⟨φ, ℓ, hmap⟩ := hcell.2.2
  have hV3 : 3 ≤ (vertices 𝒜).ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr φ]
    exact TauCeti.SurfaceModel.three_le_card_vertex hcell.isProjectiveArrangementCellulation
  obtain ⟨p₀, hp₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (vertices 𝒜).ncard ≠ 0)
  obtain ⟨L₁, hL₁, L₂, hL₂, hne12, -, -⟩ := mem_vertices_iff.mp hp₀
  have hℓ_surj : Function.Surjective ℓ := by
    intro L
    have hother : ∃ M ∈ 𝒜, M ≠ L.1 := by
      by_cases h : L₁ = L.1
      · exact ⟨L₂, hL₂, fun heq ↦ hne12 (h.trans heq.symm)⟩
      · exact ⟨L₁, hL₁, h⟩
    obtain ⟨M, hM, hML⟩ := hother
    obtain ⟨p, ⟨hpM, hpL⟩, -⟩ :=
      hcell.isTopologicalLineArrangement.existsUnique_inter hM L.2 hML
    have hpV : p ∈ vertices 𝒜 := mem_vertices_iff.mpr ⟨M, hM, L.1, L.2, hML, hpM, hpL⟩
    have hcard := hmap.2.2.2.1 ⟨p, hpV⟩ L hpL
    obtain ⟨⟨e, -, heL⟩⟩ := (Nat.card_pos_iff.mp (hcard.symm ▸ Nat.two_pos)).1
    exact ⟨e, heL⟩
  exact Set.finite_coe_iff.mp (Finite.of_surjective ℓ hℓ_surj)

/-- Every face of a projective cellulation `S` of `𝒜` has at most `𝒜.ncard` sides. -/
theorem HasProjectiveCellulation.sides_le_ncard {𝒜 : Set (Set X)}
    {S : TauCeti.SurfaceModel.{u, v, w}} (hcell : HasProjectiveCellulation 𝒜 S) (f : S.Face) :
    S.sides f ≤ 𝒜.ncard := by
  have : Finite ↥𝒜 := Set.finite_coe_iff.mpr hcell.finite
  obtain ⟨_, ℓ, hmap⟩ := hcell.2.2
  have hle := Nat.card_le_card_of_injective _ (hmap.2.2.2.2.2 f)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at hle
  exact hle

/-- A surface model `S` is a *topological projective cellulation* of `𝒜 : Set (Set X)` if, in
addition to being a combinatorial projective cellulation via `(φ, ℓ)`, its geometric edges and
faces biject onto `openEdges 𝒜` and `regions 𝒜` with exact open-edge closures and region
frontiers. -/
def HasTopologicalProjectiveCellulation (𝒜 : Set (Set X))
    (S : TauCeti.SurfaceModel.{u, v, w}) : Prop :=
  TopologicalSpace.IsTopologicalLineArrangement 𝒜 ∧
    S.IsProjectiveArrangementCellulation ∧
    ∃ (φ : ↥(vertices 𝒜) ≃ S.graph.V) (ℓ : S.graph.E → ↥𝒜)
      (ψE : S.graph.GeomEdge ≃ ↥(openEdges 𝒜)) (ψF : S.Face ≃ ↥(regions 𝒜)),
      IsArrangementCellulationMap 𝒜 S φ ℓ ∧
        (∀ e : S.graph.E,
          (ψE (S.graph.toGeomEdge e)).1 ⊆ (ℓ e).1 \ vertices 𝒜 ∧
          closure (ψE (S.graph.toGeomEdge e)).1 =
            (ψE (S.graph.toGeomEdge e)).1 ∪
              {(φ.symm (S.graph.src e)).1, (φ.symm (S.graph.tgt e)).1}) ∧
        (∀ f : S.Face,
          frontier (ψF f).1 =
            ⋃ i : Fin (S.sides f), closure (ψE (S.graph.toGeomEdge (S.side f i))).1)

/-- Logical characterization of `LineArrangement.HasTopologicalProjectiveCellulation`. -/
@[grind =]
lemma hasTopologicalProjectiveCellulation_iff {𝒜 : Set (Set X)}
    {S : TauCeti.SurfaceModel.{u, v, w}} :
    HasTopologicalProjectiveCellulation 𝒜 S ↔
      TopologicalSpace.IsTopologicalLineArrangement 𝒜 ∧
        S.IsProjectiveArrangementCellulation ∧
        ∃ (φ : ↥(vertices 𝒜) ≃ S.graph.V) (ℓ : S.graph.E → ↥𝒜)
          (ψE : S.graph.GeomEdge ≃ ↥(openEdges 𝒜)) (ψF : S.Face ≃ ↥(regions 𝒜)),
          IsArrangementCellulationMap 𝒜 S φ ℓ ∧
            (∀ e : S.graph.E,
              (ψE (S.graph.toGeomEdge e)).1 ⊆ (ℓ e).1 \ vertices 𝒜 ∧
              closure (ψE (S.graph.toGeomEdge e)).1 =
                (ψE (S.graph.toGeomEdge e)).1 ∪
                  {(φ.symm (S.graph.src e)).1, (φ.symm (S.graph.tgt e)).1}) ∧
            (∀ f : S.Face,
              frontier (ψF f).1 =
                ⋃ i : Fin (S.sides f), closure (ψE (S.graph.toGeomEdge (S.side f i))).1) :=
  Iff.rfl

/-- Every topological projective cellulation is in particular a combinatorial projective
cellulation. -/
theorem HasTopologicalProjectiveCellulation.hasProjectiveCellulation {𝒜 : Set (Set X)}
    {S : TauCeti.SurfaceModel.{u, v, w}} (htop : HasTopologicalProjectiveCellulation 𝒜 S) :
    HasProjectiveCellulation 𝒜 S := by
  obtain ⟨h𝒜, hS, φ, ℓ, -, -, hmap, -, -⟩ := htop
  exact ⟨h𝒜, hS, φ, ℓ, hmap⟩

end TopologicalBridgeAndCellulation

section CellulationTransfer

variable {X : Type*} [TopologicalSpace X]
  {𝒜 : Set (Set X)} {S : TauCeti.SurfaceModel.{u, v, w}}

private lemma finsum_mem_vertices_eq_finsum_vertex (hcell : HasProjectiveCellulation 𝒜 S)
    (F : ℕ → ℕ) :
    (∑ᶠ p ∈ vertices 𝒜, F (multiplicity 𝒜 p)) = ∑ᶠ v : S.graph.V, F (S.lineMultiplicity v) := by
  obtain ⟨φ, hφ⟩ := hcell.exists_vertexEquiv_lineMultiplicity
  let g : S.graph.V → X := fun v ↦ (φ.symm v).1
  have hg_inj : Function.Injective g := Subtype.val_injective.comp φ.symm.injective
  have hrange : Set.range g = vertices 𝒜 := by
    ext p
    simp only [g, Set.mem_range]
    exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ (φ.symm v).2, fun hp ↦ ⟨φ ⟨p, hp⟩, by simp⟩⟩
  rw [← hrange, finsum_mem_range hg_inj]
  refine finsum_congr fun v ↦ ?_
  have hv := hφ (φ.symm v)
  rw [φ.apply_symm_apply] at hv
  rw [← hv]

/-- If `S` is a projective cellulation of `𝒜`, then `(vertices 𝒜).ncard = Nat.card S.graph.V`. -/
theorem ncard_vertices_eq_card_vertex (hcell : HasProjectiveCellulation 𝒜 S) :
    (vertices 𝒜).ncard = Nat.card S.graph.V := by
  obtain ⟨φ, -⟩ := hcell.exists_vertexEquiv_lineMultiplicity
  rw [← Nat.card_coe_set_eq, Nat.card_congr φ]

/-- Every topological line arrangement admitting a projective cellulation has at least `3`
vertices. -/
theorem three_le_ncard_vertices_of_hasProjectiveCellulation
    (hcell : HasProjectiveCellulation 𝒜 S) :
    3 ≤ (vertices 𝒜).ncard := by
  rw [ncard_vertices_eq_card_vertex hcell]
  exact TauCeti.SurfaceModel.three_le_card_vertex hcell.isProjectiveArrangementCellulation

/-- A projective cellulation `S` of `𝒜` identifies the combinatorial multiplicity counts
`pointCountOfMultiplicity 𝒜 k` with the cellular vertex multiplicity counts
`S.vertexCountOfMultiplicity k` for every `k : ℕ`. -/
theorem pointCountOfMultiplicity_eq_vertexCountOfMultiplicity
    (hcell : HasProjectiveCellulation 𝒜 S) (k : ℕ) :
    pointCountOfMultiplicity 𝒜 k = S.vertexCountOfMultiplicity k := by
  obtain ⟨φ, hφ⟩ := hcell.exists_vertexEquiv_lineMultiplicity
  rw [pointCountOfMultiplicity_def, S.vertexCountOfMultiplicity_def, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  let eqv : ↥(verticesOfMultiplicity 𝒜 k) ≃ ↥{v : S.graph.V | S.lineMultiplicity v = k} :=
    { toFun := fun p ↦
        ⟨φ ⟨p.1, (mem_verticesOfMultiplicity_iff.mp p.2).1⟩, by
          rw [Set.mem_ofPred_eq, hφ ⟨p.1, (mem_verticesOfMultiplicity_iff.mp p.2).1⟩,
            (mem_verticesOfMultiplicity_iff.mp p.2).2]⟩
      invFun := fun v ↦
        ⟨(φ.symm v.1).1, mem_verticesOfMultiplicity_iff.mpr
          ⟨(φ.symm v.1).2, by
            have hv := hφ (φ.symm v.1)
            rw [φ.apply_symm_apply] at hv
            exact hv.symm.trans v.2⟩⟩
      left_inv := fun p ↦ by simp
      right_inv := fun v ↦ by simp }
  exact Nat.card_congr eqv

/-- Every finite topological line arrangement admitting a projective cellulation contains at least
`3` pseudolines. -/
theorem three_le_ncard_of_hasProjectiveCellulation (hfin : 𝒜.Finite)
    (hcell : HasProjectiveCellulation 𝒜 S) :
    3 ≤ 𝒜.ncard := by
  have hV := three_le_ncard_vertices_of_hasProjectiveCellulation hcell
  have hch := ncard_vertices_le_choose_two hfin hcell.isLineArrangement
  by_contra! hlt
  have hle2 : 𝒜.ncard ≤ 2 := by omega
  have hch2 : 𝒜.ncard.choose 2 ≤ (2 : ℕ).choose 2 := Nat.choose_le_choose 2 hle2
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  omega

/-- No topological line arrangement admitting a projective cellulation is a pencil. -/
theorem not_isPencil_of_hasProjectiveCellulation (hcell : HasProjectiveCellulation 𝒜 S) :
    ¬ IsPencil 𝒜 := by
  intro hpencil
  rw [isPencil_iff] at hpencil
  obtain ⟨q, hq⟩ := hpencil
  have hsub : vertices 𝒜 ⊆ {q} := by
    intro p hp
    rw [mem_vertices_iff] at hp
    obtain ⟨L₁, h₁, L₂, h₂, hne, hp₁, hp₂⟩ := hp
    obtain ⟨_, -, huniq⟩ := isLineArrangement_iff.mp hcell.isLineArrangement L₁ h₁ L₂ h₂ hne
    exact Set.mem_singleton_iff.mpr
      ((huniq p ⟨hp₁, hp₂⟩).trans (huniq q ⟨hq L₁ h₁, hq L₂ h₂⟩).symm)
  have hle : (vertices 𝒜).ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard hsub (Set.finite_singleton q)
  have h3 := three_le_ncard_vertices_of_hasProjectiveCellulation hcell
  omega

/-- Dual De Bruijn–Erdős bound for cellulated arrangements: for any finite topological line
arrangement `𝒜` admitting a projective cellulation `S`, `𝒜.ncard ≤ (vertices 𝒜).ncard`. -/
theorem ncard_le_ncard_vertices_of_hasProjectiveCellulation (hfin : 𝒜.Finite)
    (hcell : HasProjectiveCellulation 𝒜 S) :
    𝒜.ncard ≤ (vertices 𝒜).ncard := by
  have h3 := three_le_ncard_of_hasProjectiveCellulation hfin hcell
  exact ncard_le_ncard_vertices_of_not_isPencil hfin hcell.isLineArrangement (by omega)
    (not_isPencil_of_hasProjectiveCellulation hcell)

/-- Simplicial multiplicity-sum bound for a topological line arrangement `𝒜` admitting a projective
cellulation `S`:
$\sum_{p \in V(\mathcal{A})} r_{\mathcal{A}}(p) + 3 \le 3 |V(\mathcal{A})|$. -/
theorem finsum_multiplicity_add_three_le_three_mul_ncard_vertices
    (hcell : HasProjectiveCellulation 𝒜 S) :
    (∑ᶠ p ∈ vertices 𝒜, multiplicity 𝒜 p) + 3 ≤ 3 * (vertices 𝒜).ncard := by
  rw [finsum_mem_vertices_eq_finsum_vertex hcell fun k ↦ k, ncard_vertices_eq_card_vertex hcell]
  exact TauCeti.SurfaceModel.finsum_lineMultiplicity_add_three_le_three_mul_card_vertex
    hcell.isProjectiveArrangementCellulation

/-- Melchior's inequality for a finite topological line arrangement `𝒜` admitting a projective
cellulation `S`:
$3 + \sum_{k=4}^{|\mathcal{A}|} (k - 3) t_k(\mathcal{A}) \le t_2(\mathcal{A})$. -/
theorem melchior_inequality (hfin : 𝒜.Finite) (hcell : HasProjectiveCellulation 𝒜 S) :
    3 + ∑ k ∈ Finset.Icc 4 𝒜.ncard, (k - 3) * pointCountOfMultiplicity 𝒜 k ≤
      pointCountOfMultiplicity 𝒜 2 := by
  obtain ⟨φ, hφ⟩ := hcell.exists_vertexEquiv_lineMultiplicity
  have hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ 𝒜.ncard := fun v ↦ by
    have hv := hφ (φ.symm v)
    rw [φ.apply_symm_apply] at hv
    rw [hv]
    exact multiplicity_le_ncard hfin _
  have hle := TauCeti.SurfaceModel.three_add_sum_le_vertexCountOfMultiplicity_two
    hcell.isProjectiveArrangementCellulation hM
  simp_rw [pointCountOfMultiplicity_eq_vertexCountOfMultiplicity hcell]
  exact hle

/-- Every topological line arrangement admitting a projective cellulation has at least `3` ordinary
intersection points (`3 ≤ pointCountOfMultiplicity 𝒜 2`). -/
theorem three_le_pointCountOfMultiplicity_two (hcell : HasProjectiveCellulation 𝒜 S) :
    3 ≤ pointCountOfMultiplicity 𝒜 2 := by
  rw [pointCountOfMultiplicity_eq_vertexCountOfMultiplicity hcell 2]
  exact TauCeti.SurfaceModel.three_le_vertexCountOfMultiplicity_two
    hcell.isProjectiveArrangementCellulation

/-- Quantitative Sylvester–Gallai bound for topological line arrangements admitting a projective
cellulation: `3 ≤ (ordinaryVertices 𝒜).ncard`. -/
theorem three_le_ncard_ordinaryVertices_of_hasProjectiveCellulation
    (hcell : HasProjectiveCellulation 𝒜 S) :
    3 ≤ (ordinaryVertices 𝒜).ncard := by
  rw [ncard_ordinaryVertices_eq]
  exact three_le_pointCountOfMultiplicity_two hcell

/-- Topological Sylvester–Gallai theorem: every topological line arrangement admitting a projective
cellulation possesses an ordinary (multiplicity-`2`) intersection vertex. -/
theorem ordinaryVertices_nonempty_of_hasProjectiveCellulation
    (hcell : HasProjectiveCellulation 𝒜 S) :
    (ordinaryVertices 𝒜).Nonempty := by
  have h3 := three_le_ncard_ordinaryVertices_of_hasProjectiveCellulation hcell
  exact Set.nonempty_of_ncard_ne_zero (by omega)

/-- Roberts–Zaslavsky region count formula over vertices: for any topological line arrangement `𝒜`
admitting a projective cellulation `S`,
$|F(S)| = 1 + \sum_{p \in V(\mathcal{A})} (r_{\mathcal{A}}(p) - 1)$. -/
theorem card_face_eq_one_add_finsum_multiplicity_sub_one_of_hasProjectiveCellulation
    (hcell : HasProjectiveCellulation 𝒜 S) :
    Nat.card S.Face = 1 + ∑ᶠ p ∈ vertices 𝒜, (multiplicity 𝒜 p - 1) := by
  rw [TauCeti.SurfaceModel.card_face_eq_one_add_finsum_lineMultiplicity_sub_one
      hcell.isProjectiveArrangementCellulation,
    finsum_mem_vertices_eq_finsum_vertex hcell (· - 1)]

/-- Stratified Roberts–Zaslavsky region count formula: for any finite topological line arrangement
`𝒜` admitting a projective cellulation `S`,
$|F(S)| = 1 + \sum_{k=2}^{|\mathcal{A}|} (k - 1) t_k(\mathcal{A})$. -/
theorem card_face_eq_one_add_sum_pointCountOfMultiplicity (hfin : 𝒜.Finite)
    (hcell : HasProjectiveCellulation 𝒜 S) :
    Nat.card S.Face =
      1 + ∑ k ∈ Finset.Icc 2 𝒜.ncard, (k - 1) * pointCountOfMultiplicity 𝒜 k := by
  have hS := hcell.isProjectiveArrangementCellulation
  obtain ⟨φ, hφ⟩ := hcell.exists_vertexEquiv_lineMultiplicity
  have hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ 𝒜.ncard := fun v ↦ by
    have hv := hφ (φ.symm v)
    rw [φ.apply_symm_apply] at hv
    rw [hv]
    exact multiplicity_le_ncard hfin _
  have hsplit :
      (∑ k ∈ Finset.range (𝒜.ncard + 1), S.vertexCountOfMultiplicity k) +
        (∑ k ∈ Finset.Icc 2 𝒜.ncard, (k - 1) * S.vertexCountOfMultiplicity k) =
      ∑ k ∈ Finset.range (𝒜.ncard + 1), k * S.vertexCountOfMultiplicity k := by
    rw [← sum_range_ite_ge 2 𝒜.ncard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | _ | k
    · simp [TauCeti.SurfaceModel.vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by omega : 0 < 2)]
    · simp [TauCeti.SurfaceModel.vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by omega : 1 < 2)]
    · split_ifs
      · nth_rw 1 [← one_mul (S.vertexCountOfMultiplicity (k + 2))]
        rw [← Nat.add_mul]
        exact congrArg (· * _) (by omega)
      · omega
  rw [← S.card_vertex_eq_sum_vertexCountOfMultiplicity hM,
    ← S.finsum_lineMultiplicity_eq_sum_mul_vertexCountOfMultiplicity hM,
    ← TauCeti.SurfaceModel.card_geomEdge_eq_finsum_lineMultiplicity hS] at hsplit
  have heuler : (Nat.card S.graph.V : ℤ) - Nat.card S.graph.GeomEdge + Nat.card S.Face = 1 :=
    S.eulerChar_def.symm.trans hS.eulerChar_eq_one
  simp_rw [pointCountOfMultiplicity_eq_vertexCountOfMultiplicity hcell]
  omega

/-- Simple Roberts–Zaslavsky region count formula: if a finite simple topological line arrangement
`𝒜` admits a projective cellulation `S`, then $|F(S)| = 1 + \binom{|\mathcal{A}|}{2}$. -/
theorem card_face_eq_one_add_choose_two_of_isSimple (hfin : 𝒜.Finite)
    (hcell : HasProjectiveCellulation 𝒜 S) (hsimple : IsSimple 𝒜) :
    Nat.card S.Face = 1 + 𝒜.ncard.choose 2 := by
  have hV : (vertices 𝒜).Finite := finite_vertices hfin hcell.isLineArrangement
  rw [card_face_eq_one_add_finsum_multiplicity_sub_one_of_hasProjectiveCellulation hcell]
  have hcongr : (∑ᶠ p ∈ vertices 𝒜, (multiplicity 𝒜 p - 1)) = ∑ᶠ _ ∈ vertices 𝒜, 1 :=
    finsum_mem_congr rfl fun p hp ↦ by rw [hsimple.multiplicity_eq_two hp]
  rw [hcongr, finsum_mem_eq_finite_toFinset_sum _ hV, Finset.sum_const, smul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card _ hV,
    (isSimple_iff_ncard_vertices_eq_choose_two hfin hcell.isLineArrangement).mp hsimple]

/-- In a topological projective cellulation `S` of `𝒜`, the number of topological open edges equals
the number of geometric edges of `S`. -/
theorem ncard_openEdges_eq_card_geomEdge (htop : HasTopologicalProjectiveCellulation 𝒜 S) :
    (openEdges 𝒜).ncard = Nat.card S.graph.GeomEdge := by
  obtain ⟨-, -, -, -, ψE, -, -, -, -⟩ := htop
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr ψE]

/-- In a topological projective cellulation `S` of `𝒜`, the number of topological complement regions
equals the number of polygonal faces of `S`. -/
theorem ncard_regions_eq_card_face (htop : HasTopologicalProjectiveCellulation 𝒜 S) :
    (regions 𝒜).ncard = Nat.card S.Face := by
  obtain ⟨-, -, -, -, -, ψF, -, -, -⟩ := htop
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr ψF]

/-- Topological Euler formula for a topological line arrangement admitting a topological projective
cellulation: $|V(\mathcal{A})| - |E(\mathcal{A})| + |R(\mathcal{A})| = 1$. -/
theorem euler_characteristic_of_hasTopologicalProjectiveCellulation
    (htop : HasTopologicalProjectiveCellulation 𝒜 S) :
    ((vertices 𝒜).ncard : ℤ) - (openEdges 𝒜).ncard + (regions 𝒜).ncard = 1 := by
  rw [ncard_vertices_eq_card_vertex htop.hasProjectiveCellulation,
    ncard_openEdges_eq_card_geomEdge htop, ncard_regions_eq_card_face htop]
  exact S.eulerChar_def.symm.trans
    htop.hasProjectiveCellulation.isProjectiveArrangementCellulation.eulerChar_eq_one

/-- Every topological line arrangement admitting a topological projective cellulation decomposes
its complement into at least `4` connected regions. -/
theorem four_le_ncard_regions_of_hasTopologicalProjectiveCellulation
    (htop : HasTopologicalProjectiveCellulation 𝒜 S) :
    4 ≤ (regions 𝒜).ncard := by
  rw [ncard_regions_eq_card_face htop]
  exact TauCeti.SurfaceModel.four_le_card_face
    htop.hasProjectiveCellulation.isProjectiveArrangementCellulation

/-- Topological Roberts–Zaslavsky region count formula over vertices: for any topological line
arrangement `𝒜` admitting a topological projective cellulation `S`,
$|R(\mathcal{A})| = 1 + \sum_{p \in V(\mathcal{A})} (r_{\mathcal{A}}(p) - 1)$. -/
theorem ncard_regions_eq_one_add_finsum_multiplicity_sub_one
    (htop : HasTopologicalProjectiveCellulation 𝒜 S) :
    (regions 𝒜).ncard = 1 + ∑ᶠ p ∈ vertices 𝒜, (multiplicity 𝒜 p - 1) := by
  rw [ncard_regions_eq_card_face htop]
  exact card_face_eq_one_add_finsum_multiplicity_sub_one_of_hasProjectiveCellulation
    htop.hasProjectiveCellulation

/-- Stratified topological Roberts–Zaslavsky region count formula: for any topological line
arrangement `𝒜` admitting a topological projective cellulation `S`,
$|R(\mathcal{A})| = 1 + \sum_{k=2}^{|\mathcal{A}|} (k - 1) t_k(\mathcal{A})$. -/
theorem ncard_regions_eq_one_add_sum_pointCountOfMultiplicity
    (htop : HasTopologicalProjectiveCellulation 𝒜 S) :
    (regions 𝒜).ncard =
      1 + ∑ k ∈ Finset.Icc 2 𝒜.ncard, (k - 1) * pointCountOfMultiplicity 𝒜 k := by
  rw [ncard_regions_eq_card_face htop]
  exact card_face_eq_one_add_sum_pointCountOfMultiplicity htop.hasProjectiveCellulation.finite
    htop.hasProjectiveCellulation

/-- Simple topological Roberts–Zaslavsky region count formula: for any simple topological line
arrangement `𝒜` admitting a topological projective cellulation `S`,
$|R(\mathcal{A})| = 1 + \binom{|\mathcal{A}|}{2}$. -/
theorem ncard_regions_eq_one_add_choose_two_of_isSimple
    (htop : HasTopologicalProjectiveCellulation 𝒜 S) (hsimple : IsSimple 𝒜) :
    (regions 𝒜).ncard = 1 + 𝒜.ncard.choose 2 := by
  rw [ncard_regions_eq_card_face htop]
  exact card_face_eq_one_add_choose_two_of_isSimple htop.hasProjectiveCellulation.finite
    htop.hasProjectiveCellulation hsimple

end CellulationTransfer

section CoordinateTriangleArrangement

/-- The `i`-th standard coordinate point `[e_i]` in the real projective plane
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ (`e_0 = [1:0:0]`, `e_1 = [0:1:0]`, `e_2 = [0:0:1]`). -/
noncomputable def coordinatePoint (i : Fin 3) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (Pi.single i 1) (by simp)

/-- Definitional equality for `LineArrangement.coordinatePoint`. -/
lemma coordinatePoint_def (i : Fin 3) :
    coordinatePoint i = Projectivization.mk ℝ (Pi.single i 1) (by simp) := (rfl)

/-- The coordinate-point map `i ↦ coordinatePoint i` on `Fin 3` is injective. -/
theorem coordinatePoint_injective : Function.Injective coordinatePoint :=
  Projectivization.mk_single_injective

/-- Two coordinate points in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ coincide if and only if their
indices in `Fin 3` coincide. -/
@[simp, grind =]
lemma coordinatePoint_eq_iff {i j : Fin 3} :
    coordinatePoint i = coordinatePoint j ↔ i = j :=
  coordinatePoint_injective.eq_iff

/-- Two standard coordinate points in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ are orthogonal if and
only if their indices in `Fin 3` are distinct. -/
@[simp, grind =]
lemma coordinatePoint_orthogonal_iff {i j : Fin 3} :
    (coordinatePoint i).orthogonal (coordinatePoint j) ↔ i ≠ j := by
  rw [coordinatePoint_def, coordinatePoint_def, Projectivization.orthogonal_mk, dotProduct,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

/-- The coordinate point `coordinatePoint i` lies on the orthogonal projective line
`Projectivization.orthogonalLine (coordinatePoint j)` if and only if `i ≠ j`. -/
lemma coordinatePoint_mem_orthogonalLine_iff {i j : Fin 3} :
    coordinatePoint i ∈ Projectivization.orthogonalLine (coordinatePoint j) ↔ i ≠ j := by
  rw [Projectivization.mem_orthogonalLine_iff, coordinatePoint_orthogonal_iff]

/-- The coordinate-line triangle arrangement
$\mathcal{T}_{\mathbb{R}} = \{\ell(e_0), \ell(e_1), \ell(e_2)\}$ in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$. -/
noncomputable def coordinateTriangleArrangement : Set (Set (ℙ ℝ (Fin 3 → ℝ))) :=
  Projectivization.orthogonalLine '' Set.range coordinatePoint

/-- Definitional equality for `LineArrangement.coordinateTriangleArrangement`. -/
lemma coordinateTriangleArrangement_def :
    coordinateTriangleArrangement =
      Projectivization.orthogonalLine '' Set.range coordinatePoint := (rfl)

/-- Membership characterization for `LineArrangement.coordinateTriangleArrangement`. -/
@[grind =]
lemma mem_coordinateTriangleArrangement_iff {L : Set (ℙ ℝ (Fin 3 → ℝ))} :
    L ∈ coordinateTriangleArrangement ↔
      ∃ i : Fin 3, Projectivization.orthogonalLine (coordinatePoint i) = L := by
  rw [coordinateTriangleArrangement_def]
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]

/-- The coordinate-line triangle arrangement is finite. -/
theorem finite_coordinateTriangleArrangement : coordinateTriangleArrangement.Finite := by
  rw [coordinateTriangleArrangement_def]
  exact (Set.finite_range coordinatePoint).image Projectivization.orthogonalLine

/-- The coordinate-line triangle arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ is a
topological line arrangement. -/
theorem isTopologicalLineArrangement_coordinateTriangleArrangement :
    TopologicalSpace.IsTopologicalLineArrangement coordinateTriangleArrangement := by
  rw [coordinateTriangleArrangement_def]
  exact Projectivization.isTopologicalLineArrangement_image_orthogonalLine
    (Set.range coordinatePoint)

/-- The coordinate-line triangle arrangement consists of `3` projective lines. -/
@[simp, grind =]
theorem ncard_coordinateTriangleArrangement : coordinateTriangleArrangement.ncard = 3 := by
  rw [coordinateTriangleArrangement_def,
    Set.ncard_image_of_injective _ Projectivization.orthogonalLine_injective,
    Set.ncard_range_of_injective coordinatePoint_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The vertex set of `LineArrangement.coordinateTriangleArrangement` is the three-point set
`Set.range coordinatePoint = {e_0, e_1, e_2}`. -/
theorem vertices_coordinateTriangleArrangement :
    vertices coordinateTriangleArrangement = Set.range coordinatePoint := by
  ext p
  rw [mem_vertices_iff, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨L₁, hL₁, L₂, hL₂, hne, hp₁, hp₂⟩
    obtain ⟨j, rfl⟩ := mem_coordinateTriangleArrangement_iff.mp hL₁
    obtain ⟨k, rfl⟩ := mem_coordinateTriangleArrangement_iff.mp hL₂
    have hjk : j ≠ k := fun h ↦ hne (by rw [h])
    let i : Fin 3 := -(j + k)
    have hij : i ≠ j := by
      dsimp only [i]
      revert hjk
      fin_cases j <;> fin_cases k <;> decide
    have hik : i ≠ k := by
      dsimp only [i]
      revert hjk
      fin_cases j <;> fin_cases k <;> decide
    obtain ⟨_, -, huniq⟩ :=
      Projectivization.existsUnique_mem_orthogonalLine_inter (coordinatePoint_injective.ne hjk)
    have hpi : p = coordinatePoint i :=
      (huniq p ⟨hp₁, hp₂⟩).trans (huniq (coordinatePoint i)
        ⟨coordinatePoint_mem_orthogonalLine_iff.mpr hij,
          coordinatePoint_mem_orthogonalLine_iff.mpr hik⟩).symm
    exact ⟨i, hpi.symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨Projectivization.orthogonalLine (coordinatePoint (i + 1)),
      mem_coordinateTriangleArrangement_iff.mpr ⟨i + 1, rfl⟩,
      Projectivization.orthogonalLine (coordinatePoint (i + 2)),
      mem_coordinateTriangleArrangement_iff.mpr ⟨i + 2, rfl⟩, ?_, ?_, ?_⟩
    · rw [Ne, Projectivization.orthogonalLine_eq_iff, coordinatePoint_eq_iff]
      fin_cases i <;> decide
    · rw [coordinatePoint_mem_orthogonalLine_iff]
      fin_cases i <;> decide
    · rw [coordinatePoint_mem_orthogonalLine_iff]
      fin_cases i <;> decide

/-- The coordinate-line triangle arrangement has `3` vertices, attaining equality
`|V(𝒯_ℝ)| = 3 = |𝒯_ℝ|` in the dual De Bruijn–Erdős bound. -/
@[simp, grind =]
theorem ncard_vertices_coordinateTriangleArrangement :
    (vertices coordinateTriangleArrangement).ncard = 3 := by
  rw [vertices_coordinateTriangleArrangement,
    Set.ncard_range_of_injective coordinatePoint_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Each coordinate point `coordinatePoint i` has multiplicity `2` in
`LineArrangement.coordinateTriangleArrangement`. -/
@[simp, grind =]
theorem multiplicity_coordinateTriangleArrangement_coordinatePoint (i : Fin 3) :
    multiplicity coordinateTriangleArrangement (coordinatePoint i) = 2 := by
  rw [multiplicity_def]
  have heq : {L ∈ coordinateTriangleArrangement | coordinatePoint i ∈ L} =
      {Projectivization.orthogonalLine (coordinatePoint (i + 1)),
        Projectivization.orthogonalLine (coordinatePoint (i + 2))} := by
    ext L
    simp only [mem_coordinateTriangleArrangement_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨j, rfl⟩, hmem⟩
      have hij : i ≠ j := coordinatePoint_mem_orthogonalLine_iff.mp hmem
      have hj : j = i + 1 ∨ j = i + 2 := by
        revert hij
        fin_cases i <;> fin_cases j <;> decide
      rcases hj with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · refine ⟨⟨i + 1, rfl⟩, coordinatePoint_mem_orthogonalLine_iff.mpr ?_⟩
        fin_cases i <;> decide
      · refine ⟨⟨i + 2, rfl⟩, coordinatePoint_mem_orthogonalLine_iff.mpr ?_⟩
        fin_cases i <;> decide
  have hne : Projectivization.orthogonalLine (coordinatePoint (i + 1)) ≠
      Projectivization.orthogonalLine (coordinatePoint (i + 2)) := by
    rw [Ne, Projectivization.orthogonalLine_eq_iff, coordinatePoint_eq_iff]
    fin_cases i <;> decide
  rw [heq, Set.ncard_pair hne]

/-- The coordinate-line triangle arrangement is a simple line arrangement. -/
theorem isSimple_coordinateTriangleArrangement : IsSimple coordinateTriangleArrangement := by
  rw [isSimple_iff]
  refine ⟨isTopologicalLineArrangement_coordinateTriangleArrangement.isLineArrangement, ?_⟩
  intro p hp
  rw [vertices_coordinateTriangleArrangement] at hp
  rcases hp with ⟨i, rfl⟩
  exact multiplicity_coordinateTriangleArrangement_coordinatePoint i

/-- The coordinate-line triangle arrangement is not a pencil. -/
theorem not_isPencil_coordinateTriangleArrangement : ¬ IsPencil coordinateTriangleArrangement := by
  rw [isPencil_iff_ncard_vertices_eq_one finite_coordinateTriangleArrangement
    isTopologicalLineArrangement_coordinateTriangleArrangement.isLineArrangement
    (by rw [ncard_coordinateTriangleArrangement]; omega)]
  rw [ncard_vertices_coordinateTriangleArrangement]
  omega

open CoordinateTriangleTopology in
/-- The hemi-octahedron `TauCeti.SurfaceModel.hemiOctahedron` is an exact topological projective
cellulation of the coordinate-line triangle arrangement `coordinateTriangleArrangement` in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$: its `3` vertices are the coordinate points, its `6`
geometric edges are the `6` open coordinate segments with exact endpoint closures, and its `4`
faces are the `4` open antipodal octants whose topological frontiers are the unions of the closures
of their `3` boundary segments. -/
theorem hasTopologicalProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron :
    HasTopologicalProjectiveCellulation coordinateTriangleArrangement
      TauCeti.SurfaceModel.hemiOctahedron := by
  let φ : ↥(vertices coordinateTriangleArrangement) ≃
      TauCeti.SurfaceModel.hemiOctahedron.graph.V :=
    ((Set.equivOfEq vertices_coordinateTriangleArrangement).trans
      (Equiv.ofInjective coordinatePoint coordinatePoint_injective).symm)
  let eL : Fin 3 ≃ ↥coordinateTriangleArrangement :=
    (Equiv.ofInjective (fun k ↦ Projectivization.orthogonalLine (coordinatePoint k))
      (Projectivization.orthogonalLine_injective.comp coordinatePoint_injective)).trans
      (Set.equivOfEq <| by
        ext L; rw [mem_coordinateTriangleArrangement_iff, Set.mem_range])
  let ℓ : TauCeti.SurfaceModel.hemiOctahedron.graph.E → ↥coordinateTriangleArrangement :=
    fun e ↦ eL e.1
  have hmap : IsArrangementCellulationMap coordinateTriangleArrangement
      TauCeti.SurfaceModel.hemiOctahedron φ ℓ := by
    refine ⟨fun _ ↦ rfl, fun e ↦ ?_, fun ⟨k, _, d⟩ ↦ ?_,
      fun p L hpL ↦ ?_, fun L p q hpL hqL ↦ ?_, fun f ↦ ?_⟩
    · rw [TauCeti.SerreGraph.tgt_def]
      rcases e with ⟨k, _, d⟩
      change cond d (k + 2) (k + 1) ≠ cond (!d) (k + 2) (k + 1)
      fin_cases k <;> cases d <;> decide
    · change coordinatePoint (cond d (k + 2) (k + 1)) ∈
        Projectivization.orthogonalLine (coordinatePoint k)
      rw [coordinatePoint_mem_orthogonalLine_iff]
      fin_cases k <;> cases d <;> decide
    · obtain ⟨(i : Fin 3), rfl⟩ := φ.symm.surjective p
      obtain ⟨k, rfl⟩ := eL.surjective L
      have hik : i ≠ k := coordinatePoint_mem_orthogonalLine_iff.mp hpL
      have hcard : Nat.card {e : Fin 3 × Bool × Bool //
          cond e.2.2 (e.1 + 2) (e.1 + 1) = i ∧ e.1 = k} = 2 := by
        rw [Nat.card_eq_fintype_card]; revert hik; fin_cases i <;> fin_cases k <;> decide
      have hi : φ (φ.symm i) = i := φ.apply_symm_apply i
      exact (Nat.card_congr <| Equiv.subtypeEquivRight fun e ↦ by
        rw [hi]; simp only [ℓ, eL.injective.eq_iff]; rfl).trans hcard
    · obtain ⟨k, rfl⟩ := eL.surjective L
      obtain ⟨(i : Fin 3), rfl⟩ := φ.symm.surjective p
      obtain ⟨(j : Fin 3), rfl⟩ := φ.symm.surjective q
      have hik : i ≠ k := coordinatePoint_mem_orthogonalLine_iff.mp hpL
      have hjk : j ≠ k := coordinatePoint_mem_orthogonalLine_iff.mp hqL
      by_cases hij : i = j
      · subst hij; exact .refl
      · refine Relation.ReflTransGen.single ?_
        have hcases : (i = k + 1 ∧ j = k + 2) ∨ (i = k + 2 ∧ j = k + 1) := by
          revert hik hjk hij; fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(k, false, false), rfl, (φ.apply_symm_apply _).symm,
            (TauCeti.SerreGraph.tgt_def _ _).trans (φ.apply_symm_apply _).symm⟩
        · exact ⟨(k, false, true), rfl, (φ.apply_symm_apply _).symm,
            (TauCeti.SerreGraph.tgt_def _ _).trans (φ.apply_symm_apply _).symm⟩
    · intro i j hij
      have hf : ∀ (g : Fin 4) (a b : Fin 3),
          (TauCeti.SurfaceModel.hemiOctahedronSide g a).1 =
            (TauCeti.SurfaceModel.hemiOctahedronSide g b).1 → a = b := by decide
      exact hf f i j (eL.injective hij)
  have hline : ∀ k : Fin 3, Projectivization.orthogonalLine (coordinatePoint k) \
      vertices coordinateTriangleArrangement =
      coordOpenEdge k false ∪ coordOpenEdge k true := fun k ↦ by
    rw [vertices_coordinateTriangleArrangement]
    exact line_sdiff_range_single_eq_union_coordOpenEdge k
  have hcomp : ∀ k s {x}, x ∈ coordOpenEdge k s →
      connectedComponentIn (Projectivization.orthogonalLine (coordinatePoint k) \
        vertices coordinateTriangleArrangement) x = coordOpenEdge k s := fun k s x hx ↦
    connectedComponentIn_eq_of_disjoint_open_cover (A := coordOpenEdge k) (W := coordSignOpen k)
      (by ext p; simp [hline k, Bool.exists_bool])
      (isConnected_coordOpenEdge k) (isOpen_coordSignOpen k)
      (fun b ↦ by rw [hline k]; exact coordOpenEdge_eq_inter_coordSignOpen k b)
      (fun b₁ b₂ hne ↦ pairwise_disjoint_coordOpenEdge (i := (k, b₁)) (j := (k, b₂)) fun h ↦
        hne (congrArg Prod.snd h)) hx
  have hE_open_eq : openEdges coordinateTriangleArrangement =
      Set.range fun ks : Fin 3 × Bool ↦ coordOpenEdge ks.1 ks.2 := by
    ext E
    rw [mem_openEdges_iff, Set.mem_range]
    constructor
    · rintro ⟨L, hL, x, hx, rfl⟩
      obtain ⟨k, rfl⟩ := mem_coordinateTriangleArrangement_iff.mp hL
      rcases (hline k ▸ hx) with hx' | hx'
      · exact ⟨(k, false), (hcomp k false hx').symm⟩
      · exact ⟨(k, true), (hcomp k true hx').symm⟩
    · rintro ⟨⟨k, s⟩, rfl⟩
      obtain ⟨x, hx⟩ := (isConnected_coordOpenEdge k s).nonempty
      exact ⟨Projectivization.orthogonalLine (coordinatePoint k),
        mem_coordinateTriangleArrangement_iff.mpr ⟨k, rfl⟩, x,
        hline k ▸ (by cases s <;> simp [hx]), (hcomp k s hx).symm⟩
  have hE_inj : Function.Injective (fun ks : Fin 3 × Bool ↦ coordOpenEdge ks.1 ks.2) := by
    intro a b hEq; by_contra hne
    obtain ⟨p, hp⟩ := (isConnected_coordOpenEdge a.1 a.2).nonempty
    change coordOpenEdge a.1 a.2 = coordOpenEdge b.1 b.2 at hEq
    exact Set.disjoint_left.mp (pairwise_disjoint_coordOpenEdge hne) hp (hEq ▸ hp)
  let toE : Fin 3 × Bool × Bool → TauCeti.SurfaceModel.hemiOctahedron.graph.E := id
  let eGeom : (Fin 3 × Bool) ≃ TauCeti.SurfaceModel.hemiOctahedron.graph.GeomEdge :=
    Equiv.ofBijective
      (fun ks ↦ TauCeti.SurfaceModel.hemiOctahedron.graph.toGeomEdge (toE (ks.1, ks.2, false)))
      ⟨fun ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ h ↦ by
        have h' := (TauCeti.SerreGraph.toGeomEdge_eq_toGeomEdge_iff
          TauCeti.SurfaceModel.hemiOctahedron.graph).mp h
        rcases h' with h' | h'
        · exact Prod.ext (congrArg (fun e : Fin 3 × Bool × Bool ↦ e.1) h'.symm)
            (congrArg (fun e : Fin 3 × Bool × Bool ↦ e.2.1) h'.symm)
        · exfalso
          exact Bool.false_ne_true (congrArg (fun e : Fin 3 × Bool × Bool ↦ e.2.2) h'),
      fun g ↦ by
        obtain ⟨⟨k, s, d⟩, rfl⟩ := TauCeti.SerreGraph.toGeomEdge_surjective _ g
        cases d
        · exact ⟨(k, s), rfl⟩
        · exact ⟨(k, s), TauCeti.SerreGraph.toGeomEdge_rev
            TauCeti.SurfaceModel.hemiOctahedron.graph (toE (k, s, true))⟩⟩
  let ψE : TauCeti.SurfaceModel.hemiOctahedron.graph.GeomEdge ≃
      ↥(openEdges coordinateTriangleArrangement) :=
    eGeom.symm.trans ((Equiv.ofInjective _ hE_inj).trans (Set.equivOfEq hE_open_eq.symm))
  have hψE_val : ∀ e : TauCeti.SurfaceModel.hemiOctahedron.graph.E,
      (ψE (TauCeti.SurfaceModel.hemiOctahedron.graph.toGeomEdge e)).1 =
        coordOpenEdge e.1 e.2.1 := by
    intro e
    have hg : TauCeti.SurfaceModel.hemiOctahedron.graph.toGeomEdge e = eGeom (e.1, e.2.1) := by
      rcases e with ⟨k, s, d⟩
      cases d
      · rfl
      · exact (TauCeti.SerreGraph.toGeomEdge_rev
          TauCeti.SurfaceModel.hemiOctahedron.graph (toE (k, s, true))).symm
    rw [hg]; simp [ψE]
  have hcompl_cover : (⋃ L ∈ coordinateTriangleArrangement, L)ᶜ = ⋃ f : Fin 4, coordOctant f := by
    rw [← compl_iUnion_orthogonalLine_eq_iUnion_coordOctant]
    congr 1; ext p
    simp only [Set.mem_iUnion, mem_coordinateTriangleArrangement_iff, exists_prop,
      exists_exists_eq_and, coordinatePoint_def]
  have hreg_eq : regions coordinateTriangleArrangement = Set.range coordOctant := by
    have hinter : ∀ f : Fin 4,
        coordOctant f = (⋃ L ∈ coordinateTriangleArrangement, L)ᶜ ∩ coordOctant f :=
      fun f ↦ (Set.inter_eq_right.mpr (hcompl_cover.symm ▸ Set.subset_iUnion coordOctant f)).symm
    ext R
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨f, hxf⟩ := Set.mem_iUnion.mp (hcompl_cover ▸ hx)
      exact ⟨f, (connectedComponentIn_eq_of_disjoint_open_cover hcompl_cover isConnected_coordOctant
        isOpen_coordOctant hinter pairwise_disjoint_coordOctant hxf).symm⟩
    · rintro ⟨f, rfl⟩
      obtain ⟨x, hxf⟩ := (isConnected_coordOctant f).nonempty
      exact ⟨x, hcompl_cover.symm ▸ Set.mem_iUnion.mpr ⟨f, hxf⟩,
        (connectedComponentIn_eq_of_disjoint_open_cover hcompl_cover isConnected_coordOctant
          isOpen_coordOctant hinter pairwise_disjoint_coordOctant hxf).symm⟩
  have hoct_inj : Function.Injective coordOctant := by
    intro f₁ f₂ hEq; by_contra hne
    obtain ⟨p, hp⟩ := (isConnected_coordOctant f₁).nonempty
    exact Set.disjoint_left.mp (pairwise_disjoint_coordOctant hne) hp (hEq ▸ hp)
  let ψF : TauCeti.SurfaceModel.hemiOctahedron.Face ≃
      ↥(regions coordinateTriangleArrangement) :=
    (Equiv.ofInjective coordOctant hoct_inj).trans (Set.equivOfEq hreg_eq.symm)
  refine ⟨isTopologicalLineArrangement_coordinateTriangleArrangement,
    TauCeti.SurfaceModel.isProjectiveArrangementCellulation_hemiOctahedron,
    φ, ℓ, ψE, ψF, hmap, ?_, ?_⟩
  · intro e
    rw [hψE_val e]
    refine ⟨?_, ?_⟩
    · rcases e with ⟨k, s, d⟩
      change coordOpenEdge k s ⊆
        Projectivization.orthogonalLine (coordinatePoint k) \ vertices coordinateTriangleArrangement
      rw [hline k]; cases s <;> [exact Set.subset_union_left; exact Set.subset_union_right]
    · rw [TauCeti.SerreGraph.tgt_def]
      rcases e with ⟨k, s, d⟩
      rw [(closure_coordOpenEdge k s).1, (closure_coordOpenEdge k s).2]
      congr 1
      cases d
      · rfl
      · exact Set.pair_comm (coordinatePoint (k + 1)) (coordinatePoint (k + 2))
  · intro f
    have hrhs : (⋃ i : Fin (TauCeti.SurfaceModel.hemiOctahedron.sides f),
        closure (ψE (TauCeti.SurfaceModel.hemiOctahedron.graph.toGeomEdge
          (TauCeti.SurfaceModel.hemiOctahedron.side f i))).1) =
        ⋃ i : Fin 3, closure (coordOpenEdge
          (TauCeti.SurfaceModel.hemiOctahedronSide f i).1
          (TauCeti.SurfaceModel.hemiOctahedronSide f i).2.1) :=
      Set.iUnion_congr fun i ↦ congrArg closure (hψE_val _)
    rw [hrhs]
    exact frontier_coordOctant_eq_iUnion_closure_coordOpenEdge f

/-- The hemi-octahedron `TauCeti.SurfaceModel.hemiOctahedron` is a projective cellulation of the
coordinate-line triangle arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$. -/
theorem hasProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron :
    HasProjectiveCellulation coordinateTriangleArrangement TauCeti.SurfaceModel.hemiOctahedron :=
  hasTopologicalProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron
    |>.hasProjectiveCellulation

/-- The coordinate-line triangle arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ has `6`
topological open edges. -/
@[simp, grind =]
theorem ncard_openEdges_coordinateTriangleArrangement :
    (openEdges coordinateTriangleArrangement).ncard = 6 := by
  rw [ncard_openEdges_eq_card_geomEdge
      hasTopologicalProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron,
    TauCeti.SurfaceModel.card_geomEdge_hemiOctahedron]

/-- The coordinate-line triangle arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ divides its
complement into `4` topological regions (the four open antipodal octants). -/
@[simp, grind =]
theorem ncard_regions_coordinateTriangleArrangement :
    (regions coordinateTriangleArrangement).ncard = 4 := by
  rw [ncard_regions_eq_card_face
      hasTopologicalProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron,
    TauCeti.SurfaceModel.card_face_hemiOctahedron]

/-- Sharpness of the topological Roberts–Zaslavsky formula on
`LineArrangement.coordinateTriangleArrangement`:
`(regions coordinateTriangleArrangement).ncard = 1 + coordinateTriangleArrangement.ncard.choose 2`.
-/
theorem ncard_regions_coordinateTriangleArrangement_eq_roberts :
    (regions coordinateTriangleArrangement).ncard =
      1 + coordinateTriangleArrangement.ncard.choose 2 :=
  ncard_regions_eq_one_add_choose_two_of_isSimple
    hasTopologicalProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron
    isSimple_coordinateTriangleArrangement

/-- Sharpness of Melchior's inequality on `LineArrangement.coordinateTriangleArrangement`:
`pointCountOfMultiplicity coordinateTriangleArrangement 2 = 3`. -/
@[simp, grind =]
theorem pointCountOfMultiplicity_coordinateTriangleArrangement_two :
    pointCountOfMultiplicity coordinateTriangleArrangement 2 = 3 := by
  rw [pointCountOfMultiplicity_eq_vertexCountOfMultiplicity
      hasProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron 2,
    TauCeti.SurfaceModel.vertexCountOfMultiplicity_hemiOctahedron_two]

/-- Sharpness of the simplicial multiplicity-sum bound on
`LineArrangement.coordinateTriangleArrangement`:
$\sum_{p \in V(\mathcal{T}_{\mathbb{R}})} r_{\mathcal{T}_{\mathbb{R}}}(p) + 3 =
  3 |V(\mathcal{T}_{\mathbb{R}})|$. -/
theorem finsum_multiplicity_coordinateTriangleArrangement_sharp :
    (∑ᶠ p ∈ vertices coordinateTriangleArrangement,
        multiplicity coordinateTriangleArrangement p) + 3 =
      3 * (vertices coordinateTriangleArrangement).ncard := by
  rw [ncard_vertices_coordinateTriangleArrangement, vertices_coordinateTriangleArrangement,
    finsum_mem_range coordinatePoint_injective]
  simp_rw [multiplicity_coordinateTriangleArrangement_coordinatePoint]
  rw [finsum_eq_sum_of_fintype]
  decide

/-- Sharpness of the simple Roberts–Zaslavsky formula on
`(coordinateTriangleArrangement, hemiOctahedron)`:
`Nat.card hemiOctahedron.Face = 1 + coordinateTriangleArrangement.ncard.choose 2`. -/
theorem card_face_hemiOctahedron_eq_roberts :
    Nat.card TauCeti.SurfaceModel.hemiOctahedron.Face =
      1 + coordinateTriangleArrangement.ncard.choose 2 :=
  card_face_eq_one_add_choose_two_of_isSimple finite_coordinateTriangleArrangement
    hasProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron
    isSimple_coordinateTriangleArrangement

/-- Negative separation witness for `LineArrangement.HasProjectiveCellulation`: although the empty
family in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ is a topological line arrangement and
`TauCeti.SurfaceModel.hemiOctahedron` is a projective arrangement cellulation, the hemi-octahedron
is not a projective cellulation of the empty family. -/
theorem not_hasProjectiveCellulation_empty_hemiOctahedron :
    ¬ HasProjectiveCellulation (∅ : Set (Set (ℙ ℝ (Fin 3 → ℝ))))
        TauCeti.SurfaceModel.hemiOctahedron := by
  intro h
  have h3 := three_le_ncard_vertices_of_hasProjectiveCellulation h
  rw [vertices_empty, Set.ncard_empty] at h3
  omega

/-- Topological separation witness between `HasProjectiveCellulation` and
`HasTopologicalProjectiveCellulation`: embedding `coordinateTriangleArrangement` in the slice
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3) \times \{0\} \subset
\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3) \times \mathbb{R}$ yields a topological line arrangement
admitting the combinatorial projective cellulation `hemiOctahedron`, yet whose complement is
connected (`1` region instead of `4`), so it admits no topological projective cellulation by
`hemiOctahedron`. -/
theorem exists_hasProjectiveCellulation_and_not_hasTopologicalProjectiveCellulation :
    ∃ 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ) × ℝ)),
      HasProjectiveCellulation 𝒜 TauCeti.SurfaceModel.hemiOctahedron ∧
      ¬ HasTopologicalProjectiveCellulation 𝒜 TauCeti.SurfaceModel.hemiOctahedron := by
  let lift : Set (ℙ ℝ (Fin 3 → ℝ)) → Set (ℙ ℝ (Fin 3 → ℝ) × ℝ) := fun L ↦ L ×ˢ {(0 : ℝ)}
  let 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ) × ℝ)) := lift '' coordinateTriangleArrangement
  have h𝒜_tla : TopologicalSpace.IsTopologicalLineArrangement 𝒜 := by
    rw [TopologicalSpace.isTopologicalLineArrangement_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨L, hL, rfl⟩
      have hPL := isTopologicalLineArrangement_coordinateTriangleArrangement.isPseudoline hL
      obtain ⟨e⟩ := hPL.nonempty_homeomorph_circle
      let hslice : ↥(lift L) ≃ₜ ↥L :=
        { toFun := fun x ↦ ⟨x.1.1, x.2.1⟩
          invFun := fun y ↦ ⟨(y.1, 0), y.2, rfl⟩
          left_inv := fun ⟨⟨p, t⟩, hp, ht⟩ ↦
            Subtype.ext (Prod.ext rfl (Set.mem_singleton_iff.mp ht).symm)
          right_inv := fun _ ↦ rfl
          continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ }
      rw [TopologicalSpace.isPseudoline_iff]
      refine ⟨⟨hslice.trans e⟩, ?_⟩
      have hcompl : (lift L)ᶜ =
          (Lᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Ioi 0) ∪ (Set.univ ×ˢ Set.Iio 0) := by
        ext ⟨p, t⟩
        simp only [lift, Set.mem_compl_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_union,
          Set.mem_univ, Set.mem_Ioi, Set.mem_Iio, true_and, and_true, not_and_or, ne_iff_lt_or_gt]
        tauto
      rw [hcompl]
      obtain ⟨p₀, hp₀⟩ := hPL.nonempty_compl
      refine IsConnected.union ⟨(p₀, -1), .inl ⟨hp₀, trivial⟩, ⟨trivial, by norm_num⟩⟩
        (IsConnected.union ⟨(p₀, 1), ⟨hp₀, trivial⟩, ⟨trivial, zero_lt_one⟩⟩
          (hPL.isConnected_compl.prod isConnected_univ) (isConnected_univ.prod isConnected_Ioi))
        (isConnected_univ.prod isConnected_Iio)
    · rintro _ ⟨L₁, hL₁, rfl⟩ _ ⟨L₂, hL₂, rfl⟩ hne
      obtain ⟨p, ⟨hp₁, hp₂⟩, huniq⟩ :=
        isTopologicalLineArrangement_coordinateTriangleArrangement.existsUnique_inter hL₁ hL₂
          (fun h ↦ hne (congrArg lift h))
      refine ⟨(p, 0), ⟨⟨hp₁, rfl⟩, ⟨hp₂, rfl⟩⟩, fun ⟨q, t⟩ ⟨⟨hq₁, ht₁⟩, ⟨hq₂, _⟩⟩ ↦
        Prod.ext (huniq q ⟨hq₁, hq₂⟩) (Set.mem_singleton_iff.mp ht₁)⟩
  have hlift_inj : Function.Injective lift := fun L₁ L₂ h ↦ by
    ext p; simpa [lift] using Set.ext_iff.mp h (p, 0)
  have hV_eq : vertices 𝒜 =
      Set.range fun p : ↥(vertices coordinateTriangleArrangement) ↦ (p.1, (0 : ℝ)) := by
    ext ⟨p, t⟩
    rw [mem_vertices_iff, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨L₁, hL₁, rfl⟩, _, ⟨L₂, hL₂, rfl⟩, hne, ⟨hp₁, ht₁⟩, ⟨hp₂, -⟩⟩
      obtain rfl : t = 0 := Set.mem_singleton_iff.mp ht₁
      exact ⟨⟨p, mem_vertices_iff.mpr
        ⟨L₁, hL₁, L₂, hL₂, fun h ↦ hne (congrArg lift h), hp₁, hp₂⟩⟩, rfl⟩
    · rintro ⟨⟨q, hq⟩, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      obtain ⟨L₁, hL₁, L₂, hL₂, hne, hq₁, hq₂⟩ := mem_vertices_iff.mp hq
      exact ⟨lift L₁, ⟨L₁, hL₁, rfl⟩, lift L₂, ⟨L₂, hL₂, rfl⟩,
        fun h ↦ hne (hlift_inj h), ⟨hq₁, rfl⟩, ⟨hq₂, rfl⟩⟩
  have hcell : HasProjectiveCellulation 𝒜 TauCeti.SurfaceModel.hemiOctahedron := by
    obtain ⟨-, hS, φ₀, ℓ₀, hrev, hloop, hsrc_mem, hdeg, hconn, hface⟩ :=
      hasProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron
    let eV : ↥(vertices 𝒜) ≃ ↥(vertices coordinateTriangleArrangement) :=
      (Set.equivOfEq hV_eq).trans
        (Equiv.ofInjective (fun p : ↥(vertices coordinateTriangleArrangement) ↦ (p.1, (0 : ℝ)))
          (fun a b h ↦ Subtype.ext (Prod.mk.inj h).1)).symm
    have heV_val : ∀ x : ↥(vertices 𝒜), x.1 = ((eV x).1, 0) := fun x ↦ by
      have h : ((eV x).1, (0 : ℝ)) = x.1 := congrArg Subtype.val (eV.symm_apply_apply x)
      exact h.symm
    let eL : ↥coordinateTriangleArrangement ≃ ↥𝒜 :=
      (Equiv.ofInjective (fun L : ↥coordinateTriangleArrangement ↦ lift L.1)
        (fun a b h ↦ Subtype.ext (hlift_inj h))).trans
        (Set.equivOfEq <| by ext M; simp [𝒜])
    have hinc : ∀ (p : ↥(vertices 𝒜)) (L : ↥coordinateTriangleArrangement),
        p.1 ∈ (eL L).1 ↔ (eV p).1 ∈ L.1 := fun p L ↦ by
      rw [heV_val p]
      change ((eV p).1, (0 : ℝ)) ∈ lift L.1 ↔ (eV p).1 ∈ L.1
      simp [lift]
    refine ⟨h𝒜_tla, hS, eV.trans φ₀, fun e ↦ eL (ℓ₀ e),
      fun e ↦ congrArg eL (hrev e), hloop, fun e ↦ ?_, fun p M hpM ↦ ?_, fun M p q hpM hqM ↦ ?_,
      fun f ↦ eL.injective.comp (hface f)⟩
    · exact (hinc ((eV.trans φ₀).symm _) (ℓ₀ e)).mpr (by simpa using hsrc_mem e)
    · obtain ⟨L, rfl⟩ := eL.surjective M
      exact (Nat.card_congr <| Equiv.subtypeEquivRight fun _ ↦
        and_congr_right fun _ ↦ eL.injective.eq_iff).trans (hdeg (eV p) L ((hinc p L).mp hpM))
    · obtain ⟨L, rfl⟩ := eL.surjective M
      exact (hconn L (eV p) (eV q) ((hinc p L).mp hpM) ((hinc q L).mp hqM)).lift id
        fun _ _ ⟨e, heL, hs, ht⟩ ↦ ⟨e, congrArg eL heL, hs, ht⟩
  refine ⟨𝒜, hcell, fun htop ↦ ?_⟩
  have h111 : (![1, 1, 1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  let p₀ : ℙ ℝ (Fin 3 → ℝ) := Projectivization.mk ℝ ![1, 1, 1] h111
  have hp₀ : ∀ L ∈ coordinateTriangleArrangement, p₀ ∉ L := by
    intro L hL hp
    obtain ⟨k, rfl⟩ := mem_coordinateTriangleArrangement_iff.mp hL
    have hk := (CoordinateTriangleTopology.mem_orthogonalLine_mk_single h111 k).mp hp
    fin_cases k <;> norm_num at hk
  let base : Set (ℙ ℝ (Fin 3 → ℝ) × ℝ) :=
    (({p₀} : Set _) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Ioi 0) ∪ (Set.univ ×ˢ Set.Iio 0)
  have hbase_conn : IsConnected base :=
    IsConnected.union ⟨(p₀, -1), .inl ⟨rfl, trivial⟩, ⟨trivial, by norm_num⟩⟩
      (IsConnected.union ⟨(p₀, 1), ⟨rfl, trivial⟩, ⟨trivial, zero_lt_one⟩⟩
        (isConnected_singleton.prod isConnected_univ) (isConnected_univ.prod isConnected_Ioi))
      (isConnected_univ.prod isConnected_Iio)
  have hbase_sub : base ⊆ (⋃ M ∈ 𝒜, M)ᶜ := by
    rintro ⟨p, t⟩ ht hmem
    simp only [Set.mem_iUnion, exists_prop, 𝒜, Set.mem_image] at hmem
    obtain ⟨_, ⟨L, hL, rfl⟩, hpL, ht0⟩ := hmem
    obtain rfl : t = 0 := Set.mem_singleton_iff.mp ht0
    rcases ht with (⟨rfl, -⟩ | ⟨-, hgt⟩) | ⟨-, hlt⟩
    · exact hp₀ L hL hpL
    · exact lt_irrefl 0 hgt
    · exact lt_irrefl 0 hlt
  have hbase_cl : closure base = Set.univ := Set.eq_univ_of_forall fun ⟨p, t⟩ ↦ by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact subset_closure (.inr ⟨trivial, hlt⟩)
    · exact CoordinateTriangleTopology.mem_closure_of_ray
        (continuous_const.prodMk continuous_id) fun s hs ↦ .inl (.inr ⟨trivial, hs⟩)
    · exact subset_closure (.inl (.inr ⟨trivial, hgt⟩))
  have hcompl_conn : IsConnected (⋃ M ∈ 𝒜, M)ᶜ :=
    ⟨hbase_conn.nonempty.mono hbase_sub,
      hbase_conn.isPreconnected.subset_closure hbase_sub (hbase_cl.symm ▸ Set.subset_univ _)⟩
  have h4 := four_le_ncard_regions_of_hasTopologicalProjectiveCellulation htop
  have hreg1 : (regions 𝒜).ncard = 1 := by
    have hEq : regions 𝒜 = {(⋃ M ∈ 𝒜, M)ᶜ} := by
      ext R; rw [mem_regions_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact Set.Subset.antisymm (connectedComponentIn_subset _ _)
          (hcompl_conn.isPreconnected.subset_connectedComponentIn hx subset_rfl)
      · rintro rfl
        obtain ⟨x, hx⟩ := hcompl_conn.nonempty
        exact ⟨x, hx, (Set.Subset.antisymm (connectedComponentIn_subset _ _)
          (hcompl_conn.isPreconnected.subset_connectedComponentIn hx subset_rfl)).symm⟩
    rw [hEq, Set.ncard_singleton]
  omega

end CoordinateTriangleArrangement

end LineArrangement
