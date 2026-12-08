module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Closed Orientable Surface Meshes and Discrete Helmholtz Subspaces

This module formalizes the universe-polymorphic combinatorial incidence complex of a closed
orientable surface mesh, its face-edge and vertex-edge incidence matrices, the discrete Helmholtz
orthogonal decomposition of edge-supported real cochains into star (non-solenoidal),
quasi-harmonic, and local-loop subspaces, Euler's genus formula, and three concrete triangulated
surface witnesses (tetrahedron, octahedron, and the seven-vertex minimal torus) under standard Lean
axioms.

## Main declarations

- `BoundaryElement.ClosedOrientableSurfaceMesh`: universe-polymorphic combinatorial structure of a
  closed orientable surface mesh with coherent face-edge and vertex-edge orientations and
  primal/dual connectivity.
- `BoundaryElement.ClosedOrientableSurfaceMesh.card_vertices_ge_two`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.card_faces_ge_two`: non-degeneracy lower bounds
  `2 ≤ |V|` and `2 ≤ |F|`.
- `BoundaryElement.ClosedOrientableSurfaceMesh.faceEdges`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.sum_card_faceEdges`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.IsTriangulated`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.three_mul_card_faces_of_isTriangulated`:
  per-face boundary edge sets, double-counting identity `∑ f, |faceEdges f| = 2 * |E|`, and the
  triangulation condition that every face has three incident edges (implying `3 * |F| = 2 * |E|`).
- `BoundaryElement.ClosedOrientableSurfaceMesh.faceEdgeMatrix`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.vertexEdgeMatrix`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.faceEdgeMatrix_transpose_mul_vertexEdgeMatrix`:
  face-edge and vertex-edge incidence matrices satisfying `Σ̃ᵀ * Λ̃ = 0`.
- `BoundaryElement.ClosedOrientableSurfaceMesh.starSubspace`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.localLoopSubspace`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.quasiHarmonicSubspace`: pairwise orthogonal discrete
  Helmholtz subspaces of `EuclideanSpace ℝ M.E`.
- `BoundaryElement.ClosedOrientableSurfaceMesh.finrank_starSubspace`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.finrank_localLoopSubspace`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.finrank_quasiHarmonicSubspace_add`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.card_faces_add_four_of_isTriangulated`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.card_vertices_lt_card_faces_of_isTriangulated`:
  exact subspace dimensions, Euler's relation, and triangulated face/vertex inequalities.
- `BoundaryElement.tetrahedronMesh`, `BoundaryElement.octahedronMesh`,
  `BoundaryElement.torus7Mesh`: concrete triangulated genus-`0` and genus-`1` surface meshes and
  their vertex/edge/face cardinalities and quasi-harmonic dimensions.
-/

public section

namespace BoundaryElement

open Matrix

universe uV uE uF

/-! ### Closed orientable surface mesh structure and incidence matrices -/

/-- A combinatorial *closed orientable surface mesh* consisting of finite nonempty vertex, edge,
and face sets equipped with edge-endpoint maps `vPlus`/`vMinus` and adjacent-face maps
`tPlus`/`tMinus` satisfying the coherent-orientation boundary condition `Σ̃ᵀ * Λ̃ = 0` together
with primal (vertex-edge) and dual (face-edge) connectedness. -/
structure ClosedOrientableSurfaceMesh : Type (max (uV + 1) (uE + 1) (uF + 1)) where
  /-- Type of mesh vertices. -/
  V : Type uV
  /-- Type of oriented mesh edges. -/
  E : Type uE
  /-- Type of oriented mesh faces. -/
  F : Type uF
  /-- Finiteness of the vertex set. -/
  [fintypeV : Fintype V]
  /-- Finiteness of the edge set. -/
  [fintypeE : Fintype E]
  /-- Finiteness of the face set. -/
  [fintypeF : Fintype F]
  /-- Decidable equality on vertices. -/
  [decEqV : DecidableEq V]
  /-- Decidable equality on edges. -/
  [decEqE : DecidableEq E]
  /-- Decidable equality on faces. -/
  [decEqF : DecidableEq F]
  /-- Nonemptiness of the vertex set. -/
  [nonemptyV : Nonempty V]
  /-- Nonemptiness of the edge set. -/
  [nonemptyE : Nonempty E]
  /-- Nonemptiness of the face set. -/
  [nonemptyF : Nonempty F]
  /-- Positive (head) endpoint vertex of each oriented edge. -/
  vPlus : E → V
  /-- Negative (tail) endpoint vertex of each oriented edge. -/
  vMinus : E → V
  /-- Every edge connects two distinct vertices. -/
  vPlus_ne_vMinus : ∀ e, vPlus e ≠ vMinus e
  /-- Positively adjacent face of each oriented edge. -/
  tPlus : E → F
  /-- Negatively adjacent face of each oriented edge. -/
  tMinus : E → F
  /-- Every edge separates two distinct faces. -/
  tPlus_ne_tMinus : ∀ e, tPlus e ≠ tMinus e
  /-- Coherent orientation condition: the face-edge and vertex-edge incidence matrices satisfy
  `Σ̃ᵀ * Λ̃ = 0`. -/
  boundary_sq_zero : ∀ f v,
    (∑ e : E, ((if f = tPlus e then (1 : ℝ) else if f = tMinus e then -1 else 0) *
      (if v = vPlus e then (1 : ℝ) else if v = vMinus e then -1 else 0))) = 0
  /-- The primal vertex-edge graph on `V` is connected. -/
  primal_connected : ∀ u v : V,
    Relation.ReflTransGen
      (fun a b ↦ ∃ e : E, (vPlus e = a ∧ vMinus e = b) ∨ (vPlus e = b ∧ vMinus e = a)) u v
  /-- The dual face-edge graph on `F` is connected. -/
  dual_connected : ∀ f g : F,
    Relation.ReflTransGen
      (fun a b ↦ ∃ e : E, (tPlus e = a ∧ tMinus e = b) ∨ (tPlus e = b ∧ tMinus e = a)) f g

attribute [instance] ClosedOrientableSurfaceMesh.fintypeV ClosedOrientableSurfaceMesh.fintypeE
  ClosedOrientableSurfaceMesh.fintypeF ClosedOrientableSurfaceMesh.decEqV
  ClosedOrientableSurfaceMesh.decEqE ClosedOrientableSurfaceMesh.decEqF
  ClosedOrientableSurfaceMesh.nonemptyV ClosedOrientableSurfaceMesh.nonemptyE
  ClosedOrientableSurfaceMesh.nonemptyF

namespace ClosedOrientableSurfaceMesh

variable (M : ClosedOrientableSurfaceMesh.{uV, uE, uF})

/-- Every closed orientable surface mesh has at least two distinct vertices (`2 ≤ |V|`). -/
theorem card_vertices_ge_two : 2 ≤ Fintype.card M.V := by
  obtain ⟨e⟩ := M.nonemptyE
  exact Fintype.one_lt_card_iff.mpr ⟨M.vPlus e, M.vMinus e, M.vPlus_ne_vMinus e⟩

/-- Every closed orientable surface mesh has at least two distinct faces (`2 ≤ |F|`). -/
theorem card_faces_ge_two : 2 ≤ Fintype.card M.F := by
  obtain ⟨e⟩ := M.nonemptyE
  exact Fintype.one_lt_card_iff.mpr ⟨M.tPlus e, M.tMinus e, M.tPlus_ne_tMinus e⟩

/-- The finite set of mesh edges incident to a face `f`, i.e., edges `e` with `t⁺ e = f` or
`t⁻ e = f`. -/
def faceEdges (f : M.F) : Finset M.E :=
  Finset.univ.filter fun e ↦ M.tPlus e = f ∨ M.tMinus e = f

/-- Definitional unfolding of `faceEdges`. -/
theorem faceEdges_def (f : M.F) :
    M.faceEdges f = Finset.univ.filter fun e ↦ M.tPlus e = f ∨ M.tMinus e = f := by rfl

@[simp, grind =] theorem mem_faceEdges_iff (f : M.F) (e : M.E) :
    e ∈ M.faceEdges f ↔ M.tPlus e = f ∨ M.tMinus e = f := by
  simp [faceEdges]

/-- Double-counting identity for face-edge incidences: summing the number of boundary edges over
all faces equals `2 * |E|`, since every edge separates two distinct faces (`t⁺ e ≠ t⁻ e`). -/
theorem sum_card_faceEdges :
    ∑ f : M.F, (M.faceEdges f).card = 2 * Fintype.card M.E := by
  have h1 : ∀ f : M.F, (M.faceEdges f).card =
      ∑ e : M.E, if M.tPlus e = f ∨ M.tMinus e = f then 1 else 0 := fun f ↦ by
    rw [faceEdges, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e : M.E,
      (∑ f : M.F, if M.tPlus e = f ∨ M.tMinus e = f then 1 else 0) = 2 := fun e ↦ by
    rw [← Finset.card_filter]
    have hset : (Finset.univ.filter fun f : M.F ↦ M.tPlus e = f ∨ M.tMinus e = f) =
        {M.tPlus e, M.tMinus e} := by
      ext f
      simp [eq_comm]
    rw [hset, Finset.card_pair (M.tPlus_ne_tMinus e)]
  simp_rw [h2]
  simp [mul_comm]

/-- A closed orientable surface mesh is *triangulated* if every face has exactly three edges on its
boundary. -/
def IsTriangulated : Prop :=
  ∀ f : M.F, (M.faceEdges f).card = 3

/-- Definitional unfolding of `ClosedOrientableSurfaceMesh.IsTriangulated`. -/
theorem isTriangulated_def :
    M.IsTriangulated ↔ ∀ f : M.F, (M.faceEdges f).card = 3 := Iff.rfl

@[simp, grind =] theorem isTriangulated_iff :
    M.IsTriangulated ↔ ∀ f : M.F, (M.faceEdges f).card = 3 := Iff.rfl

/-- On a triangulated closed orientable surface mesh, double counting face-edge incidences yields
`3 * |F| = 2 * |E|`. -/
theorem three_mul_card_faces_of_isTriangulated (h : M.IsTriangulated) :
    3 * Fintype.card M.F = 2 * Fintype.card M.E := by
  rw [isTriangulated_iff] at h
  have hsum := M.sum_card_faceEdges
  simp_rw [h] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

/-- The face-edge incidence matrix `Σ̃ : Matrix M.E M.F ℝ` with entry `+1` if `f = tPlus e`,
`-1` if `f = tMinus e`, and `0` otherwise. -/
def faceEdgeMatrix : Matrix M.E M.F ℝ :=
  Matrix.of fun e f ↦
    if f = M.tPlus e then (1 : ℝ) else if f = M.tMinus e then -1 else 0

/-- Definitional unfolding of `faceEdgeMatrix`. -/
theorem faceEdgeMatrix_def :
    M.faceEdgeMatrix =
      Matrix.of fun e f ↦
        if f = M.tPlus e then (1 : ℝ) else if f = M.tMinus e then -1 else 0 := by
  rfl

@[simp, grind =] theorem faceEdgeMatrix_apply (e : M.E) (f : M.F) :
    M.faceEdgeMatrix e f =
      if f = M.tPlus e then (1 : ℝ) else if f = M.tMinus e then -1 else 0 := by rfl

private lemma faceEdgeMatrix_apply_eq_sub (e : M.E) (f : M.F) :
    M.faceEdgeMatrix e f =
      (if f = M.tPlus e then (1 : ℝ) else 0) - (if f = M.tMinus e then 1 else 0) := by
  rw [faceEdgeMatrix_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) (M.tPlus_ne_tMinus e)
  · ring
  · ring
  · ring

/-- Action of `faceEdgeMatrix` on a face vector `x : M.F → ℝ`:
`(Σ̃ *ᵥ x) e = x (t⁺ e) - x (t⁻ e)`. -/
@[simp, grind =] theorem faceEdgeMatrix_mulVec (x : M.F → ℝ) (e : M.E) :
    (M.faceEdgeMatrix *ᵥ x) e = x (M.tPlus e) - x (M.tMinus e) := by
  simp only [Matrix.mulVec, dotProduct, faceEdgeMatrix_apply_eq_sub, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- The vertex-edge incidence matrix `Λ̃ : Matrix M.E M.V ℝ` with entry `+1` if `v = vPlus e`,
`-1` if `v = vMinus e`, and `0` otherwise. -/
def vertexEdgeMatrix : Matrix M.E M.V ℝ :=
  Matrix.of fun e v ↦
    if v = M.vPlus e then (1 : ℝ) else if v = M.vMinus e then -1 else 0

/-- Definitional unfolding of `vertexEdgeMatrix`. -/
theorem vertexEdgeMatrix_def :
    M.vertexEdgeMatrix =
      Matrix.of fun e v ↦
        if v = M.vPlus e then (1 : ℝ) else if v = M.vMinus e then -1 else 0 := by
  rfl

@[simp, grind =] theorem vertexEdgeMatrix_apply (e : M.E) (v : M.V) :
    M.vertexEdgeMatrix e v =
      if v = M.vPlus e then (1 : ℝ) else if v = M.vMinus e then -1 else 0 := by rfl

private lemma vertexEdgeMatrix_apply_eq_sub (e : M.E) (v : M.V) :
    M.vertexEdgeMatrix e v =
      (if v = M.vPlus e then (1 : ℝ) else 0) - (if v = M.vMinus e then 1 else 0) := by
  rw [vertexEdgeMatrix_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) (M.vPlus_ne_vMinus e)
  · ring
  · ring
  · ring

/-- Action of `vertexEdgeMatrix` on a vertex vector `x : M.V → ℝ`:
`(Λ̃ *ᵥ x) e = x (v⁺ e) - x (v⁻ e)`. -/
@[simp, grind =] theorem vertexEdgeMatrix_mulVec (x : M.V → ℝ) (e : M.E) :
    (M.vertexEdgeMatrix *ᵥ x) e = x (M.vPlus e) - x (M.vMinus e) := by
  simp only [Matrix.mulVec, dotProduct, vertexEdgeMatrix_apply_eq_sub, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Coherent-orientation orthogonality of the incidence matrices: `Σ̃ᵀ * Λ̃ = 0`. -/
@[simp] theorem faceEdgeMatrix_transpose_mul_vertexEdgeMatrix :
    M.faceEdgeMatrixᵀ * M.vertexEdgeMatrix = 0 := by
  ext f v
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simpa only [transpose_apply, faceEdgeMatrix_apply, vertexEdgeMatrix_apply] using
    M.boundary_sq_zero f v

/-- Dual form of incidence orthogonality: `Λ̃ᵀ * Σ̃ = 0`. -/
@[simp] theorem vertexEdgeMatrix_transpose_mul_faceEdgeMatrix :
    M.vertexEdgeMatrixᵀ * M.faceEdgeMatrix = 0 := by
  have h := congrArg Matrix.transpose M.faceEdgeMatrix_transpose_mul_vertexEdgeMatrix
  simpa only [transpose_mul, transpose_transpose, transpose_zero] using h

/-! ### Kernels of the incidence matrices -/

private lemma ker_incidence_eq_span_const {α : Type*} [Fintype α] [Nonempty α]
    (p m : M.E → α) (A : Matrix M.E α ℝ)
    (hA : ∀ (x : α → ℝ) (e : M.E), (A *ᵥ x) e = x (p e) - x (m e))
    (hconn : ∀ a b : α,
      Relation.ReflTransGen (fun u v ↦ ∃ e : M.E, (p e = u ∧ m e = v) ∨ (p e = v ∧ m e = u))
        a b) :
    LinearMap.ker A.mulVecLin = Submodule.span ℝ {Function.const α (1 : ℝ)} := by
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨a₀⟩ := ‹Nonempty α›
    refine ⟨x a₀, funext fun a ↦ ?_⟩
    have hconst : ∀ b, x b = x a₀ := fun b ↦ by
      induction hconn a₀ b with
      | refl => rfl
      | tail _ hstep ih =>
        obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hstep
        · have he := congrFun hx e
          rw [hA, Pi.zero_apply, sub_eq_zero, h1, h2] at he
          exact he.symm.trans ih
        · have he := congrFun hx e
          rw [hA, Pi.zero_apply, sub_eq_zero, h1, h2] at he
          exact he.trans ih
    simp only [Pi.smul_apply, Function.const_apply, smul_eq_mul, mul_one]
    exact (hconst a).symm
  · rintro ⟨c, rfl⟩
    ext e
    simp [hA]

/-- The kernel of the face-edge incidence matrix `Σ̃` is the one-dimensional line spanned by the
constant vector `fun _ ↦ 1`. -/
theorem ker_faceEdgeMatrix_eq_span_const :
    LinearMap.ker M.faceEdgeMatrix.mulVecLin = Submodule.span ℝ {Function.const M.F (1 : ℝ)} :=
  M.ker_incidence_eq_span_const M.tPlus M.tMinus M.faceEdgeMatrix M.faceEdgeMatrix_mulVec
    M.dual_connected

/-- The kernel of `faceEdgeMatrix` has dimension `1`. -/
@[simp] theorem finrank_ker_faceEdgeMatrix :
    Module.finrank ℝ (LinearMap.ker M.faceEdgeMatrix.mulVecLin) = 1 := by
  rw [ker_faceEdgeMatrix_eq_span_const]
  refine finrank_span_singleton ?_
  obtain ⟨f₀⟩ := M.nonemptyF
  intro h
  have h0 := congrFun h f₀
  simp at h0

/-- The kernel of the vertex-edge incidence matrix `Λ̃` is the one-dimensional line spanned by the
constant vector `fun _ ↦ 1`. -/
theorem ker_vertexEdgeMatrix_eq_span_const :
    LinearMap.ker M.vertexEdgeMatrix.mulVecLin = Submodule.span ℝ {Function.const M.V (1 : ℝ)} :=
  M.ker_incidence_eq_span_const M.vPlus M.vMinus M.vertexEdgeMatrix M.vertexEdgeMatrix_mulVec
    M.primal_connected

/-- The kernel of `vertexEdgeMatrix` has dimension `1`. -/
@[simp] theorem finrank_ker_vertexEdgeMatrix :
    Module.finrank ℝ (LinearMap.ker M.vertexEdgeMatrix.mulVecLin) = 1 := by
  rw [ker_vertexEdgeMatrix_eq_span_const]
  refine finrank_span_singleton ?_
  obtain ⟨v₀⟩ := M.nonemptyV
  intro h
  have h0 := congrFun h v₀
  simp at h0

/-! ### Discrete Helmholtz subspaces and Euler's genus formula -/

/-- The non-solenoidal (star) subspace `W^Σ ⊆ EuclideanSpace ℝ M.E`, defined as the range of
`faceEdgeMatrix` embedded into `EuclideanSpace ℝ M.E`. -/
def starSubspace : Submodule ℝ (EuclideanSpace ℝ M.E) :=
  Submodule.map (WithLp.linearEquiv 2 ℝ (M.E → ℝ)).symm.toLinearMap
    (LinearMap.range M.faceEdgeMatrix.mulVecLin)

/-- Definitional unfolding of `starSubspace`. -/
theorem starSubspace_def :
    M.starSubspace =
      Submodule.map (WithLp.linearEquiv 2 ℝ (M.E → ℝ)).symm.toLinearMap
        (LinearMap.range M.faceEdgeMatrix.mulVecLin) := by rfl

@[simp, grind =] theorem mem_starSubspace_iff {x : EuclideanSpace ℝ M.E} :
    x ∈ M.starSubspace ↔ ∃ c : M.F → ℝ, M.faceEdgeMatrix *ᵥ c = x.ofLp := by
  simp only [starSubspace, Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply,
    LinearEquiv.coe_coe, WithLp.linearEquiv_symm_apply]
  exact ⟨fun ⟨_, ⟨c, rfl⟩, hy⟩ ↦ ⟨c, congrArg WithLp.ofLp hy⟩,
    fun ⟨c, hc⟩ ↦ ⟨x.ofLp, ⟨c, hc⟩, WithLp.toLp_ofLp 2 x⟩⟩

/-- The local-loop subspace `W^Λ ⊆ EuclideanSpace ℝ M.E`, defined as the range of
`vertexEdgeMatrix` embedded into `EuclideanSpace ℝ M.E`. -/
def localLoopSubspace : Submodule ℝ (EuclideanSpace ℝ M.E) :=
  Submodule.map (WithLp.linearEquiv 2 ℝ (M.E → ℝ)).symm.toLinearMap
    (LinearMap.range M.vertexEdgeMatrix.mulVecLin)

/-- Definitional unfolding of `localLoopSubspace`. -/
theorem localLoopSubspace_def :
    M.localLoopSubspace =
      Submodule.map (WithLp.linearEquiv 2 ℝ (M.E → ℝ)).symm.toLinearMap
        (LinearMap.range M.vertexEdgeMatrix.mulVecLin) := by rfl

@[simp, grind =] theorem mem_localLoopSubspace_iff {x : EuclideanSpace ℝ M.E} :
    x ∈ M.localLoopSubspace ↔ ∃ c : M.V → ℝ, M.vertexEdgeMatrix *ᵥ c = x.ofLp := by
  simp only [localLoopSubspace, Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply,
    LinearEquiv.coe_coe, WithLp.linearEquiv_symm_apply]
  exact ⟨fun ⟨_, ⟨c, rfl⟩, hy⟩ ↦ ⟨c, congrArg WithLp.ofLp hy⟩,
    fun ⟨c, hc⟩ ↦ ⟨x.ofLp, ⟨c, hc⟩, WithLp.toLp_ofLp 2 x⟩⟩

/-- The quasi-harmonic subspace `W^H ⊆ EuclideanSpace ℝ M.E`, defined as the orthogonal complement
of `starSubspace ⊔ localLoopSubspace`. -/
noncomputable def quasiHarmonicSubspace : Submodule ℝ (EuclideanSpace ℝ M.E) :=
  (M.starSubspace ⊔ M.localLoopSubspace)ᗮ

/-- Definitional unfolding of `quasiHarmonicSubspace`. -/
theorem quasiHarmonicSubspace_def :
    M.quasiHarmonicSubspace = (M.starSubspace ⊔ M.localLoopSubspace)ᗮ := by rfl

private lemma inner_euclidean_eq_dotProduct (x y : EuclideanSpace ℝ M.E) :
    inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The star subspace has dimension `|F| - 1`. -/
@[simp] theorem finrank_starSubspace :
    Module.finrank ℝ M.starSubspace = Fintype.card M.F - 1 := by
  have hmap : Module.finrank ℝ M.starSubspace =
      Module.finrank ℝ (LinearMap.range M.faceEdgeMatrix.mulVecLin) :=
    LinearEquiv.finrank_map_eq (WithLp.linearEquiv 2 ℝ (M.E → ℝ)).symm _
  have hrn := M.faceEdgeMatrix.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_ker_faceEdgeMatrix, Module.finrank_pi] at hrn
  omega

/-- The local-loop subspace has dimension `|V| - 1`. -/
@[simp] theorem finrank_localLoopSubspace :
    Module.finrank ℝ M.localLoopSubspace = Fintype.card M.V - 1 := by
  have hmap : Module.finrank ℝ M.localLoopSubspace =
      Module.finrank ℝ (LinearMap.range M.vertexEdgeMatrix.mulVecLin) :=
    LinearEquiv.finrank_map_eq (WithLp.linearEquiv 2 ℝ (M.E → ℝ)).symm _
  have hrn := M.vertexEdgeMatrix.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_ker_vertexEdgeMatrix, Module.finrank_pi] at hrn
  omega

/-- Every star vector is orthogonal to every local-loop vector in `EuclideanSpace ℝ M.E`. -/
theorem starSubspace_orthogonal_localLoopSubspace {x y : EuclideanSpace ℝ M.E}
    (hx : x ∈ M.starSubspace) (hy : y ∈ M.localLoopSubspace) :
    inner ℝ x y = 0 := by
  obtain ⟨a, ha⟩ := M.mem_starSubspace_iff.mp hx
  obtain ⟨b, hb⟩ := M.mem_localLoopSubspace_iff.mp hy
  rw [inner_euclidean_eq_dotProduct, ← ha, ← hb, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    M.faceEdgeMatrix_transpose_mul_vertexEdgeMatrix, Matrix.vecMul_zero, zero_dotProduct]

/-- Every star vector is orthogonal to every quasi-harmonic vector in `EuclideanSpace ℝ M.E`. -/
theorem starSubspace_ortho_quasiHarmonicSubspace {x y : EuclideanSpace ℝ M.E}
    (hx : x ∈ M.starSubspace) (hy : y ∈ M.quasiHarmonicSubspace) :
    inner ℝ x y = 0 :=
  hy x (Submodule.mem_sup_left hx)

/-- Every local-loop vector is orthogonal to every quasi-harmonic vector in
`EuclideanSpace ℝ M.E`. -/
theorem localLoopSubspace_ortho_quasiHarmonicSubspace {x y : EuclideanSpace ℝ M.E}
    (hx : x ∈ M.localLoopSubspace) (hy : y ∈ M.quasiHarmonicSubspace) :
    inner ℝ x y = 0 :=
  hy x (Submodule.mem_sup_right hx)

/-- The star and local-loop subspaces intersect trivially. -/
theorem disjoint_starSubspace_localLoopSubspace :
    Disjoint M.starSubspace M.localLoopSubspace := by
  rw [Submodule.disjoint_def]
  intro x hxS hxL
  exact inner_self_eq_zero.mp (M.starSubspace_orthogonal_localLoopSubspace hxS hxL)

/-- Membership in `M.starSubspaceᗮ` is equivalent to annihilation by `Σ̃ᵀ`. -/
theorem mem_starSubspace_orthogonal_iff {x : EuclideanSpace ℝ M.E} :
    x ∈ M.starSubspaceᗮ ↔ M.faceEdgeMatrixᵀ *ᵥ x.ofLp = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h ↦ ?_, fun h y hy ↦ ?_⟩
  · ext f
    let e_f : M.F → ℝ := Pi.single f (1 : ℝ)
    let y : EuclideanSpace ℝ M.E := WithLp.toLp 2 (M.faceEdgeMatrix *ᵥ e_f)
    have h0 := h y (M.mem_starSubspace_iff.mpr ⟨e_f, rfl⟩)
    rw [inner_euclidean_eq_dotProduct, WithLp.ofLp_toLp, dotProduct_comm,
      ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm, dotProduct_single, mul_one] at h0
    exact h0
  · obtain ⟨c, hc⟩ := M.mem_starSubspace_iff.mp hy
    rw [inner_euclidean_eq_dotProduct, ← hc, dotProduct_comm,
      ← Matrix.dotProduct_transpose_mulVec, h, dotProduct_zero]

/-- Membership in `M.localLoopSubspaceᗮ` is equivalent to annihilation by `Λ̃ᵀ`. -/
theorem mem_localLoopSubspace_orthogonal_iff {x : EuclideanSpace ℝ M.E} :
    x ∈ M.localLoopSubspaceᗮ ↔ M.vertexEdgeMatrixᵀ *ᵥ x.ofLp = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h ↦ ?_, fun h y hy ↦ ?_⟩
  · ext v
    let e_v : M.V → ℝ := Pi.single v (1 : ℝ)
    let y : EuclideanSpace ℝ M.E := WithLp.toLp 2 (M.vertexEdgeMatrix *ᵥ e_v)
    have h0 := h y (M.mem_localLoopSubspace_iff.mpr ⟨e_v, rfl⟩)
    rw [inner_euclidean_eq_dotProduct, WithLp.ofLp_toLp, dotProduct_comm,
      ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm, dotProduct_single, mul_one] at h0
    exact h0
  · obtain ⟨c, hc⟩ := M.mem_localLoopSubspace_iff.mp hy
    rw [inner_euclidean_eq_dotProduct, ← hc, dotProduct_comm,
      ← Matrix.dotProduct_transpose_mulVec, h, dotProduct_zero]

@[simp, grind =] theorem mem_quasiHarmonicSubspace_iff {x : EuclideanSpace ℝ M.E} :
    x ∈ M.quasiHarmonicSubspace ↔
      M.faceEdgeMatrixᵀ *ᵥ x.ofLp = 0 ∧ M.vertexEdgeMatrixᵀ *ᵥ x.ofLp = 0 := by
  rw [quasiHarmonicSubspace, ← Submodule.inf_orthogonal, Submodule.mem_inf,
    mem_starSubspace_orthogonal_iff, mem_localLoopSubspace_orthogonal_iff]

/-- Identification of the quasi-harmonic subspace with `ker(Σ̃ᵀ) ∩ ker(Λ̃ᵀ)` pulled back to
`EuclideanSpace ℝ M.E`. -/
theorem quasiHarmonicSubspace_eq_inf_ker :
    M.quasiHarmonicSubspace =
      Submodule.comap (WithLp.linearEquiv 2 ℝ (M.E → ℝ)).toLinearMap
        (LinearMap.ker M.faceEdgeMatrixᵀ.mulVecLin ⊓
          LinearMap.ker M.vertexEdgeMatrixᵀ.mulVecLin) := by
  ext x
  simp only [mem_quasiHarmonicSubspace_iff, Submodule.mem_comap, Submodule.mem_inf,
    LinearMap.mem_ker, mulVecLin_apply, LinearEquiv.coe_coe, WithLp.linearEquiv_apply]
  rfl

/-- The orthogonal complement of the star subspace is the direct sum of the quasi-harmonic and
local-loop subspaces: `(W^Σ)ᗮ = W^H ⊔ W^Λ`. -/
theorem starSubspace_orthogonal_eq :
    M.starSubspaceᗮ = M.quasiHarmonicSubspace ⊔ M.localLoopSubspace := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have htop : (M.starSubspace ⊔ M.localLoopSubspace) ⊔ M.quasiHarmonicSubspace = ⊤ :=
      Submodule.sup_orthogonal_of_hasOrthogonalProjection
    have hxtop : x ∈ (M.starSubspace ⊔ M.localLoopSubspace) ⊔ M.quasiHarmonicSubspace := by
      rw [htop]; trivial
    rw [Submodule.mem_sup] at hxtop
    obtain ⟨w, hw, h, hh, rfl⟩ := hxtop
    rw [Submodule.mem_sup] at hw
    obtain ⟨s, hs, l, hl, rfl⟩ := hw
    have hs0 : s = 0 := by
      have h1 : inner ℝ s (s + l + h) = 0 := hx s hs
      have h2 : inner ℝ s l = 0 := M.starSubspace_orthogonal_localLoopSubspace hs hl
      have h3 : inner ℝ s h = 0 := hh s (Submodule.mem_sup_left hs)
      rw [inner_add_right, inner_add_right, h2, h3, add_zero, add_zero] at h1
      exact inner_self_eq_zero.mp h1
    rw [hs0, zero_add, add_comm]
    exact Submodule.add_mem_sup hh hl
  · refine sup_le ?_ ?_
    · rw [quasiHarmonicSubspace, ← Submodule.inf_orthogonal]
      exact inf_le_left
    · intro x hx y hy
      exact M.starSubspace_orthogonal_localLoopSubspace hy hx

/-- Additive form of Euler's relation for the quasi-harmonic subspace:
`dim W^H + |F| + |V| = |E| + 2`. -/
theorem finrank_quasiHarmonicSubspace_add :
    Module.finrank ℝ M.quasiHarmonicSubspace + Fintype.card M.F + Fintype.card M.V =
      Fintype.card M.E + 2 := by
  have hsup :
      Module.finrank ℝ
          (M.starSubspace ⊔ M.localLoopSubspace : Submodule ℝ (EuclideanSpace ℝ M.E)) =
        Module.finrank ℝ M.starSubspace + Module.finrank ℝ M.localLoopSubspace := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq M.starSubspace M.localLoopSubspace
    rw [M.disjoint_starSubspace_localLoopSubspace.eq_bot, finrank_bot, add_zero] at h
    exact h
  have horth := Submodule.finrank_add_finrank_orthogonal (M.starSubspace ⊔ M.localLoopSubspace)
  rw [hsup, finrank_starSubspace, finrank_localLoopSubspace, finrank_euclideanSpace] at horth
  have hF : 1 ≤ Fintype.card M.F := Fintype.card_pos
  have hV : 1 ≤ Fintype.card M.V := Fintype.card_pos
  change Module.finrank ℝ (M.starSubspace ⊔ M.localLoopSubspace)ᗮ + _ + _ = _
  omega

/-- Euler inequality `|F| + |V| ≤ |E| + 2` for every closed orientable surface mesh. -/
theorem card_faces_add_card_vertices_le :
    Fintype.card M.F + Fintype.card M.V ≤ Fintype.card M.E + 2 := by
  have h := M.finrank_quasiHarmonicSubspace_add
  omega

/-- Exact dimension formula for the quasi-harmonic subspace in `ℕ`:
`dim W^H = |E| + 2 - |F| - |V|`. -/
theorem finrank_quasiHarmonicSubspace :
    Module.finrank ℝ M.quasiHarmonicSubspace =
      Fintype.card M.E + 2 - Fintype.card M.F - Fintype.card M.V := by
  have h := M.finrank_quasiHarmonicSubspace_add
  omega

/-- Integer form of Euler's genus formula: `(dim W^H : ℤ) = |E| - |F| - |V| + 2`. -/
theorem finrank_quasiHarmonicSubspace_int :
    (Module.finrank ℝ M.quasiHarmonicSubspace : ℤ) =
      (Fintype.card M.E : ℤ) - (Fintype.card M.F : ℤ) - (Fintype.card M.V : ℤ) + 2 := by
  have h := M.finrank_quasiHarmonicSubspace_add
  omega

/-- On a triangulated closed orientable surface mesh (where `3 * |F| = 2 * |E|`), Euler's relation
simplifies to `|F| + 4 = 2 * |V| + 2 * dim W^H`. -/
theorem card_faces_add_four_of_isTriangulated (h : M.IsTriangulated) :
    Fintype.card M.F + 4 =
      2 * Fintype.card M.V + 2 * Module.finrank ℝ M.quasiHarmonicSubspace := by
  have hcount := M.three_mul_card_faces_of_isTriangulated h
  have he := M.finrank_quasiHarmonicSubspace_add
  omega

/-- On a triangulated closed orientable surface mesh satisfying `4 < |V| + 2 * dim W^H` (in
particular whenever `|V| > 4` or `dim W^H ≥ 2`), the number of faces strictly exceeds the number
of vertices (`|V| < |F|`). -/
theorem card_vertices_lt_card_faces_of_isTriangulated (h : M.IsTriangulated)
    (hgt : 4 < Fintype.card M.V + 2 * Module.finrank ℝ M.quasiHarmonicSubspace) :
    Fintype.card M.V < Fintype.card M.F := by
  have htri := M.card_faces_add_four_of_isTriangulated h
  omega

end ClosedOrientableSurfaceMesh

/-! ### Concrete triangulated surface mesh witnesses -/

/-- The coherently oriented *tetrahedron* surface mesh with `4` vertices, `6` edges, `4`
triangles, and genus `0`. -/
def tetrahedronMesh : ClosedOrientableSurfaceMesh.{0, 0, 0} where
  V := Fin 4
  E := Fin 6
  F := Fin 4
  vPlus := ![1, 2, 3, 2, 3, 3]
  vMinus := ![0, 0, 0, 1, 1, 2]
  vPlus_ne_vMinus := by decide
  tPlus := ![2, 3, 1, 0, 2, 0]
  tMinus := ![3, 1, 2, 3, 0, 1]
  tPlus_ne_tMinus := by decide
  boundary_sq_zero := fun f v ↦ by
    simp only [← Int.cast_one (R := ℝ), ← Int.cast_neg (R := ℝ), ← Int.cast_zero (R := ℝ),
      ← apply_ite (Int.cast (R := ℝ)), ← Int.cast_mul, ← Int.cast_sum]
    refine congrArg (Int.cast (R := ℝ)) ?_
    fin_cases f <;> fin_cases v <;> decide
  primal_connected := fun u v ↦ by
    have hto : ∀ a : Fin 4,
        Relation.ReflTransGen
          (fun x y ↦ ∃ e : Fin 6,
            (![1, 2, 3, 2, 3, 3] e = x ∧ ![0, 0, 0, 1, 1, 2] e = y) ∨
              (![1, 2, 3, 2, 3, 3] e = y ∧ ![0, 0, 0, 1, 1, 2] e = x)) a 0 := by
      intro a; fin_cases a
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨1, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    have : Std.Symm (fun x y : Fin 4 ↦ ∃ e : Fin 6,
        (![1, 2, 3, 2, 3, 3] e = x ∧ ![0, 0, 0, 1, 1, 2] e = y) ∨
          (![1, 2, 3, 2, 3, 3] e = y ∧ ![0, 0, 0, 1, 1, 2] e = x)) :=
      ⟨fun _ _ ⟨e, he⟩ ↦ ⟨e, he.symm⟩⟩
    exact (hto u).trans (symm (hto v))
  dual_connected := fun f g ↦ by
    let tp : Fin 6 → Fin 4 := ![2, 3, 1, 0, 2, 0]
    let tm : Fin 6 → Fin 4 := ![3, 1, 2, 3, 0, 1]
    have hto : ∀ a : Fin 4,
        Relation.ReflTransGen
          (fun x y ↦ ∃ e : Fin 6, (tp e = x ∧ tm e = y) ∨ (tp e = y ∧ tm e = x)) a 0 := by
      intro a; fin_cases a
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨5, Or.inr ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨4, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨3, Or.inr ⟨rfl, rfl⟩⟩
    have : Std.Symm (fun x y ↦ ∃ e : Fin 6, (tp e = x ∧ tm e = y) ∨ (tp e = y ∧ tm e = x)) :=
      ⟨fun _ _ ⟨e, he⟩ ↦ ⟨e, he.symm⟩⟩
    exact (hto f).trans (symm (hto g))

/-- The tetrahedron mesh has `4` vertices. -/
@[simp] theorem card_vertices_tetrahedronMesh : Fintype.card tetrahedronMesh.V = 4 := by
  decide

/-- The tetrahedron mesh has `6` edges. -/
@[simp] theorem card_edges_tetrahedronMesh : Fintype.card tetrahedronMesh.E = 6 := by
  decide

/-- The tetrahedron mesh has `4` faces. -/
@[simp] theorem card_faces_tetrahedronMesh : Fintype.card tetrahedronMesh.F = 4 := by
  decide

/-- The tetrahedron mesh is triangulated (every face has `3` incident edges). -/
theorem tetrahedronMesh_isTriangulated : tetrahedronMesh.IsTriangulated := by
  intro f
  fin_cases f <;> decide

/-- The tetrahedron mesh is simply connected (`dim W^H = 0`). -/
@[simp] theorem finrank_quasiHarmonicSubspace_tetrahedronMesh :
    Module.finrank ℝ tetrahedronMesh.quasiHarmonicSubspace = 0 := by
  rw [ClosedOrientableSurfaceMesh.finrank_quasiHarmonicSubspace, card_edges_tetrahedronMesh,
    card_faces_tetrahedronMesh, card_vertices_tetrahedronMesh]

/-- The coherently oriented *octahedron* surface mesh with `6` vertices, `12` edges, `8`
triangles, genus `0`, and strictly more faces than vertices (`8 > 6`). -/
def octahedronMesh : ClosedOrientableSurfaceMesh.{0, 0, 0} where
  V := Fin 6
  E := Fin 12
  F := Fin 8
  vPlus := ![2, 1, 3, 0, 4, 4, 4, 4, 5, 5, 5, 5]
  vMinus := ![0, 2, 1, 3, 0, 2, 1, 3, 0, 2, 1, 3]
  vPlus_ne_vMinus := by decide
  tPlus := ![0, 1, 2, 3, 3, 0, 1, 2, 4, 5, 6, 7]
  tMinus := ![4, 5, 6, 7, 0, 1, 2, 3, 7, 4, 5, 6]
  tPlus_ne_tMinus := by decide
  boundary_sq_zero := fun f v ↦ by
    simp only [← Int.cast_one (R := ℝ), ← Int.cast_neg (R := ℝ), ← Int.cast_zero (R := ℝ),
      ← apply_ite (Int.cast (R := ℝ)), ← Int.cast_mul, ← Int.cast_sum]
    refine congrArg (Int.cast (R := ℝ)) ?_
    fin_cases f <;> fin_cases v <;> decide
  primal_connected := fun u v ↦ by
    let vp : Fin 12 → Fin 6 := ![2, 1, 3, 0, 4, 4, 4, 4, 5, 5, 5, 5]
    let vm : Fin 12 → Fin 6 := ![0, 2, 1, 3, 0, 2, 1, 3, 0, 2, 1, 3]
    have hto : ∀ a : Fin 6,
        Relation.ReflTransGen
          (fun x y ↦ ∃ e : Fin 12, (vp e = x ∧ vm e = y) ∨ (vp e = y ∧ vm e = x)) a 4 := by
      intro a; fin_cases a
      · exact Relation.ReflTransGen.single ⟨4, Or.inr ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨6, Or.inr ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨5, Or.inr ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨7, Or.inr ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single ⟨8, Or.inl ⟨rfl, rfl⟩⟩).trans
          (Relation.ReflTransGen.single ⟨4, Or.inr ⟨rfl, rfl⟩⟩)
    have : Std.Symm (fun x y ↦ ∃ e : Fin 12, (vp e = x ∧ vm e = y) ∨ (vp e = y ∧ vm e = x)) :=
      ⟨fun _ _ ⟨e, he⟩ ↦ ⟨e, he.symm⟩⟩
    exact (hto u).trans (symm (hto v))
  dual_connected := fun f g ↦ by
    let tp : Fin 12 → Fin 8 := ![0, 1, 2, 3, 3, 0, 1, 2, 4, 5, 6, 7]
    let tm : Fin 12 → Fin 8 := ![4, 5, 6, 7, 0, 1, 2, 3, 7, 4, 5, 6]
    have hto : ∀ a : Fin 8,
        Relation.ReflTransGen
          (fun x y ↦ ∃ e : Fin 12, (tp e = x ∧ tm e = y) ∨ (tp e = y ∧ tm e = x)) a 0 := by
      intro a; fin_cases a
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨5, Or.inr ⟨rfl, rfl⟩⟩
      · exact (Relation.ReflTransGen.single ⟨6, Or.inr ⟨rfl, rfl⟩⟩).trans
          (Relation.ReflTransGen.single ⟨5, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Relation.ReflTransGen.single ⟨4, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
      · exact (Relation.ReflTransGen.single ⟨1, Or.inr ⟨rfl, rfl⟩⟩).trans
          (Relation.ReflTransGen.single ⟨5, Or.inr ⟨rfl, rfl⟩⟩)
      · exact (Relation.ReflTransGen.single ⟨2, Or.inr ⟨rfl, rfl⟩⟩).trans
          ((Relation.ReflTransGen.single ⟨6, Or.inr ⟨rfl, rfl⟩⟩).trans
            (Relation.ReflTransGen.single ⟨5, Or.inr ⟨rfl, rfl⟩⟩))
      · exact (Relation.ReflTransGen.single ⟨3, Or.inr ⟨rfl, rfl⟩⟩).trans
          (Relation.ReflTransGen.single ⟨4, Or.inl ⟨rfl, rfl⟩⟩)
    have : Std.Symm (fun x y ↦ ∃ e : Fin 12, (tp e = x ∧ tm e = y) ∨ (tp e = y ∧ tm e = x)) :=
      ⟨fun _ _ ⟨e, he⟩ ↦ ⟨e, he.symm⟩⟩
    exact (hto f).trans (symm (hto g))

/-- The octahedron mesh has `6` vertices. -/
@[simp] theorem card_vertices_octahedronMesh : Fintype.card octahedronMesh.V = 6 := by
  decide

/-- The octahedron mesh has `12` edges. -/
@[simp] theorem card_edges_octahedronMesh : Fintype.card octahedronMesh.E = 12 := by
  decide

/-- The octahedron mesh has `8` faces. -/
@[simp] theorem card_faces_octahedronMesh : Fintype.card octahedronMesh.F = 8 := by
  decide

/-- The octahedron mesh is triangulated (every face has `3` incident edges). -/
theorem octahedronMesh_isTriangulated : octahedronMesh.IsTriangulated := by
  intro f
  fin_cases f <;> decide

/-- The octahedron mesh is simply connected (`dim W^H = 0`). -/
@[simp] theorem finrank_quasiHarmonicSubspace_octahedronMesh :
    Module.finrank ℝ octahedronMesh.quasiHarmonicSubspace = 0 := by
  rw [ClosedOrientableSurfaceMesh.finrank_quasiHarmonicSubspace, card_edges_octahedronMesh,
    card_faces_octahedronMesh, card_vertices_octahedronMesh]

/-- The octahedron mesh has strictly more faces than vertices (`6 < 8`). -/
theorem card_vertices_lt_card_faces_octahedronMesh :
    Fintype.card octahedronMesh.V < Fintype.card octahedronMesh.F := by
  rw [card_vertices_octahedronMesh, card_faces_octahedronMesh]
  norm_num

private def torus7Step : Fin 3 → ZMod 7
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

private def torus7TPlus : ZMod 7 × Fin 3 → ZMod 7 × Bool
  | (i, ⟨0, _⟩) => (i, false)
  | (i, ⟨1, _⟩) => (i - 1, false)
  | (i, ⟨2, _⟩) => (i, true)

private def torus7TMinus : ZMod 7 × Fin 3 → ZMod 7 × Bool
  | (i, ⟨0, _⟩) => (i - 2, true)
  | (i, ⟨1, _⟩) => (i, true)
  | (i, ⟨2, _⟩) => (i, false)

/-- The *seven-vertex minimal torus* triangulation on `ZMod 7` with `7` vertices, `21` edges, `14`
oriented triangles `(i, i + 1, i + 3)` and `(i, i + 3, i + 2)` (`i : ZMod 7`), and genus `1`
(`dim W^H = 2`). -/
def torus7Mesh : ClosedOrientableSurfaceMesh.{0, 0, 0} where
  V := ZMod 7
  E := ZMod 7 × Fin 3
  F := ZMod 7 × Bool
  vPlus e := e.1 + torus7Step e.2
  vMinus e := e.1
  vPlus_ne_vMinus := by
    rintro ⟨i, k⟩ h
    have hk : torus7Step k = 0 := by linear_combination h
    fin_cases k <;> exact absurd hk (by decide)
  tPlus := torus7TPlus
  tMinus := torus7TMinus
  tPlus_ne_tMinus := by
    rintro ⟨i, k⟩ h
    fin_cases k <;> simp [torus7TPlus, torus7TMinus] at h
  boundary_sq_zero := fun f v ↦ by
    simp only [← Int.cast_one (R := ℝ), ← Int.cast_neg (R := ℝ), ← Int.cast_zero (R := ℝ),
      ← apply_ite (Int.cast (R := ℝ)), ← Int.cast_mul, ← Int.cast_sum]
    refine congrArg (Int.cast (R := ℝ)) ?_
    rcases f with ⟨j, b⟩
    fin_cases j <;> cases b <;> fin_cases v <;> decide
  primal_connected := fun u v ↦ by
    let adj : ZMod 7 → ZMod 7 → Prop := fun x y ↦
      ∃ e : ZMod 7 × Fin 3,
        (e.1 + torus7Step e.2 = x ∧ e.1 = y) ∨ (e.1 + torus7Step e.2 = y ∧ e.1 = x)
    have hadd : ∀ n : ℕ, Relation.ReflTransGen adj ((n : ZMod 7)) 0 := by
      intro n
      induction n with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        push_cast
        exact (Relation.ReflTransGen.single ⟨(k, 0), Or.inl ⟨rfl, rfl⟩⟩).trans ih
    have hu : Relation.ReflTransGen adj u 0 := by
      simpa only [ZMod.natCast_zmod_val] using hadd u.val
    have hv : Relation.ReflTransGen adj v 0 := by
      simpa only [ZMod.natCast_zmod_val] using hadd v.val
    have : Std.Symm adj := ⟨fun _ _ ⟨e, he⟩ ↦ ⟨e, he.symm⟩⟩
    exact hu.trans (symm hv)
  dual_connected := fun f g ↦ by
    let adj : ZMod 7 × Bool → ZMod 7 × Bool → Prop := fun x y ↦
      ∃ e : ZMod 7 × Fin 3,
        (torus7TPlus e = x ∧ torus7TMinus e = y) ∨ (torus7TPlus e = y ∧ torus7TMinus e = x)
    have hflip : ∀ i : ZMod 7, adj (i, true) (i, false) := fun i ↦ ⟨(i, 2), Or.inl ⟨rfl, rfl⟩⟩
    have hstep : ∀ i : ZMod 7, Relation.ReflTransGen adj (i + 1, false) (i, false) := fun i ↦
      (Relation.ReflTransGen.single ⟨(i + 1, 2), Or.inr ⟨rfl, rfl⟩⟩).trans
        (Relation.ReflTransGen.single ⟨(i + 1, 1), Or.inr ⟨by simp [torus7TPlus], rfl⟩⟩)
    have hadd : ∀ n : ℕ, Relation.ReflTransGen adj ((n : ZMod 7), false) (0, false) := by
      intro n
      induction n with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        push_cast
        exact (hstep k).trans ih
    have hto : ∀ h : ZMod 7 × Bool, Relation.ReflTransGen adj h (0, false) := by
      rintro ⟨i, b⟩
      have hi : Relation.ReflTransGen adj (i, false) (0, false) := by
        simpa only [ZMod.natCast_zmod_val] using hadd i.val
      cases b
      · exact hi
      · exact (Relation.ReflTransGen.single (hflip i)).trans hi
    have : Std.Symm adj := ⟨fun _ _ ⟨e, he⟩ ↦ ⟨e, he.symm⟩⟩
    exact (hto f).trans (symm (hto g))

/-- The seven-vertex minimal torus mesh has `7` vertices. -/
@[simp] theorem card_vertices_torus7Mesh : Fintype.card torus7Mesh.V = 7 :=
  ZMod.card 7

/-- The seven-vertex minimal torus mesh has `21` edges. -/
@[simp] theorem card_edges_torus7Mesh : Fintype.card torus7Mesh.E = 21 := by
  change Fintype.card (ZMod 7 × Fin 3) = 21
  simp [Fintype.card_prod, ZMod.card]

/-- The seven-vertex minimal torus mesh has `14` faces. -/
@[simp] theorem card_faces_torus7Mesh : Fintype.card torus7Mesh.F = 14 := by
  change Fintype.card (ZMod 7 × Bool) = 14
  simp [Fintype.card_prod, ZMod.card]

/-- The seven-vertex minimal torus mesh is triangulated (every face has `3` incident edges). -/
theorem torus7Mesh_isTriangulated : torus7Mesh.IsTriangulated := by
  intro (f : ZMod 7 × Bool)
  change (Finset.univ.filter fun e : ZMod 7 × Fin 3 ↦
    torus7TPlus e = f ∨ torus7TMinus e = f).card = 3
  rcases f with ⟨i, b⟩
  cases b
  · have hset : (Finset.univ.filter fun e : ZMod 7 × Fin 3 ↦
        torus7TPlus e = (i, false) ∨ torus7TMinus e = (i, false)) =
        {(i, 0), (i + 1, 1), (i, 2)} := by
      ext ⟨j, k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases k <;> simp [torus7TPlus, torus7TMinus, sub_eq_iff_eq_add]
    rw [hset]
    simp
  · have hset : (Finset.univ.filter fun e : ZMod 7 × Fin 3 ↦
        torus7TPlus e = (i, true) ∨ torus7TMinus e = (i, true)) =
        {(i + 2, 0), (i, 1), (i, 2)} := by
      ext ⟨j, k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases k <;> simp [torus7TPlus, torus7TMinus, sub_eq_iff_eq_add]
    rw [hset]
    simp

/-- The seven-vertex minimal torus mesh has genus `1`, i.e., `dim W^H = 2`. -/
@[simp] theorem finrank_quasiHarmonicSubspace_torus7Mesh :
    Module.finrank ℝ torus7Mesh.quasiHarmonicSubspace = 2 := by
  rw [ClosedOrientableSurfaceMesh.finrank_quasiHarmonicSubspace, card_edges_torus7Mesh,
    card_faces_torus7Mesh, card_vertices_torus7Mesh]

/-- The seven-vertex minimal torus mesh has strictly more faces than vertices (`7 < 14`). -/
theorem card_vertices_lt_card_faces_torus7Mesh :
    Fintype.card torus7Mesh.V < Fintype.card torus7Mesh.F := by
  rw [card_vertices_torus7Mesh, card_faces_torus7Mesh]
  norm_num

end BoundaryElement
