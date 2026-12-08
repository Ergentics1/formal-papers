module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgeContraction
public import PaperLib.AlgebraicTopology.SimplicialComplex.PLSubdivision
public import PaperLib.Meta.Megatheorem
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.PL
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.PL.Ball
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import TauCeti.Geometry.Manifold.PLGroupoid.Map

import PaperLib.AlgebraicTopology.SimplicialComplex.AlexanderNewman
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.PL
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.PL

/-!
# Piecewise-Linear Triangulations, PL Embeddings, and Alexander--Newman--Zeeman Pillars

This module develops genuine piecewise-linear manifold triangulations (with and without boundary)
and piecewise-linear / simplexwise-linear embeddings of finite simplicial complexes into PL
`d`-manifolds on `TauCeti`'s canonical `ModelWithCorners` / `PLGroupoid` carriers:

- `TauCeti.PLGroupoid I` (`HasGroupoid M (PLGroupoid I)` for `I : ModelWithCorners ℝ E H` with
  `Module.finrank ℝ E = d`) for PL `d`-manifolds (covering both boundaryless Euclidean models
  `𝓘(ℝ, Fin d → ℝ)` / `𝓘(ℝ, EuclideanSpace ℝ (Fin d))` and half-space models with boundary
  `modelWithCornersHalfSpace (Fin (d - 1) → ℝ)`);
- `AbstractSimplicialComplex.Realization` and `PreAbstractSimplicialComplex.PLHomeomorphic` for
  weak polyhedra and piecewise-linear homeomorphisms;
- `PreAbstractSimplicialComplex.IsCombinatorialManifold` for combinatorial `d`-manifold
  triangulations;
- `PreAbstractSimplicialComplex.IsEdgeSubdMove`, `IsContractibleEdgeMove`, `IsEdgeMove`, and
  `EdgeMoveReachable` for Alexander--Newman edge subdivisions and valid edge contractions.

It provides:
1. Canonical definitions under standard Lean axioms (`IsPLTriangulation`, `IsPLEmbedding`,
   `IsSimplexwiseLinearEmbedding`, `EdgeMoveEquivalent`), together with relabeling and
   PL-homeomorphism invariance lemmas (`isPLTriangulation_of_plHomeomorphic`,
   `IsPLTriangulation.map_embedding`, `IsPLTriangulation.isPLEmbedding_of_le`).
2. Unmarked base-case theorems and hypothesis-sharpness counterexamples in Lean with standard
   axioms (`isPLTriangulation_zero_singleton`, `standardSimplex_isPLTriangulation`,
   `not_isPLEmbedding_const_simplex_fin_two`, `not_edgeMoveEquivalent_point_to_segment`,
   `not_isPLTriangulation_edgeContract_standardSimplex`).
3. Theorems proved in Lean under standard axioms (`exists_simplexwiseLinearEmbedding_subdivision`,
   `IsPLTriangulation.stellarSubdivision`, `IsPLTriangulation.of_stellarMoveReachable`,
   `IsPLTriangulation.biasedDerivedSubdivision`, `IsPLTriangulation.barycentricSubdivision`,
   `alexander_newman_edgeMoveEquivalent`,
   `plTriangulation_invariant_stellar_and_validEdgeContract`,
   `isEdgeMove_extends_stronglyInduced_plTriangulation`,
   `edgeMoveReachable_extends_stronglyInduced_plTriangulation`), building on
   `PaperLib.AlgebraicTopology.SimplicialComplex.PLSubdivision`,
   `PaperLib.AlgebraicTopology.SimplicialComplex.EdgeContraction`, and
   `PaperLib.AlgebraicTopology.SimplicialComplex.AlexanderNewman`: every PL embedding of a finite
   complex into a PL `d`-manifold becomes simplexwise linear on a finite subdivision, all stellar,
   biased derived, and barycentric subdivisions preserve finite PL triangulations, any two finite
   PL-homeomorphic simplicial complexes are connected by a finite sequence of elementary edge
   subdivisions and valid edge contractions (Alexander 1930; Newman 1931), interior valid edge
   contractions preserve finite PL triangulations and combinatorial sphere links, and
   Alexander--Newman edge moves on a strongly induced interior subcomplex extend to ambient finite
   PL triangulations.
4. One canonical published `megatheorem` pillar for the remaining irreducible PL-topology theorem
   cited by Adiprasito--Patáková (2024):
   - **Zeeman's Triangulation Extension Lemma with Boundary-Collar Interior Placement**
     (`zeeman_triangulation_extension_subdivision`, Zeeman 1963, Chapter 1, Lemma 4;
     Rourke--Sanderson 1972, Theorems 2.11 and 2.25; compare Bing 1983, Section I.2 in
     dimension 3): every simplexwise linear embedding of a finite simplicial complex `X̃` into a
     compact Hausdorff PL `d`-manifold `M` extends (after pushing into `int M` along a boundary
     collar when `d ≥ 1`) to a finite PL triangulation `M̃` of `M` containing some subdivision of
     `X̃` (`PLHomeomorphic`) as a subcomplex of interior vertices (`IsCombinatorialSphere` links).

## Main declarations

- **Canonical PL triangulation and embedding definitions (under standard Lean axioms)**:
  `PaperLib.PreAbstractSimplicialComplex.IsPLTriangulation`,
  `PaperLib.PreAbstractSimplicialComplex.IsPLEmbedding`,
  `PaperLib.PreAbstractSimplicialComplex.IsSimplexwiseLinearEmbedding`,
  `PaperLib.PreAbstractSimplicialComplex.EdgeMoveEquivalent`.
- **Under standard Lean axioms structural lemmas, base cases & sharpness witnesses**:
  `PaperLib.PreAbstractSimplicialComplex.isPLTriangulation_of_plHomeomorphic`,
  `PaperLib.PreAbstractSimplicialComplex.IsPLTriangulation.map_embedding`,
  `PaperLib.PreAbstractSimplicialComplex.IsPLTriangulation.isPLEmbedding_of_le`,
  `PaperLib.PreAbstractSimplicialComplex.isPLTriangulation_zero_singleton`,
  `PaperLib.PreAbstractSimplicialComplex.standardSimplex_isPLTriangulation`,
  `PaperLib.PreAbstractSimplicialComplex.not_isPLEmbedding_const_simplex_fin_two`,
  `PaperLib.PreAbstractSimplicialComplex.not_edgeMoveEquivalent_point_to_segment`,
  `PaperLib.PreAbstractSimplicialComplex.not_isPLTriangulation_edgeContract_standardSimplex`.
- **Under standard Lean axioms subdivision, Alexander--Newman, edge-contraction, & extension
  theorems**:
  `PaperLib.PreAbstractSimplicialComplex.IsPLTriangulation.stellarSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.IsPLTriangulation.of_stellarMoveReachable`,
  `PaperLib.PreAbstractSimplicialComplex.IsPLTriangulation.biasedDerivedSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.IsPLTriangulation.barycentricSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.exists_simplexwiseLinearEmbedding_subdivision`,
  `PaperLib.PreAbstractSimplicialComplex.alexander_newman_edgeMoveEquivalent`,
  `PaperLib.PreAbstractSimplicialComplex.plTriangulation_invariant_stellar_and_validEdgeContract`,
  `PaperLib.PreAbstractSimplicialComplex.isEdgeMove_extends_stronglyInduced_plTriangulation`,
  `PaperLib.PreAbstractSimplicialComplex.edgeMoveReachable_extends_stronglyInduced_plTriangulation`.
- **Canonical `megatheorem` pillar**:
  `PaperLib.PreAbstractSimplicialComplex.zeeman_triangulation_extension_subdivision`.
-/

public section

open Finset Set Topology TauCeti AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Manifold

namespace PaperLib.PreAbstractSimplicialComplex

/-! ### 1. PL Triangulations, Embeddings, and Relabeling / PL-Homeomorphism Transport -/

section Definitions

universe u v w

/-- A simplicial precomplex `K` on vertex type `ι` is a **PL triangulation** of a PL `d`-manifold
`M` (modelled on `I : ModelWithCorners ℝ E H` with `FiniteDimensional ℝ E`,
`Module.finrank ℝ E = d`, and `HasGroupoid M (PLGroupoid I)`) if:
1. `K` is a combinatorial `d`-manifold (`IsCombinatorialManifold K d`);
2. `M` carries the PL atlas `HasGroupoid M (PLGroupoid I)` with finite-dimensional model `E`
   of rank `d`;
3. there is a homeomorphism `e` from the weak polyhedron of `K` onto `M` whose reading in the
   PL charts of `M` and model `I` is locally piecewise linear in the barycentric coordinates of
   `K`. -/
@[expose]
def IsPLTriangulation {ι : Type u} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (d : ℕ)
    (M : Type v) [TopologicalSpace M] [ChartedSpace H M] : Prop :=
  FiniteDimensional ℝ E ∧
  HasGroupoid M (PLGroupoid I) ∧
  Module.finrank ℝ E = d ∧
  K.IsCombinatorialManifold d ∧
  ∃ e : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ K} ≃ₜ M,
    ∀ x : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ K},
      ∃ U : Set (ι → ℝ), IsOpen U ∧ (x.1.1 : ι → ℝ) ∈ U ∧
        ∃ f : (ι → ℝ) → E,
          IsPLOn f (U ∩ realizedCoords K) ∧
          ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex ι) // y.1.support ∈ K},
            (y.1.1 : ι → ℝ) ∈ U →
              e y ∈ (chartAt H (e x)).source ∧
              f (y.1.1 : ι → ℝ) = I (chartAt H (e x) (e y))

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.IsPLTriangulation`. -/
theorem isPLTriangulation_def {ι : Type u} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (d : ℕ)
    (M : Type v) [TopologicalSpace M] [ChartedSpace H M] :
    IsPLTriangulation K I d M ↔
      FiniteDimensional ℝ E ∧
      HasGroupoid M (PLGroupoid I) ∧
      Module.finrank ℝ E = d ∧
      K.IsCombinatorialManifold d ∧
      ∃ e : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ K} ≃ₜ M,
        ∀ x : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ K},
          ∃ U : Set (ι → ℝ), IsOpen U ∧ (x.1.1 : ι → ℝ) ∈ U ∧
            ∃ f : (ι → ℝ) → E,
              IsPLOn f (U ∩ realizedCoords K) ∧
              ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex ι) // y.1.support ∈ K},
                (y.1.1 : ι → ℝ) ∈ U →
                  e y ∈ (chartAt H (e x)).source ∧
                  f (y.1.1 : ι → ℝ) = I (chartAt H (e x) (e y)) :=
  Iff.rfl

/-- A map `φ` from the weak polyhedron of `X` into a PL `d`-manifold `M` (modelled on `I` with
`FiniteDimensional ℝ E`, `Module.finrank ℝ E = d`, and `HasGroupoid M (PLGroupoid I)`) is a
**piecewise-linear embedding** (`IsPLEmbedding`) if `φ` is a topological embedding
(`Topology.IsEmbedding φ`) and near every point `x` of `|X|`, its reading in `I ∘ chartAt H (φ x)`
extends to a piecewise-linear map on an open neighborhood of `x` in barycentric coordinate space. -/
@[expose]
def IsPLEmbedding {ι : Type u} (X : PreAbstractSimplicialComplex ι)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (d : ℕ)
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M) : Prop :=
  FiniteDimensional ℝ E ∧
  HasGroupoid M (PLGroupoid I) ∧
  Module.finrank ℝ E = d ∧
  Topology.IsEmbedding φ ∧
  ∀ x : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X},
    ∃ U : Set (ι → ℝ), IsOpen U ∧ (x.1.1 : ι → ℝ) ∈ U ∧
      ∃ f : (ι → ℝ) → E,
        IsPLOn f (U ∩ realizedCoords X) ∧
        ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex ι) // y.1.support ∈ X},
          (y.1.1 : ι → ℝ) ∈ U →
            φ y ∈ (chartAt H (φ x)).source ∧
            f (y.1.1 : ι → ℝ) = I (chartAt H (φ x) (φ y))

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.IsPLEmbedding`. -/
theorem isPLEmbedding_def {ι : Type u} (X : PreAbstractSimplicialComplex ι)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (d : ℕ)
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M) :
    IsPLEmbedding X I d φ ↔
      FiniteDimensional ℝ E ∧
      HasGroupoid M (PLGroupoid I) ∧
      Module.finrank ℝ E = d ∧
      Topology.IsEmbedding φ ∧
      ∀ x : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X},
        ∃ U : Set (ι → ℝ), IsOpen U ∧ (x.1.1 : ι → ℝ) ∈ U ∧
          ∃ f : (ι → ℝ) → E,
            IsPLOn f (U ∩ realizedCoords X) ∧
            ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex ι) // y.1.support ∈ X},
              (y.1.1 : ι → ℝ) ∈ U →
                φ y ∈ (chartAt H (φ x)).source ∧
                f (y.1.1 : ι → ℝ) = I (chartAt H (φ x) (φ y)) :=
  Iff.rfl

/-- A map `φ` from the weak polyhedron of `X` into a PL `d`-manifold `M` is a
**simplexwise linear embedding** (`IsSimplexwiseLinearEmbedding`) if `φ` is a piecewise-linear
embedding (`IsPLEmbedding X I d φ`) such that on every face `σ ∈ X`, the closed simplex of `σ`
maps into a PL chart `c ∈ (PLGroupoid I).maximalAtlas M` in which `I ∘ c ∘ φ` agrees with a
single continuous affine map `A : (ι → ℝ) →ᴬ[ℝ] E`. -/
@[expose]
def IsSimplexwiseLinearEmbedding {ι : Type u} (X : PreAbstractSimplicialComplex ι)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (d : ℕ)
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M) : Prop :=
  IsPLEmbedding X I d φ ∧
  ∀ σ ∈ X, ∃ c ∈ (PLGroupoid I).maximalAtlas M,
    ∃ A : (ι → ℝ) →ᴬ[ℝ] E,
      ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex ι) // y.1.support ∈ X},
        y.1.1.support ⊆ σ → φ y ∈ c.source ∧ I (c (φ y)) = A (y.1.1 : ι → ℝ)

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.IsSimplexwiseLinearEmbedding`.
-/
theorem isSimplexwiseLinearEmbedding_def {ι : Type u} (X : PreAbstractSimplicialComplex ι)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (d : ℕ)
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M) :
    IsSimplexwiseLinearEmbedding X I d φ =
      (IsPLEmbedding X I d φ ∧
      ∀ σ ∈ X, ∃ c ∈ (PLGroupoid I).maximalAtlas M,
        ∃ A : (ι → ℝ) →ᴬ[ℝ] E,
          ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex ι) // y.1.support ∈ X},
            y.1.1.support ⊆ σ → φ y ∈ c.source ∧ I (c (φ y)) = A (y.1.1 : ι → ℝ)) :=
  rfl

/-- Characterization of `PaperLib.PreAbstractSimplicialComplex.IsSimplexwiseLinearEmbedding`. -/
@[grind =]
theorem isSimplexwiseLinearEmbedding_iff {ι : Type u} {X : PreAbstractSimplicialComplex ι}
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {d : ℕ}
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    {φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M} :
    IsSimplexwiseLinearEmbedding X I d φ ↔
      IsPLEmbedding X I d φ ∧
      ∀ σ ∈ X, ∃ c ∈ (PLGroupoid I).maximalAtlas M,
        ∃ A : (ι → ℝ) →ᴬ[ℝ] E,
          ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex ι) // y.1.support ∈ X},
            y.1.1.support ⊆ σ → φ y ∈ c.source ∧ I (c (φ y)) = A (y.1.1 : ι → ℝ) :=
  Iff.rfl

/-- Every simplexwise linear embedding is a piecewise-linear embedding. -/
theorem IsSimplexwiseLinearEmbedding.isPLEmbedding {ι : Type u} {X : PreAbstractSimplicialComplex ι}
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {d : ℕ}
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    {φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M}
    (h : IsSimplexwiseLinearEmbedding X I d φ) :
    IsPLEmbedding X I d φ :=
  h.1

/-- Two simplicial precomplexes `K` (on `ι`) and `L` (on `κ`) are **edge-move equivalent**
(`EdgeMoveEquivalent K L`) if there exist a common vertex type `ω : Type (max u v)` and
injective vertex relabelings `f : ι ↪ ω`, `g : κ ↪ ω` such that `K.map f` can be transformed
into `L.map g` by a finite sequence of elementary edge subdivisions (`IsEdgeSubdMove`) and valid
edge contractions (`IsContractibleEdgeMove`). -/
@[expose]
def EdgeMoveEquivalent {ι : Type u} {κ : Type v}
    (K : PreAbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex κ) : Prop :=
  ∃ (ω : Type (max u v)) (_ : DecidableEq ω) (f : ι ↪ ω) (g : κ ↪ ω),
    EdgeMoveReachable (K.map f) (L.map g)

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.EdgeMoveEquivalent`. -/
theorem edgeMoveEquivalent_def {ι : Type u} {κ : Type v}
    (K : PreAbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex κ) :
    EdgeMoveEquivalent K L =
      ∃ (ω : Type (max u v)) (_ : DecidableEq ω) (f : ι ↪ ω) (g : κ ↪ ω),
        EdgeMoveReachable (K.map f) (L.map g) :=
  rfl

/-- Characterization of `PaperLib.PreAbstractSimplicialComplex.EdgeMoveEquivalent`. -/
@[grind =]
theorem edgeMoveEquivalent_iff {ι : Type u} {κ : Type v}
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ} :
    EdgeMoveEquivalent K L ↔
      ∃ (ω : Type (max u v)) (_ : DecidableEq ω) (f : ι ↪ ω) (g : κ ↪ ω),
        EdgeMoveReachable (K.map f) (L.map g) :=
  Iff.rfl

/-- `EdgeMoveEquivalent` is reflexive. -/
theorem edgeMoveEquivalent_refl {ι : Type u} (K : PreAbstractSimplicialComplex ι) :
    EdgeMoveEquivalent K K := by
  classical
  exact ⟨ι, inferInstance, Function.Embedding.refl ι, Function.Embedding.refl ι,
    Relation.ReflTransGen.refl⟩

/-- One elementary edge subdivision yields `EdgeMoveEquivalent`. -/
theorem edgeMoveEquivalent_of_isEdgeSubdMove {ι : Type u} [DecidableEq ι]
    {K L : PreAbstractSimplicialComplex ι} (h : IsEdgeSubdMove K L) :
    EdgeMoveEquivalent K L := by
  refine ⟨ι, inferInstance, Function.Embedding.refl ι, Function.Embedding.refl ι, ?_⟩
  change EdgeMoveReachable (K.map id) (L.map id)
  rw [map_id, map_id]
  exact Relation.ReflTransGen.single (Or.inl h)

/-- One valid edge contraction yields `EdgeMoveEquivalent`. -/
theorem edgeMoveEquivalent_of_isContractibleEdgeMove {ι : Type u} [DecidableEq ι]
    {K L : PreAbstractSimplicialComplex ι} (h : IsContractibleEdgeMove K L) :
    EdgeMoveEquivalent K L := by
  refine ⟨ι, inferInstance, Function.Embedding.refl ι, Function.Embedding.refl ι, ?_⟩
  change EdgeMoveReachable (K.map id) (L.map id)
  rw [map_id, map_id]
  exact Relation.ReflTransGen.single (Or.inr h)

/-- An injective vertex relabeling yields `EdgeMoveEquivalent`. -/
theorem edgeMoveEquivalent_of_relabeling {ι : Type u} {κ : Type v} [DecidableEq κ]
    (K : PreAbstractSimplicialComplex ι) (f : ι ↪ κ) :
    EdgeMoveEquivalent K (K.map f) := by
  classical
  let eκ : κ ↪ (ι ⊕ κ) := ⟨Sum.inr, Sum.inr_injective⟩
  let eι : ι ↪ (ι ⊕ κ) := f.trans eκ
  refine ⟨ι ⊕ κ, inferInstance, eι, eκ, ?_⟩
  have heq : (K.map f).map eκ = K.map eι := by rw [PreAbstractSimplicialComplex.map_map]; rfl
  rw [heq]
  exact Relation.ReflTransGen.refl

/-- Transport of `IsPLTriangulation` along a `PLHomeomorphic` equivalence whose source is a
combinatorial `d`-manifold. -/
theorem isPLTriangulation_of_plHomeomorphic
    {ι : Type u} [DecidableEq ι] {κ : Type w} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {d : ℕ}
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (hK : IsPLTriangulation K I d M) (hL : L.IsCombinatorialManifold d)
    (hPL : PLHomeomorphic L K) :
    IsPLTriangulation L I d M := by
  obtain ⟨hfd, hgrp, hdim, _, eK, heK⟩ := hK
  obtain ⟨φ, fφ, _, hfφ, _, hφeq, _⟩ := plHomeomorphic_iff.mp hPL
  refine ⟨hfd, hgrp, hdim, hL, φ.trans eK, fun x ↦ ?_⟩
  obtain ⟨U, hUopen, hxU, g, hgPL, hgEq⟩ := heK (φ x)
  have hcont : ContinuousOn fφ (realizedCoords L) := hfφ.continuousOn
  have hmem_pre : (x.1.1 : κ → ℝ) ∈ realizedCoords L ∩ fφ ⁻¹' U :=
    ⟨⟨x, rfl⟩, by simpa only [Set.mem_preimage, hφeq x] using hxU⟩
  have hopen_sub : IsOpen ((↑) ⁻¹' (fφ ⁻¹' U) : Set (realizedCoords L)) :=
    (continuousOn_iff_continuous_domRestrict.mp hcont).isOpen_preimage U hUopen
  rw [isOpen_induced_iff] at hopen_sub
  obtain ⟨V, hVopen, hVeq⟩ := hopen_sub
  have hxV : (x.1.1 : κ → ℝ) ∈ V := by
    have : (⟨(x.1.1 : κ → ℝ), ⟨x, rfl⟩⟩ : realizedCoords L) ∈ (↑) ⁻¹' V := by
      rw [hVeq]; exact hmem_pre.2
    exact this
  have hmaps : MapsTo fφ (V ∩ realizedCoords L) (U ∩ realizedCoords K) := by
    rintro z ⟨hzV, hzL⟩
    have hz_in : (⟨z, hzL⟩ : realizedCoords L) ∈ (↑) ⁻¹' (fφ ⁻¹' U) := by
      rw [← hVeq]; exact hzV
    obtain ⟨y, rfl⟩ := hzL
    exact ⟨hz_in, ⟨φ y, (hφeq y).symm⟩⟩
  refine ⟨V, hVopen, hxV, g ∘ fφ, hgPL.comp (hfφ.mono Set.inter_subset_right) hmaps,
    fun y hyV ↦ ?_⟩
  have hyU : ((φ y).1.1 : ι → ℝ) ∈ U := by
    rw [← hφeq y]
    exact (hmaps ⟨hyV, ⟨y, rfl⟩⟩).1
  obtain ⟨hsrc, hval⟩ := hgEq (φ y) hyU
  exact ⟨hsrc, by simpa only [Function.comp_apply, Homeomorph.trans_apply, hφeq y] using hval⟩

/-- Relabeling a PL triangulation along an injective map `f : ι ↪ κ` yields a PL triangulation of
the same PL `d`-manifold `M`. -/
theorem IsPLTriangulation.map_embedding
    {ι : Type u} [DecidableEq ι] {κ : Type w} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι}
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {d : ℕ}
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (hK : IsPLTriangulation K I d M) (f : ι ↪ κ) :
    IsPLTriangulation (K.map f) I d M :=
  isPLTriangulation_of_plHomeomorphic hK (hK.2.2.2.1.map f f.injective)
    (PLHomeomorphic.relabeling K f).symm

/-- Inclusion of a subcomplex `X ≤ M'` inside a PL triangulation `M'` of `M` induces a canonical
PL embedding of `|X|` into `M`. -/
theorem IsPLTriangulation.isPLEmbedding_of_le
    {ι : Type u} [DecidableEq ι] {X M' : PreAbstractSimplicialComplex ι}
    (hXM : X ≤ M')
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {d : ℕ}
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (hM' : IsPLTriangulation M' I d M) :
    ∃ φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M,
      IsPLEmbedding X I d φ := by
  obtain ⟨hfd, hgrp, hdim, _, e, he⟩ := hM'
  let incl : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} →
      {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ M'} :=
    fun x ↦ ⟨x.1, hXM x.2⟩
  have hincl_emb : Topology.IsEmbedding incl :=
    Topology.IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      Topology.IsEmbedding.subtypeVal
  refine ⟨e ∘ incl, hfd, hgrp, hdim, e.isEmbedding.comp hincl_emb, fun x ↦ ?_⟩
  obtain ⟨U, hUopen, hxU, f, hfPL, hfEq⟩ := he (incl x)
  have hsub : realizedCoords X ⊆ realizedCoords M' := by
    rintro _ ⟨y, rfl⟩
    exact ⟨incl y, rfl⟩
  refine ⟨U, hUopen, hxU, f, hfPL.mono (inter_subset_inter_right U hsub), fun y hyU ↦ ?_⟩
  exact hfEq (incl y) hyU

end Definitions

/-! ### 2. Base Cases and Hypothesis-Sharpness Counterexamples (Standard Axioms) -/

section BaseCasesAndSharpness

/-- **Base case (0-dimensional PL manifold)**: any single-vertex `0`-simplex `simplex {v}` is an
unconditional PL triangulation of the `0`-dimensional Euclidean space `Fin 0 → ℝ` (modelled on
`𝓘(ℝ, Fin 0 → ℝ)`). -/
theorem isPLTriangulation_zero_singleton {ι : Type*} [DecidableEq ι] (v : ι) :
    IsPLTriangulation (simplex ({v} : Finset ι)) 𝓘(ℝ, Fin 0 → ℝ) 0 (Fin 0 → ℝ) := by
  refine ⟨inferInstance, inferInstance, by simp,
    isCombinatorialManifold_simplex (Finset.card_singleton v), ?_⟩
  have huniq : Unique {x : Realization (⊤ : AbstractSimplicialComplex ι) //
      x.1.support ∈ simplex ({v} : Finset ι)} := by
    let p : Realization (⊤ : AbstractSimplicialComplex ι) :=
      ⟨Finsupp.single v 1, mem_realization_iff.mpr
        ⟨{v}, (⊤ : AbstractSimplicialComplex ι).singleton_mem v, subset_convexHull ℝ _ (by simp)⟩⟩
    have hp : p.1.support ∈ simplex ({v} : Finset ι) := by
      rw [mem_simplex]
      have hsupp : p.1.support = {v} := by simp [p]
      exact ⟨by rw [hsupp]; exact singleton_nonempty v, by rw [hsupp]⟩
    refine ⟨⟨⟨p, hp⟩⟩, fun x ↦ ?_⟩
    apply Subtype.ext; apply Subtype.ext
    ext w
    have hsub : x.1.1.support ⊆ {v} := (mem_simplex.mp x.2).2
    by_cases hwv : w = v
    · subst hwv
      have hsum := Realization.sum_eq_one (⊤ : AbstractSimplicialComplex ι) x.1
      rw [Finsupp.sum] at hsum
      have hne : x.1.1.support.Nonempty := (mem_simplex.mp x.2).1
      have hsupp_eq : x.1.1.support = {w} :=
        Subset.antisymm hsub (by
          obtain ⟨u, hu⟩ := hne
          have huw : u = w := mem_singleton.mp (hsub hu)
          exact singleton_subset_iff.mpr (huw ▸ hu))
      rw [hsupp_eq, Finset.sum_singleton] at hsum
      simp [p, hsum]
    · have hw_not : w ∉ x.1.1.support := fun h ↦ hwv (mem_singleton.mp (hsub h))
      simp [p, hwv, Finsupp.notMem_support_iff.mp hw_not]
  let e : {x : Realization (⊤ : AbstractSimplicialComplex ι) //
      x.1.support ∈ simplex ({v} : Finset ι)} ≃ₜ (Fin 0 → ℝ) :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ default
      left_inv := fun x ↦ (Unique.eq_default x).symm
      right_inv := fun _ ↦ Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  refine ⟨e, fun _ ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ ↦ 0,
    isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ (ι → ℝ) (0 : Fin 0 → ℝ)) _,
    fun _ _ ↦ ⟨Set.mem_univ _, Subsingleton.elim _ _⟩⟩⟩

/-- **Base case (compact PL `(n + 1)`-ball with boundary)**: in every dimension `n : ℕ`, the
standard `(n + 1)`-simplex `simplex Finset.univ` (`Fin (n + 2)`) is a finite PL triangulation
of the compact Hausdorff PL `(n + 1)`-manifold with boundary
`Realization (⊤ : AbstractSimplicialComplex (Fin (n + 2)))` equipped with
`simplexHalfSpacePLChartedSpace n` and modelled on `modelWithCornersHalfSpace (Fin n → ℝ)`. -/
theorem standardSimplex_isPLTriangulation (n : ℕ) :
    let M := Realization (⊤ : AbstractSimplicialComplex (Fin (n + 2)))
    let _ : ChartedSpace {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2} M :=
      simplexHalfSpacePLChartedSpace n
    (simplex (Finset.univ : Finset (Fin (n + 2)))).faces.Finite ∧
    T2Space M ∧
    CompactSpace M ∧
    HasGroupoid M (PLGroupoid (modelWithCornersHalfSpace (Fin n → ℝ))) ∧
    IsPLTriangulation (simplex (Finset.univ : Finset (Fin (n + 2))))
      (modelWithCornersHalfSpace (Fin n → ℝ)) (n + 1) M := by
  dsimp only
  let M := Realization (⊤ : AbstractSimplicialComplex (Fin (n + 2)))
  let _ : ChartedSpace {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2} M := simplexHalfSpacePLChartedSpace n
  have hgrp : HasGroupoid M (PLGroupoid (modelWithCornersHalfSpace (Fin n → ℝ))) :=
    realizationTopHalfSpace_hasGroupoid n
  have hfin : (simplex (Finset.univ : Finset (Fin (n + 2)))).faces.Finite :=
    finite_faces_simplex _
  have hcomb :
      (simplex (Finset.univ : Finset (Fin (n + 2)))).IsCombinatorialManifold (n + 1) :=
    isCombinatorialManifold_simplex (by simp)
  have hdim : Module.finrank ℝ ((Fin n → ℝ) × ℝ) = n + 1 := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  have hmem_simplex : ∀ z : M, z.1.support ∈ simplex (Finset.univ : Finset (Fin (n + 2))) :=
    fun z ↦ mem_simplex.mpr ⟨by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
      have hsum := Realization.sum_eq_one (⊤ : AbstractSimplicialComplex (Fin (n + 2))) z
      simp [hne] at hsum, subset_univ _⟩
  let e : {x : M // x.1.support ∈ simplex (Finset.univ : Finset (Fin (n + 2)))} ≃ₜ M :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, hmem_simplex z⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  refine ⟨hfin, inferInstance, inferInstance, hgrp,
    ⟨inferInstance, hgrp, hdim, hcomb, e, fun x ↦ ?_⟩⟩
  have hmem_atlas :
      chartAt {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2} (e x) ∈
        atlas {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2} M :=
    chart_mem_atlas _ (e x)
  rw [simplexHalfSpacePLChartedSpace_atlas] at hmem_atlas
  obtain ⟨v, hv_eq⟩ := hmem_atlas
  have hemb_coords : Topology.IsEmbedding
      (fun y : {y : M // y.1.support ∈ simplex (Finset.univ : Finset (Fin (n + 2)))} ↦
        (y.1.1 : Fin (n + 2) → ℝ)) := by
    have htop_emb := (realizationTopHomeomorphStdSimplex (ι := Fin (n + 2))).isEmbedding
    have hstd := Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))
    have hcomp : (fun z : M ↦ (z.1 : Fin (n + 2) → ℝ)) =
        ((⇑) ∘ Convexity.StdSimplex.weights) ∘
          realizationTopHomeomorphStdSimplex (ι := Fin (n + 2)) := by
      funext z i
      exact (realizationTopHomeomorphStdSimplex_apply z i).symm
    rw [show (fun y : {y : M // y.1.support ∈ simplex (Finset.univ : Finset (Fin (n + 2)))} ↦
          (y.1.1 : Fin (n + 2) → ℝ)) = (fun z : M ↦ (z.1 : Fin (n + 2) → ℝ)) ∘ Subtype.val from rfl,
      hcomp]
    exact (hstd.comp htop_emb).comp Topology.IsEmbedding.subtypeVal
  have hopen_pre :
      IsOpen (e ⁻¹' (chartAt {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2} (e x)).source) :=
    (chartAt {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2} (e x)).open_source.preimage e.continuous
  rw [hemb_coords.isOpen_iff] at hopen_pre
  obtain ⟨U, hUopen, hUeq⟩ := hopen_pre
  have hxU : (x.1.1 : Fin (n + 2) → ℝ) ∈ U := by
    have hx_src : x ∈ e ⁻¹' (chartAt {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2} (e x)).source :=
      mem_chart_source _ (e x)
    rw [← hUeq] at hx_src
    exact hx_src
  let f : (Fin (n + 2) → ℝ) → ((Fin n → ℝ) × ℝ) :=
    coordinateSimplexHalfSpaceMap v ∘ simplexBoundaryCoordinateMap n
  have hfPL : IsPLOn f (U ∩ realizedCoords (simplex (Finset.univ : Finset (Fin (n + 2))))) :=
    ((isPiecewiseAffineOn_coordinateSimplexHalfSpaceMap v).isPLOn.comp
      (isPLOn_continuousAffineMap (simplexBoundaryCoordinateMap n).toContinuousAffineMap univ)
      (mapsTo_univ _ _)).mono (subset_univ _)
  refine ⟨U, hUopen, hxU, f, hfPL, fun y hyU ↦ ?_⟩
  have hy_src : e y ∈ (chartAt {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2} (e x)).source := by
    change y ∈ e ⁻¹' (chartAt {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2} (e x)).source
    rw [← hUeq]
    exact hyU
  refine ⟨hy_src, ?_⟩
  change f (y.1.1 : Fin (n + 2) → ℝ) =
    modelWithCornersHalfSpace (Fin n → ℝ) (chartAt {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2} (e x) (e y))
  rw [← hv_eq, modelWithCornersHalfSpace_apply, coe_simplexHalfSpacePLChart_apply]
  rfl

/-- **Hypothesis-sharpness counterexample (injectivity for PL embeddings)**: a constant map from
the `1`-simplex `simplex univ` (`Fin 2`) into `Fin 1 → ℝ` is globally affine and PL, yet fails to
be a PL embedding because it identifies the two distinct vertices `0` and `1`. -/
theorem not_isPLEmbedding_const_simplex_fin_two :
    ¬ IsPLEmbedding (simplex (Finset.univ : Finset (Fin 2))) 𝓘(ℝ, Fin 1 → ℝ) 1
      (M := Fin 1 → ℝ) (fun _ ↦ 0) := by
  intro h
  have hinj := h.2.2.2.1.injective
  let x0 : {x : Realization (⊤ : AbstractSimplicialComplex (Fin 2)) //
      x.1.support ∈ simplex (Finset.univ : Finset (Fin 2))} :=
    ⟨⟨Finsupp.single 0 1, mem_realization_iff.mpr
      ⟨{0}, (⊤ : AbstractSimplicialComplex (Fin 2)).singleton_mem 0,
        subset_convexHull ℝ _ (by simp)⟩⟩,
      mem_simplex.mpr ⟨by simp, subset_univ _⟩⟩
  let x1 : {x : Realization (⊤ : AbstractSimplicialComplex (Fin 2)) //
      x.1.support ∈ simplex (Finset.univ : Finset (Fin 2))} :=
    ⟨⟨Finsupp.single 1 1, mem_realization_iff.mpr
      ⟨{1}, (⊤ : AbstractSimplicialComplex (Fin 2)).singleton_mem 1,
        subset_convexHull ℝ _ (by simp)⟩⟩,
      mem_simplex.mpr ⟨by simp, subset_univ _⟩⟩
  have h01 : x0 = x1 := hinj rfl
  have hval := congrArg (fun z ↦ z.1.1 0) h01
  simp [x0, x1] at hval

/-- **Hypothesis-sharpness counterexample (PL homeomorphism for Alexander--Newman)**: a
`0`-simplex (`simplex {0}` on `Fin 1`) and a `1`-simplex (`simplex univ` on `Fin 2`) are both
finite and contractible, yet they are NOT edge-move equivalent because no edge move can apply to
a `0`-dimensional complex. -/
theorem not_edgeMoveEquivalent_point_to_segment :
    ¬ EdgeMoveEquivalent (simplex ({0} : Finset (Fin 1)))
        (simplex (Finset.univ : Finset (Fin 2))) := by
  rintro ⟨ω, _, f, g, hreach⟩
  have hcard_le : ∀ σ ∈ (simplex ({0} : Finset (Fin 1))).map f, σ.card ≤ 1 := by
    intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hσ
    have hτsub : τ ⊆ {0} := (mem_simplex.mp hτ).2
    calc
      (τ.image f).card ≤ τ.card := Finset.card_image_le
      _ ≤ ({0} : Finset (Fin 1)).card := Finset.card_le_card hτsub
      _ = 1 := Finset.card_singleton 0
  have hpres : ∀ {K L : PreAbstractSimplicialComplex ω},
      EdgeMoveReachable K L → (∀ σ ∈ K, σ.card ≤ 1) → ∀ σ ∈ L, σ.card ≤ 1 := by
    intro K L hr
    induction hr with
    | refl => exact fun h ↦ h
    | tail _ hstep ih =>
      intro hK
      have hmid := ih hK
      rcases hstep with ⟨u, v, _, huv, he, _, _⟩ | ⟨u, v, hvalid, _⟩
      · have hle := hmid {u, v} he
        rw [Finset.card_pair huv] at hle
        omega
      · have hle := hmid {u, v} hvalid.2.1
        rw [Finset.card_pair hvalid.1] at hle
        omega
  have hfinal := hpres hreach hcard_le
  have hmem : (Finset.univ : Finset (Fin 2)).image g ∈
      (simplex (Finset.univ : Finset (Fin 2))).map g :=
    mem_map_iff.mpr ⟨Finset.univ, self_mem_simplex.mpr (by decide), rfl⟩
  have hle := hfinal _ hmem
  rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- **Hypothesis-sharpness counterexample (interior-endpoint condition for valid edge
contractions)**: in every positive dimension `n + 1`, the standard `(n + 1)`-simplex
`Δ = simplex Finset.univ` (`Fin (n + 2)`) is a finite PL triangulation of the compact PL
`(n + 1)`-ball `M = Realization ⊤` (`modelWithCornersHalfSpace (Fin n → ℝ)`), and `{0, 1}` is
a valid edge (`IsContractibleEdge Δ 0 1`). However, neither `0` nor `1` is an interior vertex
(their links are combinatorial `n`-balls, not `n`-spheres), and contracting `{0, 1}` drops the
dimension from `n + 1` to `n` so `edgeContract Δ 0 1` is NOT a PL triangulation of `M`. -/
theorem not_isPLTriangulation_edgeContract_standardSimplex (n : ℕ) :
    let M := Realization (⊤ : AbstractSimplicialComplex (Fin (n + 2)))
    let _ : ChartedSpace {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2} M :=
      simplexHalfSpacePLChartedSpace n
    let Δ : PreAbstractSimplicialComplex (Fin (n + 2)) := simplex Finset.univ
    IsPLTriangulation Δ (modelWithCornersHalfSpace (Fin n → ℝ)) (n + 1) M ∧
    IsContractibleEdge Δ 0 1 ∧
    ¬ IsCombinatorialSphere (link Δ {0}) n ∧
    ¬ IsCombinatorialSphere (link Δ {1}) n ∧
    ¬ IsPLTriangulation (edgeContract Δ 0 1) (modelWithCornersHalfSpace (Fin n → ℝ))
      (n + 1) M := by
  dsimp only
  let M := Realization (⊤ : AbstractSimplicialComplex (Fin (n + 2)))
  let _ : ChartedSpace {q : (Fin n → ℝ) × ℝ | 0 ≤ q.2} M := simplexHalfSpacePLChartedSpace n
  let Δ : PreAbstractSimplicialComplex (Fin (n + 2)) := simplex Finset.univ
  have hPL : IsPLTriangulation Δ (modelWithCornersHalfSpace (Fin n → ℝ)) (n + 1) M :=
    (standardSimplex_isPLTriangulation n).2.2.2.2
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.ne_of_val_ne (by
    change (0 : ℕ) ≠ 1 % (n + 2)
    rw [Nat.mod_eq_of_lt (by omega)]
    exact zero_ne_one)
  have hpair : ({0, 1} : Finset (Fin (n + 2))) ∈ Δ :=
    mem_simplex.mpr ⟨⟨0, by simp⟩, subset_univ _⟩
  have hvalid : IsContractibleEdge Δ 0 1 := by
    rw [isContractibleEdge_iff_not_exists_isMissingSimplex h01 hpair]
    rintro ⟨σ, hmiss, -⟩
    exact hmiss.2.1 (mem_simplex.mpr ⟨hmiss.1, subset_univ _⟩)
  have hnot0 : ¬ IsCombinatorialSphere (link Δ {0}) n := by
    intro hs
    have hball : IsCombinatorialBall (link Δ {0}) n := by
      simpa only [Finset.card_singleton, Nat.add_sub_cancel] using
        isCombinatorialBall_link_simplex
          (V := (Finset.univ : Finset (Fin (n + 2)))) (σ := {0}) (n := n + 1)
          (by simp) (by simp) (by simp)
    exact hs.not_isCombinatorialBall hball
  have hnot1 : ¬ IsCombinatorialSphere (link Δ {1}) n := by
    intro hs
    have hball : IsCombinatorialBall (link Δ {1}) n := by
      simpa only [Finset.card_singleton, Nat.add_sub_cancel] using
        isCombinatorialBall_link_simplex
          (V := (Finset.univ : Finset (Fin (n + 2)))) (σ := {1}) (n := n + 1)
          (by simp) (by simp) (by simp)
    exact hs.not_isCombinatorialBall hball
  have hnotPL :
      ¬ IsPLTriangulation (edgeContract Δ 0 1) (modelWithCornersHalfSpace (Fin n → ℝ))
        (n + 1) M := by
    intro hC
    have hcomb : (edgeContract Δ 0 1).IsCombinatorialManifold (n + 1) := hC.2.2.2.1
    have hne_bot : edgeContract Δ 0 1 ≠ ⊥ := by
      intro hbot
      have h0 : ({0} : Finset (Fin (n + 2))) ∈ edgeContract Δ 0 1 :=
        mem_edgeContract_iff.mpr ⟨{0, 1}, hpair, contractVertex_image_pair 0 1⟩
      rw [hbot] at h0
      exact h0
    have hdim_eq : dimension (edgeContract Δ 0 1) = ((n + 1 : ℕ) : WithBot ℕ∞) :=
      hcomb.dimension_eq hne_bot
    have hdim_le : dimension (edgeContract Δ 0 1) ≤ (n : WithBot ℕ∞) := by
      refine dimension_le_iff.mpr fun σ hσ ↦ ?_
      have h1not : (1 : Fin (n + 2)) ∉ σ := notMem_of_mem_edgeContract h01 hσ
      have hsub : σ ⊆ Finset.univ.erase (1 : Fin (n + 2)) :=
        Finset.subset_erase.mpr ⟨subset_univ σ, h1not⟩
      have hcard : σ.card ≤ n + 1 := by
        calc
          σ.card ≤ (Finset.univ.erase (1 : Fin (n + 2))).card := Finset.card_le_card hsub
          _ = n + 1 := by rw [Finset.card_erase_of_mem (mem_univ 1), Finset.card_fin]; omega
      exact_mod_cast (by omega : σ.card - 1 ≤ n)
    rw [hdim_eq] at hdim_le
    have hnat : n + 1 ≤ n := by exact_mod_cast hdim_le
    omega
  exact ⟨hPL, hvalid, hnot0, hnot1, hnotPL⟩

end BaseCasesAndSharpness

/-! ### 3. Simplexwise-Linear, Stellar, and Derived Triangulation Theorems (Standard Axioms) -/

section StandardAxiomSubdivisions

universe u v

/-- Every forward stellar subdivision at any face `σ ∈ Δ` with fresh vertex `v` (`{v} ∉ Δ`)
preserves `IsPLTriangulation` (proved under standard Lean axioms from
`IsCombinatorialManifold.stellarSubdivision` and `IsStellarMove.plHomeomorphic`). -/
theorem IsPLTriangulation.stellarSubdivision
    {ι : Type u} [DecidableEq ι] {Δ : PreAbstractSimplicialComplex ι}
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {d : ℕ}
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (hΔ : IsPLTriangulation Δ I d M)
    {σ : Finset ι} {v : ι} (hσ : σ ∈ Δ) (hv : ({v} : Finset ι) ∉ Δ) :
    IsPLTriangulation (PreAbstractSimplicialComplex.stellarSubdivision Δ σ v) I d M :=
  isPLTriangulation_of_plHomeomorphic hΔ (hΔ.2.2.2.1.stellarSubdivision hv)
    (IsStellarMove.plHomeomorphic (isStellarMove_iff.mpr ⟨σ, v, hσ, hv, rfl⟩)).symm

/-- Forward stellar moves (`Relation.ReflTransGen IsStellarMove`) preserve finite PL
triangulations of PL `d`-manifolds (proved under standard Lean axioms). -/
theorem IsPLTriangulation.of_stellarMoveReachable
    {ι : Type u} [DecidableEq ι] {Δ Δ' : PreAbstractSimplicialComplex ι}
    (hΔfin : Δ.faces.Finite)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {d : ℕ}
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (hΔ : IsPLTriangulation Δ I d M)
    (hreach : Relation.ReflTransGen IsStellarMove Δ Δ') :
    Δ'.faces.Finite ∧ IsPLTriangulation Δ' I d M := by
  induction hreach with
  | refl => exact ⟨hΔfin, hΔ⟩
  | tail _ hstep ih =>
    obtain ⟨hfin_mid, hPL_mid⟩ := ih
    obtain ⟨σ, v, hσ, hv, rfl⟩ := isStellarMove_iff.mp hstep
    exact ⟨finite_faces_stellarSubdivision hfin_mid, hPL_mid.stellarSubdivision hσ hv⟩

/-- For any finite PL triangulation `Δ` of `M` and subcomplex `Γ ≤ Δ`, the biased derived
subdivision `biasedDerivedSubdivision Γ Δ` is a finite PL triangulation of `M` (proved under
standard Lean axioms). -/
theorem IsPLTriangulation.biasedDerivedSubdivision
    {ι : Type u} [DecidableEq ι] {Γ Δ : PreAbstractSimplicialComplex ι}
    (hΓΔ : Γ ≤ Δ) (hΔfin : Δ.faces.Finite)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {d : ℕ}
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (hΔ : IsPLTriangulation Δ I d M) :
    (PreAbstractSimplicialComplex.biasedDerivedSubdivision Γ Δ).faces.Finite ∧
    IsPLTriangulation (PreAbstractSimplicialComplex.biasedDerivedSubdivision Γ Δ) I d M := by
  let e : ι ↪ ι ⊕ Finset ι := ⟨Sum.inl, Sum.inl_injective⟩
  have hmap_PL : IsPLTriangulation (Δ.map e) I d M := hΔ.map_embedding e
  have hmap_fin : (Δ.map e).faces.Finite :=
    (finite_faces_map_iff_of_injective e e.injective).mpr hΔfin
  exact hmap_PL.of_stellarMoveReachable hmap_fin
    (stellarMoveReachable_biasedDerivedSubdivision hΓΔ hΔfin)

/-- For any finite PL triangulation `Δ` of `M`, its barycentric (derived) subdivision
`barycentricSubdivision Δ` is also a finite PL triangulation of `M` (proved under standard Lean
axioms). -/
theorem IsPLTriangulation.barycentricSubdivision
    {ι : Type u} [DecidableEq ι] {Δ : PreAbstractSimplicialComplex ι}
    (hΔfin : Δ.faces.Finite)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {d : ℕ}
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (hΔ : IsPLTriangulation Δ I d M) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      Δ).toPreAbstractSimplicialComplex.faces.Finite ∧
    IsPLTriangulation (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      Δ).toPreAbstractSimplicialComplex I d M := by
  let g : TauCeti.SetLike.Face Δ ↪ ι ⊕ Finset ι :=
    ⟨fun σ ↦ Sum.inr σ.1, fun a b h ↦ Subtype.ext (Sum.inr.inj h)⟩
  have heq := map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot Δ
  have hBfin : (PreAbstractSimplicialComplex.biasedDerivedSubdivision ⊥ Δ).faces.Finite :=
    finite_faces_biasedDerivedSubdivision Set.finite_empty hΔfin
  have hfin_sd : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      Δ).toPreAbstractSimplicialComplex.faces.Finite := by
    refine (finite_faces_map_iff_of_injective g g.injective).mp ?_
    change ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      Δ).toPreAbstractSimplicialComplex.map (fun σ ↦ Sum.inr σ.1)).faces.Finite
    rw [heq]
    exact hBfin
  have hcomb : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      Δ).toPreAbstractSimplicialComplex.IsCombinatorialManifold d :=
    hΔ.2.2.2.1.barycentricSubdivision hΔfin
  exact ⟨hfin_sd, isPLTriangulation_of_plHomeomorphic hΔ hcomb
    (plHomeomorphic_barycentricSubdivision hΔfin).symm⟩

/-- **Simplexwise-Linear Subdivision of a PL Embedding** (Zeeman 1963, *Seminar on Combinatorial
Topology*, Chapter 1; Rourke--Sanderson 1972, *Introduction to Piecewise-Linear Topology*,
Theorem 2.14; proved under standard Lean axioms via
`PLSubdivision.exists_simplexwise_affine_subdivision`):

Given a finite simplicial complex `X` on vertex type `ι` and a piecewise-linear embedding
`φ : |X| → M` into a PL `d`-manifold `M`, there exists a finite simplicial complex `X'`
(PL-homeomorphic to `X`, realizing a subdivision of `X`) together with a simplexwise linear
embedding `φ' : |X'| → M`. -/
theorem exists_simplexwiseLinearEmbedding_subdivision
    {ι : Type u} {X : PreAbstractSimplicialComplex ι} (hXfin : X.faces.Finite)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {d : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    {φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M}
    (hφ : IsPLEmbedding X I d φ) :
    ∃ (κ : Type (max u v)) (_ : DecidableEq κ) (X' : PreAbstractSimplicialComplex κ)
      (φ' : {x : Realization (⊤ : AbstractSimplicialComplex κ) // x.1.support ∈ X'} → M),
      X'.faces.Finite ∧ PLHomeomorphic X' X ∧ IsSimplexwiseLinearEmbedding X' I d φ' := by
  classical
  obtain ⟨hfd, hgrp, hdim, hEmb, hloc⟩ := hφ
  have : HasGroupoid M (PLGroupoid I) := hgrp
  let U : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} →
      Set (ι → ℝ) := fun x ↦ (hloc x).choose
  have hUopen : ∀ x, IsOpen (U x) := fun x ↦ (hloc x).choose_spec.1
  have hxU : ∀ x, (x.1.1 : ι → ℝ) ∈ U x := fun x ↦ (hloc x).choose_spec.2.1
  let f : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} →
      (ι → ℝ) → E := fun x ↦ (hloc x).choose_spec.2.2.choose
  have hfPL : ∀ x, IsPLOn (f x) (U x ∩ realizedCoords X) :=
    fun x ↦ (hloc x).choose_spec.2.2.choose_spec.1
  have hfEq :
      ∀ x (y : {y : Realization (⊤ : AbstractSimplicialComplex ι) // y.1.support ∈ X}),
        (y.1.1 : ι → ℝ) ∈ U x →
          φ y ∈ (chartAt H (φ x)).source ∧
          f x (y.1.1 : ι → ℝ) = I (chartAt H (φ x) (φ y)) :=
    fun x ↦ (hloc x).choose_spec.2.2.choose_spec.2
  obtain ⟨κ₀, _, X₀, e₀, gFwd₀, gInv₀, hX₀fin, hgFwd₀, hgInv₀, heFwd₀, heInv₀, hsim₀⟩ :=
    exists_simplexwise_affine_subdivision hXfin hUopen hxU hfPL
  let κ : Type (max u v) := ULift.{v, u} κ₀
  let liftEmb : κ₀ ↪ κ := ⟨ULift.up, ULift.up_injective⟩
  let X' : PreAbstractSimplicialComplex κ := X₀.map liftEmb
  have hX'fin : X'.faces.Finite :=
    (finite_faces_map_iff_of_injective liftEmb liftEmb.injective).mpr hX₀fin
  let r : {z : Realization (⊤ : AbstractSimplicialComplex κ₀) // z.1.support ∈ X₀} ≃ₜ
      {w : Realization (⊤ : AbstractSimplicialComplex κ) // w.1.support ∈ X'} :=
    X₀.relabelingHomeomorph liftEmb (PreAbstractSimplicialComplex.le_top X₀)
      (PreAbstractSimplicialComplex.le_top (X₀.map liftEmb))
  let extLift : (κ₀ → ℝ) →L[ℝ] (κ → ℝ) :=
    Function.ExtendByZero.continuousLinearMap ℝ ℝ liftEmb
  let resLift : (κ → ℝ) →L[ℝ] (κ₀ → ℝ) := Pi.compRightL ℝ (fun _ : κ ↦ ℝ) liftEmb
  have hr_fwd :
      ∀ z : {z : Realization (⊤ : AbstractSimplicialComplex κ₀) // z.1.support ∈ X₀},
        extLift (z.1.1 : κ₀ → ℝ) = ((r z).1.1 : κ → ℝ) := fun z ↦
    (relabelingHomeomorph_coe_eq_extendByZero X₀ liftEmb
      (PreAbstractSimplicialComplex.le_top X₀)
      (PreAbstractSimplicialComplex.le_top (X₀.map liftEmb)) z).symm
  have hr_inv :
      ∀ w : {w : Realization (⊤ : AbstractSimplicialComplex κ) // w.1.support ∈ X'},
        resLift (w.1.1 : κ → ℝ) = ((r.symm w).1.1 : κ₀ → ℝ) := fun w ↦
    (relabelingHomeomorph_symm_coe_eq_compRightL X₀ liftEmb
      (PreAbstractSimplicialComplex.le_top X₀)
      (PreAbstractSimplicialComplex.le_top (X₀.map liftEmb)) w).symm
  let e : {w : Realization (⊤ : AbstractSimplicialComplex κ) // w.1.support ∈ X'} ≃ₜ
      {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} :=
    r.symm.trans e₀
  let gFwd : (κ → ℝ) → (ι → ℝ) := gFwd₀ ∘ resLift
  let gInv : (ι → ℝ) → (κ → ℝ) := extLift ∘ gInv₀
  have hgFwd_PL : IsPLOn gFwd (realizedCoords X') := by
    have hmaps : MapsTo resLift (realizedCoords X') (realizedCoords X₀) := by
      rintro _ ⟨w, rfl⟩
      exact ⟨r.symm w, (hr_inv w).symm⟩
    exact hgFwd₀.comp (isPLOn_continuousAffineMap resLift.toContinuousAffineMap _) hmaps
  have hgInv_PL : IsPLOn gInv (realizedCoords X) :=
    (isPLOn_continuousAffineMap extLift.toContinuousAffineMap Set.univ).comp hgInv₀
      (fun _ _ ↦ Set.mem_univ _)
  have heFwd : ∀ w, gFwd (w.1.1 : κ → ℝ) = ((e w).1.1 : ι → ℝ) := fun w ↦ by
    simp only [gFwd, Function.comp_apply, hr_inv w, heFwd₀ (r.symm w),
      Homeomorph.trans_apply, e]
  have heInv : ∀ x, gInv (x.1.1 : ι → ℝ) = ((e.symm x).1.1 : κ → ℝ) := fun x ↦ by
    simp only [gInv, Function.comp_apply, heInv₀ x, hr_fwd (e₀.symm x),
      Homeomorph.symm_trans_apply, Homeomorph.symm_symm, e]
  have hPL_eq : PLHomeomorphic X' X :=
    PLHomeomorphic.intro e gFwd gInv hgFwd_PL hgInv_PL heFwd heInv
  let φ' : {w : Realization (⊤ : AbstractSimplicialComplex κ) // w.1.support ∈ X'} → M :=
    φ ∘ e
  have hφ'Emb : IsPLEmbedding X' I d φ' := by
    refine ⟨hfd, hgrp, hdim, hEmb.comp e.isEmbedding, fun w ↦ ?_⟩
    have hcont : ContinuousOn gFwd (realizedCoords X') := hgFwd_PL.continuousOn
    have hmem_pre : (w.1.1 : κ → ℝ) ∈ realizedCoords X' ∩ gFwd ⁻¹' U (e w) :=
      ⟨⟨w, rfl⟩, by simpa only [Set.mem_preimage, heFwd w] using hxU (e w)⟩
    have hopen_sub : IsOpen ((↑) ⁻¹' (gFwd ⁻¹' U (e w)) : Set (realizedCoords X')) :=
      (continuousOn_iff_continuous_domRestrict.mp hcont).isOpen_preimage (U (e w))
        (hUopen (e w))
    rw [isOpen_induced_iff] at hopen_sub
    obtain ⟨V, hVopen, hVeq⟩ := hopen_sub
    have hxV : (w.1.1 : κ → ℝ) ∈ V := by
      have : (⟨(w.1.1 : κ → ℝ), ⟨w, rfl⟩⟩ : realizedCoords X') ∈ (↑) ⁻¹' V := by
        rw [hVeq]; exact hmem_pre.2
      exact this
    have hmaps : MapsTo gFwd (V ∩ realizedCoords X') (U (e w) ∩ realizedCoords X) := by
      rintro z ⟨hzV, hzX'⟩
      have hz_in : (⟨z, hzX'⟩ : realizedCoords X') ∈ (↑) ⁻¹' (gFwd ⁻¹' U (e w)) := by
        rw [← hVeq]; exact hzV
      obtain ⟨y, rfl⟩ := hzX'
      exact ⟨hz_in, ⟨e y, (heFwd y).symm⟩⟩
    refine ⟨V, hVopen, hxV, f (e w) ∘ gFwd,
      (hfPL (e w)).comp (hgFwd_PL.mono Set.inter_subset_right) hmaps, fun y hyV ↦ ?_⟩
    have hyU : ((e y).1.1 : ι → ℝ) ∈ U (e w) := by
      rw [← heFwd y]
      exact (hmaps ⟨hyV, ⟨y, rfl⟩⟩).1
    obtain ⟨hsrc, hval⟩ := hfEq (e w) (e y) hyU
    refine ⟨hsrc, ?_⟩
    simpa only [Function.comp_apply, heFwd y, φ'] using hval
  refine ⟨κ, inferInstance, X', φ', hX'fin, hPL_eq, hφ'Emb, fun σ hσ ↦ ?_⟩
  obtain ⟨τ, hτX₀, rfl⟩ := mem_map_iff.mp hσ
  obtain ⟨x, A₀, hA₀⟩ := hsim₀ τ hτX₀
  refine ⟨chartAt H (φ x), StructureGroupoid.chart_mem_maximalAtlas (PLGroupoid I) (φ x),
    A₀.comp resLift.toContinuousAffineMap, fun y hy ↦ ?_⟩
  let z := r.symm y
  have hz_sub : z.1.1.support ⊆ τ := by
    intro k₀ hk₀
    have hne0 : z.1.1 k₀ ≠ 0 := Finsupp.mem_support_iff.mp hk₀
    have heq_coord : z.1.1 k₀ = y.1.1 (liftEmb k₀) := by
      have := congrFun (hr_inv y) k₀
      simpa only [resLift, Pi.compRightL_apply, Function.comp_apply] using
        this.symm
    have hmem_y : liftEmb k₀ ∈ y.1.1.support := Finsupp.mem_support_iff.mpr (heq_coord ▸ hne0)
    obtain ⟨k₁, hk₁τ, hk_eq⟩ := Finset.mem_image.mp (hy hmem_y)
    exact liftEmb.injective hk_eq ▸ hk₁τ
  obtain ⟨hyU, hyEq⟩ := hA₀ z hz_sub
  have hey : e y = e₀ z := rfl
  obtain ⟨hsrc, hval⟩ := hfEq x (e y) (hey ▸ hyU)
  refine ⟨hsrc, ?_⟩
  change I (chartAt H (φ x) (φ (e y))) = _
  rw [← hval, hey, hyEq, ← hr_inv y]
  rfl

end StandardAxiomSubdivisions

/-! ### 4. Canonical Published Megatheorem Pillars (Zeeman 1963; Alexander 1930; Newman 1931) -/

section Megatheorems

universe u v

/-- **Zeeman's Triangulation Extension Lemma with Boundary-Collar Interior Placement**
(Zeeman 1963, *Seminar on Combinatorial Topology*, Chapter 1, Lemma 4; Rourke--Sanderson 1972,
*Introduction to Piecewise-Linear Topology*, Theorem 2.11 and Theorem 2.25; compare Bing 1983,
Section I.2 in dimension 3):

Given a finite simplicial complex `X̃` and a simplexwise linear embedding `φ : |X̃| → M` into a
compact Hausdorff PL `d`-manifold `M` (modelled on a polyhedral-range model `I`, so `M` is a
compact PL `d`-manifold possibly with boundary), pushing `M` into its interior along a PL boundary
collar when `d = n + 1 ≥ 1` and extending yields a finite PL triangulation `M̃` of `M` that contains
some subdivision `X''` of `X̃` (`PLHomeomorphic X'' X̃`) as a subcomplex all of whose vertices are
interior vertices of `M̃` (combinatorial `n`-sphere links). -/
megatheorem zeeman_triangulation_extension_subdivision
    {ι : Type u} [DecidableEq ι] {X : PreAbstractSimplicialComplex ι} (hXfin : X.faces.Finite)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (hI : IsConvexPolyhedron (range I))
    {d : ℕ} {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [HasGroupoid M (PLGroupoid I)]
    {φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M}
    (hφ : IsSimplexwiseLinearEmbedding X I d φ) :
    ∃ (κ : Type (max u v)) (_ : DecidableEq κ) (M' X'' : PreAbstractSimplicialComplex κ),
      M'.faces.Finite ∧ IsPLTriangulation M' I d M ∧ X'' ≤ M' ∧ PLHomeomorphic X'' X ∧
      (∀ {n : ℕ}, d = n + 1 → ∀ ⦃v : κ⦄, ({v} : Finset κ) ∈ X'' →
        IsCombinatorialSphere (link M' {v}) n)

end Megatheorems

/-! ### 5. Alexander--Newman Edge-Move Theorem, Valid Edge Contraction, and Extension -/

section Corollaries

universe u v

/-- **Alexander--Newman Edge-Move Theorem** (Alexander 1930, *The combinatorial theory of
complexes*, Ann. of Math. 31, Corollary 10:2d; Newman 1931, *A theorem in combinatorial topology*,
J. London Math. Soc. 6, 186--192):

Any two finite simplicial complexes `K` and `L` whose geometric realizations are PL-homeomorphic
(`PLHomeomorphic K L`) are related by a finite sequence of elementary edge subdivisions
(`IsEdgeSubdMove`) and valid edge contractions (`IsContractibleEdgeMove`) up to injective vertex
relabelings into a common vertex type. -/
theorem alexander_newman_edgeMoveEquivalent
    {ι : Type u} {κ : Type v}
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (hKfin : K.faces.Finite) (hLfin : L.faces.Finite)
    (hPL : PLHomeomorphic K L) :
    EdgeMoveEquivalent K L :=
  PaperLib.exists_edgeMoveReachable_of_plHomeomorphic hKfin hLfin hPL

/-- **PL Invariance Under Interior Valid Edge Contraction** (Alexander 1930; Newman 1931;
Rourke--Sanderson 1972, Chapters 2--3):

Let `Δ` be a finite PL triangulation of a compact Hausdorff PL `d`-manifold `M` (modelled on a
polyhedral-range model `I`). Contracting any valid edge `{u, v}` of `Δ` (`IsContractibleEdge Δ u v`,
satisfying the link condition `link Δ {u} ⊓ link Δ {v} = link Δ {u, v}`) whose endpoints are both
interior vertices when `d = n + 1 ≥ 1` (`IsCombinatorialSphere (link Δ {u}) n` and
`IsCombinatorialSphere (link Δ {v}) n`) yields a finite PL triangulation `edgeContract Δ u v` of `M`
and preserves combinatorial `n`-sphere links at all surviving interior vertices. -/
@[nolint unusedArguments]
theorem plTriangulation_invariant_stellar_and_validEdgeContract
    {ι : Type u} [DecidableEq ι] {Δ : PreAbstractSimplicialComplex ι} (hΔfin : Δ.faces.Finite)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (hI : IsConvexPolyhedron (range I))
    {d : ℕ} {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [HasGroupoid M (PLGroupoid I)]
    (hΔ : IsPLTriangulation Δ I d M)
    {u v : ι} (hvalid : IsContractibleEdge Δ u v)
    (hint : ∀ {n : ℕ}, d = n + 1 →
      IsCombinatorialSphere (link Δ {u}) n ∧ IsCombinatorialSphere (link Δ {v}) n) :
    IsPLTriangulation (edgeContract Δ u v) I d M ∧
    (∀ {n : ℕ} {w : ι}, d = n + 1 →
      IsCombinatorialSphere (link Δ {w}) n →
      ({w} : Finset ι) ∈ edgeContract Δ u v →
      IsCombinatorialSphere (link (edgeContract Δ u v) {w}) n) := by
  have _ := hI
  cases d with
  | zero =>
    have huΔ : ({u} : Finset ι) ∈ Δ := singleton_mem_of_mem hvalid.2.1 (by simp)
    have hv_lk : ({v} : Finset ι) ∈ link Δ {u} := by
      refine mem_link.mpr ⟨singleton_mem_of_mem hvalid.2.1 (by simp),
        Finset.disjoint_singleton.mpr hvalid.1.symm, ?_⟩
      simpa [Finset.singleton_union, Finset.pair_comm] using hvalid.2.1
    rw [isCombinatorialManifold_zero_iff.mp hΔ.2.2.2.1 huΔ] at hv_lk
    exact False.elim hv_lk
  | succ n =>
    obtain ⟨hu_sph, hv_sph⟩ := hint rfl
    have hse := PaperLib.PreAbstractSimplicialComplex.stellarEquivalentUpToRelabeling_edgeContract
      hΔfin hvalid hv_sph
    have hman := PaperLib.PreAbstractSimplicialComplex.isCombinatorialManifold_edgeContract
      hΔfin hΔ.2.2.2.1 hvalid hu_sph hv_sph
    refine ⟨isPLTriangulation_of_plHomeomorphic hΔ hman hse.plHomeomorphic, ?_⟩
    intro n' w hn' hw_sph hw_mem
    cases Nat.succ.inj hn'
    exact PaperLib.PreAbstractSimplicialComplex.isCombinatorialSphere_link_edgeContract
      hΔfin hvalid hu_sph hv_sph hw_sph hw_mem

/-- **Single-step extension of an Alexander--Newman edge move from a strongly induced subcomplex
in the interior of an ambient PL triangulation**. -/
theorem isEdgeMove_extends_stronglyInduced_plTriangulation
    {ω : Type u} [DecidableEq ω] {Γ₀ Γ₁ : PreAbstractSimplicialComplex ω}
    (hmove : IsEdgeMove Γ₀ Γ₁)
    {α : Type (max u v)} [DecidableEq α] (f₀ : ω ↪ α)
    {Δ₀ : PreAbstractSimplicialComplex α} (hΔ₀fin : Δ₀.faces.Finite)
    (hSI₀ : IsStronglyInduced (Γ₀.map f₀) Δ₀)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (hI : IsConvexPolyhedron (range I))
    {d : ℕ} {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [HasGroupoid M (PLGroupoid I)]
    (hΔ₀PL : IsPLTriangulation Δ₀ I d M)
    (hInt₀ : ∀ {n : ℕ}, d = n + 1 → ∀ ⦃x : ω⦄, ({x} : Finset ω) ∈ Γ₀ →
      IsCombinatorialSphere (link Δ₀ {f₀ x}) n) :
    ∃ (β : Type (max u v)) (_ : DecidableEq β) (f₁ : ω ↪ β)
      (Δ₁ : PreAbstractSimplicialComplex β),
      Δ₁.faces.Finite ∧ IsPLTriangulation Δ₁ I d M ∧
      IsStronglyInduced (Γ₁.map f₁) Δ₁ ∧
      (∀ {n : ℕ}, d = n + 1 → ∀ ⦃x : ω⦄, ({x} : Finset ω) ∈ Γ₁ →
        IsCombinatorialSphere (link Δ₁ {f₁ x}) n) := by
  rcases hmove with ⟨u, v, w, huv, he, hw, rfl⟩ | ⟨u, v, hvalid, rfl⟩
  · let fn : ω → α ⊕ Unit := fun x ↦ if x = w then Sum.inr () else Sum.inl (f₀ x)
    have hfn_inj : Function.Injective fn := fun x y hxy ↦ by
      by_cases hxw : x = w <;> by_cases hyw : y = w
      · exact hxw.trans hyw.symm
      · simp only [fn, hxw, hyw, ↓reduceIte] at hxy
        exact absurd hxy Sum.inr_ne_inl
      · simp only [fn, hxw, hyw, ↓reduceIte] at hxy
        exact absurd hxy Sum.inl_ne_inr
      · simp only [fn, hxw, hyw, ↓reduceIte, Sum.inl.injEq] at hxy
        exact f₀.injective hxy
    let f₀' : ω ↪ α ⊕ Unit := ⟨fn, hfn_inj⟩
    have hmap_Γ₀ : Γ₀.map f₀' = (Γ₀.map f₀).map (Sum.inl : α → α ⊕ Unit) := by
      rw [PreAbstractSimplicialComplex.map_map]
      refine SetLike.ext fun τ ↦ ?_
      rw [mem_map_iff, mem_map_iff]
      refine exists_congr fun σ ↦ and_congr_right fun hσ ↦ ?_
      have hcongr : σ.image f₀' = σ.image (Sum.inl ∘ f₀) := by
        refine Finset.image_congr fun x hx ↦ ?_
        have hxw : x ≠ w := fun h ↦ hw (h ▸ singleton_mem_of_mem hσ hx)
        change fn x = Sum.inl (f₀ x)
        simp [fn, hxw]
      rw [hcongr]
    let eInl : α ↪ α ⊕ Unit := ⟨Sum.inl, Sum.inl_injective⟩
    let Δ₀' : PreAbstractSimplicialComplex (α ⊕ Unit) := Δ₀.map eInl
    have hΔ₀'fin : Δ₀'.faces.Finite :=
      (finite_faces_map_iff_of_injective eInl eInl.injective).mpr hΔ₀fin
    have hΔ₀'PL : IsPLTriangulation Δ₀' I d M := hΔ₀PL.map_embedding eInl
    have hSI₀' : IsStronglyInduced (Γ₀.map f₀') Δ₀' := by
      rw [hmap_Γ₀]
      exact hSI₀.map Sum.inl_injective
    have hw_fresh : ({f₀' w} : Finset (α ⊕ Unit)) ∉ Δ₀' := by
      have hfw : f₀' w = Sum.inr () := by change fn w = Sum.inr (); simp [fn]
      rw [hfw]
      intro hmem
      obtain ⟨σ, -, hσeq⟩ := mem_map_iff.mp hmem
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (hσeq.symm ▸ mem_singleton_self (Sum.inr ()))
      exact Sum.inl_ne_inr ha
    have he' : ({f₀' u, f₀' v} : Finset (α ⊕ Unit)) ∈ Γ₀.map f₀' := by
      simpa [Finset.image_insert, Finset.image_singleton] using
        (mem_map_iff.mpr ⟨{u, v}, he, rfl⟩ : ({u, v} : Finset ω).image f₀' ∈ Γ₀.map f₀')
    have he'_Δ : ({f₀' u, f₀' v} : Finset (α ⊕ Unit)) ∈ Δ₀' := hSI₀'.1 he'
    have hInt₀' : ∀ {n : ℕ}, d = n + 1 → ∀ ⦃x : ω⦄, ({x} : Finset ω) ∈ Γ₀ →
        IsCombinatorialSphere (link Δ₀' {f₀' x}) n := by
      intro n hd x hxΓ₀
      have hxw : x ≠ w := fun h ↦ hw (h ▸ hxΓ₀)
      have hfx_eq : f₀' x = eInl (f₀ x) := by change fn x = Sum.inl (f₀ x); simp [fn, hxw]
      have hlink_eq : link Δ₀' {eInl (f₀ x)} = (link Δ₀ {f₀ x}).map eInl := by
        simpa only [Finset.image_singleton] using
          (map_link (K := Δ₀) (σ := {f₀ x}) eInl eInl.injective).symm
      rw [hfx_eq, hlink_eq]
      exact (hInt₀ hd hxΓ₀).map eInl eInl.injective
    -- Perform the stellar subdivision on `Δ₀'` at `{f₀' u, f₀' v}` with fresh vertex `f₀' w`.
    let SΓ := stellarSubdivision (Γ₀.map f₀') {f₀' u, f₀' v} (f₀' w)
    let SΔ := stellarSubdivision Δ₀' {f₀' u, f₀' v} (f₀' w)
    have hSΓ_eq : (stellarSubdivision Γ₀ {u, v} w).map f₀' = SΓ := by
      rw [map_stellarSubdivision f₀' f₀'.injective, Finset.image_insert, Finset.image_singleton]
    have hSΔ_fin : SΔ.faces.Finite := finite_faces_stellarSubdivision hΔ₀'fin
    have hSΔ_PL : IsPLTriangulation SΔ I d M :=
      hΔ₀'PL.stellarSubdivision he'_Δ hw_fresh
    have hSΓ_le_SΔ : SΓ ≤ SΔ := stellarSubdivision_mono hSI₀'.1
    have hInt_S : ∀ {n : ℕ}, d = n + 1 → ∀ ⦃x : ω⦄,
        ({x} : Finset ω) ∈ stellarSubdivision Γ₀ {u, v} w →
        IsCombinatorialSphere (link SΔ {f₀' x}) n := by
      intro n hd x hxSΓ
      by_cases hxw : x = w
      · subst hxw
        have huΓ₀ : ({u} : Finset ω) ∈ Γ₀ := singleton_mem_of_mem he (by simp)
        exact (hInt₀' hd huΓ₀).link_stellarSubdivision_new he'_Δ hw_fresh (by simp)
      · have hw_not_x : w ∉ ({x} : Finset ω) := by simpa [eq_comm] using hxw
        have hxΓ₀ : ({x} : Finset ω) ∈ Γ₀ :=
          ((mem_stellarSubdivision_iff_of_notMem hw_not_x).mp hxSΓ).1
        have hx_in_SΓ : ({f₀' x} : Finset (α ⊕ Unit)) ∈ SΓ := by
          rw [← hSΓ_eq]
          simpa only [Finset.image_singleton] using
            (mem_map_iff.mpr ⟨{x}, hxSΓ, rfl⟩ : ({x} : Finset ω).image f₀' ∈ _)
        exact (hInt₀' hd hxΓ₀).link_stellarSubdivision_old hw_fresh (f₀'.injective.ne hxw)
          (hSΓ_le_SΔ hx_in_SΓ)
    -- Follow by the biased derived subdivision of `(SΓ, SΔ)`.
    let β := (α ⊕ Unit) ⊕ Finset (α ⊕ Unit)
    let eB : (α ⊕ Unit) ↪ β := ⟨Sum.inl, Sum.inl_injective⟩
    let f₁ : ω ↪ β := f₀'.trans eB
    let Δ₁ := PreAbstractSimplicialComplex.biasedDerivedSubdivision SΓ SΔ
    obtain ⟨hΔ₁fin, hΔ₁PL⟩ := hSΔ_PL.biasedDerivedSubdivision hSΓ_le_SΔ hSΔ_fin
    have hSI₁ : IsStronglyInduced ((stellarSubdivision Γ₀ {u, v} w).map f₁) Δ₁ := by
      have hmap_eq : (stellarSubdivision Γ₀ {u, v} w).map f₁ = SΓ.map (Sum.inl : _ → β) := by
        rw [← hSΓ_eq, PreAbstractSimplicialComplex.map_map]; rfl
      rw [hmap_eq]
      exact hSI₀'.edgeSubdBiased he'
    have hInt₁ : ∀ {n : ℕ}, d = n + 1 → ∀ ⦃x : ω⦄,
        ({x} : Finset ω) ∈ stellarSubdivision Γ₀ {u, v} w →
        IsCombinatorialSphere (link Δ₁ {f₁ x}) n := by
      intro n hd x hxSΓ
      have hx_in_SΓ : ({f₀' x} : Finset (α ⊕ Unit)) ∈ SΓ := by
        rw [← hSΓ_eq]
        simpa only [Finset.image_singleton] using
          (mem_map_iff.mpr ⟨{x}, hxSΓ, rfl⟩ : ({x} : Finset ω).image f₀' ∈ _)
      exact (hInt_S hd hxSΓ).link_biasedDerivedSubdivision hSΓ_le_SΔ hSΔ_fin hx_in_SΓ
    exact ⟨β, inferInstance, f₁, Δ₁, hΔ₁fin, hΔ₁PL, hSI₁, hInt₁⟩
  · -- Case 2: Valid edge contraction `Γ₁ = edgeContract Γ₀ u v`.
    have hvalid_f₀ : IsContractibleEdge (Γ₀.map f₀) (f₀ u) (f₀ v) := hvalid.map f₀ f₀.injective
    have hvalid_Δ₀ : IsContractibleEdge Δ₀ (f₀ u) (f₀ v) :=
      hSI₀.isContractibleEdge_ambient hvalid_f₀
    have huΓ₀ : ({u} : Finset ω) ∈ Γ₀ := singleton_mem_of_mem hvalid.2.1 (by simp)
    have hvΓ₀ : ({v} : Finset ω) ∈ Γ₀ := singleton_mem_of_mem hvalid.2.1 (by simp)
    have hInt_uv : ∀ {n : ℕ}, d = n + 1 →
        IsCombinatorialSphere (link Δ₀ {f₀ u}) n ∧
        IsCombinatorialSphere (link Δ₀ {f₀ v}) n := fun hd ↦
      ⟨hInt₀ hd huΓ₀, hInt₀ hd hvΓ₀⟩
    let Δ₁ := edgeContract Δ₀ (f₀ u) (f₀ v)
    have hΔ₁fin : Δ₁.faces.Finite := finite_faces_edgeContract hΔ₀fin (f₀ u) (f₀ v)
    obtain ⟨hΔ₁PL, hΔ₁_sph⟩ :=
      plTriangulation_invariant_stellar_and_validEdgeContract hΔ₀fin hI hΔ₀PL hvalid_Δ₀ hInt_uv
    have hSI₁ : IsStronglyInduced ((edgeContract Γ₀ u v).map f₀) Δ₁ := by
      rw [map_edgeContract Γ₀ u v f₀ f₀.injective]
      exact hSI₀.edgeContract hvalid_f₀
    have hInt₁ : ∀ {n : ℕ}, d = n + 1 → ∀ ⦃x : ω⦄,
        ({x} : Finset ω) ∈ edgeContract Γ₀ u v →
        IsCombinatorialSphere (link Δ₁ {f₀ x}) n := by
      intro n hd x hxΓ₁
      obtain ⟨τ, hτΓ₀, hτeq⟩ := mem_edgeContract_iff.mp hxΓ₁
      obtain ⟨y, hyτ⟩ := (Γ₀.isRelLowerSet_faces hτΓ₀).1
      have hyx : contractVertex u v y = x := mem_singleton.mp (hτeq ▸ mem_image_of_mem _ hyτ)
      have hxΓ₀ : ({x} : Finset ω) ∈ Γ₀ := by
        by_cases hyv : y = v
        · have hxu : x = u := by rw [← hyx, hyv, contractVertex_self_right]
          exact hxu ▸ huΓ₀
        · have hxy : x = y := by rw [← hyx, contractVertex_of_ne hyv]
          exact hxy ▸ singleton_mem_of_mem hτΓ₀ hyτ
      have hfx_map : ({f₀ x} : Finset α) ∈ (edgeContract Γ₀ u v).map f₀ := by
        simpa only [Finset.image_singleton] using
          (mem_map_iff.mpr ⟨{x}, hxΓ₁, rfl⟩ : ({x} : Finset ω).image f₀ ∈ _)
      have hfx_mem : ({f₀ x} : Finset α) ∈ Δ₁ := hSI₁.1 hfx_map
      exact hΔ₁_sph hd (hInt₀ hd hxΓ₀) hfx_mem
    exact ⟨α, inferInstance, f₀, Δ₁, hΔ₁fin, hΔ₁PL, hSI₁, hInt₁⟩

/-- **Multi-step extension of Alexander--Newman edge moves from a strongly induced subcomplex
in the interior of an ambient PL triangulation**:

If `EdgeMoveReachable Γ₀ Γ₁` on `ω`, `Γ₀.map f₀` is a strongly induced subcomplex of a finite PL
triangulation `Δ₀` of `M`, and every vertex of `Γ₀` maps to an interior vertex of `Δ₀` when
`d = n + 1 ≥ 1`, then there exist a vertex type `β`, an injective relabeling `f₁ : ω ↪ β`, and
a finite PL triangulation `Δ₁` of `M` containing `Γ₁.map f₁` as a strongly induced subcomplex of
interior vertices. -/
theorem edgeMoveReachable_extends_stronglyInduced_plTriangulation
    {ω : Type u} [DecidableEq ω] {Γ₀ Γ₁ : PreAbstractSimplicialComplex ω}
    (hreach : EdgeMoveReachable Γ₀ Γ₁)
    {α : Type (max u v)} [DecidableEq α] (f₀ : ω ↪ α)
    {Δ₀ : PreAbstractSimplicialComplex α} (hΔ₀fin : Δ₀.faces.Finite)
    (hSI₀ : IsStronglyInduced (Γ₀.map f₀) Δ₀)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (hI : IsConvexPolyhedron (range I))
    {d : ℕ} {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [HasGroupoid M (PLGroupoid I)]
    (hΔ₀PL : IsPLTriangulation Δ₀ I d M)
    (hInt₀ : ∀ {n : ℕ}, d = n + 1 → ∀ ⦃x : ω⦄, ({x} : Finset ω) ∈ Γ₀ →
      IsCombinatorialSphere (link Δ₀ {f₀ x}) n) :
    ∃ (β : Type (max u v)) (_ : DecidableEq β) (f₁ : ω ↪ β)
      (Δ₁ : PreAbstractSimplicialComplex β),
      Δ₁.faces.Finite ∧ IsPLTriangulation Δ₁ I d M ∧
      IsStronglyInduced (Γ₁.map f₁) Δ₁ ∧
      (∀ {n : ℕ}, d = n + 1 → ∀ ⦃x : ω⦄, ({x} : Finset ω) ∈ Γ₁ →
        IsCombinatorialSphere (link Δ₁ {f₁ x}) n) := by
  induction hreach with
  | refl => exact ⟨α, inferInstance, f₀, Δ₀, hΔ₀fin, hΔ₀PL, hSI₀, hInt₀⟩
  | tail _ hstep ih =>
    obtain ⟨β₀, hdec₀, g₀, Λ₀, hΛ₀fin, hΛ₀PL, hSI_mid, hInt_mid⟩ := ih
    exact isEdgeMove_extends_stronglyInduced_plTriangulation hstep g₀ hΛ₀fin hSI_mid hI
      hΛ₀PL hInt_mid

end Corollaries

end PaperLib.PreAbstractSimplicialComplex
