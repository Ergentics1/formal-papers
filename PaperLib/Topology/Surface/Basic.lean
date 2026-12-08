module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Geometry.Manifold.ConnectedSum.Basic

import PaperLib.Topology.Covering.Permanence
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.ConnectedSum.Topology
import TauCeti.Topology.SeparatedMap

/-!
# Topological Surfaces, Local Homeomorphisms, and Connected Sums

This module develops the point-set topological theory of two-dimensional manifolds without
boundary (`IsTopologicalSurface`), establishing equivalent normed-plane and charted-space
characterizations, local compactness and local path-connectedness, subspace and coproduct
permanence, transfer along local homeomorphisms and countable-fiber covering maps, dimensional and
boundary non-surface obstructions via invariance of domain, standard planar, spherical, toroidal,
and real projective models, and connected sums along two-dimensional Euclidean coordinate balls.

## Main declarations

* `IsTopologicalSurface`, `isTopologicalSurface_iff`: Hausdorff, second-countable topological
  spaces locally homeomorphic to the Cartesian plane `ℝ × ℝ`.
* `isTopologicalSurface_iff_euclideanSpace`, `isTopologicalSurface_iff_normedSpace`,
  `IsTopologicalSurface.of_chartedSpace`: equivalence with open partial homeomorphisms into
  `EuclideanSpace ℝ (Fin 2)` or any real normed space of `Module.finrank` `2`, and sufficiency of a
  two-dimensional `ChartedSpace` atlas.
* `IsTopologicalSurface.instLocallyCompactSpace`,
  `IsTopologicalSurface.instLocallyPathConnectedSpace`, `IsTopologicalSurface.regularSpace`,
  `IsTopologicalSurface.locallyConnectedSpace`,
  `IsTopologicalSurface.connectedSpace_iff_pathConnectedSpace`,
  `IsTopologicalSurface.isOpen_connectedComponent`,
  `IsTopologicalSurface.isClopen_connectedComponent`: point-set regularity, local compactness,
  local path-connectedness, and clopen path-connected components.
* `Homeomorph.isTopologicalSurface_iff`, `Homeomorph.isTopologicalSurface`,
  `Topology.IsOpenEmbedding.isTopologicalSurface`, `IsOpen.isTopologicalSurface`,
  `IsTopologicalSurface.instOpens`, `IsClosed.isTopologicalSurface_compl`,
  `Set.Finite.isTopologicalSurface_compl`, `IsTopologicalSurface.instSum`,
  `IsTopologicalSurface.instSigma`: permanence under homeomorphisms, open embeddings, open subsets,
  closed and finite punctures, binary sums, and countable coproducts.
* `IsLocalHomeomorph.isTopologicalSurface_domain`,
  `IsLocalHomeomorph.isTopologicalSurface_codomain`,
  `IsCoveringMap.t2Space_of_isTopologicalSurface`, `IsCoveringMap.isTopologicalSurface`,
  `IsCoveringMap.t2Space_and_secondCountable_and_isTopologicalSurface`: transfer of surface
  structure along local homeomorphisms
  and countable-fiber covering maps.
* `IsTopologicalSurface.infinite_of_isOpen_nonempty`, `IsTopologicalSurface.infinite`,
  `not_isTopologicalSurface_of_discreteTopology`, `not_isTopologicalSurface_bool`,
  `not_isTopologicalSurface_real`, `not_isTopologicalSurface_upperHalfPlane`,
  `exists_nontrivial_isTopologicalSurface`, `exists_nontrivial_not_isTopologicalSurface`:
  cardinality, dimensional, and half-plane boundary obstructions and `[Nontrivial]` witnesses.
* `IsTopologicalSurface.instProdReal`, `IsTopologicalSurface.instComplex`,
  `IsTopologicalSurface.instEuclideanSpaceFinTwo`, `IsTopologicalSurface.instSphereFinThree`,
  `IsTopologicalSurface.instOnePointComplex`, `IsTopologicalSurface.instProdCircle`,
  `IsTopologicalSurface.of_prod_addCircle`, `IsTopologicalSurface.instProdAddCircle`,
  `IsTopologicalSurface.instRealProjectiveSpaceTwo`: standard planar, spherical, toroidal, and
  projective surface models.
* `TauCeti.ConnectedSum.secondCountableTopology`, `TauCeti.ConnectedSum.isTopologicalSurface`,
  `TauCeti.ConnectedSum.compactSpace_of_isTopologicalSurface`,
  `TauCeti.ConnectedSum.pathConnectedSpace`,
  `TauCeti.ConnectedSum.connectedSpace_and_pathConnectedSpace`: surface structure, compactness,
  connectedness, and path-connectedness of `TauCeti.ConnectedSum e₁ e₂`.
-/

public section

open Function Metric Module Set Topology TopologicalSpace

/-! ### 1. Definition and Equivalent Two-Dimensional Chart Models -/

/-- A topological space `X` is a *topological surface* (without boundary) if `X` is Hausdorff,
second-countable, and every point `x : X` belongs to the open source of an open partial
homeomorphism from `X` to `ℝ × ℝ`. -/
class IsTopologicalSurface (X : Type*) [TopologicalSpace X] : Prop
    extends T2Space X, SecondCountableTopology X where
  /-- Every point of a topological surface admits an open partial homeomorphism into `ℝ × ℝ`. -/
  exists_openPartialHomeomorph :
    ∀ x : X, ∃ φ : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ φ.source

/-- Characterization of `IsTopologicalSurface X` as Hausdorffness, second-countability, and
existence of plane charts `OpenPartialHomeomorph X (ℝ × ℝ)` around every point. -/
@[grind =]
theorem isTopologicalSurface_iff (X : Type*) [TopologicalSpace X] :
    IsTopologicalSurface X ↔
      T2Space X ∧ SecondCountableTopology X ∧
        ∀ x : X, ∃ φ : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ φ.source :=
  ⟨fun h ↦ ⟨h.toT2Space, h.toSecondCountableTopology, h.exists_openPartialHomeomorph⟩,
    fun ⟨hT2, hSC, hChart⟩ ↦
      { toT2Space := hT2
        toSecondCountableTopology := hSC
        exists_openPartialHomeomorph := hChart }⟩

section ChartEquivalence

/-- A topological space `X` is a topological surface if and only if `X` is Hausdorff,
second-countable, and every point of `X` belongs to the source of an open partial homeomorphism
from `X` to any given two-dimensional real normed space `E`. -/
theorem isTopologicalSurface_iff_normedSpace (X E : Type*) [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) :
    IsTopologicalSurface X ↔
      T2Space X ∧ SecondCountableTopology X ∧
        ∀ x : X, ∃ φ : OpenPartialHomeomorph X E, x ∈ φ.source := by
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ) := by simp [hE]
  obtain ⟨L⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hdim
  let e : E ≃ₜ ℝ × ℝ := L.toHomeomorph
  rw [isTopologicalSurface_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  exact ⟨fun ⟨φ, hx⟩ ↦ ⟨φ.transHomeomorph e.symm, hx⟩,
    fun ⟨ψ, hx⟩ ↦ ⟨ψ.transHomeomorph e, hx⟩⟩

/-- A topological space `X` is a topological surface if and only if `X` is Hausdorff,
second-countable, and every point of `X` belongs to the source of an open partial homeomorphism
from `X` to `EuclideanSpace ℝ (Fin 2)`. -/
theorem isTopologicalSurface_iff_euclideanSpace (X : Type*) [TopologicalSpace X] :
    IsTopologicalSurface X ↔
      T2Space X ∧ SecondCountableTopology X ∧
        ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source :=
  isTopologicalSurface_iff_normedSpace X (EuclideanSpace ℝ (Fin 2)) (by simp)

/-- Any Hausdorff, second-countable space `X` carrying a `ChartedSpace E X` atlas modeled on a
two-dimensional real normed space `E` is a topological surface. -/
theorem IsTopologicalSurface.of_chartedSpace {X : Type*} (E : Type*)
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
    (hE : Module.finrank ℝ E = 2) :
    IsTopologicalSurface X :=
  (isTopologicalSurface_iff_normedSpace X E hE).mpr
    ⟨inferInstance, inferInstance, fun x ↦ ⟨chartAt E x, mem_chart_source E x⟩⟩

end ChartEquivalence

/-! ### 2. Local Compactness, Path-Connectedness, and Subspace/Coproduct Permanence -/

namespace IsTopologicalSurface

section PointSet

variable (X : Type*) [TopologicalSpace X] [IsTopologicalSurface X]

/-- Every topological surface is locally compact. -/
instance (priority := 100) instLocallyCompactSpace : LocallyCompactSpace X := by
  have hbasis : ∀ x : X, (𝓝 x).HasBasis
      (fun K : Set (ℝ × ℝ) ↦
        let φ := (exists_openPartialHomeomorph (X := X) x).choose
        K ∈ 𝓝 (φ x) ∧ IsCompact K ∧ K ⊆ φ.target)
      (fun K ↦ (exists_openPartialHomeomorph (X := X) x).choose.symm '' K) := fun x ↦ by
    set φ := (exists_openPartialHomeomorph (X := X) x).choose
    have hx : x ∈ φ.source := (exists_openPartialHomeomorph (X := X) x).choose_spec
    rw [← φ.symm_map_nhds_eq hx]
    exact ((compact_basis_nhds (φ x)).hasBasis_self_subset
      (φ.open_target.mem_nhds (φ.map_source hx))).map φ.symm
  refine .of_hasBasis hbasis ?_
  rintro x K ⟨-, hKc, hKt⟩
  exact hKc.image_of_continuousOn
    ((exists_openPartialHomeomorph (X := X) x).choose.continuousOn_symm.mono hKt)

/-- Every topological surface is locally path-connected. -/
instance (priority := 100) instLocallyPathConnectedSpace : LocallyPathConnectedSpace X := by
  have hbasis : ∀ x : X, (𝓝 x).HasBasis
      (fun s : Set (ℝ × ℝ) ↦
        let φ := (exists_openPartialHomeomorph (X := X) x).choose
        s ∈ 𝓝 (φ x) ∧ IsPathConnected s ∧ s ⊆ φ.target)
      (fun s ↦ (exists_openPartialHomeomorph (X := X) x).choose.symm '' s) := fun x ↦ by
    set φ := (exists_openPartialHomeomorph (X := X) x).choose
    have hx : x ∈ φ.source := (exists_openPartialHomeomorph (X := X) x).choose_spec
    rw [← φ.symm_map_nhds_eq hx]
    exact (pathConnected_subset_basis φ.open_target (φ.map_source hx)).map φ.symm
  refine .of_bases hbasis ?_
  rintro x s ⟨-, hspc, hst⟩
  exact hspc.image' ((exists_openPartialHomeomorph (X := X) x).choose.continuousOn_symm.mono hst)

/-- Every topological surface is a regular topological space. -/
theorem regularSpace : RegularSpace X :=
  inferInstance

/-- Every topological surface is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace X :=
  inferInstance

/-- A topological surface is connected if and only if it is path-connected. -/
theorem connectedSpace_iff_pathConnectedSpace :
    ConnectedSpace X ↔ PathConnectedSpace X :=
  pathConnectedSpace_iff_connectedSpace.symm

variable {X}

/-- Every connected component of a topological surface is open. -/
theorem isOpen_connectedComponent (x : X) : IsOpen (connectedComponent x) :=
  _root_.isOpen_connectedComponent

/-- Every connected component of a topological surface is clopen. -/
theorem isClopen_connectedComponent (x : X) : IsClopen (connectedComponent x) :=
  _root_.isClopen_connectedComponent

end PointSet

end IsTopologicalSurface

section Permanence

/-- Any space admitting an open topological embedding into a topological surface is itself a
topological surface. -/
theorem Topology.IsOpenEmbedding.isTopologicalSurface {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalSurface X]
    {f : Y → X} (hf : IsOpenEmbedding f) :
    IsTopologicalSurface Y where
  toT2Space := hf.isEmbedding.t2Space
  toSecondCountableTopology := hf.isEmbedding.secondCountableTopology
  exists_openPartialHomeomorph y := by
    have : Nonempty Y := ⟨y⟩
    obtain ⟨φ, hfy⟩ := IsTopologicalSurface.exists_openPartialHomeomorph (f y)
    exact ⟨hf.toOpenPartialHomeomorph.trans φ, trivial, hfy⟩

/-- Homeomorphic transfer of `IsTopologicalSurface`. -/
theorem Homeomorph.isTopologicalSurface {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalSurface X] (e : X ≃ₜ Y) :
    IsTopologicalSurface Y :=
  e.symm.isOpenEmbedding.isTopologicalSurface

/-- Being a topological surface is invariant under homeomorphisms. -/
theorem Homeomorph.isTopologicalSurface_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsTopologicalSurface X ↔ IsTopologicalSurface Y :=
  ⟨fun _ ↦ e.isTopologicalSurface, fun _ ↦ e.symm.isTopologicalSurface⟩

/-- Every open subset of a topological surface is a topological surface. -/
theorem IsOpen.isTopologicalSurface {X : Type*} [TopologicalSpace X] [IsTopologicalSurface X]
    {U : Set X} (hU : IsOpen U) :
    IsTopologicalSurface U :=
  hU.isOpenEmbedding_subtypeVal.isTopologicalSurface

/-- The complement `X \ F` of any closed subset `F` of a topological surface `X` is a topological
surface. -/
theorem IsClosed.isTopologicalSurface_compl {X : Type*} [TopologicalSpace X]
    [IsTopologicalSurface X] {F : Set X} (hF : IsClosed F) :
    IsTopologicalSurface (↥Fᶜ) :=
  hF.isOpen_compl.isTopologicalSurface

/-- The complement `X \ F` of any finite subset `F` of a topological surface `X` is a topological
surface. -/
theorem Set.Finite.isTopologicalSurface_compl {X : Type*} [TopologicalSpace X]
    [IsTopologicalSurface X] {F : Set X} (hF : F.Finite) :
    IsTopologicalSurface (↥Fᶜ) :=
  hF.isClosed.isTopologicalSurface_compl

namespace IsTopologicalSurface

/-- Every bundled open subset `U : Opens X` of a topological surface `X` is a topological
surface. -/
instance instOpens {X : Type*} [TopologicalSpace X] [IsTopologicalSurface X]
    (U : Opens X) : IsTopologicalSurface U :=
  U.isOpen.isTopologicalSurface

/-- The disjoint sum `X ⊕ Y` of two topological surfaces is a topological surface. -/
instance instSum {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [IsTopologicalSurface X] [IsTopologicalSurface Y] :
    IsTopologicalSurface (X ⊕ Y) where
  exists_openPartialHomeomorph
    | .inl x => by
      obtain ⟨φ, hx⟩ := IsTopologicalSurface.exists_openPartialHomeomorph x
      exact ⟨φ.lift_openEmbedding IsOpenEmbedding.inl, mem_image_of_mem Sum.inl hx⟩
    | .inr y => by
      obtain ⟨φ, hy⟩ := IsTopologicalSurface.exists_openPartialHomeomorph y
      exact ⟨φ.lift_openEmbedding IsOpenEmbedding.inr, mem_image_of_mem Sum.inr hy⟩

/-- A countable coproduct `Σ i, X i` of topological surfaces is a topological surface. -/
instance instSigma {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalSurface (X i)] :
    IsTopologicalSurface (Σ i, X i) where
  exists_openPartialHomeomorph p := by
    obtain ⟨φ, hp⟩ := IsTopologicalSurface.exists_openPartialHomeomorph p.2
    exact ⟨φ.lift_openEmbedding IsOpenEmbedding.sigmaMk, mem_image_of_mem (Sigma.mk p.1) hp⟩

end IsTopologicalSurface

end Permanence

/-! ### 3. Transfer Along Local Homeomorphisms and Covering Maps -/

namespace IsLocalHomeomorph

/-- If `p : E → B` is a local homeomorphism from a Hausdorff second-countable space `E` into a
topological surface `B`, then `E` is a topological surface. -/
theorem isTopologicalSurface_domain {E B : Type*}
    [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
    [TopologicalSpace B] [IsTopologicalSurface B]
    {p : E → B} (hp : IsLocalHomeomorph p) :
    IsTopologicalSurface E where
  exists_openPartialHomeomorph e := by
    obtain ⟨ψ, he, rfl⟩ := hp e
    obtain ⟨φ, hpe⟩ := IsTopologicalSurface.exists_openPartialHomeomorph (ψ e)
    exact ⟨ψ.trans φ, he, hpe⟩

/-- If `p : E → B` is a surjective local homeomorphism from a topological surface `E` onto a
Hausdorff second-countable space `B`, then `B` is a topological surface. -/
theorem isTopologicalSurface_codomain {E B : Type*}
    [TopologicalSpace E] [IsTopologicalSurface E]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    {p : E → B} (hp : IsLocalHomeomorph p) (hsurj : Surjective p) :
    IsTopologicalSurface B where
  exists_openPartialHomeomorph b := by
    obtain ⟨e, rfl⟩ := hsurj b
    obtain ⟨φ, he⟩ := IsTopologicalSurface.exists_openPartialHomeomorph e
    exact ⟨(hp.localInverseAt e).trans φ,
      hp.apply_self_mem_localInverseAt_source,
      by simpa [hp.localInverseAt_apply_self] using he⟩

end IsLocalHomeomorph

namespace IsCoveringMap

/-- The total space `E` of a covering map `p : E → B` onto a topological surface `B` is
Hausdorff. -/
theorem t2Space_of_isTopologicalSurface {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [IsTopologicalSurface B]
    {p : E → B} (hp : IsCoveringMap p) :
    T2Space E :=
  hp.t2Space

/-- If `p : E → B` is a covering map onto a topological surface `B` such that every fiber
`p ⁻¹' {b}` is countable, then `E` is a topological surface. -/
theorem isTopologicalSurface {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [IsTopologicalSurface B]
    {p : E → B} (hp : IsCoveringMap p) (hfib : ∀ b : B, Countable (p ⁻¹' {b})) :
    IsTopologicalSurface E := by
  have : T2Space E := hp.t2Space
  have : SecondCountableTopology E := hp.secondCountableTopology_of_countable_fiber hfib
  exact hp.isLocalHomeomorph.isTopologicalSurface_domain

/-- Combined transfer statement for countable-fiber covering maps onto a topological surface `B`:
the total space `E` is Hausdorff, second-countable, and a topological surface. -/
theorem t2Space_and_secondCountable_and_isTopologicalSurface {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [IsTopologicalSurface B]
    {p : E → B} (hp : IsCoveringMap p) (hfib : ∀ b : B, Countable (p ⁻¹' {b})) :
    T2Space E ∧ SecondCountableTopology E ∧ IsTopologicalSurface E :=
  ⟨hp.t2Space, hp.secondCountableTopology_of_countable_fiber hfib, hp.isTopologicalSurface hfib⟩

end IsCoveringMap

/-! ### 4. Dimensional and Boundary Non-Surface Obstructions -/

section Obstructions

/-- Every nonempty open subset `U` of a topological surface `X` is infinite. -/
theorem IsTopologicalSurface.infinite_of_isOpen_nonempty {X : Type*}
    [TopologicalSpace X] [IsTopologicalSurface X]
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    Infinite U := by
  obtain ⟨x, hxU⟩ := hne
  obtain ⟨φ, hxφ⟩ := IsTopologicalSurface.exists_openPartialHomeomorph x
  have hVopen : IsOpen (φ '' (U ∩ φ.source)) :=
    φ.isOpen_image_of_subset_source (hU.inter φ.open_source) inter_subset_right
  have hφx : φ x ∈ φ '' (U ∩ φ.source) := ⟨x, ⟨hxU, hxφ⟩, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen (φ x) hφx
  let seqPt : ℕ → ℝ × ℝ := fun n ↦ ((φ x).1 + ε / ((n : ℝ) + 2), (φ x).2)
  have hmem_ball : ∀ n : ℕ, seqPt n ∈ ball (φ x) ε := fun n ↦ by
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
    have hpos : 0 < ε / ((n : ℝ) + 2) := div_pos hε (by linarith)
    have hlt : ε / ((n : ℝ) + 2) < ε := div_lt_self hε hn2
    rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos hpos, max_eq_left hpos.le]
    exact hlt
  have hmem_img : ∀ n : ℕ, seqPt n ∈ φ '' (U ∩ φ.source) := fun n ↦ hball (hmem_ball n)
  have hmem_tgt : ∀ n : ℕ, seqPt n ∈ φ.target := fun n ↦ by
    obtain ⟨y, hy, hy_eq⟩ := hmem_img n
    rw [← hy_eq]
    exact φ.map_source hy.2
  have hmem_U : ∀ n : ℕ, φ.symm (seqPt n) ∈ U := fun n ↦ by
    obtain ⟨y, hy, hy_eq⟩ := hmem_img n
    rw [← hy_eq, φ.left_inv hy.2]
    exact hy.1
  refine Infinite.of_injective (fun n : ℕ ↦ (⟨φ.symm (seqPt n), hmem_U n⟩ : U)) ?_
  intro m n hmn
  have hseq : seqPt m = seqPt n := by
    have hval : φ.symm (seqPt m) = φ.symm (seqPt n) := congrArg Subtype.val hmn
    calc
      seqPt m = φ (φ.symm (seqPt m)) := (φ.right_inv (hmem_tgt m)).symm
      _ = φ (φ.symm (seqPt n)) := congrArg φ hval
      _ = seqPt n := φ.right_inv (hmem_tgt n)
  have hfst : (φ x).1 + ε / ((m : ℝ) + 2) = (φ x).1 + ε / ((n : ℝ) + 2) :=
    congrArg Prod.fst hseq
  have hdiv : ε / ((m : ℝ) + 2) = ε / ((n : ℝ) + 2) := add_left_cancel hfst
  have hm0 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hdenom : (m : ℝ) + 2 = (n : ℝ) + 2 := by
    have h1 := (div_eq_div_iff hm0 hn0).mp hdiv
    exact mul_left_cancel₀ hε.ne' h1.symm
  exact Nat.cast_injective (add_right_cancel hdenom)

/-- Every nonempty topological surface is infinite. -/
theorem IsTopologicalSurface.infinite (X : Type*) [TopologicalSpace X]
    [Nonempty X] [IsTopologicalSurface X] :
    Infinite X := by
  have : Infinite (univ : Set X) :=
    IsTopologicalSurface.infinite_of_isOpen_nonempty isOpen_univ univ_nonempty
  exact Infinite.of_injective (fun x : (univ : Set X) ↦ x.1) Subtype.val_injective

/-- No nonempty discrete topological space is a topological surface. -/
theorem not_isTopologicalSurface_of_discreteTopology (X : Type*)
    [TopologicalSpace X] [Nonempty X] [DiscreteTopology X] :
    ¬ IsTopologicalSurface X := by
  intro hS
  obtain ⟨x⟩ := ‹Nonempty X›
  have hinf : Infinite ({x} : Set X) :=
    IsTopologicalSurface.infinite_of_isOpen_nonempty (isOpen_discrete {x}) (singleton_nonempty x)
  exact hinf.false

/-- Negative `[Nontrivial]` witness: the two-point discrete space `Bool` is not a topological
surface. -/
theorem not_isTopologicalSurface_bool : ¬ IsTopologicalSurface Bool :=
  not_isTopologicalSurface_of_discreteTopology Bool

/-- The real line `ℝ` is not a topological surface without boundary. -/
theorem not_isTopologicalSurface_real : ¬ IsTopologicalSurface ℝ := by
  intro hS
  obtain ⟨φ, h0⟩ := hS.exists_openPartialHomeomorph (0 : ℝ)
  have : Nonempty φ.source := ⟨⟨0, h0⟩⟩
  have hdim : Module.finrank ℝ ℝ = Module.finrank ℝ (ℝ × ℝ) :=
    φ.open_source.isOpenEmbedding_subtypeVal.finrank_eq φ.isOpenEmbedding_restrict
  have h1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  omega

/-- The closed upper half-plane `ℝ × Set.Ici (0 : ℝ)` is not a topological surface without
boundary. -/
theorem not_isTopologicalSurface_upperHalfPlane :
    ¬ IsTopologicalSurface (ℝ × Set.Ici (0 : ℝ)) := by
  intro hS
  let p₀ : ℝ × Set.Ici (0 : ℝ) := ((0 : ℝ), ⟨0, le_rfl⟩)
  obtain ⟨ψ, hp₀⟩ := hS.exists_openPartialHomeomorph p₀
  let g : ℝ × ℝ → ℝ × ℝ := fun q ↦ ((ψ.symm q).1, (ψ.symm q).2.1)
  have hg_cont : ContinuousOn g ψ.target := by
    have hsub : Continuous (fun p : ℝ × Set.Ici (0 : ℝ) ↦ (p.1, p.2.1)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    exact hsub.comp_continuousOn ψ.continuousOn_invFun
  have hg_inj : InjOn g ψ.target := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 : (g q₁).1 = (g q₂).1 := congrArg Prod.fst heq
    have h2 : (g q₁).2 = (g q₂).2 := congrArg Prod.snd heq
    exact ψ.symm.injOn (ψ.symm_source ▸ hq₁) (ψ.symm_source ▸ hq₂)
      (Prod.ext h1 (Subtype.ext h2))
  have hOpen : IsOpen (g '' ψ.target) :=
    ψ.open_target.image_of_continuousOn_of_injOn (E := ℝ × ℝ) (F := ℝ × ℝ) hg_cont hg_inj rfl
  have hg₀ : g (ψ p₀) = (0, 0) := by
    dsimp only [g]
    rw [ψ.left_inv hp₀]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOpen (0, 0) ⟨ψ p₀, ψ.map_source hp₀, hg₀⟩
  have hdist : dist ((0 : ℝ), -ε / 2) (0, 0) < ε := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_neg (by linarith),
      max_eq_right (by linarith)]
    linarith
  obtain ⟨q, -, hq⟩ := hball (mem_ball.mpr hdist)
  have hnonneg : 0 ≤ (ψ.symm q).2.1 := (ψ.symm q).2.2
  have hneg : (ψ.symm q).2.1 = -ε / 2 := congrArg Prod.snd hq
  linarith

end Obstructions

/-! ### 5. Standard Planar, Spherical, Toroidal, and Projective Models -/

namespace IsTopologicalSurface

/-- The Cartesian plane `ℝ × ℝ` is a topological surface. -/
instance instProdReal : IsTopologicalSurface (ℝ × ℝ) where
  exists_openPartialHomeomorph x := ⟨OpenPartialHomeomorph.refl (ℝ × ℝ), mem_univ x⟩

/-- The complex plane `ℂ` is a topological surface. -/
instance instComplex : IsTopologicalSurface ℂ :=
  of_chartedSpace ℂ Complex.finrank_real_complex

/-- The two-dimensional Euclidean plane `EuclideanSpace ℝ (Fin 2)` is a topological surface. -/
instance instEuclideanSpaceFinTwo : IsTopologicalSurface (EuclideanSpace ℝ (Fin 2)) :=
  of_chartedSpace (EuclideanSpace ℝ (Fin 2)) (by simp)

/-- The unit two-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` is a topological
surface. -/
instance instSphereFinThree :
    IsTopologicalSurface (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  of_chartedSpace (EuclideanSpace ℝ (Fin 2)) (by simp)

/-- The Riemann sphere `OnePoint ℂ` is a topological surface. -/
instance instOnePointComplex : IsTopologicalSurface (OnePoint ℂ) := by
  have e : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  exact e.symm.isTopologicalSurface

/-- The two-torus `Circle × Circle` is a topological surface. -/
instance instProdCircle : IsTopologicalSurface (Circle × Circle) := by
  let e1 : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  let eProd : ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) ≃ₜ ℝ × ℝ :=
    e1.toHomeomorph.prodCongr e1.toHomeomorph
  refine { exists_openPartialHomeomorph := fun x ↦ ?_ }
  refine ⟨(chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    x).transHomeomorph eProd, ?_⟩
  simp

/-- For any nonzero real periods `p ≠ 0` and `q ≠ 0`, the additive two-torus
`AddCircle p × AddCircle q` is a topological surface. -/
theorem of_prod_addCircle {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    IsTopologicalSurface (AddCircle p × AddCircle q) :=
  ((AddCircle.homeomorphCircle hp).prodCongr
    (AddCircle.homeomorphCircle hq)).symm.isTopologicalSurface

/-- Typeclass instance equipping `AddCircle p × AddCircle q` with `IsTopologicalSurface` for any
nonzero real periods `[NeZero p]` and `[NeZero q]`. -/
instance instProdAddCircle (p q : ℝ) [NeZero p] [NeZero q] :
    IsTopologicalSurface (AddCircle p × AddCircle q) :=
  of_prod_addCircle (NeZero.ne p) (NeZero.ne q)

/-- The real projective plane `TauCeti.RealProjectiveSpace 2` is a topological surface. -/
instance instRealProjectiveSpaceTwo :
    IsTopologicalSurface (TauCeti.RealProjectiveSpace 2) := by
  have : IsTopologicalSurface (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) := instSphereFinThree
  have : SecondCountableTopology (TauCeti.RealProjectiveSpace 2) :=
    (TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk 2).secondCountableTopology
  exact
    (TauCeti.RealProjectiveSpace.isCoveringMap_mk 2).isLocalHomeomorph.isTopologicalSurface_codomain
      (TauCeti.RealProjectiveSpace.mk_surjective 2)

end IsTopologicalSurface

/-! ### 6. Connected Sum of Topological Surfaces -/

namespace TauCeti.ConnectedSum

section ConnectedSumGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [IsTopologicalSurface M]
  {N : Type*} [TopologicalSpace N] [IsTopologicalSurface N]
  {e₁ : E → M} {e₂ : E → N}

/-- The connected sum `TauCeti.ConnectedSum e₁ e₂` of two topological surfaces along open
embeddings `e₁ : E → M` and `e₂ : E → N` is second-countable. -/
theorem secondCountableTopology (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    SecondCountableTopology (TauCeti.ConnectedSum e₁ e₂) :=
  (isOpenQuotientMap_mk h₁ h₂).secondCountableTopology

/-- The connected sum of two compact topological surfaces along open coordinate balls is
compact. -/
theorem compactSpace_of_isTopologicalSurface [CompactSpace M] [CompactSpace N]
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    CompactSpace (TauCeti.ConnectedSum e₁ e₂) :=
  compactSpace h₁ h₂

end ConnectedSumGeneral

section ConnectedSumFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [IsTopologicalSurface M]
  {N : Type*} [TopologicalSpace N] [IsTopologicalSurface N]
  {e₁ : E → M} {e₂ : E → N}

/-- The connected sum `TauCeti.ConnectedSum e₁ e₂` of two topological surfaces along open
embeddings `e₁ : E → M` and `e₂ : E → N` of a finite-dimensional real inner product space `E` is a
topological surface without boundary. -/
theorem isTopologicalSurface (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    IsTopologicalSurface (TauCeti.ConnectedSum e₁ e₂) := by
  have : T2Space (TauCeti.ConnectedSum e₁ e₂) := t2Space h₁ h₂
  have : SecondCountableTopology (TauCeti.ConnectedSum e₁ e₂) := secondCountableTopology h₁ h₂
  exact (isLocalHomeomorph_mk h₁ h₂).isTopologicalSurface_codomain (mk_surjective e₁ e₂)

/-- If `E` is a two-dimensional real inner product space and `M`, `N` are connected topological
surfaces, then `TauCeti.ConnectedSum e₁ e₂` is path-connected. -/
theorem pathConnectedSpace [ConnectedSpace M] [ConnectedSpace N]
    (he : Module.finrank ℝ E = 2) (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    PathConnectedSpace (TauCeti.ConnectedSum e₁ e₂) := by
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, he]
    exact Nat.one_lt_ofNat
  have : ConnectedSpace (TauCeti.ConnectedSum e₁ e₂) := connectedSpace hrank h₁ h₂
  have : IsTopologicalSurface (TauCeti.ConnectedSum e₁ e₂) := isTopologicalSurface h₁ h₂
  exact (IsTopologicalSurface.connectedSpace_iff_pathConnectedSpace _).mp inferInstance

/-- If `E` is a two-dimensional real inner product space and `M`, `N` are connected topological
surfaces, then `TauCeti.ConnectedSum e₁ e₂` is both connected and path-connected. -/
theorem connectedSpace_and_pathConnectedSpace [ConnectedSpace M] [ConnectedSpace N]
    (he : Module.finrank ℝ E = 2) (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) :
    ConnectedSpace (TauCeti.ConnectedSum e₁ e₂) ∧
      PathConnectedSpace (TauCeti.ConnectedSum e₁ e₂) := by
  have hpc : PathConnectedSpace (TauCeti.ConnectedSum e₁ e₂) := pathConnectedSpace he h₁ h₂
  exact ⟨inferInstance, hpc⟩

end ConnectedSumFiniteDim

end TauCeti.ConnectedSum

section Witnesses

/-- Domain-authentic `[Nontrivial]` positive witness for `IsTopologicalSurface`. -/
theorem exists_nontrivial_isTopologicalSurface :
    ∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧ IsTopologicalSurface X :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance⟩

/-- Domain-authentic `[Nontrivial]` negative witness for `IsTopologicalSurface`. -/
theorem exists_nontrivial_not_isTopologicalSurface :
    ∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧ ¬ IsTopologicalSurface X :=
  ⟨Bool, inferInstance, inferInstance, not_isTopologicalSurface_bool⟩

end Witnesses

end
