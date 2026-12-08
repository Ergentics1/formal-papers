/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialSpace.Basic
public import PaperLib.CategoryTheory.HigherToposAlgebra.RealizationCW
public import Mathlib.Topology.CWComplex.Abstract.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.KanWhitehead
import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationNorm
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
import TauCeti.AlgebraicTopology.SimplicialSet.Op
import TauCeti.Topology.CWComplex.Abstract.Classical
import TauCeti.Topology.Homotopy.Extension.DeformationRetract
import TauCeti.Topology.Homotopy.Extension.Pushout
import TauCeti.Topology.Homotopy.Extension.Tower

/-!
# CW-Complex Structure on Geometric Realizations of Simplicial Sets

Constructs the canonical categorical and classical CW-complex structures on `|X| = SSet.toTop.obj X`
for any `X : SSet.{u}`, relative CW structures for monomorphisms, finiteness bridges, Whitehead
homotopy equivalences for simplicial weak homotopy equivalences, and natural opposite realization
homeomorphisms `|X.op| ≃ₜ |X|` and `|nerve Cᵒᵖ| ≃ₜ |nerve C|`.

## Main declarations

* `SSet.stdSimplexToTopIsoDisk`, `SSet.boundaryToTopIsoDiskBoundary`,
  `SSet.boundaryToTopArrowIso`: identifies `(|Δ[n]|, |∂Δ[n]|)` with `(𝔻 n, ∂𝔻 n)`.
* `SSet.toTopRelativeCWComplexOfMono`, `SSet.toTopCWComplex`, `SSet.instT2SpaceToTop`,
  `SSet.toTopClassicalCWComplex`, `SSet.toTopClassicalCWComplexCellEquiv`, `SSet.instCWTypeToTop`:
  CW structures, Hausdorffness, and `TauCeti.CWType |X|`.
* `SSet.isClosedEmbedding_toTop_subcomplex_ι`,
  `SSet.hasHomotopyExtensionProperty_range_toTop_map_of_mono`: monomorphisms realize to closed
  cofibrations (re-exporting `SSet.isClosedEmbedding_toTop_map_of_mono` from
  `PaperLib.CategoryTheory.HigherToposAlgebra.RealizationCW`).
* `SSet.nonDegenerateSigmaEquivN`, `SSet.finite_iff_finite_sigma_nonDegenerate`,
  `SSet.finite_toTopClassicalCWComplex`, `SSet.instFiniteCWTypeToTop`: finite CW type for finite
  `X`.
* `SSet.instContractibleSpaceToTopHorn`,
  `SSet.isWeakHomotopyEquivalence_toTop_map_of_anodyneExtensions`,
  `SSet.isWeakHomotopyEquivalence_toTop_map`,
  `SSet.homotopyEquivOfToTopIsWeakHomotopyEquivalence`,
  `SSet.homotopyEquivOfIsWeakHomotopyEquivalence`: horn contractibility, realization of anodyne
  extensions and weak homotopy equivalences, and Whitehead bridges.
* `SSet.toTopOpIso`, `SSet.opFunctorCompToTopIso`, `SSet.toTopOpHomeomorph`,
  `CategoryTheory.nerve.toTopOpIso`, `CategoryTheory.nerve.toTopOpHomeomorph`: natural opposite
  realization homeomorphisms.
-/

public section

open CategoryTheory Limits Opposite Convexity Topology HomotopicalAlgebra
open scoped Simplicial ContinuousMap

universe u

namespace SSet

/-! ### 1. Realization of `(Δ[n], ∂Δ[n])` as `(𝔻 n, ∂𝔻 n)` -/

section SimplexDiskPair

private noncomputable def stdSimplexHomeomorphClosedBall (n : ℕ) :
    StdSimplex ℝ (Fin (n + 1)) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex (ι := Fin (n + 1))).symm.trans
    (AbstractSimplicialComplex.realizationTopHomeomorphClosedBall n)

private lemma norm_stdSimplexHomeomorphClosedBall_eq_one_iff (n : ℕ)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    ‖(stdSimplexHomeomorphClosedBall n w).1‖ = 1 ↔ ∃ j : Fin (n + 1), w.weights j = 0 := by
  rw [stdSimplexHomeomorphClosedBall, Homeomorph.trans_apply,
    AbstractSimplicialComplex.realizationTopHomeomorphClosedBall_norm_eq_one_iff,
    show ((AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex
      (ι := Fin (n + 1))).symm w).1 = w.weights from Finsupp.ext fun i ↦
      AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex_symm_apply_val w i,
    ne_eq, Finset.eq_univ_iff_forall]
  simp [Finsupp.mem_support_iff]

/-- Canonical isomorphism `|Δ[n]| ≅ 𝔻 n` in `TopCat.{u}` identifying the geometric realization
of the standard `n`-simplex with the Euclidean `n`-disk. -/
noncomputable def stdSimplexToTopIsoDisk (n : ℕ) :
    |(Δ[n] : SSet.{u})| ≅ TopCat.disk.{u} n :=
  TopCat.isoOfHomeo <| (SimplexCategory.toTopHomeo ⦋n⦌).trans <|
    (stdSimplexHomeomorphClosedBall n).trans Homeomorph.ulift.symm

private lemma toTopHomeo_toTopObjMk_stdSimplex {n m : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    ⦋n⦌.toTopHomeo (toTopObjMk x w) = StdSimplex.map (stdSimplex.objEquiv x) w := by
  have hx : toTopObjMk x w = toTop.{u}.map (SSet.stdSimplex.{u}.map (stdSimplex.objEquiv x))
      (⦋m⦌.toTopHomeo.symm w) := by
    rw [toTopObjMk_def]
    have hd : (((sSetTopAdj.{u}.unit.app Δ[n]).app (op ⦋m⦌) x).down :
        SimplexCategory.toTop.{u}.obj ⦋m⦌ ⟶ |(Δ[n] : SSet.{u})|) =
        toTopSimplex.{u}.inv.app ⦋m⦌ ≫
          toTop.{u}.map (SSet.stdSimplex.{u}.map (stdSimplex.objEquiv x)) := by
      rw [sSetTopAdj_unit_app_app_down, show yonedaEquiv.symm x =
        SSet.stdSimplex.{u}.map (stdSimplex.objEquiv x) from rfl]
    exact ConcreteCategory.congr_hom hd (ULift.up w)
  rw [hx, SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply]

private lemma toTop_boundary_map_mem_sphere {n : ℕ} (z : |(∂Δ[n] : SSet.{u})|) :
    ((stdSimplexToTopIsoDisk.{u} n).hom (toTop.map ∂Δ[n].ι z)).down.1 ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  obtain ⟨m, x, w, rfl⟩ := toTopObjMk_surjective _ z
  rw [mem_sphere_zero_iff_norm]
  change ‖(stdSimplexHomeomorphClosedBall n
    (⦋n⦌.toTopHomeo (toTop.map ∂Δ[n].ι (toTopObjMk x w)))).1‖ = 1
  rw [norm_stdSimplexHomeomorphClosedBall_eq_one_iff, toTop_map_toTopObjMk]
  change ∃ j, (⦋n⦌.toTopHomeo (toTopObjMk x.1 w)).weights j = 0
  rw [toTopHomeo_toTopObjMk_stdSimplex]
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range x.1).1 x.2
  refine ⟨j, ?_⟩
  rw [StdSimplex.weights_map_apply]
  exact Finset.sum_eq_zero fun a ha ↦ False.elim (hj ⟨a, (Finset.mem_filter.1 ha).2⟩)

private noncomputable def boundaryToDiskBoundary (n : ℕ) :
    |(∂Δ[n] : SSet.{u})| ⟶ TopCat.diskBoundary.{u} n :=
  TopCat.ofHom ⟨fun z ↦ ULift.up ⟨_, toTop_boundary_map_mem_sphere z⟩, by fun_prop⟩

private lemma boundaryToDiskBoundary_comp_incl (n : ℕ) :
    boundaryToDiskBoundary.{u} n ≫ TopCat.diskBoundaryInclusion n =
      toTop.map ∂Δ[n].ι ≫ (stdSimplexToTopIsoDisk n).hom := by
  ext z; exact ULift.ext (Subtype.ext rfl)

private lemma isIso_boundaryToDiskBoundary (n : ℕ) : IsIso (boundaryToDiskBoundary.{u} n) := by
  have hcomp := boundaryToDiskBoundary_comp_incl.{u} n
  have hce₁ : IsClosedEmbedding (toTop.{u}.map ∂Δ[n].ι ≫ (stdSimplexToTopIsoDisk.{u} n).hom) :=
    (TopCat.homeoOfIso (stdSimplexToTopIsoDisk.{u} n)).isClosedEmbedding.comp
      (isClosedEmbedding_toTop_subcomplex ∂Δ[n])
  have hce₂ : IsClosedEmbedding (TopCat.diskBoundaryInclusion.{u} n) :=
    TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion n
  have hce : IsClosedEmbedding (boundaryToDiskBoundary.{u} n) :=
    (hce₂.of_comp_iff (f := boundaryToDiskBoundary.{u} n)).1 <| by
      convert hce₁ using 1; exact funext fun z ↦ ConcreteCategory.congr_hom hcomp z
  have hsurj : Function.Surjective (boundaryToDiskBoundary.{u} n) := by
    cases n with
    | zero =>
      intro s
      have h1 : ‖s.down.1‖ = 1 := mem_sphere_zero_iff_norm.1 s.down.2
      simp [Subsingleton.elim s.down.1 0] at h1
    | succ m =>
      intro s
      let w : StdSimplex ℝ (Fin (m + 2)) :=
        (stdSimplexHomeomorphClosedBall (m + 1)).symm
          ⟨s.down.1, Metric.sphere_subset_closedBall s.down.2⟩
      have hw : ∃ j : Fin (m + 2), w.weights j = 0 := by
        rw [← norm_stdSimplexHomeomorphClosedBall_eq_one_iff]
        simp [w, mem_sphere_zero_iff_norm.1 s.down.2]
      obtain ⟨j, hj⟩ := hw
      let u : StdSimplex ℝ (Fin (m + 1)) :=
        StdSimplex.comap (Fin.succAbove_right_injective (p := j)) w
          fun _ hi ↦ Fin.exists_succAbove_eq fun hij ↦ Finsupp.mem_support_iff.1 hi (hij ▸ hj)
      refine ⟨toTopObjMk ((boundary.ι j).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))) u, ?_⟩
      refine ULift.ext (Subtype.ext ?_)
      change (stdSimplexHomeomorphClosedBall (m + 1) (⦋m + 1⦌.toTopHomeo
        (toTop.map ∂Δ[m + 1].ι (toTopObjMk _ u)))).1 = s.down.1
      rw [toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex]
      have hmap : StdSimplex.map j.succAbove u = w := StdSimplex.map_comap _ _ _
      change (stdSimplexHomeomorphClosedBall (m + 1) (StdSimplex.map j.succAbove u)).1 = s.down.1
      rw [hmap]
      exact congrArg Subtype.val ((stdSimplexHomeomorphClosedBall (m + 1)).apply_symm_apply _)
  exact TopCat.isIso_of_bijective_of_isClosedMap _ ⟨hce.injective, hsurj⟩ hce.isClosedMap

/-- Canonical isomorphism `|∂Δ[n]| ≅ ∂𝔻 n` in `TopCat.{u}` identifying the geometric realization
of the boundary of the standard `n`-simplex with the unit `(n - 1)`-sphere. -/
noncomputable def boundaryToTopIsoDiskBoundary (n : ℕ) :
    |(∂Δ[n] : SSet.{u})| ≅ TopCat.diskBoundary.{u} n :=
  have := isIso_boundaryToDiskBoundary.{u} n
  asIso (boundaryToDiskBoundary.{u} n)

/-- The simplex-to-disk and boundary-to-sphere isomorphisms intertwine `|∂Δ[n].ι|` with
`TopCat.diskBoundaryInclusion n`. -/
@[reassoc]
lemma boundaryToTopIsoDiskBoundary_hom_comp (n : ℕ) :
    (boundaryToTopIsoDiskBoundary.{u} n).hom ≫ TopCat.diskBoundaryInclusion n =
      toTop.map ∂Δ[n].ι ≫ (stdSimplexToTopIsoDisk n).hom :=
  boundaryToDiskBoundary_comp_incl n

/-- Arrow isomorphism in `TopCat.{u}` identifying the geometric realization of the boundary
inclusion `∂Δ[n] ⟶ Δ[n]` with `TopCat.diskBoundaryInclusion n : ∂𝔻 n ⟶ 𝔻 n`. -/
noncomputable def boundaryToTopArrowIso (n : ℕ) :
    Arrow.mk (toTop.{u}.map ∂Δ[n].ι) ≅ Arrow.mk (TopCat.diskBoundaryInclusion.{u} n) :=
  Arrow.isoMk (boundaryToTopIsoDiskBoundary n) (stdSimplexToTopIsoDisk n)
    (boundaryToTopIsoDiskBoundary_hom_comp n)

end SimplexDiskPair

/-! ### 2. Categorical and Classical CW Structure on `|X|` and Relative CW Structure on `|i|` -/

section CWStructure

private noncomputable def attachCellsMap {C D : Type*} [Category C] [Category D]
    (L : C ⥤ D) [PreservesColimits L] {α : Type*} {A B : α → C} {g : ∀ a, A a ⟶ B a}
    {X₁ X₂ : C} {f : X₁ ⟶ X₂} (c : AttachCells g f) :
    AttachCells (fun a ↦ L.map (g a)) (L.map f) where
  ι := c.ι
  π := c.π
  cofan₁ := Cofan.mk (L.obj c.cofan₁.pt) (fun i ↦ L.map (c.cofan₁.inj i))
  cofan₂ := Cofan.mk (L.obj c.cofan₂.pt) (fun i ↦ L.map (c.cofan₂.inj i))
  isColimit₁ := isColimitCofanMkObjOfIsColimit L _ _ c.isColimit₁
  isColimit₂ := isColimitCofanMkObjOfIsColimit L _ _ c.isColimit₂
  m := L.map c.m
  hm i := by
    change L.map (c.cofan₁.inj i) ≫ L.map c.m = L.map (g (c.π i)) ≫ L.map (c.cofan₂.inj i)
    rw [← L.map_comp, ← L.map_comp, c.hm i]
  g₁ := L.map c.g₁
  g₂ := L.map c.g₂
  isPushout := c.isPushout.map L

/-- For any monomorphism `i : X ⟶ Y` of simplicial sets, its geometric realization
`|i| : |X| ⟶ |Y|` carries a canonical categorical relative CW-complex structure whose `n`-cells
are the nondegenerate `n`-simplices of `Y` outside the range of `i`. -/
noncomputable def toTopRelativeCWComplexOfMono {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    TopCat.RelativeCWComplex (toTop.map i) :=
  let c := relativeCellComplexOfMono i
  { F := c.F ⋙ toTop.{u}
    isoBot := toTop.{u}.mapIso c.isoBot
    incl := Functor.whiskerRight c.incl toTop.{u} ≫ (Functor.constComp ℕ Y toTop.{u}).hom
    isColimit := isColimitOfPreserves toTop.{u} c.isColimit
    fac := by
      change toTop.map c.isoBot.inv ≫ toTop.map (c.incl.app ⊥) ≫ 𝟙 _ = toTop.map i
      rw [Category.comp_id, ← Functor.map_comp, c.fac]
    attachCells := fun n hn ↦
      (attachCellsMap toTop.{u} (c.attachCells n hn)).reindexCellTypes
        (TopCat.RelativeCWComplex.basicCell n) id (fun _ ↦ boundaryToTopArrowIso n) }

/-- Every simplicial set `X : SSet.{u}` has a canonical categorical CW-complex structure on its
geometric realization `|X|`, with `n`-cells indexed by the nondegenerate `n`-simplices of `X`. -/
noncomputable def toTopCWComplex (X : SSet.{u}) : TopCat.CWComplex |X| :=
  let c := toTopRelativeCWComplexOfMono (Subcomplex.ι (⊥ : X.Subcomplex))
  let e : toTop.{u}.obj ((⊥ : X.Subcomplex) : SSet.{u}) ≅ ⊥_ TopCat.{u} :=
    (Subcomplex.isInitialBot.isInitialObj toTop.{u}).uniqueUpToIso initialIsInitial
  { F := c.F
    isoBot := c.isoBot ≪≫ e
    incl := c.incl
    isColimit := c.isColimit
    fac := by rw [Iso.trans_inv, Category.assoc, c.fac]; exact initialIsInitial.hom_ext _ _
    attachCells := c.attachCells }

/-- The geometric realization `|X|` of any simplicial set `X : SSet.{u}` is Hausdorff. -/
instance instT2SpaceToTop (X : SSet.{u}) : T2Space |X| := (toTopCWComplex X).t2Space

/-- Classical relative CW structure on `|Y|` relative to `Set.range (toTop.map i)` induced by a
simplicial monomorphism `i : X ⟶ Y`. -/
@[instance_reducible]
noncomputable def toTopRelCWComplexOfMono {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    Topology.RelCWComplex (Set.univ : Set |Y|) (Set.range (toTop.map i)) :=
  (toTopRelativeCWComplexOfMono i).toRelCWComplex

/-- Classical CW-complex structure on `Set.univ : Set |X|` for any simplicial set `X : SSet.{u}`,
with `n`-cells indexed by `X.nonDegenerate n`. -/
@[instance_reducible]
noncomputable def toTopClassicalCWComplex (X : SSet.{u}) :
    Topology.CWComplex (Set.univ : Set |X|) :=
  let _ := (toTopCWComplex X).toRelCWComplex
  have hD : Set.range (initial.to |X|) = ∅ := Set.range_eq_empty _
  { cell := Topology.RelCWComplex.cell (Set.univ : Set |X|)
    map := Topology.RelCWComplex.map
    source_eq := Topology.RelCWComplex.source_eq
    continuousOn := Topology.RelCWComplex.continuousOn
    continuousOn_symm := Topology.RelCWComplex.continuousOn_symm
    pairwiseDisjoint' := Topology.RelCWComplex.pairwiseDisjoint'
    mapsTo' n i := by simpa [hD] using Topology.RelCWComplex.mapsTo (C := (Set.univ : Set |X|)) n i
    closed' A hA h := Topology.RelCWComplex.closed' A hA ⟨h, by simp [hD]⟩
    union' := by simpa [hD] using Topology.RelCWComplex.union' (C := (Set.univ : Set |X|)) }

/-- The `n`-cells of `toTopClassicalCWComplex X` correspond bijectively to the nondegenerate
`n`-simplices `X.nonDegenerate n`. -/
noncomputable def toTopClassicalCWComplexCellEquiv (X : SSet.{u}) (n : ℕ) :
    let _ := toTopClassicalCWComplex X
    Topology.RelCWComplex.cell (Set.univ : Set |X|) n ≃ X.nonDegenerate n :=
  ((toTopCWComplex X).toRelCWComplexCellEquiv n).trans
    { toFun c := ⟨c.simplex, c.nonDegenerate⟩
      invFun x := { simplex := x.1, nonDegenerate := x.2, notMem := by simp }
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The geometric realization `|X|` of any simplicial set `X : SSet.{u}` has CW type
(`TauCeti.CWType |X|`). -/
instance instCWTypeToTop (X : SSet.{u}) : TauCeti.CWType |X| := (toTopCWComplex X).cwType

/-- The geometric realization `|A.ι| : |A| ⟶ |X|` of any subcomplex inclusion is a closed
embedding. -/
theorem isClosedEmbedding_toTop_subcomplex_ι {X : SSet.{u}} (A : X.Subcomplex) :
    IsClosedEmbedding (toTop.map A.ι) :=
  isClosedEmbedding_toTop_map_of_mono A.ι

/-- The image of the geometric realization `|i| : |X| ⟶ |Y|` of any simplicial monomorphism
`i : X ⟶ Y` has the homotopy extension property in `|Y|`. -/
theorem hasHomotopyExtensionProperty_range_toTop_map_of_mono {X Y : SSet.{u}} (i : X ⟶ Y)
    [Mono i] : TauCeti.HasHomotopyExtensionProperty (Set.range (toTop.map i)) := by
  let _ := toTopRelCWComplexOfMono i
  have himg := (TauCeti.hasHomotopyExtensionProperty_base
    (C := (Set.univ : Set |Y|)) (D := Set.range (toTop.map i))).image (Homeomorph.Set.univ |Y|)
  rwa [show (Homeomorph.Set.univ |Y|) ''
      (Subtype.val ⁻¹' Set.range (toTop.map i) : Set (Set.univ : Set |Y|)) =
      Set.range (toTop.map i) by ext y; simp] at himg

/-- The image of the geometric realization `|A.ι| : |A| ⟶ |X|` of any subcomplex inclusion has the
homotopy extension property in `|X|`. -/
theorem hasHomotopyExtensionProperty_range_toTop_subcomplex_ι {X : SSet.{u}} (A : X.Subcomplex) :
    TauCeti.HasHomotopyExtensionProperty (Set.range (toTop.map A.ι)) :=
  hasHomotopyExtensionProperty_range_toTop_map_of_mono A.ι

/-- Canonical bijection between the sigma type `Σ n, X.nonDegenerate n` and Mathlib's `X.N` of
nondegenerate simplices of `X`. -/
@[expose]
def nonDegenerateSigmaEquivN (X : SSet.{u}) : (Σ n : ℕ, X.nonDegenerate n) ≃ X.N where
  toFun p := N.mk p.2.1 p.2.2
  invFun s := ⟨s.dim, ⟨s.simplex, s.nonDegenerate⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma nonDegenerateSigmaEquivN_apply (X : SSet.{u}) (n : ℕ) (x : X.nonDegenerate n) :
    nonDegenerateSigmaEquivN X ⟨n, x⟩ = N.mk x.1 x.2 := rfl

@[simp]
lemma nonDegenerateSigmaEquivN_symm_apply (X : SSet.{u}) (s : X.N) :
    (nonDegenerateSigmaEquivN X).symm s = ⟨s.dim, ⟨s.simplex, s.nonDegenerate⟩⟩ := rfl

/-- A simplicial set `X` satisfies `X.Finite` if and only if `Σ n, X.nonDegenerate n` is finite. -/
theorem finite_iff_finite_sigma_nonDegenerate (X : SSet.{u}) :
    X.Finite ↔ _root_.Finite (Σ n : ℕ, X.nonDegenerate n) :=
  ⟨fun _ ↦ _root_.Finite.of_equiv X.N (nonDegenerateSigmaEquivN X).symm,
    fun _ ↦ ⟨_root_.Finite.of_equiv (Σ n : ℕ, X.nonDegenerate n) (nonDegenerateSigmaEquivN X)⟩⟩

/-- For a finite simplicial set `X`, the induced classical CW structure on `|X|` is a finite CW
complex. -/
theorem finite_toTopClassicalCWComplex (X : SSet.{u}) [X.Finite] :
    let _ := toTopClassicalCWComplex X
    Topology.RelCWComplex.Finite (Set.univ : Set |X|) := by
  let _ := toTopClassicalCWComplex X
  obtain ⟨d, hd⟩ := X.hasDimensionLT_of_finite
  refine
    { eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨d, fun n hn ↦
        (toTopClassicalCWComplexCellEquiv X n).isEmpty_congr.2 ⟨fun ⟨y, hy⟩ ↦ by
          rwa [X.nonDegenerate_eq_empty_of_hasDimensionLT d n hn] at hy⟩⟩
      finite_cell := fun n ↦
        _root_.Finite.of_equiv (X.nonDegenerate n) (toTopClassicalCWComplexCellEquiv X n).symm }

/-- The geometric realization `|X|` of a finite simplicial set `[X.Finite]` has finite CW type
(`TauCeti.FiniteCWType |X|`). -/
instance instFiniteCWTypeToTop (X : SSet.{u}) [X.Finite] : TauCeti.FiniteCWType |X| :=
  let _ := toTopClassicalCWComplex X
  have := finite_toTopClassicalCWComplex X
  (Homeomorph.Set.univ |X|).symm.finiteCWType

/-- The geometric realization `|X|` of a simplicial set with finitely many nondegenerate simplices
`[Finite (Σ n, X.nonDegenerate n)]` has finite CW type (`TauCeti.FiniteCWType |X|`). -/
theorem finiteCWType_toTop_of_finite_sigma (X : SSet.{u})
    [_root_.Finite (Σ n : ℕ, X.nonDegenerate n)] : TauCeti.FiniteCWType |X| :=
  have : X.Finite := (finite_iff_finite_sigma_nonDegenerate X).2 inferInstance
  inferInstance

end CWStructure

/-! ### 3. Horn Contractibility, Anodyne Realization, and Whitehead Bridges -/

section HomotopyEquivalences

open MonoidalCategory CartesianMonoidalCategory modelCategoryQuillen

private lemma mem_horn_vertex {n : ℕ} (k : Fin (n + 2)) :
    stdSimplex.const (n + 1) k (op ⦋0⦌) ∈
      (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _ := by
  rw [mem_horn_iff_notMem_range]
  let j : Fin (n + 2) := if k = 0 then 1 else 0
  have hjk : j ≠ k := by by_cases hk : k = 0 <;> simp [j, hk, Ne.symm]
  exact ⟨j, hjk, fun ⟨_, ha⟩ ↦ hjk ha.symm⟩

private lemma horn_ext_asOrderHom {n : ℕ} {k : Fin (n + 2)} {m : SimplexCategoryᵒᵖ}
    {x y : (Λ[n + 1, k] : SSet.{u}).obj m}
    (h : ∀ i, stdSimplex.asOrderHom x.1 i = stdSimplex.asOrderHom y.1 i) : x = y := by
  apply Subtype.ext; apply stdSimplex.objEquiv.injective; ext i; exact congrArg Fin.val (h i)

private lemma mem_horn_of_eq_self_or_k {n : ℕ} {k : Fin (n + 2)} {m : SimplexCategoryᵒᵖ}
    (x : (Λ[n + 1, k] : SSet.{u}).obj m) (f : Fin (m.unop.len + 1) →o Fin (n + 2))
    (hf : ∀ a, f a = stdSimplex.asOrderHom x.1 a ∨ f a = k) :
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk f) ∈
      (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m := by
  rw [mem_horn_iff]; intro huniv; apply (mem_horn_iff k x.1).1 x.2
  rw [Set.eq_univ_iff_forall] at huniv ⊢; intro j
  rcases huniv j with ⟨a, ha⟩ | rfl
  · change f a = j at ha
    rcases hf a with h1 | h2
    · exact Or.inl ⟨a, h1 ▸ ha⟩
    · exact Or.inr (h2 ▸ ha).symm
  · exact Or.inr rfl

private def hornMinMap (n : ℕ) (k : Fin (n + 2)) :
    (Λ[n + 1, k] : SSet.{u}) ⟶ (Λ[n + 1, k] : SSet.{u}) where
  app m := TypeCat.ofHom fun x ↦
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i ↦ min (stdSimplex.asOrderHom x.1 i) k,
          fun _ _ hij ↦ min_le_min_right k ((stdSimplex.asOrderHom x.1).monotone hij)⟩),
      mem_horn_of_eq_self_or_k x _ fun a ↦ min_choice (stdSimplex.asOrderHom x.1 a) k⟩
  naturality _ _ _ := by ext _; exact horn_ext_asOrderHom fun _ ↦ rfl

private def hornPrismMap {n : ℕ} {k : Fin (n + 2)} (φ : Fin (n + 2) × Fin 2 →o Fin (n + 2))
    (hφ : ∀ a e, φ (a, e) = a ∨ φ (a, e) = k) :
    (Λ[n + 1, k] : SSet.{u}) ⊗ Δ[1] ⟶ (Λ[n + 1, k] : SSet.{u}) where
  app m := TypeCat.ofHom fun p ↦
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        (φ.comp ((stdSimplex.objEquiv p.1.1).toOrderHom.prod
          (stdSimplex.objEquiv p.2).toOrderHom))),
      mem_horn_of_eq_self_or_k p.1 _ fun a ↦ hφ _ _⟩
  naturality _ _ _ := by ext _; exact horn_ext_asOrderHom fun _ ↦ rfl

private def hornOrderHom (n : ℕ) (k : Fin (n + 2)) (f : Fin (n + 2) →o Fin (n + 2))
    (hf : ∀ a, min a k ≤ f a) : Fin (n + 2) × Fin 2 →o Fin (n + 2) where
  toFun z := if z.2 = 0 then min z.1 k else f z.1
  monotone' := by
    rintro ⟨a, e⟩ ⟨b, g⟩ ⟨hab, heg⟩; dsimp only; split_ifs with he hg hg
    · exact min_le_min_right k hab
    · exact le_trans (hf a) (f.monotone hab)
    · simp only [Fin.le_def, Fin.ext_iff, Fin.val_zero] at he hg heg; omega
    · exact f.monotone hab

private def hornHomotopyId (n : ℕ) (k : Fin (n + 2)) :
    Homotopy (hornMinMap.{u} n k) (𝟙 (Λ[n + 1, k] : SSet.{u})) where
  h := hornPrismMap (hornOrderHom n k OrderHom.id fun a ↦ min_le_left a k) fun a e ↦ by
    change (if e = 0 then min a k else a) = a ∨ (if e = 0 then min a k else a) = k
    split_ifs; exacts [min_choice a k, Or.inl rfl]
  h₀ := by ext _ _; exact horn_ext_asOrderHom fun _ ↦ rfl
  h₁ := by ext _ _; exact horn_ext_asOrderHom fun _ ↦ rfl
  rel := by ext _ p; exact False.elim p.1.2

private def hornHomotopyConst (n : ℕ) (k : Fin (n + 2)) :
    Homotopy (hornMinMap.{u} n k)
      (SSet.const (⟨stdSimplex.const (n + 1) k (op ⦋0⦌), mem_horn_vertex k⟩ :
        (Λ[n + 1, k] : SSet.{u}) _⦋0⦌)) where
  h := hornPrismMap (hornOrderHom n k (OrderHom.const _ k) fun a ↦ min_le_right a k) fun a e ↦ by
    change (if e = 0 then min a k else k) = a ∨ (if e = 0 then min a k else k) = k
    split_ifs; exacts [min_choice a k, Or.inr rfl]
  h₀ := by ext _ _; exact horn_ext_asOrderHom fun _ ↦ rfl
  h₁ := by ext _ _; exact horn_ext_asOrderHom fun _ ↦ rfl
  rel := by ext _ p; exact False.elim p.1.2

/-- The geometric realization `|Λ[n + 1, k]|` of every horn is contractible. -/
instance instContractibleSpaceToTopHorn (n : ℕ) (k : Fin (n + 2)) :
    ContractibleSpace |(Λ[n + 1, k] : SSet.{u})| := by
  let v₀ : (Λ[n + 1, k] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.const (n + 1) k (op ⦋0⦌), mem_horn_vertex k⟩
  have h1 : (ContinuousMap.id |(Λ[n + 1, k] : SSet.{u})|).Homotopic
      (toTop.map (hornMinMap.{u} n k)).hom :=
    ⟨(hornHomotopyId.{u} n k).toTop.symm.cast (by simp) rfl⟩
  have h2 : (toTop.map (hornMinMap.{u} n k)).hom.Homotopic
      (toTop.map (SSet.const v₀ : (Λ[n + 1, k] : SSet.{u}) ⟶ _)).hom :=
    ⟨(hornHomotopyConst.{u} n k).toTop⟩
  have hconst : (toTop.map (SSet.const v₀ : (Λ[n + 1, k] : SSet.{u}) ⟶ _)).hom =
      ContinuousMap.const _ (toTopObjMk v₀ default) := by
    have hfac : (SSet.const v₀ : (Λ[n + 1, k] : SSet.{u}) ⟶ _) =
        stdSimplex.isTerminalObj₀.from _ ≫ SSet.const v₀ := by ext _ _; rfl
    ext z; rw [ContinuousMap.const_apply]
    change toTop.{u}.map (SSet.const v₀ : (Λ[n + 1, k] : SSet.{u}) ⟶ _) z = toTopObjMk v₀ default
    rw [hfac, Functor.map_comp, ConcreteCategory.comp_apply,
      Subsingleton.elim (toTop.{u}.map (stdSimplex.isTerminalObj₀.from _) z)
        (toTopObjMk (X := Δ[0]) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) default),
      toTop_map_toTopObjMk]; rfl
  exact (contractible_iff_id_nullhomotopic _).2 ⟨toTopObjMk v₀ default, hconst ▸ h1.trans h2⟩

private lemma homotopic_of_contractible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] (f g : C(X, Y)) : f.Homotopic g := by
  obtain ⟨y₀, hy⟩ := id_nullhomotopic Y
  exact (show f.Homotopic (ContinuousMap.const X y₀) by
      simpa [ContinuousMap.id_comp] using hy.comp (ContinuousMap.Homotopic.refl f)).trans
    (show g.Homotopic (ContinuousMap.const X y₀) by
      simpa [ContinuousMap.id_comp] using hy.comp (ContinuousMap.Homotopic.refl g)).symm

private def IsStrongDeformationRetract {A B : TopCat.{u}} (g : A ⟶ B) : Prop :=
  ∃ r : B ⟶ A, g ≫ r = 𝟙 A ∧ (ContinuousMap.id B).HomotopicRel (r ≫ g).hom (Set.range g)

private lemma isStrongDeformationRetract_toTop_horn_ι (n : ℕ) (k : Fin (n + 2)) :
    IsStrongDeformationRetract (toTop.{u}.map Λ[n + 1, k].ι) := by
  let g := toTop.{u}.map Λ[n + 1, k].ι
  let e : |(Λ[n + 1, k] : SSet.{u})| ≃ₜ Set.range g :=
    (isClosedEmbedding_toTop_subcomplex_ι Λ[n + 1, k]).isEmbedding.toHomeomorph
  have : ContractibleSpace (Set.range g) := e.symm.contractibleSpace
  obtain ⟨h⟩ := ContractibleSpace.hequiv |(Λ[n + 1, k] : SSet.{u})| |(Δ[n + 1] : SSet.{u})|
  have hhep := hasHomotopyExtensionProperty_range_toTop_subcomplex_ι Λ[n + 1, k]
  obtain ⟨r', hr', hrel⟩ := hhep.exists_strong_deformation_retraction
    ((⟨e, e.continuous⟩ : C(_, _)).comp h.invFun)
    (homotopic_of_contractible _ _) (homotopic_of_contractible _ _)
  let r : |(Δ[n + 1] : SSet.{u})| ⟶ |(Λ[n + 1, k] : SSet.{u})| :=
    TopCat.ofHom ((⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp r')
  refine ⟨r, ?_, ?_⟩
  · ext x; have hrx : r' (g x) = e x := hr' (e x)
    change e.symm (r' (g x)) = x; rw [hrx, e.symm_apply_apply]
  · rwa [show (r ≫ g).hom = (ContinuousMap.subtypeVal (Set.range g)).comp r' by
      ext y; exact congrArg Subtype.val (e.apply_symm_apply (r' y))]

private lemma isStrongDeformationRetract_toTop_of_J {X Y : SSet.{u}} {g : X ⟶ Y}
    (hg : modelCategoryQuillen.J g) : IsStrongDeformationRetract (toTop.map g) := by
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
  obtain ⟨n, ⟨k⟩⟩ := hg; exact isStrongDeformationRetract_toTop_horn_ι n k

private lemma isStrongDeformationRetract_of_coproduct_J {A B : SSet.{u}} {m : A ⟶ B}
    (hm : (MorphismProperty.coproducts.{u} modelCategoryQuillen.J.{u}) m) :
    IsStrongDeformationRetract (toTop.map m) := by
  rw [MorphismProperty.coproducts_iff] at hm
  obtain ⟨ι, F₁, F₂, c₁, c₂, hc₁, hc₂, φ, hφ⟩ := hm
  choose r hr hH using fun j ↦ isStrongDeformationRetract_toTop_of_J (hφ j)
  let H (j : Discrete ι) := (hH j).some
  let tc₁ := toTop.mapCocone c₁; let tc₂ := toTop.mapCocone c₂
  let htc₁ : IsColimit tc₁ := isColimitOfPreserves toTop hc₁
  let htc₂ : IsColimit tc₂ := isColimitOfPreserves toTop hc₂
  let R : |c₂.pt| ⟶ |c₁.pt| := htc₂.desc
    { pt := |c₁.pt|
      ι := { app := fun j ↦ r j ≫ tc₁.ι.app j
             naturality := fun ⟨i⟩ ⟨j⟩ u ↦ by
               obtain rfl : i = j := Discrete.eq_of_hom u
               obtain rfl : u = 𝟙 _ := Subsingleton.elim _ _; simp } }
  have h1 (j : Discrete ι) :
      tc₁.ι.app j ≫ toTop.map (hc₁.map c₂ φ) = toTop.map (φ.app j) ≫ tc₂.ι.app j := by
    change toTop.map (c₁.ι.app j) ≫ _ = _ ≫ toTop.map (c₂.ι.app j)
    rw [← Functor.map_comp, ← Functor.map_comp, hc₁.ι_map]
  have hmR : toTop.map (hc₁.map c₂ φ) ≫ R = 𝟙 |c₁.pt| := htc₁.hom_ext fun j ↦ by
    rw [← Category.assoc, h1 j, Category.assoc, htc₂.fac _ j, ← Category.assoc, hr j,
      Category.id_comp (X := |F₁.obj j|), Category.comp_id (Y := |c₁.pt|)]
  have hR_app (j : Discrete ι) :
      (R ≫ toTop.map (hc₁.map c₂ φ)).hom.comp (tc₂.ι.app j).hom =
        (tc₂.ι.app j).hom.comp (r j ≫ toTop.map (φ.app j)).hom := by
    rw [← TopCat.hom_comp, ← TopCat.hom_comp, ← Category.assoc, htc₂.fac _ j, Category.assoc,
      h1 j, ← Category.assoc]
  let Htot : (ContinuousMap.id |c₂.pt|).Homotopy (R ≫ toTop.map (hc₁.map c₂ φ)).hom :=
    htc₂.homotopyDesc
      (fun j ↦ ((ContinuousMap.Homotopy.refl (tc₂.ι.app j).hom).comp (H j).toHomotopy).cast
        rfl (hR_app j).symm)
      (fun ⟨i⟩ ⟨j⟩ u _ _ ↦ by
        obtain rfl : i = j := Discrete.eq_of_hom u
        obtain rfl : u = 𝟙 _ := Subsingleton.elim _ _; simp)
  refine ⟨R, hmR, ⟨{ toHomotopy := Htot, prop' := fun t _ ⟨x, hx⟩ ↦ ?_ }⟩⟩
  subst hx
  obtain ⟨j, a, rfl⟩ := Concrete.isColimit_exists_rep _ htc₁ x
  have ha : toTop.map (hc₁.map c₂ φ) (tc₁.ι.app j a) = tc₂.ι.app j (toTop.map (φ.app j) a) :=
    ConcreteCategory.congr_hom (h1 j) a
  change Htot (t, toTop.map (hc₁.map c₂ φ) (tc₁.ι.app j a)) =
    toTop.map (hc₁.map c₂ φ) (tc₁.ι.app j a)
  rw [ha, htc₂.homotopyDesc_apply_ι]
  have hfix : (H j).toHomotopy (t, toTop.map (φ.app j) a) = toTop.map (φ.app j) a :=
    (H j).eq_fst t (Set.mem_range_self a)
  change tc₂.ι.app j ((H j).toHomotopy (t, toTop.map (φ.app j) a)) = _
  rw [hfix]

private lemma isStrongDeformationRetract_of_pushout {U V Z P : TopCat.{u}}
    {m : U ⟶ V} {a : U ⟶ Z} {j : V ⟶ P} {k : Z ⟶ P}
    (h : IsPushout m a j k) (hm : IsStrongDeformationRetract m) :
    IsStrongDeformationRetract k := by
  obtain ⟨r, hmr, ⟨H⟩⟩ := hm
  let R : P ⟶ Z := h.desc (r ≫ a) (𝟙 Z) (by rw [← Category.assoc, hmr, Category.id_comp,
    Category.comp_id])
  have hkR : k ≫ R = 𝟙 Z := h.inr_desc _ _ _
  have hjR : j ≫ R = r ≫ a := h.inl_desc _ _ _
  refine ⟨R, hkR, h.homotopicRel_of_homotopicRel_comp_inl (fun z ↦ ?_) ?_⟩
  · exact (ConcreteCategory.congr_hom (show k ≫ R ≫ k = k by
      rw [← Category.assoc, hkR, Category.id_comp]) z).symm
  · have hV : (R ≫ k).hom.comp j.hom = j.hom.comp (r ≫ m).hom := by
      rw [← TopCat.hom_comp, ← TopCat.hom_comp, ← Category.assoc, hjR, Category.assoc,
        ← h.w, ← Category.assoc]
    refine ⟨{ toHomotopy := ((ContinuousMap.Homotopy.refl j.hom).comp H.toHomotopy).cast
                rfl hV.symm
              prop' := fun t v hv ↦ by
                have hfix : H.toHomotopy (t, v) = v := H.eq_fst t hv
                change j (H.toHomotopy (t, v)) = j v; rw [hfix] }⟩

private lemma isStrongDeformationRetract_toTop_of_pushouts_coproducts_J
    {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : (MorphismProperty.coproducts.{u} modelCategoryQuillen.J.{u}).pushouts f) :
    IsStrongDeformationRetract (toTop.map f) := by
  obtain ⟨_, _, m, a, j, hm, hpo⟩ := hf
  exact isStrongDeformationRetract_of_pushout (hpo.flip.map toTop)
    (isStrongDeformationRetract_of_coproduct_J hm)

private lemma homotopyEquiv_of_isStrongDeformationRetract {A B : TopCat.{u}} {g : A ⟶ B}
    (hg : IsStrongDeformationRetract g) : ∃ e : A ≃ₕ B, e.toFun = g.hom := by
  obtain ⟨r, hgr, hrel⟩ := hg
  exact ⟨⟨g.hom, r.hom, by rw [← TopCat.hom_comp, hgr, TopCat.hom_id], hrel.homotopic.symm⟩, rfl⟩

private lemma isWeakHomotopyEquivalence_toTop_map_of_transfinite_J
    {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : MorphismProperty.transfiniteCompositionsOfShape
      (MorphismProperty.coproducts.{u} modelCategoryQuillen.J.{u}).pushouts ℕ f) :
    (toTop.map f).hom.IsWeakHomotopyEquivalence := by
  obtain ⟨c⟩ := hf
  have hmono_step (n : ℕ) : Mono (c.F.map (homOfLE n.le_succ)) := by
    have hle : (MorphismProperty.coproducts.{u} modelCategoryQuillen.J.{u}).pushouts ≤
        MorphismProperty.monomorphisms SSet.{u} := by
      rw [MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]
      exact modelCategoryQuillen.J_le_monomorphisms
    exact hle _ (c.map_mem n (not_isMax n))
  let Ftop : ℕ ⥤ TopCat.{u} := c.F ⋙ toTop.{u}
  let Ctop : ℕ ⥤ TopCat.{u} := (Functor.const ℕ).obj |c.F.obj 0|
  let α : Ctop ⟶ Ftop :=
    { app := fun n ↦ toTop.map (c.F.map (homOfLE (Nat.zero_le n)))
      naturality := fun i j u ↦ by
        change 𝟙 _ ≫ toTop.map (c.F.map _) = toTop.map (c.F.map _) ≫ toTop.map (c.F.map u)
        rw [Category.id_comp, ← Functor.map_comp, ← Functor.map_comp]; congr 2 }
  have hα_heq (n : ℕ) : ∃ e : Ctop.obj n ≃ₕ Ftop.obj n, e.toFun = (α.app n).hom := by
    induction n with
    | zero =>
      refine ⟨ContinuousMap.HomotopyEquiv.refl _, ?_⟩
      change ContinuousMap.id _ = (toTop.map (c.F.map (𝟙 0))).hom
      rw [c.F.map_id, toTop.map_id, TopCat.hom_id]
    | succ n ih =>
      obtain ⟨e₁, he₁⟩ := ih
      obtain ⟨e₂, he₂⟩ := homotopyEquiv_of_isStrongDeformationRetract
        (isStrongDeformationRetract_toTop_of_pushouts_coproducts_J (c.map_mem n (not_isMax n)))
      refine ⟨e₁.trans e₂, ?_⟩
      change e₂.toFun.comp e₁.toFun = (toTop.map (c.F.map (homOfLE (Nat.zero_le (n + 1))))).hom
      rw [he₁, he₂, ← TopCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp]; congr 3
  let cConst : Cocone Ctop :=
    { pt := |c.F.obj 0|
      ι := { app := fun _ ↦ 𝟙 |c.F.obj 0|, naturality := fun _ _ _ ↦ by simp [Ctop] } }
  let hcConst : IsColimit cConst :=
    { desc := fun s ↦ s.ι.app 0
      fac := fun s j ↦ by simpa [cConst, Ctop] using (s.w (homOfLE (Nat.zero_le j))).symm
      uniq := fun s m hm ↦ by
        have h0 : 𝟙 |c.F.obj 0| ≫ m = s.ι.app 0 := hm 0; rwa [Category.id_comp] at h0 }
  let cF : Cocone Ftop := toTop.mapCocone (Cocone.mk Y c.incl)
  let hcF : IsColimit cF := isColimitOfPreserves toTop c.isColimit
  have hC_emb (n : ℕ) : IsEmbedding (Ctop.map (homOfLE n.le_succ)) := IsEmbedding.id
  have hC_hep (n : ℕ) :
      TauCeti.HasHomotopyExtensionProperty (Set.range (Ctop.map (homOfLE n.le_succ))) := by
    rw [show Set.range (Ctop.map (homOfLE n.le_succ)) = Set.univ from Set.range_id]
    exact isClopen_univ.hasHomotopyExtensionProperty
  have hF_emb (n : ℕ) : IsEmbedding (Ftop.map (homOfLE n.le_succ)) :=
    (isClosedEmbedding_toTop_map_of_mono (c.F.map (homOfLE n.le_succ))).isEmbedding
  have hF_hep (n : ℕ) :
      TauCeti.HasHomotopyExtensionProperty (Set.range (Ftop.map (homOfLE n.le_succ))) :=
    hasHomotopyExtensionProperty_range_toTop_map_of_mono (c.F.map (homOfLE n.le_succ))
  let eCol : cConst.pt ≃ₕ cF.pt :=
    TauCeti.cofibrationTowerHomotopyEquiv hC_emb hC_hep hF_emb hF_hep α hα_heq hcConst hcF
  let eBot : |X| ≃ₕ cConst.pt :=
    (TopCat.homeoOfIso (toTop.mapIso c.isoBot.symm)).toHomotopyEquiv
  have htot : (eBot.trans eCol).toFun = (toTop.map f).hom := by
    change eCol.toFun.comp eBot.toFun = (toTop.map f).hom
    rw [TauCeti.cofibrationTowerHomotopyEquiv_toFun]
    have h0 : hcConst.map cF α = toTop.map (c.incl.app 0) := by
      have h := hcConst.ι_map cF α 0
      change 𝟙 |c.F.obj 0| ≫ hcConst.map cF α =
        toTop.map (c.F.map (homOfLE (Nat.zero_le 0))) ≫ toTop.map (c.incl.app 0) at h
      rw [Category.id_comp, show homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) from Subsingleton.elim _ _,
        c.F.map_id, toTop.map_id, Category.id_comp] at h
      exact h
    rw [h0]; change (toTop.map (c.incl.app ⊥)).hom.comp (toTop.map c.isoBot.inv).hom = _
    rw [← TopCat.hom_comp, ← Functor.map_comp, c.fac]
  exact htot ▸ (eBot.trans eCol).isWeakHomotopyEquivalence

/-- Every anodyne extension `i : X ⟶ Y` of simplicial sets realizes to a topological weak
homotopy equivalence `|i| : |X| → |Y|`. -/
theorem isWeakHomotopyEquivalence_toTop_map_of_anodyneExtensions {X Y : SSet.{u}} {i : X ⟶ Y}
    (hi : anodyneExtensions i) : (toTop.map i).hom.IsWeakHomotopyEquivalence := by
  rw [anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at hi
  obtain ⟨_, _, f, hr, hf⟩ := hi
  refine (isWeakHomotopyEquivalence_toTop_map_of_transfinite_J hf).of_retract
    (toTop.map hr.i.left).hom (toTop.map hr.r.left).hom
    (toTop.map hr.i.right).hom (toTop.map hr.r.right).hom ?_ ?_ ?_ ?_
  · rw [← TopCat.hom_comp, ← Functor.map_comp, show hr.i.left ≫ hr.r.left = 𝟙 X from
      congrArg CommaMorphism.left hr.retract, toTop.map_id X]; rfl
  · rw [← TopCat.hom_comp, ← Functor.map_comp, show hr.i.right ≫ hr.r.right = 𝟙 Y from
      congrArg CommaMorphism.right hr.retract, toTop.map_id Y]; rfl
  · rw [← TopCat.hom_comp, ← TopCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp,
      show hr.i.left ≫ f = i ≫ hr.i.right from hr.i.w]
  · rw [← TopCat.hom_comp, ← TopCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp,
      show hr.r.left ≫ i = f ≫ hr.r.right from hr.r.w]

/-- Every weak homotopy equivalence `f : X ⟶ Y` of simplicial sets realizes to a topological weak
homotopy equivalence `|f| : |X| → |Y|`. -/
theorem isWeakHomotopyEquivalence_toTop_map {X Y : SSet.{u}} (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] : (toTop.map f).hom.IsWeakHomotopyEquivalence := by
  let FX := MorphismProperty.factorizationData anodyneExtensions (fibrations SSet.{u})
    (terminal.from X)
  let FY := MorphismProperty.factorizationData anodyneExtensions (fibrations SSet.{u})
    (terminal.from Y)
  have _ : KanComplex FX.Z := by
    rw [KanComplex, isFibrant_iff, HomotopicalAlgebra.fibration_iff]
    exact Subsingleton.elim FX.p (terminal.from FX.Z) ▸ FX.hp
  have _ : KanComplex FY.Z := by
    rw [KanComplex, isFibrant_iff, HomotopicalAlgebra.fibration_iff]
    exact Subsingleton.elim FY.p (terminal.from FY.Z) ▸ FY.hp
  have hsq : CommSq (f ≫ FY.i) FX.i FY.p (terminal.from FX.Z) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have _ : HasLiftingProperty FX.i FY.p := FX.hi FY.p FY.hp
  let f' : FX.Z ⟶ FY.Z := hsq.lift
  have _ : IsWeakHomotopyEquivalence FX.i := anodyneExtensions.isWeakHomotopyEquivalence FX.hi
  have _ : IsWeakHomotopyEquivalence FY.i := anodyneExtensions.isWeakHomotopyEquivalence FY.hi
  have _ : IsWeakHomotopyEquivalence (FX.i ≫ f') :=
    hsq.fac_left.symm ▸ IsWeakHomotopyEquivalence.comp f FY.i
  have _ : IsWeakHomotopyEquivalence f' := IsWeakHomotopyEquivalence.of_precomp FX.i f'
  have hf'_top : (toTop.map f').hom.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_toTop_map_of_kanComplex f'
  have htop_comm : (toTop.map FY.i).hom.comp (toTop.map f).hom =
      (toTop.map f').hom.comp (toTop.map FX.i).hom := by
    rw [← TopCat.hom_comp, ← TopCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp,
      hsq.fac_left]
  exact (isWeakHomotopyEquivalence_toTop_map_of_anodyneExtensions FY.hi).of_postcomp
    (htop_comm.symm ▸ hf'_top.comp (isWeakHomotopyEquivalence_toTop_map_of_anodyneExtensions FX.hi))

/-- **Whitehead's Theorem for Geometric Realizations**: if `f : X ⟶ Y` is a morphism of simplicial
sets whose geometric realization `|f|` is a weak homotopy equivalence, then `|f|` is the forward
map of a homotopy equivalence `|X| ≃ₕ |Y|`. -/
noncomputable def homotopyEquivOfToTopIsWeakHomotopyEquivalence {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : (toTop.map f).hom.IsWeakHomotopyEquivalence) : |X| ≃ₕ |Y| :=
  hf.homotopyEquiv

@[simp]
lemma homotopyEquivOfToTopIsWeakHomotopyEquivalence_toFun {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : (toTop.map f).hom.IsWeakHomotopyEquivalence) :
    (homotopyEquivOfToTopIsWeakHomotopyEquivalence f hf).toFun = (toTop.map f).hom :=
  hf.homotopyEquiv_toFun

lemma homotopyEquivOfToTopIsWeakHomotopyEquivalence_apply {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : (toTop.map f).hom.IsWeakHomotopyEquivalence) (x : |X|) :
    homotopyEquivOfToTopIsWeakHomotopyEquivalence f hf x = toTop.map f x :=
  DFunLike.congr_fun hf.homotopyEquiv_toFun x

/-- Every weak homotopy equivalence `f : X ⟶ Y` of simplicial sets realizes to a homotopy
equivalence `|X| ≃ₕ |Y|` with forward map `|f|`. -/
noncomputable def homotopyEquivOfIsWeakHomotopyEquivalence {X Y : SSet.{u}} (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] : |X| ≃ₕ |Y| :=
  homotopyEquivOfToTopIsWeakHomotopyEquivalence f (isWeakHomotopyEquivalence_toTop_map f)

@[simp]
lemma homotopyEquivOfIsWeakHomotopyEquivalence_toFun {X Y : SSet.{u}} (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] :
    (homotopyEquivOfIsWeakHomotopyEquivalence f).toFun = (toTop.map f).hom :=
  (isWeakHomotopyEquivalence_toTop_map f).homotopyEquiv_toFun

lemma homotopyEquivOfIsWeakHomotopyEquivalence_apply {X Y : SSet.{u}} (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] (x : |X|) :
    homotopyEquivOfIsWeakHomotopyEquivalence f x = toTop.map f x :=
  DFunLike.congr_fun (isWeakHomotopyEquivalence_toTop_map f).homotopyEquiv_toFun x

end HomotopyEquivalences

/-! ### 4. Opposite Realization and Nerve Opposite Homeomorphisms -/

section OppositeRealization

private def toSimplicialTopOpIso (X : SSet.{u}) :
    toSimplicialTop.{u}.obj X.op ≅
      _root_.SimplicialObject.opFunctor.obj (toSimplicialTop.{u}.obj X) :=
  NatIso.ofComponents (fun _ ↦ TopCat.isoOfHomeo (Homeomorph.refl _)) (fun _ ↦ by ext _; rfl)

/-- Canonical isomorphism `|X.op| ≅ |X|` in `TopCat.{u}` reversing barycentric coordinates on
every simplex, constructed from `SSet.geometricRealizationIso` and
`CategoryTheory.SimplicialObject.geometricRealization.opIso`. -/
noncomputable def toTopOpIso (X : SSet.{u}) : |X.op| ≅ |X| :=
  (geometricRealizationIso X.op).symm ≪≫
    SimplicialObject.geometricRealizationFunctor.mapIso (toSimplicialTopOpIso X) ≪≫
    SimplicialObject.geometricRealization.opIso (toSimplicialTop.obj X) ≪≫
    geometricRealizationIso X

/-- Action of `(toTopOpIso X).hom` on `toTopObjMk`: it reverses the barycentric coordinates. -/
@[simp]
theorem toTopOpIso_hom_toTopObjMk (X : SSet.{u}) {n : ℕ} (x : X.op _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopOpIso X).hom (toTopObjMk x w) =
      toTopObjMk (X.opObjEquiv x) (StdSimplex.map Fin.revPerm w) := by
  let t : SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
    TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋n⦌) w
  change (geometricRealizationIso X).hom
    ((SimplicialObject.geometricRealization.opIso (toSimplicialTop.obj X)).hom
      ((SimplicialObject.geometricRealization.map (toSimplicialTopOpIso X).hom)
        ((geometricRealizationIso X.op).inv (toTopObjMk x w)))) = _
  rw [geometricRealizationIso_inv_toTopObjMk X.op x w,
    SimplicialObject.geometricRealization.map_ι (toSimplicialTopOpIso X).hom ⦋n⦌ x t,
    SimplicialObject.geometricRealization.opIso_hom_ι (toSimplicialTop.obj X) ⦋n⦌
      ((toSimplicialTopOpIso X).hom.app (op ⦋n⦌) x) t]
  exact geometricRealizationIso_hom_ι X n (X.opObjEquiv x) _

/-- Action of `(toTopOpIso X).inv` on `toTopObjMk`: it reverses the barycentric coordinates. -/
@[simp]
theorem toTopOpIso_inv_toTopObjMk (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopOpIso X).inv (toTopObjMk x w) =
      toTopObjMk (X.opObjEquiv.symm x) (StdSimplex.map Fin.revPerm w) := by
  let t : SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
    TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋n⦌) w
  change (geometricRealizationIso X.op).hom
    ((SimplicialObject.geometricRealization.map (toSimplicialTopOpIso X).inv)
      ((SimplicialObject.geometricRealization.opIso (toSimplicialTop.obj X)).inv
        ((geometricRealizationIso X).inv (toTopObjMk x w)))) = _
  rw [geometricRealizationIso_inv_toTopObjMk X x w,
    SimplicialObject.geometricRealization.opIso_inv_ι (toSimplicialTop.obj X) ⦋n⦌ x t,
    SimplicialObject.geometricRealization.map_ι (toSimplicialTopOpIso X).inv ⦋n⦌
      ((_root_.SimplicialObject.opObjIso (X := toSimplicialTop.obj X) (n := op ⦋n⦌)).inv x) _]
  exact geometricRealizationIso_hom_ι X.op n (X.opObjEquiv.symm x) _

/-- Naturality of `toTopOpIso` with respect to simplicial maps `f : X ⟶ Y`. -/
@[reassoc]
theorem toTopOpIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    toTop.map (opFunctor.map f) ≫ (toTopOpIso Y).hom = (toTopOpIso X).hom ≫ toTop.map f :=
  toTop_hom_ext fun _ _ _ ↦ by
    simp only [ConcreteCategory.comp_apply, toTop_map_toTopObjMk, toTopOpIso_hom_toTopObjMk]; rfl

/-- Natural isomorphism `SSet.opFunctor ⋙ SSet.toTop ≅ SSet.toTop`. -/
@[expose]
noncomputable def opFunctorCompToTopIso : opFunctor.{u} ⋙ toTop.{u} ≅ toTop.{u} :=
  NatIso.ofComponents toTopOpIso fun f ↦ toTopOpIso_naturality f

@[simp]
lemma opFunctorCompToTopIso_hom_app (X : SSet.{u}) :
    opFunctorCompToTopIso.hom.app X = (toTopOpIso X).hom := rfl

@[simp]
lemma opFunctorCompToTopIso_inv_app (X : SSet.{u}) :
    opFunctorCompToTopIso.inv.app X = (toTopOpIso X).inv := rfl

/-- Canonical homeomorphism `|X.op| ≃ₜ |X|` reversing barycentric coordinates on every simplex. -/
@[expose]
noncomputable def toTopOpHomeomorph (X : SSet.{u}) : |X.op| ≃ₜ |X| :=
  TopCat.homeoOfIso (toTopOpIso X)

/-- Unfolding lemma for `toTopOpHomeomorph`. -/
lemma toTopOpHomeomorph_def (X : SSet.{u}) :
    toTopOpHomeomorph X = TopCat.homeoOfIso (toTopOpIso X) := rfl

@[simp]
theorem toTopOpHomeomorph_toTopObjMk (X : SSet.{u}) {n : ℕ} (x : X.op _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopOpHomeomorph X (toTopObjMk x w) =
      toTopObjMk (X.opObjEquiv x) (StdSimplex.map Fin.revPerm w) :=
  toTopOpIso_hom_toTopObjMk X x w

@[simp]
theorem toTopOpHomeomorph_symm_toTopObjMk (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopOpHomeomorph X).symm (toTopObjMk x w) =
      toTopObjMk (X.opObjEquiv.symm x) (StdSimplex.map Fin.revPerm w) :=
  toTopOpIso_inv_toTopObjMk X x w

/-- Naturality of `toTopOpHomeomorph` with respect to simplicial maps `f : X ⟶ Y`. -/
theorem toTopOpHomeomorph_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (z : |X.op|) :
    toTopOpHomeomorph Y (toTop.map (opFunctor.map f) z) = toTop.map f (toTopOpHomeomorph X z) :=
  ConcreteCategory.congr_hom (toTopOpIso_naturality f) z

end OppositeRealization

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

/-- Positive witness: `Δ[1]` has nontrivial vertices, is finite, and its geometric realization
has `TauCeti.FiniteCWType`. -/
theorem exists_nontrivial_finite_cwType :
    ∃ X : SSet.{u}, Nontrivial (X _⦋0⦌) ∧ X.Finite ∧ TauCeti.FiniteCWType |X| :=
  ⟨Δ[1], ⟨⟨stdSimplex.const 1 0 _, stdSimplex.const 1 1 _, fun h ↦ by
    have := congrArg (fun s ↦ s (0 : Fin 1)) h; simp at this⟩⟩, inferInstance, inferInstance⟩

/-- Negative finiteness witness: the discrete simplicial set on `ULift ℕ` has nontrivial vertices
and `TauCeti.CWType`, yet is not finite. -/
theorem exists_nontrivial_not_finite_cwType :
    ∃ X : SSet.{u}, Nontrivial (X _⦋0⦌) ∧ ¬ X.Finite ∧ TauCeti.CWType |X| := by
  let X : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} ℕ)
  refine ⟨X, ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ Nat.zero_ne_one (congrArg ULift.down h)⟩⟩,
    fun hfin ↦ ?_, inferInstance⟩
  have : _root_.Finite ℕ := _root_.Finite.of_equiv (ULift.{u} ℕ) Equiv.ulift
    (h := _root_.Finite.of_equiv X.N (constNEquiv (ULift.{u} ℕ)) (h := hfin.finite))
  exact not_finite ℕ

end Witnesses

end SSet

namespace CategoryTheory.nerve

private lemma opIso_naturality {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) :
    nerveMap F.op ≫ (opIso D).hom = (opIso C).hom ≫ SSet.opFunctor.map (nerveMap F) := by
  ext ⟨⟨n⟩⟩ G
  apply (nerve D).opObjEquiv.injective
  let G' : (nerve Dᵒᵖ) _⦋n⦌ := (nerveMap F.op).app (op ⦋n⦌) G
  let H₀ : (nerve C) _⦋n⦌ := (nerve C).opObjEquiv ((opIso C).hom.app (op ⦋n⦌) G)
  let L₀ : ComposableArrows D n := (nerve D).opObjEquiv ((opIso D).hom.app (op ⦋n⦌) G')
  let R₀ : ComposableArrows D n := (nerveMap F).app (op ⦋n⦌) H₀
  change L₀ = (nerve D).opObjEquiv ((SSet.opFunctor.map (nerveMap F)).app (op ⦋n⦌)
    ((opIso C).hom.app (op ⦋n⦌) G))
  rw [SSet.opFunctor_map, Equiv.apply_symm_apply]
  refine ComposableArrows.ext (fun i ↦ by
    dsimp only [L₀]; rw [opIso_hom_app_obj]
    change unop (F.op.obj (G.obj i.rev)) = F.obj (H₀.obj i); rw [opIso_hom_app_obj]; rfl)
    fun i hi ↦ ?_
  have hL {a b : Fin (n + 1)} (hab : a ≤ b) :
      L₀.map (homOfLE hab) = eqToHom (opIso_hom_app_obj D G' a) ≫
        F.map (G.map (homOfLE (Fin.rev_le_rev.2 hab))).unop ≫
        eqToHom (opIso_hom_app_obj D G' b).symm := opIso_hom_app_map D G' hab
  have hR {a b : Fin (n + 1)} (hab : a ≤ b) :
      R₀.map (homOfLE hab) = eqToHom (congrArg F.obj (opIso_hom_app_obj C G a)) ≫
        F.map (G.map (homOfLE (Fin.rev_le_rev.2 hab))).unop ≫
        eqToHom (congrArg F.obj (opIso_hom_app_obj C G b).symm) := by
    change F.map (H₀.map (homOfLE hab)) = _
    dsimp only [H₀]; rw [opIso_hom_app_map C G, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
  dsimp only [ComposableArrows.map']; rw [hL, hR]
  have hcancel {X₁ X₂ X₃ Y₁ Y₂ Y₃ : D} (f : X₂ ⟶ Y₂) (p₁ : X₁ = X₂) (p₂ : Y₂ = Y₁)
      (q₁ : X₁ = X₃) (q₂ : X₃ = X₂) (q₃ : Y₂ = Y₃) (q₄ : Y₃ = Y₁) :
      eqToHom p₁ ≫ f ≫ eqToHom p₂ =
        eqToHom q₁ ≫ (eqToHom q₂ ≫ f ≫ eqToHom q₃) ≫ eqToHom q₄ := by
    subst p₁ p₂ q₁ q₃; simp
  exact hcancel _ _ _ _ _ _ _

/-- Canonical isomorphism `|nerve Cᵒᵖ| ≅ |nerve C|` in `TopCat.{u}` identifying the geometric
realization of the nerve of `Cᵒᵖ` with that of `C`. -/
@[expose]
noncomputable def toTopOpIso (C : Type u) [SmallCategory C] :
    |(nerve Cᵒᵖ : SSet.{u})| ≅ |(nerve C : SSet.{u})| :=
  SSet.toTop.mapIso (opIso C) ≪≫ SSet.toTopOpIso (nerve C)

/-- Naturality of `CategoryTheory.nerve.toTopOpIso` with respect to functors `F : C ⥤ D`. -/
@[reassoc]
theorem toTopOpIso_naturality {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) :
    SSet.toTop.map (nerveMap F.op) ≫ (toTopOpIso D).hom =
      (toTopOpIso C).hom ≫ SSet.toTop.map (nerveMap F) := by
  dsimp only [toTopOpIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, opIso_naturality, Functor.map_comp_assoc,
    SSet.toTopOpIso_naturality, Category.assoc]

/-- Canonical homeomorphism `|nerve Cᵒᵖ| ≃ₜ |nerve C|` identifying the geometric realization of
the nerve of the opposite category with that of `C`. -/
@[expose]
noncomputable def toTopOpHomeomorph (C : Type u) [SmallCategory C] :
    |(nerve Cᵒᵖ : SSet.{u})| ≃ₜ |(nerve C : SSet.{u})| :=
  TopCat.homeoOfIso (toTopOpIso C)

/-- Unfolding lemma for `CategoryTheory.nerve.toTopOpHomeomorph`. -/
lemma toTopOpHomeomorph_def (C : Type u) [SmallCategory C] :
    toTopOpHomeomorph C = TopCat.homeoOfIso (toTopOpIso C) := rfl

@[simp]
theorem toTopOpHomeomorph_toTopObjMk (C : Type u) [SmallCategory C] {n : ℕ}
    (G : (nerve Cᵒᵖ : SSet.{u}) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopOpHomeomorph C (SSet.toTopObjMk G w) =
      SSet.toTopObjMk ((nerve C).opObjEquiv ((opIso C).hom.app (op ⦋n⦌) G))
        (StdSimplex.map Fin.revPerm w) := by
  change (SSet.toTopOpIso (nerve C)).hom (SSet.toTop.map (opIso C).hom (SSet.toTopObjMk G w)) = _
  rw [SSet.toTop_map_toTopObjMk, SSet.toTopOpIso_hom_toTopObjMk]

@[simp]
theorem toTopOpHomeomorph_symm_toTopObjMk (C : Type u) [SmallCategory C] {n : ℕ}
    (F : (nerve C : SSet.{u}) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopOpHomeomorph C).symm (SSet.toTopObjMk F w) =
      SSet.toTopObjMk ((opIso C).inv.app (op ⦋n⦌) ((nerve C).opObjEquiv.symm F))
        (StdSimplex.map Fin.revPerm w) := by
  change SSet.toTop.map (opIso C).inv ((SSet.toTopOpIso (nerve C)).inv (SSet.toTopObjMk F w)) = _
  rw [SSet.toTopOpIso_inv_toTopObjMk, SSet.toTop_map_toTopObjMk]

/-- Naturality of `CategoryTheory.nerve.toTopOpHomeomorph` with respect to functors `F : C ⥤ D`. -/
theorem toTopOpHomeomorph_naturality {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (z : |(nerve Cᵒᵖ : SSet.{u})|) :
    toTopOpHomeomorph D (SSet.toTop.map (nerveMap F.op) z) =
      SSet.toTop.map (nerveMap F) (toTopOpHomeomorph C z) :=
  ConcreteCategory.congr_hom (toTopOpIso_naturality F) z

end CategoryTheory.nerve
