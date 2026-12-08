/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.Digital.Continuity
public import PaperLib.Topology.Digital.GridAdjacency
public import PaperLib.Topology.Digital.CycleWinding
public import PaperLib.Topology.Digital.LocalIsomorphism
public import Mathlib.CategoryTheory.Iso

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# The Digital Topological Category and Lattice Cycle Realizations

This module formalizes the digital topological category $\mathrm{DTC}$ of lattice digital
images `(X, k(t, n))` (`DigitalTopology.DigitalImage`), pointed digital images
(`DigitalTopology.PointedDigitalImage`), and digital image pairs
(`DigitalTopology.DigitalImagePair`), together with categorical isomorphism characterization via
`PaperLib.SimpleGraph.Digital.IsDigitalIso`, contractibility and local-isomorphism wrapping
transfers for arbitrary simple closed curves `SimpleGraph.IsSimpleClosedCurve`, and explicit
lattice cycle realizations and non-existence obstructions in $\mathbb{Z}^n$.

## Main declarations

* **Digital images and the category $\mathrm{DTC}$**: `DigitalTopology.DigitalImage`,
  `DigitalTopology.DigitalImage.graph`, `DigitalTopology.DigitalImage.graph_def`,
  `DigitalTopology.DigitalImage.graph_adj`, `DigitalTopology.DigitalImage.adjNum`,
  `DigitalTopology.DigitalImage.adjNum_def`, `DigitalTopology.DigitalImage.intLine`,
  `DigitalTopology.DigitalImage.intLineGraphEquiv`, `DigitalTopology.DigitalImage.Hom`,
  `DigitalTopology.DigitalImage.id_apply`, `DigitalTopology.DigitalImage.comp_apply`,
  `DigitalTopology.DigitalImage.isIso_iff_isDigitalIso`.
* **Pointed digital images and pairs**: `DigitalTopology.PointedDigitalImage`,
  `DigitalTopology.PointedDigitalImage.Hom`, `DigitalTopology.PointedDigitalImage.isIso_iff`,
  `DigitalTopology.DigitalImagePair`, `DigitalTopology.DigitalImagePair.Hom`.
* **Simple closed curve contractibility & wrapping transfer**:
  `DigitalTopology.isPointedDigitalContractible_of_isSimpleClosedCurve_four`,
  `DigitalTopology.not_isBoxerHomotopic_id_const_of_isSimpleClosedCurve`,
  `DigitalTopology.not_isPointedDigitalContractible_of_isSimpleClosedCurve`,
  `DigitalTopology.DigitalImage.ofSimpleClosedCurve`,
  `DigitalTopology.DigitalImage.ofSimpleClosedCurveWrap`,
  `DigitalTopology.isLocalDigitalIso_ofSimpleClosedCurveWrap`,
  `DigitalTopology.isRadiusTwoLocalDigitalIso_ofSimpleClosedCurveWrap`,
  `DigitalTopology.not_isRadiusTwoLocalDigitalIso_ofSimpleClosedCurveWrap_four`,
  `DigitalTopology.not_isRadiusTwoLocalDigitalIso_ofSimpleClosedCurveWrap_five`.
* **Lattice cycle realizations & planar $5$-cycle obstruction**:
  `DigitalTopology.scFourCycle`, `DigitalTopology.isSimpleClosedCurve_scFourCycle`,
  `DigitalTopology.isPointedDigitalContractible_scFourCycle`,
  `DigitalTopology.isPointedDigitalContractible_scFourCycle_max`,
  `DigitalTopology.even_length_of_isSimpleClosedCurve_digitalGridGraph_one`,
  `DigitalTopology.scFiveCycle3D`, `DigitalTopology.isSimpleClosedCurve_scFiveCycle3D`,
  `DigitalTopology.not_isPointedDigitalContractible_scFiveCycle3D`,
  `DigitalTopology.not_isRadiusTwoLocalDigitalIso_wrap_scFiveCycle3D`,
  `DigitalTopology.scSixCycle2D`, `DigitalTopology.isSimpleClosedCurve_scSixCycle2D`,
  `DigitalTopology.isRadiusTwoLocalDigitalIso_wrap_scSixCycle2D`,
  `DigitalTopology.not_isPointedDigitalContractible_scSixCycle2D`,
  `DigitalTopology.not_exists_isSimpleClosedCurve_digitalGridGraph_two_two_five`.
-/

@[expose] public section

namespace DigitalTopology

open CategoryTheory

/-! ### 1. Digital Images and the Category $\mathrm{DTC}$ -/

/-- A concrete digital image `(X, k(t, n))`: a subset `carrier ⊆ ℤ^dim` (`0 < dim`) equipped
with a lattice adjacency parameter `1 ≤ adjParam ≤ dim`. Recording `(dim, adjParam, carrier)`
keeps the ambient grid adjacency unambiguous even when different `(t, n)` share the same scalar
`k(t, n)`. -/
@[ext]
structure DigitalImage : Type where
  /-- Ambient lattice dimension $n \ge 1$. -/
  dim : ℕ
  /-- Positivity of the ambient lattice dimension. -/
  dim_pos : 0 < dim
  /-- Coordinate-change bound $t$ for lattice $k(t, n)$-adjacency. -/
  adjParam : ℕ
  /-- Lower bound $1 \le t$ on the adjacency parameter. -/
  adjParam_pos : 1 ≤ adjParam
  /-- Upper bound $t \le n$ on the adjacency parameter. -/
  adjParam_le : adjParam ≤ dim
  /-- Underlying subset $X \subseteq \mathbb{Z}^n$ of lattice points. -/
  carrier : Set (Fin dim → ℤ)

namespace DigitalImage

/-- The induced $k(t, n)$-adjacency simple graph on `X.carrier`. -/
def graph (X : DigitalImage) : SimpleGraph X.carrier :=
  (SimpleGraph.digitalGridGraph X.dim X.adjParam).induce X.carrier

/-- Definitional expansion of `DigitalImage.graph`. -/
lemma graph_def (X : DigitalImage) :
    X.graph = (SimpleGraph.digitalGridGraph X.dim X.adjParam).induce X.carrier :=
  rfl

/-- Ambient grid-graph adjacency characterization of `DigitalImage.graph`. -/
lemma graph_adj_iff {X : DigitalImage} {u v : X.carrier} :
    X.graph.Adj u v ↔ (SimpleGraph.digitalGridGraph X.dim X.adjParam).Adj u.1 v.1 :=
  Iff.rfl

/-- Simplified coordinate-distance adjacency characterization in `DigitalImage.graph`. -/
@[simp, grind =]
lemma graph_adj {X : DigitalImage} {u v : X.carrier} :
    X.graph.Adj u v ↔
      u ≠ v ∧ Combinatorics.Grid.intLInfDist u.1 v.1 ≤ 1 ∧
        Combinatorics.Grid.intL1Dist u.1 v.1 ≤ X.adjParam := by
  rw [graph_adj_iff, SimpleGraph.digitalGridGraph_adj, Subtype.coe_ne_coe]

/-- The $k(t, n)$-adjacency connectivity number of the digital image `X`. -/
def adjNum (X : DigitalImage) : ℕ :=
  SimpleGraph.digitalAdjacencyNum X.adjParam X.dim

/-- Definitional expansion of `DigitalImage.adjNum`. -/
lemma adjNum_def (X : DigitalImage) :
    X.adjNum = SimpleGraph.digitalAdjacencyNum X.adjParam X.dim :=
  rfl

/-- The standard integer line digital image `(ℤ, k(1, 1)) = (ℤ, 2)`. -/
def intLine : DigitalImage where
  dim := 1
  dim_pos := Nat.one_pos
  adjParam := 1
  adjParam_pos := le_rfl
  adjParam_le := le_rfl
  carrier := Set.univ

/-- Graph isomorphism identifying `DigitalImage.intLine.graph` with `SimpleGraph.intLineGraph`. -/
def intLineGraphEquiv : intLine.graph ≃g SimpleGraph.intLineGraph where
  toFun x := SimpleGraph.digitalGridGraphOneIsoIntLineGraph x.1
  invFun z := ⟨SimpleGraph.digitalGridGraphOneIsoIntLineGraph.symm z, Set.mem_univ _⟩
  left_inv x := Subtype.ext (SimpleGraph.digitalGridGraphOneIsoIntLineGraph.symm_apply_apply x.1)
  right_inv z := SimpleGraph.digitalGridGraphOneIsoIntLineGraph.apply_symm_apply z
  map_rel_iff' {x y} := by
    exact SimpleGraph.digitalGridGraphOneIsoIntLineGraph.map_rel_iff (a := x.1) (b := y.1)

/-- Definitional unfolding of the underlying map of `DigitalImage.intLineGraphEquiv`. -/
lemma intLineGraphEquiv_def :
    (intLineGraphEquiv : intLine.carrier → ℤ) = fun x ↦ x.1 ⟨0, Nat.one_pos⟩ :=
  rfl

/-- Forward action of `DigitalImage.intLineGraphEquiv`: coordinate `0` evaluation. -/
@[simp, grind =]
lemma intLineGraphEquiv_apply (x : intLine.carrier) :
    intLineGraphEquiv x = x.1 ⟨0, Nat.one_pos⟩ :=
  rfl

/-- Inverse action of `DigitalImage.intLineGraphEquiv`: constant $1$-tuple in `Set.univ`. -/
@[simp, grind =]
lemma intLineGraphEquiv_symm_apply (z : ℤ) :
    intLineGraphEquiv.symm z = ⟨fun _ ↦ z, Set.mem_univ _⟩ :=
  rfl

/-- A morphism in the digital topological category $\mathrm{DTC}$ is a digitally continuous map
between the induced grid graphs of two digital images. -/
@[ext]
structure Hom (X Y : DigitalImage) : Type where
  /-- The underlying function between carrier sets. -/
  toFun : X.carrier → Y.carrier
  /-- Proof that `toFun` is digitally `(X.graph, Y.graph)`-continuous. -/
  continuous' : X.graph.DigitalContinuous Y.graph toFun

namespace Hom

/-- `FunLike` coercion from `DigitalImage.Hom X Y` to `X.carrier → Y.carrier`. -/
instance {X Y : DigitalImage} : FunLike (Hom X Y) X.carrier Y.carrier where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The field `toFun` equals the `FunLike` function coercion. -/
@[simp]
lemma toFun_eq_coe {X Y : DigitalImage} (f : Hom X Y) : f.toFun = ⇑f :=
  rfl

/-- Evaluating a morphism built via `Hom.mk` returns the underlying function. -/
@[simp]
lemma coe_mk {X Y : DigitalImage} (f : X.carrier → Y.carrier)
    (hf : X.graph.DigitalContinuous Y.graph f) :
    ⇑(⟨f, hf⟩ : Hom X Y) = f :=
  rfl

/-- Pointwise extensionality for morphisms of digital images. -/
@[ext]
lemma ext_apply {X Y : DigitalImage} {f g : Hom X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every morphism of digital images is digitally continuous. -/
protected lemma digitalContinuous {X Y : DigitalImage} (f : Hom X Y) :
    X.graph.DigitalContinuous Y.graph f :=
  f.continuous'

/-- The constant morphism of digital images mapping every point of `X` to `y : Y.carrier`. -/
def const (X Y : DigitalImage) (y : Y.carrier) : Hom X Y :=
  ⟨fun _ ↦ y, SimpleGraph.digitalContinuous_const X.graph Y.graph y⟩

/-- Evaluation of `DigitalImage.Hom.const`. -/
@[simp, grind =]
lemma const_apply (X Y : DigitalImage) (y : Y.carrier) (x : X.carrier) :
    const X Y y x = y :=
  rfl

end Hom

/-- Small category structure $\mathrm{DTC}$ on lattice digital images (`DigitalImage`). -/
instance : CategoryTheory.SmallCategory DigitalImage where
  Hom := Hom
  id X := ⟨_root_.id, SimpleGraph.digitalContinuous_id X.graph⟩
  comp f g := ⟨g ∘ f, g.continuous'.comp f.continuous'⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Function coercion on categorical morphisms `X ⟶ Y` in `DigitalImage` ($\mathrm{DTC}$). -/
instance {X Y : DigitalImage} : CoeFun (X ⟶ Y) (fun _ ↦ X.carrier → Y.carrier) where
  coe f := f.toFun

/-- Evaluation of the identity morphism in `DigitalImage`. -/
@[simp, grind =]
lemma id_apply (X : DigitalImage) (x : X.carrier) : (𝟙 X : X ⟶ X) x = x :=
  rfl

/-- Evaluation of morphism composition in `DigitalImage`. -/
@[simp, grind =]
lemma comp_apply {X Y Z : DigitalImage} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    (f ≫ g) x = g (f x) :=
  rfl

/-- Function coercion of the identity morphism in `DigitalImage`. -/
lemma coe_id (X : DigitalImage) :
    ((𝟙 X : X ⟶ X) : X.carrier → X.carrier) = _root_.id :=
  rfl

/-- Function coercion of morphism composition in `DigitalImage`. -/
lemma coe_comp {X Y Z : DigitalImage} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((f ≫ g : X ⟶ Z) : X.carrier → Z.carrier) = g ∘ f :=
  rfl

/-- Categorical isomorphisms in `DigitalImage` ($\mathrm{DTC}$) coincide with digital
isomorphisms between the induced grid graphs. -/
theorem isIso_iff_isDigitalIso {X Y : DigitalImage} (f : X ⟶ Y) :
    CategoryTheory.IsIso f ↔ PaperLib.SimpleGraph.Digital.IsDigitalIso X.graph Y.graph f := by
  constructor
  · intro hf
    let g : Y ⟶ X := CategoryTheory.inv f
    have hleft : Function.LeftInverse g f := fun x ↦ by
      have h := CategoryTheory.IsIso.hom_inv_id f
      have hx := congrArg (fun φ : X ⟶ X ↦ φ x) h
      rwa [comp_apply, id_apply] at hx
    have hright : Function.RightInverse g f := fun y ↦ by
      have h := CategoryTheory.IsIso.inv_hom_id f
      have hy := congrArg (fun φ : Y ⟶ Y ↦ φ y) h
      rwa [comp_apply, id_apply] at hy
    refine ⟨Function.bijective_iff_has_inverse.mpr ⟨g, hleft, hright⟩, f.digitalContinuous,
      fun g' hgl' _ ↦ ?_⟩
    have hgg : g' = g := funext fun y ↦ by simpa only [hright y] using hgl' (g y)
    exact hgg ▸ g.digitalContinuous
  · rintro ⟨hbij, _, hinv⟩
    obtain ⟨g, hleft, hright⟩ := Function.bijective_iff_has_inverse.mp hbij
    have hg_cont := hinv g hleft hright
    let gHom : Y ⟶ X := ⟨g, hg_cont⟩
    refine ⟨⟨gHom, ?_, ?_⟩⟩
    · apply Hom.ext_apply
      intro x
      exact hleft x
    · apply Hom.ext_apply
      intro y
      exact hright y

end DigitalImage

/-! ### 2. Pointed Digital Images and Digital Image Pairs -/

/-- A pointed digital image `(X, x₀)`: a `DigitalImage` equipped with a distinguished basepoint
`basepoint : image.carrier`. -/
@[ext]
structure PointedDigitalImage : Type where
  /-- The underlying digital image. -/
  image : DigitalImage
  /-- The distinguished basepoint in `image.carrier`. -/
  basepoint : image.carrier

namespace PointedDigitalImage

/-- A morphism of pointed digital images is a morphism of underlying digital images preserving
the basepoint. -/
@[ext]
structure Hom (X Y : PointedDigitalImage) : Type where
  /-- The underlying morphism in `DigitalImage`. -/
  toHom : X.image ⟶ Y.image
  /-- Basepoint preservation condition. -/
  map_basepoint : toHom X.basepoint = Y.basepoint

namespace Hom

/-- `FunLike` coercion from `PointedDigitalImage.Hom X Y` to `X.image.carrier → Y.image.carrier`. -/
instance {X Y : PointedDigitalImage} :
    FunLike (Hom X Y) X.image.carrier Y.image.carrier where
  coe f := f.toHom.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DigitalImage.Hom.ext h

/-- Evaluating a `FunLike` coercion of a pointed morphism agrees with `toHom`. -/
lemma toHom_eq_coe {X Y : PointedDigitalImage} (f : Hom X Y) :
    ⇑(f.toHom : DigitalImage.Hom X.image Y.image) = ⇑f :=
  rfl

/-- Evaluating a pointed morphism built via `Hom.mk` returns the underlying function. -/
@[simp]
lemma coe_mk {X Y : PointedDigitalImage} (f : X.image ⟶ Y.image)
    (hf : f X.basepoint = Y.basepoint) :
    ⇑(⟨f, hf⟩ : Hom X Y) = f :=
  rfl

/-- Pointwise extensionality for morphisms of pointed digital images. -/
@[ext]
lemma ext_apply {X Y : PointedDigitalImage} {f g : Hom X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every pointed morphism sends the domain basepoint to the codomain basepoint. -/
@[simp]
lemma map_basepoint_apply {X Y : PointedDigitalImage} (f : Hom X Y) :
    f X.basepoint = Y.basepoint :=
  f.map_basepoint

end Hom

/-- Small category structure on pointed digital images (`PointedDigitalImage`). -/
instance : CategoryTheory.SmallCategory PointedDigitalImage where
  Hom := Hom
  id X := ⟨𝟙 X.image, rfl⟩
  comp f g := ⟨f.toHom ≫ g.toHom, by simp [f.map_basepoint, g.map_basepoint]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Function coercion on categorical morphisms `X ⟶ Y` in `PointedDigitalImage`. -/
instance {X Y : PointedDigitalImage} :
    CoeFun (X ⟶ Y) (fun _ ↦ X.image.carrier → Y.image.carrier) where
  coe f := f.toHom.toFun

/-- Evaluation of the identity morphism in `PointedDigitalImage`. -/
@[simp, grind =]
lemma id_apply (X : PointedDigitalImage) (x : X.image.carrier) : (𝟙 X : X ⟶ X) x = x :=
  rfl

/-- Evaluation of morphism composition in `PointedDigitalImage`. -/
@[simp, grind =]
lemma comp_apply {X Y Z : PointedDigitalImage} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X.image.carrier) :
    (f ≫ g) x = g (f x) :=
  rfl

/-- Underlying morphism of the identity in `PointedDigitalImage`. -/
@[simp]
lemma toHom_id (X : PointedDigitalImage) : (Hom.toHom (𝟙 X)) = 𝟙 X.image :=
  rfl

/-- Underlying morphism of a composition in `PointedDigitalImage`. -/
@[simp]
lemma toHom_comp {X Y Z : PointedDigitalImage} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toHom (f ≫ g) = Hom.toHom f ≫ Hom.toHom g :=
  rfl

/-- A morphism in `PointedDigitalImage` is an isomorphism if and only if its underlying map is
a digital isomorphism between the induced grid graphs. -/
theorem isIso_iff {X Y : PointedDigitalImage} (f : X ⟶ Y) :
    CategoryTheory.IsIso f ↔
      PaperLib.SimpleGraph.Digital.IsDigitalIso X.image.graph Y.image.graph f := by
  constructor
  · intro hf
    let g : Y ⟶ X := CategoryTheory.inv f
    have hleft : Function.LeftInverse g f := fun x ↦ by
      have h := CategoryTheory.IsIso.hom_inv_id f
      have hx := congrArg (fun φ : X ⟶ X ↦ φ x) h
      rwa [comp_apply, id_apply] at hx
    have hright : Function.RightInverse g f := fun y ↦ by
      have h := CategoryTheory.IsIso.inv_hom_id f
      have hy := congrArg (fun φ : Y ⟶ Y ↦ φ y) h
      rwa [comp_apply, id_apply] at hy
    refine ⟨Function.bijective_iff_has_inverse.mpr ⟨g, hleft, hright⟩, f.toHom.digitalContinuous,
      fun g' hgl' _ ↦ ?_⟩
    have hgg : g' = g := funext fun y ↦ by simpa only [hright y] using hgl' (g y)
    exact hgg ▸ g.toHom.digitalContinuous
  · intro hf
    have hiso : CategoryTheory.IsIso f.toHom :=
      (DigitalImage.isIso_iff_isDigitalIso f.toHom).mpr hf
    let g : Y.image ⟶ X.image := @CategoryTheory.inv _ _ _ _ f.toHom hiso
    have hg_pt : g Y.basepoint = X.basepoint := by
      rw [← f.map_basepoint]
      have h := @CategoryTheory.IsIso.hom_inv_id _ _ _ _ f.toHom hiso
      have hx := congrArg (fun φ : X.image ⟶ X.image ↦ φ X.basepoint) h
      rwa [DigitalImage.comp_apply, DigitalImage.id_apply] at hx
    let gPt : Y ⟶ X := ⟨g, hg_pt⟩
    refine ⟨⟨gPt, ?_, ?_⟩⟩
    · apply Hom.ext_apply
      intro x
      have h := @CategoryTheory.IsIso.hom_inv_id _ _ _ _ f.toHom hiso
      have hx := congrArg (fun φ : X.image ⟶ X.image ↦ φ x) h
      rw [DigitalImage.comp_apply, DigitalImage.id_apply] at hx
      exact hx
    · apply Hom.ext_apply
      intro y
      have h := @CategoryTheory.IsIso.inv_hom_id _ _ _ _ f.toHom hiso
      have hy := congrArg (fun φ : Y.image ⟶ Y.image ↦ φ y) h
      rw [DigitalImage.comp_apply, DigitalImage.id_apply] at hy
      exact hy

end PointedDigitalImage

/-- A digital image pair `(X, A)` consisting of a `DigitalImage` and a subset
`sub : Set image.carrier`. -/
@[ext]
structure DigitalImagePair : Type where
  /-- The ambient digital image. -/
  image : DigitalImage
  /-- The distinguished subset of `image.carrier`. -/
  sub : Set image.carrier

namespace DigitalImagePair

/-- A morphism of digital image pairs `(X, A) ⟶ (Y, B)` is a digital morphism `X ⟶ Y` sending
`A` into `B`. -/
@[ext]
structure Hom (P Q : DigitalImagePair) : Type where
  /-- The underlying morphism in `DigitalImage`. -/
  toHom : P.image ⟶ Q.image
  /-- Subset-preservation condition `toHom '' P.sub ⊆ Q.sub`. -/
  mapsTo : Set.MapsTo toHom P.sub Q.sub

namespace Hom

/-- `FunLike` coercion from `DigitalImagePair.Hom P Q` to `P.image.carrier → Q.image.carrier`. -/
instance {P Q : DigitalImagePair} : FunLike (Hom P Q) P.image.carrier Q.image.carrier where
  coe f := f.toHom.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DigitalImage.Hom.ext h

/-- Evaluating a `FunLike` coercion of a pair morphism agrees with `toHom`. -/
lemma toHom_eq_coe {P Q : DigitalImagePair} (f : Hom P Q) :
    ⇑(f.toHom : DigitalImage.Hom P.image Q.image) = ⇑f :=
  rfl

/-- Evaluating a pair morphism built via `Hom.mk` returns the underlying function. -/
@[simp]
lemma coe_mk {P Q : DigitalImagePair} (f : P.image ⟶ Q.image)
    (hf : Set.MapsTo f P.sub Q.sub) :
    ⇑(⟨f, hf⟩ : Hom P Q) = f :=
  rfl

/-- Pointwise extensionality for morphisms of digital image pairs. -/
@[ext]
lemma ext_apply {P Q : DigitalImagePair} {f g : Hom P Q} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

end Hom

/-- Small category structure on digital image pairs (`DigitalImagePair`). -/
instance : CategoryTheory.SmallCategory DigitalImagePair where
  Hom := Hom
  id P := ⟨𝟙 P.image, fun _ hx ↦ hx⟩
  comp f g := ⟨f.toHom ≫ g.toHom, g.mapsTo.comp f.mapsTo⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Function coercion on categorical morphisms `P ⟶ Q` in `DigitalImagePair`. -/
instance {P Q : DigitalImagePair} :
    CoeFun (P ⟶ Q) (fun _ ↦ P.image.carrier → Q.image.carrier) where
  coe f := f.toHom.toFun

/-- Evaluation of the identity morphism in `DigitalImagePair`. -/
@[simp, grind =]
lemma id_apply (P : DigitalImagePair) (x : P.image.carrier) : (𝟙 P : P ⟶ P) x = x :=
  rfl

/-- Evaluation of morphism composition in `DigitalImagePair`. -/
@[simp, grind =]
lemma comp_apply {P Q R : DigitalImagePair} (f : P ⟶ Q) (g : Q ⟶ R) (x : P.image.carrier) :
    (f ≫ g) x = g (f x) :=
  rfl

end DigitalImagePair

/-! ### 3. Simple Closed Curves, Contractibility Transfer, and Lattice Wrapping -/

section SimpleClosedCurveTransfer

/-- Every simple closed $4$-curve `s : Fin 4 → V` in `G` is pointed digitally contractible at any
basepoint `x₀ : Set.range s`. -/
theorem isPointedDigitalContractible_of_isSimpleClosedCurve_four
    {V : Type*} {G : SimpleGraph V} {s : Fin 4 → V}
    (hs : G.IsSimpleClosedCurve 4 s) (x₀ : Set.range s) :
    (G.induce (Set.range s)).IsPointedBoxerContractible x₀ :=
  (hs.isoCycleGraph.isPointedDigitalContractible_iff x₀).mpr
    (SimpleGraph.isPointedDigitalContractible_cycleGraph_four (hs.isoCycleGraph x₀))

/-- On any simple closed curve `s : Fin l → V` of length `5 ≤ l`, the identity map on
`G.induce (Set.range s)` is not Boxer homotopic to any constant map. -/
theorem not_isBoxerHomotopic_id_const_of_isSimpleClosedCurve
    {V : Type*} {G : SimpleGraph V} {l : ℕ} (hl : 5 ≤ l) {s : Fin l → V}
    (hs : G.IsSimpleClosedCurve l s) (c : Set.range s) :
    ¬ (G.induce (Set.range s)).IsBoxerHomotopic (G.induce (Set.range s)) id (fun _ ↦ c) := by
  intro hbox
  let e := hs.isoCycleGraph
  have hconj := (e.isBoxerHomotopic_iff e (f := id) (g := fun _ ↦ c)).mpr hbox
  have hid : ⇑e ∘ id ∘ ⇑e.symm = id := by
    ext i
    simp
  have hconst : ⇑e ∘ (fun _ : Set.range s ↦ c) ∘ ⇑e.symm = fun _ ↦ e c := rfl
  rw [hid, hconst] at hconj
  exact SimpleGraph.not_isBoxerHomotopic_cycleGraph_id_const hl (e c) hconj

/-- No simple closed curve `s : Fin l → V` of length `5 ≤ l` is pointed digitally contractible
at any basepoint `x₀ : Set.range s`. -/
theorem not_isPointedDigitalContractible_of_isSimpleClosedCurve
    {V : Type*} {G : SimpleGraph V} {l : ℕ} (hl : 5 ≤ l) {s : Fin l → V}
    (hs : G.IsSimpleClosedCurve l s) (x₀ : Set.range s) :
    ¬ (G.induce (Set.range s)).IsPointedBoxerContractible x₀ :=
  fun h ↦ not_isBoxerHomotopic_id_const_of_isSimpleClosedCurve hl hs x₀ h.isBoxerHomotopic

end SimpleClosedCurveTransfer

namespace DigitalImage

/-- The digital image `(Set.range s, k(t, n))` carved out by a tuple `s : Fin l → (Fin n → ℤ)`
in $\mathbb{Z}^n$. -/
def ofSimpleClosedCurve {n t l : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (s : Fin l → (Fin n → ℤ)) : DigitalImage where
  dim := n
  dim_pos := hn
  adjParam := t
  adjParam_pos := ht1
  adjParam_le := htn
  carrier := Set.range s

/-- Definitional expansion of `DigitalImage.ofSimpleClosedCurve`. -/
lemma ofSimpleClosedCurve_def {n t l : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (s : Fin l → (Fin n → ℤ)) :
    ofSimpleClosedCurve hn ht1 htn s =
      ⟨n, hn, t, ht1, htn, Set.range s⟩ :=
  rfl

/-- Dimension of `DigitalImage.ofSimpleClosedCurve`. -/
lemma ofSimpleClosedCurve_dim {n t l : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (s : Fin l → (Fin n → ℤ)) :
    (ofSimpleClosedCurve hn ht1 htn s).dim = n :=
  rfl

/-- Adjacency parameter of `DigitalImage.ofSimpleClosedCurve`. -/
lemma ofSimpleClosedCurve_adjParam {n t l : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (s : Fin l → (Fin n → ℤ)) :
    (ofSimpleClosedCurve hn ht1 htn s).adjParam = t :=
  rfl

/-- Carrier set of `DigitalImage.ofSimpleClosedCurve`. -/
lemma ofSimpleClosedCurve_carrier {n t l : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (s : Fin l → (Fin n → ℤ)) :
    (ofSimpleClosedCurve hn ht1 htn s).carrier = Set.range s :=
  rfl

/-- Induced graph of `DigitalImage.ofSimpleClosedCurve`. -/
lemma ofSimpleClosedCurve_graph {n t l : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (s : Fin l → (Fin n → ℤ)) :
    (ofSimpleClosedCurve hn ht1 htn s).graph =
      (SimpleGraph.digitalGridGraph n t).induce (Set.range s) :=
  rfl

/-- The canonical wrapping morphism `DigitalImage.intLine ⟶ ofSimpleClosedCurve hn ht1 htn s`
for any simple closed curve `s : Fin l → (Fin n → ℤ)` in `SimpleGraph.digitalGridGraph n t`. -/
def ofSimpleClosedCurveWrap {n t l : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    {s : Fin l → (Fin n → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l s) :
    intLine ⟶ ofSimpleClosedCurve hn ht1 htn s where
  toFun x :=
    @SimpleGraph.cycleWrapMap _ l ⟨by have := hs.1; omega⟩ s (intLineGraphEquiv x)
  continuous' := by
    have : NeZero l := ⟨by have := hs.1; omega⟩
    have hloc := SimpleGraph.isLocalDigitalIso_cycleWrapMap hs.1 hs
    exact hloc.digitalContinuous.comp
      (PaperLib.SimpleGraph.Digital.isDigitalIso_of_iso intLineGraphEquiv).digitalContinuous

/-- Functional unfolding of `DigitalImage.ofSimpleClosedCurveWrap`. -/
lemma ofSimpleClosedCurveWrap_def {n t l : ℕ} [NeZero l] (hn : 1 ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) {s : Fin l → (Fin n → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l s) :
    (ofSimpleClosedCurveWrap hn ht1 htn hs : intLine.carrier → Set.range s) =
      SimpleGraph.cycleWrapMap s ∘ ⇑intLineGraphEquiv :=
  rfl

/-- Evaluation of `DigitalImage.ofSimpleClosedCurveWrap` on `x : intLine.carrier`. -/
@[simp, grind =]
lemma ofSimpleClosedCurveWrap_apply {n t l : ℕ} [NeZero l] (hn : 1 ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) {s : Fin l → (Fin n → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l s)
    (x : intLine.carrier) :
    ofSimpleClosedCurveWrap hn ht1 htn hs x =
      SimpleGraph.cycleWrapMap s (intLineGraphEquiv x) :=
  rfl

end DigitalImage

/-- The wrapping morphism `DigitalImage.ofSimpleClosedCurveWrap` onto any simple closed curve
in $\mathbb{Z}^n$ (of length `4 ≤ l`) is a local digital isomorphism. -/
theorem isLocalDigitalIso_ofSimpleClosedCurveWrap {n t l : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) {s : Fin l → (Fin n → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l s) :
    DigitalImage.intLine.graph.IsLocalDigitalIso
      (DigitalImage.ofSimpleClosedCurve hn ht1 htn s).graph
      (DigitalImage.ofSimpleClosedCurveWrap hn ht1 htn hs) := by
  have : NeZero l := ⟨by have := hs.1; omega⟩
  rw [DigitalImage.ofSimpleClosedCurve_graph]
  change DigitalImage.intLine.graph.IsLocalDigitalIso _
    (SimpleGraph.cycleWrapMap s ∘ ⇑DigitalImage.intLineGraphEquiv)
  exact (SimpleGraph.isLocalDigitalIso_cycleWrapMap hs.1 hs).comp
    (SimpleGraph.Digital.IsDigitalIso.isRadiusLocalDigitalIso
      (PaperLib.SimpleGraph.Digital.isDigitalIso_of_iso DigitalImage.intLineGraphEquiv) 1)

/-- For `6 ≤ l`, the wrapping morphism `DigitalImage.ofSimpleClosedCurveWrap` is a radius-`2`
local digital isomorphism. -/
theorem isRadiusTwoLocalDigitalIso_ofSimpleClosedCurveWrap {n t l : ℕ} (hn : 1 ≤ n)
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hl : 6 ≤ l) {s : Fin l → (Fin n → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l s) :
    DigitalImage.intLine.graph.IsRadiusTwoLocalDigitalIso
      (DigitalImage.ofSimpleClosedCurve hn ht1 htn s).graph
      (DigitalImage.ofSimpleClosedCurveWrap hn ht1 htn hs) := by
  have : NeZero l := ⟨by omega⟩
  rw [DigitalImage.ofSimpleClosedCurve_graph]
  change DigitalImage.intLine.graph.IsRadiusTwoLocalDigitalIso _
    (SimpleGraph.cycleWrapMap s ∘ ⇑DigitalImage.intLineGraphEquiv)
  exact (SimpleGraph.isRadiusTwoLocalDigitalIso_cycleWrapMap hl hs).comp
    (SimpleGraph.Digital.IsDigitalIso.isRadiusLocalDigitalIso
      (PaperLib.SimpleGraph.Digital.isDigitalIso_of_iso DigitalImage.intLineGraphEquiv) 2)

/-- For `l = 4`, the wrapping morphism `DigitalImage.ofSimpleClosedCurveWrap` is not a
radius-`2` local digital isomorphism. -/
theorem not_isRadiusTwoLocalDigitalIso_ofSimpleClosedCurveWrap_four {n t : ℕ} (hn : 1 ≤ n)
    (ht1 : 1 ≤ t) (htn : t ≤ n) {s : Fin 4 → (Fin n → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve 4 s) :
    ¬ DigitalImage.intLine.graph.IsRadiusTwoLocalDigitalIso
        (DigitalImage.ofSimpleClosedCurve hn ht1 htn s).graph
        (DigitalImage.ofSimpleClosedCurveWrap hn ht1 htn hs) := by
  intro hh
  rw [DigitalImage.ofSimpleClosedCurve_graph] at hh
  have hh' := hh.comp (
    SimpleGraph.Digital.IsDigitalIso.isRadiusLocalDigitalIso
      (PaperLib.SimpleGraph.Digital.isDigitalIso_of_iso DigitalImage.intLineGraphEquiv.symm) 2)
  have hcomp : ((DigitalImage.ofSimpleClosedCurveWrap hn ht1 htn hs :
      DigitalImage.intLine.carrier → Set.range s) ∘
        ⇑DigitalImage.intLineGraphEquiv.symm) = SimpleGraph.cycleWrapMap s := by
    funext z
    apply Subtype.ext
    rfl
  rw [hcomp] at hh'
  exact SimpleGraph.not_isRadiusTwoLocalDigitalIso_cycleWrapMap_four hs hh'

/-- For `l = 5`, the wrapping morphism `DigitalImage.ofSimpleClosedCurveWrap` is not a
radius-`2` local digital isomorphism. -/
theorem not_isRadiusTwoLocalDigitalIso_ofSimpleClosedCurveWrap_five {n t : ℕ} (hn : 1 ≤ n)
    (ht1 : 1 ≤ t) (htn : t ≤ n) {s : Fin 5 → (Fin n → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve 5 s) :
    ¬ DigitalImage.intLine.graph.IsRadiusTwoLocalDigitalIso
        (DigitalImage.ofSimpleClosedCurve hn ht1 htn s).graph
        (DigitalImage.ofSimpleClosedCurveWrap hn ht1 htn hs) := by
  intro hh
  rw [DigitalImage.ofSimpleClosedCurve_graph] at hh
  have hh' := hh.comp (
    SimpleGraph.Digital.IsDigitalIso.isRadiusLocalDigitalIso
      (PaperLib.SimpleGraph.Digital.isDigitalIso_of_iso DigitalImage.intLineGraphEquiv.symm) 2)
  have hcomp : ((DigitalImage.ofSimpleClosedCurveWrap hn ht1 htn hs :
      DigitalImage.intLine.carrier → Set.range s) ∘
        ⇑DigitalImage.intLineGraphEquiv.symm) = SimpleGraph.cycleWrapMap s := by
    funext z
    apply Subtype.ext
    rfl
  rw [hcomp] at hh'
  exact SimpleGraph.not_isRadiusTwoLocalDigitalIso_cycleWrapMap_five hs hh'

/-! ### 4. Lattice Cycle Realizations and Planar $5$-Cycle Obstruction -/

section LatticeCycles

open Combinatorics.Grid

/-- Canonical $4$-cycle in $(\mathbb{Z}^n, k(t, n))$ for $n \ge 2$ and $1 \le t \le n$:
the unit square $(0, e_0, e_0 + e_1, e_1)$ when $t = 1$, and the diamond
$(e_0, e_1, -e_0, -e_1)$ when $2 \le t$. -/
def scFourCycle (n t : ℕ) (hn : 2 ≤ n) (_ht1 : 1 ≤ t) (_htn : t ≤ n) :
    Fin 4 → (Fin n → ℤ) :=
  let e₀ := intAxisPoint n ⟨0, by omega⟩ 1
  let e₁ := intAxisPoint n ⟨1, by omega⟩ 1
  if t = 1 then
    fun i ↦ if i.val = 0 then 0 else if i.val = 1 then e₀ else if i.val = 2 then e₀ + e₁ else e₁
  else
    fun i ↦ if i.val = 0 then e₀ else if i.val = 1 then e₁ else if i.val = 2 then -e₀ else -e₁

private lemma card_filter_ne_subset_two {n : ℕ} {i₀ i₁ : Fin n} {p q : Fin n → ℤ}
    (hrest : ∀ k : Fin n, k ≠ i₀ → k ≠ i₁ → p k = q k) :
    (Finset.univ.filter fun k : Fin n ↦ p k ≠ q k) ⊆ {i₀, i₁} := by
  intro k hk
  rw [Finset.mem_filter] at hk
  rw [Finset.mem_insert, Finset.mem_singleton]
  by_contra hnot
  push Not at hnot
  exact hk.2 (hrest k hnot.1 hnot.2)

private lemma adj_digitalGridGraph_of_two_coords {n t : ℕ} {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁)
    (ht1 : 1 ≤ t) {p q : Fin n → ℤ} (hrest : ∀ k : Fin n, k ≠ i₀ → k ≠ i₁ → p k = q k)
    (h0 : p i₀ = q i₀ ∨ |p i₀ - q i₀| = 1) (h1 : p i₁ = q i₁ ∨ |p i₁ - q i₁| = 1)
    (hne : p i₀ ≠ q i₀ ∨ p i₁ ≠ q i₁)
    (ht_cond : p i₀ = q i₀ ∨ p i₁ = q i₁ ∨ 2 ≤ t) :
    (SimpleGraph.digitalGridGraph n t).Adj p q := by
  rw [SimpleGraph.digitalGridGraph_adj_iff_coords]
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · intro heq
    rcases hne with hne0 | hne1
    · exact hne0 (congrFun heq i₀)
    · exact hne1 (congrFun heq i₁)
  · have hsub := card_filter_ne_subset_two hrest
    rcases ht_cond with he0 | he1 | ht2
    · have hsub1 : (Finset.univ.filter fun k : Fin n ↦ p k ≠ q k) ⊆ {i₁} := by
        intro k hk
        have hk2 := hsub hk
        rw [Finset.mem_insert, Finset.mem_singleton] at hk2
        rcases hk2 with rfl | rfl
        · exact False.elim ((Finset.mem_filter.mp hk).2 he0)
        · exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub1).trans (by simp [ht1])
    · have hsub0 : (Finset.univ.filter fun k : Fin n ↦ p k ≠ q k) ⊆ {i₀} := by
        intro k hk
        have hk2 := hsub hk
        rw [Finset.mem_insert, Finset.mem_singleton] at hk2
        rcases hk2 with rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact False.elim ((Finset.mem_filter.mp hk).2 he1)
      exact (Finset.card_le_card hsub0).trans (by simp [ht1])
    · exact (Finset.card_le_card hsub).trans ((Finset.card_pair hi).le.trans ht2)
  · by_cases hk0 : k = i₀
    · subst hk0; exact h0
    · by_cases hk1 : k = i₁
      · subst hk1; exact h1
      · exact Or.inl (hrest k hk0 hk1)

private lemma not_adj_digitalGridGraph_one_of_two_ne {n : ℕ} {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁)
    {p q : Fin n → ℤ} (h0 : p i₀ ≠ q i₀) (h1 : p i₁ ≠ q i₁) :
    ¬ (SimpleGraph.digitalGridGraph n 1).Adj p q := by
  rw [SimpleGraph.digitalGridGraph_adj_iff_coords]
  rintro ⟨_, hcard, _⟩
  have hsub : ({i₀, i₁} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k ↦ p k ≠ q k) := by
    intro k hk
    rw [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_filter]
    rcases hk with rfl | rfl
    · exact ⟨Finset.mem_univ _, h0⟩
    · exact ⟨Finset.mem_univ _, h1⟩
  have h2 : 2 ≤ (Finset.univ.filter fun k : Fin n ↦ p k ≠ q k).card := by
    simpa [Finset.card_pair hi] using Finset.card_le_card hsub
  omega

private lemma false_of_adj_of_abs_two {n t : ℕ} (i : Fin n) {p q : Fin n → ℤ}
    (h : (SimpleGraph.digitalGridGraph n t).Adj p q) (h2 : |p i - q i| = 2) : False := by
  rw [SimpleGraph.digitalGridGraph_adj_iff_coords] at h
  rcases h.2.2 i with heq | habs
  · rw [heq, sub_self, abs_zero] at h2
    omega
  · omega

private lemma cycleGraph_four_adj_iff (a b : Fin 4) :
    (SimpleGraph.cycleGraph 4).Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 3)) ∨ (a = 1 ∧ (b = 0 ∨ b = 2)) ∨
        (a = 2 ∧ (b = 1 ∨ b = 3)) ∨ (a = 3 ∧ (b = 0 ∨ b = 2)) := by
  revert a b
  decide

private lemma scFourCycle_two_le_opp_abs {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (ht : t ≠ 1) {a b : Fin 4}
    (hab : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) :
    |scFourCycle n t hn ht1 htn a ⟨0, by omega⟩ -
        scFourCycle n t hn ht1 htn b ⟨0, by omega⟩| = 2 ∨
      |scFourCycle n t hn ht1 htn a ⟨1, by omega⟩ -
        scFourCycle n t hn ht1 htn b ⟨1, by omega⟩| = 2 := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; dsimp [scFourCycle]; simp only [ht, ↓reduceIte]; norm_num [Fin.val_zero]
  · left; dsimp [scFourCycle]; simp only [ht, ↓reduceIte]; norm_num [Fin.val_zero]
  · right; dsimp [scFourCycle]; simp only [ht, ↓reduceIte]; norm_num [Fin.val_one]
  · right; dsimp [scFourCycle]; simp only [ht, ↓reduceIte]; norm_num [Fin.val_one]

private lemma scFourCycle_two_le_not_adj {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (ht : t ≠ 1) {a b : Fin 4}
    (hab : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) :
    ¬ (SimpleGraph.digitalGridGraph n t).Adj
        (scFourCycle n t hn ht1 htn a) (scFourCycle n t hn ht1 htn b) := fun h ↦ by
  rcases scFourCycle_two_le_opp_abs hn ht1 htn ht hab with h2 | h2
  · exact false_of_adj_of_abs_two ⟨0, by omega⟩ h h2
  · exact false_of_adj_of_abs_two ⟨1, by omega⟩ h h2

/-- `DigitalTopology.scFourCycle` is a simple closed $4$-curve in `SimpleGraph.digitalGridGraph n t`
for all `2 ≤ n` and `1 ≤ t ≤ n`. -/
theorem isSimpleClosedCurve_scFourCycle (n t : ℕ) (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve 4 (scFourCycle n t hn ht1 htn) := by
  have hi_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hsc_other : ∀ i : Fin 4, ∀ k : Fin n,
      k ≠ ⟨0, by omega⟩ → k ≠ ⟨1, by omega⟩ → scFourCycle n t hn ht1 htn i k = 0 := by
    intro i k hk0 hk1
    dsimp [scFourCycle]
    split_ifs <;> fin_cases i <;> simp [hk0, hk1]
  refine ⟨le_rfl, ?_, fun i j ↦ ?_⟩
  · intro i j hij
    have h0 := congrFun hij ⟨0, by omega⟩
    have h1 := congrFun hij ⟨1, by omega⟩
    dsimp [scFourCycle] at h0 h1
    by_cases ht : t = 1
    · simp only [ht, ↓reduceIte] at h0 h1
      fin_cases i <;> fin_cases j <;> simp [hi_ne, hi_ne.symm] at h0 h1 <;> rfl
    · simp only [ht, ↓reduceIte] at h0 h1
      fin_cases i <;> fin_cases j <;> simp [hi_ne, hi_ne.symm] at h0 h1 <;> rfl
  · rw [cycleGraph_four_adj_iff]
    by_cases ht : t = 1
    · subst ht
      fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
        first
        | exact iff_of_false (fun h ↦ h.ne rfl) (by decide)
        | refine iff_of_true ?_ (by decide)
          refine adj_digitalGridGraph_of_two_coords hi_ne ht1
            (fun k hk0 hk1 ↦ by rw [hsc_other _ k hk0 hk1, hsc_other _ k hk0 hk1])
            ?_ ?_ ?_ ?_ <;> simp [scFourCycle, hi_ne, hi_ne.symm]
        | exact iff_of_false (not_adj_digitalGridGraph_one_of_two_ne hi_ne
            (by simp [scFourCycle, hi_ne])
            (by simp [scFourCycle, hi_ne.symm])) (by decide)
    · have ht2 : 2 ≤ t := by omega
      fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
        first
        | exact iff_of_false (fun h ↦ h.ne rfl) (by decide)
        | refine iff_of_true ?_ (by decide)
          refine adj_digitalGridGraph_of_two_coords hi_ne ht1
            (fun k hk0 hk1 ↦ by rw [hsc_other _ k hk0 hk1, hsc_other _ k hk0 hk1])
            ?_ ?_ ?_ (Or.inr (Or.inr ht2)) <;>
            simp [scFourCycle, ht, hi_ne, hi_ne.symm]
        | (refine iff_of_false (scFourCycle_two_le_not_adj hn ht1 htn ht ?_) (by decide); decide)

/-- Every canonical lattice $4$-cycle `scFourCycle n t` is pointed digitally contractible at any
of its vertices. -/
theorem isPointedDigitalContractible_scFourCycle (n t : ℕ) (hn : 2 ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) (x₀ : Set.range (scFourCycle n t hn ht1 htn)) :
    ((SimpleGraph.digitalGridGraph n t).induce
        (Set.range (scFourCycle n t hn ht1 htn))).IsPointedBoxerContractible x₀ :=
  isPointedDigitalContractible_of_isSimpleClosedCurve_four
    (isSimpleClosedCurve_scFourCycle n t hn ht1 htn) x₀

/-- Maximal-adjacency specialization (`t = n`): in $\mathbb{Z}^n$ (`2 ≤ n`), `scFourCycle n n`
gives a digital image with adjacency number $k(n, n) = 3^n - 1$ whose induced graph is pointed
digitally contractible at every basepoint. -/
theorem isPointedDigitalContractible_scFourCycle_max (n : ℕ) (hn : 2 ≤ n) :
    let X := DigitalImage.ofSimpleClosedCurve (by omega : 1 ≤ n) (by omega : 1 ≤ n) le_rfl
      (scFourCycle n n hn (by omega) le_rfl)
    X.adjNum = 3 ^ n - 1 ∧ ∀ x₀ : X.carrier, X.graph.IsPointedBoxerContractible x₀ := by
  refine ⟨?_, fun x₀ ↦ ?_⟩
  · rw [DigitalImage.adjNum_def, DigitalImage.ofSimpleClosedCurve_adjParam,
      DigitalImage.ofSimpleClosedCurve_dim, SimpleGraph.digitalAdjacencyNum_self]
  · exact isPointedDigitalContractible_scFourCycle n n hn (by omega) le_rfl x₀

private def simpleClosedCurveWalk {V : Type*} {G : SimpleGraph V} {l : ℕ} [NeZero l]
    (hl : 3 ≤ l) {s : Fin l → V} (hs : G.IsSimpleClosedCurve l s) :
    ∀ k : ℕ, G.Walk (s (Fin.ofNat l 0)) (s (Fin.ofNat l k))
  | 0 => SimpleGraph.Walk.nil
  | k + 1 =>
    have hadj : G.Adj (s (Fin.ofNat l k)) (s (Fin.ofNat l (k + 1))) := by
      rw [hs.2.2]
      have hval : (Fin.ofNat l (k + 1) : Fin l) = Fin.ofNat l k + 1 := by
        ext
        have h1 : ((1 : Fin l) : ℕ) = 1 := by
          change 1 % l = 1
          exact Nat.mod_eq_of_lt (by omega)
        change (k + 1) % l = (k % l + (1 : Fin l).val) % l
        rw [h1, Nat.mod_add_mod]
      rw [hval]
      exact TauCeti.cycleGraph_adj_add_one hl (Fin.ofNat l k)
    (simpleClosedCurveWalk hl hs k).concat hadj

private lemma simpleClosedCurveWalk_length {V : Type*} {G : SimpleGraph V} {l : ℕ} [NeZero l]
    (hl : 3 ≤ l) {s : Fin l → V} (hs : G.IsSimpleClosedCurve l s) (k : ℕ) :
    (simpleClosedCurveWalk hl hs k).length = k := by
  induction k with
  | zero => simp [simpleClosedCurveWalk]
  | succ k ih => simp [simpleClosedCurveWalk, ih]

/-- **Even-length necessity for $t = 1$**: every simple closed curve of length `l` in
`SimpleGraph.digitalGridGraph n 1` has even length. -/
theorem even_length_of_isSimpleClosedCurve_digitalGridGraph_one {n l : ℕ}
    {s : Fin l → (Fin n → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph n 1).IsSimpleClosedCurve l s) :
    Even l := by
  have : NeZero l := ⟨by have := hs.1; omega⟩
  have hl3 : 3 ≤ l := by have := hs.1; omega
  have hlast : Fin.ofNat l l = Fin.ofNat l 0 := by
    ext
    change l % l = 0 % l
    simp
  let w : (SimpleGraph.digitalGridGraph n 1).Walk (s (Fin.ofNat l 0)) (s (Fin.ofNat l 0)) :=
    (simpleClosedCurveWalk hl3 hs l).copy rfl (congrArg s hlast)
  have heven := SimpleGraph.even_length_of_closed_walk_digitalGridGraph_one w
  simpa [w, simpleClosedCurveWalk_length] using heven

/-- Explicit $5$-cycle in $(\mathbb{Z}^3, k(3, 3))$ ($26$-adjacency):
`![0, 0, 0]`, `![1, 1, 0]`, `![2, 1, 1]`, `![1, 0, 2]`, `![0, -1, 1]`. -/
def scFiveCycle3D : Fin 5 → (Fin 3 → ℤ)
  | 0 => ![0, 0, 0]
  | 1 => ![1, 1, 0]
  | 2 => ![2, 1, 1]
  | 3 => ![1, 0, 2]
  | 4 => ![0, -1, 1]

/-- `DigitalTopology.scFiveCycle3D` is a simple closed $5$-curve in
`SimpleGraph.digitalGridGraph 3 3` ($26$-adjacency). -/
theorem isSimpleClosedCurve_scFiveCycle3D :
    (SimpleGraph.digitalGridGraph 3 3).IsSimpleClosedCurve 5 scFiveCycle3D := by
  refine ⟨by decide, fun i j h ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [scFiveCycle3D, funext_iff, Fin.forall_fin_succ]
  · fin_cases i <;> fin_cases j <;> decide

/-- `DigitalTopology.scFiveCycle3D` is not pointed digitally contractible at any basepoint. -/
theorem not_isPointedDigitalContractible_scFiveCycle3D
    (x₀ : Set.range scFiveCycle3D) :
    ¬ ((SimpleGraph.digitalGridGraph 3 3).induce
        (Set.range scFiveCycle3D)).IsPointedBoxerContractible x₀ :=
  not_isPointedDigitalContractible_of_isSimpleClosedCurve (by decide)
    isSimpleClosedCurve_scFiveCycle3D x₀

/-- The wrapping map onto `DigitalTopology.scFiveCycle3D` is not a radius-`2` local digital
isomorphism (since $l = 5 < 6$). -/
theorem not_isRadiusTwoLocalDigitalIso_wrap_scFiveCycle3D :
    ¬ DigitalImage.intLine.graph.IsRadiusTwoLocalDigitalIso
        (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl
          scFiveCycle3D).graph
        (DigitalImage.ofSimpleClosedCurveWrap (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl
          isSimpleClosedCurve_scFiveCycle3D) :=
  not_isRadiusTwoLocalDigitalIso_ofSimpleClosedCurveWrap_five (by decide) (by decide) le_rfl
    isSimpleClosedCurve_scFiveCycle3D

/-- Explicit $6$-cycle in $(\mathbb{Z}^2, k(2, 2))$ ($8$-adjacency):
`![0, 0]`, `![1, 1]`, `![2, 1]`, `![3, 0]`, `![2, -1]`, `![1, -1]`. -/
def scSixCycle2D : Fin 6 → (Fin 2 → ℤ)
  | 0 => ![0, 0]
  | 1 => ![1, 1]
  | 2 => ![2, 1]
  | 3 => ![3, 0]
  | 4 => ![2, -1]
  | 5 => ![1, -1]

/-- `DigitalTopology.scSixCycle2D` is a simple closed $6$-curve in
`SimpleGraph.digitalGridGraph 2 2` ($8$-adjacency). -/
theorem isSimpleClosedCurve_scSixCycle2D :
    (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 6 scSixCycle2D := by
  refine ⟨by decide, fun i j h ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [scSixCycle2D, funext_iff, Fin.forall_fin_succ]
  · fin_cases i <;> fin_cases j <;> decide

/-- The wrapping map onto `DigitalTopology.scSixCycle2D` is a radius-`2` local digital
isomorphism (since $l = 6 \ge 6$). -/
theorem isRadiusTwoLocalDigitalIso_wrap_scSixCycle2D :
    DigitalImage.intLine.graph.IsRadiusTwoLocalDigitalIso
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl
        scSixCycle2D).graph
      (DigitalImage.ofSimpleClosedCurveWrap (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl
        isSimpleClosedCurve_scSixCycle2D) :=
  isRadiusTwoLocalDigitalIso_ofSimpleClosedCurveWrap (by decide) (by decide) le_rfl (by decide)
    isSimpleClosedCurve_scSixCycle2D

/-- `DigitalTopology.scSixCycle2D` is not pointed digitally contractible at any basepoint. -/
theorem not_isPointedDigitalContractible_scSixCycle2D
    (x₀ : Set.range scSixCycle2D) :
    ¬ ((SimpleGraph.digitalGridGraph 2 2).induce
        (Set.range scSixCycle2D)).IsPointedBoxerContractible x₀ :=
  not_isPointedDigitalContractible_of_isSimpleClosedCurve (by decide)
    isSimpleClosedCurve_scSixCycle2D x₀

private def digitalGridFlipCoordIso {n : ℕ} (t : ℕ) (i : Fin n) :
    SimpleGraph.digitalGridGraph n t ≃g SimpleGraph.digitalGridGraph n t where
  toFun x := Function.update x i (-x i)
  invFun x := Function.update x i (-x i)
  left_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  right_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  map_rel_iff' {x y} := by
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    rw [SimpleGraph.digitalGridGraph_adj_iff_coords,
      SimpleGraph.digitalGridGraph_adj_iff_coords]
    have hpt : ∀ j : Fin n,
        (Function.update x i (-x i) j = Function.update y i (-y i) j ↔ x j = y j) ∧
        (|Function.update x i (-x i) j - Function.update y i (-y i) j| = 1 ↔
          |x j - y j| = 1) := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self, neg_inj, neg_sub_neg, abs_sub_comm]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · simp [hj]
    have hne : Function.update x i (-x i) ≠ Function.update y i (-y i) ↔ x ≠ y := by
      simp only [ne_eq, funext_iff]
      exact not_congr (forall_congr' fun j ↦ (hpt j).1)
    have hfilt : (Finset.univ.filter fun j : Fin n ↦
          Function.update x i (-x i) j ≠ Function.update y i (-y i) j) =
        Finset.univ.filter fun j : Fin n ↦ x j ≠ y j := by
      ext j
      simp [(hpt j).1]
    have hc : (∀ j : Fin n, Function.update x i (-x i) j = Function.update y i (-y i) j ∨
          |Function.update x i (-x i) j - Function.update y i (-y i) j| = 1) ↔
        (∀ j : Fin n, x j = y j ∨ |x j - y j| = 1) :=
      forall_congr' fun j ↦ or_congr (hpt j).1 (hpt j).2
    rw [hne, hfilt, hc]

private lemma isSimpleClosedCurve_comp_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) {l : ℕ} {s : Fin l → V} (hs : G₁.IsSimpleClosedCurve l s) :
    G₂.IsSimpleClosedCurve l (e ∘ s) := by
  refine ⟨hs.1, e.injective.comp hs.2.1, fun i j ↦ ?_⟩
  simp only [Function.comp_apply, e.map_adj_iff]
  exact hs.2.2 i j

private lemma digitalGridGraph_two_two_adj_iff {p q : Fin 2 → ℤ} :
    (SimpleGraph.digitalGridGraph 2 2).Adj p q ↔
      (p 0 ≠ q 0 ∨ p 1 ≠ q 1) ∧
        (-1 ≤ p 0 - q 0 ∧ p 0 - q 0 ≤ 1) ∧ (-1 ≤ p 1 - q 1 ∧ p 1 - q 1 ≤ 1) := by
  rw [SimpleGraph.digitalGridGraph_adj_iff_coords]
  have hne : p ≠ q ↔ p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
    rw [ne_eq, funext_iff, Fin.forall_fin_two]
    tauto
  have hcard : (Finset.univ.filter fun i : Fin 2 ↦ p i ≠ q i).card ≤ 2 :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hc : (∀ i : Fin 2, p i = q i ∨ |p i - q i| = 1) ↔
      (-1 ≤ p 0 - q 0 ∧ p 0 - q 0 ≤ 1) ∧ (-1 ≤ p 1 - q 1 ∧ p 1 - q 1 ≤ 1) := by
    rw [Fin.forall_fin_two]
    simp only [Fin.isValue, abs_eq zero_le_one]
    constructor
    · rintro ⟨h0 | h0 | h0, h1 | h1 | h1⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
    · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
      constructor <;> omega
  rw [hne, hc]
  exact ⟨fun ⟨hpq, _, hle⟩ ↦ ⟨hpq, hle⟩, fun ⟨hpq, hle⟩ ↦ ⟨hpq, hcard, hle⟩⟩

private lemma no_sc5_case_one_one {w : Fin 5 → (Fin 2 → ℤ)}
    (hw : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 5 w)
    (hw0 : w 0 = 0) (hw10 : w 1 0 = 1) (hw11 : w 1 1 = 1) (hw40 : w 4 0 = -1) : False := by
  have hadj04 : (SimpleGraph.digitalGridGraph 2 2).Adj (w 0) (w 4) :=
    (hw.2.2 0 4).mpr (by decide)
  have hadj12 : (SimpleGraph.digitalGridGraph 2 2).Adj (w 1) (w 2) :=
    (hw.2.2 1 2).mpr (by decide)
  have hadj23 : (SimpleGraph.digitalGridGraph 2 2).Adj (w 2) (w 3) :=
    (hw.2.2 2 3).mpr (by decide)
  have hadj34 : (SimpleGraph.digitalGridGraph 2 2).Adj (w 3) (w 4) :=
    (hw.2.2 3 4).mpr (by decide)
  have hna02 : ¬ (SimpleGraph.digitalGridGraph 2 2).Adj (w 0) (w 2) := by
    rw [hw.2.2 0 2]; decide
  have hna03 : ¬ (SimpleGraph.digitalGridGraph 2 2).Adj (w 0) (w 3) := by
    rw [hw.2.2 0 3]; decide
  have hna13 : ¬ (SimpleGraph.digitalGridGraph 2 2).Adj (w 1) (w 3) := by
    rw [hw.2.2 1 3]; decide
  have hna24 : ¬ (SimpleGraph.digitalGridGraph 2 2).Adj (w 2) (w 4) := by
    rw [hw.2.2 2 4]; decide
  have hne02 : w 0 ≠ w 2 := hw.2.1.ne (by decide)
  have hne03 : w 0 ≠ w 3 := hw.2.1.ne (by decide)
  have hne13 : w 1 ≠ w 3 := hw.2.1.ne (by decide)
  have hne24 : w 2 ≠ w 4 := hw.2.1.ne (by decide)
  rw [digitalGridGraph_two_two_adj_iff] at hadj04 hadj12 hadj23 hadj34 hna02 hna03 hna13 hna24
  rw [ne_eq, funext_iff, Fin.forall_fin_two] at hne02 hne03 hne13 hne24
  simp only [Fin.isValue, hw0, Pi.zero_apply, hw10, hw11, hw40] at *
  omega

/-- **Non-existence of $SC_8^{2, 5}$ in the plane**: the planar $8$-adjacency graph
`SimpleGraph.digitalGridGraph 2 2` contains no simple closed $5$-curve. -/
theorem not_exists_isSimpleClosedCurve_digitalGridGraph_two_two_five :
    ¬ ∃ s : Fin 5 → (Fin 2 → ℤ), (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 5 s := by
  rintro ⟨s, hs⟩
  let y := SimpleGraph.digitalGridTranslateIso 2 (-s 0) ∘ s
  have hy : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 5 y :=
    isSimpleClosedCurve_comp_iso (SimpleGraph.digitalGridTranslateIso 2 (-s 0)) hs
  have hy0 : y 0 = 0 := by
    simp [y]
  let y₁ := if 0 ≤ y 1 0 then y else digitalGridFlipCoordIso 2 0 ∘ y
  have hy₁ : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 5 y₁ := by
    by_cases h : 0 ≤ y 1 0
    · simpa [y₁, h] using hy
    · simpa [y₁, h] using isSimpleClosedCurve_comp_iso (digitalGridFlipCoordIso 2 0) hy
  have hy₁0 : y₁ 0 = 0 := by
    by_cases h : 0 ≤ y 1 0
    · simp [y₁, h, hy0]
    · ext k
      by_cases hk : k = 0 <;> simp [y₁, h, digitalGridFlipCoordIso, hy0, hk]
  have hy₁_ge0 : 0 ≤ y₁ 1 0 := by
    by_cases h : 0 ≤ y 1 0
    · simp [y₁, h]
    · simp only [y₁, h, ↓reduceIte, Function.comp_apply, digitalGridFlipCoordIso,
        RelIso.coe_fn_mk, Equiv.coe_fn_mk, Function.update_self]
      omega
  let y₂ := if 0 ≤ y₁ 1 1 then y₁ else digitalGridFlipCoordIso 2 1 ∘ y₁
  have hy₂ : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 5 y₂ := by
    by_cases h : 0 ≤ y₁ 1 1
    · simpa [y₂, h] using hy₁
    · simpa [y₂, h] using isSimpleClosedCurve_comp_iso (digitalGridFlipCoordIso 2 1) hy₁
  have hy₂0 : y₂ 0 = 0 := by
    by_cases h : 0 ≤ y₁ 1 1
    · simp [y₂, h, hy₁0]
    · ext k
      by_cases hk : k = 1 <;> simp [y₂, h, digitalGridFlipCoordIso, hy₁0, hk]
  have hy₂_ge0 : 0 ≤ y₂ 1 0 := by
    by_cases h : 0 ≤ y₁ 1 1
    · simp [y₂, h, hy₁_ge0]
    · simp [y₂, h, digitalGridFlipCoordIso, hy₁_ge0]
  have hy₂_ge1 : 0 ≤ y₂ 1 1 := by
    by_cases h : 0 ≤ y₁ 1 1
    · simp [y₂, h]
    · simp only [y₂, h, ↓reduceIte, Function.comp_apply, digitalGridFlipCoordIso,
        RelIso.coe_fn_mk, Equiv.coe_fn_mk, Function.update_self]
      omega
  let z := if y₂ 1 1 ≤ y₂ 1 0 then y₂
    else SimpleGraph.digitalGridSwapCoordIso 2 (Equiv.swap 0 1) ∘ y₂
  have hz : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 5 z := by
    by_cases h : y₂ 1 1 ≤ y₂ 1 0
    · simpa [z, h] using hy₂
    · simpa [z, h] using
        isSimpleClosedCurve_comp_iso (SimpleGraph.digitalGridSwapCoordIso 2 (Equiv.swap 0 1)) hy₂
  have hz0 : z 0 = 0 := by
    by_cases h : y₂ 1 1 ≤ y₂ 1 0
    · simp [z, h, hy₂0]
    · ext k
      simp [z, h, hy₂0]
  have hz_ord : 0 ≤ z 1 0 ∧ 0 ≤ z 1 1 ∧ z 1 1 ≤ z 1 0 := by
    by_cases h : y₂ 1 1 ≤ y₂ 1 0
    · simp [z, h, hy₂_ge0, hy₂_ge1]
    · simp [z, h, hy₂_ge0, hy₂_ge1]
      omega
  have hadj01 : (SimpleGraph.digitalGridGraph 2 2).Adj (z 0) (z 1) :=
    (hz.2.2 0 1).mpr (by decide)
  rw [digitalGridGraph_two_two_adj_iff, hz0] at hadj01
  simp only [Pi.zero_apply, zero_sub] at hadj01
  have hz1_cases : z 1 0 = 1 ∧ (z 1 1 = 0 ∨ z 1 1 = 1) := by omega
  rcases hz1_cases with ⟨hz10, hz11 | hz11⟩
  · have hadj04 : (SimpleGraph.digitalGridGraph 2 2).Adj (z 0) (z 4) :=
      (hz.2.2 0 4).mpr (by decide)
    have hadj12 : (SimpleGraph.digitalGridGraph 2 2).Adj (z 1) (z 2) :=
      (hz.2.2 1 2).mpr (by decide)
    have hadj23 : (SimpleGraph.digitalGridGraph 2 2).Adj (z 2) (z 3) :=
      (hz.2.2 2 3).mpr (by decide)
    have hadj34 : (SimpleGraph.digitalGridGraph 2 2).Adj (z 3) (z 4) :=
      (hz.2.2 3 4).mpr (by decide)
    have hna02 : ¬ (SimpleGraph.digitalGridGraph 2 2).Adj (z 0) (z 2) := by
      rw [hz.2.2 0 2]; decide
    have hna14 : ¬ (SimpleGraph.digitalGridGraph 2 2).Adj (z 1) (z 4) := by
      rw [hz.2.2 1 4]; decide
    have hne02 : z 0 ≠ z 2 := hz.2.1.ne (by decide)
    have hne14 : z 1 ≠ z 4 := hz.2.1.ne (by decide)
    rw [digitalGridGraph_two_two_adj_iff] at hadj04 hadj12 hadj23 hadj34 hna02 hna14
    rw [ne_eq, funext_iff, Fin.forall_fin_two] at hne02 hne14
    simp only [Fin.isValue, hz0, Pi.zero_apply, hz10, hz11] at *
    omega
  · have hadj04 : (SimpleGraph.digitalGridGraph 2 2).Adj (z 0) (z 4) :=
      (hz.2.2 0 4).mpr (by decide)
    have hna14 : ¬ (SimpleGraph.digitalGridGraph 2 2).Adj (z 1) (z 4) := by
      rw [hz.2.2 1 4]; decide
    have hne14 : z 1 ≠ z 4 := hz.2.1.ne (by decide)
    rw [digitalGridGraph_two_two_adj_iff] at hadj04 hna14
    rw [ne_eq, funext_iff, Fin.forall_fin_two] at hne14
    simp only [Fin.isValue, hz0, Pi.zero_apply, hz10, hz11] at hadj04 hna14 hne14
    have hz4_cases : z 4 0 = -1 ∨ z 4 1 = -1 := by omega
    rcases hz4_cases with hz40 | hz41
    · exact no_sc5_case_one_one hz hz0 hz10 hz11 hz40
    · let w := SimpleGraph.digitalGridSwapCoordIso 2 (Equiv.swap 0 1) ∘ z
      have hw : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 5 w :=
        isSimpleClosedCurve_comp_iso (SimpleGraph.digitalGridSwapCoordIso 2 (Equiv.swap 0 1)) hz
      have hw0 : w 0 = 0 := by ext k; simp [w, hz0]
      have hw10 : w 1 0 = 1 := by simp [w, hz11]
      have hw11 : w 1 1 = 1 := by simp [w, hz10]
      have hw40 : w 4 0 = -1 := by simp [w, hz41]
      exact no_sc5_case_one_one hw hw0 hw10 hw11 hw40

/-! ### 5. Concrete Categorical and Non-Iso Witnesses -/

/-- Concrete pointed digital image on the $3$-dimensional $5$-cycle `scFiveCycle3D`. -/
def scFiveCycle3DPointed : PointedDigitalImage where
  image := DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl
    scFiveCycle3D
  basepoint := ⟨scFiveCycle3D 0, 0, rfl⟩

/-- Concrete digital image pair `(SC_8^{2,6}, {z₀})` on the planar $6$-cycle `scSixCycle2D`. -/
def scSixCycle2DPair : DigitalImagePair where
  image := DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl
    scSixCycle2D
  sub := {⟨scSixCycle2D 0, 0, rfl⟩}

/-- The pointed $3$-dimensional $5$-cycle `scFiveCycle3DPointed` is not pointed digitally
contractible. -/
theorem not_isPointedDigitalContractible_scFiveCycle3DPointed :
    ¬ scFiveCycle3DPointed.image.graph.IsPointedBoxerContractible
        scFiveCycle3DPointed.basepoint :=
  not_isPointedDigitalContractible_scFiveCycle3D scFiveCycle3DPointed.basepoint

/-- The basepoint singleton `scSixCycle2DPair.sub` is not a strong digital deformation retract of
`scSixCycle2DPair.image.graph`. -/
theorem not_isStrongDigitalDeformationRetract_scSixCycle2DPair :
    ¬ scSixCycle2DPair.image.graph.IsStrongDigitalDeformationRetract scSixCycle2DPair.sub := by
  rw [SimpleGraph.isStrongDigitalDeformationRetract_iff]
  rintro ⟨r, _, _, hrel⟩
  have hconst : (Subtype.val ∘ r : scSixCycle2DPair.image.carrier →
      scSixCycle2DPair.image.carrier) = fun _ ↦ ⟨scSixCycle2D 0, 0, rfl⟩ := by
    funext x
    have hx : (r x).1 ∈ ({⟨scSixCycle2D 0, 0, rfl⟩} : Set scSixCycle2DPair.image.carrier) :=
      (r x).2
    rw [Set.mem_singleton_iff] at hx
    exact hx
  have hpt : scSixCycle2DPair.image.graph.IsPointedBoxerContractible
      ⟨scSixCycle2D 0, 0, rfl⟩ := by
    rw [SimpleGraph.isPointedBoxerContractible_iff]
    have hsym := hrel.symm
    rw [hconst] at hsym
    exact hsym
  exact not_isPointedDigitalContractible_scSixCycle2D ⟨scSixCycle2D 0, 0, rfl⟩ hpt

/-- The wrapping morphism onto `scSixCycle2D` is a radius-`2` local digital isomorphism that is
not an isomorphism in `DigitalImage` ($\mathrm{DTC}$). -/
theorem not_isIso_ofSimpleClosedCurveWrap_scSixCycle2D :
    ¬ CategoryTheory.IsIso (DigitalImage.ofSimpleClosedCurveWrap
        (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl isSimpleClosedCurve_scSixCycle2D) := by
  intro hiso
  rw [DigitalImage.isIso_iff_isDigitalIso, DigitalImage.ofSimpleClosedCurve_graph] at hiso
  have hcomp := hiso.comp
    (PaperLib.SimpleGraph.Digital.isDigitalIso_of_iso DigitalImage.intLineGraphEquiv.symm)
  have heq : ((DigitalImage.ofSimpleClosedCurveWrap (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
      le_rfl isSimpleClosedCurve_scSixCycle2D :
        DigitalImage.intLine.carrier → Set.range scSixCycle2D) ∘
        ⇑DigitalImage.intLineGraphEquiv.symm) = SimpleGraph.cycleWrapMap scSixCycle2D := by
    funext z
    apply Subtype.ext
    rfl
  rw [heq] at hcomp
  have hcycle :=
    (PaperLib.SimpleGraph.Digital.isDigitalIso_of_iso
      isSimpleClosedCurve_scSixCycle2D.isoCycleGraph).comp hcomp
  have hc6 : ⇑isSimpleClosedCurve_scSixCycle2D.isoCycleGraph ∘
      SimpleGraph.cycleWrapMap scSixCycle2D = SimpleGraph.intCycleWrapMap 6 := by
    funext z
    exact isSimpleClosedCurve_scSixCycle2D.isoCycleGraph_apply_self _ _
  rw [hc6] at hcycle
  exact SimpleGraph.not_isDigitalIso_intCycleWrapMap 6 hcycle

end LatticeCycles

end DigitalTopology
