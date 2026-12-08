/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.MatrixFactorization.Singularity.Orlov
public import TauCeti.Algebra.Homology.TotallyAcyclic.Abelian.Triangulated
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.Triangulated

/-!
# Triangulated Structure of Chen's, Buchweitz's, and Orlov's Singularity Functors

For an abelian category `C` admitting a derived category, Chen's functor
`CategoryTheory.GorensteinProjective.toSingularityCategory C` maps Happel's projective stable
category of Gorenstein-projective objects of `C` fully faithfully into the singularity category
`D_sg(C) = Dᵇ(C) / Perf(C)`. Building on the upstream triangulated structure in
`TauCeti.Algebra.Homology.TotallyAcyclic.Abelian.Triangulated`, this module records functorial
short-exact triangles in `TauCeti.SingularityCategory C`, upgrades bundled equivalences of Chen's
functor to triangle equivalences, and specializes the result to the module-level Chen–Buchweitz
equivalence and Orlov's matrix factorization singularity equivalences.

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.ShortComplex.ShortExact.boundedSingleTriangleMap`, `singularityTriangle`,
  `singularityTriangleMap`: functorial short-exact triangles in `DerivedCategory.Bounded C` and
  `TauCeti.SingularityCategory C`.
* `PaperLib.GorensteinProjectiveModuleCat.toSingularityCategoryCommShift`,
  `TauCeti.GorensteinProjectiveModuleCat.singularityEquivalenceInverseCommShift`: `ℤ`-shift
  compatibility for the module-level Chen functor and the quasi-inverse of Buchweitz's equivalence.
* `TauCeti.MatrixFactorization.HomotopyCategory.toSingularityCategoryCommShift`,
  `orlovSingularityEquivalenceInverseCommShift`,
  `orlovSingularityEquivalenceOfGlobalDimensionLEInverseCommShift`,
  `orlovSingularityEquivalenceOfIsRegularLocalRingInverseCommShift`: `ℤ`-shift compatibility for
  Orlov's singularity functor and its quasi-inverses.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.singularityTriangle_distinguished`,
  `singularityTriangle_mor₃_naturality`, `isIso_singularityTriangle_mor₃_of_projective`:
  distinguishedness, naturality, and projective middle-term isomorphism of the short-exact
  connecting morphism in `TauCeti.SingularityCategory C`.
* `CategoryTheory.GorensteinProjective.suspensionPresentation_shortExact`,
  `toSingularityCategoryCommShift_iso_one`,
  `toSingularityCategory_asEquivalence_isTriangulated`: degree-`1` shift compatibility and
  bundled triangle equivalence for Chen's functor on any abelian category.
* `PaperLib.GorensteinProjectiveModuleCat.toSingularityCategory_isTriangulated`,
  `TauCeti.GorensteinProjectiveModuleCat.singularityEquivalence_isTriangulated`: triangulated
  Chen–Buchweitz functor and equivalence on finitely generated Gorenstein-projective modules.
* `TauCeti.MatrixFactorization.HomotopyCategory.toSingularityCategory_isTriangulated`,
  `orlovSingularityEquivalence_isTriangulated`,
  `orlovSingularityEquivalenceOfGlobalDimensionLE_isTriangulated`,
  `orlovSingularityEquivalenceOfIsRegularLocalRing_isTriangulated`: triangulated Orlov singularity
  functor and equivalences for matrix factorizations.

## References

* R.-O. Buchweitz, *Maximal Cohen–Macaulay Modules and Tate-Cohomology Over Gorenstein Rings*,
  unpublished manuscript, 1986.
* X.-W. Chen, *The singularity category of an algebra with radical square zero*,
  Doc. Math. **16** (2011), 921–936, `doi:10.4171/dm/356`.
* D. Eisenbud, *Homological Algebra on a Complete Intersection, with an Application to Group
  Representations*, Trans. Amer. Math. Soc. **260** (1980), 35–64,
  `doi:10.1090/s0002-9947-1980-0570778-7`.
* D. Happel, *Triangulated Categories in the Representation Theory of Finite Dimensional Algebras*,
  London Mathematical Society Lecture Note Series **119**, Cambridge University Press, 1988.
* G. J. Leuschke and R. Wiegand, *Cohen–Macaulay Representations*, Mathematical Surveys and
  Monographs **181**, American Mathematical Society, Providence, RI, 2012,
  `doi:10.1090/surv/181`.
* D. Orlov, *Triangulated categories of singularities and D-branes in Landau–Ginzburg models*,
  Proc. Steklov Inst. Math. **246** (2004), 227–248.

## Tags

Gorenstein projective, singularity category, triangulated functor, Chen functor, Buchweitz
equivalence, Orlov equivalence, matrix factorization
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti

universe w' w v u

/-! ### 1. Functorial short-exact triangles in `DerivedCategory.Bounded` and
`SingularityCategory` -/

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

private theorem map_boundedSingleTriangle_mor₃_comp_commShiftIso
    {S : ShortComplex C} (hS : S.ShortExact) :
    DerivedCategory.Bounded.ι.map hS.boundedSingleTriangle.mor₃ ≫
        (DerivedCategory.Bounded.ι.commShiftIso (1 : ℤ)).hom.app
          ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).obj S.X₁) = hS.singleδ := by
  rw [boundedSingleTriangle_mor₃]
  change (hS.singleδ ≫ _) ≫ _ = hS.singleδ
  rw [Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

/-- The morphism between bounded single triangles in `DerivedCategory.Bounded C` induced by a
morphism `f : S₁ ⟶ S₂` of short exact sequences in `C`. -/
def boundedSingleTriangleMap {S₁ S₂ : ShortComplex C} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    (f : S₁ ⟶ S₂) :
    h₁.boundedSingleTriangle ⟶ h₂.boundedSingleTriangle where
  hom₁ := (TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₁
  hom₂ := (TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₂
  hom₃ := (TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₃
  comm₁ := by simp [← Functor.map_comp, f.comm₁₂]
  comm₂ := by simp [← Functor.map_comp, f.comm₂₃]
  comm₃ := by
    apply DerivedCategory.Bounded.ι.map_injective
    rw [← cancel_mono ((DerivedCategory.Bounded.ι.commShiftIso (1 : ℤ)).hom.app
      ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).obj S₂.X₁))]
    have hnat := ((DerivedCategory.Bounded.ι.commShiftIso (1 : ℤ)).hom.naturality
      ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₁))
    simp only [Functor.comp_map] at hnat
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hnat,
      reassoc_of% map_boundedSingleTriangle_mor₃_comp_commShiftIso h₁,
      map_boundedSingleTriangle_mor₃_comp_commShiftIso h₂]
    exact (singleTriangle.map h₁ h₂ f).comm₃

/-- First component of `boundedSingleTriangleMap`. -/
@[simp]
theorem boundedSingleTriangleMap_hom₁ {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    (boundedSingleTriangleMap h₁ h₂ f).hom₁ =
      (TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₁ := (rfl)

/-- Second component of `boundedSingleTriangleMap`. -/
@[simp]
theorem boundedSingleTriangleMap_hom₂ {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    (boundedSingleTriangleMap h₁ h₂ f).hom₂ =
      (TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₂ := (rfl)

/-- Third component of `boundedSingleTriangleMap`. -/
@[simp]
theorem boundedSingleTriangleMap_hom₃ {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    (boundedSingleTriangleMap h₁ h₂ f).hom₃ =
      (TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₃ := (rfl)

/-- The triangle in `TauCeti.SingularityCategory C` associated to a short exact sequence `S` in
`C`, obtained by applying `SingularityCategory.Q C` to `hS.boundedSingleTriangle`. -/
@[expose, implicit_reducible, simps! obj₁ obj₂ obj₃ mor₁ mor₂]
def singularityTriangle {S : ShortComplex C} (hS : S.ShortExact) :
    Triangle (TauCeti.SingularityCategory.{w} C) :=
  (TauCeti.SingularityCategory.Q C).mapTriangle.obj hS.boundedSingleTriangle

/-- Definitional unfolding of `singularityTriangle` as the image of `boundedSingleTriangle` under
`SingularityCategory.Q C`. -/
theorem singularityTriangle_def {S : ShortComplex C} (hS : S.ShortExact) :
    hS.singularityTriangle =
      (TauCeti.SingularityCategory.Q C).mapTriangle.obj hS.boundedSingleTriangle := rfl

/-- Explicit formula for the connecting morphism of `hS.singularityTriangle`. -/
theorem singularityTriangle_mor₃ {S : ShortComplex C} (hS : S.ShortExact) :
    hS.singularityTriangle.mor₃ =
      (TauCeti.SingularityCategory.Q C).map hS.boundedSingleTriangle.mor₃ ≫
        ((TauCeti.SingularityCategory.Q C).commShiftIso (1 : ℤ)).hom.app
          ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).obj S.X₁) := rfl

/-- The triangle `hS.singularityTriangle` of a short exact sequence in `C` is distinguished in
`TauCeti.SingularityCategory C`. -/
theorem singularityTriangle_distinguished {S : ShortComplex C} (hS : S.ShortExact) :
    hS.singularityTriangle ∈ distTriang (TauCeti.SingularityCategory.{w} C) :=
  (TauCeti.SingularityCategory.Q C).map_distinguished _ hS.boundedSingleTriangle_distinguished

/-- The morphism of triangles `h₁.singularityTriangle ⟶ h₂.singularityTriangle` induced by a
morphism `f : S₁ ⟶ S₂` of short exact sequences in `C`. -/
def singularityTriangleMap {S₁ S₂ : ShortComplex C} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    (f : S₁ ⟶ S₂) :
    h₁.singularityTriangle ⟶ h₂.singularityTriangle :=
  (TauCeti.SingularityCategory.Q C).mapTriangle.map (boundedSingleTriangleMap h₁ h₂ f)

/-- First component of `singularityTriangleMap`. -/
@[simp]
theorem singularityTriangleMap_hom₁ {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    (singularityTriangleMap h₁ h₂ f).hom₁ =
      (TauCeti.SingularityCategory.Q C).map
        ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₁) := (rfl)

/-- Second component of `singularityTriangleMap`. -/
@[simp]
theorem singularityTriangleMap_hom₂ {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    (singularityTriangleMap h₁ h₂ f).hom₂ =
      (TauCeti.SingularityCategory.Q C).map
        ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₂) := (rfl)

/-- Third component of `singularityTriangleMap`. -/
@[simp]
theorem singularityTriangleMap_hom₃ {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    (singularityTriangleMap h₁ h₂ f).hom₃ =
      (TauCeti.SingularityCategory.Q C).map
        ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₃) := (rfl)

/-- Naturality of the connecting morphism `singularityTriangle.mor₃` with respect to morphisms of
short exact sequences in `C`. -/
@[reassoc]
theorem singularityTriangle_mor₃_naturality {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    h₁.singularityTriangle.mor₃ ≫
        ((TauCeti.SingularityCategory.Q C).map
          ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₁))⟦(1 : ℤ)⟧' =
      (TauCeti.SingularityCategory.Q C).map
          ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₃) ≫
        h₂.singularityTriangle.mor₃ :=
  (singularityTriangleMap h₁ h₂ f).comm₃

/-- If the middle term of a short exact sequence `S` in `C` is projective, then the connecting
morphism `hS.singularityTriangle.mor₃` is an isomorphism in `TauCeti.SingularityCategory C`. -/
theorem isIso_singularityTriangle_mor₃_of_projective {S : ShortComplex C} (hS : S.ShortExact)
    (hP : Projective S.X₂) : IsIso hS.singularityTriangle.mor₃ :=
  (Triangle.isZero₂_iff_isIso₃ _ hS.singularityTriangle_distinguished).1
    (TauCeti.SingularityCategory.isZero_Q_obj_singleFunctor_obj hP)

end CategoryTheory.ShortComplex.ShortExact

/-! ### 2. Triangulatedness of Chen's functor on an arbitrary abelian category -/

namespace CategoryTheory.GorensteinProjective

section Abelian

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The short exact sequence in `C` underlying the chosen suspension presentation of a
Gorenstein-projective object `X`. -/
theorem suspensionPresentation_shortExact (X : GorensteinProjective C) :
    let P := (exactStructure_isFrobenius (C := C)).suspensionPresentation X
    ((ShortComplex.mk P.i P.p P.zero).map (isGorensteinProjective C).ι).ShortExact :=
  (exactStructure_conflation_iff _).1
    ((exactStructure_isFrobenius (C := C)).suspensionPresentation X).conflation

end Abelian

section Derived

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- In degree `1`, the shift compatibility `toSingularityCategoryCommShift` recovers the suspension
comparison `stableSuspensionCompToSingularityCategoryIso`. -/
theorem toSingularityCategoryCommShift_iso_one :
    let := (exactStructure_isFrobenius (C := C)).stableHasShift
    let := toSingularityCategoryCommShift.{w} C
    (toSingularityCategory.{w} C).commShiftIso (1 : ℤ) =
      Functor.isoWhiskerRight (exactStructure_isFrobenius (C := C)).stableShiftFunctorOneIso
        (toSingularityCategory.{w} C) ≪≫
        stableSuspensionCompToSingularityCategoryIso.{w} C := by
  let := (exactStructure_isFrobenius (C := C)).stableHasShift
  let := toSingularityCategoryCommShift.{w} C
  ext X
  exact toSingularityCategory_commShiftIso_one_hom_app X

/-- Whenever Chen's functor `toSingularityCategory C` is an equivalence, its bundled equivalence
`(toSingularityCategory C).asEquivalence` is a triangle equivalence. -/
theorem toSingularityCategory_asEquivalence_isTriangulated
    [(toSingularityCategory.{w} C).IsEquivalence] :
    let := (exactStructure_isFrobenius (C := C)).stableHasShift
    let := (exactStructure_isFrobenius (C := C)).stableShiftFunctor_additive
    let := (exactStructure_isFrobenius (C := C)).stablePretriangulated
    let : (toSingularityCategory.{w} C).asEquivalence.functor.CommShift ℤ :=
      toSingularityCategoryCommShift.{w} C
    let := (toSingularityCategory.{w} C).asEquivalence.commShiftInverse ℤ
    let := (toSingularityCategory.{w} C).asEquivalence.commShift_of_functor ℤ
    (toSingularityCategory.{w} C).asEquivalence.IsTriangulated :=
  let := (exactStructure_isFrobenius (C := C)).stableHasShift
  let := (exactStructure_isFrobenius (C := C)).stableShiftFunctor_additive
  let := (exactStructure_isFrobenius (C := C)).stablePretriangulated
  let : (toSingularityCategory.{w} C).asEquivalence.functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w} C
  let := (toSingularityCategory.{w} C).asEquivalence.commShiftInverse ℤ
  let := (toSingularityCategory.{w} C).asEquivalence.commShift_of_functor ℤ
  Equivalence.IsTriangulated.mk' _ (toSingularityCategory_isTriangulated.{w} (C := C))

end Derived

end CategoryTheory.GorensteinProjective

/-! ### 3. Specialization to `GorensteinProjectiveModuleCat` -/

namespace PaperLib.GorensteinProjectiveModuleCat

section Noetherian

open TauCeti.GorensteinProjectiveModuleCat

variable (A : Type u) [Ring A] [IsNoetherianRing A]
  [HasDerivedCategory.{w} (FGModuleCat.{u} A)]

/-- Compatibility of `GorensteinProjectiveModuleCat.toSingularityCategory A` with Happel's
`ℤ`-shift on the stable category and the triangulated shift on
`ModuleCat.SingularityCategory A`. -/
@[instance_reducible]
def toSingularityCategoryCommShift :
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
    (toSingularityCategory.{w, u} A).CommShift ℤ :=
  TauCeti.GorensteinProjectiveModuleCat.toSingularityCategoryCommShift.{w, u} A

/-- **Chen's functor on `GorensteinProjectiveModuleCat` is triangulated** for any left Noetherian
ring `A`. -/
theorem toSingularityCategory_isTriangulated :
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableShiftFunctor_additive
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stablePretriangulated
    let := toSingularityCategoryCommShift.{w} A
    (toSingularityCategory.{w, u} A).IsTriangulated :=
  TauCeti.GorensteinProjectiveModuleCat.toSingularityCategory_isTriangulated.{w, u} A

end Noetherian

end PaperLib.GorensteinProjectiveModuleCat

namespace TauCeti.GorensteinProjectiveModuleCat

section IwanagaGorenstein

variable (A : Type u) [Ring A] [IsIwanagaGorenstein A]
  [HasDerivedCategory.{w} (FGModuleCat.{u} A)]

/-- Compatibility of `(singularityEquivalence A).inverse` with the `ℤ`-shifts on
`ModuleCat.SingularityCategory A` and `(exactStructure A).ProjectiveStableCategory`. -/
@[instance_reducible]
def singularityEquivalenceInverseCommShift :
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
    (singularityEquivalence.{w} A).inverse.CommShift ℤ :=
  let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
  let : (singularityEquivalence.{w} A).functor.CommShift ℤ :=
    PaperLib.GorensteinProjectiveModuleCat.toSingularityCategoryCommShift.{w} A
  (singularityEquivalence.{w} A).commShiftInverse ℤ

/-- **Buchweitz's triangle equivalence**: over an Iwanaga–Gorenstein ring `A`,
`GorensteinProjectiveModuleCat.singularityEquivalence A` is a triangle equivalence between Happel's
stable category and `ModuleCat.SingularityCategory A`. -/
theorem singularityEquivalence_isTriangulated :
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableShiftFunctor_additive
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stablePretriangulated
    let : (singularityEquivalence.{w} A).functor.CommShift ℤ :=
      PaperLib.GorensteinProjectiveModuleCat.toSingularityCategoryCommShift.{w} A
    let := singularityEquivalenceInverseCommShift.{w} A
    let := (singularityEquivalence.{w} A).commShift_of_functor ℤ
    (singularityEquivalence.{w} A).IsTriangulated :=
  let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
  let := (exactStructure_isFrobenius.{u, u} (A := A)).stableShiftFunctor_additive
  let := (exactStructure_isFrobenius.{u, u} (A := A)).stablePretriangulated
  let : (singularityEquivalence.{w} A).functor.CommShift ℤ :=
    PaperLib.GorensteinProjectiveModuleCat.toSingularityCategoryCommShift.{w} A
  let := singularityEquivalenceInverseCommShift.{w} A
  let := (singularityEquivalence.{w} A).commShift_of_functor ℤ
  Equivalence.IsTriangulated.mk' _
    (PaperLib.GorensteinProjectiveModuleCat.toSingularityCategory_isTriangulated.{w} A)

end IwanagaGorenstein

end TauCeti.GorensteinProjectiveModuleCat

/-! ### 4. Specialization to `MatrixFactorization.HomotopyCategory` and Orlov's equivalences -/

namespace TauCeti.MatrixFactorization.HomotopyCategory

section General

variable {S : Type u} [CommRing S] {w : S} [IsNoetherianRing (S ⧸ Ideal.span {w})]
  [HasDerivedCategory.{w'} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]

/-- Compatibility of Orlov's singularity functor `HomotopyCategory.toSingularityCategory hw` with
the parity `ℤ`-shift on `HomotopyCategory` and the triangulated shift on
`ModuleCat.SingularityCategory (S ⧸ Ideal.span {w})`. -/
@[instance_reducible]
def toSingularityCategoryCommShift (hw : w ∈ nonZeroDivisors S) :
    (toSingularityCategory.{w'} hw).CommShift ℤ :=
  let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
    (A := S ⧸ Ideal.span {w})).stableHasShift
  let := quotientGorensteinProjectiveStableCokernelCommShift hw
  let := PaperLib.GorensteinProjectiveModuleCat.toSingularityCategoryCommShift.{w'}
    (S ⧸ Ideal.span {w})
  Functor.CommShift.comp (quotientGorensteinProjectiveStableCokernel hw)
    (GorensteinProjectiveModuleCat.toSingularityCategory.{w', u} (S ⧸ Ideal.span {w}))

/-- **Orlov's singularity functor is a triangle functor**: for a commutative ring `S`, a
non-zerodivisor `w : S` with `S ⧸ Ideal.span {w}` Noetherian, `toSingularityCategory hw` preserves
distinguished triangles. -/
theorem toSingularityCategory_isTriangulated (hw : w ∈ nonZeroDivisors S) :
    let := toSingularityCategoryCommShift.{w'} hw
    (toSingularityCategory.{w'} hw).IsTriangulated := by
  let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
    (A := S ⧸ Ideal.span {w})).stableHasShift
  let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
    (A := S ⧸ Ideal.span {w})).stableShiftFunctor_additive
  let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
    (A := S ⧸ Ideal.span {w})).stablePretriangulated
  let := quotientGorensteinProjectiveStableCokernelCommShift hw
  let := PaperLib.GorensteinProjectiveModuleCat.toSingularityCategoryCommShift.{w'}
    (S ⧸ Ideal.span {w})
  have := quotientGorensteinProjectiveStableCokernel_isTriangulated hw
  have := PaperLib.GorensteinProjectiveModuleCat.toSingularityCategory_isTriangulated.{w'}
    (S ⧸ Ideal.span {w})
  exact inferInstanceAs ((quotientGorensteinProjectiveStableCokernel hw) ⋙
    GorensteinProjectiveModuleCat.toSingularityCategory.{w', u} (S ⧸ Ideal.span {w})).IsTriangulated

end General

section IwanagaGorenstein

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {w : S}
  [IsIwanagaGorenstein (S ⧸ Ideal.span {w})]
  [HasDerivedCategory.{w'} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]

/-- Shift compatibility for `(orlovSingularityEquivalence hw d hd).inverse`. -/
@[instance_reducible]
def orlovSingularityEquivalenceInverseCommShift (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (orlovSingularityEquivalence.{w'} hw d hd).inverse.CommShift ℤ :=
  let : (orlovSingularityEquivalence.{w'} hw d hd).functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w'} hw
  (orlovSingularityEquivalence.{w'} hw d hd).commShiftInverse ℤ

/-- **Orlov's triangle equivalence (Iwanaga–Gorenstein hypersurface form)**:
`orlovSingularityEquivalence hw d hd` is a triangle equivalence between `HMF(S, w)` and
`D_sg(S ⧸ Ideal.span {w})`. -/
theorem orlovSingularityEquivalence_isTriangulated (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    let : (orlovSingularityEquivalence.{w'} hw d hd).functor.CommShift ℤ :=
      toSingularityCategoryCommShift.{w'} hw
    let := orlovSingularityEquivalenceInverseCommShift.{w'} hw d hd
    let := (orlovSingularityEquivalence.{w'} hw d hd).commShift_of_functor ℤ
    (orlovSingularityEquivalence.{w'} hw d hd).IsTriangulated :=
  let : (orlovSingularityEquivalence.{w'} hw d hd).functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w'} hw
  let := orlovSingularityEquivalenceInverseCommShift.{w'} hw d hd
  let := (orlovSingularityEquivalence.{w'} hw d hd).commShift_of_functor ℤ
  Equivalence.IsTriangulated.mk' _ (toSingularityCategory_isTriangulated.{w'} hw)

/-- Shift compatibility for `(orlovSingularityEquivalenceOfGlobalDimensionLE hw d hd).inverse`. -/
@[instance_reducible]
def orlovSingularityEquivalenceOfGlobalDimensionLEInverseCommShift (hw : w ∈ nonZeroDivisors S)
    (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).inverse.CommShift ℤ :=
  let : (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w'} hw
  (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).commShiftInverse ℤ

/-- **Orlov's triangle equivalence under `globalDimension S ≤ d`**. -/
theorem orlovSingularityEquivalenceOfGlobalDimensionLE_isTriangulated (hw : w ∈ nonZeroDivisors S)
    (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    let : (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).functor.CommShift ℤ :=
      toSingularityCategoryCommShift.{w'} hw
    let := orlovSingularityEquivalenceOfGlobalDimensionLEInverseCommShift.{w'} hw d hd
    let := (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).commShift_of_functor ℤ
    (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).IsTriangulated :=
  let : (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w'} hw
  let := orlovSingularityEquivalenceOfGlobalDimensionLEInverseCommShift.{w'} hw d hd
  let := (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).commShift_of_functor ℤ
  Equivalence.IsTriangulated.mk' _ (toSingularityCategory_isTriangulated.{w'} hw)

end IwanagaGorenstein

section RegularLocal

variable {S : Type u} [CommRing S] [IsRegularLocalRing S] {w : S}
  [HasDerivedCategory.{w'} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]

/-- Shift compatibility for `(orlovSingularityEquivalenceOfIsRegularLocalRing hw hw_unit).inverse`.
-/
@[instance_reducible]
def orlovSingularityEquivalenceOfIsRegularLocalRingInverseCommShift (hw : w ∈ nonZeroDivisors S)
    (hw_unit : ¬ IsUnit w) :
    (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).inverse.CommShift ℤ :=
  let : (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w'} hw
  (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).commShiftInverse ℤ

/-- **Orlov's triangle equivalence for regular local hypersurfaces**: for a non-unit
non-zerodivisor `w` in a regular local ring `S`,
`orlovSingularityEquivalenceOfIsRegularLocalRing hw hw_unit` is a triangle equivalence between
`HMF(S, w)` and `D_sg(S ⧸ Ideal.span {w})`. -/
theorem orlovSingularityEquivalenceOfIsRegularLocalRing_isTriangulated
    (hw : w ∈ nonZeroDivisors S) (hw_unit : ¬ IsUnit w) :
    let : (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).functor.CommShift ℤ :=
      toSingularityCategoryCommShift.{w'} hw
    let := orlovSingularityEquivalenceOfIsRegularLocalRingInverseCommShift.{w'} hw hw_unit
    let := (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).commShift_of_functor ℤ
    (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).IsTriangulated :=
  let : (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w'} hw
  let := orlovSingularityEquivalenceOfIsRegularLocalRingInverseCommShift.{w'} hw hw_unit
  let := (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).commShift_of_functor ℤ
  Equivalence.IsTriangulated.mk' _ (toSingularityCategory_isTriangulated.{w'} hw)

end RegularLocal

end TauCeti.MatrixFactorization.HomotopyCategory
