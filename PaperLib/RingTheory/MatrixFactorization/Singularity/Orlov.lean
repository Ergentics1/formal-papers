module

public import PaperLib.RingTheory.Gorenstein.MaximalCohenMacaulay
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import TauCeti.Algebra.Homology.GorensteinProjective.FGModuleCat
public import TauCeti.Algebra.Homology.TotallyAcyclic.Abelian.Singularity
public import TauCeti.CategoryTheory.Exact.Stable.Functor.Basic
public import TauCeti.CategoryTheory.Exact.Stable.Pretriangulated
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.GorensteinProjective
public import TauCeti.RingTheory.GlobalDimension

import PaperLib.RingTheory.MatrixFactorization.Singularity.EisenbudBuchweitz
import PaperLib.RingTheory.RegularLocalRing.Hypersurface
import TauCeti.Algebra.Homology.GorensteinProjective.Buchweitz
import TauCeti.Algebra.Homology.GorensteinProjective.Hypersurface
import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.FullyFaithful
import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.Resolution

/-!
# Orlov's Singularity Equivalence and Eisenbud's Maximal Cohen–Macaulay Characterization

For a left Noetherian ring $A$, this module identifies the Frobenius stable categories of
`GorensteinProjectiveModuleCat A` and `GorensteinProjective (FGModuleCat A)` via a triangulated
equivalence (`TauCeti.GorensteinProjectiveModuleCat.fgStableEquivalence`) and transports Buchweitz's
equivalence to `ModuleCat.SingularityCategory A`.

For a commutative ring $S$, $w \in \mathrm{nonZeroDivisors}(S)$, and $R = S/(w)$, composing
`HomotopyCategory.quotientGorensteinProjectiveStableCokernel hw` with Chen–Buchweitz yields Orlov's
singularity functor `HomotopyCategory.toSingularityCategory hw`, which is an equivalence when $R$ is
Iwanaga–Gorenstein and $S$ has finite global dimension, and unconditionally when
`[IsRegularLocalRing S]` and `¬ IsUnit w`. In the regular local setting, combining this with
Auslander–Bridger–Buchweitz theory (`Module.isMaximalCohenMacaulay_iff_isGorensteinProjective`)
establishes Eisenbud's characterization of maximal Cohen–Macaulay $S/(w)$-modules as reduced
cokernels of matrix factorizations.

## Main declarations

- `TauCeti.GorensteinProjectiveModuleCat.fgEquivalence`, `fgStableEquivalence`,
  `fgStableEquivalence_isTriangulated`, `singularityEquivalence`: exact-category comparison and
  Buchweitz equivalence on `GorensteinProjectiveModuleCat`.
- `TauCeti.MatrixFactorization.HomotopyCategory.toSingularityCategory`,
  `fullyFaithfulToSingularityCategory`, `orlovSingularityEquivalence`,
  `orlovSingularityEquivalenceOfGlobalDimensionLE`,
  `orlovSingularityEquivalenceOfIsRegularLocalRing`: Orlov's singularity functor and equivalences.
- `TauCeti.MatrixFactorization.isLocalRing_quotient_span_singleton_of_not_isUnit`,
  `isIwanagaGorenstein_self_of_isRegularLocalRing`,
  `isIwanagaGorenstein_quotient_span_singleton_of_isRegularLocalRing`: local and
  Iwanaga–Gorenstein hypersurface criteria for regular local rings.
- `TauCeti.MatrixFactorization.isMaximalCohenMacaulay_cokernelFunctor_obj_baseChangeFunctor_obj`,
  `isMaximalCohenMacaulay_quotientGorensteinProjectiveCokernel_obj`,
  `isMaximalCohenMacaulay_iff_exists_quotientCokernel_iso`: Eisenbud's maximal Cohen–Macaulay
  characterization over regular local rings.
-/

public section
noncomputable section

universe w u

open CategoryTheory _root_.IsLocalRing

/-! ### 1. Exact-category and singularity-category comparison on Gorenstein-projectives -/

namespace TauCeti.GorensteinProjectiveModuleCat

section Noetherian

variable (A : Type u) [Ring A] [IsNoetherianRing A]

/-- Equivalence `GorensteinProjectiveModuleCat A ≌ GorensteinProjective (FGModuleCat A)`. -/
@[expose] def fgEquivalence :
    GorensteinProjectiveModuleCat.{u} A ≌ GorensteinProjective (FGModuleCat.{u} A) where
  functor := ObjectProperty.lift _
    (ObjectProperty.lift (ModuleCat.isFG A) (IsGorensteinProjective A).ι
      (fun M ↦ (ModuleCat.isFG_iff M.obj).mpr M.property.finite))
    (fun M ↦ (FGModuleCat.isGorensteinProjective_iff _).mpr M.property)
  inverse := ObjectProperty.lift _
    ((isGorensteinProjective (FGModuleCat.{u} A)).ι ⋙ (ModuleCat.isFG A).ι)
    (fun M ↦ (FGModuleCat.isGorensteinProjective_iff M.obj).mp M.property)
  unitIso := Iso.refl _
  counitIso := Iso.refl _

variable {A} in
/-- The underlying `A`-module of `(fgEquivalence A).functor.obj M` is definitionally `M.obj`. -/
@[simp] theorem fgEquivalence_functor_obj_obj_obj (M : GorensteinProjectiveModuleCat.{u} A) :
    (((fgEquivalence A).functor.obj M).obj).obj = M.obj := rfl

variable {A} in
/-- The underlying `A`-module of `(fgEquivalence A).inverse.obj N` is definitionally
`N.obj.obj`. -/
@[simp] theorem fgEquivalence_inverse_obj_obj (N : GorensteinProjective (FGModuleCat.{u} A)) :
    ((fgEquivalence A).inverse.obj N).obj = N.obj.obj := rfl

/-- Additivity of `(fgEquivalence A).functor`. -/
instance instAdditiveFgEquivalenceFunctor : (fgEquivalence A).functor.Additive := by
  dsimp [fgEquivalence]; infer_instance

/-- Additivity of `(fgEquivalence A).inverse`. -/
instance instAdditiveFgEquivalenceInverse : (fgEquivalence A).inverse.Additive := by
  dsimp [fgEquivalence]; infer_instance

private theorem fgEquivalence_functor_isConflationExact :
    (exactStructure.{u} A).IsConflationExact
      (GorensteinProjective.exactStructure (FGModuleCat.{u} A)) (fgEquivalence A).functor where
  map_conflation hT := by
    rw [exactStructure_conflation_iff] at hT
    exact (GorensteinProjective.exactStructure_conflation_iff _).mpr
      (CategoryTheory.ShortExact.reflects_shortExact_of_faithful (ModuleCat.isFG A).ι hT)

private theorem fgEquivalence_inverse_isConflationExact :
    (GorensteinProjective.exactStructure (FGModuleCat.{u} A)).IsConflationExact
      (exactStructure.{u} A) (fgEquivalence A).inverse where
  map_conflation hT := by
    rw [GorensteinProjective.exactStructure_conflation_iff] at hT
    rw [exactStructure_conflation_iff]
    exact hT.map_of_exact (forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A))

/-- `(fgEquivalence A).functor` is stable conflation-exact. -/
theorem fgEquivalence_functor_stableConflationExact :
    StableConflationExact (exactStructure.{u} A)
      (GorensteinProjective.exactStructure (FGModuleCat.{u} A)) (fgEquivalence A).functor :=
  ExactStructure.IsConflationExact.stableConflationExact_of_equivalence
    (fgEquivalence_functor_isConflationExact A) (fgEquivalence_inverse_isConflationExact A)

/-- `(fgEquivalence A).inverse` is stable conflation-exact. -/
theorem fgEquivalence_inverse_stableConflationExact :
    StableConflationExact (GorensteinProjective.exactStructure (FGModuleCat.{u} A))
      (exactStructure.{u} A) (fgEquivalence A).inverse :=
  let _ : (fgEquivalence A).symm.functor.Additive :=
    inferInstanceAs (fgEquivalence A).inverse.Additive
  ExactStructure.IsConflationExact.stableConflationExact_of_equivalence
    (e := (fgEquivalence A).symm)
    (fgEquivalence_inverse_isConflationExact A) (fgEquivalence_functor_isConflationExact A)

/-- Canonical equivalence between the Frobenius stable categories of `Gproj` on `ModuleCat` and
`FGModuleCat`. -/
@[expose] def fgStableEquivalence :
    (exactStructure.{u} A).ProjectiveStableCategory ≌
      (GorensteinProjective.exactStructure (FGModuleCat.{u} A)).ProjectiveStableCategory :=
  StableConflationExact.stableEquivalence (fgEquivalence A)
    (fgEquivalence_functor_stableConflationExact A) (fgEquivalence_inverse_stableConflationExact A)
    (exactStructure_isFrobenius (A := A)) GorensteinProjective.exactStructure_isFrobenius

/-- The forward functor of `fgStableEquivalence A` is the stable functor induced by
`(fgEquivalence A).functor`. -/
@[simp] theorem fgStableEquivalence_functor :
    (fgStableEquivalence A).functor =
      (fgEquivalence_functor_stableConflationExact A).stableFunctor
        (exactStructure_isFrobenius (A := A)) :=
  StableConflationExact.stableEquivalence_functor _ _ _ _ _

/-- The inverse functor of `fgStableEquivalence A` is the stable functor induced by
`(fgEquivalence A).inverse`. -/
@[simp] theorem fgStableEquivalence_inverse :
    (fgStableEquivalence A).inverse =
      (fgEquivalence_inverse_stableConflationExact A).stableFunctor
        GorensteinProjective.exactStructure_isFrobenius :=
  StableConflationExact.stableEquivalence_inverse _ _ _ _ _

/-- Additivity of `(fgStableEquivalence A).functor`. -/
instance instAdditiveFgStableEquivalenceFunctor : (fgStableEquivalence A).functor.Additive := by
  rw [fgStableEquivalence_functor, StableConflationExact.stableFunctor_eq_map]; infer_instance

/-- Additivity of `(fgStableEquivalence A).inverse`. -/
instance instAdditiveFgStableEquivalenceInverse : (fgStableEquivalence A).inverse.Additive := by
  rw [fgStableEquivalence_inverse, StableConflationExact.stableFunctor_eq_map]; infer_instance

/-- Compatibility of `(fgStableEquivalence A).functor` with Happel's `ℤ`-shifts. -/
@[instance_reducible] def fgStableEquivalenceFunctorCommShift :
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
    let := (GorensteinProjective.exactStructure_isFrobenius (C := FGModuleCat.{u} A)).stableHasShift
    (fgStableEquivalence A).functor.CommShift ℤ :=
  StableConflationExact.stableEquivalenceFunctorCommShift
    (fgEquivalence_functor_stableConflationExact A) (fgEquivalence_inverse_stableConflationExact A)
    (exactStructure_isFrobenius (A := A)) GorensteinProjective.exactStructure_isFrobenius

/-- Compatibility of `(fgStableEquivalence A).inverse` with Happel's `ℤ`-shifts. -/
@[instance_reducible] def fgStableEquivalenceInverseCommShift :
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
    let := (GorensteinProjective.exactStructure_isFrobenius (C := FGModuleCat.{u} A)).stableHasShift
    (fgStableEquivalence A).inverse.CommShift ℤ :=
  StableConflationExact.stableEquivalenceInverseCommShift
    (fgEquivalence_functor_stableConflationExact A) (fgEquivalence_inverse_stableConflationExact A)
    (exactStructure_isFrobenius (A := A)) GorensteinProjective.exactStructure_isFrobenius

/-- `fgStableEquivalence A` is a triangle equivalence for Happel's triangulations. -/
theorem fgStableEquivalence_isTriangulated :
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
    let := (GorensteinProjective.exactStructure_isFrobenius (C := FGModuleCat.{u} A)).stableHasShift
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableShiftFunctor_additive
    let := (GorensteinProjective.exactStructure_isFrobenius
      (C := FGModuleCat.{u} A)).stableShiftFunctor_additive
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stablePretriangulated
    let := (GorensteinProjective.exactStructure_isFrobenius
      (C := FGModuleCat.{u} A)).stablePretriangulated
    let := fgStableEquivalenceFunctorCommShift A
    let := fgStableEquivalenceInverseCommShift A
    let := (fgStableEquivalence A).commShift_of_functor ℤ
    (fgStableEquivalence A).IsTriangulated :=
  StableConflationExact.stableEquivalenceIsTriangulated
    (fgEquivalence_functor_stableConflationExact A) (fgEquivalence_inverse_stableConflationExact A)
    (exactStructure_isFrobenius (A := A)) GorensteinProjective.exactStructure_isFrobenius

end Noetherian

section IwanagaGorenstein

variable (A : Type u) [Ring A] [IsIwanagaGorenstein A]
  [HasDerivedCategory.{w} (FGModuleCat.{u} A)]

/-- **Buchweitz's theorem** (`EssSurj`) for `GorensteinProjectiveModuleCat` over an
Iwanaga–Gorenstein ring `A`. -/
instance instEssSurjToSingularityCategory : (toSingularityCategory.{w, u} A).EssSurj := by
  rw [toSingularityCategory_def]; infer_instance

/-- **Buchweitz's theorem** (`IsEquivalence`) for `GorensteinProjectiveModuleCat` over an
Iwanaga–Gorenstein ring `A`. -/
instance instIsEquivalenceToSingularityCategory :
    (toSingularityCategory.{w, u} A).IsEquivalence where

/-- Bundled Chen–Buchweitz equivalence `(exactStructure A).ProjectiveStableCategory ≌ D_sg(A)`. -/
@[expose] def singularityEquivalence :
    (exactStructure.{u} A).ProjectiveStableCategory ≌ ModuleCat.SingularityCategory.{w} A :=
  (toSingularityCategory.{w, u} A).asEquivalence

/-- The forward functor of `singularityEquivalence A` is definitionally
`toSingularityCategory A`. -/
@[simp] theorem singularityEquivalence_functor :
    (singularityEquivalence.{w} A).functor = toSingularityCategory.{w, u} A := rfl

/-- Additivity of `(singularityEquivalence A).functor`. -/
instance instAdditiveSingularityEquivalenceFunctor :
    (singularityEquivalence.{w} A).functor.Additive :=
  inferInstanceAs (toSingularityCategory.{w, u} A).Additive

end IwanagaGorenstein

end TauCeti.GorensteinProjectiveModuleCat

/-! ### 2. Orlov's singularity equivalence and local Iwanaga–Gorenstein hypersurfaces -/

namespace TauCeti.MatrixFactorization

section OrlovSingularityGeneral

namespace HomotopyCategory

variable {S : Type u} [CommRing S] {w : S} [IsNoetherianRing (S ⧸ Ideal.span {w})]
  [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]

/-- **Orlov's singularity functor** `HMF(S, w) ⥤ SingularityCategory (S ⧸ Ideal.span {w})`. -/
@[expose] def toSingularityCategory (hw : w ∈ nonZeroDivisors S) :
    HomotopyCategory (S := S) (w := w) ⥤ ModuleCat.SingularityCategory.{w} (S ⧸ Ideal.span {w}) :=
  quotientGorensteinProjectiveStableCokernel hw ⋙
    GorensteinProjectiveModuleCat.toSingularityCategory.{w, u} (S ⧸ Ideal.span {w})

/-- Definitional unfolding of `HomotopyCategory.toSingularityCategory` as the composition of
`quotientGorensteinProjectiveStableCokernel hw` with
`GorensteinProjectiveModuleCat.toSingularityCategory (S ⧸ Ideal.span {w})`. -/
theorem toSingularityCategory_def (hw : w ∈ nonZeroDivisors S) :
    toSingularityCategory.{w} hw = quotientGorensteinProjectiveStableCokernel hw ⋙
      GorensteinProjectiveModuleCat.toSingularityCategory.{w, u} (S ⧸ Ideal.span {w}) := rfl

/-- `HomotopyCategory.toSingularityCategory hw` is an additive functor. -/
instance instAdditiveToSingularityCategory (hw : w ∈ nonZeroDivisors S) :
    (toSingularityCategory.{w} hw).Additive := by
  rw [toSingularityCategory_def]; infer_instance

/-- When `w ∈ nonZeroDivisors S` and `S/(w)` is Noetherian, `toSingularityCategory hw` is full. -/
theorem toSingularityCategory_full (hw : w ∈ nonZeroDivisors S) :
    (toSingularityCategory.{w} hw).Full := by
  have := quotientGorensteinProjectiveStableCokernel_full hw
  rw [toSingularityCategory_def]; infer_instance

/-- For `S/(w)` Noetherian and `w ∈ nonZeroDivisors S`, `toSingularityCategory hw` is faithful. -/
theorem toSingularityCategory_faithful (hw : w ∈ nonZeroDivisors S) :
    (toSingularityCategory.{w} hw).Faithful := by
  have := quotientGorensteinProjectiveStableCokernel_faithful hw
  rw [toSingularityCategory_def]; infer_instance

/-- Bundled `FullyFaithful` structure on `HomotopyCategory.toSingularityCategory hw`. -/
def fullyFaithfulToSingularityCategory (hw : w ∈ nonZeroDivisors S) :
    (toSingularityCategory.{w} hw).FullyFaithful :=
  have := toSingularityCategory_full.{w} hw; have := toSingularityCategory_faithful.{w} hw
  .ofFullyFaithful _

end HomotopyCategory

end OrlovSingularityGeneral

section OrlovSingularityIwanagaGorenstein

namespace HomotopyCategory

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {w : S}
  [IsIwanagaGorenstein (S ⧸ Ideal.span {w})]
  [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]

/-- **Orlov's singularity theorem (essential surjectivity)**: when `S` is commutative Noetherian,
`S ⧸ Ideal.span {w}` is Iwanaga–Gorenstein, and every `S`-module has projective dimension at most
`d`, `toSingularityCategory hw` is essentially surjective. -/
theorem toSingularityCategory_essSurj (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (toSingularityCategory.{w} hw).EssSurj := by
  have := quotientGorensteinProjectiveStableCokernel_essSurj hw d hd
  rw [toSingularityCategory_def]; infer_instance

/-- **Orlov's singularity equivalence (`IsEquivalence`)**: when `S` is commutative Noetherian,
`S ⧸ Ideal.span {w}` is Iwanaga–Gorenstein, and every `S`-module has projective dimension at most
`d`, `toSingularityCategory hw` is an equivalence of categories. -/
theorem toSingularityCategory_isEquivalence (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (toSingularityCategory.{w} hw).IsEquivalence :=
  have := toSingularityCategory_full.{w} hw; have := toSingularityCategory_faithful.{w} hw
  have := toSingularityCategory_essSurj.{w} hw d hd; {}

/-- **Bundled Orlov singularity equivalence (Iwanaga–Gorenstein hypersurface form)**:
`HMF(S, w) ≌ D_sg(S ⧸ Ideal.span {w})` when `S` is commutative Noetherian, `S ⧸ Ideal.span {w}` is
Iwanaga–Gorenstein, and every `S`-module has projective dimension at most `d`. -/
@[expose] def orlovSingularityEquivalence (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    HomotopyCategory (S := S) (w := w) ≌ ModuleCat.SingularityCategory.{w} (S ⧸ Ideal.span {w}) :=
  have := toSingularityCategory_isEquivalence.{w} hw d hd
  (toSingularityCategory.{w} hw).asEquivalence

/-- The forward functor of `orlovSingularityEquivalence` is definitionally
`toSingularityCategory hw`. -/
@[simp] theorem orlovSingularityEquivalence_functor (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (orlovSingularityEquivalence.{w} hw d hd).functor = toSingularityCategory.{w} hw := rfl

/-- Additivity of `(orlovSingularityEquivalence hw d hd).functor`. -/
instance instAdditiveOrlovSingularityEquivalenceFunctor (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (orlovSingularityEquivalence.{w} hw d hd).functor.Additive :=
  inferInstanceAs (toSingularityCategory.{w} hw).Additive

/-- Essential surjectivity of `toSingularityCategory hw` under `globalDimension.{u} S ≤ d`. -/
theorem toSingularityCategory_essSurj_of_globalDim_le
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    (toSingularityCategory.{w} hw).EssSurj :=
  toSingularityCategory_essSurj.{w} hw d
    ((globalDimension_le_iff_hasProjectiveDimensionLE S d).1 hd)

/-- `IsEquivalence` of `toSingularityCategory hw` under `globalDimension.{u} S ≤ d`. -/
theorem toSingularityCategory_isEquiv_of_globalDim_le
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    (toSingularityCategory.{w} hw).IsEquivalence :=
  toSingularityCategory_isEquivalence.{w} hw d
    ((globalDimension_le_iff_hasProjectiveDimensionLE S d).1 hd)

/-- Bundled Orlov singularity equivalence under `globalDimension.{u} S ≤ d`. -/
@[expose] def orlovSingularityEquivalenceOfGlobalDimensionLE
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    HomotopyCategory (S := S) (w := w) ≌ ModuleCat.SingularityCategory.{w} (S ⧸ Ideal.span {w}) :=
  orlovSingularityEquivalence.{w} hw d
    ((globalDimension_le_iff_hasProjectiveDimensionLE S d).1 hd)

/-- The forward functor of `orlovSingularityEquivalenceOfGlobalDimensionLE` is definitionally
`toSingularityCategory hw`. -/
@[simp] theorem orlovSingularityEquivalenceOfGlobalDimensionLE_functor
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    (orlovSingularityEquivalenceOfGlobalDimensionLE.{w} hw d hd).functor =
      toSingularityCategory.{w} hw := rfl

/-- Additivity of `(orlovSingularityEquivalenceOfGlobalDimensionLE hw d hd).functor`. -/
instance instAdditiveOrlovSingularityEquivGlobalDimLEFunctor
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    (orlovSingularityEquivalenceOfGlobalDimensionLE.{w} hw d hd).functor.Additive :=
  inferInstanceAs (toSingularityCategory.{w} hw).Additive

end HomotopyCategory

end OrlovSingularityIwanagaGorenstein

section RegularLocalHypersurfaceAndMCM

variable {S : Type u} [CommRing S]

/-- Over a commutative local ring `S`, `S ⧸ Ideal.span {w}` is local whenever `¬ IsUnit w`. -/
theorem isLocalRing_quotient_span_singleton_of_not_isUnit [IsLocalRing S] {w : S}
    (hw_unit : ¬ IsUnit w) : IsLocalRing (S ⧸ Ideal.span {w}) :=
  (IsLocalRing.isLocalRing_quotient_span_singleton_iff w).mpr hw_unit

/-- Every regular local ring `S` is an Iwanaga–Gorenstein ring. -/
theorem isIwanagaGorenstein_self_of_isRegularLocalRing [IsRegularLocalRing S] :
    TauCeti.IsIwanagaGorenstein S :=
  TauCeti.isIwanagaGorenstein_commRing_iff.mpr ⟨inferInstance, (maximalIdeal S).spanFinrank,
    (TauCeti.globalDimension_le_iff_hasInjectiveDimensionLE.{u} S _).mp
      (TauCeti.IsRegularLocalRing.globalDimension_eq_ringKrullDim.{u}.trans
        (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm).le (ModuleCat.of S S)⟩

/-- Over a regular local ring `S`, the hypersurface quotient `S ⧸ Ideal.span {w}` is
Iwanaga–Gorenstein whenever `w` is a non-unit non-zerodivisor. -/
theorem isIwanagaGorenstein_quotient_span_singleton_of_isRegularLocalRing
    [IsRegularLocalRing S] {w : S} (hw : w ∈ nonZeroDivisors S) (hw_unit : ¬ IsUnit w) :
    TauCeti.IsIwanagaGorenstein (S ⧸ Ideal.span {w}) :=
  have := isIwanagaGorenstein_self_of_isRegularLocalRing (S := S)
  (TauCeti.isIwanagaGorenstein_iff_quotient_span_singleton
    ((mem_maximalIdeal w).mpr (mem_nonunits_iff.mpr hw_unit))
    (Module.Flat.isSMulRegular_of_nonZeroDivisors hw)).mp inferInstance

namespace HomotopyCategory

/-- **Orlov's singularity theorem over regular local rings (`EssSurj`)**: for a non-unit
non-zerodivisor `w` in a regular local ring `S`, `toSingularityCategory hw` is essentially
surjective. -/
theorem toSingularityCategory_essSurj_of_isRegLocal [IsRegularLocalRing S] {w : S}
    [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]
    (hw : w ∈ nonZeroDivisors S) (hw_unit : ¬ IsUnit w) :
    (toSingularityCategory.{w} hw).EssSurj :=
  have := isIwanagaGorenstein_quotient_span_singleton_of_isRegularLocalRing hw hw_unit
  toSingularityCategory_essSurj.{w} hw (maximalIdeal S).spanFinrank
    (TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE
      (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).ge)

/-- **Orlov's singularity theorem over regular local rings (`IsEquivalence`)**: for a non-unit
non-zerodivisor `w` in a regular local ring `S`, `toSingularityCategory hw` is an equivalence of
categories. -/
theorem toSingularityCategory_isEquiv_of_isRegLocal [IsRegularLocalRing S] {w : S}
    [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]
    (hw : w ∈ nonZeroDivisors S) (hw_unit : ¬ IsUnit w) :
    (toSingularityCategory.{w} hw).IsEquivalence :=
  have := isIwanagaGorenstein_quotient_span_singleton_of_isRegularLocalRing hw hw_unit
  toSingularityCategory_isEquivalence.{w} hw (maximalIdeal S).spanFinrank
    (TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE
      (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).ge)

/-- **Unconditional Orlov singularity equivalence for regular local hypersurfaces.** -/
@[expose] def orlovSingularityEquivalenceOfIsRegularLocalRing [IsRegularLocalRing S] {w : S}
    [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]
    (hw : w ∈ nonZeroDivisors S) (hw_unit : ¬ IsUnit w) :
    HomotopyCategory (S := S) (w := w) ≌ ModuleCat.SingularityCategory.{w} (S ⧸ Ideal.span {w}) :=
  have := toSingularityCategory_isEquiv_of_isRegLocal.{w} hw hw_unit
  (toSingularityCategory.{w} hw).asEquivalence

/-- The forward functor of `orlovSingularityEquivalenceOfIsRegularLocalRing` is definitionally
`toSingularityCategory hw`. -/
@[simp] theorem orlovSingularityEquivalenceOfIsRegularLocalRing_functor
    [IsRegularLocalRing S] {w : S}
    [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]
    (hw : w ∈ nonZeroDivisors S) (hw_unit : ¬ IsUnit w) :
    (orlovSingularityEquivalenceOfIsRegularLocalRing.{w} hw hw_unit).functor =
      toSingularityCategory.{w} hw := rfl

/-- Additivity of `(orlovSingularityEquivalenceOfIsRegularLocalRing hw hw_unit).functor`. -/
instance instAdditiveOrlovSingularityEquivRegLocalFunctor [IsRegularLocalRing S] {w : S}
    [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]
    (hw : w ∈ nonZeroDivisors S) (hw_unit : ¬ IsUnit w) :
    (orlovSingularityEquivalenceOfIsRegularLocalRing.{w} hw hw_unit).functor.Additive :=
  inferInstanceAs (toSingularityCategory.{w} hw).Additive

end HomotopyCategory

/-! ### 3. Eisenbud's maximal Cohen–Macaulay characterization over regular local rings -/

/-- **Maximal Cohen–Macaulayness of reduced cokernels**: over a regular local ring `S` with a
non-unit non-zerodivisor `w`, the reduced cokernel of any matrix factorization
`X : MatrixFactorization S w` is a maximal Cohen–Macaulay `(S ⧸ Ideal.span {w})`-module. -/
theorem isMaximalCohenMacaulay_cokernelFunctor_obj_baseChangeFunctor_obj
    [IsRegularLocalRing S] {w : S} (hw : w ∈ nonZeroDivisors S) (hw_unit : ¬ IsUnit w)
    (X : MatrixFactorization S w) :
    let : IsLocalRing (S ⧸ Ideal.span {w}) :=
      isLocalRing_quotient_span_singleton_of_not_isUnit hw_unit
    Module.IsMaximalCohenMacaulay (S ⧸ Ideal.span {w})
      (cokernelFunctor.obj
        ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X)).obj := by
  intro _
  have := isIwanagaGorenstein_quotient_span_singleton_of_isRegularLocalRing hw hw_unit
  exact Module.isMaximalCohenMacaulay_iff_isGorensteinProjective.mpr
    (isGorensteinProjective_cokernelFunctor_obj_baseChangeFunctor_obj hw X)

/-- Over a regular local ring `S` with a non-unit non-zerodivisor `w`, the underlying
`(S ⧸ Ideal.span {w})`-module of `(quotientGorensteinProjectiveCokernel hw).obj X` is maximal
Cohen–Macaulay for every `X : MatrixFactorization S w`. -/
theorem isMaximalCohenMacaulay_quotientGorensteinProjectiveCokernel_obj
    [IsRegularLocalRing S] {w : S} (hw : w ∈ nonZeroDivisors S) (hw_unit : ¬ IsUnit w)
    (X : MatrixFactorization S w) :
    let : IsLocalRing (S ⧸ Ideal.span {w}) :=
      isLocalRing_quotient_span_singleton_of_not_isUnit hw_unit
    Module.IsMaximalCohenMacaulay (S ⧸ Ideal.span {w})
      ((quotientGorensteinProjectiveCokernel hw).obj X).obj := by
  intro _; rw [quotientGorensteinProjectiveCokernel_obj_obj]
  exact isMaximalCohenMacaulay_cokernelFunctor_obj_baseChangeFunctor_obj hw hw_unit X

/-- **Eisenbud's Maximal Cohen–Macaulay Characterization** over `[IsRegularLocalRing S]`: an
`(S ⧸ Ideal.span {w})`-module is maximal Cohen–Macaulay iff isomorphic to a reduced cokernel. -/
theorem isMaximalCohenMacaulay_iff_exists_quotientCokernel_iso
    [IsRegularLocalRing S] {w : S} (hw : w ∈ nonZeroDivisors S) (hw_unit : ¬ IsUnit w)
    (M : ModuleCat.{u} (S ⧸ Ideal.span {w})) :
    let : IsLocalRing (S ⧸ Ideal.span {w}) :=
      isLocalRing_quotient_span_singleton_of_not_isUnit hw_unit
    Module.IsMaximalCohenMacaulay (S ⧸ Ideal.span {w}) M ↔
      ∃ X : MatrixFactorization S w,
        Nonempty ((cokernelFunctor.obj
          ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj X)).obj ≅ M) := by
  intro _
  have := isIwanagaGorenstein_quotient_span_singleton_of_isRegularLocalRing hw hw_unit
  rw [Module.isMaximalCohenMacaulay_iff_isGorensteinProjective]
  refine ⟨fun hM ↦ ?_, fun ⟨X, ⟨e⟩⟩ ↦ (IsGorensteinProjective _).prop_of_iso e
    (isGorensteinProjective_cokernelFunctor_obj_baseChangeFunctor_obj hw X)⟩
  have : Module.Finite (S ⧸ Ideal.span {w}) M := hM.finite
  exact (exists_quotientCokernel_iso_iff_hasProjectiveDimensionLE_of_isNoetherianRing hw M).2
    (hM.hasProjectiveDimensionLE_restrictScalars_quotient_of_isRegularLocalRing hw)

end RegularLocalHypersurfaceAndMCM

end TauCeti.MatrixFactorization
