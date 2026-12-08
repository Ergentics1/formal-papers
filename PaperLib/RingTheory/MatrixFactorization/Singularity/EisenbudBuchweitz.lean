module

public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.Equivalence
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Eisenbud–Buchweitz Triangulated Equivalence for Matrix Factorizations

For a commutative Noetherian ring $S$ of finite global dimension (and unconditionally for a
regular local ring $S$) and a non-zerodivisor $w \in \mathrm{nonZeroDivisors}(S)$, this module
establishes essential surjectivity of the reduced cokernel functor
`quotientGorensteinProjectiveCokernel hw` from finite-projective matrix factorizations
$\mathrm{MF}(S, w)$ to finitely generated Gorenstein-projective $S/(w)$-modules, and deduces the
Eisenbud–Buchweitz triangulated equivalence
$\mathrm{HMF}(S, w) \xrightarrow{\sim} \underline{\mathrm{Gproj}}(S/(w))$
via `HomotopyCategory.quotientGorensteinProjectiveStableCokernel hw`.

## Main declarations

- `TauCeti.MatrixFactorization.quotientGorensteinProjective_isFrobenius`: Frobenius exact-category
  witness on `GorensteinProjectiveModuleCat (S ⧸ Ideal.span {w})`.
- `TauCeti.MatrixFactorization.exists_quotientGorensteinProjectiveCokernel_iso_of_projDimLE`,
  `quotientGorensteinProjectiveCokernel_essSurj_of_projDimLE`,
  `exists_quotientGorensteinProjectiveCokernel_iso_of_globalDim_le`,
  `quotientGorensteinProjectiveCokernel_essSurj_of_globalDimension_le`: essential surjectivity
  before stabilization under an ambient projective-dimension or global-dimension bound.
- `TauCeti.MatrixFactorization.HomotopyCategory.eisenbudBuchweitzEquivalence`,
  `eisenbudBuchweitzEquivalence_isTriangulated`,
  `eisenbudBuchweitzEquivalenceOfGlobalDimensionLE`,
  `eisenbudBuchweitzEquivalenceOfGlobalDimLE_isTriangulated`: Eisenbud–Buchweitz triangulated
  equivalences under finite ambient global dimension.
- `TauCeti.MatrixFactorization.exists_quotientGorensteinProjectiveCokernel_iso_of_isRegLocal`,
  `quotientGorensteinProjectiveCokernel_essSurj_of_isRegularLocalRing`,
  `HomotopyCategory.eisenbudBuchweitzEquivalenceOfIsRegularLocalRing`,
  `HomotopyCategory.eisenbudBuchweitzEquivalenceOfIsRegLocal_isTriang`: unconditional regular
  local specializations.
-/

public section
noncomputable section

universe u

open CategoryTheory _root_.IsLocalRing

namespace TauCeti.MatrixFactorization

section StableEquivalenceHelper

variable {S : Type u} [CommRing S] {w : S}

variable (S w) in
/-- Frobenius exact-category witness on `GorensteinProjectiveModuleCat (S ⧸ Ideal.span {w})`. -/
theorem quotientGorensteinProjective_isFrobenius :
    (GorensteinProjectiveModuleCat.exactStructure.{u} (S ⧸ Ideal.span {w})).IsFrobenius :=
  GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u} (A := S ⧸ Ideal.span {w})

private lemma asEquivalence_stableCokernel_isTriangulated (hw : w ∈ nonZeroDivisors S)
    (hEqv : (HomotopyCategory.quotientGorensteinProjectiveStableCokernel hw).IsEquivalence) :
    let := (quotientGorensteinProjective_isFrobenius S w).stableHasShift
    let := (quotientGorensteinProjective_isFrobenius S w).stableShiftFunctor_additive
    let := (quotientGorensteinProjective_isFrobenius S w).stablePretriangulated
    let : (HomotopyCategory.quotientGorensteinProjectiveStableCokernel
      hw).asEquivalence.functor.CommShift ℤ :=
      HomotopyCategory.quotientGorensteinProjectiveStableCokernelCommShift hw
    let := (HomotopyCategory.quotientGorensteinProjectiveStableCokernel
      hw).asEquivalence.commShiftInverse ℤ
    let := (HomotopyCategory.quotientGorensteinProjectiveStableCokernel
      hw).asEquivalence.commShift_of_functor ℤ
    (HomotopyCategory.quotientGorensteinProjectiveStableCokernel
      hw).asEquivalence.IsTriangulated := by
  let := (quotientGorensteinProjective_isFrobenius S w).stableHasShift
  let := (quotientGorensteinProjective_isFrobenius S w).stableShiftFunctor_additive
  let := (quotientGorensteinProjective_isFrobenius S w).stablePretriangulated
  let : (HomotopyCategory.quotientGorensteinProjectiveStableCokernel
    hw).asEquivalence.functor.CommShift ℤ :=
    HomotopyCategory.quotientGorensteinProjectiveStableCokernelCommShift hw
  let := (HomotopyCategory.quotientGorensteinProjectiveStableCokernel
    hw).asEquivalence.commShiftInverse ℤ
  let := (HomotopyCategory.quotientGorensteinProjectiveStableCokernel
    hw).asEquivalence.commShift_of_functor ℤ
  exact Equivalence.IsTriangulated.mk' _
    (HomotopyCategory.quotientGorensteinProjectiveStableCokernel_isTriangulated hw)

end StableEquivalenceHelper

section EisenbudBuchweitzAmbientBound

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {w : S}

/-- **Essential surjectivity before stabilization (`HasProjectiveDimensionLE` form)**: over a
commutative Noetherian ring `S` in which every `S`-module has projective dimension at most `d`,
every finitely generated Gorenstein-projective `(S ⧸ Ideal.span {w})`-module (for a
non-zerodivisor `w`) is isomorphic to `(quotientGorensteinProjectiveCokernel hw).obj X` for some
matrix factorization `X : MatrixFactorization S w`. -/
theorem exists_quotientGorensteinProjectiveCokernel_iso_of_projDimLE
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d)
    (M : GorensteinProjectiveModuleCat.{u} (S ⧸ Ideal.span {w})) :
    ∃ X : MatrixFactorization S w,
      Nonempty ((quotientGorensteinProjectiveCokernel hw).obj X ≅ M) := by
  have := M.property.finite
  obtain ⟨X, ⟨e⟩⟩ :=
    (exists_quotientCokernel_iso_iff_hasProjectiveDimensionLE_of_isNoetherianRing hw M.obj).2
      (M.property.hasProjectiveDimensionLE_restrictScalars_quotient hw d hd)
  exact ⟨X, ⟨ObjectProperty.isoMk _
    (eqToIso (quotientGorensteinProjectiveCokernel_obj_obj hw X) ≪≫ e)⟩⟩

/-- Essential surjectivity of `quotientGorensteinProjectiveCokernel hw` when `S` is commutative
Noetherian and every `S`-module has projective dimension at most `d`. -/
theorem quotientGorensteinProjectiveCokernel_essSurj_of_projDimLE
    (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (quotientGorensteinProjectiveCokernel hw).EssSurj where
  mem_essImage := exists_quotientGorensteinProjectiveCokernel_iso_of_projDimLE hw d hd

/-- **Essential surjectivity before stabilization (`globalDimension` form)**: over a commutative
Noetherian ring `S` of global dimension at most `d`, every finitely generated
Gorenstein-projective `(S ⧸ Ideal.span {w})`-module (for a non-zerodivisor `w`) is isomorphic to
`(quotientGorensteinProjectiveCokernel hw).obj X` for some `X : MatrixFactorization S w`. -/
theorem exists_quotientGorensteinProjectiveCokernel_iso_of_globalDim_le
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : globalDimension.{u} S ≤ d)
    (M : GorensteinProjectiveModuleCat.{u} (S ⧸ Ideal.span {w})) :
    ∃ X : MatrixFactorization S w, Nonempty ((quotientGorensteinProjectiveCokernel hw).obj X ≅ M) :=
  exists_quotientGorensteinProjectiveCokernel_iso_of_projDimLE hw d
    ((globalDimension_le_iff_hasProjectiveDimensionLE S d).1 hd) M

/-- Essential surjectivity of `quotientGorensteinProjectiveCokernel hw` when `S` is commutative
Noetherian with `globalDimension.{u} S ≤ d`. -/
theorem quotientGorensteinProjectiveCokernel_essSurj_of_globalDimension_le
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    (quotientGorensteinProjectiveCokernel hw).EssSurj :=
  quotientGorensteinProjectiveCokernel_essSurj_of_projDimLE hw d
    ((globalDimension_le_iff_hasProjectiveDimensionLE S d).1 hd)

end EisenbudBuchweitzAmbientBound

section EisenbudBuchweitzStableAmbientBound

variable {S : Type u} [CommRing S] {w : S}

namespace HomotopyCategory

/-- **Eisenbud–Buchweitz equivalence (`IsEquivalence`, projective dimension bound form)**:
`quotientGorensteinProjectiveStableCokernel hw` is an equivalence when `S` is commutative
Noetherian and every `S`-module has projective dimension at most `d`. -/
theorem quotientGorensteinProjectiveStableCokernel_isEquiv (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (quotientGorensteinProjectiveStableCokernel hw).IsEquivalence :=
  have := quotientGorensteinProjectiveStableCokernel_full hw
  have := quotientGorensteinProjectiveStableCokernel_faithful hw
  have := quotientGorensteinProjectiveStableCokernel_essSurj hw d hd; {}

/-- **Bundled Eisenbud–Buchweitz equivalence** `HMF(S, w) ≌ stable(Gproj-S/(w))` when `S` is
commutative Noetherian and every `S`-module has projective dimension at most `d`. -/
@[expose] def eisenbudBuchweitzEquivalence (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    HomotopyCategory (S := S) (w := w) ≌ (GorensteinProjectiveModuleCat.exactStructure.{u}
      (S ⧸ Ideal.span {w})).ProjectiveStableCategory :=
  have := quotientGorensteinProjectiveStableCokernel_isEquiv hw d hd
  (quotientGorensteinProjectiveStableCokernel hw).asEquivalence

/-- The forward functor of `eisenbudBuchweitzEquivalence` is definitionally
`quotientGorensteinProjectiveStableCokernel hw`. -/
@[simp] theorem eisenbudBuchweitzEquivalence_functor (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (eisenbudBuchweitzEquivalence hw d hd).functor =
      quotientGorensteinProjectiveStableCokernel hw := rfl

/-- Additivity of `(eisenbudBuchweitzEquivalence hw d hd).functor`. -/
instance instAdditiveEisenbudBuchweitzEquivalenceFunctor (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (eisenbudBuchweitzEquivalence hw d hd).functor.Additive :=
  inferInstanceAs (quotientGorensteinProjectiveStableCokernel hw).Additive

/-- Forward `ℤ`-shift compatibility of `eisenbudBuchweitzEquivalence`. -/
@[instance_reducible] def eisenbudBuchweitzEquivalenceFunctorCommShift
    (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    let := (quotientGorensteinProjective_isFrobenius S w).stableHasShift
    (eisenbudBuchweitzEquivalence hw d hd).functor.CommShift ℤ :=
  quotientGorensteinProjectiveStableCokernelCommShift hw

/-- Inverse `ℤ`-shift compatibility of `eisenbudBuchweitzEquivalence`. -/
@[instance_reducible] def eisenbudBuchweitzEquivalenceInverseCommShift
    (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    let := (quotientGorensteinProjective_isFrobenius S w).stableHasShift
    (eisenbudBuchweitzEquivalence hw d hd).inverse.CommShift ℤ :=
  let := (quotientGorensteinProjective_isFrobenius S w).stableHasShift
  let := eisenbudBuchweitzEquivalenceFunctorCommShift hw d hd
  (eisenbudBuchweitzEquivalence hw d hd).commShiftInverse ℤ

/-- **Eisenbud–Buchweitz triangulated equivalence**: `eisenbudBuchweitzEquivalence hw d hd` is a
triangulated equivalence with respect to Happel's triangulation on the Frobenius stable category of
`GorensteinProjectiveModuleCat (S ⧸ Ideal.span {w})`. -/
theorem eisenbudBuchweitzEquivalence_isTriangulated (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    let := (quotientGorensteinProjective_isFrobenius S w).stableHasShift
    let := (quotientGorensteinProjective_isFrobenius S w).stableShiftFunctor_additive
    let := (quotientGorensteinProjective_isFrobenius S w).stablePretriangulated
    let := eisenbudBuchweitzEquivalenceFunctorCommShift hw d hd
    let := eisenbudBuchweitzEquivalenceInverseCommShift hw d hd
    let := (eisenbudBuchweitzEquivalence hw d hd).commShift_of_functor ℤ
    (eisenbudBuchweitzEquivalence hw d hd).IsTriangulated :=
  asEquivalence_stableCokernel_isTriangulated hw
    (quotientGorensteinProjectiveStableCokernel_isEquiv hw d hd)

/-- Essential surjectivity of `quotientGorensteinProjectiveStableCokernel hw` when `S` is
commutative Noetherian with `globalDimension.{u} S ≤ d`. -/
theorem quotientGorensteinProjectiveStableCokernel_essSurj_of_globalDim_le
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    (quotientGorensteinProjectiveStableCokernel hw).EssSurj :=
  quotientGorensteinProjectiveStableCokernel_essSurj hw d
    ((globalDimension_le_iff_hasProjectiveDimensionLE S d).1 hd)

/-- `quotientGorensteinProjectiveStableCokernel hw` is an equivalence when `S` is commutative
Noetherian with `globalDimension.{u} S ≤ d`. -/
theorem quotientGorensteinProjectiveStableCokernel_isEquiv_of_globalDim_le
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    (quotientGorensteinProjectiveStableCokernel hw).IsEquivalence :=
  quotientGorensteinProjectiveStableCokernel_isEquiv hw d
    ((globalDimension_le_iff_hasProjectiveDimensionLE S d).1 hd)

/-- Bundled Eisenbud–Buchweitz equivalence under `globalDimension.{u} S ≤ d`. -/
@[expose] def eisenbudBuchweitzEquivalenceOfGlobalDimensionLE
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    HomotopyCategory (S := S) (w := w) ≌ (GorensteinProjectiveModuleCat.exactStructure.{u}
      (S ⧸ Ideal.span {w})).ProjectiveStableCategory :=
  eisenbudBuchweitzEquivalence hw d ((globalDimension_le_iff_hasProjectiveDimensionLE S d).1 hd)

/-- The forward functor of `eisenbudBuchweitzEquivalenceOfGlobalDimensionLE` is definitionally
`quotientGorensteinProjectiveStableCokernel hw`. -/
@[simp] theorem eisenbudBuchweitzEquivalenceOfGlobalDimensionLE_functor
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    (eisenbudBuchweitzEquivalenceOfGlobalDimensionLE hw d hd).functor =
      quotientGorensteinProjectiveStableCokernel hw := rfl

/-- Additivity of `(eisenbudBuchweitzEquivalenceOfGlobalDimensionLE hw d hd).functor`. -/
instance instAdditiveEisenbudBuchweitzEquivGlobalDimLEFunctor
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    (eisenbudBuchweitzEquivalenceOfGlobalDimensionLE hw d hd).functor.Additive :=
  inferInstanceAs (quotientGorensteinProjectiveStableCokernel hw).Additive

/-- Triangulated compatibility of `eisenbudBuchweitzEquivalenceOfGlobalDimensionLE`. -/
theorem eisenbudBuchweitzEquivalenceOfGlobalDimLE_isTriangulated
    (hw : w ∈ nonZeroDivisors S) (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    let := (quotientGorensteinProjective_isFrobenius S w).stableHasShift
    let := (quotientGorensteinProjective_isFrobenius S w).stableShiftFunctor_additive
    let := (quotientGorensteinProjective_isFrobenius S w).stablePretriangulated
    let : (eisenbudBuchweitzEquivalenceOfGlobalDimensionLE hw d hd).functor.CommShift ℤ :=
      quotientGorensteinProjectiveStableCokernelCommShift hw
    let := (eisenbudBuchweitzEquivalenceOfGlobalDimensionLE hw d hd).commShiftInverse ℤ
    let := (eisenbudBuchweitzEquivalenceOfGlobalDimensionLE hw d hd).commShift_of_functor ℤ
    (eisenbudBuchweitzEquivalenceOfGlobalDimensionLE hw d hd).IsTriangulated :=
  asEquivalence_stableCokernel_isTriangulated hw
    (quotientGorensteinProjectiveStableCokernel_isEquiv_of_globalDim_le hw d hd)

end HomotopyCategory

end EisenbudBuchweitzStableAmbientBound

section EisenbudBuchweitzRegularLocal

variable {S : Type u} [CommRing S] [IsRegularLocalRing S] {w : S}

/-- **Essential surjectivity before stabilization over a regular local ring**: over a regular
local ring `S`, every finitely generated Gorenstein-projective `(S ⧸ Ideal.span {w})`-module (for
a non-zerodivisor `w`) is isomorphic to `(quotientGorensteinProjectiveCokernel hw).obj X` for some
`X : MatrixFactorization S w`. -/
theorem exists_quotientGorensteinProjectiveCokernel_iso_of_isRegLocal
    (hw : w ∈ nonZeroDivisors S) (M : GorensteinProjectiveModuleCat.{u} (S ⧸ Ideal.span {w})) :
    ∃ X : MatrixFactorization S w, Nonempty ((quotientGorensteinProjectiveCokernel hw).obj X ≅ M) :=
  exists_quotientGorensteinProjectiveCokernel_iso_of_projDimLE hw (maximalIdeal S).spanFinrank
    (TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE
      (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).ge) M

/-- Essential surjectivity of `quotientGorensteinProjectiveCokernel hw` over a regular local
ring. -/
theorem quotientGorensteinProjectiveCokernel_essSurj_of_isRegularLocalRing
    (hw : w ∈ nonZeroDivisors S) : (quotientGorensteinProjectiveCokernel hw).EssSurj where
  mem_essImage := exists_quotientGorensteinProjectiveCokernel_iso_of_isRegLocal hw

namespace HomotopyCategory

/-- Essential surjectivity of `quotientGorensteinProjectiveStableCokernel hw` over a regular local
ring. -/
theorem quotientGorensteinProjectiveStableCokernel_essSurj_of_isRegLocal
    (hw : w ∈ nonZeroDivisors S) : (quotientGorensteinProjectiveStableCokernel hw).EssSurj :=
  quotientGorensteinProjectiveStableCokernel_essSurj hw (maximalIdeal S).spanFinrank
    (TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE
      (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).ge)

/-- `quotientGorensteinProjectiveStableCokernel hw` is an equivalence over a regular local ring. -/
theorem quotientGorensteinProjectiveStableCokernel_isEquiv_of_isRegLocal
    (hw : w ∈ nonZeroDivisors S) : (quotientGorensteinProjectiveStableCokernel hw).IsEquivalence :=
  quotientGorensteinProjectiveStableCokernel_isEquiv hw (maximalIdeal S).spanFinrank
    (TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE
      (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).ge)

/-- **Unconditional Eisenbud–Buchweitz equivalence over a regular local ring.** -/
@[expose] def eisenbudBuchweitzEquivalenceOfIsRegularLocalRing (hw : w ∈ nonZeroDivisors S) :
    HomotopyCategory (S := S) (w := w) ≌ (GorensteinProjectiveModuleCat.exactStructure.{u}
      (S ⧸ Ideal.span {w})).ProjectiveStableCategory :=
  eisenbudBuchweitzEquivalence hw (maximalIdeal S).spanFinrank
    (TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE
      (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).ge)

/-- The forward functor of `eisenbudBuchweitzEquivalenceOfIsRegularLocalRing` is definitionally
`quotientGorensteinProjectiveStableCokernel hw`. -/
@[simp] theorem eisenbudBuchweitzEquivalenceOfIsRegularLocalRing_functor
    (hw : w ∈ nonZeroDivisors S) :
    (eisenbudBuchweitzEquivalenceOfIsRegularLocalRing hw).functor =
      quotientGorensteinProjectiveStableCokernel hw := rfl

/-- Additivity of `(eisenbudBuchweitzEquivalenceOfIsRegularLocalRing hw).functor`. -/
instance instAdditiveEisenbudBuchweitzEquivRegLocalFunctor (hw : w ∈ nonZeroDivisors S) :
    (eisenbudBuchweitzEquivalenceOfIsRegularLocalRing hw).functor.Additive :=
  inferInstanceAs (quotientGorensteinProjectiveStableCokernel hw).Additive

/-- Forward `ℤ`-shift compatibility of `eisenbudBuchweitzEquivalenceOfIsRegularLocalRing`. -/
@[instance_reducible] def eisenbudBuchweitzEquivalenceOfIsRegLocalFunctorCommShift
    (hw : w ∈ nonZeroDivisors S) :
    let := (quotientGorensteinProjective_isFrobenius S w).stableHasShift
    (eisenbudBuchweitzEquivalenceOfIsRegularLocalRing hw).functor.CommShift ℤ :=
  quotientGorensteinProjectiveStableCokernelCommShift hw

/-- Inverse `ℤ`-shift compatibility of `eisenbudBuchweitzEquivalenceOfIsRegularLocalRing`. -/
@[instance_reducible] def eisenbudBuchweitzEquivalenceOfIsRegLocalInverseCommShift
    (hw : w ∈ nonZeroDivisors S) :
    let := (quotientGorensteinProjective_isFrobenius S w).stableHasShift
    (eisenbudBuchweitzEquivalenceOfIsRegularLocalRing hw).inverse.CommShift ℤ :=
  eisenbudBuchweitzEquivalenceInverseCommShift hw (maximalIdeal S).spanFinrank
    (TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE
      (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).ge)

/-- Triangulated compatibility of `eisenbudBuchweitzEquivalenceOfIsRegularLocalRing`. -/
theorem eisenbudBuchweitzEquivalenceOfIsRegLocal_isTriang (hw : w ∈ nonZeroDivisors S) :
    let := (quotientGorensteinProjective_isFrobenius S w).stableHasShift
    let := (quotientGorensteinProjective_isFrobenius S w).stableShiftFunctor_additive
    let := (quotientGorensteinProjective_isFrobenius S w).stablePretriangulated
    let := eisenbudBuchweitzEquivalenceOfIsRegLocalFunctorCommShift hw
    let := eisenbudBuchweitzEquivalenceOfIsRegLocalInverseCommShift hw
    let := (eisenbudBuchweitzEquivalenceOfIsRegularLocalRing hw).commShift_of_functor ℤ
    (eisenbudBuchweitzEquivalenceOfIsRegularLocalRing hw).IsTriangulated :=
  asEquivalence_stableCokernel_isTriangulated hw
    (quotientGorensteinProjectiveStableCokernel_isEquiv_of_isRegLocal hw)

end HomotopyCategory

end EisenbudBuchweitzRegularLocal

end TauCeti.MatrixFactorization
