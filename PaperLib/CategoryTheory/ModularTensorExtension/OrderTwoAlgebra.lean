module

public import PaperLib.CategoryTheory.ModularTensorExtension.BosonCondensation
public import PaperLib.CategoryTheory.ModularTensorExtension.FusionSubcategory
public import Mathlib.CategoryTheory.Monoidal.Mon
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.OfSpherical
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Rigid.Simple

/-!
# Order-Two Boson Frobenius Algebras and Negative-Character Condensation

Establishes finite-dimensionality of morphism spaces in `ℂ`-linear finite semisimple rigid
categories with simple unit, compares an arbitrary ribbon twist `θ` on a categorical modular
realization with the canonical spherical twist `θ' = balancedOfBraidedPivotal C` via a `ℤ/2ℤ`
fusion-ring character `χ`, resolves the negative-character branch (`θ'_b = -1`) directly by
$S$-orthogonal fusion-subcategory restriction, and constructs the commutative special symmetric
Frobenius algebra `A = 𝟙_ C ⊞ B` in the positive-character branch (`θ'_b = +1`).

## Main declarations

- `finiteDimensional_hom_of_simple_unit`: every Hom-space in a `ℂ`-linear finite semisimple rigid
  category with simple unit and finite-dimensional `End (𝟙_ C)` is finite-dimensional.
- `pivotalTwist`, `twistChar`: scalar comparison between the given ribbon twist and the spherical
  twist `balancedOfBraidedPivotal C`.
- `ModularFusionRing.reindex`, `ModularFusionRing.reindexEquiv`: label reindexing of modular
  fusion rings.
- `dyslectic_condensation_of_neg_char`: complete modularity proof for the `θ'_b = -1` case via
  `ExistsModularRealization.restrict`.
- `SpecialFrobeniusAlgebra`: axiomatic interface for a rank-$2$ commutative special symmetric
  Frobenius algebra in a `ℂ`-linear braided monoidal category.
- `bosonMonObj`, `bosonIsCommMonObj`, `bosonFrobeniusAlgebra`,
  `exists_orderTwoBoson_frobeniusAlgebra`: construction of the commutative Frobenius algebra
  `A = 𝟙_ C ⊞ (e b).repr` when `θ'_b = +1`.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory ExactPairing
open scoped ZeroObject MonObj

universe w v u

/-! ### Finite-Dimensionality of Hom-Spaces and Single-Simple Isomorphisms -/

section HomFiniteDim

variable {𝕜 : Type w} [Field 𝕜] {C : Type u} [Category.{v} C] [Abelian C] [Linear 𝕜 C]
  [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear 𝕜 C] [RigidCategory C] [Simple (𝟙_ C)]
  [FiniteDimensional 𝕜 (𝟙_ C ⟶ 𝟙_ C)]

omit [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalPreadditive C]
  [MonoidalLinear 𝕜 C] [RigidCategory C] in
private lemma finiteDimensional_hom_unit_simple (S : C) [Simple S] :
    FiniteDimensional 𝕜 (𝟙_ C ⟶ S) := by
  by_cases hex : ∃ f : 𝟙_ C ⟶ S, f ≠ 0
  · obtain ⟨f, hf⟩ := hex
    have _ : IsIso f := isIso_of_hom_simple hf
    exact Module.Finite.equiv (Linear.homCongr 𝕜 (Iso.refl (𝟙_ C)) (asIso f))
  · push Not at hex
    exact ⟨⟨∅, Submodule.eq_top_iff'.mpr fun x ↦ by
      rw [hex x]
      exact Submodule.zero_mem _⟩⟩

private noncomputable def biproductHomLinearEquiv {ι : Type*} (W : C) (f : ι → C)
    [HasBiproduct f] : (W ⟶ ⨁ f) ≃ₗ[𝕜] ∀ a : ι, (W ⟶ f a) where
  toFun g a := g ≫ biproduct.π f a
  invFun h := biproduct.lift h
  map_add' g₁ g₂ := by ext a; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c g := by ext a; exact Linear.smul_comp _ _ _ _ _ _
  left_inv g := by apply biproduct.hom_ext; intro a; simp
  right_inv h := by ext a; simp

omit [MonoidalPreadditive C] [MonoidalLinear 𝕜 C] [RigidCategory C] in
/-- Every morphism space `𝟙_ C ⟶ Z` in a `𝕜`-linear finite semisimple category with simple
unit and finite-dimensional `End (𝟙_ C)` is finite-dimensional. -/
theorem finiteDimensional_hom_unit (Z : C) : FiniteDimensional 𝕜 (𝟙_ C ⟶ Z) := by
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples Z
  let _ := hι
  let _ := hf
  let _ := hbf
  have _ : ∀ a : ι, FiniteDimensional 𝕜 (𝟙_ C ⟶ f a) := fun a ↦
    finiteDimensional_hom_unit_simple (𝕜 := 𝕜) (f a)
  exact Module.Finite.equiv
    ((biproductHomLinearEquiv (𝕜 := 𝕜) (𝟙_ C) f).symm.trans
      (Linear.homCongr 𝕜 (Iso.refl (𝟙_ C)) d.symm))

/-- Every morphism space `X ⟶ Y` in a `𝕜`-linear finite semisimple rigid category with simple
unit and finite-dimensional `End (𝟙_ C)` is finite-dimensional. -/
theorem finiteDimensional_hom_of_simple_unit (X Y : C) : FiniteDimensional 𝕜 (X ⟶ Y) := by
  have _ : FiniteDimensional 𝕜 (𝟙_ C ⟶ Y ⊗ Xᘁ) := finiteDimensional_hom_unit (𝕜 := 𝕜) (Y ⊗ Xᘁ)
  let e1 : (X ⟶ Y) ≃ₗ[𝕜] (𝟙_ C ⊗ X ⟶ Y) :=
    Linear.homCongr 𝕜 (λ_ X).symm (Iso.refl Y)
  let e2 : (𝟙_ C ⊗ X ⟶ Y) ≃ₗ[𝕜] (𝟙_ C ⟶ Y ⊗ Xᘁ) :=
    TauCeti.tensorRightHomLinearEquiv 𝕜 (𝟙_ C) X Xᘁ Y
  exact Module.Finite.equiv (e1.trans e2).symm

end HomFiniteDim

section SingleSimpleIso

variable {I : Type*} [DecidableEq I] {C : Type u} [Category.{v} C] [Abelian C]
  [TauCeti.IsFiniteSemisimpleCategory C]

/-- If an object `X` in a finite semisimple abelian category has simple multiplicity `1` at `e k`
and `0` at every other simple class `e j`, then `X ≅ (e k).repr`. -/
theorem iso_of_simpleMultiplicities_single (e : I ≃ TauCeti.SimpleClasses C)
    (X : C) (k : I)
    (hk : ∀ j : I, TauCeti.simpleMultiplicities X (e j) = if j = k then 1 else 0) :
    Nonempty (X ≅ (e k).repr) := by
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι
  let _ := hf
  let _ := hbf
  have hclass (a : ι) : TauCeti.SimpleClasses.classOf (f a) = e k := by
    let j := e.symm (TauCeti.SimpleClasses.classOf (f a))
    have hmul : TauCeti.simpleMultiplicities X (e j) ≠ 0 := by
      rw [Equiv.apply_symm_apply, TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff]
      exact ⟨biproduct.ι f a ≫ d.inv, TauCeti.biproduct_ι_comp_inv_ne_zero d a⟩
    rw [hk j] at hmul
    have hjk : j = k := by by_contra hne; simp [hne] at hmul
    simpa [j] using congrArg e hjk
  have hcard : Fintype.card ι = 1 := by
    classical
    have hm := TauCeti.simpleMultiplicities_apply_eq_card f d (e k)
    simp only [hk k, ↓reduceIte] at hm
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hm
    have hall : Finset.univ.filter (fun a : ι ↦ TauCeti.SimpleClasses.classOf (f a) = e k) =
        Finset.univ := Finset.filter_true_of_mem fun a _ ↦ hclass a
    rw [hall, Finset.card_univ] at hm
    exact hm.symm
  obtain ⟨a₀, ha₀⟩ := Fintype.card_eq_one_iff.mp hcard
  let eBip : f a₀ ≅ ⨁ f :=
    { hom := biproduct.ι f a₀
      inv := biproduct.π f a₀
      hom_inv_id := biproduct.ι_π_self f a₀
      inv_hom_id := by
        apply biproduct.hom_ext
        intro a
        rw [ha₀ a, Category.assoc, biproduct.ι_π_self, Category.comp_id, Category.id_comp] }
  let eRep : f a₀ ≅ (e k).repr :=
    (TauCeti.SimpleClasses.classOfReprIso (f a₀)).symm ≪≫
      eqToIso (congrArg TauCeti.SimpleClasses.repr (hclass a₀))
  exact ⟨d ≪≫ eBip.symm ≪≫ eRep⟩

end SingleSimpleIso

/-! ### Comparison Between the Given Ribbon Twist and the Spherical Twist -/

section PivTwist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [TauCeti.PivotalCategory C]

/-- The spherical twist `θ'_X : X ⟶ X` coming from `TauCeti.balancedOfBraidedPivotal C`. -/
noncomputable abbrev pivTwist (X : C) : X ⟶ X :=
  (@TauCeti.BalancedCategory.twist C _ _ _ (TauCeti.balancedOfBraidedPivotal C)).hom.app X

/-- The inverse of the spherical twist `θ'_X⁻¹ : X ⟶ X`. -/
noncomputable abbrev pivTwistInv (X : C) : X ⟶ X :=
  (@TauCeti.BalancedCategory.twist C _ _ _ (TauCeti.balancedOfBraidedPivotal C)).inv.app X

theorem pivTwist_hom_inv (X : C) : pivTwist X ≫ pivTwistInv X = 𝟙 X := by
  let _ := TauCeti.balancedOfBraidedPivotal C
  exact TauCeti.BalancedCategory.twist.hom_inv_id_app X

theorem pivTwist_inv_hom (X : C) : pivTwistInv X ≫ pivTwist X = 𝟙 X := by
  let _ := TauCeti.balancedOfBraidedPivotal C
  exact TauCeti.BalancedCategory.twist.inv_hom_id_app X

theorem pivTwist_unit : pivTwist (𝟙_ C) = 𝟙 (𝟙_ C) := by
  let _ := TauCeti.balancedOfBraidedPivotal C
  exact TauCeti.BalancedCategory.twist_hom_app_unit

theorem pivTwist_naturality {X Y : C} (f : X ⟶ Y) : pivTwist X ≫ f = f ≫ pivTwist Y := by
  let _ := TauCeti.balancedOfBraidedPivotal C
  exact (TauCeti.BalancedCategory.twist.hom.naturality f).symm

theorem pivTwist_tensor (X Y : C) :
    pivTwist (X ⊗ Y) = (pivTwist X ⊗ₘ pivTwist Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom := by
  let _ := TauCeti.balancedOfBraidedPivotal C
  exact TauCeti.BalancedCategory.twist_tensor X Y

theorem quantumDim_eq_pivTwist_trace [TauCeti.SphericalCategory C] (X : C) :
    TauCeti.quantumDim X =
      η_ X Xᘁ ≫ pivTwist X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  let _ := TauCeti.balancedOfBraidedPivotal C
  rw [← TauCeti.trace_id, TauCeti.trace_eq_rightTrace]
  have hrt := TauCeti.rightTrace_pivotalOfBalanced (C := C) (𝟙 X)
  rw [TauCeti.pivotalOfBalanced_balancedOfBraidedPivotal] at hrt
  simpa only [id_whiskerRight, Category.id_comp] using hrt

theorem pivTwist_isRibbon (𝕜 : Type w) [Field 𝕜] [IsAlgClosed 𝕜]
    [Abelian C] [Linear 𝕜 C] [TauCeti.IsFiniteSemisimpleCategory C]
    [MonoidalPreadditive C] [MonoidalLinear 𝕜 C] [TauCeti.SphericalCategory C]
    [Simple (𝟙_ C)] [FiniteDimensional 𝕜 (𝟙_ C ⟶ 𝟙_ C)] :
    @TauCeti.RibbonCategory C _ _ _ _ (TauCeti.balancedOfBraidedPivotal C) := by
  have hfin : ∀ (Y : C) [Simple Y], FiniteDimensional 𝕜 (Y ⟶ Y) :=
    fun Y _ ↦ finiteDimensional_hom_of_simple_unit Y Y
  let _ := TauCeti.balancedOfBraidedPivotal C
  exact TauCeti.ribbonCategory_of_sphericalCategory (C := C) (hfin := hfin) 𝕜

theorem pivTwist_rightDual (𝕜 : Type w) [Field 𝕜] [IsAlgClosed 𝕜]
    [Abelian C] [Linear 𝕜 C] [TauCeti.IsFiniteSemisimpleCategory C]
    [MonoidalPreadditive C] [MonoidalLinear 𝕜 C] [TauCeti.SphericalCategory C]
    [Simple (𝟙_ C)] [FiniteDimensional 𝕜 (𝟙_ C ⟶ 𝟙_ C)] (X : C) :
    pivTwist (Xᘁ) = (pivTwist X)ᘁ := by
  let _ := TauCeti.balancedOfBraidedPivotal C
  have _ : TauCeti.RibbonCategory C := pivTwist_isRibbon 𝕜
  exact TauCeti.RibbonCategory.twist_rightDual X

end PivTwist

section PivotalTwistComparison

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
  {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
  [TauCeti.SphericalCategory C] [TauCeti.BalancedCategory C] [TauCeti.RibbonCategory C]
  [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)]
  {e : I ≃ TauCeti.SimpleClasses C}

/-- Scalar of the canonical spherical twist `balancedOfBraidedPivotal C` on `(e i).repr`. -/
noncomputable def pivotalTwist (_h : IsModularRealization M C e) (i : I) : ℂ :=
  let _ : FiniteDimensional ℂ ((e i).repr ⟶ (e i).repr) :=
    finiteDimensional_hom_of_simple_unit (e i).repr (e i).repr
  TauCeti.endAlgEquivOfSimple ℂ (e i).repr (End.of (pivTwist (e i).repr))

theorem pivotalTwist_smul_id (h : IsModularRealization M C e) (i : I) :
    pivTwist (e i).repr = pivotalTwist h i • 𝟙 (e i).repr := by
  let _ : FiniteDimensional ℂ ((e i).repr ⟶ (e i).repr) :=
    finiteDimensional_hom_of_simple_unit (e i).repr (e i).repr
  exact (TauCeti.endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (pivTwist (e i).repr))).symm

theorem pivotalTwist_ne_zero (h : IsModularRealization M C e) (i : I) :
    pivotalTwist h i ≠ 0 := by
  intro h0
  have h1 := pivTwist_hom_inv (e i).repr
  rw [pivotalTwist_smul_id h i, h0, zero_smul, Limits.zero_comp] at h1
  exact CategoryTheory.id_ne_zero (e i).repr h1.symm

theorem pivotalTwist_unit (h : IsModularRealization M C e) :
    pivotalTwist h M.unit = 1 := by
  have hu : (e M.unit).repr ≅ 𝟙_ C := by
    rw [h.map_unit]; exact TauCeti.SimpleClasses.classOfReprIso (𝟙_ C)
  have hnat := pivTwist_naturality hu.hom
  rw [pivTwist_unit, Category.comp_id, pivotalTwist_smul_id h M.unit, Linear.smul_comp,
    Category.id_comp] at hnat
  have h2 := congrArg (· ≫ hu.inv) hnat
  simp only [Linear.smul_comp, Iso.hom_inv_id] at h2
  have h3 : (pivotalTwist h M.unit - 1) • 𝟙 (e M.unit).repr = 0 := by
    rw [sub_smul, one_smul, h2, sub_self]
  have hsub : pivotalTwist h M.unit - 1 = 0 := by
    by_contra hne
    have h4 := congrArg ((pivotalTwist h M.unit - 1)⁻¹ • ·) h3
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h4
    exact CategoryTheory.id_ne_zero (e M.unit).repr h4
  exact sub_eq_zero.mp hsub

private lemma dual_repr_iso (h : IsModularRealization M C e) (i : I) :
    Nonempty ((e (M.dual i)).repr ≅ (e i).reprᘁ) := by
  let k := e.symm (TauCeti.SimpleClasses.classOf (e i).reprᘁ)
  have hkiso : (e i).reprᘁ ≅ (e k).repr := by
    simpa [k] using (TauCeti.SimpleClasses.classOfReprIso (e i).reprᘁ).symm
  have hcoev : η_ (e i).repr (e i).reprᘁ ≠ 0 :=
    TauCeti.coevaluation_ne_zero (Simple.not_isZero (e i).repr)
  have hnz : η_ (e i).repr (e i).reprᘁ ≫ (e i).repr ◁ hkiso.hom ≠ 0 :=
    fun h0 ↦ hcoev ((cancel_mono ((e i).repr ◁ hkiso.hom)).mp (by simpa using h0))
  have hmul : TauCeti.simpleMultiplicities ((e i).repr ⊗ (e k).repr) (e M.unit) ≠ 0 := by
    rw [h.map_unit, TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff]
    exact ⟨_, hnz⟩
  rw [h.map_fusion i k M.unit, M.fusion_dual i k] at hmul
  have hkd : k = M.dual i := by by_contra hne; simp [hne] at hmul
  exact ⟨(eqToIso (congrArg (fun j ↦ (e j).repr) hkd.symm)) ≪≫ hkiso.symm⟩

theorem pivotalTwist_dual (h : IsModularRealization M C e) (i : I) :
    pivotalTwist h (M.dual i) = pivotalTwist h i := by
  obtain ⟨iso⟩ := dual_repr_iso h i
  have hnat := pivTwist_naturality iso.hom
  have hsmul :
      (pivotalTwist h i • 𝟙 (e i).repr)ᘁ = pivotalTwist h i • 𝟙 ((e i).reprᘁ) := by
    have h1 :
        (pivotalTwist h i • 𝟙 (e i).repr)ᘁ = pivotalTwist h i • (𝟙 (e i).repr)ᘁ := by
      simp [rightAdjointMate, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        Linear.comp_smul, Linear.smul_comp]
    rw [h1, rightAdjointMate_id]
  have hdual : pivTwist ((e i).reprᘁ) = pivotalTwist h i • 𝟙 ((e i).reprᘁ) := by
    rw [pivTwist_rightDual ℂ (e i).repr, pivotalTwist_smul_id h i, hsmul]
  rw [pivotalTwist_smul_id h (M.dual i), hdual, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id] at hnat
  have h2 := congrArg (· ≫ iso.inv) hnat
  simp only [Linear.smul_comp, Iso.hom_inv_id] at h2
  have h3 : (pivotalTwist h (M.dual i) - pivotalTwist h i) • 𝟙 (e (M.dual i)).repr = 0 := by
    rw [sub_smul, h2, sub_self]
  have hsub : pivotalTwist h (M.dual i) - pivotalTwist h i = 0 := by
    by_contra hne
    have h4 := congrArg ((pivotalTwist h (M.dual i) - pivotalTwist h i)⁻¹ • ·) h3
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h4
    exact CategoryTheory.id_ne_zero (e (M.dual i)).repr h4
  exact sub_eq_zero.mp hsub

/-- The `ℤ/2ℤ`-grading character `χ(i) = M.twist i / pivotalTwist h i` measuring the ratio
between the given ribbon twist and the spherical twist `balancedOfBraidedPivotal C`. -/
noncomputable def twistChar (h : IsModularRealization M C e) (i : I) : ℂ :=
  M.twist i / pivotalTwist h i

theorem twistChar_unit (h : IsModularRealization M C e) : twistChar h M.unit = 1 := by
  simp [twistChar, M.twist_unit, pivotalTwist_unit h]

theorem twistChar_dual (h : IsModularRealization M C e) (i : I) :
    twistChar h (M.dual i) = twistChar h i := by
  simp [twistChar, M.twist_dual, pivotalTwist_dual h]

theorem twistChar_mul (h : IsModularRealization M C e) {i j k : I}
    (hfus : M.fusion i j k ≠ 0) :
    twistChar h k = twistChar h i * twistChar h j := by
  have hmul : TauCeti.simpleMultiplicities ((e i).repr ⊗ (e j).repr) (e k) ≠ 0 := by
    rwa [h.map_fusion i j k]
  rw [← TauCeti.SimpleClasses.classOf_repr (e k),
    TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff] at hmul
  obtain ⟨f, hf⟩ := hmul
  let X := (e i).repr
  let Y := (e j).repr
  have h1 : f ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) =
      ((M.twist i * M.twist j)⁻¹ * M.twist k) • f := by
    have htw := TauCeti.BalancedCategory.twist_tensor X Y
    dsimp only [Functor.id_obj] at htw
    rw [h.map_twist i, h.map_twist j, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      id_whiskerRight, whiskerLeft_id, Category.comp_id, Linear.smul_comp, Category.id_comp] at htw
    have hnat := TauCeti.BalancedCategory.twist.hom.naturality f
    dsimp only [Functor.id_map, Functor.id_obj] at hnat
    rw [h.map_twist k, Linear.smul_comp, Category.id_comp, htw, Linear.comp_smul] at hnat
    have h3 := congrArg ((M.twist i * M.twist j)⁻¹ • ·) hnat
    rw [smul_smul, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero (M.twist_ne_zero i) (M.twist_ne_zero j)), one_smul] at h3
    exact h3
  have h2 : f ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) =
      ((pivotalTwist h i * pivotalTwist h j)⁻¹ * pivotalTwist h k) • f := by
    have htw := pivTwist_tensor X Y
    rw [pivotalTwist_smul_id h i, pivotalTwist_smul_id h j, tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul, id_whiskerRight, whiskerLeft_id, Category.comp_id,
      Linear.smul_comp, Category.id_comp] at htw
    have hnat := (pivTwist_naturality f).symm
    rw [pivotalTwist_smul_id h k, Linear.smul_comp, Category.id_comp, htw,
      Linear.comp_smul] at hnat
    have h3 := congrArg ((pivotalTwist h i * pivotalTwist h j)⁻¹ • ·) hnat
    rw [smul_smul, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero (pivotalTwist_ne_zero h i) (pivotalTwist_ne_zero h j)),
      one_smul] at h3
    exact h3
  have heq : (M.twist i * M.twist j)⁻¹ * M.twist k =
      (pivotalTwist h i * pivotalTwist h j)⁻¹ * pivotalTwist h k := by
    have hsub : ((M.twist i * M.twist j)⁻¹ * M.twist k -
        (pivotalTwist h i * pivotalTwist h j)⁻¹ * pivotalTwist h k) • f = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    by_contra hne
    have h0 := congrArg (((M.twist i * M.twist j)⁻¹ * M.twist k -
        (pivotalTwist h i * pivotalTwist h j)⁻¹ * pivotalTwist h k)⁻¹ • ·) hsub
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_zero] at h0
    exact hf h0
  have hpi := pivotalTwist_ne_zero h i
  have hpj := pivotalTwist_ne_zero h j
  have hpk := pivotalTwist_ne_zero h k
  have hti := M.twist_ne_zero i
  have htj := M.twist_ne_zero j
  simp only [twistChar]
  field_simp [hpi, hpj, hpk]
  have heq' : M.twist k * (pivotalTwist h i * pivotalTwist h j) =
      pivotalTwist h k * (M.twist i * M.twist j) := by
    have hmul' := congrArg
      (· * ((M.twist i * M.twist j) * (pivotalTwist h i * pivotalTwist h j))) heq
    have h1' : (M.twist i * M.twist j)⁻¹ * M.twist k *
        (M.twist i * M.twist j * (pivotalTwist h i * pivotalTwist h j)) =
        M.twist k * (pivotalTwist h i * pivotalTwist h j) := by
      field_simp [hti, htj]
    have h2' : (pivotalTwist h i * pivotalTwist h j)⁻¹ * pivotalTwist h k *
        (M.twist i * M.twist j * (pivotalTwist h i * pivotalTwist h j)) =
        pivotalTwist h k * (M.twist i * M.twist j) := by
      field_simp [hpi, hpj]
    rw [h1', h2'] at hmul'
    exact hmul'
  linear_combination heq'

theorem twistChar_sq (h : IsModularRealization M C e) (i : I) :
    twistChar h i ^ 2 = 1 := by
  have h1 := twistChar_mul h (i := i) (j := M.dual i) (k := M.unit)
    (by rw [M.fusion_dual]; simp)
  rw [twistChar_unit h, twistChar_dual h] at h1
  simpa [sq] using h1.symm

theorem pivotalTwist_boson_eq_one_or_neg_one (h : IsModularRealization M C e) {b : I}
    (hb : M.IsOrderTwoBoson b) :
    pivotalTwist h b = 1 ∨ pivotalTwist h b = -1 := by
  have hsq := twistChar_sq h b
  simp only [twistChar, hb.2.2.2, one_div, inv_pow, inv_eq_one] at hsq
  exact sq_eq_one_iff.mp hsq

end PivotalTwistComparison

/-! ### Reindexing Modular Fusion Rings and the Negative-Character Branch -/

namespace ModularFusionRing

section Reindex

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Transport a modular fusion ring along a bijection `e : I ≃ J`. -/
def reindex (M : ModularFusionRing I) (e : I ≃ J) : ModularFusionRing J where
  unit := e M.unit
  dual j := e (M.dual (e.symm j))
  fusion a b c := M.fusion (e.symm a) (e.symm b) (e.symm c)
  qdim j := M.qdim (e.symm j)
  twist j := M.twist (e.symm j)
  sMatrix := Matrix.of fun i j ↦ M.sMatrix (e.symm i) (e.symm j)
  dual_unit := by simp [M.dual_unit]
  dual_dual j := by simp [M.dual_dual]
  fusion_comm a b c := M.fusion_comm (e.symm a) (e.symm b) (e.symm c)
  fusion_unit_left a b := by
    simp [M.fusion_unit_left]
  fusion_dual a b := by
    simp [M.fusion_dual, Equiv.symm_apply_eq]
  qdim_pos j := M.qdim_pos (e.symm j)
  qdim_unit := by simp [M.qdim_unit]
  qdim_dual j := by simp [M.qdim_dual]
  twist_unit := by simp [M.twist_unit]
  twist_dual j := by simp [M.twist_dual]
  norm_twist j := M.norm_twist (e.symm j)
  sMatrix_symm i j := M.sMatrix_symm (e.symm i) (e.symm j)
  sMatrix_unit_left j := by simp [M.sMatrix_unit_left]
  sMatrix_orthog i j := by
    simp only [Matrix.of_apply]
    rw [Fintype.sum_equiv e.symm _
        (fun k ↦ M.sMatrix (e.symm i) k * star (M.sMatrix (e.symm j) k)) (fun _ ↦ rfl),
      M.sMatrix_orthog,
      Fintype.sum_equiv e.symm _ (fun m ↦ M.qdim m ^ 2) (fun _ ↦ rfl)]
    by_cases hij : i = j <;> simp [hij]
  balancing i j := by
    simp only [Matrix.of_apply]
    rw [M.balancing (e.symm i) (e.symm j),
      Fintype.sum_equiv e.symm _
        (fun k ↦ (M.fusion (e.symm i) (e.symm j) k : ℂ) * M.twist k * (M.qdim k : ℂ))
        (fun _ ↦ rfl)]
  verlinde a b c := by
    simp only [Matrix.of_apply]
    rw [M.verlinde (e.symm a) (e.symm b) (e.symm c),
      Fintype.sum_equiv e.symm _ (fun m ↦ M.qdim m ^ 2) (fun _ ↦ rfl),
      Fintype.sum_equiv e.symm _
        (fun x ↦ M.sMatrix (e.symm a) x * M.sMatrix (e.symm b) x *
          star (M.sMatrix (e.symm c) x) / (M.qdim x : ℂ))
        (fun _ ↦ rfl)]

@[simp] lemma reindex_unit (M : ModularFusionRing I) (e : I ≃ J) :
    (M.reindex e).unit = e M.unit := rfl

@[simp] lemma reindex_qdim (M : ModularFusionRing I) (e : I ≃ J) (j : J) :
    (M.reindex e).qdim j = M.qdim (e.symm j) := rfl

@[simp] lemma reindex_twist (M : ModularFusionRing I) (e : I ≃ J) (j : J) :
    (M.reindex e).twist j = M.twist (e.symm j) := rfl

/-- Canonical equivalence `M ≃ M.reindex e`. -/
def reindexEquiv (M : ModularFusionRing I) (e : I ≃ J) : M.Equiv (M.reindex e) where
  toEquiv := e
  map_unit := rfl
  map_fusion a b c := by simp [reindex]
  map_qdim i := by simp [reindex]
  map_twist i := by simp [reindex]
  map_sMatrix i j := by simp [reindex]

end Reindex

section DualSMatrix

variable {I : Type*} [Fintype I] [DecidableEq I] (M : ModularFusionRing I)

/-- Duality conjugates rows of the modular $S$-matrix: `S_{i*, x} = star (S_{i, x})`. -/
theorem sMatrix_dual_left (i x : I) : M.sMatrix (M.dual i) x = star (M.sMatrix i x) := by
  have hD : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero
  have hsum (j : I) :
      ∑ y : I, M.sMatrix j y * M.sMatrix i y =
        ∑ y : I, M.sMatrix j y * star (M.sMatrix (M.dual i) y) := by
    have hv := M.verlinde i j M.unit
    rw [M.fusion_dual, ← globalDim_def] at hv
    have hv' : ∑ y : I, M.sMatrix i y * M.sMatrix j y =
        (if j = M.dual i then (M.globalDim : ℂ) else 0) := by
      have h1 : ∑ y : I, M.sMatrix i y * M.sMatrix j y * star (M.sMatrix M.unit y) /
          (M.qdim y : ℂ) = ∑ y : I, M.sMatrix i y * M.sMatrix j y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hq : (M.qdim y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero y)
        rw [M.sMatrix_unit_left, Complex.star_def, Complex.conj_ofReal,
          mul_div_cancel_right₀ _ hq]
      rw [h1] at hv
      have h2 := congrArg ((M.globalDim : ℂ) * ·) hv
      rw [← mul_assoc, mul_inv_cancel₀ hD, one_mul] at h2
      rw [← h2]; by_cases hji : j = M.dual i <;> simp [hji]
    rw [M.sMatrix_orthog j (M.dual i), ← globalDim_def, ← hv']
    exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  have hdiff : ∑ y : I, (M.sMatrix i y - star (M.sMatrix (M.dual i) y)) *
      (∑ j : I, star (M.sMatrix j x) * M.sMatrix j y) = 0 := by
    calc ∑ y : I, (M.sMatrix i y - star (M.sMatrix (M.dual i) y)) *
            (∑ j : I, star (M.sMatrix j x) * M.sMatrix j y)
        = ∑ j : I, star (M.sMatrix j x) *
            ∑ y : I, (M.sMatrix j y * M.sMatrix i y -
              M.sMatrix j y * star (M.sMatrix (M.dual i) y)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [Finset.sum_sub_distrib, hsum j, sub_self, mul_zero]
  have hsingle : (M.sMatrix i x - star (M.sMatrix (M.dual i) x)) * (M.globalDim : ℂ) = 0 := by
    rw [← hdiff, Finset.sum_eq_single x]
    · rw [M.sMatrix_col_orthog x x]; simp
    · intro y _ hyx; rw [M.sMatrix_col_orthog x y]; simp [Ne.symm hyx]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  have hsub := sub_eq_zero.mp ((mul_eq_zero.mp hsingle).resolve_right hD)
  rw [hsub, star_star]

/-- Frobenius reciprocity for fusion multiplicities: `N_{i, a}^m = N_{i*, m}^a`. -/
theorem fusion_dual_adj (i a m : I) : M.fusion i a m = M.fusion (M.dual i) m a := by
  apply Nat.cast_injective (R := ℂ)
  rw [M.verlinde i a m, M.verlinde (M.dual i) m a]
  congr 1
  have hcongr : ∀ x : I,
      M.sMatrix i x * M.sMatrix a x * star (M.sMatrix m x) / (M.qdim x : ℂ) =
        star (M.sMatrix (M.dual i) x * M.sMatrix m x * star (M.sMatrix a x) /
          (M.qdim x : ℂ)) := by
    intro x
    simp only [Complex.star_def, map_div₀, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, Complex.conj_ofReal]
    have hd : M.sMatrix (M.dual i) x = (starRingEnd ℂ) (M.sMatrix i x) := M.sMatrix_dual_left i x
    rw [hd, Complex.conj_conj]
    ring
  have hreal : star (∑ x : I, M.sMatrix (M.dual i) x * M.sMatrix m x *
      star (M.sMatrix a x) / (M.qdim x : ℂ)) =
      ∑ x : I, M.sMatrix (M.dual i) x * M.sMatrix m x *
        star (M.sMatrix a x) / (M.qdim x : ℂ) := by
    have hD : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero
    have hv := M.verlinde (M.dual i) m a
    rw [← globalDim_def] at hv
    have hval : ∑ x : I, M.sMatrix (M.dual i) x * M.sMatrix m x *
        star (M.sMatrix a x) / (M.qdim x : ℂ) =
        (M.globalDim : ℂ) * (M.fusion (M.dual i) m a : ℂ) := by
      have h2 := congrArg ((M.globalDim : ℂ) * ·) hv
      rw [← mul_assoc, mul_inv_cancel₀ hD, one_mul] at h2
      exact h2.symm
    rw [hval, Complex.star_def, map_mul, Complex.conj_ofReal, map_natCast]
  calc ∑ x : I, M.sMatrix i x * M.sMatrix a x * star (M.sMatrix m x) / (M.qdim x : ℂ)
      = ∑ x : I, star (M.sMatrix (M.dual i) x * M.sMatrix m x *
          star (M.sMatrix a x) / (M.qdim x : ℂ)) := Finset.sum_congr rfl fun x _ ↦ hcongr x
    _ = star (∑ x : I, M.sMatrix (M.dual i) x * M.sMatrix m x *
          star (M.sMatrix a x) / (M.qdim x : ℂ)) := (star_sum ..).symm
    _ = _ := hreal

end DualSMatrix

section BosonGrading

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I} {b : I}

/-- The sign function `ε_b(x) = S_{b, x} / d_x ∈ {±1}` of an order-$2$ boson is multiplicative
on nonzero fusion channels. -/
theorem sMatrix_boson_div_qdim_mul (hb : M.IsOrderTwoBoson b) {x y z : I}
    (hxyz : M.fusion x y z ≠ 0) :
    (M.sMatrix b z / (M.qdim z : ℂ)) =
      (M.sMatrix b x / (M.qdim x : ℂ)) * (M.sMatrix b y / (M.qdim y : ℂ)) := by
  let ε (w : I) : ℝ := if M.sMatrix b w = (M.qdim w : ℂ) then 1 else -1
  have hε (w : I) : M.sMatrix b w = (ε w : ℂ) * (M.qdim w : ℂ) := by
    rcases hb.sMatrix_boson_eq_or_neg w with hw | hw
    · simp [ε, hw]
    · have hne : -(M.qdim w : ℂ) ≠ (M.qdim w : ℂ) := by
        intro h0
        have hq : (M.qdim w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero w)
        have h2 : (2 : ℂ) * (M.qdim w : ℂ) = 0 := by linear_combination -h0
        exact mul_ne_zero (by norm_num) hq h2
      dsimp only [ε]
      simp [hw, hne]
  have hε_div (w : I) : M.sMatrix b w / (M.qdim w : ℂ) = (ε w : ℂ) := by
    rw [hε w, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero w))]
  rw [hε_div z, hε_div x, hε_div y]
  have hchar := M.verlinde_character_law x y b
  rw [hb.2.1, Complex.ofReal_one, one_mul] at hchar
  simp_rw [M.sMatrix_symm _ b, hε] at hchar
  have hreal : (ε x * M.qdim x) * (ε y * M.qdim y) =
      ∑ m : I, (M.fusion x y m : ℝ) * (ε m * M.qdim m) := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using hchar
  have hqmul := M.qdim_mul x y
  have hdiff : ∑ m : I, (M.fusion x y m : ℝ) * (1 - ε x * ε y * ε m) * M.qdim m = 0 := by
    have hεxy : (ε x * ε y) ^ 2 = 1 := by
      dsimp only [ε]; split_ifs <;> norm_num
    have hcalc : ∑ m : I, (M.fusion x y m : ℝ) * (1 - ε x * ε y * ε m) * M.qdim m =
        (M.qdim x * M.qdim y) - (ε x * ε y) * ((ε x * M.qdim x) * (ε y * M.qdim y)) := by
      rw [hreal, hqmul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcalc]
    calc M.qdim x * M.qdim y - ε x * ε y * (ε x * M.qdim x * (ε y * M.qdim y))
        = (1 - (ε x * ε y) ^ 2) * (M.qdim x * M.qdim y) := by ring
      _ = 0 := by rw [hεxy]; ring
  have hnonneg : ∀ m ∈ (Finset.univ : Finset I),
      0 ≤ (M.fusion x y m : ℝ) * (1 - ε x * ε y * ε m) * M.qdim m := by
    intro m _
    have hεm : ε x * ε y * ε m ≤ 1 := by
      dsimp only [ε]; split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hεm)) (M.qdim_pos m).le
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff z (Finset.mem_univ z)
  have h1 : 1 - ε x * ε y * ε z = 0 := by
    have hfne : (M.fusion x y z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hxyz
    have h2 := (mul_eq_zero.mp hzero).resolve_right (M.qdim_ne_zero z)
    exact (mul_eq_zero.mp h2).resolve_left hfne
  have hεz : ε z = ε x * ε y := by
    have hεz_sq : ε z ^ 2 = 1 := by dsimp only [ε]; split_ifs <;> norm_num
    calc ε z = ε x * ε y * ε z ^ 2 + (1 - ε x * ε y * ε z) * ε z := by ring
      _ = ε x * ε y := by rw [hεz_sq, h1]; ring
  exact_mod_cast hεz

/-- The dyslectic locus `Dys(b)` of an order-$2$ boson is closed under duality. -/
theorem dual_mem_dyslecticLocus (_hb : M.IsOrderTwoBoson b) {x : I}
    (hx : x ∈ M.dyslecticLocus b) : M.dual x ∈ M.dyslecticLocus b := by
  rw [mem_dyslecticLocus] at hx ⊢
  rw [M.sMatrix_symm, M.sMatrix_dual_left, M.sMatrix_symm, hx, Complex.star_def,
    Complex.conj_ofReal, M.qdim_dual]

/-- The dyslectic locus `Dys(b)` of an order-$2$ boson is closed under fusion. -/
theorem fusion_mem_dyslecticLocus (hb : M.IsOrderTwoBoson b) {x y z : I}
    (hx : x ∈ M.dyslecticLocus b) (hy : y ∈ M.dyslecticLocus b)
    (hxyz : M.fusion x y z ≠ 0) : z ∈ M.dyslecticLocus b := by
  rw [mem_dyslecticLocus] at hx hy ⊢
  have h := sMatrix_boson_div_qdim_mul hb hxyz
  rw [hx, hy, div_self (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)),
    div_self (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero y)), mul_one] at h
  exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero z))).mp h

/-- Every `ℤ/2ℤ`-grading fusion-ring character `χ` on a modular fusion ring `M` is realized as
the $S$-matrix row `S_{g, x} / d_x` of a simple current `g : I`. -/
theorem exists_grading_current (χ : I → ℂ) (hunit : χ M.unit = 1)
    (hdual : ∀ i, χ (M.dual i) = χ i)
    (hmul : ∀ i j k, M.fusion i j k ≠ 0 → χ k = χ i * χ j) :
    ∃ g : I, M.qdim g = 1 ∧ ∀ x : I, M.sMatrix g x = χ x * (M.qdim x : ℂ) := by
  have hχ_sq (i : I) : χ i ^ 2 = 1 := by
    have h1 := hmul i (M.dual i) M.unit (by rw [M.fusion_dual]; simp)
    rw [hunit, hdual] at h1
    simpa [sq] using h1.symm
  have hχ_star (i : I) : star (χ i) = χ i := by
    rcases sq_eq_one_iff.mp (hχ_sq i) with h | h <;> simp [h]
  have hchar_mul (a b' : I) :
      ∑ m : I, (M.fusion a b' m : ℂ) * (χ m * (M.qdim m : ℂ)) =
        (χ a * (M.qdim a : ℂ)) * (χ b' * (M.qdim b' : ℂ)) := by
    have h1 : ∑ m : I, (M.fusion a b' m : ℂ) * (χ m * (M.qdim m : ℂ)) =
        (χ a * χ b') * ∑ m : I, (M.fusion a b' m : ℂ) * (M.qdim m : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : M.fusion a b' m = 0
      · simp [hm]
      · rw [hmul a b' m hm]; ring
    rw [h1]
    have hq : (∑ m : I, (M.fusion a b' m : ℂ) * (M.qdim m : ℂ)) =
        (M.qdim a : ℂ) * (M.qdim b' : ℂ) := by
      have h := congrArg Complex.ofReal (M.qdim_mul a b')
      simpa [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using h.symm
    rw [hq]; ring
  let c (k : I) : ℂ := ∑ a : I, χ a * (M.qdim a : ℂ) * star (M.sMatrix a k)
  have hsum_c : ∑ k : I, c k * M.sMatrix k M.unit = (M.globalDim : ℂ) := by
    calc ∑ k : I, c k * M.sMatrix k M.unit
        = ∑ a : I, χ a * (M.qdim a : ℂ) *
            ∑ k : I, star (M.sMatrix a k) * M.sMatrix k M.unit := by
          simp_rw [c, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = χ M.unit * (M.qdim M.unit : ℂ) * (M.globalDim : ℂ) := by
          rw [Finset.sum_eq_single M.unit]
          · have hcol := M.sMatrix_col_orthog M.unit M.unit
            simp only [↓reduceIte] at hcol
            have hcol' : ∑ k : I, star (M.sMatrix M.unit k) * M.sMatrix k M.unit =
                (M.globalDim : ℂ) := by
              rw [← hcol]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [M.sMatrix_symm k M.unit]
            rw [hcol']
          · intro a _ ha
            have hcol := M.sMatrix_col_orthog a M.unit
            simp only [ha, ↓reduceIte] at hcol
            have hcol' : ∑ k : I, star (M.sMatrix a k) * M.sMatrix k M.unit = 0 := by
              rw [← hcol]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [M.sMatrix_symm k a]
            rw [hcol', mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ = (M.globalDim : ℂ) := by simp [hunit, M.qdim_unit]
  have hex : ∃ g : I, c g ≠ 0 := by
    by_contra h0
    push Not at h0
    have hzero : ∑ k : I, c k * M.sMatrix k M.unit = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [h0 k, zero_mul]
    rw [hsum_c] at hzero
    exact Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero hzero
  obtain ⟨g, hcg⟩ := hex
  have heig (i : I) : (star (M.sMatrix i g) / (M.qdim g : ℂ)) * c g =
      (χ i * (M.qdim i : ℂ)) * c g := by
    have hqg : (M.qdim g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero g)
    calc (star (M.sMatrix i g) / (M.qdim g : ℂ)) * c g
        = ∑ a : I, (χ a * (M.qdim a : ℂ)) *
            (star (M.sMatrix i g) * star (M.sMatrix a g) / (M.qdim g : ℂ)) := by
          dsimp only [c]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a : I, (χ a * (M.qdim a : ℂ)) *
            ∑ m : I, (M.fusion i a m : ℂ) * star (M.sMatrix m g) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          congr 1
          have hcl := congrArg star (M.verlinde_character_law i a g)
          simp only [Complex.star_def, map_mul, map_sum, map_natCast,
            Complex.conj_ofReal] at hcl
          rw [div_eq_iff hqg, mul_comm (∑ m : I, _)]
          simp only [Complex.star_def]
          exact hcl
      _ = ∑ m : I, star (M.sMatrix m g) *
            ∑ a : I, (M.fusion (M.dual i) m a : ℂ) * (χ a * (M.qdim a : ℂ)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun a _ ↦ by
            rw [M.fusion_dual_adj i a m]; ring
      _ = ∑ m : I, star (M.sMatrix m g) *
            ((χ (M.dual i) * (M.qdim (M.dual i) : ℂ)) * (χ m * (M.qdim m : ℂ))) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hchar_mul (M.dual i) m]
      _ = (χ i * (M.qdim i : ℂ)) * c g := by
          dsimp only [c]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hdual i, M.qdim_dual i]; ring
  have hS_pre (i : I) : M.sMatrix g i = χ i * (M.qdim i : ℂ) * (M.qdim g : ℂ) := by
    have hqg : (M.qdim g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero g)
    have h1 : star (M.sMatrix i g) / (M.qdim g : ℂ) = χ i * (M.qdim i : ℂ) :=
      mul_right_cancel₀ hcg (heig i)
    have h2 : star (M.sMatrix i g) = χ i * (M.qdim i : ℂ) * (M.qdim g : ℂ) :=
      (div_eq_iff hqg).mp h1
    have h3 := congrArg star h2
    rw [star_star, Complex.star_def, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal] at h3
    have hχ' : (starRingEnd ℂ) (χ i) = χ i := hχ_star i
    rw [hχ'] at h3
    rw [M.sMatrix_symm g i, h3]
  have hqg1 : M.qdim g = 1 := by
    have horth := M.sMatrix_orthog g g
    simp only [↓reduceIte, ← globalDim_def] at horth
    have hsum : ∑ k : I, M.sMatrix g k * star (M.sMatrix g k) =
        ((M.qdim g ^ 2 * M.globalDim : ℝ) : ℂ) := by
      have hterm (k : I) : M.sMatrix g k * star (M.sMatrix g k) =
          (χ k * (M.qdim k : ℂ) * (M.qdim g : ℂ)) *
            (χ k * (M.qdim k : ℂ) * (M.qdim g : ℂ)) := by
        rw [hS_pre k, Complex.star_def, map_mul, map_mul, Complex.conj_ofReal,
          Complex.conj_ofReal]
        have hχ' : (starRingEnd ℂ) (χ k) = χ k := hχ_star k
        rw [hχ']
      calc ∑ k : I, M.sMatrix g k * star (M.sMatrix g k)
          = ∑ k : I, (χ k * (M.qdim k : ℂ) * (M.qdim g : ℂ)) *
              (χ k * (M.qdim k : ℂ) * (M.qdim g : ℂ)) :=
            Finset.sum_congr rfl fun k _ ↦ hterm k
        _ = (M.qdim g : ℂ) ^ 2 * ∑ k : I, (χ k ^ 2) * (M.qdim k : ℂ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (M.qdim g : ℂ) ^ 2 * ∑ k : I, (M.qdim k : ℂ) ^ 2 := by
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ by rw [hχ_sq k, one_mul]
        _ = ((M.qdim g ^ 2 * M.globalDim : ℝ) : ℂ) := by
            rw [globalDim_def]; push_cast; rfl
    rw [hsum] at horth
    have hreal : M.qdim g ^ 2 * M.globalDim = M.globalDim := Complex.ofReal_injective horth
    have hsq : M.qdim g ^ 2 = 1 :=
      mul_right_cancel₀ M.globalDim_ne_zero (by linarith)
    nlinarith [M.qdim_pos g, hsq]
  refine ⟨g, hqg1, fun x ↦ ?_⟩
  rw [hS_pre x, hqg1, Complex.ofReal_one, mul_one]

/-- **Negative-character boson condensation**: if a modular fusion ring `M` with an order-$2$
boson `b` carries a `ℤ/2ℤ` fusion-ring character `χ` with `χ b = -1`, then the condensed core
is realized directly by restricting to `{x ∈ Dys(b) | χ x = 1}` via
`ExistsModularRealization.restrict`. -/
theorem dyslectic_condensation_of_neg_char {M : ModularFusionRing I}
    (hM : ExistsModularRealization M) {b : I} (hb : M.IsOrderTwoBoson b)
    (orb fix : Finset I) (hunit : M.unit ∈ orb)
    (hp : M.IsDyslecticOrbitPartition hb orb fix)
    (χ : I → ℂ) (hχ_unit : χ M.unit = 1) (hχ_dual : ∀ i, χ (M.dual i) = χ i)
    (hχ_mul : ∀ i j k, M.fusion i j k ≠ 0 → χ k = χ i * χ j) (hχ_b : χ b = -1) :
    ∃ M_cond : ModularFusionRing (DyslecticCore orb fix),
      M.IsCondensedCoreRing orb fix hunit (_root_.Equiv.refl _) M_cond ∧
      ExistsModularRealization M_cond := by
  classical
  have hχ_sq (i : I) : χ i ^ 2 = 1 := by
    have h1 := hχ_mul i (M.dual i) M.unit (by rw [M.fusion_dual]; simp)
    rw [hχ_unit, hχ_dual] at h1
    simpa [sq] using h1.symm
  have hχ_ne_zero (i : I) : χ i ≠ 0 := by
    intro h0; have h1 := hχ_sq i; rw [h0, zero_pow (by norm_num)] at h1; norm_num at h1
  have hχ_pm (i : I) : χ i = 1 ∨ χ i = -1 := sq_eq_one_iff.mp (hχ_sq i)
  have hχ_act (x : I) : χ (hb.act x) = -χ x := by
    have h1 := hχ_mul b x (hb.act x) (by rw [hb.fusion_boson_eq]; simp)
    rw [hχ_b] at h1; simpa using h1
  have hfix_empty : fix = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [hp.fix_eq, Finset.mem_filter] at hx
    have h1 := hχ_act x
    rw [hx.2] at h1
    have h2 : (2 : ℂ) * χ x = 0 := by linear_combination h1
    exact mul_ne_zero (by norm_num) (hχ_ne_zero x) h2
  obtain ⟨g, hqg, hSg⟩ := exists_grading_current χ hχ_unit hχ_dual hχ_mul
  let hbg : I := hb.act g
  have hSbg (x : I) : M.sMatrix hbg x = M.sMatrix b x * χ x := by
    have hchar := M.verlinde_character_law b g x
    rw [Finset.sum_eq_single hbg] at hchar
    · simp only [hbg, hb.fusion_boson_eq, ↓reduceIte, Nat.cast_one, one_mul, hSg x] at hchar
      have hqx : (M.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)
      exact mul_left_cancel₀ hqx (by linear_combination -hchar)
    · intro m _ hm; simp [hbg, hb.fusion_boson_eq, hm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let J : Finset I := (M.dyslecticLocus b).filter fun x ↦ χ x = 1
  have hunitJ : M.unit ∈ J := Finset.mem_filter.mpr ⟨unit_mem_dyslecticLocus hb, hχ_unit⟩
  have hdualJ : ∀ i ∈ J, M.dual i ∈ J := fun i hi ↦ by
    rcases Finset.mem_filter.mp hi with ⟨hd, hχ⟩
    exact Finset.mem_filter.mpr ⟨dual_mem_dyslecticLocus hb hd, by rw [hχ_dual, hχ]⟩
  have hfusionJ : ∀ i ∈ J, ∀ j ∈ J, ∀ k : I, M.fusion i j k ≠ 0 → k ∈ J := by
    intro i hi j hj k hijk
    rcases Finset.mem_filter.mp hi with ⟨hdi, hχi⟩
    rcases Finset.mem_filter.mp hj with ⟨hdj, hχj⟩
    refine Finset.mem_filter.mpr ⟨fusion_mem_dyslecticLocus hb hdi hdj hijk, ?_⟩
    rw [hχ_mul i j k hijk, hχi, hχj, mul_one]
  have hεg : M.sMatrix b g / (M.qdim g : ℂ) = -1 := by
    rw [M.sMatrix_symm, hSg b, hχ_b, hb.2.1, hqg]; norm_num
  have hεbg : M.sMatrix b hbg / (M.qdim hbg : ℂ) = -1 := by
    have hmul := sMatrix_boson_div_qdim_mul hb (x := b) (y := g) (z := hbg)
      (by rw [hb.fusion_boson_eq]; simp [hbg])
    have hεb : M.sMatrix b b / (M.qdim b : ℂ) = 1 := by
      have hbb := (mem_dyslecticLocus M b b).mp (boson_mem_dyslecticLocus hb)
      rw [hbb, div_self (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero b))]
    rw [hmul, hεb, hεg, one_mul]
  have hind (k : I) :
      (M.sMatrix M.unit k + M.sMatrix b k + M.sMatrix g k + M.sMatrix hbg k) / (M.qdim k : ℂ) =
        if k ∈ J then 4 else 0 := by
    have hqk : (M.qdim k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero k)
    rw [M.sMatrix_unit_left, hSg k, hSbg k]
    rcases hb.sMatrix_boson_eq_or_neg k with hbk | hbk
    · rcases hχ_pm k with hχk | hχk
      · have hkJ : k ∈ J := Finset.mem_filter.mpr ⟨(mem_dyslecticLocus M b k).mpr hbk, hχk⟩
        simp only [hkJ, ↓reduceIte, hbk, hχk]; field_simp [hqk]; ring
      · have hkJ : k ∉ J := fun h ↦ by
          have := (Finset.mem_filter.mp h).2; rw [hχk] at this; norm_num at this
        simp only [hkJ, ↓reduceIte, hbk, hχk]; field_simp [hqk]; ring
    · have hkJ : k ∉ J := fun h ↦ by
        have hd := (mem_dyslecticLocus M b k).mp (Finset.mem_filter.mp h).1
        rw [hbk] at hd
        have h2 : (2 : ℂ) * (M.qdim k : ℂ) = 0 := by linear_combination -hd
        exact mul_ne_zero (by norm_num) hqk h2
      simp only [hkJ, ↓reduceIte, hbk]; field_simp [hqk]; ring
  have hsumJ_raw (i j : I) (hi : i ∈ J) (hj : j ∈ J) :
      ∑ k ∈ J, M.sMatrix i k * star (M.sMatrix j k) =
        if i = j then (M.globalDim : ℂ) / 4 else 0 := by
    have hD : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero
    have hstep : (4 : ℂ) * ∑ k ∈ J, M.sMatrix i k * star (M.sMatrix j k) =
        (M.globalDim : ℂ) * ((M.fusion M.unit i j : ℂ) + (M.fusion b i j : ℂ) +
          (M.fusion g i j : ℂ) + (M.fusion hbg i j : ℂ)) := by
      have h1 : (4 : ℂ) * ∑ k ∈ J, M.sMatrix i k * star (M.sMatrix j k) =
          ∑ k : I,
            ((if k ∈ J then (4 : ℂ) else 0) * (M.sMatrix i k * star (M.sMatrix j k))) := by
        rw [Finset.mul_sum]
        have hfilt : ∑ k : I, (if k ∈ J then (4 : ℂ) * (M.sMatrix i k * star (M.sMatrix j k))
            else 0) = ∑ k ∈ J, (4 : ℂ) * (M.sMatrix i k * star (M.sMatrix j k)) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [← hfilt]
        refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      have h2 (u : I) :
          ∑ k : I, M.sMatrix u k * M.sMatrix i k * star (M.sMatrix j k) / (M.qdim k : ℂ) =
            (M.globalDim : ℂ) * (M.fusion u i j : ℂ) := by
        have hv := M.verlinde u i j
        rw [← globalDim_def] at hv
        have h3 := congrArg ((M.globalDim : ℂ) * ·) hv
        rw [← mul_assoc, mul_inv_cancel₀ hD, one_mul] at h3
        exact h3.symm
      rw [h1]
      simp_rw [← hind]
      calc ∑ k : I, ((M.sMatrix M.unit k + M.sMatrix b k + M.sMatrix g k + M.sMatrix hbg k) /
              (M.qdim k : ℂ)) * (M.sMatrix i k * star (M.sMatrix j k))
          = (∑ k : I, M.sMatrix M.unit k * M.sMatrix i k *
              star (M.sMatrix j k) / (M.qdim k : ℂ)) +
            (∑ k : I, M.sMatrix b k * M.sMatrix i k * star (M.sMatrix j k) / (M.qdim k : ℂ)) +
            (∑ k : I, M.sMatrix g k * M.sMatrix i k * star (M.sMatrix j k) / (M.qdim k : ℂ)) +
            (∑ k : I, M.sMatrix hbg k * M.sMatrix i k *
              star (M.sMatrix j k) / (M.qdim k : ℂ)) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = _ := by rw [h2 M.unit, h2 b, h2 g, h2 hbg]; ring
    have hnb : M.fusion b i j = 0 := by
      by_contra hne
      have h := hχ_mul b i j hne
      rw [hχ_b, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2] at h
      norm_num at h
    have hng : M.fusion g i j = 0 := by
      by_contra hne
      have h := sMatrix_boson_div_qdim_mul hb hne
      have hdi := (mem_dyslecticLocus M b i).mp (Finset.mem_filter.mp hi).1
      have hdj := (mem_dyslecticLocus M b j).mp (Finset.mem_filter.mp hj).1
      rw [hdi, hdj, div_self (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero i)),
        div_self (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero j)), hεg] at h
      norm_num at h
    have hnbg : M.fusion hbg i j = 0 := by
      by_contra hne
      have h := sMatrix_boson_div_qdim_mul hb hne
      have hdi := (mem_dyslecticLocus M b i).mp (Finset.mem_filter.mp hi).1
      have hdj := (mem_dyslecticLocus M b j).mp (Finset.mem_filter.mp hj).1
      rw [hdi, hdj, div_self (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero i)),
        div_self (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero j)), hεbg] at h
      norm_num at h
    rw [hnb, hng, hnbg, M.fusion_unit_left] at hstep
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte] at hstep ⊢
      push_cast at hstep; linear_combination hstep / 4
    · simp only [hij, ↓reduceIte] at hstep ⊢
      push_cast at hstep; linear_combination hstep / 4
  have hdimJ : ((∑ m ∈ J, M.qdim m ^ 2 : ℝ) : ℂ) = (M.globalDim : ℂ) / 4 := by
    have hu := hsumJ_raw M.unit M.unit hunitJ hunitJ
    simp only [↓reduceIte] at hu
    rw [← hu, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [M.sMatrix_unit_left, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow, sq]
  have horthogJ : ∀ i ∈ J, ∀ j ∈ J, ∑ k ∈ J, M.sMatrix i k * star (M.sMatrix j k) =
      if i = j then ((∑ m ∈ J, M.qdim m ^ 2 : ℝ) : ℂ) else 0 := by
    intro i hi j hj; rw [hsumJ_raw i j hi hj, hdimJ]
  have horb_sub_dys (u : I) (hu : u ∈ orb) : u ∈ M.dyslecticLocus b := by
    rw [← hp.union_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)
  let toJ : DyslecticCore orb fix → {i // i ∈ J}
    | Sum.inl u =>
        if hχu : χ u.1 = 1 then
          ⟨u.1, Finset.mem_filter.mpr ⟨horb_sub_dys u.1 u.2, hχu⟩⟩
        else
          ⟨hb.act u.1, Finset.mem_filter.mpr
            ⟨(act_mem_dyslecticLocus_iff hb u.1).mpr (horb_sub_dys u.1 u.2), by
              have hneg : χ u.1 = -1 := (hχ_pm u.1).resolve_left hχu
              rw [hχ_act u.1, hneg]; ring⟩⟩
    | Sum.inr p => (by exfalso; rw [hfix_empty] at p; exact Finset.notMem_empty _ p.1.2)
  let fromJ (x : {i // i ∈ J}) : DyslecticCore orb fix :=
    if hx : x.1 ∈ orb then Sum.inl ⟨x.1, hx⟩
    else Sum.inl ⟨hb.act x.1, by
      have hd : x.1 ∈ M.dyslecticLocus b := (Finset.mem_filter.mp x.2).1
      rw [← hp.union_eq, hfix_empty, Finset.union_empty, Finset.mem_union] at hd
      have himg : x.1 ∈ orb.image hb.act := hd.resolve_left hx
      rcases Finset.mem_image.mp himg with ⟨u, hu, hux⟩
      rw [← hux, hb.act_act]; exact hu⟩
  let eJ : DyslecticCore orb fix ≃ {i // i ∈ J} :=
    { toFun := toJ
      invFun := fromJ
      left_inv := fun y ↦ by
        rcases y with u | p
        · by_cases hχu : χ u.1 = 1
          · simp only [toJ, fromJ, hχu, ↓reduceDIte, u.2]
          · have hnot : hb.act u.1 ∉ orb := fun hmem ↦
              Finset.disjoint_left.mp hp.disjoint_orb_image hmem
                (Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩)
            simp only [toJ, fromJ, hχu, ↓reduceDIte, hnot, hb.act_act]
        · exfalso; rw [hfix_empty] at p; exact Finset.notMem_empty _ p.1.2
      right_inv := fun x ↦ by
        have hχx : χ x.1 = 1 := (Finset.mem_filter.mp x.2).2
        by_cases hmem : x.1 ∈ orb
        · simp only [fromJ, toJ, hmem, ↓reduceDIte, hχx]
        · have hχact : χ (hb.act x.1) ≠ 1 := by
            rw [hχ_act x.1, hχx]; norm_num
          simp only [fromJ, toJ, hmem, ↓reduceDIte, hχact]
          exact Subtype.ext (hb.act_act x.1) }
  let M_sub := M.restrict J hunitJ hdualJ hfusionJ horthogJ
  let M_cond := M_sub.reindex eJ.symm
  refine ⟨M_cond, ?_, (hM.restrict hunitJ hdualJ hfusionJ horthogJ).of_equiv
    (M_sub.reindexEquiv eJ.symm)⟩
  refine ⟨?_, fun y ↦ ?_, fun y ↦ ?_, fun u v ↦ ?_, fun _ p ↦ ?_, fun p _ ↦ ?_⟩
  · change eJ.symm ⟨M.unit, hunitJ⟩ = Sum.inl ⟨M.unit, hunit⟩
    rw [Equiv.symm_apply_eq]
    symm
    change toJ (Sum.inl ⟨M.unit, hunit⟩) = ⟨M.unit, hunitJ⟩
    simp only [toJ, hχ_unit, ↓reduceDIte]
  · rcases y with u | p
    · change M.qdim (toJ (Sum.inl u)).1 = M.qdim u.1
      dsimp only [toJ]; split_ifs <;> simp [hb.qdim_act]
    · exfalso; rw [hfix_empty] at p; exact Finset.notMem_empty _ p.1.2
  · rcases y with u | p
    · change M.twist (toJ (Sum.inl u)).1 = M.twist u.1
      dsimp only [toJ]; split_ifs
      · rfl
      · exact (mem_dyslecticLocus_iff_twist_act hb u.1).mp (horb_sub_dys u.1 u.2)
    · exfalso; rw [hfix_empty] at p; exact Finset.notMem_empty _ p.1.2
  · change M.sMatrix (toJ (Sum.inl u)).1 (toJ (Sum.inl v)).1 = M.sMatrix u.1 v.1
    have hu_dys : u.1 ∈ M.dyslecticLocus b := horb_sub_dys u.1 u.2
    have hv_dys : v.1 ∈ M.dyslecticLocus b := horb_sub_dys v.1 v.2
    dsimp only [toJ]
    split_ifs
    · rfl
    · exact hb.sMatrix_act_right hu_dys v.1
    · exact hb.sMatrix_act_left u.1 hv_dys
    · rw [hb.sMatrix_act_left u.1 ((act_mem_dyslecticLocus_iff hb v.1).mpr hv_dys),
        hb.sMatrix_act_right hu_dys v.1]
  · exfalso; rw [hfix_empty] at p; exact Finset.notMem_empty _ p.1.2
  · exfalso; rw [hfix_empty] at p; exact Finset.notMem_empty _ p.1.2

end BosonGrading

end ModularFusionRing

/-! ### Special Symmetric Commutative Frobenius Algebras -/

section SpecialFrobenius

/-- A commutative special symmetric Frobenius algebra structure on a commutative monoid object `A`
in a braided monoidal category `C`, with invertible Frobenius normalization
`specialIso : 𝟙_ C ≅ 𝟙_ C` satisfying `c_A ≫ μ_A = specialIso.hom ≫ η_A`. In a `𝕜`-linear
category where `c_A ≫ μ_A = β • η_A` for an invertible scalar `β`, `specialIso.hom = β • 𝟙 (𝟙_ C)`
and `specialIso.inv = β⁻¹ • 𝟙 (𝟙_ C)`. -/
class SpecialFrobeniusAlgebra {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A] where
  /-- The Frobenius counit `ε_A : A ⟶ 𝟙_ C`. -/
  counit : A ⟶ 𝟙_ C
  /-- The Frobenius copairing `c_A : 𝟙_ C ⟶ A ⊗ A`. -/
  copairing : 𝟙_ C ⟶ A ⊗ A
  /-- The invertible Frobenius normalization endomorphism `β_A : 𝟙_ C ≅ 𝟙_ C` appearing in
  `c_A ≫ μ_A = β_A.hom ≫ η_A`. -/
  specialIso : 𝟙_ C ≅ 𝟙_ C
  /-- The unit-counit normalization `η_A ≫ ε_A = 𝟙 (𝟙_ C)`. -/
  unit_counit : η[A] ≫ counit = 𝟙 (𝟙_ C)
  /-- Specialness: `c_A ≫ μ_A = specialIso.hom ≫ η_A`. -/
  copairing_mul : copairing ≫ μ[A] = specialIso.hom ≫ η[A]
  /-- Right counit axiom: `c_A ≫ (A ◁ ε_A) ≫ ρ_A = η_A`. -/
  copairing_counit_right : copairing ≫ A ◁ counit ≫ (ρ_ A).hom = η[A]
  /-- Left counit axiom: `c_A ≫ (ε_A ▷ A) ≫ λ_A = η_A`. -/
  copairing_counit_left : copairing ≫ counit ▷ A ≫ (λ_ A).hom = η[A]
  /-- Frobenius balancing relating left and right multiplication on the copairing. -/
  frobenius :
    (ρ_ A).inv ≫ A ◁ copairing ≫ (α_ A A A).inv ≫ μ[A] ▷ A =
      (λ_ A).inv ≫ copairing ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]
  /-- Symmetry of the Frobenius copairing under the braiding. -/
  copairing_braiding : copairing ≫ (β_ A A).hom = copairing

end SpecialFrobenius

/-! ### Construction of the Commutative Frobenius Algebra `A = 𝟙_ C ⊞ B` -/

section BosonAlgebra

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [MonoidalCategory C] [MonoidalPreadditive C]

private lemma hom_ext_biprod_left {X Y Z W : C} {f g : (X ⊞ Y) ⊗ Z ⟶ W}
    (hl : biprod.inl ▷ Z ≫ f = biprod.inl ▷ Z ≫ g)
    (hr : biprod.inr ▷ Z ≫ f = biprod.inr ▷ Z ≫ g) : f = g := by
  have hid : (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : X ⊞ Y ⟶ X ⊞ Y) ▷ Z =
      𝟙 ((X ⊞ Y) ⊗ Z) := by
    rw [biprod.total, id_whiskerRight]
  calc f = 𝟙 ((X ⊞ Y) ⊗ Z) ≫ f := (Category.id_comp f).symm
    _ = (biprod.fst ▷ Z ≫ biprod.inl ▷ Z + biprod.snd ▷ Z ≫ biprod.inr ▷ Z) ≫ f := by
      rw [← hid, MonoidalPreadditive.add_whiskerRight, comp_whiskerRight, comp_whiskerRight]
    _ = (biprod.fst ▷ Z ≫ biprod.inl ▷ Z + biprod.snd ▷ Z ≫ biprod.inr ▷ Z) ≫ g := by
      simp only [Preadditive.add_comp, Category.assoc, hl, hr]
    _ = 𝟙 ((X ⊞ Y) ⊗ Z) ≫ g := by
      rw [← hid, MonoidalPreadditive.add_whiskerRight, comp_whiskerRight, comp_whiskerRight]
    _ = g := Category.id_comp g

private lemma hom_ext_biprod_right {X Y Z W : C} {f g : Z ⊗ (X ⊞ Y) ⟶ W}
    (hl : Z ◁ biprod.inl ≫ f = Z ◁ biprod.inl ≫ g)
    (hr : Z ◁ biprod.inr ≫ f = Z ◁ biprod.inr ≫ g) : f = g := by
  have hid : Z ◁ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : X ⊞ Y ⟶ X ⊞ Y) =
      𝟙 (Z ⊗ (X ⊞ Y)) := by
    rw [biprod.total, whiskerLeft_id]
  calc f = 𝟙 (Z ⊗ (X ⊞ Y)) ≫ f := (Category.id_comp f).symm
    _ = (Z ◁ biprod.fst ≫ Z ◁ biprod.inl + Z ◁ biprod.snd ≫ Z ◁ biprod.inr) ≫ f := by
      rw [← hid, MonoidalPreadditive.whiskerLeft_add, whiskerLeft_comp, whiskerLeft_comp]
    _ = (Z ◁ biprod.fst ≫ Z ◁ biprod.inl + Z ◁ biprod.snd ≫ Z ◁ biprod.inr) ≫ g := by
      simp only [Preadditive.add_comp, Category.assoc, hl, hr]
    _ = 𝟙 (Z ⊗ (X ⊞ Y)) ≫ g := by
      rw [← hid, MonoidalPreadditive.whiskerLeft_add, whiskerLeft_comp, whiskerLeft_comp]
    _ = g := Category.id_comp g

private lemma hom_ext_biprod_tensor {X Y W : C} {f g : (X ⊞ Y) ⊗ (X ⊞ Y) ⟶ W}
    (hll : (biprod.inl ⊗ₘ biprod.inl) ≫ f = (biprod.inl ⊗ₘ biprod.inl) ≫ g)
    (hlr : (biprod.inl ⊗ₘ biprod.inr) ≫ f = (biprod.inl ⊗ₘ biprod.inr) ≫ g)
    (hrl : (biprod.inr ⊗ₘ biprod.inl) ≫ f = (biprod.inr ⊗ₘ biprod.inl) ≫ g)
    (hrr : (biprod.inr ⊗ₘ biprod.inr) ≫ f = (biprod.inr ⊗ₘ biprod.inr) ≫ g) :
    f = g := by
  apply hom_ext_biprod_left
  · apply hom_ext_biprod_right
    · simpa only [tensorHom_def', Category.assoc] using hll
    · simpa only [tensorHom_def', Category.assoc] using hlr
  · apply hom_ext_biprod_right
    · simpa only [tensorHom_def', Category.assoc] using hrl
    · simpa only [tensorHom_def', Category.assoc] using hrr

private lemma hom_ext_biprod_tensor_left {X Y Z W : C} {f g : ((X ⊞ Y) ⊗ (X ⊞ Y)) ⊗ Z ⟶ W}
    (hll : (biprod.inl ⊗ₘ biprod.inl) ▷ Z ≫ f = (biprod.inl ⊗ₘ biprod.inl) ▷ Z ≫ g)
    (hlr : (biprod.inl ⊗ₘ biprod.inr) ▷ Z ≫ f = (biprod.inl ⊗ₘ biprod.inr) ▷ Z ≫ g)
    (hrl : (biprod.inr ⊗ₘ biprod.inl) ▷ Z ≫ f = (biprod.inr ⊗ₘ biprod.inl) ▷ Z ≫ g)
    (hrr : (biprod.inr ⊗ₘ biprod.inr) ▷ Z ≫ f =
      (biprod.inr ⊗ₘ biprod.inr) ▷ Z ≫ g) :
    f = g := by
  let e1 : (X ⊞ Y) ⊗ (X ⊞ Y) ⟶ (X ⊞ Y) ⊗ (X ⊞ Y) :=
    (biprod.fst ⊗ₘ biprod.fst) ≫ (biprod.inl ⊗ₘ biprod.inl) +
    (biprod.fst ⊗ₘ biprod.snd) ≫ (biprod.inl ⊗ₘ biprod.inr) +
    (biprod.snd ⊗ₘ biprod.fst) ≫ (biprod.inr ⊗ₘ biprod.inl) +
    (biprod.snd ⊗ₘ biprod.snd) ≫ (biprod.inr ⊗ₘ biprod.inr)
  have he1 : e1 = 𝟙 ((X ⊞ Y) ⊗ (X ⊞ Y)) := by
    apply hom_ext_biprod_tensor <;> simp [e1]
  have hid : e1 ▷ Z = 𝟙 (((X ⊞ Y) ⊗ (X ⊞ Y)) ⊗ Z) := by rw [he1, id_whiskerRight]
  calc f = 𝟙 _ ≫ f := (Category.id_comp f).symm
    _ = e1 ▷ Z ≫ f := by rw [hid]
    _ = e1 ▷ Z ≫ g := by
      simp only [e1, MonoidalPreadditive.add_whiskerRight, comp_whiskerRight,
        Preadditive.add_comp, Category.assoc, hll, hlr, hrl, hrr]
    _ = 𝟙 _ ≫ g := by rw [hid]
    _ = g := Category.id_comp g

/-- Multiplication on `𝟙_ C ⊞ B` built from a square isomorphism `m : B ⊗ B ≅ 𝟙_ C`. -/
noncomputable def bosonMul {B : C} (m : B ⊗ B ≅ 𝟙_ C) :
    (𝟙_ C ⊞ B) ⊗ (𝟙_ C ⊞ B) ⟶ 𝟙_ C ⊞ B :=
  (biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ C)).hom ≫ biprod.inl +
  (biprod.fst ⊗ₘ biprod.snd) ≫ (λ_ B).hom ≫ biprod.inr +
  (biprod.snd ⊗ₘ biprod.fst) ≫ (ρ_ B).hom ≫ biprod.inr +
  (biprod.snd ⊗ₘ biprod.snd) ≫ m.hom ≫ biprod.inl

@[reassoc (attr := simp)]
theorem inl_inl_bosonMul {B : C} (m : B ⊗ B ≅ 𝟙_ C) :
    (biprod.inl ⊗ₘ biprod.inl) ≫ bosonMul m = (λ_ (𝟙_ C)).hom ≫ biprod.inl := by
  simp [bosonMul, tensorHom_comp_tensorHom_assoc]

@[reassoc (attr := simp)]
theorem inl_inr_bosonMul {B : C} (m : B ⊗ B ≅ 𝟙_ C) :
    (biprod.inl ⊗ₘ biprod.inr) ≫ bosonMul m = (λ_ B).hom ≫ biprod.inr := by
  simp [bosonMul, tensorHom_comp_tensorHom_assoc]

@[reassoc (attr := simp)]
theorem inr_inl_bosonMul {B : C} (m : B ⊗ B ≅ 𝟙_ C) :
    (biprod.inr ⊗ₘ biprod.inl) ≫ bosonMul m = (ρ_ B).hom ≫ biprod.inr := by
  simp [bosonMul, tensorHom_comp_tensorHom_assoc]

@[reassoc (attr := simp)]
theorem inr_inr_bosonMul {B : C} (m : B ⊗ B ≅ 𝟙_ C) :
    (biprod.inr ⊗ₘ biprod.inr) ≫ bosonMul m = m.hom ≫ biprod.inl := by
  simp [bosonMul, tensorHom_comp_tensorHom_assoc]

omit [Preadditive C] [HasBinaryBiproducts C] [MonoidalPreadditive C] in
private lemma comp_tensorHom_comp_assoc {X₁ Y₁ Z₁ X₂ Z₂ W : C}
    (f : X₁ ⟶ Y₁) (g : Y₁ ⟶ Z₁) (h : X₂ ⟶ Z₂) (k : Z₁ ⊗ Z₂ ⟶ W) :
    ((f ≫ g) ⊗ₘ h) ≫ k = (f ⊗ₘ 𝟙 X₂) ≫ (g ⊗ₘ h) ≫ k := by
  rw [tensorHom_comp_tensorHom_assoc, Category.id_comp]

omit [Preadditive C] [HasBinaryBiproducts C] [MonoidalPreadditive C] in
private lemma tensorHom_comp_comp_assoc {X₁ Z₁ X₂ Y₂ Z₂ W : C}
    (f : X₁ ⟶ Z₁) (g : X₂ ⟶ Y₂) (h : Y₂ ⟶ Z₂) (k : Z₁ ⊗ Z₂ ⟶ W) :
    (f ⊗ₘ (g ≫ h)) ≫ k = (𝟙 X₁ ⊗ₘ g) ≫ (f ⊗ₘ h) ≫ k := by
  rw [tensorHom_comp_tensorHom_assoc, Category.id_comp]

omit [MonoidalPreadditive C] in
private lemma bosonMul_assoc_step {B U₁ U₂ U₃ : C} (m : B ⊗ B ≅ 𝟙_ C)
    (i₁ : U₁ ⟶ 𝟙_ C ⊞ B) (i₂ : U₂ ⟶ 𝟙_ C ⊞ B) (i₃ : U₃ ⟶ 𝟙_ C ⊞ B)
    (h : (((i₁ ⊗ₘ i₂) ≫ bosonMul m) ⊗ₘ i₃) ≫ bosonMul m =
      (α_ U₁ U₂ U₃).hom ≫
        (i₁ ⊗ₘ ((i₂ ⊗ₘ i₃) ≫ bosonMul m)) ≫ bosonMul m) :
    (i₁ ⊗ₘ i₂) ▷ U₃ ≫ ((𝟙_ C ⊞ B) ⊗ (𝟙_ C ⊞ B)) ◁ i₃ ≫
        (bosonMul m ▷ (𝟙_ C ⊞ B) ≫ bosonMul m) =
      (i₁ ⊗ₘ i₂) ▷ U₃ ≫ ((𝟙_ C ⊞ B) ⊗ (𝟙_ C ⊞ B)) ◁ i₃ ≫
        ((α_ (𝟙_ C ⊞ B) (𝟙_ C ⊞ B) (𝟙_ C ⊞ B)).hom ≫
          (𝟙_ C ⊞ B) ◁ bosonMul m ≫ bosonMul m) := by
  rw [← tensorHom_def_assoc, ← tensorHom_def_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id,
    associator_naturality_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]
  exact h

/-- The monoid object structure on `𝟙_ C ⊞ B` induced by an associative isomorphism
`m : B ⊗ B ≅ 𝟙_ C`. -/
@[instance_reducible]
noncomputable def bosonMonObj {B : C} (m : B ⊗ B ≅ 𝟙_ C)
    (hassoc : m.hom ▷ B ≫ (λ_ B).hom = (α_ B B B).hom ≫ B ◁ m.hom ≫ (ρ_ B).hom) :
    MonObj (𝟙_ C ⊞ B) where
  one := biprod.inl
  mul := bosonMul m
  one_mul := by
    apply hom_ext_biprod_right
    · rw [← tensorHom_def'_assoc, inl_inl_bosonMul, leftUnitor_naturality]
    · rw [← tensorHom_def'_assoc, inl_inr_bosonMul, leftUnitor_naturality]
  mul_one := by
    apply hom_ext_biprod_left
    · rw [← tensorHom_def_assoc, inl_inl_bosonMul, unitors_equal, rightUnitor_naturality]
    · rw [← tensorHom_def_assoc, inr_inl_bosonMul, rightUnitor_naturality]
  mul_assoc := by
    apply hom_ext_biprod_right
    · apply hom_ext_biprod_tensor_left
      · apply bosonMul_assoc_step
        rw [inl_inl_bosonMul, comp_tensorHom_comp_assoc, tensorHom_comp_comp_assoc,
          inl_inl_bosonMul]
        monoidal
      · apply bosonMul_assoc_step
        rw [inl_inr_bosonMul, inr_inl_bosonMul, comp_tensorHom_comp_assoc,
          tensorHom_comp_comp_assoc, inr_inl_bosonMul, inl_inr_bosonMul]
        monoidal
      · apply bosonMul_assoc_step
        rw [inr_inl_bosonMul, inl_inl_bosonMul, comp_tensorHom_comp_assoc,
          tensorHom_comp_comp_assoc, inr_inl_bosonMul]
        monoidal
      · apply bosonMul_assoc_step
        rw [inr_inr_bosonMul, inr_inl_bosonMul, comp_tensorHom_comp_assoc,
          tensorHom_comp_comp_assoc, inl_inl_bosonMul, inr_inr_bosonMul]
        monoidal
    · apply hom_ext_biprod_tensor_left
      · apply bosonMul_assoc_step
        rw [inl_inl_bosonMul, inl_inr_bosonMul, comp_tensorHom_comp_assoc,
          tensorHom_comp_comp_assoc, inl_inr_bosonMul]
        monoidal
      · apply bosonMul_assoc_step
        rw [inl_inr_bosonMul, inr_inr_bosonMul, comp_tensorHom_comp_assoc,
          tensorHom_comp_comp_assoc, inr_inr_bosonMul, inl_inl_bosonMul]
        monoidal
      · apply bosonMul_assoc_step
        rw [inr_inl_bosonMul, inl_inr_bosonMul, comp_tensorHom_comp_assoc,
          tensorHom_comp_comp_assoc, inr_inr_bosonMul]
        monoidal
      · apply bosonMul_assoc_step
        rw [inr_inr_bosonMul, comp_tensorHom_comp_assoc, tensorHom_comp_comp_assoc,
          inl_inr_bosonMul, inr_inl_bosonMul, tensorHom_id, id_tensorHom]
        simpa only [Category.assoc] using congrArg (· ≫ biprod.inr) hassoc

/-- Commutativity of `bosonMonObj` when `(β_ B B).hom = 𝟙 (B ⊗ B)`. -/
theorem bosonIsCommMonObj [BraidedCategory C] {B : C} (m : B ⊗ B ≅ 𝟙_ C)
    (hassoc : m.hom ▷ B ≫ (λ_ B).hom = (α_ B B B).hom ≫ B ◁ m.hom ≫ (ρ_ B).hom)
    (hbraid : (β_ B B).hom = 𝟙 (B ⊗ B)) :
    @IsCommMonObj C _ _ _ (𝟙_ C ⊞ B) (bosonMonObj m hassoc) :=
  let _ := bosonMonObj m hassoc
  { mul_comm := by
      change (β_ (𝟙_ C ⊞ B) (𝟙_ C ⊞ B)).hom ≫ bosonMul m = bosonMul m
      apply hom_ext_biprod_tensor
      · rw [braiding_naturality_assoc, inl_inl_bosonMul,
          braiding_tensorUnit_left_assoc, unitors_equal, Iso.inv_hom_id_assoc]
      · rw [braiding_naturality_assoc, inr_inl_bosonMul, inl_inr_bosonMul,
          braiding_tensorUnit_left_assoc, Iso.inv_hom_id_assoc]
      · rw [braiding_naturality_assoc, inl_inr_bosonMul, inr_inl_bosonMul,
          braiding_tensorUnit_right_assoc, Iso.inv_hom_id_assoc]
      · rw [braiding_naturality_assoc, hbraid, Category.id_comp] }

/-- Frobenius copairing on `𝟙_ C ⊞ B`. -/
noncomputable def bosonCopairing {B : C} (m : B ⊗ B ≅ 𝟙_ C) :
    𝟙_ C ⟶ (𝟙_ C ⊞ B) ⊗ (𝟙_ C ⊞ B) :=
  (λ_ (𝟙_ C)).inv ≫ (biprod.inl ⊗ₘ biprod.inl) + m.inv ≫ (biprod.inr ⊗ₘ biprod.inr)

/-- The rank-$2$ commutative special symmetric Frobenius algebra structure on `𝟙_ C ⊞ B`. -/
@[instance_reducible]
noncomputable def bosonFrobeniusAlgebra [Linear ℂ C] [BraidedCategory C]
    {B : C} (m : B ⊗ B ≅ 𝟙_ C)
    (hassoc : m.hom ▷ B ≫ (λ_ B).hom = (α_ B B B).hom ≫ B ◁ m.hom ≫ (ρ_ B).hom)
    (hbraid : (β_ B B).hom = 𝟙 (B ⊗ B)) :
    @SpecialFrobeniusAlgebra C _ _ _ (𝟙_ C ⊞ B) (bosonMonObj m hassoc)
      (bosonIsCommMonObj m hassoc hbraid) :=
  let _ := bosonMonObj m hassoc
  let _ := bosonIsCommMonObj m hassoc hbraid
  { counit := biprod.fst
    copairing := bosonCopairing m
    specialIso :=
      { hom := (2 : ℂ) • 𝟙 (𝟙_ C)
        inv := (1 / 2 : ℂ) • 𝟙 (𝟙_ C)
        hom_inv_id := by
          rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, smul_smul]
          norm_num
        inv_hom_id := by
          rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, smul_smul]
          norm_num }
    unit_counit := biprod.inl_fst
    copairing_mul := by
      change bosonCopairing m ≫ bosonMul m = ((2 : ℂ) • 𝟙 (𝟙_ C)) ≫ biprod.inl
      simp only [bosonCopairing, Preadditive.add_comp, Category.assoc, inl_inl_bosonMul,
        inr_inr_bosonMul, Iso.inv_hom_id_assoc, Linear.smul_comp, Category.id_comp]
      rw [two_smul]
    copairing_counit_right := by
      let A := 𝟙_ C ⊞ B
      let p : A ⟶ 𝟙_ C := biprod.fst
      change bosonCopairing m ≫ A ◁ p ≫ (ρ_ A).hom = biprod.inl
      simp only [bosonCopairing, Preadditive.add_comp, Category.assoc]
      have h1 : (biprod.inl ⊗ₘ biprod.inl : 𝟙_ C ⊗ 𝟙_ C ⟶ A ⊗ A) ≫
          A ◁ p ≫ (ρ_ A).hom = (ρ_ (𝟙_ C)).hom ≫ biprod.inl := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
        simp only [p, biprod.inl_fst, tensorHom_id, rightUnitor_naturality]
      have h2 : (biprod.inr ⊗ₘ biprod.inr : B ⊗ B ⟶ A ⊗ A) ≫
          A ◁ p ≫ (ρ_ A).hom = 0 := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc]
        simp [p]
      rw [h1, h2, Limits.comp_zero, add_zero, unitors_inv_equal, Iso.inv_hom_id_assoc]
    copairing_counit_left := by
      let A := 𝟙_ C ⊞ B
      let p : A ⟶ 𝟙_ C := biprod.fst
      change bosonCopairing m ≫ p ▷ A ≫ (λ_ A).hom = biprod.inl
      simp only [bosonCopairing, Preadditive.add_comp, Category.assoc]
      have h1 : (biprod.inl ⊗ₘ biprod.inl : 𝟙_ C ⊗ 𝟙_ C ⟶ A ⊗ A) ≫
          p ▷ A ≫ (λ_ A).hom = (λ_ (𝟙_ C)).hom ≫ biprod.inl := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
        simp only [p, biprod.inl_fst, id_tensorHom, leftUnitor_naturality]
      have h2 : (biprod.inr ⊗ₘ biprod.inr : B ⊗ B ⟶ A ⊗ A) ≫
          p ▷ A ≫ (λ_ A).hom = 0 := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc]
        simp [p]
      rw [h1, h2, Limits.comp_zero, add_zero, Iso.inv_hom_id_assoc]
    frobenius := by
      let A := 𝟙_ C ⊞ B
      change (ρ_ A).inv ≫ A ◁ bosonCopairing m ≫ (α_ A A A).inv ≫ bosonMul m ▷ A =
        (λ_ A).inv ≫ bosonCopairing m ▷ A ≫ (α_ A A A).hom ≫ A ◁ bosonMul m
      have hzigL :
          B ◁ m.inv ≫ (α_ B B B).inv ≫ m.hom ▷ B = (ρ_ B).hom ≫ (λ_ B).inv := by
        have h1 := congrArg (fun f ↦ B ◁ m.inv ≫ (α_ B B B).inv ≫ f ≫ (λ_ B).inv) hassoc
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc,
          ← whiskerLeft_comp_assoc] at h1
        simpa only [Iso.inv_hom_id, whiskerLeft_id, Category.id_comp] using h1
      have hzigR :
          m.inv ▷ B ≫ (α_ B B B).hom ≫ B ◁ m.hom = (λ_ B).hom ≫ (ρ_ B).inv := by
        have h1 := congrArg (fun f ↦ m.inv ▷ B ≫ f ≫ (ρ_ B).inv) hassoc.symm
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
          ← comp_whiskerRight_assoc] at h1
        simpa only [Iso.inv_hom_id, id_whiskerRight, Category.id_comp] using h1
      have hstepL {U V W : C} (i₁ : U ⟶ A) (i₂ : V ⟶ A) (i₃ : W ⟶ A) :
          U ◁ (i₂ ⊗ₘ i₃) ≫ i₁ ▷ (A ⊗ A) ≫ (α_ A A A).inv ≫ bosonMul m ▷ A =
            (α_ U V W).inv ≫ (((i₁ ⊗ₘ i₂) ≫ bosonMul m) ⊗ₘ i₃) := by
        rw [← tensorHom_def'_assoc, associator_inv_naturality_assoc, ← tensorHom_id,
          tensorHom_comp_tensorHom, Category.comp_id]
      have hstepR {U V W : C} (i₁ : U ⟶ A) (i₂ : V ⟶ A) (i₃ : W ⟶ A) :
          (i₁ ⊗ₘ i₂) ▷ W ≫ (A ⊗ A) ◁ i₃ ≫ (α_ A A A).hom ≫ A ◁ bosonMul m =
            (α_ U V W).hom ≫ (i₁ ⊗ₘ ((i₂ ⊗ₘ i₃) ≫ bosonMul m)) := by
        rw [← tensorHom_def_assoc, associator_naturality_assoc, ← id_tensorHom,
          tensorHom_comp_tensorHom, Category.comp_id]
      apply biprod.hom_ext'
      · have hl : biprod.inl ≫ (ρ_ A).inv ≫ A ◁ bosonCopairing m ≫
            (α_ A A A).inv ≫ bosonMul m ▷ A = bosonCopairing m := by
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
          simp only [bosonCopairing, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
            Preadditive.comp_add]
          congr 1
          · rw [whiskerLeft_comp_assoc, hstepL, inl_inl_bosonMul,
              ← Category.id_comp (biprod.inl : 𝟙_ C ⟶ A), ← tensorHom_comp_tensorHom,
              tensorHom_id]
            monoidal
          · rw [whiskerLeft_comp_assoc, hstepL, inl_inr_bosonMul,
              ← Category.id_comp (biprod.inr : B ⟶ A), ← tensorHom_comp_tensorHom,
              tensorHom_id]
            monoidal
        have hr : biprod.inl ≫ (λ_ A).inv ≫ bosonCopairing m ▷ A ≫
            (α_ A A A).hom ≫ A ◁ bosonMul m = bosonCopairing m := by
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
          simp only [bosonCopairing, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
            Preadditive.comp_add]
          congr 1
          · rw [comp_whiskerRight_assoc, hstepR, inl_inl_bosonMul,
              ← Category.id_comp (biprod.inl : 𝟙_ C ⟶ A), ← tensorHom_comp_tensorHom,
              id_tensorHom]
            monoidal
          · rw [comp_whiskerRight_assoc, hstepR, inr_inl_bosonMul,
              ← Category.id_comp (biprod.inr : B ⟶ A), ← tensorHom_comp_tensorHom,
              id_tensorHom]
            monoidal
        rw [hl, hr]
      · have hl : biprod.inr ≫ (ρ_ A).inv ≫ A ◁ bosonCopairing m ≫
            (α_ A A A).inv ≫ bosonMul m ▷ A =
            (ρ_ B).inv ≫ (biprod.inr ⊗ₘ biprod.inl) +
              (λ_ B).inv ≫ (biprod.inl ⊗ₘ biprod.inr) := by
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
          simp only [bosonCopairing, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
            Preadditive.comp_add]
          congr 1
          · rw [whiskerLeft_comp_assoc, hstepL, inr_inl_bosonMul,
              ← Category.id_comp (biprod.inl : 𝟙_ C ⟶ A), ← tensorHom_comp_tensorHom,
              tensorHom_id]
            monoidal
          · rw [whiskerLeft_comp_assoc, hstepL, inr_inr_bosonMul,
              ← Category.id_comp (biprod.inr : B ⟶ A), ← tensorHom_comp_tensorHom,
              tensorHom_id, reassoc_of% hzigL, Iso.inv_hom_id_assoc, Category.id_comp]
        have hr : biprod.inr ≫ (λ_ A).inv ≫ bosonCopairing m ▷ A ≫
            (α_ A A A).hom ≫ A ◁ bosonMul m =
            (λ_ B).inv ≫ (biprod.inl ⊗ₘ biprod.inr) +
              (ρ_ B).inv ≫ (biprod.inr ⊗ₘ biprod.inl) := by
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
          simp only [bosonCopairing, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
            Preadditive.comp_add]
          congr 1
          · rw [comp_whiskerRight_assoc, hstepR, inl_inr_bosonMul,
              ← Category.id_comp (biprod.inl : 𝟙_ C ⟶ A), ← tensorHom_comp_tensorHom,
              id_tensorHom]
            monoidal
          · rw [comp_whiskerRight_assoc, hstepR, inr_inr_bosonMul,
              ← Category.id_comp (biprod.inr : B ⟶ A), ← tensorHom_comp_tensorHom,
              id_tensorHom, reassoc_of% hzigR, Iso.inv_hom_id_assoc, Category.id_comp]
        rw [hl, hr, add_comm]
    copairing_braiding := by
      simp only [bosonCopairing, Preadditive.add_comp, Category.assoc, braiding_naturality,
        hbraid, Category.id_comp]
      congr 1
      rw [braiding_tensorUnit_left_assoc, unitors_equal, Iso.hom_inv_id_assoc] }

end BosonAlgebra

/-! ### Existence of the Order-Two Boson Frobenius Algebra When `θ'_b = +1` -/

section PositiveBranchWitness

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
  {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
  [TauCeti.SphericalCategory C] [TauCeti.BalancedCategory C] [TauCeti.RibbonCategory C]
  [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)]
  {e : I ≃ TauCeti.SimpleClasses C}

/-- In the positive-character branch (`pivotalTwist h b = 1`), the boson object `B = (e b).repr`
admits a square isomorphism `m : B ⊗ B ≅ 𝟙_ C` satisfying both associativity and trivial
self-braiding `(β_ B B).hom = 𝟙 (B ⊗ B)`. -/
theorem exists_orderTwoBoson_squareIso (h : IsModularRealization M C e) {b : I}
    (hb : M.IsOrderTwoBoson b) (hθ'b : pivotalTwist h b = 1) :
    ∃ m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C,
      m.hom ▷ (e b).repr ≫ (λ_ (e b).repr).hom =
        (α_ (e b).repr (e b).repr (e b).repr).hom ≫
          (e b).repr ◁ m.hom ≫ (ρ_ (e b).repr).hom ∧
      (β_ (e b).repr (e b).repr).hom = 𝟙 ((e b).repr ⊗ (e b).repr) := by
  let B := (e b).repr
  have hmul : ∀ j : I, TauCeti.simpleMultiplicities (B ⊗ B) (e j) =
      if j = M.unit then 1 else 0 := by
    intro j
    rw [h.map_fusion b b j, hb.fusion_boson_eq b j, hb.act_self]
  obtain ⟨iso1⟩ := iso_of_simpleMultiplicities_single e (B ⊗ B) M.unit hmul
  have hu : (e M.unit).repr ≅ 𝟙_ C := by
    rw [h.map_unit]; exact TauCeti.SimpleClasses.classOfReprIso (𝟙_ C)
  let m : B ⊗ B ≅ 𝟙_ C := iso1 ≪≫ hu
  have _ : Simple (B ⊗ B) := Simple.of_iso m
  have _ : FiniteDimensional ℂ (B ⊗ B ⟶ B ⊗ B) :=
    finiteDimensional_hom_of_simple_unit (B ⊗ B) (B ⊗ B)
  obtain ⟨s, hs⟩ := endomorphism_simple_eq_smul_id ℂ (β_ B B).hom
  have hθ'B : pivTwist B = 𝟙 B := by
    rw [pivotalTwist_smul_id h b, hθ'b, one_smul]
  have hθ'BB : pivTwist (B ⊗ B) = 𝟙 (B ⊗ B) := by
    have hnat := pivTwist_naturality m.hom
    rw [pivTwist_unit, Category.comp_id] at hnat
    have h2 := congrArg (· ≫ m.inv) hnat
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h2
  have hs_sq : s * s = 1 := by
    have htw := pivTwist_tensor B B
    rw [hθ'BB, hθ'B, id_tensorHom_id, Category.id_comp, ← hs, Linear.smul_comp,
      Linear.comp_smul, Category.comp_id, smul_smul] at htw
    have hsub : (s * s - 1) • 𝟙 (B ⊗ B) = 0 := by
      rw [sub_smul, one_smul, ← htw, sub_self]
    by_contra hne
    have h0 := congrArg ((s * s - 1)⁻¹ • ·) hsub
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_zero] at h0
    exact CategoryTheory.id_ne_zero (B ⊗ B) h0
  have hassoc : m.hom ▷ B ≫ (λ_ B).hom = (α_ B B B).hom ≫ B ◁ m.hom ≫ (ρ_ B).hom := by
    have hhex := hexagon_forward B B B
    rw [← hs, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, hs_sq, one_smul,
      id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at hhex
    have hcancel : (α_ B B B).hom ≫ (β_ B (B ⊗ B)).hom = 𝟙 ((B ⊗ B) ⊗ B) :=
      (cancel_mono (α_ B B B).hom).mp (by simpa only [Category.id_comp, Category.assoc] using hhex)
    have hpost := congrArg (· ≫ m.hom ▷ B ≫ (λ_ B).hom) hcancel
    rw [Category.id_comp, Category.assoc, ← braiding_naturality_right_assoc,
      braiding_tensorUnit_right_assoc, Iso.inv_hom_id, Category.comp_id] at hpost
    exact hpost.symm
  have hzigL : B ◁ m.inv ≫ (α_ B B B).inv ≫ m.hom ▷ B = (ρ_ B).hom ≫ (λ_ B).inv := by
    have h1 := congrArg (fun f ↦ B ◁ m.inv ≫ (α_ B B B).inv ≫ f ≫ (λ_ B).inv) hassoc
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc,
      ← whiskerLeft_comp_assoc] at h1
    simpa only [Iso.inv_hom_id, whiskerLeft_id, Category.id_comp] using h1
  have hzigR : m.inv ▷ B ≫ (α_ B B B).hom ≫ B ◁ m.hom = (λ_ B).hom ≫ (ρ_ B).inv := by
    have h1 := congrArg (fun f ↦ m.inv ▷ B ≫ f ≫ (ρ_ B).inv) hassoc.symm
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← comp_whiskerRight_assoc] at h1
    simpa only [Iso.inv_hom_id, id_whiskerRight, Category.id_comp] using h1
  let p₁ : ExactPairing B Bᘁ := HasRightDual.exact
  let p₂ : ExactPairing B B := ⟨m.inv, m.hom, hzigL, hzigR⟩
  let j : Bᘁ ≅ B := rightDualIso p₁ p₂
  have hj_ev : j.hom ▷ B ≫ m.hom = ε_ B Bᘁ :=
    ExactPairing.rightDualIso_hom_whiskerRight_evaluation p₁ p₂
  have hj_coev : m.inv ≫ B ◁ j.inv = η_ B Bᘁ := by
    change @ExactPairing.coevaluation C _ _ B B p₂ ≫ B ◁ j.inv = η_ B Bᘁ
    rw [ExactPairing.rightDualIso_inv, ExactPairing.coevaluation_comp_rightMate,
      id_whiskerRight, Category.comp_id]
  have hqdim : TauCeti.quantumDim B = s • 𝟙 (𝟙_ C) := by
    rw [quantumDim_eq_pivTwist_trace B, hθ'B, id_whiskerRight, Category.id_comp, ← hj_coev,
      ← hj_ev, Category.assoc, braiding_naturality_right_assoc, ← comp_whiskerRight_assoc,
      j.inv_hom_id, id_whiskerRight, Category.id_comp, ← hs, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, m.inv_hom_id]
  have hs1 : s = 1 := by
    have hq := h.map_qdim b; rw [hb.2.1, Complex.ofReal_one] at hq
    change TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (TauCeti.quantumDim B)) = 1 at hq
    rw [hqdim, End.of_smul, map_smul, End.of_id, map_one, smul_eq_mul, mul_one] at hq
    exact hq
  exact ⟨m, hassoc, by rw [← hs, hs1, one_smul]⟩

end PositiveBranchWitness

end CategoryTheory
