/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.CubeIdentity
public import PaperLib.AlgebraicGeometry.AbelianVariety.RationalPoints
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.VeryAmple
public import Mathlib.NumberTheory.NumberField.Basic

import PaperLib.AlgebraicGeometry.AbelianVariety.EtaleIsogeny
import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
import PaperLib.AlgebraicGeometry.Picard.Basic
import PaperLib.NumberTheory.Height.ProjectiveMorphism
import Mathlib.GroupTheory.Descent
import Mathlib.NumberTheory.Height.NumberField
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Modules.Algebra.Pushforward
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.NumberTheory.Height.Northcott

/-!
# Height Descent and Finite Generation of Mordell–Weil Groups

This module proves the (under standard Lean axioms) height-descent half of the Mordell–Weil theorem
for abelian
varieties over number fields, together with its base-change permanence ingredients:

1. **Base-change descent of finite generation** (`addGroup_fg_of_baseChange`): if
   `(A.baseChange L)(L)` is finitely generated for a field extension `L / K`, then `A(K)` is
   finitely generated.
2. **Base-change permanence of symmetry and very ampleness**
   (`baseChangeFst`, `isSymmetricLineBundle_pullback_baseChangeFst`,
   `isVeryAmpleOver_pullback_baseChangeFst`): pulling back a symmetric or very ample line-bundle
   class along the base-change projection `A_L ⟶ A` preserves symmetry and very ampleness.
3. **Finite-morphism height comparison**: for any `K`-scheme `X` over a field `K` with
   `Height.AdmissibleAbsValues K`, any invertible sheaf `L` on `X`, and generating section families
   `t` (inducing a finite morphism `X ⟶ ℙᵐ_K`) and `s`, the logarithmic height attached to `s` is
   bounded above by that attached to `t` plus a constant independent of the `K`-point.
4. **Theorem of the Square and Mordell–Weil height descent**
   (`addGroup_fg_of_veryAmple_symmetric_cube_weak`): over any number field `K`, if an abelian
   variety `A` carries a very ample, symmetric line-bundle class satisfying the Theorem of the Cube
   and `A(K) / 2 A(K)` is finite, then `A(K)` is finitely generated via Mathlib's
   `AddCommGroup.fg_of_descent`.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.baseChangeFst`
* `TauCeti.AlgebraicGeometry.AbelianVariety.addGroup_fg_of_baseChange`
* `TauCeti.AlgebraicGeometry.AbelianVariety.isSymmetricLineBundle_pullback_baseChangeFst`
* `TauCeti.AlgebraicGeometry.AbelianVariety.isVeryAmpleOver_pullback_baseChangeFst`
* `TauCeti.AlgebraicGeometry.AbelianVariety.addGroup_fg_of_veryAmple_symmetric_cube_weak`
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open Opposite TopologicalSpace TauCeti.AlgebraicGeometry
open scoped LinearAlgebra.Projectivization TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped Hom

universe u

noncomputable section

/-! ### Section 1: Base-change descent of finite generation and line-bundle permanence -/

section BaseChangePermanence

/-- The canonical base-change projection `(A.baseChange L).toScheme ⟶ A.toScheme` along a field
extension `L / K`. -/
def baseChangeFst {K : Type u} [Field K] (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] : (A.baseChange L).toScheme ⟶ A.toScheme :=
  eqToHom (baseChange_toScheme A L) ≫
    Limits.pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- Unfolding formula for `baseChangeFst`. -/
theorem baseChangeFst_def {K : Type u} [Field K] (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] :
    baseChangeFst A L = eqToHom (baseChange_toScheme A L) ≫
      Limits.pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  rfl

/-- **Base-change descent of finite generation.** If `(A.baseChange L)(L)` is finitely generated
for some field extension `L / K`, then `A(K)` is finitely generated. -/
theorem addGroup_fg_of_baseChange
    {K L : Type u} [Field K] [Field L] [Algebra K L] (A : AbelianVariety K)
    (h : AddGroup.FG (RationalPoints (A.baseChange L))) :
    AddGroup.FG (RationalPoints A) := by
  have _ : Module.Finite ℤ (RationalPoints (A.baseChange L)) :=
    Module.Finite.iff_addGroup_fg.mpr h
  have hnoeth : IsNoetherian ℤ (RationalPoints (A.baseChange L)) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ (RationalPoints (A.baseChange L))
  let f : RationalPoints A →ₗ[ℤ] RationalPoints (A.baseChange L) :=
    (RationalPoints.baseChangeMap A L).toIntLinearMap
  have _ : Module.Finite ℤ f.range := Module.Finite.iff_fg.mpr (hnoeth.noetherian f.range)
  have heq : RationalPoints A ≃ₗ[ℤ] f.range :=
    LinearEquiv.ofInjective f (RationalPoints.baseChangeMap_injective A L)
  exact Module.Finite.iff_addGroup_fg.mp (Module.Finite.equiv heq.symm)

/-- **Base-change permanence of symmetric line bundles.** Pulling back a symmetric line-bundle
class `M ∈ Pic(A)` along the base-change projection `baseChangeFst A L : A_L ⟶ A` yields a
symmetric line-bundle class on `A.baseChange L`. -/
theorem isSymmetricLineBundle_pullback_baseChangeFst
    {K L : Type u} [Field K] [Field L] [Algebra K L] (A : AbelianVariety K)
    {M : LineBundleClass A.toScheme} (hM : IsSymmetricLineBundle A M) :
    IsSymmetricLineBundle (A.baseChange L)
      (LineBundleClass.pullback (baseChangeFst A L) M) := by
  rw [isSymmetricLineBundle_iff] at hM ⊢
  have hcomm :
      Hom.toSchemeHom (mulBy (A.baseChange L) (-1)) ≫ baseChangeFst A L =
        baseChangeFst A L ≫ Hom.toSchemeHom (mulBy A (-1)) := by
    rw [← baseChange_mulBy (A := A) (L := L) (-1), Hom.toSchemeHom_baseChange, baseChangeFst_def]
    simp only [Over.comp_left, Over.eqToHom_left, Category.assoc]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    exact Limits.pullback.lift_fst _ _ _
  rw [LineBundleClass.pullback_comp, hcomm, ← LineBundleClass.pullback_comp, hM]

/-- **Base-change permanence of relative very ampleness.** Pulling back a very ample line-bundle
class `M ∈ Pic(A)` along the base-change projection `baseChangeFst A L : A_L ⟶ A` yields a very
ample line-bundle class over `L`. -/
theorem isVeryAmpleOver_pullback_baseChangeFst
    {K L : Type u} [Field K] [Field L] [Algebra K L] (A : AbelianVariety K)
    {M : LineBundleClass A.toScheme} (hM : M.IsVeryAmpleOver K) :
    (LineBundleClass.pullback (baseChangeFst A L) M).IsVeryAmpleOver L := by
  obtain ⟨V, _, _, _, f, hfC, hfO, rfl⟩ := (LineBundleClass.isVeryAmpleOver_iff K).mp hM
  let s : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let 𝒜K := TauCeti.SymmetricAlgebra.homogeneousSubmodule K V
  let 𝒜L := TauCeti.SymmetricAlgebra.homogeneousSubmodule L (L ⊗[K] V)
  let F₁ := TauCeti.GradedAlgebra.baseChangeMap L 𝒜K
  let F₂ := (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom
    (R := K) (S := L) (M := V)).toGradedRingHom
  let F : 𝒜K →+*ᵍ 𝒜L := F₂.comp F₁
  have hF₁ := HomogeneousIdeal.irrelevant_le_map_baseChangeMap L 𝒜K
  have hF₂ := HomogeneousIdeal.irrelevant_le_map_of_surjective F₂
    TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom_rightInverse.surjective
  have hF := HomogeneousIdeal.irrelevant_le_map_comp hF₁ hF₂
  let πP : Proj 𝒜L ⟶ Proj 𝒜K := Proj.map F hF
  have hπP_eq : πP = (Proj.symmetricAlgebraScalarTensorIso K L V).hom ≫
      Proj.baseChangeProjection 𝒜K L := by
    rw [Proj.symmetricAlgebraScalarTensorIso_hom, Proj.baseChangeProjection_def, ← Proj.map_comp]
  have hpb_P : IsPullback πP (TauCeti.SymmetricAlgebra.projToSpec L (L ⊗[K] V))
      (TauCeti.SymmetricAlgebra.projToSpec K V) s :=
    hπP_eq ▸ Proj.isPullback_symmetricAlgebra_baseChange K L V
  have hsnd : eqToHom (baseChange_toScheme A L) ≫ Limits.pullback.snd A.toOver.hom s =
      (A.baseChange L).toOver.hom := by
    have hw := (eqToHom (baseChange_toOver A L)).w
    rwa [Over.eqToHom_left] at hw
  have hpb_A : IsPullback (baseChangeFst A L) (A.baseChange L).toOver.hom A.toOver.hom s := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback A.toOver.hom s)
      (eqToIso (baseChange_toScheme A L)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (by simp) (by simp)
    · rw [baseChangeFst_def, Iso.refl_hom, Category.comp_id, Iso.symm_hom, eqToIso.inv,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, eqToIso.inv, ← hsnd,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hf_over : f ≫ TauCeti.SymmetricAlgebra.projToSpec K V = A.toOver.hom := by
    rw [← TauCeti.SymmetricAlgebra.over_eq_projToSpec]; exact comp_over f (Spec (.of K))
  let fL : (A.baseChange L).toScheme ⟶ Proj 𝒜L :=
    hpb_P.lift (baseChangeFst A L ≫ f) (A.baseChange L).toOver.hom
      (by rw [Category.assoc, hf_over, hpb_A.w])
  have hpb_paste : IsPullback (baseChangeFst A L)
      (fL ≫ TauCeti.SymmetricAlgebra.projToSpec L (L ⊗[K] V))
      (f ≫ TauCeti.SymmetricAlgebra.projToSpec K V) s := by
    rw [hpb_P.lift_snd, hf_over]; exact hpb_A
  have hpb_top : IsPullback (baseChangeFst A L) fL f πP :=
    IsPullback.of_bot hpb_paste (hpb_P.lift_fst _ _ _).symm hpb_P
  have hfL_imm : IsImmersion fL := MorphismProperty.of_isPullback hpb_top hfC
  have hfL_over : fL.IsOver (Spec (.of L)) := ⟨hpb_P.lift_snd _ _ _⟩
  have htwist : LineBundleClass.pullback πP
      (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜K 1, inferInstance⟩) =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜L 1, inferInstance⟩ := by
    rw [LineBundleClass.pullback_mk]
    have hisoF : IsIso (Proj.pullbackTwistingSheafMap F hF 1) :=
      TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap F hF 1
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap F hF 1) hisoF⟩
  refine (LineBundleClass.isVeryAmpleOver_iff L).mpr
    ⟨L ⊗[K] V, inferInstance, inferInstance, inferInstance, fL, hfL_imm, hfL_over, ?_⟩
  rw [← htwist, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hpb_P.lift_fst]

end BaseChangePermanence

/-! ### Section 2: Projective coordinates attached to generating section families -/

section SectionProjPoint

variable {K : Type u} [Field K]

private theorem eqToHom_comp_app_top_eq {X : Scheme.{u}} {A₁ B₁ B₂ A₂ : X.Modules}
    (e₁ : A₁ = B₁) (φ : B₁ ⟶ B₂) (e₂ : B₂ = A₂)
    {s : Γ(A₁, ⊤)} {s' : Γ(B₁, ⊤)} (hs : HEq s s') {t : Γ(A₂, ⊤)} {t' : Γ(B₂, ⊤)} (ht : HEq t t')
    (hφ : φ.app ⊤ s' = t') : (eqToHom e₁ ≫ φ ≫ eqToHom e₂).app ⊤ s = t := by
  subst e₁; subst e₂; cases eq_of_heq hs; cases eq_of_heq ht
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hφ

private def specTrivIso {X : Scheme.{u}} (P : Spec (.of K) ⟶ X) (L : InvertibleSheaf X) :
    ((InvertibleSheaf.pullback P).obj L).obj ≅ 𝟙_ (Spec (.of K)).Modules := by
  have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback P).obj L) = 1 := Subsingleton.elim _ _
  exact Classical.choice (LineBundleClass.mk_eq_one_iff.mp h1)

private def evalSectionAt {X : Scheme.{u}} (P : Spec (.of K) ⟶ X) (L : InvertibleSheaf X)
    (e : ((InvertibleSheaf.pullback P).obj L).obj ≅ 𝟙_ (Spec (.of K)).Modules)
    (s : Γ(L.obj, ⊤)) : K :=
  (Scheme.ΓSpecIso (.of K)).hom (e.hom.app ⊤ (InvertibleSheaf.pullbackGlobalSection P L s))

private lemma open_eq_top_of_mem_closedPoint (W : (Spec (.of K)).Opens)
    (h : IsLocalRing.closedPoint K ∈ W) : W = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ (Subsingleton.elim x (IsLocalRing.closedPoint K)).symm ▸ h

private lemma evalSectionAt_ne_zero_iff {X : Scheme.{u}} (P : Spec (.of K) ⟶ X)
    (L : InvertibleSheaf X)
    (e : ((InvertibleSheaf.pullback P).obj L).obj ≅ 𝟙_ (Spec (.of K)).Modules)
    (s : Γ(L.obj, ⊤)) :
    evalSectionAt P L e s ≠ 0 ↔ P (IsLocalRing.closedPoint K) ∈ L.obj.nonvanishingLocus s := by
  set r : Γ(Spec (.of K), ⊤) := e.hom.app ⊤ (InvertibleSheaf.pullbackGlobalSection P L s)
  have hloc : (Spec (.of K)).basicOpen r = P ⁻¹ᵁ L.obj.nonvanishingLocus s := by
    calc (Spec (.of K)).basicOpen r
        = (𝟙_ (Spec (.of K)).Modules).nonvanishingLocus r :=
          (Scheme.Modules.nonvanishingLocus_unit (X := Spec (.of K)) r).symm
      _ = ((InvertibleSheaf.pullback P).obj L).obj.nonvanishingLocus
            (InvertibleSheaf.pullbackGlobalSection P L s) :=
          Scheme.Modules.nonvanishingLocus_hom_app e (InvertibleSheaf.pullbackGlobalSection P L s)
      _ = P ⁻¹ᵁ L.obj.nonvanishingLocus s :=
          InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection P L s
  have hunit_iff : evalSectionAt P L e s ≠ 0 ↔ IsUnit r := by
    rw [← isUnit_iff_ne_zero]
    let eqv := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
    have hval : evalSectionAt P L e s = eqv r := rfl
    rw [hval]
    exact ⟨fun hu ↦ by simpa [eqv] using hu.map eqv.symm.toRingHom,
      fun hu ↦ hu.map eqv.toRingHom⟩
  rw [hunit_iff]
  refine ⟨fun hu ↦ ?_, fun hmem ↦ ?_⟩
  · have htop : (Spec (.of K)).basicOpen r = ⊤ := (Spec (.of K)).basicOpen_of_isUnit hu
    rw [hloc] at htop
    have : IsLocalRing.closedPoint K ∈ P ⁻¹ᵁ L.obj.nonvanishingLocus s := by
      rw [htop]; exact Opens.mem_top _
    exact this
  · have htop : (Spec (.of K)).basicOpen r = ⊤ :=
      open_eq_top_of_mem_closedPoint _ (hloc.symm ▸ hmem)
    have hmem_basic : IsLocalRing.closedPoint K ∈ (Spec (.of K)).basicOpen r := by
      rw [htop]; exact Opens.mem_top _
    refine hunit_iff.mp fun h0 ↦ ?_
    have hr0 : r = 0 := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective <| by
      change evalSectionAt P L e s = (Scheme.ΓSpecIso (.of K)).hom 0; rw [h0, map_zero]
    rw [hr0, (Spec (.of K)).basicOpen_zero] at hmem_basic
    exact hmem_basic

private lemma evalSectionAt_tuple_ne_zero {X : Scheme.{u}} {α : Type*} (P : Spec (.of K) ⟶ X)
    (L : InvertibleSheaf X)
    (e : ((InvertibleSheaf.pullback P).obj L).obj ≅ 𝟙_ (Spec (.of K)).Modules)
    {s : α → Γ(L.obj, ⊤)} (hs : L.IsGeneratingSectionFamily s) :
    (fun i ↦ evalSectionAt P L e (s i)) ≠ 0 := by
  obtain ⟨i, hi⟩ :=
    (InvertibleSheaf.isGeneratingSectionFamily_iff_forall L s).mp hs (P (IsLocalRing.closedPoint K))
  exact Function.ne_iff.mpr ⟨i, (evalSectionAt_ne_zero_iff P L e (s i)).mpr hi⟩

private def sectionProjPoint {X : Scheme.{u}} {α : Type*} (L : InvertibleSheaf X)
    (s : α → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (P : Spec (.of K) ⟶ X) :
    ℙ K (α → K) :=
  Projectivization.mk K (fun i ↦ evalSectionAt P L (specTrivIso P L) (s i))
    (evalSectionAt_tuple_ne_zero P L (specTrivIso P L) hs)

private lemma unit_auto_app_top (φ : 𝟙_ (Spec (.of K)).Modules ≅ 𝟙_ (Spec (.of K)).Modules) :
    ∃ u : Kˣ, ∀ r : Γ(Spec (.of K), ⊤),
      (Scheme.ΓSpecIso (.of K)).hom (φ.hom.app ⊤ r) =
        (u : K) * (Scheme.ΓSpecIso (.of K)).hom r := by
  let one : Γ(𝟙_ (Spec (.of K)).Modules, ⊤) := (1 : Γ(Spec (.of K), ⊤))
  let a : Γ(Spec (.of K), ⊤) := φ.hom.app ⊤ one
  let b : Γ(Spec (.of K), ⊤) := φ.inv.app ⊤ one
  have hhom (r : Γ(Spec (.of K), ⊤)) : (φ.hom.app ⊤ r : Γ(Spec (.of K), ⊤)) = r * a :=
    (congrArg (fun x : Γ(Spec (.of K), ⊤) ↦ (φ.hom.app ⊤ x : Γ(Spec (.of K), ⊤)))
      (mul_one r).symm).trans (φ.hom.app_smul (U := ⊤) r one)
  have hinv (r : Γ(Spec (.of K), ⊤)) : (φ.inv.app ⊤ r : Γ(Spec (.of K), ⊤)) = r * b :=
    (congrArg (fun x : Γ(Spec (.of K), ⊤) ↦ (φ.inv.app ⊤ x : Γ(Spec (.of K), ⊤)))
      (mul_one r).symm).trans (φ.inv.app_smul (U := ⊤) r one)
  have hab : a * b = 1 := by
    have h1 := congr($(φ.hom_inv_id).app ⊤ one)
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h1
    exact (hinv a).symm.trans h1
  let ua : K := (Scheme.ΓSpecIso (.of K)).hom a
  let ub : K := (Scheme.ΓSpecIso (.of K)).hom b
  have huab : ua * ub = 1 := by
    change (Scheme.ΓSpecIso (.of K)).hom a * (Scheme.ΓSpecIso (.of K)).hom b = 1
    rw [← map_mul, hab, map_one]
  refine ⟨Units.mkOfMulEqOne ua ub huab, fun r ↦ ?_⟩
  rw [hhom r, map_mul, mul_comm]; rfl

private lemma sectionProjPoint_eq_mk {X : Scheme.{u}} {α : Type*} (L : InvertibleSheaf X)
    (s : α → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (P : Spec (.of K) ⟶ X)
    (e : ((InvertibleSheaf.pullback P).obj L).obj ≅ 𝟙_ (Spec (.of K)).Modules) :
    sectionProjPoint L s hs P =
      Projectivization.mk K (fun i ↦ evalSectionAt P L e (s i))
        (evalSectionAt_tuple_ne_zero P L e hs) := by
  rw [sectionProjPoint, Projectivization.mk_eq_mk_iff]
  obtain ⟨u, hu⟩ := unit_auto_app_top (e.symm ≪≫ specTrivIso P L)
  refine ⟨u, funext fun i ↦ ?_⟩
  let r : Γ(Spec (.of K), ⊤) := e.hom.app ⊤ (InvertibleSheaf.pullbackGlobalSection P L (s i))
  change (u : K) * (Scheme.ΓSpecIso (.of K)).hom r = evalSectionAt P L (specTrivIso P L) (s i)
  refine (hu r).symm.trans ?_
  dsimp only [evalSectionAt]
  congr 1
  have h1 : e.inv.app ⊤ (e.hom.app ⊤ (InvertibleSheaf.pullbackGlobalSection P L (s i))) =
      InvertibleSheaf.pullbackGlobalSection P L (s i) := by
    change ((e.hom ≫ e.inv).app ⊤) (InvertibleSheaf.pullbackGlobalSection P L (s i)) = _
    rw [e.hom_inv_id]; rfl
  exact congrArg ((specTrivIso P L).hom.app ⊤) h1

private lemma sectionProjPoint_iso {X : Scheme.{u}} {α : Type*} {L₁ L₂ : InvertibleSheaf X}
    (φ : L₁ ≅ L₂) {s₁ : α → Γ(L₁.obj, ⊤)} {s₂ : α → Γ(L₂.obj, ⊤)}
    (hs₁ : L₁.IsGeneratingSectionFamily s₁) (hs₂ : L₂.IsGeneratingSectionFamily s₂)
    (hφ : ∀ i, φ.hom.hom.app ⊤ (s₁ i) = s₂ i) (P : Spec (.of K) ⟶ X) :
    sectionProjPoint L₁ s₁ hs₁ P = sectionProjPoint L₂ s₂ hs₂ P := by
  let e₁ : ((InvertibleSheaf.pullback P).obj L₁).obj ≅ 𝟙_ (Spec (.of K)).Modules :=
    (Scheme.Modules.pullback P).mapIso ((SheafOfModules.isInvertible X).ι.mapIso φ) ≪≫
      specTrivIso P L₂
  rw [sectionProjPoint_eq_mk L₁ s₁ hs₁ P e₁, sectionProjPoint]
  congr 1; ext i
  change (Scheme.ΓSpecIso (.of K)).hom ((specTrivIso P L₂).hom.app ⊤
      (((Scheme.Modules.pullback P).map φ.hom.hom).app ⊤
        (InvertibleSheaf.pullbackGlobalSection P L₁ (s₁ i)))) = _
  rw [InvertibleSheaf.pullbackGlobalSection_def, Scheme.Hom.pullbackSectionsLE_naturality, hφ i]
  rfl

private lemma sectionProjPoint_pullback {X Y : Scheme.{u}} {α : Type*} (f : Y ⟶ X)
    (L : InvertibleSheaf X) (s : α → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s)
    (P : Spec (.of K) ⟶ Y) :
    sectionProjPoint ((InvertibleSheaf.pullback f).obj L)
      (fun i ↦ InvertibleSheaf.pullbackGlobalSection f L (s i)) (hs.pullback f) P =
      sectionProjPoint L s hs (P ≫ f) := by
  let e : ((InvertibleSheaf.pullback P).obj ((InvertibleSheaf.pullback f).obj L)).obj ≅
      𝟙_ (Spec (.of K)).Modules :=
    (Scheme.Modules.pullbackComp P f).app L.obj ≪≫ specTrivIso (P ≫ f) L
  rw [sectionProjPoint_eq_mk _ _ _ P e, sectionProjPoint]
  congr 1; ext i
  change (Scheme.ΓSpecIso (.of K)).hom ((specTrivIso (P ≫ f) L).hom.app ⊤
      (((Scheme.Modules.pullbackComp P f).hom.app L.obj).app ⊤
        (P.pullbackSectionsLE ((Scheme.Modules.pullback f).obj L.obj) ⊤ ⊤ P.preimage_top.ge
          (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (s i))))) = _
  rw [f.pullbackSectionsLE_comp_hom L.obj ⊤ P ⊤ f.preimage_top.ge P.preimage_top.ge (s i)]
  rfl

private lemma isGeneratingSectionFamily_tmulSection {X : Scheme.{u}} {α₁ α₂ : Type*}
    {L₁ L₂ : InvertibleSheaf X} {s₁ : α₁ → Γ(L₁.obj, ⊤)} {s₂ : α₂ → Γ(L₂.obj, ⊤)}
    (hs₁ : L₁.IsGeneratingSectionFamily s₁) (hs₂ : L₂.IsGeneratingSectionFamily s₂) :
    (L₁.tensorProduct L₂).IsGeneratingSectionFamily
      (fun p : α₁ × α₂ ↦ InvertibleSheaf.tmulSection L₁ L₂ ⊤ (s₁ p.1) (s₂ p.2)) := by
  rw [InvertibleSheaf.isGeneratingSectionFamily_iff_forall] at hs₁ hs₂ ⊢
  intro x; obtain ⟨i, hi⟩ := hs₁ x; obtain ⟨j, hj⟩ := hs₂ x
  exact ⟨(i, j), by rw [InvertibleSheaf.nonvanishingLocus_tmulSection]; exact ⟨hi, hj⟩⟩

private lemma sectionProjPoint_tmulSection {X : Scheme.{u}} {α₁ α₂ : Type*}
    (L₁ L₂ : InvertibleSheaf X) (s₁ : α₁ → Γ(L₁.obj, ⊤)) (s₂ : α₂ → Γ(L₂.obj, ⊤))
    (hs₁ : L₁.IsGeneratingSectionFamily s₁) (hs₂ : L₂.IsGeneratingSectionFamily s₂)
    (P : Spec (.of K) ⟶ X) :
    sectionProjPoint (L₁.tensorProduct L₂)
        (fun p : α₁ × α₂ ↦ InvertibleSheaf.tmulSection L₁ L₂ ⊤ (s₁ p.1) (s₂ p.2))
        (isGeneratingSectionFamily_tmulSection hs₁ hs₂) P =
      Projectivization.segre K (sectionProjPoint L₁ s₁ hs₁ P, sectionProjPoint L₂ s₂ hs₂ P) := by
  let e₁ := specTrivIso P L₁
  let e₂ := specTrivIso P L₂
  let e₁₂ : ((InvertibleSheaf.pullback P).obj (L₁.tensorProduct L₂)).obj ≅
      𝟙_ (Spec (.of K)).Modules :=
    (Scheme.Modules.pullback P).mapIso (InvertibleSheaf.tensorProductObjIso L₁ L₂) ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback P) L₁.obj L₂.obj) ≪≫
      (e₁ ⊗ᵢ e₂) ≪≫ λ_ (𝟙_ (Spec (.of K)).Modules)
  rw [sectionProjPoint_eq_mk _ _ _ P e₁₂, sectionProjPoint, sectionProjPoint,
    Projectivization.segre_mk]
  congr 1; ext ⟨i, j⟩
  let r₁ : Γ(Spec (.of K), ⊤) := e₁.hom.app ⊤ (InvertibleSheaf.pullbackGlobalSection P L₁ (s₁ i))
  let r₂ : Γ(Spec (.of K), ⊤) := e₂.hom.app ⊤ (InvertibleSheaf.pullbackGlobalSection P L₂ (s₂ j))
  change (Scheme.ΓSpecIso (.of K)).hom (e₁₂.hom.app ⊤
    (InvertibleSheaf.pullbackGlobalSection P (L₁.tensorProduct L₂)
      (InvertibleSheaf.tmulSection L₁ L₂ ⊤ (s₁ i) (s₂ j)))) =
    (Scheme.ΓSpecIso (.of K)).hom r₁ * (Scheme.ΓSpecIso (.of K)).hom r₂
  have h1 :
      ((Scheme.Modules.pullback P).map (InvertibleSheaf.tensorProductObjIso L₁ L₂).hom).app ⊤
        (InvertibleSheaf.pullbackGlobalSection P (L₁.tensorProduct L₂)
          (InvertibleSheaf.tmulSection L₁ L₂ ⊤ (s₁ i) (s₂ j))) =
      P.pullbackSectionsLE (L₁.obj ⊗ L₂.obj) ⊤ ⊤ P.preimage_top.ge
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₁.obj L₂.obj
          (s₁ i ⊗ₜ s₂ j)) := by
    rw [InvertibleSheaf.pullbackGlobalSection_def, Scheme.Hom.pullbackSectionsLE_naturality,
      InvertibleSheaf.tensorProductObjIso_hom_app_tmulSection]
  have h2 :
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback P) L₁.obj L₂.obj).app ⊤
        (P.pullbackSectionsLE (L₁.obj ⊗ L₂.obj) ⊤ ⊤ P.preimage_top.ge
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₁.obj L₂.obj
            (s₁ i ⊗ₜ s₂ j))) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤)
        ((Scheme.Modules.pullback P).obj L₁.obj) ((Scheme.Modules.pullback P).obj L₂.obj)
        (InvertibleSheaf.pullbackGlobalSection P L₁ (s₁ i) ⊗ₜ
          InvertibleSheaf.pullbackGlobalSection P L₂ (s₂ j)) := by
    let jTop : (⊤ : (Spec (.of K)).Opens) ⟶ P ⁻¹ᵁ (⊤ : X.Opens) := homOfLE P.preimage_top.ge
    let x₀ : Γ(L₁.obj ⊗ L₂.obj, ⊤) :=
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₁.obj L₂.obj (s₁ i ⊗ₜ s₂ j)
    have hle0 := P.pullbackSectionsLE_apply (L₁.obj ⊗ L₂.obj) ⊤ ⊤ P.preimage_top.ge x₀
    have hle1 : InvertibleSheaf.pullbackGlobalSection P L₁ (s₁ i) =
        ((Scheme.Modules.pullback P).obj L₁.obj).presheaf.map jTop.op
          (P.pullbackSections L₁.obj ⊤ (s₁ i)) := by
      rw [InvertibleSheaf.pullbackGlobalSection_def, Scheme.Hom.pullbackSectionsLE_apply]
    have hle2 : InvertibleSheaf.pullbackGlobalSection P L₂ (s₂ j) =
        ((Scheme.Modules.pullback P).obj L₂.obj).presheaf.map jTop.op
          (P.pullbackSections L₂.obj ⊤ (s₂ j)) := by
      rw [InvertibleSheaf.pullbackGlobalSection_def, Scheme.Hom.pullbackSectionsLE_apply]
    have hδ := P.δ_app_pullbackSections_μ L₁.obj ⊤ L₂.obj (s₁ i) (s₂ j)
    have hnat :=
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback P)
        L₁.obj L₂.obj).mapPresheaf.naturality_apply
        jTop.op (P.pullbackSections (L₁.obj ⊗ L₂.obj) ⊤ x₀)
    have hstep1 := congrArg
      ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback P) L₁.obj L₂.obj).app ⊤) hle0
    have hstep2 := hstep1.trans hnat
    have hstep3 := hstep2.trans (congrArg
      (((Scheme.Modules.pullback P).obj L₁.obj ⊗
        (Scheme.Modules.pullback P).obj L₂.obj).presheaf.map jTop.op) hδ)
    have hstep4 := hstep3.trans
      (Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul _ _ jTop _ _)
    have htmul_eq :
        (((Scheme.Modules.pullback P).obj L₁.obj).presheaf.map jTop.op
            (P.pullbackSections L₁.obj ⊤ (s₁ i)) ⊗ₜ[Γ(Spec (.of K), ⊤)]
          ((Scheme.Modules.pullback P).obj L₂.obj).presheaf.map jTop.op
            (P.pullbackSections L₂.obj ⊤ (s₂ j))) =
        (InvertibleSheaf.pullbackGlobalSection P L₁ (s₁ i) ⊗ₜ[Γ(Spec (.of K), ⊤)]
          InvertibleSheaf.pullbackGlobalSection P L₂ (s₂ j)) :=
      congrArg₂ (TensorProduct.tmul _) hle1.symm hle2.symm
    exact hstep4.trans (congrArg _ htmul_eq)
  have h3 :
      ((λ_ (𝟙_ (Spec (.of K)).Modules)).hom.app ⊤)
        (((e₁.hom ⊗ₘ e₂.hom).app ⊤)
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤)
            ((Scheme.Modules.pullback P).obj L₁.obj) ((Scheme.Modules.pullback P).obj L₂.obj)
            (InvertibleSheaf.pullbackGlobalSection P L₁ (s₁ i) ⊗ₜ
              InvertibleSheaf.pullbackGlobalSection P L₂ (s₂ j)))) =
      (show Γ(𝟙_ (Spec (.of K)).Modules, ⊤) from r₁ * r₂) := by
    have hnat := congr($(
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor ⊤) e₁.hom e₂.hom).symm)
      (InvertibleSheaf.pullbackGlobalSection P L₁ (s₁ i) ⊗ₜ
        InvertibleSheaf.pullbackGlobalSection P L₂ (s₂ j)))
    exact (congrArg ((λ_ (𝟙_ (Spec (.of K)).Modules)).hom.app ⊤) hnat).trans
      ((Spec (.of K)).leftUnitor_hom_app_μ_tmul ⊤ r₁ r₂)
  have he12 :
      (e₁₂.hom.app ⊤
        (InvertibleSheaf.pullbackGlobalSection P (L₁.tensorProduct L₂)
          (InvertibleSheaf.tmulSection L₁ L₂ ⊤ (s₁ i) (s₂ j))) : Γ(Spec (.of K), ⊤)) = r₁ * r₂ := by
    change ((λ_ (𝟙_ (Spec (.of K)).Modules)).hom.app ⊤)
      (((e₁.hom ⊗ₘ e₂.hom).app ⊤)
        ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback P) L₁.obj L₂.obj).app ⊤
          (((Scheme.Modules.pullback P).map (InvertibleSheaf.tensorProductObjIso L₁ L₂).hom).app ⊤
            (InvertibleSheaf.pullbackGlobalSection P (L₁.tensorProduct L₂)
              (InvertibleSheaf.tmulSection L₁ L₂ ⊤ (s₁ i) (s₂ j)))))) = r₁ * r₂
    rw [h1, h2, h3]
  rw [he12, map_mul]

/-- Equivalence between `Fin (((n₁ + 1) * (n₂ + 1) - 1) + 1)` and `Fin (n₁ + 1) × Fin (n₂ + 1)`. -/
private def finProdIndexEquiv (n₁ n₂ : ℕ) :
    Fin (((n₁ + 1) * (n₂ + 1) - 1) + 1) ≃ Fin (n₁ + 1) × Fin (n₂ + 1) :=
  (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n₁) (Nat.succ_pos n₂)))).trans
    finProdFinEquiv.symm

/-- Flattened tensor-product generating section family on `L₁.tensorProduct L₂`. -/
private def tmulFinSections {X : Scheme.{u}} {n₁ n₂ : ℕ} (L₁ L₂ : InvertibleSheaf X)
    (s₁ : Fin (n₁ + 1) → Γ(L₁.obj, ⊤)) (s₂ : Fin (n₂ + 1) → Γ(L₂.obj, ⊤)) :
    Fin (((n₁ + 1) * (n₂ + 1) - 1) + 1) → Γ((L₁.tensorProduct L₂).obj, ⊤) :=
  fun k ↦ InvertibleSheaf.tmulSection L₁ L₂ ⊤
    (s₁ (finProdIndexEquiv n₁ n₂ k).1) (s₂ (finProdIndexEquiv n₁ n₂ k).2)

private lemma isGeneratingSectionFamily_tmulFinSections {X : Scheme.{u}} {n₁ n₂ : ℕ}
    {L₁ L₂ : InvertibleSheaf X} {s₁ : Fin (n₁ + 1) → Γ(L₁.obj, ⊤)}
    {s₂ : Fin (n₂ + 1) → Γ(L₂.obj, ⊤)}
    (hs₁ : L₁.IsGeneratingSectionFamily s₁) (hs₂ : L₂.IsGeneratingSectionFamily s₂) :
    (L₁.tensorProduct L₂).IsGeneratingSectionFamily (tmulFinSections L₁ L₂ s₁ s₂) := by
  rw [InvertibleSheaf.isGeneratingSectionFamily_iff_forall] at hs₁ hs₂ ⊢
  intro x; obtain ⟨a, ha⟩ := hs₁ x; obtain ⟨b, hb⟩ := hs₂ x
  exact ⟨(finProdIndexEquiv n₁ n₂).symm (a, b), by
    dsimp only [tmulFinSections]
    rw [Equiv.apply_symm_apply, InvertibleSheaf.nonvanishingLocus_tmulSection]
    exact ⟨ha, hb⟩⟩

private lemma logHeight_tmulFinSections [Height.AdmissibleAbsValues K] {X : Scheme.{u}}
    {n₁ n₂ : ℕ} (L₁ L₂ : InvertibleSheaf X)
    (s₁ : Fin (n₁ + 1) → Γ(L₁.obj, ⊤)) (s₂ : Fin (n₂ + 1) → Γ(L₂.obj, ⊤))
    (hs₁ : L₁.IsGeneratingSectionFamily s₁) (hs₂ : L₂.IsGeneratingSectionFamily s₂)
    (P : Spec (.of K) ⟶ X) :
    (sectionProjPoint (L₁.tensorProduct L₂) (tmulFinSections L₁ L₂ s₁ s₂)
      (isGeneratingSectionFamily_tmulFinSections hs₁ hs₂) P).logHeight =
      (sectionProjPoint L₁ s₁ hs₁ P).logHeight + (sectionProjPoint L₂ s₂ hs₂ P).logHeight := by
  have hre : (sectionProjPoint (L₁.tensorProduct L₂) (tmulFinSections L₁ L₂ s₁ s₂)
        (isGeneratingSectionFamily_tmulFinSections hs₁ hs₂) P).logHeight =
      (sectionProjPoint (L₁.tensorProduct L₂)
        (fun p : Fin (n₁ + 1) × Fin (n₂ + 1) ↦
          InvertibleSheaf.tmulSection L₁ L₂ ⊤ (s₁ p.1) (s₂ p.2))
        (isGeneratingSectionFamily_tmulSection hs₁ hs₂) P).logHeight := by
    rw [sectionProjPoint, sectionProjPoint, Projectivization.logHeight_mk,
      Projectivization.logHeight_mk]
    exact Height.logHeight_comp_equiv (finProdIndexEquiv n₁ n₂)
      (fun p ↦ evalSectionAt P (L₁.tensorProduct L₂) (specTrivIso P (L₁.tensorProduct L₂))
        (InvertibleSheaf.tmulSection L₁ L₂ ⊤ (s₁ p.1) (s₂ p.2)))
  rw [hre, sectionProjPoint_tmulSection L₁ L₂ s₁ s₂ hs₁ hs₂ P, Projectivization.logHeight_segre]

private lemma toProjectiveSpace_comp_eq_of_sectionProjPoint_eq {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] {n : ℕ} (L : InvertibleSheaf X)
    (t : Fin (n + 1) → Γ(L.obj, ⊤)) (ht : L.IsGeneratingSectionFamily t)
    {P₁ P₂ : Spec (.of K) ⟶ X}
    (hP₁ : P₁ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hP₂ : P₂ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (heq : sectionProjPoint L t ht P₁ = sectionProjPoint L t ht P₂) :
    P₁ ≫ L.toProjectiveSpace K t ht = P₂ ≫ L.toProjectiveSpace K t ht := by
  let g := L.toProjectiveSpace K t ht
  have hself : (Spec (.of K) ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K))
    rw [Algebra.algebraMap_self]; exact Spec.map_id _
  have hg1 : P₁ ≫ g ≫ (projectiveSpace K n ↘ Spec (.of K)) = Spec (.of K) ↘ Spec (.of K) := by
    rw [L.toProjectiveSpace_over t ht, hP₁, hself]
  have hg2 : P₂ ≫ g ≫ (projectiveSpace K n ↘ Spec (.of K)) = Spec (.of K) ↘ Spec (.of K) := by
    rw [L.toProjectiveSpace_over t ht, hP₂, hself]
  have hsub : (⟨P₁ ≫ g, by rw [Category.assoc]; exact hg1⟩ :
      {f : Spec (.of K) ⟶ projectiveSpace K n //
        f ≫ (projectiveSpace K n ↘ Spec (.of K)) = Spec (.of K) ↘ Spec (.of K)}) =
      ⟨P₂ ≫ g, by rw [Category.assoc]; exact hg2⟩ := by
    apply (projectiveSpaceOverEquivGeneratingSectionClass K n (Spec (.of K))).injective
    simp only [projectiveSpaceOverEquivGeneratingSectionClass_apply,
      GeneratingSectionClass.mk_eq_mk_iff]
    let eqIso := L.pullbackTwistingIsoOfToProjectiveSpace K t ht
    let φ (P : Spec (.of K) ⟶ X) :
        (InvertibleSheaf.pullback (P ≫ g)).obj (projectiveSpaceTwistingOne K n) ≅
          (InvertibleSheaf.pullback P).obj L :=
      ((InvertibleSheaf.pullbackComp P g).app (projectiveSpaceTwistingOne K n)).symm ≪≫
        (InvertibleSheaf.pullback P).mapIso eqIso
    have hφ (P : Spec (.of K) ⟶ X) (i : Fin (n + 1)) :
        (φ P).hom.hom.app ⊤ (((projectiveSpaceUniversalFamily K n).pullback (P ≫ g)).sections i) =
          InvertibleSheaf.pullbackGlobalSection P L (t i) := by
      change (((InvertibleSheaf.pullback P).map eqIso.hom).hom.app ⊤)
        ((((InvertibleSheaf.pullbackComp P g).inv.app (projectiveSpaceTwistingOne K n)).hom.app ⊤)
          ((P ≫ g).pullbackSectionsLE (projectiveSpaceTwistingOne K n).obj ⊤ ⊤
            (P ≫ g).preimage_top.ge (projectiveSpaceCoordSection K n i))) =
        P.pullbackSectionsLE L.obj ⊤ ⊤ P.preimage_top.ge (t i)
      have hstep1 :
          (((InvertibleSheaf.pullbackComp P g).inv.app (projectiveSpaceTwistingOne K n)).hom.app ⊤)
            ((P ≫ g).pullbackSectionsLE (projectiveSpaceTwistingOne K n).obj ⊤ ⊤
              (P ≫ g).preimage_top.ge (projectiveSpaceCoordSection K n i)) =
          P.pullbackSectionsLE
            ((InvertibleSheaf.pullback g).obj (projectiveSpaceTwistingOne K n)).obj
            ⊤ ⊤ P.preimage_top.ge
            (g.pullbackSectionsLE (projectiveSpaceTwistingOne K n).obj ⊤ ⊤ g.preimage_top.ge
              (projectiveSpaceCoordSection K n i)) := by
        rw [InvertibleSheaf.pullbackComp_inv_app_hom]
        exact eqToHom_comp_app_top_eq _ _ _ HEq.rfl HEq.rfl
          (g.pullbackSectionsLE_comp (projectiveSpaceTwistingOne K n).obj ⊤ P ⊤
            g.preimage_top.ge P.preimage_top.ge (projectiveSpaceCoordSection K n i))
      rw [hstep1, InvertibleSheaf.pullback_map]
      refine eqToHom_comp_app_top_eq _ _ _ HEq.rfl HEq.rfl ?_
      have hnat := Scheme.Hom.pullbackSectionsLE_naturality (g := P)
        (M := ((InvertibleSheaf.pullback g).obj (projectiveSpaceTwistingOne K n)).obj)
        (N := L.obj) (φ := eqIso.hom.hom) (U := ⊤) (V := ⊤) (hV := P.preimage_top.ge)
        (g.pullbackSectionsLE (projectiveSpaceTwistingOne K n).obj ⊤ ⊤ g.preimage_top.ge
          (projectiveSpaceCoordSection K n i))
      exact hnat.trans (congrArg (P.pullbackSectionsLE L.obj ⊤ ⊤ P.preimage_top.ge)
        (L.pullbackTwistingIsoOfToProjectiveSpace_hom_app_top t ht i))
    rw [sectionProjPoint, sectionProjPoint, Projectivization.mk_eq_mk_iff] at heq
    obtain ⟨u, hu⟩ := heq
    let mul (r : Γ(Spec (.of K), ⊤)) : 𝟙_ (Spec (.of K)).Modules ⟶ 𝟙_ (Spec (.of K)).Modules :=
      (𝟙_ (Spec (.of K)).Modules).unitHomEquivTop.symm r
    let rU : Γ(Spec (.of K), ⊤) := (Scheme.ΓSpecIso (.of K)).inv ((u⁻¹ : Kˣ) : K)
    let rUinv : Γ(Spec (.of K), ⊤) := (Scheme.ΓSpecIso (.of K)).inv (u : K)
    have hmul_app (r : Γ(Spec (.of K), ⊤)) (W : (Spec (.of K)).Opens) (x : Γ(Spec (.of K), W)) :
        ((mul r).app W x : Γ(Spec (.of K), W)) =
          x * (Spec (.of K)).presheaf.map W.leTop.op r :=
      (𝟙_ (Spec (.of K)).Modules).unitHomEquivTop_symm_val_app r W x
    have hmul_top (r x : Γ(Spec (.of K), ⊤)) :
        ((mul r).app ⊤ x : Γ(Spec (.of K), ⊤)) = x * r := by
      rw [hmul_app]
      have h1 : (⊤ : (Spec (.of K)).Opens).leTop = 𝟙 ⊤ := Subsingleton.elim _ _
      rw [h1, op_id]; simp
      rfl
    let hmul_iso : 𝟙_ (Spec (.of K)).Modules ≅ 𝟙_ (Spec (.of K)).Modules :=
      { hom := mul rU
        inv := mul rUinv
        hom_inv_id := by
          ext W x
          let x' : Γ(Spec (.of K), W) := x
          have h1 := hmul_app rU W x'
          have h2 := hmul_app rUinv W ((mul rU).app W x')
          change ((mul rUinv).app W ((mul rU).app W x') : Γ(Spec (.of K), W)) = x'
          rw [h2, h1, mul_assoc, ← map_mul]
          have hrr : rU * rUinv = 1 := by
            dsimp only [rU, rUinv]; rw [← map_mul, Units.inv_mul, map_one]
          rw [hrr, map_one, mul_one]
        inv_hom_id := by
          ext W x
          let x' : Γ(Spec (.of K), W) := x
          have h1 := hmul_app rUinv W x'
          have h2 := hmul_app rU W ((mul rUinv).app W x')
          change ((mul rU).app W ((mul rUinv).app W x') : Γ(Spec (.of K), W)) = x'
          rw [h2, h1, mul_assoc, ← map_mul]
          have hrr : rUinv * rU = 1 := by
            dsimp only [rU, rUinv]; rw [← map_mul, Units.mul_inv, map_one]
          rw [hrr, map_one, mul_one] }
    let ψObj : ((InvertibleSheaf.pullback P₁).obj L).obj ≅
        ((InvertibleSheaf.pullback P₂).obj L).obj :=
      specTrivIso P₁ L ≪≫ hmul_iso ≪≫ (specTrivIso P₂ L).symm
    let ψ : (InvertibleSheaf.pullback P₁).obj L ≅ (InvertibleSheaf.pullback P₂).obj L :=
      ObjectProperty.isoMk (SheafOfModules.isInvertible (Spec (.of K))) ψObj
    have hψ (i : Fin (n + 1)) :
        ψ.hom.hom.app ⊤ (InvertibleSheaf.pullbackGlobalSection P₁ L (t i)) =
          InvertibleSheaf.pullbackGlobalSection P₂ L (t i) := by
      have hψhom : ψ.hom.hom = (specTrivIso P₁ L).hom ≫ hmul_iso.hom ≫ (specTrivIso P₂ L).inv := rfl
      rw [hψhom, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
      simp only [ConcreteCategory.comp_apply]
      change (specTrivIso P₂ L).inv.app ⊤ ((mul rU).app ⊤ ((specTrivIso P₁ L).hom.app ⊤
          (InvertibleSheaf.pullbackGlobalSection P₁ L (t i)))) =
        InvertibleSheaf.pullbackGlobalSection P₂ L (t i)
      have hi₀ : (u : K) * evalSectionAt P₂ L (specTrivIso P₂ L) (t i) =
          evalSectionAt P₁ L (specTrivIso P₁ L) (t i) := by
        simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu i
      have hi : ((u⁻¹ : Kˣ) : K) * evalSectionAt P₁ L (specTrivIso P₁ L) (t i) =
          evalSectionAt P₂ L (specTrivIso P₂ L) (t i) := by
        rw [← hi₀, ← mul_assoc, Units.inv_mul, one_mul]
      let x1 : Γ(Spec (.of K), ⊤) :=
        (specTrivIso P₁ L).hom.app ⊤ (InvertibleSheaf.pullbackGlobalSection P₁ L (t i))
      have hsec : ((mul rU).app ⊤ x1 : Γ(Spec (.of K), ⊤)) =
          (specTrivIso P₂ L).hom.app ⊤ (InvertibleSheaf.pullbackGlobalSection P₂ L (t i)) := by
        apply (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective
        change (Scheme.ΓSpecIso (.of K)).hom ((mul rU).app ⊤ x1 : Γ(Spec (.of K), ⊤)) =
          evalSectionAt P₂ L (specTrivIso P₂ L) (t i)
        rw [hmul_top rU x1, map_mul, mul_comm]
        change (Scheme.ΓSpecIso (.of K)).hom ((Scheme.ΓSpecIso (.of K)).inv ((u⁻¹ : Kˣ) : K)) *
          evalSectionAt P₁ L (specTrivIso P₁ L) (t i) = _
        have hcan : (Scheme.ΓSpecIso (.of K)).hom
            ((Scheme.ΓSpecIso (.of K)).inv ((u⁻¹ : Kˣ) : K)) = ((u⁻¹ : Kˣ) : K) :=
          congr($((Scheme.ΓSpecIso (.of K)).inv_hom_id) ((u⁻¹ : Kˣ) : K))
        rw [hcan, hi]
      change (specTrivIso P₂ L).inv.app ⊤ ((mul rU).app ⊤ x1) = _
      rw [hsec]
      change ((specTrivIso P₂ L).hom ≫ (specTrivIso P₂ L).inv).app ⊤ _ = _
      rw [(specTrivIso P₂ L).hom_inv_id]; rfl
    refine ⟨φ P₁ ≪≫ ψ ≪≫ (φ P₂).symm, fun i ↦ ?_⟩
    change (φ P₂).inv.hom.app ⊤ (ψ.hom.hom.app ⊤ ((φ P₁).hom.hom.app ⊤
        (((projectiveSpaceUniversalFamily K n).pullback (P₁ ≫ g)).sections i))) =
      ((projectiveSpaceUniversalFamily K n).pullback (P₂ ≫ g)).sections i
    rw [hφ P₁ i, hψ i, ← hφ P₂ i]
    change (((φ P₂).hom ≫ (φ P₂).inv).hom.app ⊤) _ = _
    rw [(φ P₂).hom_inv_id]; rfl
  exact congrArg Subtype.val hsub

end SectionProjPoint

/-! ### Section 3: Cauchy root bounds and finite-morphism height comparison -/

section HeightComparison

variable {K : Type u} [Field K]

private lemma finset_prod_le_one_of_nonneg {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul ha1 hs1 hs0 zero_le_one
      _ = 1 := one_mul 1

private lemma finset_one_le_prod {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_single_le_prod {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {a : α} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  have h1 : 1 ≤ ∏ i ∈ s.erase a, f i :=
    finset_one_le_prod _ _ fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
  calc f a = f a * 1 := (mul_one _).symm
    _ ≤ f a * ∏ i ∈ s.erase a, f i :=
      mul_le_mul_of_nonneg_left h1 (zero_le_one.trans (hf a ha))

private lemma multiset_one_le_prod_map {α : Type*} (s : Multiset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 1 ≤ f a) : 1 ≤ (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hf a (Multiset.mem_cons_self a s))
      (ih fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb))

private lemma absVal_sum_lt_of_isNonarchimedean {α : Type*} (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) (s : Finset α) (f : α → K) {M : ℝ} (hM : 0 < M)
    (hf : ∀ i ∈ s, v (f i) < M) : v (∑ i ∈ s, f i) < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hv (f a) (∑ i ∈ s, f i))
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma absVal_sum_le_of_isNonarchimedean {α : Type*} (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) (s : Finset α) (f : α → K) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (hv (f a) (∑ i ∈ s, f i))
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma monic_pow_eq_neg_sum_range {p : Polynomial K} (hp : p.Monic) {z : K}
    (hz : p.eval z = 0) :
    0 < p.natDegree ∧ z ^ p.natDegree = -∑ k ∈ Finset.range p.natDegree, p.coeff k * z ^ k := by
  have hd : 0 < p.natDegree := by
    by_contra h0
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp (Nat.eq_zero_of_not_pos h0)
    rw [hp1, Polynomial.eval_one] at hz; exact one_ne_zero hz
  refine ⟨hd, ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hz
  exact eq_neg_of_add_eq_zero_right hz

private lemma absVal_le_of_monic_eval_eq_zero (v : AbsoluteValue K ℝ) {p : Polynomial K}
    (hp : p.Monic) {z : K} (hz : p.eval z = 0) {B : ℝ} (hB : 1 ≤ B)
    (hsum : ∑ k ∈ Finset.range p.natDegree, v (p.coeff k) ≤ B) : v z ≤ B := by
  by_cases h1 : v z ≤ 1
  · exact h1.trans hB
  · push Not at h1
    obtain ⟨hd, hpow⟩ := monic_pow_eq_neg_sum_range hp hz
    set d := p.natDegree
    have hpow_le : (v z) ^ d ≤ (∑ k ∈ Finset.range d, v (p.coeff k)) * (v z) ^ (d - 1) := by
      calc (v z) ^ d = v (z ^ d) := (map_pow v z d).symm
        _ = v (-∑ k ∈ Finset.range d, p.coeff k * z ^ k) := congrArg v hpow
        _ = v (∑ k ∈ Finset.range d, p.coeff k * z ^ k) := map_neg_eq_map v _
        _ ≤ ∑ k ∈ Finset.range d, v (p.coeff k * z ^ k) := v.sum_le _ _
        _ = ∑ k ∈ Finset.range d, v (p.coeff k) * (v z) ^ k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_pow]
        _ ≤ ∑ k ∈ Finset.range d, v (p.coeff k) * (v z) ^ (d - 1) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (v.nonneg _)
        _ = (∑ k ∈ Finset.range d, v (p.coeff k)) * (v z) ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hpos : 0 < (v z) ^ (d - 1) := pow_pos (by linarith) _
    have hmul : v z * (v z) ^ (d - 1) ≤ B * (v z) ^ (d - 1) := by
      calc v z * (v z) ^ (d - 1) = (v z) ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
        _ ≤ (∑ k ∈ Finset.range d, v (p.coeff k)) * (v z) ^ (d - 1) := hpow_le
        _ ≤ B * (v z) ^ (d - 1) := mul_le_mul_of_nonneg_right hsum hpos.le
    exact le_of_mul_le_mul_right hmul hpos

private lemma absVal_le_of_monic_eval_eq_zero_of_isNonarchimedean (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) {p : Polynomial K} (hp : p.Monic) {z : K} (hz : p.eval z = 0)
    {B : ℝ} (hB : 1 ≤ B) (hcoeff : ∀ k ∈ Finset.range p.natDegree, v (p.coeff k) ≤ B) :
    v z ≤ B := by
  by_contra hlt; push Not at hlt
  obtain ⟨hd, hpow⟩ := monic_pow_eq_neg_sum_range hp hz
  set d := p.natDegree
  have hvz1 : 1 < v z := lt_of_le_of_lt hB hlt
  have hpos : 0 < (v z) ^ (d - 1) := pow_pos (by linarith) _
  have hlt_sum : v (∑ k ∈ Finset.range d, p.coeff k * z ^ k) < (v z) ^ d := by
    refine absVal_sum_lt_of_isNonarchimedean v hv _ _ (pow_pos (by linarith) d) fun k hk ↦ ?_
    calc v (p.coeff k * z ^ k) = v (p.coeff k) * (v z) ^ k := by rw [map_mul, map_pow]
      _ ≤ B * (v z) ^ (d - 1) := mul_le_mul (hcoeff k hk)
          (pow_le_pow_right₀ hvz1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
          (pow_nonneg (v.nonneg _) _) (by linarith)
      _ < v z * (v z) ^ (d - 1) := mul_lt_mul_of_pos_right hlt hpos
      _ = (v z) ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have heq : v (∑ k ∈ Finset.range d, p.coeff k * z ^ k) = (v z) ^ d := by
    rw [← map_neg_eq_map v, ← hpow, map_pow]
  exact lt_irrefl _ (heq ▸ hlt_sum)

private lemma absVal_mvEval_le (v : AbsoluteValue K ℝ) {m : ℕ} (F : MvPolynomial (Fin m) K)
    {u : Fin m → K} (hu : ∀ j, v (u j) ≤ 1) :
    v (MvPolynomial.eval u F) ≤ ∑ e ∈ F.support, v (F.coeff e) := by
  rw [MvPolynomial.eval_eq']
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [map_mul, map_prod]
  have hprod : ∏ j : Fin m, v (u j ^ e j) ≤ 1 :=
    finset_prod_le_one_of_nonneg _ _ (fun j _ ↦ v.nonneg _) fun j _ ↦ by
      rw [map_pow]; exact pow_le_one₀ (v.nonneg _) (hu j)
  calc v (F.coeff e) * ∏ j : Fin m, v (u j ^ e j) ≤ v (F.coeff e) * 1 :=
        mul_le_mul_of_nonneg_left hprod (v.nonneg _)
    _ = v (F.coeff e) := mul_one _

private lemma absVal_mvEval_le_of_isNonarchimedean (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) {m : ℕ} (F : MvPolynomial (Fin m) K) {u : Fin m → K}
    (hu : ∀ j, v (u j) ≤ 1) {B : ℝ} (hB : 0 ≤ B) (hF : ∀ e ∈ F.support, v (F.coeff e) ≤ B) :
    v (MvPolynomial.eval u F) ≤ B := by
  rw [MvPolynomial.eval_eq']
  refine absVal_sum_le_of_isNonarchimedean v hv _ _ hB fun e he ↦ ?_
  rw [map_mul, map_prod]
  have hprod : ∏ j : Fin m, v (u j ^ e j) ≤ 1 :=
    finset_prod_le_one_of_nonneg _ _ (fun j _ ↦ v.nonneg _) fun j _ ↦ by
      rw [map_pow]; exact pow_le_one₀ (v.nonneg _) (hu j)
  calc v (F.coeff e) * ∏ j : Fin m, v (u j ^ e j) ≤ v (F.coeff e) * 1 :=
        mul_le_mul_of_nonneg_left hprod (v.nonneg _)
    _ = v (F.coeff e) := mul_one _
    _ ≤ B := hF e he

private lemma hasFiniteMulSupport_mul {α : Type*} {f g : α → ℝ}
    (hf : f.HasFiniteMulSupport) (hg : g.HasFiniteMulSupport) :
    (fun a ↦ f a * g a).HasFiniteMulSupport :=
  (hf.union hg).subset (Function.mulSupport_mul f g)

private lemma hasFiniteMulSupport_iSup_nonarch [Height.AdmissibleAbsValues K] {α : Type*}
    [Finite α] {x : α → K} (hx : x ≠ 0) :
    (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
      ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have _ : Nonempty α := ⟨i₀⟩
  let S : Set (Height.AdmissibleAbsValues.nonarchAbsVal (K := K)) :=
    ⋃ i ∈ Finset.univ.filter (fun i ↦ x i ≠ 0),
      Function.mulSupport (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦ v.val (x i))
  have hS : S.Finite :=
    (Finset.finite_toSet _).biUnion fun i hi ↦
      Height.AdmissibleAbsValues.hasFiniteMulSupport (Finset.mem_filter.mp hi).2
  refine hS.subset fun v hv ↦ ?_
  by_contra hnot
  apply hv
  refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
  · by_cases hxi : x i = 0
    · simp [hxi]
    · exact (by_contra fun hne ↦
        hnot (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩) hne) :
        v.val (x i) = 1).le
  · have h1 : v.val (x i₀) = 1 := by_contra fun hne ↦
      hnot (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩) hne)
    exact h1 ▸ Finite.le_ciSup_of_le i₀ le_rfl

private lemma hasFiniteMulSupport_finset_prod_max [Height.AdmissibleAbsValues K] (S : Finset K) :
    (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
      ∏ c ∈ S, max (v.val c) 1).HasFiniteMulSupport := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Function.HasFiniteMulSupport]
  | insert c S hc ih =>
    have hc_supp : (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
        max (v.val c) 1).HasFiniteMulSupport := by
      by_cases hc0 : c = 0
      · subst hc0; simp [Function.HasFiniteMulSupport]
      · refine (Height.AdmissibleAbsValues.hasFiniteMulSupport hc0).subset fun v hv h1 ↦ ?_
        apply hv; simp [h1]
    have hfun : (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
        ∏ a ∈ insert c S, max (v.val a) 1) =
        fun v ↦ max (v.val c) 1 * ∏ a ∈ S, max (v.val a) 1 :=
      funext fun v ↦ Finset.prod_insert hc
    rw [hfun]
    exact hasFiniteMulSupport_mul hc_supp ih

private lemma eval_sectionRatio_at_point {X : Scheme.{u}} (L : InvertibleSheaf X)
    (t₀ s : Γ(L.obj, ⊤)) (P : Spec (.of K) ⟶ X)
    (e : ((InvertibleSheaf.pullback P).obj L).obj ≅ 𝟙_ (Spec (.of K)).Modules)
    (ht₀ : evalSectionAt P L e t₀ ≠ 0) :
    have hU : ⊤ ≤ P ⁻¹ᵁ L.obj.nonvanishingLocus t₀ :=
      (open_eq_top_of_mem_closedPoint _ ((evalSectionAt_ne_zero_iff P L e t₀).mp ht₀)).ge
    ((Scheme.ΓSpecIso (.of K)).hom (P.appLE (L.obj.nonvanishingLocus t₀) ⊤ hU
      (L.sectionRatio t₀ s le_rfl))) =
      evalSectionAt P L e s / evalSectionAt P L e t₀ := by
  intro hU
  let U := L.obj.nonvanishingLocus t₀
  have hpb := congrArg (P.pullbackSectionsLE L.obj U ⊤ hU)
    (L.sectionRatio_smul t₀ s (U := U) le_rfl)
  rw [LinearMap.map_smulₛₗ,
    P.pullbackSectionsLE_map L.obj ⊤ ⊤ P.preimage_top.ge U.leTop hU t₀,
    P.pullbackSectionsLE_map L.obj ⊤ ⊤ P.preimage_top.ge U.leTop hU s] at hpb
  have he := congrArg (fun x ↦ (Scheme.ΓSpecIso (.of K)).hom (e.hom.app ⊤ x)) hpb
  have hsm := e.hom.app_smul (U := ⊤)
    (P.appLE U ⊤ hU (L.sectionRatio t₀ s le_rfl))
    (InvertibleSheaf.pullbackGlobalSection P L t₀)
  let r0 : Γ(Spec (.of K), ⊤) := e.hom.app ⊤ (InvertibleSheaf.pullbackGlobalSection P L t₀)
  change (Scheme.ΓSpecIso (.of K)).hom
    (e.hom.app ⊤ (P.appLE U ⊤ hU (L.sectionRatio t₀ s le_rfl) •
      InvertibleSheaf.pullbackGlobalSection P L t₀)) = evalSectionAt P L e s at he
  rw [hsm] at he
  change (Scheme.ΓSpecIso (.of K)).hom
    (P.appLE U ⊤ hU (L.sectionRatio t₀ s le_rfl) * r0) = evalSectionAt P L e s at he
  rw [map_mul] at he
  exact (eq_div_iff ht₀).mpr he

private lemma eval_comp_projectiveSpaceChartHom {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    {m : ℕ} (L : InvertibleSheaf X) (t : Fin (m + 1) → Γ(L.obj, ⊤)) (a : Fin (m + 1))
    (P : Spec (.of K) ⟶ X) (hP : P ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (e : ((InvertibleSheaf.pullback P).obj L).obj ≅ 𝟙_ (Spec (.of K)).Modules)
    (ha : evalSectionAt P L e (t a) ≠ 0) :
    have hU : ⊤ ≤ P ⁻¹ᵁ L.obj.nonvanishingLocus (t a) :=
      (open_eq_top_of_mem_closedPoint _ ((evalSectionAt_ne_zero_iff P L e (t a)).mp ha)).ge
    (((Scheme.ΓSpecIso (.of K)).hom.hom.comp
        (P.appLE (L.obj.nonvanishingLocus (t a)) ⊤ hU).hom).comp
      (L.projectiveSpaceChartHom K t a)) =
      MvPolynomial.eval (fun j : Fin m ↦
        evalSectionAt P L e (t (a.succAbove j)) / evalSectionAt P L e (t a)) := by
  intro hU
  let U := L.obj.nonvanishingLocus (t a)
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun j ↦ ?_
  · simp only [RingHom.comp_apply, InvertibleSheaf.projectiveSpaceChartHom_C, MvPolynomial.eval_C]
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE K X U]
    change ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top ≫
      P.appLE U ⊤ hU ≫ (Scheme.ΓSpecIso (.of K)).hom) c = c
    rw [← Category.assoc ((X ↘ Spec (.of K)).appLE ⊤ U le_top),
      Scheme.Hom.appLE_comp_appLE P (X ↘ Spec (.of K)) ⊤ U ⊤ le_top hU]
    have hcongr (f g : Spec (.of K) ⟶ Spec (.of K)) (hfg : f = g)
        (e₁ : ⊤ ≤ f ⁻¹ᵁ ⊤) (e₂ : ⊤ ≤ g ⁻¹ᵁ ⊤) : f.appLE ⊤ ⊤ e₁ = g.appLE ⊤ ⊤ e₂ := by
      subst hfg; rfl
    have hid : (P ≫ (X ↘ Spec (.of K))).appLE ⊤ ⊤
        (hU.trans ((Opens.map P.base).map (homOfLE le_top)).le) = 𝟙 Γ(Spec (.of K), ⊤) := by
      rw [hcongr _ _ hP _ (Scheme.Hom.preimage_top (𝟙 (Spec (.of K)))).ge]
      exact (Scheme.Hom.app_eq_appLE (f := 𝟙 (Spec (.of K))) (U := ⊤)).symm.trans
        (Scheme.Hom.id_app ⊤)
    rw [hid, Category.id_comp, Iso.inv_hom_id]; rfl
  · simp only [RingHom.comp_apply, InvertibleSheaf.projectiveSpaceChartHom_X, MvPolynomial.eval_X]
    exact eval_sectionRatio_at_point L (t a) (t (a.succAbove j)) P e ha

private lemma exists_monic_aeval_sectionRatio_eq_zero {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] {m : ℕ} (L : InvertibleSheaf X)
    (t : Fin (m + 1) → Γ(L.obj, ⊤)) (ht : L.IsGeneratingSectionFamily t)
    [IsFinite (L.toProjectiveSpace K t ht)] (a : Fin (m + 1)) (s : Γ(L.obj, ⊤)) :
    let _ : Algebra (MvPolynomial (Fin m) K) Γ(X, L.obj.nonvanishingLocus (t a)) :=
      (L.projectiveSpaceChartHom K t a).toAlgebra
    ∃ Q : Polynomial (MvPolynomial (Fin m) K),
      Q.Monic ∧ Polynomial.aeval (L.sectionRatio (t a) s le_rfl) Q = 0 := by
  let g := L.toProjectiveSpace K t ht
  let V := projectiveSpaceBasicOpen K m a
  let U := L.obj.nonvanishingLocus (t a)
  have hpre : g ⁻¹ᵁ V = U := L.toProjectiveSpace_preimage_basicOpen t ht a
  have hV : IsAffineOpen V := IsAffine.of_isIso (projectiveSpaceChartIsoSpec K m a).hom
  have hU : IsAffineOpen U := hpre ▸ hV.preimage g
  have hpb : IsPullback (g.resLE V U hpre.ge) U.ι V.ι g :=
    IsOpenImmersion.isPullback (g.resLE V U hpre.ge) U.ι V.ι g
      (Scheme.Hom.resLE_comp_ι g hpre.ge).symm
      (by rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, hpre])
  have _ : IsFinite (g.resLE V U hpre.ge) := MorphismProperty.of_isPullback hpb.flip ‹IsFinite g›
  have hfin_lhs : IsFinite (g.resLE V U hpre.ge ≫ (projectiveSpaceChartIsoSpec K m a).hom) :=
    inferInstance
  rw [L.resLE_toProjectiveSpace_comp_chartIsoSpec t ht a, ← hU.isoSpec_hom] at hfin_lhs
  have hfin_comp : IsFinite (hU.isoSpec.inv ≫
      (hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K t a)))) :=
    inferInstance
  rw [hU.isoSpec.inv_hom_id_assoc] at hfin_comp
  algebraize [L.projectiveSpaceChartHom K t a]
  have _ : Module.Finite (MvPolynomial (Fin m) K) Γ(X, U) :=
    (IsFinite.SpecMap_iff _).mp hfin_comp
  have _ : Algebra.IsIntegral (MvPolynomial (Fin m) K) Γ(X, U) :=
    Algebra.IsIntegral.of_finite _ _
  exact Algebra.IsIntegral.isIntegral (L.sectionRatio (t a) s le_rfl)

/-- Purely algebraic height comparison from monic polynomial relations between homogeneous
coordinates `tv` and `sv` over a field `K` with `Height.AdmissibleAbsValues K`. -/
private lemma mulHeight_le_of_monic_relations [DecidableEq K] [Height.AdmissibleAbsValues K]
    {m n : ℕ}
    (Q : Fin (m + 1) → Fin (n + 1) → Polynomial (MvPolynomial (Fin m) K))
    (tv : Fin (m + 1) → K) (sv : Fin (n + 1) → K) (htv : tv ≠ 0) (hsv : sv ≠ 0)
    (hroot : ∀ (a : Fin (m + 1)), tv a ≠ 0 → ∀ (b : Fin (n + 1)),
      let u : Fin m → K := fun j ↦ tv (a.succAbove j) / tv a
      ((Q a b).map (MvPolynomial.eval u)).Monic ∧
        ((Q a b).map (MvPolynomial.eval u)).eval (sv b / tv a) = 0) :
    let coeffSet (a : Fin (m + 1)) (b : Fin (n + 1)) : Finset K :=
      (Finset.range (Q a b).natDegree).biUnion fun k ↦
        ((Q a b).coeff k).support.image fun e ↦ ((Q a b).coeff k).coeff e
    let S : Finset K := Finset.univ.biUnion fun a ↦ Finset.univ.biUnion fun b ↦ coeffSet a b
    let B_a (v : AbsoluteValue K ℝ) : ℝ :=
      max 1 (∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
        ∑ k ∈ Finset.range (Q a b).natDegree,
          ∑ e ∈ ((Q a b).coeff k).support, v (((Q a b).coeff k).coeff e))
    let B_na (v : AbsoluteValue K ℝ) : ℝ := ∏ c ∈ S, max (v c) 1
    Height.mulHeight sv ≤
      ((Height.AdmissibleAbsValues.archAbsVal.map B_a).prod *
        ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), B_na v.val) *
      Height.mulHeight tv := by
  intro coeffSet S B_a B_na
  have hBa_ge1 (v : AbsoluteValue K ℝ) : 1 ≤ B_a v := le_max_left _ _
  have hBna_ge1 (v : AbsoluteValue K ℝ) : 1 ≤ B_na v :=
    finset_one_le_prod S _ fun c _ ↦ le_max_right _ _
  have hex_max (v : AbsoluteValue K ℝ) :
      ∃ a : Fin (m + 1), tv a ≠ 0 ∧ (⨆ c, v (tv c)) = v (tv a) ∧
        ∀ j : Fin m, v (tv (a.succAbove j) / tv a) ≤ 1 := by
    obtain ⟨a, -, ha_max⟩ := Finset.exists_max_image Finset.univ (fun c ↦ v (tv c))
      Finset.univ_nonempty
    have hsup : (⨆ c, v (tv c)) = v (tv a) :=
      le_antisymm (ciSup_le fun c ↦ ha_max c (Finset.mem_univ c)) (Finite.le_ciSup_of_le a le_rfl)
    have hta_ne : tv a ≠ 0 := by
      obtain ⟨c, hc⟩ := Function.ne_iff.mp htv
      intro h0
      have hle : v (tv c) ≤ v (tv a) := ha_max c (Finset.mem_univ c)
      rw [h0, map_zero] at hle; linarith [v.pos hc]
    refine ⟨a, hta_ne, hsup, fun j ↦ ?_⟩
    rw [map_div₀]
    exact (div_le_one (v.pos hta_ne)).mpr (ha_max (a.succAbove j) (Finset.mem_univ _))
  have harch (v : AbsoluteValue K ℝ) : (⨆ b, v (sv b)) ≤ B_a v * ⨆ c, v (tv c) := by
    obtain ⟨a, ha_ne, hsup, hu⟩ := hex_max v
    let u : Fin m → K := fun j ↦ tv (a.succAbove j) / tv a
    let term (a' : Fin (m + 1)) (b' : Fin (n + 1)) : ℝ :=
      ∑ k ∈ Finset.range (Q a' b').natDegree,
        ∑ e ∈ ((Q a' b').coeff k).support, v (((Q a' b').coeff k).coeff e)
    have hterm_nn (a' : Fin (m + 1)) (b' : Fin (n + 1)) : 0 ≤ term a' b' :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ v.nonneg _
    rw [hsup]; refine ciSup_le fun b ↦ ?_
    obtain ⟨hm, hev⟩ := hroot a ha_ne b
    have hsum1 : ∑ k ∈ Finset.range ((Q a b).map (MvPolynomial.eval u)).natDegree,
        v (((Q a b).map (MvPolynomial.eval u)).coeff k) ≤ term a b := by
      calc ∑ k ∈ Finset.range ((Q a b).map (MvPolynomial.eval u)).natDegree,
            v (((Q a b).map (MvPolynomial.eval u)).coeff k)
          ≤ ∑ k ∈ Finset.range (Q a b).natDegree,
            v (((Q a b).map (MvPolynomial.eval u)).coeff k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono Polynomial.natDegree_map_le)
            (fun _ _ _ ↦ v.nonneg _)
        _ = ∑ k ∈ Finset.range (Q a b).natDegree, v (MvPolynomial.eval u ((Q a b).coeff k)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_map]
        _ ≤ term a b := Finset.sum_le_sum fun k _ ↦ absVal_mvEval_le v _ hu
    have hsum2 : term a b ≤ ∑ b' : Fin (n + 1), term a b' :=
      Finset.single_le_sum (f := term a) (fun b' _ ↦ hterm_nn a b') (Finset.mem_univ b)
    have hsum3 : ∑ b' : Fin (n + 1), term a b' ≤
        ∑ a' : Fin (m + 1), ∑ b' : Fin (n + 1), term a' b' :=
      Finset.single_le_sum (f := fun a' ↦ ∑ b', term a' b')
        (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hterm_nn a' b') (Finset.mem_univ a)
    have hsum_le : ∑ k ∈ Finset.range ((Q a b).map (MvPolynomial.eval u)).natDegree,
        v (((Q a b).map (MvPolynomial.eval u)).coeff k) ≤ B_a v :=
      hsum1.trans (hsum2.trans (hsum3.trans (le_max_right _ _)))
    have hdiv := absVal_le_of_monic_eval_eq_zero v hm hev (hBa_ge1 v) hsum_le
    rw [map_div₀] at hdiv; exact (div_le_iff₀ (v.pos ha_ne)).mp hdiv
  have hnonarch (v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K)) :
      (⨆ b, v.val (sv b)) ≤ B_na v.val * ⨆ c, v.val (tv c) := by
    have hv : IsNonarchimedean v.val := Height.AdmissibleAbsValues.isNonarchimedean v.val v.2
    obtain ⟨a, ha_ne, hsup, hu⟩ := hex_max v.val
    let u : Fin m → K := fun j ↦ tv (a.succAbove j) / tv a
    rw [hsup]; refine ciSup_le fun b ↦ ?_
    obtain ⟨hm, hev⟩ := hroot a ha_ne b
    have hcoeff_le : ∀ k ∈ Finset.range ((Q a b).map (MvPolynomial.eval u)).natDegree,
        v.val (((Q a b).map (MvPolynomial.eval u)).coeff k) ≤ B_na v.val := fun k hk ↦ by
      rw [Polynomial.coeff_map]
      have hk' : k ∈ Finset.range (Q a b).natDegree :=
        Finset.range_mono Polynomial.natDegree_map_le hk
      refine absVal_mvEval_le_of_isNonarchimedean v.val hv _ hu
        (zero_le_one.trans (hBna_ge1 v.val)) fun e he ↦ ?_
      have hmemS : ((Q a b).coeff k).coeff e ∈ S :=
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
          Finset.mem_biUnion.mpr ⟨k, hk', Finset.mem_image.mpr ⟨e, he, rfl⟩⟩⟩⟩
      exact (le_max_left _ 1).trans
        (finset_single_le_prod S (fun c ↦ max (v.val c) 1) (fun c _ ↦ le_max_right _ 1) hmemS)
    have hdiv :=
      absVal_le_of_monic_eval_eq_zero_of_isNonarchimedean v.val hv hm hev (hBna_ge1 v.val) hcoeff_le
    rw [map_div₀] at hdiv; exact (div_le_iff₀ (v.val.pos ha_ne)).mp hdiv
  rw [Height.mulHeight_eq hsv, Height.mulHeight_eq htv]
  have harch_prod :
      (Height.AdmissibleAbsValues.archAbsVal.map fun v ↦ ⨆ b, v (sv b)).prod ≤
      (Height.AdmissibleAbsValues.archAbsVal.map B_a).prod *
        (Height.AdmissibleAbsValues.archAbsVal.map fun v ↦ ⨆ c, v (tv c)).prod := by
    rw [← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ ↦ harch v
  have hna_supp_s := hasFiniteMulSupport_iSup_nonarch hsv
  have hna_supp_t := hasFiniteMulSupport_iSup_nonarch htv
  have hna_supp_B := hasFiniteMulSupport_finset_prod_max S
  have hna_prod :
      (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ b, v.val (sv b)) ≤
      (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), B_na v.val) *
        (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ c, v.val (tv c)) := by
    rw [← finprod_mul_distrib hna_supp_B hna_supp_t]
    exact finprod_le_finprod₀ hna_supp_s (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (hasFiniteMulSupport_mul hna_supp_B hna_supp_t) hnonarch
  calc (Height.AdmissibleAbsValues.archAbsVal.map fun v ↦ ⨆ b, v (sv b)).prod *
          ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ b, v.val (sv b)
      ≤ ((Height.AdmissibleAbsValues.archAbsVal.map B_a).prod *
          (Height.AdmissibleAbsValues.archAbsVal.map fun v ↦ ⨆ c, v (tv c)).prod) *
        ((∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), B_na v.val) *
          ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ c, v.val (tv c)) :=
        mul_le_mul harch_prod hna_prod
          (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
          (mul_nonneg (Multiset.prod_map_nonneg fun v _ ↦ zero_le_one.trans (hBa_ge1 v))
            (Multiset.prod_map_nonneg fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _))
    _ = ((Height.AdmissibleAbsValues.archAbsVal.map B_a).prod *
          ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), B_na v.val) *
        ((Height.AdmissibleAbsValues.archAbsVal.map fun v ↦ ⨆ c, v (tv c)).prod *
          ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ c, v.val (tv c)) := by
        ring

/-- **Finite-morphism height comparison lemma.** If `(L, t)` induces a finite morphism
`X ⟶ ℙᵐ_K` over `Spec K` and `s` is any generating `(n + 1)`-family of global sections of `L`,
then `logHeight (s(P)) ≤ logHeight (t(P)) + C` for a constant `C` independent of `P`. -/
private theorem exists_logHeight_le_of_isFinite_toProjectiveSpace
    [Height.AdmissibleAbsValues K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    {m n : ℕ} (L : InvertibleSheaf X)
    (t : Fin (m + 1) → Γ(L.obj, ⊤)) (ht : L.IsGeneratingSectionFamily t)
    [IsFinite (L.toProjectiveSpace K t ht)]
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) :
    ∃ C : ℝ, ∀ (P : Spec (.of K) ⟶ X), P ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) →
      (sectionProjPoint L s hs P).logHeight ≤ (sectionProjPoint L t ht P).logHeight + C := by
  classical
  choose Q hQ_monic hQ_eval using fun (a : Fin (m + 1)) (b : Fin (n + 1)) ↦
    exists_monic_aeval_sectionRatio_eq_zero (K := K) L t ht a (s b)
  let coeffSet (a : Fin (m + 1)) (b : Fin (n + 1)) : Finset K :=
    (Finset.range (Q a b).natDegree).biUnion fun k ↦
      ((Q a b).coeff k).support.image fun e ↦ ((Q a b).coeff k).coeff e
  let S : Finset K := Finset.univ.biUnion fun a ↦ Finset.univ.biUnion fun b ↦ coeffSet a b
  let B_a (v : AbsoluteValue K ℝ) : ℝ :=
    max 1 (∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
      ∑ k ∈ Finset.range (Q a b).natDegree,
        ∑ e ∈ ((Q a b).coeff k).support, v (((Q a b).coeff k).coeff e))
  let B_na (v : AbsoluteValue K ℝ) : ℝ := ∏ c ∈ S, max (v c) 1
  let C_mul : ℝ :=
    (Height.AdmissibleAbsValues.archAbsVal.map B_a).prod *
      ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), B_na v.val
  have hC_pos : 0 < C_mul := zero_lt_one.trans_le <| one_le_mul_of_one_le_of_one_le
    (multiset_one_le_prod_map _ B_a fun v _ ↦ le_max_left _ _)
    (one_le_finprod fun v ↦ finset_one_le_prod S _ fun c _ ↦ le_max_right _ _)
  refine ⟨Real.log C_mul, fun P hP ↦ ?_⟩
  let e := specTrivIso P L
  let tv : Fin (m + 1) → K := fun a ↦ evalSectionAt P L e (t a)
  let sv : Fin (n + 1) → K := fun b ↦ evalSectionAt P L e (s b)
  have htv : tv ≠ 0 := evalSectionAt_tuple_ne_zero P L e ht
  have hsv : sv ≠ 0 := evalSectionAt_tuple_ne_zero P L e hs
  have hroot (a : Fin (m + 1)) (ha : tv a ≠ 0) (b : Fin (n + 1)) :
      let u : Fin m → K := fun j ↦ tv (a.succAbove j) / tv a
      ((Q a b).map (MvPolynomial.eval u)).Monic ∧
        ((Q a b).map (MvPolynomial.eval u)).eval (sv b / tv a) = 0 := by
    intro u
    refine ⟨(hQ_monic a b).map _, ?_⟩
    have hU : ⊤ ≤ P ⁻¹ᵁ L.obj.nonvanishingLocus (t a) :=
      (open_eq_top_of_mem_closedPoint _ ((evalSectionAt_ne_zero_iff P L e (t a)).mp ha)).ge
    let evP : Γ(X, L.obj.nonvanishingLocus (t a)) →+* K :=
      ((Scheme.ΓSpecIso (.of K)).hom).hom.comp (P.appLE (L.obj.nonvanishingLocus (t a)) ⊤ hU).hom
    have hcomp : evP.comp (L.projectiveSpaceChartHom K t a) = MvPolynomial.eval u :=
      eval_comp_projectiveSpaceChartHom L t a P hP e ha
    have hratio : evP (L.sectionRatio (t a) (s b) le_rfl) = sv b / tv a :=
      eval_sectionRatio_at_point L (t a) (s b) P e ha
    have haev := congrArg evP (hQ_eval a b)
    rw [map_zero] at haev
    have hhom : evP (let _ := (L.projectiveSpaceChartHom K t a).toAlgebra
        Polynomial.aeval (L.sectionRatio (t a) (s b) le_rfl) (Q a b)) =
        ((Q a b).map (evP.comp (L.projectiveSpaceChartHom K t a))).eval
          (evP (L.sectionRatio (t a) (s b) le_rfl)) := by
      let _ := (L.projectiveSpaceChartHom K t a).toAlgebra
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      exact (Polynomial.eval_map _ _).symm
    rw [hhom, hcomp, hratio] at haev; exact haev
  have hmul : Height.mulHeight sv ≤ C_mul * Height.mulHeight tv :=
    mulHeight_le_of_monic_relations Q tv sv htv hsv hroot
  rw [sectionProjPoint, sectionProjPoint, Projectivization.logHeight_mk,
    Projectivization.logHeight_mk, Height.logHeight_eq_log_mulHeight,
    Height.logHeight_eq_log_mulHeight]
  calc Real.log (Height.mulHeight sv)
      ≤ Real.log (C_mul * Height.mulHeight tv) := Real.log_le_log (Height.mulHeight_pos sv) hmul
    _ = Real.log (Height.mulHeight tv) + Real.log C_mul := by
        rw [Real.log_mul hC_pos.ne' (Height.mulHeight_ne_zero tv), add_comm]

end HeightComparison

/-! ### Section 4: Translations and the Theorem of the Square -/

section TheoremOfTheSquare

open scoped CategoryTheory.MonObj

variable {K : Type u} [Field K]

private def constOver {A : AbelianVariety K} (g : RationalPoints A) : A.toOver ⟶ A.toOver :=
  CartesianMonoidalCategory.toUnit A.toOver ≫ PointGroup.toPoint g

private def transOver {A : AbelianVariety K} (g : RationalPoints A) : A.toOver ⟶ A.toOver :=
  𝟙 A.toOver * constOver g

private def transHom {A : AbelianVariety K} (g : RationalPoints A) : A.toScheme ⟶ A.toScheme :=
  (transOver g).left

private lemma constOver_mul {A : AbelianVariety K} (g₁ g₂ : RationalPoints A) :
    constOver g₁ * constOver g₂ = constOver (g₁ + g₂) := by
  dsimp only [constOver]; rw [← MonObj.comp_mul, PointGroup.toPoint_add]

private lemma constOver_zero (A : AbelianVariety K) :
    constOver (0 : RationalPoints A) = 1 := by
  dsimp only [constOver]; rw [PointGroup.toPoint_zero]; rfl

private lemma toPoint_left_comp_transHom {A : AbelianVariety K} (x g : RationalPoints A) :
    (PointGroup.toPoint x).left ≫ transHom g = (PointGroup.toPoint (x + g)).left := by
  have h : PointGroup.toPoint x ≫ transOver g = PointGroup.toPoint (x + g) := by
    dsimp only [transOver, constOver]
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
      CartesianMonoidalCategory.toUnit_unique (PointGroup.toPoint x ≫ toUnit A.toOver) (𝟙 _),
      Category.id_comp, PointGroup.toPoint_add]
  exact congrArg Over.Hom.left h

private lemma pullback_constOver_left {A : AbelianVariety K} (g : RationalPoints A)
    (M : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (constOver g).left M = 1 := by
  change LineBundleClass.pullback ((toUnit A.toOver).left ≫ (PointGroup.toPoint g).left) M = 1
  rw [← LineBundleClass.pullback_comp]
  have _ : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of K)))).left) :=
    LineBundleClass.subsingleton_spec_of_isLocalRing K
  have hspec : LineBundleClass.pullback (PointGroup.toPoint g).left M = 1 := Subsingleton.elim _ _
  rw [hspec, LineBundleClass.pullback_one]

/-- **Theorem of the Square from `SatisfiesCubeIdentity`.** For `g ∈ A(K)` and `M ∈ Pic(A)`
satisfying the Theorem of the Cube, `T_g^* M * T_{-g}^* M = M ^ 2`. -/
private theorem pullback_transHom_mul_neg {A : AbelianVariety K}
    {M : LineBundleClass A.toScheme} (hcube : SatisfiesCubeIdentity A M) (g : RationalPoints A) :
    LineBundleClass.pullback (transHom g) M * LineBundleClass.pullback (transHom (-g)) M =
      M ^ 2 := by
  let p12 : A.toOver ⟶ (A.prod A).toOver :=
    CartesianMonoidalCategory.lift (𝟙 A.toOver) (constOver g) ≫ eqToHom (prod_toOver A A).symm
  let ψ : A.toOver ⟶ ((A.prod A).prod A).toOver :=
    CartesianMonoidalCategory.lift p12 (constOver (-g)) ≫
      eqToHom (prod_toOver (A.prod A) A).symm
  have hψ1 : ψ ≫ Hom.toOverHom (cubeProj₁ A) = 𝟙 A.toOver := by
    rw [cubeProj₁_def, Hom.toOverHom_comp, prod.toOverHom_fst, prod.toOverHom_fst]
    dsimp only [ψ, p12]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      lift_fst_assoc, lift_fst]
  have hψ2 : ψ ≫ Hom.toOverHom (cubeProj₂ A) = constOver g := by
    rw [cubeProj₂_def, Hom.toOverHom_comp, prod.toOverHom_fst, prod.toOverHom_snd]
    dsimp only [ψ, p12]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      lift_fst_assoc, lift_snd]
  have hψ3 : ψ ≫ Hom.toOverHom (cubeProj₃ A) = constOver (-g) := by
    rw [cubeProj₃_def, prod.toOverHom_snd]
    dsimp only [ψ]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, lift_snd]
  have h12 : ψ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₂ A) = transOver g := by
    rw [Hom.toOverHom_mul, MonObj.comp_mul, hψ1, hψ2]; rfl
  have h13 : ψ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₃ A) = transOver (-g) := by
    rw [Hom.toOverHom_mul, MonObj.comp_mul, hψ1, hψ3]; rfl
  have h23 : ψ ≫ Hom.toOverHom (cubeProj₂ A * cubeProj₃ A) = constOver (0 : RationalPoints A) := by
    rw [Hom.toOverHom_mul, MonObj.comp_mul, hψ2, hψ3, constOver_mul, add_neg_cancel]
  have h123 : ψ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A) = 𝟙 A.toOver := by
    rw [Hom.toOverHom_mul, Hom.toOverHom_mul, MonObj.comp_mul, MonObj.comp_mul, hψ1, hψ2, hψ3,
      _root_.mul_assoc, constOver_mul, add_neg_cancel, constOver_zero, _root_.mul_one]
  have hdef : LineBundleClass.pullback ψ.left (cubeDefect A M) = 1 := by
    rw [satisfiesCubeIdentity_iff.mp hcube, LineBundleClass.pullback_one]
  rw [cubeDefect_def] at hdef
  simp only [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_comp] at hdef
  have hleft {f : (A.prod A).prod A ⟶ A} {k : A.toOver ⟶ A.toOver}
      (hk : ψ ≫ Hom.toOverHom f = k) :
      ψ.left ≫ Hom.toSchemeHom f = k.left := congrArg Over.Hom.left hk
  rw [hleft h123, hleft h12, hleft h13, hleft h23, hleft hψ1, hleft hψ2, hleft hψ3,
    Over.id_left, LineBundleClass.pullback_id, pullback_constOver_left, pullback_constOver_left,
    pullback_constOver_left, inv_one, _root_.mul_one, _root_.mul_one, _root_.mul_one] at hdef
  set X := LineBundleClass.pullback (transHom g) M
  set Y := LineBundleClass.pullback (transHom (-g)) M
  change M * X⁻¹ * Y⁻¹ * M = 1 at hdef
  calc X * Y = X * Y * 1 := (_root_.mul_one _).symm
    _ = X * Y * (M * X⁻¹ * Y⁻¹ * M) := by rw [hdef]
    _ = M * (X * X⁻¹) * (Y * Y⁻¹) * M := by ac_rfl
    _ = M ^ 2 := by rw [mul_inv_cancel, mul_inv_cancel, _root_.mul_one, _root_.mul_one, sq]

end TheoremOfTheSquare

/-! ### Section 5: Height descent for abelian varieties over number fields -/

section HeightDescent

variable {K : Type u} [Field K]

private lemma exists_closedImmersion_projectiveSpace_of_isVeryAmpleOver (A : AbelianVariety K)
    {M : LineBundleClass A.toScheme} (hM : M.IsVeryAmpleOver K) :
    ∃ (n : ℕ) (i : A.toScheme ⟶ projectiveSpace K n),
      IsClosedImmersion i ∧ i.IsOver (Spec (.of K)) ∧
        M = LineBundleClass.pullback i (LineBundleClass.mk (projectiveSpaceTwistingOne K n)) := by
  have _ : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  obtain ⟨N, f, hfC, hfO, rfl⟩ :=
    (LineBundleClass.isVeryAmpleOver_iff_exists_fin_isClosedImmersion K).mp hM
  cases N with
  | zero =>
    exfalso
    have htop := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin 0 → K) id (by simp)
    simp only [id_eq] at htop
    have hbot : (⨆ m : Fin 0 → K,
        Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 0 → K))
          (SymmetricAlgebra.ι K (Fin 0 → K) m)) = ⊥ :=
      eq_bot_iff.mpr <| iSup_le fun m ↦ by
        rw [Subsingleton.elim m 0, map_zero, Proj.basicOpen_zero]
    have hx : f A.zeroPoint ∈ (⊤ : (Proj
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 0 → K))).Opens) := Opens.mem_top _
    rw [← htop, hbot] at hx; exact hx
  | succ n =>
    let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1)))
    refine ⟨n, f ≫ e.hom, inferInstance, inferInstance, ?_⟩
    rw [projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp, Category.assoc, e.hom_inv_id, Category.comp_id]; rfl

private lemma isFinite_toProjectiveSpace_tmulSelf {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] {n : ℕ} (L : InvertibleSheaf X)
    (t : Fin (n + 1) → Γ(L.obj, ⊤)) (ht : L.IsGeneratingSectionFamily t)
    [IsClosedImmersion (L.toProjectiveSpace K t ht)] :
    IsFinite ((L.tensorProduct L).toProjectiveSpace K (tmulFinSections L L t t)
      (isGeneratingSectionFamily_tmulFinSections ht ht)) := by
  let m := (n + 1) * (n + 1) - 1
  let t2 := tmulFinSections L L t t
  let ht2 := isGeneratingSectionFamily_tmulFinSections ht ht
  let g2 := (L.tensorProduct L).toProjectiveSpace K t2 ht2
  have hproper : IsProper g2 := by
    have _ : IsProper (g2 ≫ (projectiveSpace K m ↘ Spec (.of K))) := by
      rw [(L.tensorProduct L).toProjectiveSpace_over t2 ht2]; exact inferInstance
    exact IsProper.of_comp g2 (projectiveSpace K m ↘ Spec (.of K))
  have haff : IsAffineHom g2 := by
    refine isAffineHom_of_forall_exists_isAffineOpen g2 fun y ↦ ?_
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp ((iSup_projectiveSpaceBasicOpen K m).symm ▸ Opens.mem_top y)
    refine ⟨projectiveSpaceBasicOpen K m k, hk,
      IsAffine.of_isIso (projectiveSpaceChartIsoSpec K m k).hom, ?_⟩
    rw [(L.tensorProduct L).toProjectiveSpace_preimage_basicOpen t2 ht2 k]
    dsimp only [t2, tmulFinSections]
    rw [InvertibleSheaf.nonvanishingLocus_tmulSection]
    let a := (finProdIndexEquiv n n k).1
    let b := (finProdIndexEquiv n n k).2
    have hVa : IsAffineOpen (projectiveSpaceBasicOpen K n a) :=
      IsAffine.of_isIso (projectiveSpaceChartIsoSpec K n a).hom
    have hUa : IsAffineOpen (L.obj.nonvanishingLocus (t a)) := by
      rw [← L.toProjectiveSpace_preimage_basicOpen (R := K) t ht a]
      exact hVa.preimage (L.toProjectiveSpace K t ht)
    rw [← L.basicOpen_sectionRatio (t a) (t b) le_rfl]
    exact hUa.basicOpen _
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hproper, haff⟩

/-- Height comparison for two generating section families on isomorphic invertible sheaves,
where the target sheaf's family induces a finite morphism into projective space. -/
private lemma exists_logHeight_le_of_mk_eq [Height.AdmissibleAbsValues K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] {m n : ℕ} {L₁ L₂ : InvertibleSheaf X}
    (hmk : LineBundleClass.mk L₁ = LineBundleClass.mk L₂)
    (t : Fin (m + 1) → Γ(L₂.obj, ⊤)) (ht : L₂.IsGeneratingSectionFamily t)
    [IsFinite (L₂.toProjectiveSpace K t ht)]
    (s : Fin (n + 1) → Γ(L₁.obj, ⊤)) (hs : L₁.IsGeneratingSectionFamily s) :
    ∃ C : ℝ, ∀ (P : Spec (.of K) ⟶ X), P ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) →
      (sectionProjPoint L₁ s hs P).logHeight ≤ (sectionProjPoint L₂ t ht P).logHeight + C := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let φ : L₁ ≅ L₂ := ObjectProperty.isoMk (SheafOfModules.isInvertible X) e
  let s' : Fin (n + 1) → Γ(L₂.obj, ⊤) := fun k ↦ e.hom.app ⊤ (s k)
  have hs' : L₂.IsGeneratingSectionFamily s' := by
    rw [InvertibleSheaf.isGeneratingSectionFamily_iff_forall] at hs ⊢
    intro x; obtain ⟨k, hk⟩ := hs x
    exact ⟨k, by dsimp only [s']; rwa [Scheme.Modules.nonvanishingLocus_hom_app e]⟩
  obtain ⟨C, hC⟩ := exists_logHeight_le_of_isFinite_toProjectiveSpace (K := K) L₂ t ht s' hs'
  exact ⟨C, fun P hP ↦ by rw [sectionProjPoint_iso φ hs hs' (fun _ ↦ rfl) P]; exact hC P hP⟩

end HeightDescent

/-- **Mordell–Weil height descent.** Over a number field `K`, if an abelian variety `A` admits a
very ample, symmetric line-bundle class `M ∈ Pic(A)` satisfying the Theorem of the Cube, and the
weak Mordell–Weil quotient `A(K) / [2]_A(A(K))` is finite, then `A(K)` is finitely generated. -/
theorem addGroup_fg_of_veryAmple_symmetric_cube_weak
    {K : Type u} [Field K] [NumberField K] (A : AbelianVariety K)
    {M : LineBundleClass A.toScheme} (hM_va : M.IsVeryAmpleOver K)
    (hM_sym : IsSymmetricLineBundle A M) (hM_cube : SatisfiesCubeIdentity A M)
    (hweak : Finite (RationalPoints A ⧸ (RationalPoints.map (mulBy A 2)).range)) :
    AddGroup.FG (RationalPoints A) := by
  classical
  have _ : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have _ : CompactSpace A.toScheme := (quasiCompact_iff_compactSpace A.toOver.hom).mp inferInstance
  -- Step 1: Realize `M` by a closed immersion `i : A ⟶ ℙⁿ_K` and generating sections `(L, t)`.
  obtain ⟨n, i, hiC, hiO, rfl⟩ := exists_closedImmersion_projectiveSpace_of_isVeryAmpleOver A hM_va
  let S := (projectiveSpaceUniversalFamily K n).pullback i
  let L : InvertibleSheaf A.toScheme := S.lineBundle
  let t : Fin (n + 1) → Γ(L.obj, ⊤) := S.sections
  have ht : L.IsGeneratingSectionFamily t := S.isGeneratingSectionFamily
  have htoP : L.toProjectiveSpace K t ht = i :=
    InvertibleSheaf.toProjectiveSpace_pullback_universalFamily i
  have _ : IsClosedImmersion (L.toProjectiveSpace K t ht) := htoP.symm ▸ hiC
  have hmkL : LineBundleClass.mk L =
      LineBundleClass.pullback i (LineBundleClass.mk (projectiveSpaceTwistingOne K n)) := by
    rw [LineBundleClass.pullback_mk]; rfl
  -- Step 2: Define the projective height `h : A(K) → ℝ` and verify the Northcott property.
  let pt : RationalPoints A → (Spec (.of K) ⟶ A.toScheme) := fun x ↦ (PointGroup.toPoint x).left
  have hpt_over (x : RationalPoints A) : pt x ≫ A.toOver.hom = 𝟙 (Spec (.of K)) :=
    (PointGroup.toPoint x).w
  let Φ : RationalPoints A → ℙ K (Fin (n + 1) → K) := fun x ↦ sectionProjPoint L t ht (pt x)
  let h : RationalPoints A → ℝ := fun x ↦ (Φ x).logHeight
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    have hcomp : pt x ≫ i = pt y ≫ i := by
      rw [← htoP]
      exact toProjectiveSpace_comp_eq_of_sectionProjPoint_eq L t ht (hpt_over x) (hpt_over y) hxy
    exact PointGroup.ext (Over.OverMorphism.ext ((cancel_mono i).mp hcomp))
  have _ : Northcott h :=
    { finite_le := fun B ↦
        (Northcott.finite_le (h := Projectivization.logHeight (K := K) (ι := Fin (n + 1)))
          B).preimage hΦ_inj.injOn }
  -- Step 3: Build `(L₂, t₂)` for `M ^ 2` (finite morphism) and `(L₄, t₄)` for `M ^ 4`.
  let L2 : InvertibleSheaf A.toScheme := L.tensorProduct L
  let t2 := tmulFinSections L L t t
  have ht2 : L2.IsGeneratingSectionFamily t2 := isGeneratingSectionFamily_tmulFinSections ht ht
  have _ : IsFinite (L2.toProjectiveSpace K t2 ht2) := isFinite_toProjectiveSpace_tmulSelf L t ht
  have hh2 (x : RationalPoints A) : (sectionProjPoint L2 t2 ht2 (pt x)).logHeight = 2 * h x := by
    rw [logHeight_tmulFinSections L L t t ht ht (pt x)]; dsimp only [h, Φ]; ring
  let L4 : InvertibleSheaf A.toScheme := L2.tensorProduct L2
  let t4 := tmulFinSections L2 L2 t2 t2
  have ht4 : L4.IsGeneratingSectionFamily t4 := isGeneratingSectionFamily_tmulFinSections ht2 ht2
  have hh4 (x : RationalPoints A) : (sectionProjPoint L4 t4 ht4 (pt x)).logHeight = 4 * h x := by
    rw [logHeight_tmulFinSections L2 L2 t2 t2 ht2 ht2 (pt x), hh2 x]; ring
  -- Step 4: Doubling inequality `4 * h x - c₀ ≤ h (2 • x)`.
  let mul2 : A.toScheme ⟶ A.toScheme := Hom.toSchemeHom (mulBy A 2)
  have _ : IsFinite mul2 :=
    (isIsogeny_mulBy_of_isAmple_of_satisfiesCubeIdentity hM_va.isAmple hM_cube
      (by decide : (2 : ℤ) ≠ 0)).isFinite
  let Lmul2 : InvertibleSheaf A.toScheme := (InvertibleSheaf.pullback mul2).obj L
  let tmul2 : Fin (n + 1) → Γ(Lmul2.obj, ⊤) :=
    fun k ↦ InvertibleSheaf.pullbackGlobalSection mul2 L (t k)
  have htmul2 : Lmul2.IsGeneratingSectionFamily tmul2 := ht.pullback mul2
  have htoP_mul2 : Lmul2.toProjectiveSpace K tmul2 htmul2 = mul2 ≫ i := by
    have hcomp_rel : GeneratingSectionFamily.Rel
        ((projectiveSpaceUniversalFamily K n).pullback (mul2 ≫ i))
        (GeneratingSectionFamily.ofIsGenerating K tmul2 htmul2) := by
      refine ⟨((InvertibleSheaf.pullbackComp mul2 i).app (projectiveSpaceTwistingOne K n)).symm,
        fun k ↦ ?_⟩
      change (((InvertibleSheaf.pullbackComp mul2 i).inv.app
          (projectiveSpaceTwistingOne K n)).hom.app ⊤)
        ((mul2 ≫ i).pullbackSectionsLE (projectiveSpaceTwistingOne K n).obj ⊤ ⊤
          (mul2 ≫ i).preimage_top.ge (projectiveSpaceCoordSection K n k)) = tmul2 k
      rw [InvertibleSheaf.pullbackComp_inv_app_hom]
      exact eqToHom_comp_app_top_eq _ _ _ HEq.rfl HEq.rfl
        (i.pullbackSectionsLE_comp (projectiveSpaceTwistingOne K n).obj ⊤ mul2 ⊤
          i.preimage_top.ge mul2.preimage_top.ge (projectiveSpaceCoordSection K n k))
    obtain ⟨φ, hφ⟩ := hcomp_rel
    rw [← InvertibleSheaf.toProjectiveSpace_eq_of_iso _ htmul2 φ hφ]
    exact InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (mul2 ≫ i)
  have _ : IsFinite (Lmul2.toProjectiveSpace K tmul2 htmul2) := by rw [htoP_mul2]; infer_instance
  have hmk_eq4 : LineBundleClass.mk L4 = LineBundleClass.mk Lmul2 := by
    have hquad := hM_cube.pullback_mulBy_of_isSymmetricLineBundle hM_sym 2
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct, hmkL,
      ← LineBundleClass.pullback_mk, hmkL]
    change (LineBundleClass.pullback i (LineBundleClass.mk (projectiveSpaceTwistingOne K n)) *
        LineBundleClass.pullback i (LineBundleClass.mk (projectiveSpaceTwistingOne K n))) *
      (LineBundleClass.pullback i (LineBundleClass.mk (projectiveSpaceTwistingOne K n)) *
        LineBundleClass.pullback i (LineBundleClass.mk (projectiveSpaceTwistingOne K n))) = _
    rw [hquad, show (2 : ℤ) ^ 2 = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
  obtain ⟨c0, hc0⟩ := exists_logHeight_le_of_mk_eq (K := K) hmk_eq4 tmul2 htmul2 t4 ht4
  have H3 : ∀ x : RationalPoints A, 4 * h x - c0 ≤ h (2 • x) := fun x ↦ by
    have hle := hc0 (pt x) (hpt_over x)
    have hpt2 : pt x ≫ mul2 = pt (2 • x) := by
      have hm := RationalPoints.toPoint_map (mulBy A 2) x
      rw [RationalPoints.map_mulBy] at hm
      have h2x : ((2 : ℤ) • AddMonoidHom.id (RationalPoints A)) x = 2 • x := by
        simp [two_zsmul, two_nsmul]
      rw [h2x] at hm; exact (congrArg Over.Hom.left hm).symm
    rw [hh4 x, sectionProjPoint_pullback mul2 L t ht (pt x), hpt2] at hle
    linarith
  -- Step 5: Translation inequality `∀ g, ∃ c, ∀ x, h x ≤ 2 * h (g + x) + c`.
  have htrans_ex : ∀ g : RationalPoints A, ∃ c : ℝ,
      ∀ x : RationalPoints A, h x ≤ 2 * h (g + x) + c := fun g ↦ by
    let Lg : InvertibleSheaf A.toScheme := (InvertibleSheaf.pullback (transHom g)).obj L
    let Lng : InvertibleSheaf A.toScheme := (InvertibleSheaf.pullback (transHom (-g))).obj L
    let tg : Fin (n + 1) → Γ(Lg.obj, ⊤) :=
      fun k ↦ InvertibleSheaf.pullbackGlobalSection (transHom g) L (t k)
    let tng : Fin (n + 1) → Γ(Lng.obj, ⊤) :=
      fun k ↦ InvertibleSheaf.pullbackGlobalSection (transHom (-g)) L (t k)
    have htg : Lg.IsGeneratingSectionFamily tg := ht.pullback (transHom g)
    have htng : Lng.IsGeneratingSectionFamily tng := ht.pullback (transHom (-g))
    let Ltr : InvertibleSheaf A.toScheme := Lng.tensorProduct Lg
    let ttr := tmulFinSections Lng Lg tng tg
    have httr : Ltr.IsGeneratingSectionFamily ttr :=
      isGeneratingSectionFamily_tmulFinSections htng htg
    have hmk_tr : LineBundleClass.mk Ltr = LineBundleClass.mk L2 := by
      rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
        ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, hmkL, mul_comm,
        pullback_transHom_mul_neg hM_cube g, sq]
    obtain ⟨cg, hcg⟩ := exists_logHeight_le_of_mk_eq (K := K) hmk_tr t2 ht2 ttr httr
    refine ⟨cg, fun x ↦ ?_⟩
    have hle := hcg (pt (g + x)) (hpt_over (g + x))
    rw [logHeight_tmulFinSections Lng Lg tng tg htng htg (pt (g + x)),
      sectionProjPoint_pullback (transHom (-g)) L t ht (pt (g + x)),
      sectionProjPoint_pullback (transHom g) L t ht (pt (g + x)),
      toPoint_left_comp_transHom (g + x) (-g), toPoint_left_comp_transHom (g + x) g,
      show g + x + -g = x by abel, hh2 (g + x)] at hle
    have hnonneg : 0 ≤ h (g + x + g) := Projectivization.logHeight_nonneg _
    linarith
  choose c H2 using htrans_ex
  -- Step 6: Apply `AddCommGroup.fg_of_descent` with `n = 2`, `a = 2`, `b = 4`.
  have hrange : (nsmulAddMonoidHom (α := RationalPoints A) 2).range =
      (RationalPoints.map (mulBy A 2)).range := by
    ext x
    simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, RationalPoints.map_mulBy]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩ <;> simpa [two_zsmul, two_nsmul] using hy
  have H1 : (nsmulAddMonoidHom (α := RationalPoints A) 2).range.FiniteIndex := by
    rw [hrange]; exact AddSubgroup.finiteIndex_of_finite_quotient
  exact AddCommGroup.fg_of_descent (n := 2) (h := h) (a := 2) (b := 4) (c₀ := c0) (c := c)
    (by norm_num) (by norm_num) H1 H2 H3

end

end TauCeti.AlgebraicGeometry.AbelianVariety
