module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.HigherInductive

/-!
# Set-Theoretic Natural Model, Standard Connectives, and Function Extensionality

This module constructs the set-theoretic natural model `setNaturalModel` over `C = Type (v + 1)`
(Hofmann 1997, §§3.1 & 3.3; cf. Dybjer 1996, §2.1, p. 121), bridges `setNaturalModel` to
`typesCwF.{v + 1}.toNaturalModel`, provides `module`-observable fiberwise type, term, context, and
function combinators (`setTyFn`, `mkSetTy`, `setTmFn`, `mkSetTm`, `setMkExt`, `setExtBase`,
`setExtVal`, `setArrFn`, `mkSetArr`), and equips `setNaturalModel` with dependent products (`Π`),
strong dependent sums (`Σ`), propositional identity types (`Id`, with UIP, equality reflection,
internal `isPropTy`/`isSetTy`/`isContrMapTy`/`isEmbTy` witnesses, and `HasFunExt`), and all five
base connectives (`𝟎`, `𝟏`, `𝟐`, `+`, `ℕ`) with non-degeneracy witnesses for `𝟎`, `𝟐`, `+`, and `ℕ`.

Quotient pushouts, universe lifts, non-univalence of `setCumulativeLift`, and the non-degenerate
univalent propositional universe `propCumulativeLift` are in `SetModelUniverse.lean`; the
non-degenerate strictly closed small universe `closedSmallCumulativeLift` is in
`SetModelClosure.lean`.

## Main definitions

* `PaperLib.CategoryTheory.NaturalModel.setTyObj`, `setTmObj`, `setTp`, `setNaturalModel`:
  the set-theoretic natural model over `C = Type (v + 1)`.
* `PaperLib.CategoryTheory.NaturalModel.setNaturalModelTyObjIso`, `setNaturalModelTmObjIso`:
  natural isomorphisms comparing `setNaturalModel` with `typesCwF.{v + 1}.toNaturalModel`.
* `PaperLib.CategoryTheory.NaturalModel.setTyFn`, `mkSetTy`, `setMkExt`, `setExtBase`, `setExtVal`,
  `setTmFn`, `mkSetTm`, `setTmEquiv`, `setArrFn`, `mkSetArr`: fiberwise family, context-extension,
  section, and function encodings.
* `PaperLib.CategoryTheory.NaturalModel.setPiStructure`, `setSigmaStructure`, `setIdFormation`,
  `setIdStructure`, `setEmptyStructure`, `setUnitStructure`, `setBoolStructure`,
  `setCoprodStructure`, `setNatStructure`: standard Martin-Löf connectives on `setNaturalModel`.

## Main results

* `PaperLib.CategoryTheory.NaturalModel.setTyObj_eq_typesTy`,
  `setNaturalModel_toNaturalModel_tp_comm`: comparison with `typesCwF.{v + 1}.toNaturalModel`.
* `PaperLib.CategoryTheory.NaturalModel.setNaturalModel_tyObj`, `setNaturalModel_tmObj`,
  `setNaturalModel_tp`, `setNaturalModel_ext`, `setNaturalModel_proj`, `setTyFn_mkSetTy`,
  `wkTy_mkSetTy`, `setTmFn_mkSetTm`, `setTyFn_pi`, `setTyFn_sigma`, `setTyFn_idTy`,
  `setTyFn_emptyTy`, `setTyFn_unitTy`, `setTyFn_boolTy`, `setTyFn_coprod`, `setTyFn_natTy`:
  `@[simp]` characterization lemmas for `module` importers.
* `PaperLib.CategoryTheory.NaturalModel.setId_subsingleton`, `setId_eq_of_tm`, `setId_isSetTy`,
  `setUnit_isPropTy`, `setIdFunc_isContrMapTy`, `setIdFunc_isEmbTy`, `hasFunExt_setNaturalModel`:
  UIP, equality reflection, internal h-level/contractible-map/embedding witnesses, and function
  extensionality on `setNaturalModel`.
* `PaperLib.CategoryTheory.NaturalModel.isEmpty_setEmptyStructure_tm`,
  `setBoolStructure_btrue_ne_bfalse`, `setCoprodStructure_inl_ne_inr`,
  `setNatStructure_zero_ne_succ_zero`: non-degeneracy witnesses for `𝟎`, `𝟐`, `+`, and `ℕ`.

## Implementation notes

* **Universe levels and `cast`/`HEq` encoding**: `setNaturalModel.{v}` has type
  `NaturalModel.{v + 2, v + 1, v + 2} (Type (v + 1))`: contexts and type fibers live in
  `Type (v + 1)` while the presheaves `setTyObj`/`setTmObj` live in `Type (v + 2)`, leaving
  universe room for `Type v`-small sub-universes in `SetModelUniverse.lean` and
  `SetModelClosure.lean`. Because `setTyFn` and `setTmFn` work across propositional equalities of
  dependent families, fiberwise coherence proofs transport along `cast` and `HEq`.
* **Relation to `typesCwF.toNaturalModel`**: `setTyObj.{v} = typesTy.{v + 1}` holds by `rfl`, and
  `setNaturalModelTyObjIso`/`setNaturalModelTmObjIso` (with `@[simp]` component lemmas) compare the
  type and term presheaves of `setNaturalModel` with `typesCwF.{v + 1}.toNaturalModel` over `tp`.
  `setNaturalModel` omits the outer `ULift` introduced by `CategoryWithFamilies.toNaturalModel`.
* **Module-importer observability**: Rather than requiring callers to unfold `setNaturalModel`,
  `mkSetTy`, `setTyFn`, `mkSetTm`, `setTmFn`, or the connective structures, this module exports
  explicit `@[simp]` fiber lemmas (`setTyFn_mkSetTy`, `wkTy_mkSetTy`, `setTmFn_mkSetTm`,
  `setNaturalModel_*`, and `setTyFn_*` for all eight connectives) and plain evaluation lemmas
  (`setTmFn_*`) for projections and constructors.
* **Set-level identity types**: `setIdStructure` realizes `Id` fiberwise by
  `ULift (PLift (a γ = b γ))`, validating UIP (`setId_subsingleton`), equality reflection
  (`setId_eq_of_tm`), and internal 0-truncation (`setId_isSetTy`).

## References

* P. Dybjer, *Internal type theory*, in *Types for Proofs and Programs*, Lecture Notes in Computer
  Science **1158**, Springer, Berlin, 1996, §2.1, pp. 120–134, doi:10.1007/3-540-61780-9_66.
* M. Hofmann, *Syntax and semantics of dependent types*, in *Semantics and Logics of Computation*,
  Publications of the Newton Institute **14**, Cambridge University Press, 1997, §§3.1 & 3.3
  (Defs. 3.15, 3.17, 3.18, 3.19, Exercises E3.22 & E3.24–E3.26, covering `Π`, `Σ`, `Id`, `𝟏`, `ℕ`,
  `𝟎`), pp. 79–130, doi:10.1017/CBO9780511526619.004.
* M. Hofmann and T. Streicher, *The groupoid interpretation of type theory*, in *Twenty-Five Years
  of Constructive Type Theory*, Oxford Logic Guides **36**, Oxford University Press, 1998,
  pp. 83–111, doi:10.1093/oso/9780198501275.003.0008.
* The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of Mathematics*,
  Institute for Advanced Study, Princeton, NJ, 2013, §§1.5–1.9, §1.12.1, §2.9 & §7.1,
  arXiv:1308.0729.
* S. Awodey, *Natural models of homotopy type theory*, Math. Structures Comput. Sci. **28**
  (2018), 241–286, doi:10.1017/s0960129516000268, arXiv:1406.3219v4.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe v u

namespace NaturalModel

section SetModel

private lemma heq_of_eq_arg {α : Type*} {β : α → Type*} (f : ∀ a, β a) {a₁ a₂ : α} (h : a₁ = a₂) :
    HEq (f a₁) (f a₂) := by
  subst h
  rfl

private lemma sigma_fun_ext {X : Type (v + 1)} {F₁ F₂ : X → Type u} (hF : F₁ = F₂)
    {f₁ : ∀ x, F₁ x} {f₂ : ∀ x, F₂ x} (hf : ∀ x, cast (congrFun hF x) (f₁ x) = f₂ x) :
    (⟨F₁, f₁⟩ : Σ F : X → Type u, ∀ x, F x) = ⟨F₂, f₂⟩ := by
  subst hF
  exact congrArg _ (funext hf)

private lemma sigma_mk_eq {α : Type (v + 1)} {β : α → Type (v + 1)} {a₁ a₂ : α} (ha : a₁ = a₂)
    {b₁ : β a₁} {b₂ : β a₂} (hb : cast (congrArg β ha) b₁ = b₂) :
    (⟨a₁, b₁⟩ : Σ x : α, β x) = ⟨a₂, b₂⟩ := by
  subst ha
  cases hb
  rfl

private lemma sigma_heq_app {X : Type (v + 1)} {F₁ F₂ : X → Type u} (hF : F₁ = F₂)
    {f₁ : ∀ x, F₁ x} {f₂ : ∀ x, F₂ x} (hf : HEq f₁ f₂) (x : X) : HEq (f₁ x) (f₂ x) := by
  subst hF
  cases eq_of_heq hf
  rfl

private lemma pi_eq_of_eq {X₁ X₂ : Type (v + 1)} (eX : X₁ = X₂) {Y₁ : X₁ → Type (v + 1)}
    {Y₂ : X₂ → Type (v + 1)} (eY : ∀ x, Y₁ x = Y₂ (cast eX x)) : (∀ x, Y₁ x) = (∀ y, Y₂ y) := by
  subst eX
  exact congrArg (fun Y : X₁ → Type (v + 1) ↦ ∀ x, Y x) (funext eY)

private lemma pi_heq_app {X₁ X₂ : Type (v + 1)} (eX : X₁ = X₂) {Y₁ : X₁ → Type (v + 1)}
    {Y₂ : X₂ → Type (v + 1)} (eY : ∀ x, Y₁ x = Y₂ (cast eX x)) {g₁ : ∀ x, Y₁ x} {g₂ : ∀ y, Y₂ y}
    (hg : HEq g₁ g₂) (x : X₁) : HEq (g₂ (cast eX x)) (g₁ x) := by
  subst eX
  have h : Y₁ = Y₂ := funext eY
  subst h
  cases eq_of_heq hg
  rfl

private lemma sigma_eq_of_eq {X₁ X₂ : Type (v + 1)} (eX : X₁ = X₂) {Y₁ : X₁ → Type (v + 1)}
    {Y₂ : X₂ → Type (v + 1)} (eY : ∀ x, Y₁ x = Y₂ (cast eX x)) : (Σ x, Y₁ x) = (Σ y, Y₂ y) := by
  subst eX
  exact congrArg (fun Y : X₁ → Type (v + 1) ↦ Σ x, Y x) (funext eY)

private lemma sigma_fst_of_heq {X₁ X₂ : Type (v + 1)} (eX : X₁ = X₂) {Y₁ : X₁ → Type (v + 1)}
    {Y₂ : X₂ → Type (v + 1)} (eY : ∀ x, Y₁ x = Y₂ (cast eX x)) {q₁ : Σ x, Y₁ x} {q₂ : Σ y, Y₂ y}
    (hq : HEq q₁ q₂) : cast eX.symm q₂.fst = q₁.fst := by
  subst eX
  have h : Y₁ = Y₂ := funext eY
  subst h
  cases eq_of_heq hq
  rfl

private lemma sigma_snd_of_heq {X₁ X₂ : Type (v + 1)} (eX : X₁ = X₂) {Y₁ : X₁ → Type (v + 1)}
    {Y₂ : X₂ → Type (v + 1)} (eY : ∀ x, Y₁ x = Y₂ (cast eX x)) {q₁ : Σ x, Y₁ x} {q₂ : Σ y, Y₂ y}
    (hq : HEq q₁ q₂) : HEq q₂.snd q₁.snd := by
  subst eX
  have h : Y₁ = Y₂ := funext eY
  subst h
  cases eq_of_heq hq
  rfl

/-- Presheaf of `Type (v + 1)`-valued type families over `C = Type (v + 1)`. -/
@[expose] def setTyObj : (Type (v + 1))ᵒᵖ ⥤ Type (v + 2) where
  obj Γ := Γ.unop → Type (v + 1)
  map σ := TypeCat.ofHom fun A δ ↦ A (σ.unop δ)

/-- Presheaf of dependent sections over `setTyObj`. -/
@[expose] def setTmObj : (Type (v + 1))ᵒᵖ ⥤ Type (v + 2) where
  obj Γ := Σ A : Γ.unop → Type (v + 1), ∀ γ : Γ.unop, A γ
  map σ := TypeCat.ofHom fun p ↦ ⟨fun δ ↦ p.fst (σ.unop δ), fun δ ↦ p.snd (σ.unop δ)⟩

/-- Typing projection `setTmObj ⟶ setTyObj`. -/
@[expose] def setTp : setTmObj.{v} ⟶ setTyObj.{v} where
  app _ := TypeCat.ofHom Sigma.fst

/-- Set-theoretic natural model over `C = Type (v + 1)` (Hofmann 1997, §3.1; cf. Dybjer 1996,
§2.1, p. 121), with types `Γ → Type (v + 1)`, terms as dependent sections, and context extension
`Σ γ : Γ, A γ : Type (v + 1)`. -/
@[expose] noncomputable def setNaturalModel :
    NaturalModel.{v + 2, v + 1, v + 2} (Type (v + 1)) where
  tyObj := setTyObj.{v}
  tmObj := setTmObj.{v}
  tp := setTp.{v}
  pullback Γ A :=
    let Afn : Γ → Type (v + 1) := A.app (Opposite.op Γ) (ULift.up (𝟙 Γ))
    let extObj : Type (v + 1) := Σ γ : Γ, Afn γ
    let projHom : extObj ⟶ Γ := TypeCat.ofHom Sigma.fst
    let varHom : uliftYoneda.{v + 2}.obj extObj ⟶ setTmObj.{v} :=
      { app := fun _ ↦ TypeCat.ofHom fun f ↦ ⟨fun δ ↦ Afn (ConcreteCategory.hom f.down δ).fst,
          fun δ ↦ (ConcreteCategory.hom f.down δ).snd⟩ }
    have hA_app (Δ : (Type (v + 1))ᵒᵖ) (f : ULift.{v + 2} (Δ.unop ⟶ Γ)) :
        A.app Δ f = fun δ ↦ Afn (f.down δ) := ConcreteCategory.congr_hom (A.naturality f.down.op)
      (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))
    have hw : varHom ≫ setTp.{v} = uliftYoneda.{v + 2}.map projHom ≫ A := by
      ext Δ ⟨f⟩
      exact (hA_app Δ (ULift.up (f ≫ projHom))).symm
    let sndHom (s : Limits.PullbackCone setTp.{v} A) (Δ : (Type (v + 1))ᵒᵖ) (x : s.pt.obj Δ) :
        Δ.unop ⟶ Γ := (s.snd.app Δ x).down
    have hcond (s : Limits.PullbackCone setTp.{v} A) (Δ : (Type (v + 1))ᵒᵖ) (x : s.pt.obj Δ) :
        (s.fst.app Δ x).fst = fun δ ↦ Afn (sndHom s Δ x δ) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) x
      change (s.fst.app Δ x).fst = A.app Δ (s.snd.app Δ x) at h
      rw [h, hA_app]
    { ext := extObj
      proj := projHom
      var := varHom
      w := hw
      isLimit := Limits.PullbackCone.IsLimit.mk hw
        (fun s ↦
          { app := fun Δ ↦ TypeCat.ofHom fun x ↦ ULift.up (TypeCat.ofHom fun δ ↦
              ⟨sndHom s Δ x δ, cast (congrFun (hcond s Δ x) δ) ((s.fst.app Δ x).snd δ)⟩)
            naturality := fun {Δ Θ} φ ↦ by
              ext x
              apply ULift.ext
              refine ConcreteCategory.hom_ext _ _ fun θ ↦ ?_
              have hsnd : sndHom s Θ (s.pt.map φ x) = φ.unop ≫ sndHom s Δ x :=
                congrArg ULift.down (ConcreteCategory.congr_hom (s.snd.naturality φ) x)
              have hfst : s.fst.app Θ (s.pt.map φ x) = ⟨fun θ' ↦ (s.fst.app Δ x).fst (φ.unop θ'),
                fun θ' ↦ (s.fst.app Δ x).snd (φ.unop θ')⟩ :=
                ConcreteCategory.congr_hom (s.fst.naturality φ) x
              exact sigma_mk_eq (ConcreteCategory.congr_hom hsnd θ) (eq_of_heq ((cast_heq _ _).trans
                ((cast_heq _ _).trans ((sigma_heq_app (Sigma.ext_iff.mp hfst).left
                  (Sigma.ext_iff.mp hfst).right θ).trans (cast_heq _ _).symm)))) })
        (fun s ↦ by
          ext Δ x
          exact sigma_fun_ext (hcond s Δ x).symm fun _ ↦
            eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
        (fun _ ↦ by
          ext _ _
          rfl)
        (fun s m hm₁ hm₂ ↦ by
          ext Δ x
          apply ULift.ext
          refine ConcreteCategory.hom_ext _ _ fun δ ↦ ?_
          let mf : Δ.unop ⟶ extObj := (m.app Δ x).down
          have h2 : (mf ≫ projHom) δ = sndHom s Δ x δ := ConcreteCategory.congr_hom
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ Δ) x)) δ
          have h1 : (⟨fun δ' ↦ Afn (mf δ').fst, fun δ' ↦ (mf δ').snd⟩ :
              Σ B : Δ.unop → Type (v + 1), ∀ δ', B δ') = s.fst.app Δ x :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ Δ) x
          exact sigma_mk_eq h2 (eq_of_heq ((cast_heq _ _).trans ((sigma_heq_app
            (Sigma.ext_iff.mp h1).left (Sigma.ext_iff.mp h1).right δ).trans
            (cast_heq _ _).symm)))) }

/-- The type presheaf of `setNaturalModel` is `setTyObj`. -/
@[simp] lemma setNaturalModel_tyObj : (setNaturalModel.{v}).tyObj = setTyObj.{v} := by rfl

/-- The term presheaf of `setNaturalModel` is `setTmObj`. -/
@[simp] lemma setNaturalModel_tmObj : (setNaturalModel.{v}).tmObj = setTmObj.{v} := by rfl

/-- The typing projection of `setNaturalModel` is `setTp`. -/
@[simp] lemma setNaturalModel_tp : (setNaturalModel.{v}).tp = setTp.{v} := by rfl

/-- `setTyObj.{v}` coincides definitionally with `typesTy.{v + 1}` from `Basic.lean`. -/
lemma setTyObj_eq_typesTy : setTyObj.{v} = typesTy.{v + 1} := rfl

/-- Natural isomorphism `setNaturalModel.tyObj ≅ typesCwF.toNaturalModel.tyObj`. -/
noncomputable def setNaturalModelTyObjIso : (setNaturalModel.{v}).tyObj ≅
    (typesCwF.{v + 1}).toNaturalModel.tyObj :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso Equiv.ulift.symm) fun _ ↦ rfl

/-- Forward component of `setNaturalModelTyObjIso`. -/
@[simp] lemma setNaturalModelTyObjIso_hom_app (Γ : (Type (v + 1))ᵒᵖ) :
    (setNaturalModelTyObjIso.{v}).hom.app Γ =
      TypeCat.ofHom fun A ↦ (ULift.up A : (typesCwF.{v + 1}).toNaturalModel.tyObj.obj Γ) := by rfl

/-- Inverse component of `setNaturalModelTyObjIso`. -/
@[simp] lemma setNaturalModelTyObjIso_inv_app (Γ : (Type (v + 1))ᵒᵖ) :
    (setNaturalModelTyObjIso.{v}).inv.app Γ = TypeCat.ofHom fun A ↦ A.down := by rfl

/-- Natural isomorphism `setNaturalModel.tmObj ≅ typesCwF.toNaturalModel.tmObj`. -/
noncomputable def setNaturalModelTmObjIso : (setNaturalModel.{v}).tmObj ≅
    (typesCwF.{v + 1}).toNaturalModel.tmObj :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso Equiv.ulift.symm) fun _ ↦ rfl

/-- Forward component of `setNaturalModelTmObjIso`. -/
@[simp] lemma setNaturalModelTmObjIso_hom_app (Γ : (Type (v + 1))ᵒᵖ) :
    (setNaturalModelTmObjIso.{v}).hom.app Γ =
      TypeCat.ofHom fun p ↦ (ULift.up p : (typesCwF.{v + 1}).toNaturalModel.tmObj.obj Γ) := by rfl

/-- Inverse component of `setNaturalModelTmObjIso`. -/
@[simp] lemma setNaturalModelTmObjIso_inv_app (Γ : (Type (v + 1))ᵒᵖ) :
    (setNaturalModelTmObjIso.{v}).inv.app Γ = TypeCat.ofHom fun p ↦ p.down := by rfl

/-- Compatibility of `setNaturalModelTyObjIso` and `setNaturalModelTmObjIso` with `tp`. -/
lemma setNaturalModel_toNaturalModel_tp_comm :
    (setNaturalModel.{v}).tp ≫ (setNaturalModelTyObjIso.{v}).hom =
      (setNaturalModelTmObjIso.{v}).hom ≫ (typesCwF.{v + 1}).toNaturalModel.tp := by
  ext _ _
  rfl

/-- Underlying `Type (v + 1)`-valued family of a type in `setNaturalModel`. -/
@[expose] noncomputable def setTyFn {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ) :
    Γ → Type (v + 1) :=
  A.app (Opposite.op Γ) (ULift.up (𝟙 Γ))

/-- Assemble a `Type (v + 1)`-valued family into a semantic type in `setNaturalModel`. -/
@[expose] noncomputable def mkSetTy {Γ : Type (v + 1)} (F : Γ → Type (v + 1)) :
    (setNaturalModel.{v}).Ty Γ :=
  { app := fun _ ↦ TypeCat.ofHom fun f δ ↦ F (ConcreteCategory.hom f.down δ) }

/-- Extracting the family of `mkSetTy F` recovers `F`. -/
@[simp] lemma setTyFn_mkSetTy {Γ : Type (v + 1)} (F : Γ → Type (v + 1)) :
    setTyFn (mkSetTy F) = F := by rfl

/-- Type substitution in `setNaturalModel` acts by precomposition of type families. -/
lemma setTyFn_wk {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ) (A : (setNaturalModel.{v}).Ty Γ) :
    setTyFn ((setNaturalModel.{v}).wkTy σ A) = fun δ ↦ setTyFn A (σ δ) :=
  ConcreteCategory.congr_hom (A.naturality σ.op)
    (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))

/-- Reassembling `setTyFn A` with `mkSetTy` recovers `A`. -/
@[simp] lemma mkSetTy_setTyFn {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ) :
    mkSetTy (setTyFn A) = A := by
  ext Δ ⟨f⟩
  exact (ConcreteCategory.congr_hom (A.naturality f.op)
    (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))).symm

/-- Type substitution of `mkSetTy F` along `σ` acts by precomposition `fun δ ↦ F (σ δ)`. -/
@[simp] lemma wkTy_mkSetTy {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ) (F : Γ → Type (v + 1)) :
    (setNaturalModel.{v}).wkTy σ (mkSetTy F) = mkSetTy fun δ ↦ F (σ δ) := by
  ext Θ ⟨f⟩
  rfl

/-- Two semantic types in `setNaturalModel` coincide if their fiberwise families agree. -/
lemma setTy_ext {Γ : Type (v + 1)} {A₁ A₂ : (setNaturalModel.{v}).Ty Γ}
    (h : ∀ γ : Γ, setTyFn A₁ γ = setTyFn A₂ γ) : A₁ = A₂ := by
  rw [← mkSetTy_setTyFn A₁, ← mkSetTy_setTyFn A₂, funext h]

/-- Context extension in `setNaturalModel` is the dependent sum `Σ γ : Γ, setTyFn A γ`. -/
@[simp] lemma setNaturalModel_ext (Γ : Type (v + 1)) (A : (setNaturalModel.{v}).Ty Γ) :
    (setNaturalModel.{v}).ext Γ A = Σ γ : Γ, setTyFn A γ := by rfl

/-- Construct an element of the extended context `(setNaturalModel).ext Γ A`. -/
@[expose] noncomputable def setMkExt {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ)
    (γ : Γ) (a : setTyFn A γ) : (setNaturalModel.{v}).ext Γ A := ⟨γ, a⟩

/-- Base coordinate of an element of `(setNaturalModel).ext Γ A`. -/
@[expose] noncomputable def setExtBase {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    (p : (setNaturalModel.{v}).ext Γ A) : Γ := p.fst

/-- Fiber coordinate of an element of `(setNaturalModel).ext Γ A`. -/
@[expose] noncomputable def setExtVal {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    (p : (setNaturalModel.{v}).ext Γ A) : setTyFn A (setExtBase p) := p.snd

/-- The base coordinate of `setMkExt A γ a` is `γ`. -/
@[simp] lemma setExtBase_setMkExt {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ)
    (γ : Γ) (a : setTyFn A γ) : setExtBase (setMkExt A γ a) = γ := by rfl

/-- The fiber coordinate of `setMkExt A γ a` is `a` (after transporting along
`setExtBase_setMkExt`). -/
@[simp] lemma setExtVal_setMkExt {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ)
    (γ : Γ) (a : setTyFn A γ) :
    cast (congrArg (setTyFn A) (setExtBase_setMkExt A γ a)) (setExtVal (setMkExt A γ a)) = a := by
  rfl

/-- Eta law for elements of `(setNaturalModel).ext Γ A`. -/
@[simp] lemma setMkExt_setExtBase_setExtVal {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    (p : (setNaturalModel.{v}).ext Γ A) : setMkExt A (setExtBase p) (setExtVal p) = p := by rfl

/-- Weakening projection in `setNaturalModel` extracts the base coordinate `setExtBase`. -/
@[simp] lemma setNaturalModel_proj (Γ : Type (v + 1)) (A : (setNaturalModel.{v}).Ty Γ) :
    (setNaturalModel.{v}).proj Γ A = TypeCat.ofHom setExtBase := by rfl

/-- Underlying dependent section of a semantic term in `setNaturalModel`. -/
@[expose] noncomputable def setTmFn {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    (t : (setNaturalModel.{v}).Tm Γ A) (γ : Γ) : setTyFn A γ :=
  cast (congrFun (congrArg (fun τ ↦ τ.app (Opposite.op Γ) (ULift.up (𝟙 Γ))) t.over) γ)
    ((t.val.app (Opposite.op Γ) (ULift.up (𝟙 Γ))).snd γ)

/-- Assemble a dependent section into a semantic term in `setNaturalModel`. -/
@[expose] noncomputable def mkSetTm {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ)
    (f : ∀ γ : Γ, setTyFn A γ) : (setNaturalModel.{v}).Tm Γ A :=
  ⟨{ app := fun _ ↦ TypeCat.ofHom fun σ ↦ ⟨fun δ ↦ setTyFn A (ConcreteCategory.hom σ.down δ),
       fun δ ↦ f (ConcreteCategory.hom σ.down δ)⟩ }, mkSetTy_setTyFn A⟩

/-- Evaluating the section of `mkSetTm A f` at `γ` recovers `f γ`. -/
@[simp] lemma setTmFn_mkSetTm {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ)
    (f : ∀ γ : Γ, setTyFn A γ) (γ : Γ) : setTmFn (mkSetTm A f) γ = f γ := by rfl

/-- Section value of a substituted term in `setNaturalModel`. -/
lemma setTmFn_wk {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ) {A : (setNaturalModel.{v}).Ty Γ}
    (t : (setNaturalModel.{v}).Tm Γ A) (δ : Δ) :
    setTmFn (t.wk σ) δ = cast (congrFun (setTyFn_wk σ A) δ).symm (setTmFn t (σ δ)) := by
  have hn := ConcreteCategory.congr_hom (t.val.naturality σ.op)
    (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))
  dsimp only [setTmFn]
  exact eq_of_heq ((cast_heq _ _).trans ((sigma_heq_app (Sigma.ext_iff.mp hn).left
    (Sigma.ext_iff.mp hn).right δ).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))

/-- Section value of a type-cast term in `setNaturalModel`. -/
lemma setTmFn_cast {Γ : Type (v + 1)} {A₁ A₂ : (setNaturalModel.{v}).Ty Γ} (hA : A₁ = A₂)
    (t : (setNaturalModel.{v}).Tm Γ A₁) (γ : Γ) :
    setTmFn (t.cast hA) γ = cast (congrFun (congrArg setTyFn hA) γ) (setTmFn t γ) := by
  subst hA
  rfl

/-- Heterogeneous equality relating `setTmFn t (σ δ)` and `setTmFn ((t.wk σ).cast h) δ`. -/
lemma setTmFn_cast_wk_heq {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {A : (setNaturalModel.{v}).Ty Γ} {B : (setNaturalModel.{v}).Ty Δ}
    (h : (setNaturalModel.{v}).wkTy σ A = B) (t : (setNaturalModel.{v}).Tm Γ A) (δ : Δ) :
    HEq (setTmFn t (σ δ)) (setTmFn ((t.wk σ).cast h) δ) := by
  rw [setTmFn_cast, setTmFn_wk]
  exact ((cast_heq _ _).trans (cast_heq _ _)).symm

/-- Extensionality for underlying term morphisms `.val` in `setNaturalModel`. -/
lemma setTm_val_ext {Γ : Type (v + 1)} {A₁ A₂ : (setNaturalModel.{v}).Ty Γ} (hA : A₁ = A₂)
    {t₁ : (setNaturalModel.{v}).Tm Γ A₁} {t₂ : (setNaturalModel.{v}).Tm Γ A₂}
    (h : ∀ γ : Γ, cast (congrFun (congrArg setTyFn hA) γ) (setTmFn t₁ γ) = setTmFn t₂ γ) :
    t₁.val = t₂.val := by
  subst hA
  ext Δ ⟨f⟩
  have hn (t : (setNaturalModel.{v}).Tm Γ A₁) : t.val.app Δ (ULift.up f) =
      (setNaturalModel.{v}).tmObj.map f.op (t.val.app (Opposite.op Γ) (ULift.up (𝟙 Γ))) :=
    ConcreteCategory.congr_hom (t.val.naturality f.op)
      (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))
  have hf (t : (setNaturalModel.{v}).Tm Γ A₁) :
      (t.val.app (Opposite.op Γ) (ULift.up (𝟙 Γ))).fst = setTyFn A₁ :=
    congrArg (fun τ ↦ τ.app (Opposite.op Γ) (ULift.up (𝟙 Γ))) t.over
  change t₁.val.app Δ (ULift.up f) = t₂.val.app Δ (ULift.up f)
  rw [hn t₁, hn t₂]
  refine sigma_fun_ext (funext fun δ ↦ congrFun ((hf t₁).trans (hf t₂).symm)
    (ConcreteCategory.hom f δ)) fun δ ↦ ?_
  have hγ := h (ConcreteCategory.hom f δ)
  rw [cast_eq] at hγ
  exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans
    ((heq_of_eq hγ).trans (cast_heq _ _))))

/-- Substitution-naturality extensionality for `.val` in `setNaturalModel`. -/
lemma setTm_wk_val_ext {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ) {A₁ : (setNaturalModel.{v}).Ty Γ}
    {A₂ : (setNaturalModel.{v}).Ty Δ} (t₁ : (setNaturalModel.{v}).Tm Γ A₁)
    (t₂ : (setNaturalModel.{v}).Tm Δ A₂) (hA : ∀ δ : Δ, setTyFn A₁ (σ δ) = setTyFn A₂ δ)
    (h : ∀ δ : Δ, cast (hA δ) (setTmFn t₁ (σ δ)) = setTmFn t₂ δ) :
    uliftYoneda.{v + 2}.map σ ≫ t₁.val = t₂.val := by
  refine setTm_val_ext (setTy_ext fun δ ↦ (congrFun (setTyFn_wk σ A₁) δ).trans (hA δ))
    (t₁ := t₁.wk σ) (t₂ := t₂) fun δ ↦ ?_
  rw [setTmFn_wk, cast_cast]
  exact eq_of_heq ((cast_heq _ _).trans ((cast_heq (hA δ) _).symm.trans (heq_of_eq (h δ))))

/-- Bijection between semantic terms in `setNaturalModel` and dependent sections. -/
noncomputable def setTmEquiv (Γ : Type (v + 1)) (A : (setNaturalModel.{v}).Ty Γ) :
    (setNaturalModel.{v}).Tm Γ A ≃ ∀ γ : Γ, setTyFn A γ where
  toFun := setTmFn
  invFun := mkSetTm A
  left_inv _ := Tm.ext (setTm_val_ext rfl fun _ ↦ rfl)
  right_inv _ := rfl

private lemma setExtMor_apply {Δ Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    (τ : Δ ⟶ (setNaturalModel.{v}).ext Γ A) (δ : Δ) {b : Γ}
    (hb : (τ ≫ (setNaturalModel.{v}).proj Γ A) δ = b)
    {w : uliftYoneda.{v + 2}.obj Δ ⟶ (setNaturalModel.{v}).tmObj}
    (hv : uliftYoneda.{v + 2}.map τ ≫ ((setNaturalModel.{v}).var Γ A).val = w) {val : setTyFn A b}
    (hval : HEq ((w.app (Opposite.op Δ) (ULift.up (𝟙 Δ))).snd δ) val) : τ δ = setMkExt A b val := by
  have h1 := congrArg (fun u ↦ u.app (Opposite.op Δ) (ULift.up (𝟙 Δ))) hv
  exact sigma_mk_eq hb (eq_of_heq ((cast_heq _ _).trans ((sigma_heq_app
    (Sigma.ext_iff.mp h1).left (Sigma.ext_iff.mp h1).right δ).trans hval)))

/-- Pointwise evaluation of `cons` in `setNaturalModel`. -/
lemma setCons_apply {Δ Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    (σ : Δ ⟶ Γ) (a : (setNaturalModel.{v}).Tm Δ ((setNaturalModel.{v}).wkTy σ A)) (δ : Δ) :
    (setNaturalModel.{v}).cons σ a δ =
      setMkExt A (σ δ) (cast (congrFun (setTyFn_wk σ A) δ) (setTmFn a δ)) :=
  setExtMor_apply _ δ (ConcreteCategory.congr_hom ((setNaturalModel.{v}).proj_cons σ a) δ)
    ((setNaturalModel.{v}).var_cons_val σ a) ((cast_heq _ _).symm.trans (cast_heq _ _).symm)

/-- Pointwise evaluation of `sec` in `setNaturalModel`. -/
lemma setSec_apply {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    (a : (setNaturalModel.{v}).Tm Γ A) (γ : Γ) :
    (setNaturalModel.{v}).sec a γ = setMkExt A γ (setTmFn a γ) :=
  setExtMor_apply _ γ (ConcreteCategory.congr_hom ((setNaturalModel.{v}).sec_proj a) γ)
    ((setNaturalModel.{v}).sec_var_val a) (cast_heq _ _).symm

/-- Pointwise evaluation of `liftSub` in `setNaturalModel`. -/
lemma setLiftSub_apply {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ) (A : (setNaturalModel.{v}).Ty Γ)
    (δ : Δ) (a : setTyFn ((setNaturalModel.{v}).wkTy σ A) δ) :
    (setNaturalModel.{v}).liftSub σ A (setMkExt ((setNaturalModel.{v}).wkTy σ A) δ a) =
      setMkExt A (σ δ) (cast (congrFun (setTyFn_wk σ A) δ) a) :=
  setExtMor_apply _ _ (ConcreteCategory.congr_hom ((setNaturalModel.{v}).liftSub_proj σ A) _)
    ((setNaturalModel.{v}).liftSub_var_val σ A) (cast_heq _ _).symm

/-- Pointwise evaluation of `liftSubEq` in `setNaturalModel`. -/
lemma setLiftSubEq_apply {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ) {A : (setNaturalModel.{v}).Ty Γ}
    {B : (setNaturalModel.{v}).Ty Δ} (h : (setNaturalModel.{v}).wkTy σ A = B)
    (δ : Δ) (b : setTyFn B δ) :
    (setNaturalModel.{v}).liftSubEq σ h (setMkExt B δ b) =
      setMkExt A (σ δ) (cast ((congrFun (congrArg setTyFn h.symm) δ).trans
        (congrFun (setTyFn_wk σ A) δ)) b) :=
  setExtMor_apply _ _ (ConcreteCategory.congr_hom ((setNaturalModel.{v}).liftSubEq_proj σ h) _)
    ((setNaturalModel.{v}).liftSubEq_var_val σ h) (cast_heq _ _).symm

private lemma setLiftSub_ty {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ) (A : (setNaturalModel.{v}).Ty Γ)
    (B : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ A)) (δ : Δ)
    (a : setTyFn ((setNaturalModel.{v}).wkTy σ A) δ) :
    setTyFn ((setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).liftSub σ A) B) (setMkExt _ δ a) =
      setTyFn B (setMkExt A (σ δ) (cast (congrFun (setTyFn_wk σ A) δ) a)) :=
  (congrFun (setTyFn_wk _ B) _).trans (congrArg (setTyFn B) (setLiftSub_apply σ A δ a))

/-- Section value of the generic variable `var Γ A` in `setNaturalModel`. -/
lemma setTmFn_var {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ) (γ : Γ)
    (a : setTyFn A γ) : setTmFn ((setNaturalModel.{v}).var Γ A) (setMkExt A γ a) =
      cast (congrFun (setTyFn_wk ((setNaturalModel.{v}).proj Γ A) A) (setMkExt A γ a)).symm a :=
  eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)

/-- Dependent product (`Π`) structure on `setNaturalModel`. -/
noncomputable def setPiStructure : (setNaturalModel.{v}).PiStructure where
  pi A B := mkSetTy fun γ ↦ ∀ a : setTyFn A γ, setTyFn B (setMkExt A γ a)
  pi_wk σ A B := setTy_ext fun δ ↦ by
    rw [setTyFn_wk]
    exact (pi_eq_of_eq (congrFun (setTyFn_wk σ A) δ) (setLiftSub_ty σ A B δ)).symm
  equiv A B :=
    { toFun := fun f ↦ mkSetTm B fun p ↦ setTmFn f (setExtBase p) (setExtVal p)
      invFun := fun b ↦ mkSetTm _ fun γ a ↦ setTmFn b (setMkExt A γ a)
      left_inv := fun _ ↦ Tm.ext (setTm_val_ext rfl fun _ ↦ rfl)
      right_inv := fun _ ↦ Tm.ext (setTm_val_ext rfl fun _ ↦ rfl) }
  app_wk_val σ A B f := setTm_wk_val_ext ((setNaturalModel.{v}).liftSub σ A) _ _
    (fun p ↦ (congrFun (setTyFn_wk ((setNaturalModel.{v}).liftSub σ A) B) p).symm) fun p ↦ by
      dsimp only [Equiv.coe_fn_mk]
      have hpi : (setNaturalModel.{v}).wkTy σ (mkSetTy fun γ ↦ ∀ a : setTyFn A γ,
          setTyFn B (setMkExt A γ a)) = mkSetTy fun δ ↦ ∀ a : setTyFn ((setNaturalModel.{v}).wkTy
            σ A) δ, setTyFn ((setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).liftSub σ A) B)
              (setMkExt _ δ a) := setTy_ext fun δ ↦ by
        rw [setTyFn_wk]
        exact (pi_eq_of_eq (congrFun (setTyFn_wk σ A) δ) (setLiftSub_ty σ A B δ)).symm
      change cast _ (setTmFn f (setExtBase ((setNaturalModel.{v}).liftSub σ A p))
        (setExtVal ((setNaturalModel.{v}).liftSub σ A p))) =
        setTmFn ((f.wk σ).cast hpi) (setExtBase p) (setExtVal p)
      exact eq_of_heq ((cast_heq _ _).trans ((heq_of_eq_arg (fun q : (setNaturalModel.{v}).ext _ A ↦
        setTmFn f (setExtBase q) (setExtVal q))
        (setLiftSub_apply σ A (setExtBase p) (setExtVal p))).trans
        (pi_heq_app (congrFun (setTyFn_wk σ A) (setExtBase p)) (setLiftSub_ty σ A B (setExtBase p))
          (setTmFn_cast_wk_heq σ hpi f (setExtBase p)).symm (setExtVal p))))

/-- Fiberwise characterization of dependent products in `setNaturalModel`. -/
@[simp] lemma setTyFn_pi {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ)
    (B : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ A)) (γ : Γ) :
    setTyFn (setPiStructure.pi A B) γ = ∀ a : setTyFn A γ, setTyFn B (setMkExt A γ a) := by rfl

/-- Pointwise evaluation of `setPiStructure.app` on a dependent function term. -/
lemma setTmFn_pi_app {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    {B : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ A)}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.pi A B))
    (p : (setNaturalModel.{v}).ext Γ A) :
    setTmFn (setPiStructure.app f) p =
      cast (setTyFn_pi A B (setExtBase p)) (setTmFn f (setExtBase p)) (setExtVal p) := by rfl

/-- Function value of `f : Tm Γ (arr A B)` at `γ : Γ`. -/
@[expose] noncomputable def setArrFn {Γ : Type (v + 1)} {A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr A B)) (γ : Γ) : setTyFn A γ → setTyFn B γ :=
  fun a ↦ cast (congrFun (setTyFn_wk ((setNaturalModel.{v}).proj Γ A) B) (setMkExt A γ a))
    (setTmFn (setPiStructure.app f) (setMkExt A γ a))

/-- Assemble a family of functions `∀ γ, setTyFn A γ → setTyFn B γ` into a term of `arr A B`. -/
@[expose] noncomputable def mkSetArr {Γ : Type (v + 1)} (A B : (setNaturalModel.{v}).Ty Γ)
    (f : ∀ γ : Γ, setTyFn A γ → setTyFn B γ) :
    (setNaturalModel.{v}).Tm Γ (setPiStructure.arr A B) :=
  setPiStructure.lamArr A <| mkSetTm _ fun p ↦ cast (congrFun (setTyFn_wk
    ((setNaturalModel.{v}).proj Γ A) B) p).symm (f (setExtBase p) (setExtVal p))

/-- Pointwise evaluation of `setPiStructure.app` on a non-dependent arrow term. -/
lemma setTmFn_app_arr {Γ : Type (v + 1)} {A B : (setNaturalModel.{v}).Ty Γ}
    (u : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr A B))
    (p : (setNaturalModel.{v}).ext Γ A) :
    setTmFn (setPiStructure.app u) p =
      cast (congrFun (setTyFn_wk ((setNaturalModel.{v}).proj Γ A) B) p).symm
        (setArrFn u (setExtBase p) (setExtVal p)) :=
  eq_of_heq ((cast_heq _ _).symm.trans (cast_heq _ _).symm)

/-- Evaluating the function value of `mkSetArr A B f` recovers `f`. -/
@[simp] lemma setArrFn_mkSetArr {Γ : Type (v + 1)} (A B : (setNaturalModel.{v}).Ty Γ)
    (f : ∀ γ : Γ, setTyFn A γ → setTyFn B γ) (γ : Γ) (a : setTyFn A γ) :
    setArrFn (mkSetArr A B f) γ a = f γ a := by
  change cast _ (cast _ (f γ a)) = f γ a
  exact cast_cast _ _ _

/-- Pointwise evaluation of `appArr` in `setNaturalModel`. -/
lemma setTmFn_appArr {Γ : Type (v + 1)} {A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr A B))
    (x : (setNaturalModel.{v}).Tm Γ A) (γ : Γ) :
    setTmFn (setPiStructure.appArr f x) γ = setArrFn f γ (setTmFn x γ) := by
  change setTmFn (((setPiStructure.app f).wk ((setNaturalModel.{v}).sec x)).cast _) γ = _
  rw [setTmFn_cast, setTmFn_wk]
  exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
    ((heq_of_eq_arg (setTmFn (setPiStructure.app f)) (setSec_apply x γ)).trans
      (cast_heq _ _).symm)))

/-- Function extensionality for non-dependent function terms in `setNaturalModel`. -/
lemma setArr_ext {Γ : Type (v + 1)} {A B : (setNaturalModel.{v}).Ty Γ}
    {f g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr A B)}
    (h : ∀ γ a, setArrFn f γ a = setArrFn g γ a) : f = g := by
  apply (setPiStructure.equiv A _).injective
  apply (setTmEquiv _ _).injective
  funext p
  have h' := h (setExtBase p) (setExtVal p)
  exact eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq h').trans (cast_heq _ _)))

/-- Function value of `idFunc A` in `setNaturalModel`. -/
lemma setArrFn_idFunc {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ)
    (γ : Γ) (a : setTyFn A γ) : setArrFn (setPiStructure.idFunc A) γ a = a := by
  dsimp only [setArrFn]
  rw [show setPiStructure.app (setPiStructure.idFunc A) = (setNaturalModel.{v}).var Γ A from
    setPiStructure.app_lamArr _, setTmFn_var]
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

/-- Function value of a substituted non-dependent function in `setNaturalModel`. -/
lemma setArrFn_wk {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ) {A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr A B)) (δ : Δ)
    (a : setTyFn ((setNaturalModel.{v}).wkTy σ A) δ) :
    setArrFn ((f.wk σ).cast (setPiStructure.arr_wk σ A B)) δ a =
      cast (congrFun (setTyFn_wk σ B) δ).symm
        (setArrFn f (σ δ) (cast (congrFun (setTyFn_wk σ A) δ) a)) := by
  dsimp only [setArrFn]
  have heq₁ : HEq (setTmFn (setPiStructure.app ((f.wk σ).cast (setPiStructure.pi_wk σ A _)))
      (setMkExt _ δ a)) (setTmFn (setPiStructure.app ((f.wk σ).cast (setPiStructure.arr_wk σ A B)))
      (setMkExt _ δ a)) :=
    (show ∀ {E₁ E₂ : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Δ _)} (_ : E₁ = E₂)
        {u₁ : (setNaturalModel.{v}).Tm Δ (setPiStructure.pi _ E₁)}
        {u₂ : (setNaturalModel.{v}).Tm Δ (setPiStructure.pi _ E₂)} (_ : u₁.val = u₂.val),
        HEq (setTmFn (setPiStructure.app u₁) (setMkExt _ δ a))
          (setTmFn (setPiStructure.app u₂) (setMkExt _ δ a)) by
      rintro _ _ rfl _ _ hu
      rw [Tm.ext hu]) ((setNaturalModel.{v}).wkTy_liftSub_proj σ A B) rfl
  refine eq_of_heq ((cast_heq _ _).trans (heq₁.symm.trans ?_))
  rw [show setPiStructure.app ((f.wk σ).cast (setPiStructure.pi_wk σ A _)) =
    (setPiStructure.app f).wk ((setNaturalModel.{v}).liftSub σ A) from
    Tm.ext (setPiStructure.app_wk_val σ A _ f).symm, setTmFn_wk]
  exact (cast_heq _ _).trans ((heq_of_eq_arg (setTmFn (setPiStructure.app f))
    (setLiftSub_apply σ A δ a)).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))

/-- Function value of `compFunc g f` in `setNaturalModel`. -/
lemma setArrFn_compFunc {Γ : Type (v + 1)} {A B D : (setNaturalModel.{v}).Ty Γ}
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr B D))
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr A B)) (γ : Γ) (a : setTyFn A γ) :
    setArrFn (setPiStructure.compFunc g f) γ a = setArrFn g γ (setArrFn f γ a) := by
  change cast _ (setTmFn (setPiStructure.app (setPiStructure.compFunc g f)) (setMkExt A γ a)) = _
  rw [setPiStructure.app_compFunc, setTmFn_appArr, setArrFn_wk]
  have hf_at : HEq (setTmFn (setPiStructure.appArr
      ((f.wk ((setNaturalModel.{v}).proj Γ A)).cast (setPiStructure.arr_wk _ A B))
      ((setNaturalModel.{v}).var Γ A)) (setMkExt A γ a)) (setArrFn f γ a) := by
    rw [setPiStructure.appArr_wk_var]
    exact (cast_heq _ _).symm
  rw [show cast (congrFun (setTyFn_wk ((setNaturalModel.{v}).proj Γ A) B) (setMkExt A γ a))
      (setTmFn (setPiStructure.appArr ((f.wk _).cast (setPiStructure.arr_wk _ A B))
        ((setNaturalModel.{v}).var Γ A)) (setMkExt A γ a)) = setArrFn f γ a
    from eq_of_heq ((cast_heq _ _).trans hf_at)]
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

/-- Function value of a domain-cast arrow term in `setNaturalModel`. -/
lemma setArrFn_cast_dom {Γ : Type (v + 1)} {A₁ A₂ B : (setNaturalModel.{v}).Ty Γ}
    (hA : A₁ = A₂) (u : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr A₁ B)) (γ : Γ)
    (x : setTyFn A₂ γ) : setArrFn (u.cast (congrArg (fun X ↦ setPiStructure.arr X B) hA)) γ x =
      setArrFn u γ (cast (congrFun (congrArg setTyFn hA) γ).symm x) := by
  subst hA
  rfl

/-- Function value of a codomain-cast arrow term in `setNaturalModel`. -/
lemma setArrFn_cast_cod {Γ : Type (v + 1)} {A B₁ B₂ : (setNaturalModel.{v}).Ty Γ}
    (hB : B₁ = B₂) (u : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr A B₁)) (γ : Γ)
    (a : setTyFn A γ) : setArrFn (u.cast (congrArg (setPiStructure.arr A) hB)) γ a =
      cast (congrFun (congrArg setTyFn hB) γ) (setArrFn u γ a) := by
  subst hB
  rfl

private lemma setSigmaTm_ext {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    {B : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ A)}
    {q₁ q₂ : Σ x : (setNaturalModel.{v}).Tm Γ A,
      (setNaturalModel.{v}).Tm Γ ((setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).sec x) B)}
    (h₁ : q₁.fst = q₂.fst) (h₂ : q₁.snd.val = q₂.snd.val) : q₁ = q₂ := by
  rcases q₁ with ⟨x₁, y₁⟩
  rcases q₂ with ⟨x₂, y₂⟩
  dsimp only at h₁ h₂
  subst h₁
  rw [Tm.ext h₂]

private lemma setSigma_wk_aux {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ) (A : (setNaturalModel.{v}).Ty Γ)
    (B : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ A)) :
    (setNaturalModel.{v}).wkTy σ (mkSetTy fun γ ↦ Σ a : setTyFn A γ, setTyFn B (setMkExt A γ a)) =
      mkSetTy fun δ ↦ Σ a : setTyFn ((setNaturalModel.{v}).wkTy σ A) δ,
        setTyFn ((setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).liftSub σ A) B)
          (setMkExt _ δ a) := setTy_ext fun δ ↦ by
  rw [setTyFn_wk]
  exact (sigma_eq_of_eq (congrFun (setTyFn_wk σ A) δ) (setLiftSub_ty σ A B δ)).symm

private lemma setSigma_fst_wk_aux {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ) (A : (setNaturalModel.{v}).Ty Γ)
    (B : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ A)) (p : (setNaturalModel.{v}).Tm Γ
      (mkSetTy fun γ ↦ Σ a : setTyFn A γ, setTyFn B (setMkExt A γ a))) :
    uliftYoneda.{v + 2}.map σ ≫ (mkSetTm A fun γ ↦ (setTmFn p γ).fst).val =
      (mkSetTm ((setNaturalModel.{v}).wkTy σ A) fun δ ↦
        (setTmFn ((p.wk σ).cast (setSigma_wk_aux σ A B)) δ).fst).val :=
  setTm_wk_val_ext σ _ _ (fun δ ↦ (congrFun (setTyFn_wk σ A) δ).symm) fun δ ↦ by
    rw [setTmFn_mkSetTm, setTmFn_mkSetTm, setTmFn_cast, setTmFn_wk]
    exact sigma_fst_of_heq (congrFun (setTyFn_wk σ A) δ) (setLiftSub_ty σ A B δ)
      ((cast_heq _ _).trans (cast_heq _ _))

/-- Dependent sum (`Σ`) structure on `setNaturalModel`. -/
noncomputable def setSigmaStructure : (setNaturalModel.{v}).SigmaStructure where
  sigma A B := mkSetTy fun γ ↦ Σ a : setTyFn A γ, setTyFn B (setMkExt A γ a)
  sigma_wk σ A B := setSigma_wk_aux σ A B
  equiv A B :=
    let M := setNaturalModel.{v}
    let S := mkSetTy fun γ ↦ Σ a : setTyFn A γ, setTyFn B (setMkExt A γ a)
    let toF (p : M.Tm _ S) : Σ a : M.Tm _ A, M.Tm _ (M.wkTy (M.sec a) B) :=
      let fstTm := mkSetTm A fun γ ↦ (setTmFn p γ).fst
      ⟨fstTm, mkSetTm _ fun γ ↦ cast ((congrFun (setTyFn_wk (M.sec fstTm) B) γ).trans
        (congrArg (setTyFn B) (setSec_apply fstTm γ))).symm (setTmFn p γ).snd⟩
    let invF (ab : Σ a : M.Tm _ A, M.Tm _ (M.wkTy (M.sec a) B)) : M.Tm _ S :=
      mkSetTm _ fun γ ↦ ⟨setTmFn ab.fst γ, cast ((congrFun (setTyFn_wk (M.sec ab.fst) B) γ).trans
        (congrArg (setTyFn B) (setSec_apply ab.fst γ))) (setTmFn ab.snd γ)⟩
    { toFun := toF
      invFun := invF
      left_inv := fun p ↦ Tm.ext <| setTm_val_ext rfl fun γ ↦ by
        change cast _ (⟨(setTmFn p γ).fst, cast _ (cast _ (setTmFn p γ).snd)⟩ :
          Σ a : setTyFn A γ, setTyFn B (setMkExt A γ a)) = setTmFn p γ
        exact eq_of_heq ((cast_heq _ _).trans (heq_of_eq (sigma_mk_eq rfl (eq_of_heq
          ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)))))))
      right_inv := fun ⟨a, b⟩ ↦ by
        have h1 : (toF (invF ⟨a, b⟩)).fst = a := Tm.ext (setTm_val_ext rfl fun _ ↦ rfl)
        exact setSigmaTm_ext h1 (setTm_val_ext (congrArg (fun x ↦ M.wkTy (M.sec x) B) h1)
          fun γ ↦ by
            change cast _ (cast _ (cast _ (setTmFn b γ))) = setTmFn b γ
            exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)))) }
  fst_wk_val σ A B p := setSigma_fst_wk_aux σ A B p
  snd_wk_val σ A B p := by
    let M := setNaturalModel.{v}
    let p' := (p.wk σ).cast (setSigma_wk_aux σ A B)
    let fst₁ := mkSetTm A fun γ ↦ (setTmFn p γ).fst
    let fst₂ := mkSetTm (M.wkTy σ A) fun δ ↦ (setTmFn p' δ).fst
    have hfst : fst₁.wk σ = fst₂ := Tm.ext (setSigma_fst_wk_aux σ A B p)
    refine setTm_wk_val_ext σ _ _ (fun δ ↦ by
      have h := congrFun (congrArg setTyFn ((M.wkTy_sec_liftSub σ fst₁ B).trans (by rw [hfst]))) δ
      rw [setTyFn_wk] at h
      exact h) fun δ ↦ ?_
    dsimp only [Equiv.coe_fn_mk]
    change cast _ (cast _ (setTmFn p (σ δ)).snd) = cast _ (setTmFn p' δ).snd
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ((sigma_snd_of_heq
      (congrFun (setTyFn_wk σ A) δ) (setLiftSub_ty σ A B δ)
      (setTmFn_cast_wk_heq σ (setSigma_wk_aux σ A B) p δ).symm).trans (cast_heq _ _).symm)))

/-- Fiberwise characterization of dependent sums in `setNaturalModel`. -/
@[simp] lemma setTyFn_sigma {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ)
    (B : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ A)) (γ : Γ) :
    setTyFn (setSigmaStructure.sigma A B) γ = Σ a : setTyFn A γ, setTyFn B (setMkExt A γ a) := by
  rfl

/-- Pointwise evaluation of `setSigmaStructure.fst`. -/
lemma setTmFn_sigma_fst {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    {B : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ A)}
    (p : (setNaturalModel.{v}).Tm Γ (setSigmaStructure.sigma A B)) (γ : Γ) :
    setTmFn (setSigmaStructure.fst p) γ =
      (cast (setTyFn_sigma A B γ) (setTmFn p γ)).fst := by rfl

/-- Pointwise evaluation of `setSigmaStructure.snd` (heterogeneous equality). -/
lemma setTmFn_sigma_snd_heq {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    {B : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ A)}
    (p : (setNaturalModel.{v}).Tm Γ (setSigmaStructure.sigma A B)) (γ : Γ) :
    HEq (setTmFn (setSigmaStructure.snd p) γ)
      (cast (setTyFn_sigma A B γ) (setTmFn p γ)).snd := by
  change HEq (cast _ (setTmFn p γ).snd) (setTmFn p γ).snd
  exact cast_heq _ _

private lemma eq_iff_cast_eq {α β : Type (v + 1)} (e : α = β) (x y : α) :
    (x = y) = (cast e x = cast e y) := by
  subst e
  rfl

/-- Formation and reflexivity for propositional equality (`ULift (PLift (a = b))`) on
`setNaturalModel`. -/
noncomputable def setIdFormation : (setNaturalModel.{v}).IdFormation where
  idTy _ a b := mkSetTy fun γ ↦ ULift.{v + 1, 0} (PLift (setTmFn a γ = setTmFn b γ))
  idTy_wk σ _ a b := setTy_ext fun δ ↦ by
    rw [setTyFn_wk, setTyFn_mkSetTy, setTyFn_mkSetTy, setTmFn_wk, setTmFn_wk]
    exact congrArg (ULift.{v + 1, 0} ∘ PLift) (eq_iff_cast_eq _ _ _)
  refl _ := mkSetTm _ fun _ ↦ ULift.up (PLift.up rfl)
  refl_wk_val σ _ a := setTm_wk_val_ext σ _ _ (fun δ ↦ by
      rw [setTyFn_mkSetTy, setTyFn_mkSetTy, setTmFn_wk]
      exact congrArg (ULift.{v + 1, 0} ∘ PLift) (eq_iff_cast_eq _ _ _))
    fun _ ↦ @Subsingleton.elim _ (by
      rw [setTyFn_mkSetTy]
      infer_instance) _ _

private lemma setIdForm_fiber_subsingleton {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    (x y : (setNaturalModel.{v}).Tm Γ A) (γ : Γ) :
    Subsingleton (setTyFn (setIdFormation.idTy A x y) γ) := by
  change Subsingleton (setTyFn (mkSetTy fun γ' ↦
    ULift.{v + 1, 0} (PLift (setTmFn x γ' = setTmFn y γ'))) γ)
  rw [setTyFn_mkSetTy]
  infer_instance

/-- Intensional-interface Martin-Löf identity structure on `setNaturalModel` (satisfying UIP and
equality reflection). -/
noncomputable def setIdStructure : (setNaturalModel.{v}).IdStructure where
  toIdFormation := setIdFormation.{v}
  indId {Γ} {A} a P d x p := mkSetTm _ fun γ ↦
    let M := setNaturalModel.{v}
    have hsec : setIdFormation.basedSub a a (setIdFormation.refl a) γ =
        setIdFormation.basedSub a x p γ := by
      have hp (y : M.Tm Γ A) (q : M.Tm Γ (setIdFormation.idTy A a y)) :
          setExtBase (setIdFormation.basedSub a y q γ) = setMkExt A γ (setTmFn y γ) :=
        (ConcreteCategory.congr_hom (setIdFormation.basedSub_proj a y q) γ).trans (setSec_apply y γ)
      exact sigma_mk_eq ((hp a _).trans ((congrArg (setMkExt A γ) (setTmFn p γ).down.down).trans
        (hp x p).symm)) (@Subsingleton.elim _ (setIdForm_fiber_subsingleton _ _ _) _ _)
    cast (by
      rw [setTyFn_wk, setTyFn_wk]
      exact congrArg (setTyFn P) hsec) (setTmFn d γ)
  indId_refl _ _ _ := Tm.ext <| setTm_val_ext rfl fun _ ↦ rfl
  indId_wk_val {Δ Γ} σ {A} a P d x p := by
    let M := setNaturalModel.{v}
    refine setTm_wk_val_ext σ _ _ (fun δ ↦ by
      have h := congrFun (congrArg setTyFn (M.wkTy_eq_of_comp_eq
        (setIdFormation.basedSub_liftBasedCtx σ a x p).symm P)) δ
      rw [setTyFn_wk] at h
      exact h) fun δ ↦ ?_
    change cast _ (cast _ (setTmFn d (σ δ))) = cast _ (setTmFn ((d.wk σ).cast _) δ)
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
      ((setTmFn_cast_wk_heq σ _ d δ).trans (cast_heq _ _).symm)))

/-- Fiberwise characterization of identity types in `setNaturalModel`. -/
@[simp] lemma setTyFn_idTy {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ)
    (a b : (setNaturalModel.{v}).Tm Γ A) (γ : Γ) :
    setTyFn (setIdStructure.idTy A a b) γ =
      ULift.{v + 1, 0} (PLift (setTmFn a γ = setTmFn b γ)) := by rfl

/-- Every fiber of `setIdStructure.idTy` is a `Subsingleton`. -/
lemma setId_fiber_subsingleton {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    (x y : (setNaturalModel.{v}).Tm Γ A) (γ : Γ) :
    Subsingleton (setTyFn (setIdStructure.idTy A x y) γ) := by
  rw [setTyFn_idTy]
  infer_instance

/-- UIP on `setNaturalModel`: any identity type `x =_A y` has at most one semantic term. -/
lemma setId_subsingleton {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    (x y : (setNaturalModel.{v}).Tm Γ A) :
    Subsingleton ((setNaturalModel.{v}).Tm Γ (setIdStructure.idTy A x y)) :=
  ⟨fun _ _ ↦ (setTmEquiv Γ _).injective <| funext fun γ ↦
    @Subsingleton.elim _ (setId_fiber_subsingleton x y γ) _ _⟩

/-- Reflection of semantic identifications in `setNaturalModel`. -/
lemma setId_eq_of_tm {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    {x y : (setNaturalModel.{v}).Tm Γ A}
    (p : (setNaturalModel.{v}).Tm Γ (setIdStructure.idTy A x y)) : x = y :=
  (setTmEquiv Γ A).injective <| funext fun γ ↦ (setTmFn p γ).down.down

private lemma setIsContr_of_subsingleton {Δ : Type (v + 1)} {B : (setNaturalModel.{v}).Ty Δ}
    (hsub : ∀ δ, Subsingleton (setTyFn B δ)) (b : (setNaturalModel.{v}).Tm Δ B) :
    Nonempty ((setNaturalModel.{v}).Tm Δ
      (isContrTy setPiStructure setSigmaStructure setIdStructure B)) := by
  let M := setNaturalModel.{v}
  let σ := M.liftSub (M.sec b) (M.wkTy (M.proj Δ B) B)
  let T := M.wkTy σ (M.wkTy (M.proj (M.ext Δ B) (M.wkTy (M.proj Δ B) B)) (M.wkTy (M.proj Δ B) B))
  let x := ((M.var Δ B).wk (M.proj (M.ext Δ B) (M.wkTy (M.proj Δ B) B))).wk σ
  let y := (M.var (M.ext Δ B) (M.wkTy (M.proj Δ B) B)).wk σ
  let hpf : M.Tm _ (setIdStructure.idTy T x y) :=
    mkSetTm (setIdStructure.idTy T x y) fun p ↦ ULift.up (PLift.up (@Subsingleton.elim _ (by
      change Subsingleton (setTyFn T p)
      dsimp only [T]
      rw [setTyFn_wk, setTyFn_wk, setTyFn_wk]
      exact hsub _) _ _))
  exact ⟨setSigmaStructure.pair b ((setPiStructure.lam
    (hpf.cast (setIdStructure.idTy_wk σ _ _ _).symm)).cast
    (setPiStructure.pi_wk (M.sec b) (M.wkTy (M.proj Δ B) B) _).symm)⟩

/-- Internal 0-truncation (`isSetTy`) holds for every type `A` in `setNaturalModel`
(linking `setId_subsingleton` to `UnivalentUniverse.isSetTy`). -/
theorem setId_isSetTy {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ) :
    Nonempty ((setNaturalModel.{v}).Tm Γ
      (isSetTy setPiStructure setSigmaStructure setIdStructure A)) := by
  let M := setNaturalModel.{v}
  let π := setPiStructure.{v}
  let ς := setSigmaStructure.{v}
  let ι := setIdStructure.{v}
  refine ⟨π.lam <| π.lam <| π.lam <| π.lam ?_⟩
  let I := ι.idTy (M.wkTy (M.proj (M.ext Γ A) (M.wkTy (M.proj Γ A) A))
    (M.wkTy (M.proj Γ A) A)) ((M.var Γ A).wk _) (M.var (M.ext Γ A) _)
  let P := M.wkTy (M.proj _ I) I
  let pVar := (M.var _ I).wk (M.proj _ P)
  let qVar := M.var _ P
  let α : M.Tm _ (ι.idTy (M.wkTy (M.proj _ P) P) pVar qVar) :=
    mkSetTm _ fun δ ↦ ULift.up (PLift.up (@Subsingleton.elim _
      (by
        change Subsingleton (setTyFn (M.wkTy _ (M.wkTy _ I)) δ)
        rw [setTyFn_wk, setTyFn_wk]
        exact setId_fiber_subsingleton _ _ _) _ _))
  exact (setIsContr_of_subsingleton (fun δ ↦ setId_fiber_subsingleton pVar qVar δ) α).some

/-- Every fiber of `htpyPi` in `setNaturalModel` is a `Subsingleton`. -/
lemma setHtpyPi_subsingleton {Δ : Type (v + 1)} {S₀ : (setNaturalModel.{v}).Ty Δ}
    {B₀ : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Δ S₀)}
    (u₀ v₀ : (setNaturalModel.{v}).Tm Δ (setPiStructure.pi S₀ B₀)) (δ : Δ) :
    Subsingleton (setTyFn (htpyPi setPiStructure setIdStructure u₀ v₀) δ) := by
  change Subsingleton (setTyFn (setPiStructure.pi S₀ (setIdStructure.idTy _
    (setPiStructure.app u₀) (setPiStructure.app v₀))) δ)
  rw [setTyFn_pi]
  exact ⟨fun _ _ ↦ funext fun _ ↦ @Subsingleton.elim _ (setId_fiber_subsingleton _ _ _) _ _⟩

/-- Non-degenerate witness of function extensionality (`HasFunExt`) on `setNaturalModel`. -/
theorem hasFunExt_setNaturalModel :
    (setNaturalModel.{v}).HasFunExt setPiStructure setSigmaStructure setIdStructure := by
  intro Γ A B f g
  let M := setNaturalModel.{v}
  let π := setPiStructure.{v}
  let ς := setSigmaStructure.{v}
  let ι := setIdStructure.{v}
  let inv : M.Tm Γ (π.arr (htpyPi π ι f g) (ι.idTy (π.pi A B) f g)) :=
    mkSetArr (htpyPi π ι f g) (ι.idTy (π.pi A B) f g) fun _ H ↦
      ULift.up <| PLift.up <| funext fun a ↦ (H a).down.down
  exact ⟨isEquivOfStrictInv π ς ι (htpyEq π ι f g) inv
    (setArr_ext fun γ _ ↦ @Subsingleton.elim _ (setHtpyPi_subsingleton f g γ) _ _)
    (setArr_ext fun γ _ ↦ @Subsingleton.elim _ (setId_fiber_subsingleton f g γ) _ _)⟩

end SetModel

section SetBaseConnectives

private lemma setSec_liftSubEq_ty {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {A : (setNaturalModel.{v}).Ty Γ} {B : (setNaturalModel.{v}).Ty Δ}
    (h : (setNaturalModel.{v}).wkTy σ A = B) (a : (setNaturalModel.{v}).Tm Γ A)
    (P : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ A)) (δ : Δ) :
    setTyFn ((setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).sec a) P) (σ δ) =
      setTyFn ((setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).sec ((a.wk σ).cast h))
        ((setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).liftSubEq σ h) P)) δ := by
  have h1 := congrFun (congrArg setTyFn ((setNaturalModel.{v}).wkTy_eq_of_comp_eq
    ((setNaturalModel.{v}).sec_liftSubEq σ h a ((a.wk σ).cast h) rfl).symm P)) δ
  rw [setTyFn_wk] at h1
  exact h1

/-- Empty type (`𝟎`) structure on `setNaturalModel`, realized fiberwise by `PEmpty`. -/
noncomputable def setEmptyStructure : (setNaturalModel.{v}).EmptyStructure where
  emptyTy _ := mkSetTy fun _ ↦ PEmpty.{v + 2}
  emptyTy_wk _ := rfl
  indEmpty _ e := mkSetTm _ fun γ ↦ PEmpty.elim (setTmFn e γ)
  indEmpty_wk_val σ P e := setTm_wk_val_ext σ _ _ (setSec_liftSubEq_ty σ rfl e P)
    fun δ ↦ PEmpty.elim (setTmFn e (σ δ))

/-- Fiberwise characterization of `setEmptyStructure.emptyTy`. -/
@[simp] lemma setTyFn_emptyTy (Γ : Type (v + 1)) (γ : Γ) :
    setTyFn (setEmptyStructure.{v}.emptyTy Γ) γ = PEmpty.{v + 2} := by rfl

/-- Non-degeneracy of `setEmptyStructure`: the empty type has no closed terms over `PUnit`. -/
theorem isEmpty_setEmptyStructure_tm : IsEmpty ((setNaturalModel.{v}).Tm PUnit.{v + 2}
    (setEmptyStructure.{v}.emptyTy PUnit.{v + 2})) :=
  ⟨fun e ↦ PEmpty.elim (setTmFn e PUnit.unit)⟩

/-- Unit type (`𝟏`) structure on `setNaturalModel`, realized fiberwise by `PUnit`. -/
noncomputable def setUnitStructure : (setNaturalModel.{v}).UnitStructure where
  unitTy _ := mkSetTy fun _ ↦ PUnit.{v + 2}
  unitTy_wk _ := rfl
  star _ := mkSetTm _ fun _ ↦ PUnit.unit
  subsingleton_tm Γ := ⟨fun _ _ ↦ (setTmEquiv Γ _).injective <| funext fun _ ↦ rfl⟩

/-- Fiberwise characterization of `setUnitStructure.unitTy`. -/
@[simp] lemma setTyFn_unitTy (Γ : Type (v + 1)) (γ : Γ) :
    setTyFn (setUnitStructure.{v}.unitTy Γ) γ = PUnit.{v + 2} := by rfl

private noncomputable def setBoolFormation : (setNaturalModel.{v}).BoolFormation where
  boolTy _ := mkSetTy fun _ ↦ ULift.{v + 1, 0} Bool
  boolTy_wk _ := rfl
  btrue _ := mkSetTm _ fun _ ↦ ULift.up true
  bfalse _ := mkSetTm _ fun _ ↦ ULift.up false
  btrue_wk_val _ := rfl
  bfalse_wk_val _ := rfl

private noncomputable def setBoolElim {Γ : Type (v + 1)}
    (P : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ (setBoolFormation.boolTy Γ)))
    (pt : (setNaturalModel.{v}).Tm Γ
      ((setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).sec (setBoolFormation.btrue Γ)) P))
    (pf : (setNaturalModel.{v}).Tm Γ
      ((setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).sec (setBoolFormation.bfalse Γ)) P))
    (b : (setNaturalModel.{v}).Tm Γ (setBoolFormation.boolTy Γ)) (γ : Γ) :
    setTyFn ((setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).sec b) P) γ :=
  match h : (setTmFn b γ).down with
  | true => cast (by
      rw [setTyFn_wk, setTyFn_wk]
      refine congrArg (setTyFn P) ?_
      rw [setSec_apply, setSec_apply]
      exact sigma_mk_eq rfl (ULift.ext h.symm)) (setTmFn pt γ)
  | false => cast (by
      rw [setTyFn_wk, setTyFn_wk]
      refine congrArg (setTyFn P) ?_
      rw [setSec_apply, setSec_apply]
      exact sigma_mk_eq rfl (ULift.ext h.symm)) (setTmFn pf γ)

/-- Boolean type (`𝟐`) structure on `setNaturalModel`, realized fiberwise by `ULift Bool`. -/
noncomputable def setBoolStructure : (setNaturalModel.{v}).BoolStructure where
  toBoolFormation := setBoolFormation.{v}
  indBool P pt pf b := mkSetTm _ (setBoolElim P pt pf b)
  indBool_btrue _ _ _ := Tm.ext (setTm_val_ext rfl fun _ ↦ rfl)
  indBool_bfalse _ _ _ := Tm.ext (setTm_val_ext rfl fun _ ↦ rfl)
  indBool_wk_val {Δ Γ} σ P pt pf b := by
    let M := setNaturalModel.{v}
    let b' : M.Tm Δ (setBoolFormation.boolTy Δ) := (b.wk σ).cast (setBoolFormation.boolTy_wk σ)
    have hsec : M.sec b' ≫ setBoolFormation.liftBoolCtx σ = σ ≫ M.sec b := M.ext_hom
      (by rw [Category.assoc, setBoolFormation.liftBoolCtx_proj, ← Category.assoc, M.sec_proj,
        Category.id_comp, Category.assoc, M.sec_proj, Category.comp_id])
      (by
        rw [Functor.map_comp, Category.assoc, setBoolFormation.liftBoolCtx_var_val, M.sec_var_val,
          Functor.map_comp, Category.assoc, M.sec_var_val]
        rfl)
    refine setTm_wk_val_ext σ _ _ (fun δ ↦ by
      have h := congrFun (congrArg setTyFn (M.wkTy_eq_of_comp_eq hsec.symm P)) δ
      rw [setTyFn_wk] at h
      exact h) fun δ ↦ ?_
    change cast _ (setBoolElim P pt pf b (σ δ)) = setBoolElim _ _ _ b' δ
    dsimp only [setBoolElim]
    have hbv : (setTmFn b' δ).down = (setTmFn b (σ δ)).down :=
      congrArg ULift.down ((setTmFn_wk σ b δ).trans (cast_eq _ _))
    split <;> split <;> rename_i h1 h2
    · exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
        ((setTmFn_cast_wk_heq σ _ pt δ).trans (cast_heq _ _).symm)))
    · exact Bool.noConfusion (h1.symm.trans (hbv.symm.trans h2))
    · exact Bool.noConfusion (h2.symm.trans (hbv.trans h1))
    · exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
        ((setTmFn_cast_wk_heq σ _ pf δ).trans (cast_heq _ _).symm)))

/-- Fiberwise characterization of `setBoolStructure.boolTy`. -/
@[simp] lemma setTyFn_boolTy (Γ : Type (v + 1)) (γ : Γ) :
    setTyFn (setBoolStructure.{v}.boolTy Γ) γ = ULift.{v + 1, 0} Bool := by rfl

/-- Pointwise evaluation of `setBoolStructure.btrue`. -/
lemma setTmFn_btrue (Γ : Type (v + 1)) (γ : Γ) :
    cast (setTyFn_boolTy Γ γ) (setTmFn (setBoolStructure.{v}.btrue Γ) γ) = ULift.up true := by rfl

/-- Pointwise evaluation of `setBoolStructure.bfalse`. -/
lemma setTmFn_bfalse (Γ : Type (v + 1)) (γ : Γ) :
    cast (setTyFn_boolTy Γ γ) (setTmFn (setBoolStructure.{v}.bfalse Γ) γ) = ULift.up false := by
  rfl

/-- Non-degeneracy of `setBoolStructure`: `btrue` and `bfalse` are distinct over `PUnit`. -/
theorem setBoolStructure_btrue_ne_bfalse :
    setBoolStructure.{v}.btrue PUnit.{v + 2} ≠ setBoolStructure.{v}.bfalse PUnit.{v + 2} := fun h ↦
  Bool.noConfusion (congrArg (fun t : (setNaturalModel.{v}).Tm PUnit.{v + 2}
    (mkSetTy fun _ ↦ ULift.{v + 1, 0} Bool) ↦ (setTmFn t PUnit.unit).down) h)

private lemma sum_eq_of_eq {A₁ A₂ B₁ B₂ : Type (v + 1)} (eA : A₁ = A₂) (eB : B₁ = B₂) :
    (A₁ ⊕ B₁) = (A₂ ⊕ B₂) := by
  subst eA eB
  rfl

private lemma sum_inl_heq {A₁ A₂ B₁ B₂ : Type (v + 1)} (eA : A₁ = A₂) (eB : B₁ = B₂)
    {a₁ : A₁} {a₂ : A₂} (ha : HEq a₁ a₂) : HEq (Sum.inl (β := B₁) a₁) (Sum.inl (β := B₂) a₂) := by
  subst eA eB
  cases eq_of_heq ha
  rfl

private lemma sum_inr_heq {A₁ A₂ B₁ B₂ : Type (v + 1)} (eA : A₁ = A₂) (eB : B₁ = B₂)
    {b₁ : B₁} {b₂ : B₂} (hb : HEq b₁ b₂) : HEq (Sum.inr (α := A₁) b₁) (Sum.inr (α := A₂) b₂) := by
  subst eA eB
  cases eq_of_heq hb
  rfl

private noncomputable def setCoprodFormation : (setNaturalModel.{v}).CoprodFormation where
  coprod A B := mkSetTy fun γ ↦ setTyFn A γ ⊕ setTyFn B γ
  coprod_wk σ A B := setTy_ext fun δ ↦ by
    rw [setTyFn_wk]
    exact sum_eq_of_eq (congrFun (setTyFn_wk σ A) δ).symm (congrFun (setTyFn_wk σ B) δ).symm
  inl {_ _} _ a := mkSetTm _ fun γ ↦ Sum.inl (setTmFn a γ)
  inr {_} _ {_} b := mkSetTm _ fun γ ↦ Sum.inr (setTmFn b γ)
  inl_wk_val {_ _} σ {A} B a := setTm_wk_val_ext σ _ _
    (fun δ ↦ sum_eq_of_eq (congrFun (setTyFn_wk σ A) δ).symm (congrFun (setTyFn_wk σ B) δ).symm)
    fun δ ↦ by
      change cast _ (Sum.inl (setTmFn a (σ δ))) = Sum.inl (setTmFn (a.wk σ) δ)
      rw [setTmFn_wk]
      exact eq_of_heq ((cast_heq _ _).trans (sum_inl_heq (congrFun (setTyFn_wk σ A) δ).symm
        (congrFun (setTyFn_wk σ B) δ).symm (cast_heq _ _).symm))
  inr_wk_val {_ _} σ A {B} b := setTm_wk_val_ext σ _ _
    (fun δ ↦ sum_eq_of_eq (congrFun (setTyFn_wk σ A) δ).symm (congrFun (setTyFn_wk σ B) δ).symm)
    fun δ ↦ by
      change cast _ (Sum.inr (setTmFn b (σ δ))) = Sum.inr (setTmFn (b.wk σ) δ)
      rw [setTmFn_wk]
      exact eq_of_heq ((cast_heq _ _).trans (sum_inr_heq (congrFun (setTyFn_wk σ A) δ).symm
        (congrFun (setTyFn_wk σ B) δ).symm (cast_heq _ _).symm))

private lemma setCoprod_inlSub_apply {Γ : Type (v + 1)} (A B : (setNaturalModel.{v}).Ty Γ)
    (γ : Γ) (a : setTyFn A γ) :
    setCoprodFormation.inlSub A B (setMkExt A γ a) =
      setMkExt (setCoprodFormation.coprod A B) γ (Sum.inl a) := by
  let M := setNaturalModel.{v}
  let κ := setCoprodFormation.{v}
  refine (setCons_apply (M.proj Γ A) ((κ.inl (M.wkTy (M.proj Γ A) B) (M.var Γ A)).cast
    (κ.coprod_wk _ _ _).symm) (setMkExt A γ a)).trans (sigma_mk_eq rfl (eq_of_heq ?_))
  refine (cast_heq _ _).trans ((heq_of_eq (setTmFn_cast (κ.coprod_wk (M.proj Γ A) A B).symm _ _))
    |>.trans ((cast_heq _ _).trans ?_))
  change HEq (Sum.inl (setTmFn (M.var Γ A) (setMkExt A γ a))) (Sum.inl a)
  rw [setTmFn_var]
  exact sum_inl_heq (congrFun (setTyFn_wk (M.proj Γ A) A) _)
    (congrFun (setTyFn_wk (M.proj Γ A) B) _) (cast_heq _ _)

private lemma setCoprod_inrSub_apply {Γ : Type (v + 1)} (A B : (setNaturalModel.{v}).Ty Γ)
    (γ : Γ) (b : setTyFn B γ) :
    setCoprodFormation.inrSub A B (setMkExt B γ b) =
      setMkExt (setCoprodFormation.coprod A B) γ (Sum.inr b) := by
  let M := setNaturalModel.{v}
  let κ := setCoprodFormation.{v}
  refine (setCons_apply (M.proj Γ B) ((κ.inr (M.wkTy (M.proj Γ B) A) (M.var Γ B)).cast
    (κ.coprod_wk _ _ _).symm) (setMkExt B γ b)).trans (sigma_mk_eq rfl (eq_of_heq ?_))
  refine (cast_heq _ _).trans ((heq_of_eq (setTmFn_cast (κ.coprod_wk (M.proj Γ B) A B).symm _ _))
    |>.trans ((cast_heq _ _).trans ?_))
  change HEq (Sum.inr (setTmFn (M.var Γ B) (setMkExt B γ b))) (Sum.inr b)
  rw [setTmFn_var]
  exact sum_inr_heq (congrFun (setTyFn_wk (M.proj Γ B) A) _)
    (congrFun (setTyFn_wk (M.proj Γ B) B) _) (cast_heq _ _)

private noncomputable def setCoprodElim {Γ : Type (v + 1)} {A B : (setNaturalModel.{v}).Ty Γ}
    (P : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ (setCoprodFormation.coprod A B)))
    (pl : (setNaturalModel.{v}).Tm ((setNaturalModel.{v}).ext Γ A)
      ((setNaturalModel.{v}).wkTy (setCoprodFormation.inlSub A B) P))
    (pr : (setNaturalModel.{v}).Tm ((setNaturalModel.{v}).ext Γ B)
      ((setNaturalModel.{v}).wkTy (setCoprodFormation.inrSub A B) P))
    (s : (setNaturalModel.{v}).Tm Γ (setCoprodFormation.coprod A B)) (γ : Γ) :
    setTyFn ((setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).sec s) P) γ :=
  match hs : setTmFn s γ with
  | Sum.inl a =>
    cast (by
        rw [setTyFn_wk, setTyFn_wk]
        exact congrArg (setTyFn P) <|
          (setCoprod_inlSub_apply A B γ a).trans (by rw [setSec_apply, hs]))
      (setTmFn pl (setMkExt A γ a))
  | Sum.inr b =>
    cast (by
        rw [setTyFn_wk, setTyFn_wk]
        exact congrArg (setTyFn P) <|
          (setCoprod_inrSub_apply A B γ b).trans (by rw [setSec_apply, hs]))
      (setTmFn pr (setMkExt B γ b))

/-- Binary coproduct (`A + B`) structure on `setNaturalModel`, realized fiberwise by `Sum`. -/
noncomputable def setCoprodStructure : (setNaturalModel.{v}).CoprodStructure where
  toCoprodFormation := setCoprodFormation.{v}
  indCoprod P pl pr s := mkSetTm _ (setCoprodElim P pl pr s)
  indCoprod_inl_val {Γ} {A B} P pl pr a := (setTm_wk_val_ext (setNaturalModel.{v}.sec a)
    (t₁ := pl) (t₂ := mkSetTm _ (setCoprodElim P pl pr (setCoprodFormation.inl B a)))
    (fun γ ↦ by
      rw [setTyFn_wk, setTyFn_wk, setSec_apply]
      exact congrArg (setTyFn P) ((setCoprod_inlSub_apply A B γ (setTmFn a γ)).trans
        (setSec_apply (setCoprodFormation.inl B a) γ).symm))
    fun γ ↦ by
      change cast _ (setTmFn pl (setNaturalModel.sec a γ)) = cast _ (setTmFn pl (setMkExt A γ _))
      exact eq_of_heq ((cast_heq _ _).trans ((heq_of_eq_arg (setTmFn pl) (setSec_apply a γ)).trans
        (cast_heq _ _).symm))).symm
  indCoprod_inr_val {Γ} {A B} P pl pr b := (setTm_wk_val_ext (setNaturalModel.{v}.sec b)
    (t₁ := pr) (t₂ := mkSetTm _ (setCoprodElim P pl pr (setCoprodFormation.inr A b)))
    (fun γ ↦ by
      rw [setTyFn_wk, setTyFn_wk, setSec_apply]
      exact congrArg (setTyFn P) ((setCoprod_inrSub_apply A B γ (setTmFn b γ)).trans
        (setSec_apply (setCoprodFormation.inr A b) γ).symm))
    fun γ ↦ by
      change cast _ (setTmFn pr (setNaturalModel.sec b γ)) = cast _ (setTmFn pr (setMkExt B γ _))
      exact eq_of_heq ((cast_heq _ _).trans ((heq_of_eq_arg (setTmFn pr) (setSec_apply b γ)).trans
        (cast_heq _ _).symm))).symm
  indCoprod_wk_val {Δ Γ} σ {A B} P pl pr s := by
    let M := setNaturalModel.{v}
    let κ := setCoprodFormation.{v}
    let s' := (s.wk σ).cast (κ.coprod_wk σ A B)
    refine setTm_wk_val_ext σ _ _ (setSec_liftSubEq_ty σ (κ.coprod_wk σ A B) s P) fun δ ↦ ?_
    have hSum : ∀ {A₁ A₂ B₁ B₂ : Type (v + 1)} (eA : A₁ = A₂) (eB : B₁ = B₂)
        {x₁ : A₁ ⊕ B₁} {x₂ : A₂ ⊕ B₂}, HEq x₁ x₂ →
        (∀ a₁ a₂, x₁ = Sum.inl a₁ → x₂ = Sum.inl a₂ → a₁ = cast eA.symm a₂) ∧
        (∀ b₁ b₂, x₁ = Sum.inr b₁ → x₂ = Sum.inr b₂ → b₁ = cast eB.symm b₂) ∧
        (∀ a₁ b₂, x₁ = Sum.inl a₁ → x₂ = Sum.inr b₂ → False) ∧
        (∀ b₁ a₂, x₁ = Sum.inr b₁ → x₂ = Sum.inl a₂ → False) := by
      rintro _ _ _ _ rfl rfl _ _ hx
      cases eq_of_heq hx
      exact ⟨fun _ _ h₁ h₂ ↦ Sum.inl.inj (h₁.symm.trans h₂), fun _ _ h₁ h₂ ↦ Sum.inr.inj
        (h₁.symm.trans h₂), fun _ _ h₁ h₂ ↦ Sum.inl_ne_inr (h₁.symm.trans h₂),
        fun _ _ h₁ h₂ ↦ Sum.inr_ne_inl (h₁.symm.trans h₂)⟩
    have hS := hSum (congrFun (setTyFn_wk σ A) δ).symm (congrFun (setTyFn_wk σ B) δ).symm
      (setTmFn_cast_wk_heq σ (κ.coprod_wk σ A B) s δ)
    change cast _ (setCoprodElim P pl pr s (σ δ)) = setCoprodElim _ _ _ s' δ
    dsimp only [setCoprodElim]
    split <;> split <;> rename_i x1 h1 x2 h2
    · refine eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ((heq_of_eq_arg (setTmFn pl) ?_)
        |>.trans ((setTmFn_cast_wk_heq (M.liftSub σ A) _ pl (setMkExt _ δ x2)).trans
          (cast_heq _ _).symm))))
      rw [setLiftSub_apply]
      exact congrArg (setMkExt A (σ δ)) (hS.left _ _ h1 h2)
    · exact False.elim (hS.right.right.left _ _ h1 h2)
    · exact False.elim (hS.right.right.right _ _ h1 h2)
    · refine eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ((heq_of_eq_arg (setTmFn pr) ?_)
        |>.trans ((setTmFn_cast_wk_heq (M.liftSub σ B) _ pr (setMkExt _ δ x2)).trans
          (cast_heq _ _).symm))))
      rw [setLiftSub_apply]
      exact congrArg (setMkExt B (σ δ)) (hS.right.left _ _ h1 h2)

/-- Fiberwise characterization of `setCoprodStructure.coprod`. -/
@[simp] lemma setTyFn_coprod {Γ : Type (v + 1)} (A B : (setNaturalModel.{v}).Ty Γ) (γ : Γ) :
    setTyFn (setCoprodStructure.coprod A B) γ = (setTyFn A γ ⊕ setTyFn B γ) := by rfl

/-- Pointwise evaluation of `setCoprodStructure.inl`. -/
lemma setTmFn_inl {Γ : Type (v + 1)} {A : (setNaturalModel.{v}).Ty Γ}
    (B : (setNaturalModel.{v}).Ty Γ) (a : (setNaturalModel.{v}).Tm Γ A) (γ : Γ) :
    cast (setTyFn_coprod A B γ) (setTmFn (setCoprodStructure.inl B a) γ) =
      Sum.inl (setTmFn a γ) := by rfl

/-- Pointwise evaluation of `setCoprodStructure.inr`. -/
lemma setTmFn_inr {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ)
    {B : (setNaturalModel.{v}).Ty Γ} (b : (setNaturalModel.{v}).Tm Γ B) (γ : Γ) :
    cast (setTyFn_coprod A B γ) (setTmFn (setCoprodStructure.inr A b) γ) =
      Sum.inr (setTmFn b γ) := by rfl

/-- Non-degeneracy of `setCoprodStructure`: `inl` and `inr` on `𝟏 + 𝟏` are distinct over `PUnit`. -/
theorem setCoprodStructure_inl_ne_inr :
    setCoprodStructure.{v}.inl (setUnitStructure.{v}.unitTy PUnit.{v + 2})
        (setUnitStructure.{v}.star PUnit.{v + 2}) ≠
      setCoprodStructure.{v}.inr (setUnitStructure.{v}.unitTy PUnit.{v + 2})
        (setUnitStructure.{v}.star PUnit.{v + 2}) := fun h ↦
  Sum.inl_ne_inr (congrArg (fun t : (setNaturalModel.{v}).Tm PUnit.{v + 2}
    (mkSetTy fun _ ↦ PUnit.{v + 2} ⊕ PUnit.{v + 2}) ↦ setTmFn t PUnit.unit) h)

private noncomputable def setNatFormation : (setNaturalModel.{v}).NatFormation where
  natTy _ := mkSetTy fun _ ↦ ULift.{v + 1, 0} ℕ
  natTy_wk _ := rfl
  zero _ := mkSetTm _ fun _ ↦ ULift.up 0
  zero_wk_val _ := rfl
  succ n := mkSetTm _ fun γ ↦ ULift.up ((setTmFn n γ).down + 1)
  succ_wk_val σ n := setTm_wk_val_ext σ _ _ (fun _ ↦ rfl) fun δ ↦ by
    change ULift.up ((setTmFn n (σ δ)).down + 1) =
      ULift.up ((setTmFn ((n.wk σ).cast rfl) δ).down + 1)
    rw [setTmFn_cast, setTmFn_wk]
    rfl

private lemma setNat_stepSuccSub_apply {Γ : Type (v + 1)}
    (P : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ (setNatFormation.natTy Γ)))
    (γ : Γ) (k : ℕ) (ih : setTyFn P (setMkExt (setNatFormation.natTy Γ) γ (ULift.up k))) :
    setNatFormation.stepSuccSub P (setMkExt P (setMkExt (setNatFormation.natTy Γ) γ (ULift.up k))
        ih) =
      setMkExt (setNatFormation.natTy Γ) γ (ULift.up (k + 1)) := by
  let M := setNaturalModel.{v}
  let ν := setNatFormation.{v}
  refine (setCons_apply (A := ν.natTy Γ) (M.proj _ P ≫ M.proj Γ (ν.natTy Γ))
    (((ν.succ ((M.var Γ (ν.natTy Γ)).cast (ν.natTy_wk _))).wk (M.proj _ P)).cast rfl)
    (setMkExt P (setMkExt (ν.natTy Γ) γ (ULift.up k)) ih)).trans (sigma_mk_eq rfl ?_)
  have h2 := setTmFn_cast_wk_heq (M.proj (M.ext Γ (ν.natTy Γ)) P) rfl
    (ν.succ ((M.var Γ (ν.natTy Γ)).cast (ν.natTy_wk _)))
    (setMkExt P (setMkExt (ν.natTy Γ) γ (ULift.up k)) ih)
  have hv : setTmFn ((M.var Γ (ν.natTy Γ)).cast (ν.natTy_wk _))
      (setMkExt (ν.natTy Γ) γ (ULift.up k)) = ULift.up k :=
    eq_of_heq ((heq_of_eq (setTmFn_cast _ _ _)).trans ((cast_heq _ _).trans
      ((heq_of_eq (setTmFn_var (ν.natTy Γ) γ (ULift.up k))).trans (cast_heq _ _))))
  exact eq_of_heq ((cast_heq _ _).trans (h2.symm.trans
    (heq_of_eq (congrArg (fun u : ULift.{v + 1, 0} ℕ ↦ ULift.up (u.down + 1)) hv))))

private noncomputable def setIndNatRec {Γ : Type (v + 1)}
    (P : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ (setNatFormation.natTy Γ)))
    (pz : (setNaturalModel.{v}).Tm Γ
      ((setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).sec (setNatFormation.zero Γ)) P))
    (ps : (setNaturalModel.{v}).Tm (setNatFormation.stepCtx P)
      ((setNaturalModel.{v}).wkTy (setNatFormation.stepSuccSub P) P)) (γ : Γ) :
    ∀ k : ℕ, setTyFn P (setMkExt (setNatFormation.natTy Γ) γ (ULift.up k))
  | 0 => cast (by
      rw [setTyFn_wk]
      exact congrArg (setTyFn P) (setSec_apply _ γ)) (setTmFn pz γ)
  | k + 1 =>
    let ih := setIndNatRec P pz ps γ k
    cast (by
        rw [setTyFn_wk]
        exact congrArg (setTyFn P) (setNat_stepSuccSub_apply P γ k ih))
      (setTmFn ps (setMkExt P (setMkExt (setNatFormation.natTy Γ) γ (ULift.up k)) ih))

/-- Natural numbers (`ℕ`) structure on `setNaturalModel`, realized fiberwise by `ULift ℕ`. -/
noncomputable def setNatStructure : (setNaturalModel.{v}).NatStructure where
  toNatFormation := setNatFormation.{v}
  indNat {Γ} P pz ps n := mkSetTm _ fun γ ↦
    cast (by
        rw [setTyFn_wk]
        exact congrArg (setTyFn P) (setSec_apply n γ).symm)
      (setIndNatRec P pz ps γ (setTmFn n γ).down)
  indNat_zero {Γ} P pz ps := Tm.ext <| setTm_val_ext rfl fun γ ↦ by
    change cast _ (cast _ (setIndNatRec P pz ps γ 0)) = setTmFn pz γ
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)))
  indNat_succ_val {Γ} P pz ps n := by
    let M := setNaturalModel.{v}
    let ind : M.Tm Γ (M.wkTy (M.sec n) P) := mkSetTm _ fun γ ↦
      cast (by
          rw [setTyFn_wk]
          exact congrArg (setTyFn P) (setSec_apply n γ).symm)
        (setIndNatRec P pz ps γ (setTmFn n γ).down)
    have hcons (γ : Γ) : M.cons (M.sec n) ind γ = setMkExt P (setMkExt (setNatFormation.natTy Γ) γ
        (ULift.up (setTmFn n γ).down)) (setIndNatRec P pz ps γ (setTmFn n γ).down) := by
      rw [setCons_apply]
      refine sigma_mk_eq (setSec_apply n γ) ?_
      change cast _ (cast _ (cast _ (setIndNatRec P pz ps γ (setTmFn n γ).down))) = _
      exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)))
    exact (setTm_wk_val_ext (M.cons (M.sec n) ind) (t₁ := ps) (t₂ := _)
      (fun γ ↦ by
        rw [setTyFn_wk, setTyFn_wk]
        exact congrArg (setTyFn P) (((congrArg (setNatFormation.stepSuccSub P) (hcons γ)).trans
          (setNat_stepSuccSub_apply P γ _ _)).trans (setSec_apply (setNatFormation.succ n) γ).symm))
      fun γ ↦ by
        change cast _ (setTmFn ps (M.cons (M.sec n) ind γ)) = cast _ (cast _ (setTmFn ps
          (setMkExt P (setMkExt (setNatFormation.natTy Γ) γ (ULift.up (setTmFn n γ).down))
            (setIndNatRec P pz ps γ (setTmFn n γ).down))))
        exact eq_of_heq ((cast_heq _ _).trans ((heq_of_eq_arg (setTmFn ps) (hcons γ)).trans
          ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))).symm
  indNat_wk_val {Δ Γ} σ P pz ps n := by
    let M := setNaturalModel.{v}
    let ν := setNatFormation.{v}
    let P' := M.wkTy (ν.liftNatCtx σ) P
    let pz' := (pz.wk σ).cast (M.wkTy_eq_of_comp_eq (ν.sec_zero_liftNatCtx σ).symm P)
    let ps' := (ps.wk (M.liftSub (ν.liftNatCtx σ) P)).cast
      (M.wkTy_eq_of_comp_eq (ν.stepSuccSub_liftNatCtx σ P).symm P)
    let n' := (n.wk σ).cast (ν.natTy_wk σ)
    refine setTm_wk_val_ext σ _ _ (setSec_liftSubEq_ty σ (ν.natTy_wk σ) n P) fun δ ↦ ?_
    have hLift (k : ℕ) : ν.liftNatCtx σ (setMkExt (ν.natTy Δ) δ (ULift.up k)) =
        setMkExt (ν.natTy Γ) (σ δ) (ULift.up k) :=
      (setLiftSubEq_apply σ (ν.natTy_wk σ) δ (ULift.up k)).trans (sigma_mk_eq rfl rfl)
    have hind : ∀ k : ℕ, HEq (setIndNatRec P pz ps (σ δ) k) (setIndNatRec P' pz' ps' δ k) := by
      intro k
      induction k with
      | zero =>
        exact (cast_heq _ _).trans ((setTmFn_cast_wk_heq σ _ pz δ).trans (cast_heq _ _).symm)
      | succ k ih =>
        refine (cast_heq _ _).trans ((HEq.trans (heq_of_eq_arg (setTmFn ps) ?_)
          (setTmFn_cast_wk_heq (M.liftSub (ν.liftNatCtx σ) P) _ ps _)).trans (cast_heq _ _).symm)
        rw [setLiftSub_apply]
        refine sigma_mk_eq (hLift k).symm ?_
        exact eq_of_heq ((cast_heq _ _).trans (ih.trans (cast_heq _ _).symm))
    have hkn : (setTmFn n (σ δ)).down = (setTmFn n' δ).down :=
      (congrArg ULift.down ((setTmFn_wk σ n δ).trans (cast_eq _ _))).symm
    change cast _ (cast _ (setIndNatRec P pz ps (σ δ) (setTmFn n (σ δ)).down)) =
      cast _ (setIndNatRec P' pz' ps' δ (setTmFn n' δ).down)
    refine eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ?_))
    rw [hkn]
    exact (hind _).trans (cast_heq _ _).symm

/-- Fiberwise characterization of `setNatStructure.natTy`. -/
@[simp] lemma setTyFn_natTy (Γ : Type (v + 1)) (γ : Γ) :
    setTyFn (setNatStructure.{v}.natTy Γ) γ = ULift.{v + 1, 0} ℕ := by rfl

/-- Pointwise evaluation of `setNatStructure.zero`. -/
lemma setTmFn_zero (Γ : Type (v + 1)) (γ : Γ) :
    cast (setTyFn_natTy Γ γ) (setTmFn (setNatStructure.{v}.zero Γ) γ) = ULift.up 0 := by rfl

/-- Pointwise evaluation of `setNatStructure.succ`. -/
lemma setTmFn_succ {Γ : Type (v + 1)}
    (n : (setNaturalModel.{v}).Tm Γ (setNatStructure.{v}.natTy Γ)) (γ : Γ) :
    cast (setTyFn_natTy Γ γ) (setTmFn (setNatStructure.{v}.succ n) γ) =
      ULift.up ((cast (setTyFn_natTy Γ γ) (setTmFn n γ)).down + 1) := by rfl

/-- Non-degeneracy of `setNatStructure`: `zero` and `succ zero` are distinct over `PUnit`. -/
theorem setNatStructure_zero_ne_succ_zero :
    setNatStructure.{v}.zero PUnit.{v + 2} ≠
      setNatStructure.{v}.succ (setNatStructure.{v}.zero PUnit.{v + 2}) := fun h ↦
  Nat.zero_ne_add_one 0 (congrArg (fun t : (setNaturalModel.{v}).Tm PUnit.{v + 2}
    (mkSetTy fun _ ↦ ULift.{v + 1, 0} ℕ) ↦ (setTmFn t PUnit.unit).down) h)

/-- The semantic unit type `𝟏` satisfies the internal proposition predicate `isPropTy`
in `setNaturalModel`. -/
theorem setUnit_isPropTy (Γ : Type (v + 1)) :
    Nonempty ((setNaturalModel.{v}).Tm Γ
      (isPropTy setPiStructure setSigmaStructure setIdStructure
        (setUnitStructure.{v}.unitTy Γ))) := by
  let M := setNaturalModel.{v}
  let π := setPiStructure.{v}
  let ι := setIdStructure.{v}
  refine ⟨π.lam <| π.lam ?_⟩
  let U := setUnitStructure.{v}.unitTy Γ
  let I := ι.idTy (M.wkTy (M.proj (M.ext Γ U) (M.wkTy (M.proj Γ U) U))
    (M.wkTy (M.proj Γ U) U)) ((M.var Γ U).wk _) (M.var (M.ext Γ U) _)
  let α : M.Tm _ I := mkSetTm _ fun δ ↦ ULift.up (PLift.up (@Subsingleton.elim _ (by
    change Subsingleton (setTyFn (M.wkTy _ (M.wkTy _ U)) δ)
    rw [setTyFn_wk, setTyFn_wk]
    dsimp only [U]
    rw [setTyFn_unitTy]
    infer_instance) _ _))
  exact (setIsContr_of_subsingleton (fun δ ↦ setId_fiber_subsingleton _ _ δ) α).some

/-- Every identity function `idFunc A` satisfies the internal contractible-map predicate
`isContrMapTy` (exercising `fiberTy`) in `setNaturalModel`. -/
theorem setIdFunc_isContrMapTy {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ) :
    Nonempty ((setNaturalModel.{v}).Tm Γ
      (isContrMapTy setPiStructure setSigmaStructure setIdStructure
        (setPiStructure.idFunc A))) := by
  let M := setNaturalModel.{v}
  let π := setPiStructure.{v}
  let ς := setSigmaStructure.{v}
  let ι := setIdStructure.{v}
  refine ⟨π.lam ?_⟩
  let A' := M.wkTy (M.proj Γ A) A
  let f' := ((π.idFunc A).wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A A)
  let b := M.var Γ A
  have hf' : f' = π.idFunc A' := π.idFunc_wk (M.proj Γ A) A
  let fib := fiberTy π ς ι f' b
  have hsub : ∀ δ, Subsingleton (setTyFn fib δ) := fun δ ↦ by
    change Subsingleton (setTyFn (ς.sigma _ _) δ)
    rw [setTyFn_sigma, hf']
    refine ⟨fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ ↦ ?_⟩
    have hpt : ∀ (a : setTyFn A' δ),
        setTyFn (ι.idTy (M.wkTy (M.proj (M.ext Γ A) A') A') (π.app (π.idFunc A'))
          (b.wk (M.proj (M.ext Γ A) A'))) (setMkExt A' δ a) → a = setTmFn b δ := fun a h ↦ by
      have heq := (cast (setTyFn_idTy _ _ _ _) h).down.down
      have hL : HEq (setTmFn (π.app (π.idFunc A')) (setMkExt A' δ a)) a := by
        change HEq (cast _ a) a
        exact cast_heq _ a
      have hR : HEq (setTmFn (b.wk (M.proj (M.ext Γ A) A')) (setMkExt A' δ a)) (setTmFn b δ) := by
        rw [setTmFn_wk]
        exact cast_heq _ (setTmFn b δ)
      exact eq_of_heq (hL.symm.trans ((heq_of_eq heq).trans hR))
    exact sigma_mk_eq ((hpt a₁ h₁).trans (hpt a₂ h₂).symm)
      (@Subsingleton.elim _ (setId_fiber_subsingleton _ _ _) _ _)
  have hfibSec : M.wkTy (M.sec b) (ι.idTy (M.wkTy (M.proj (M.ext Γ A) A') A')
      (π.app f') (b.wk (M.proj (M.ext Γ A) A'))) = ι.idTy A' b b := by
    rw [hf', ι.idTy_wk]
    refine ι.idTy_congr (M.wkTy_sec_proj b A') ?_ (M.wk_sec_proj_val b b.val)
    rw [Tm.wk_val]
    change uliftYoneda.{v + 2}.map (M.sec b) ≫ (π.app (π.lamArr A' (M.var _ A'))).val = b.val
    rw [π.app_lamArr, M.sec_var_val]
  let pt : M.Tm (M.ext Γ A) fib := ς.pair b ((ι.refl b).cast hfibSec.symm)
  exact (setIsContr_of_subsingleton hsub pt).some

/-- Every identity function `idFunc A` satisfies the internal embedding predicate `isEmbTy`
in `setNaturalModel`. -/
theorem setIdFunc_isEmbTy {Γ : Type (v + 1)} (A : (setNaturalModel.{v}).Ty Γ) :
    Nonempty ((setNaturalModel.{v}).Tm Γ
      (isEmbTy setPiStructure setSigmaStructure setIdStructure
        (setPiStructure.idFunc A))) := by
  let M := setNaturalModel.{v}
  let π := setPiStructure.{v}
  let ς := setSigmaStructure.{v}
  let ι := setIdStructure.{v}
  refine ⟨π.lam <| π.lam ?_⟩
  let pA := M.proj Γ A
  let pAA := M.proj (M.ext Γ A) (M.wkTy pA A)
  let σ := pAA ≫ pA
  let f' := ((π.idFunc A).wk σ).cast (π.arr_wk σ A A)
  let x := ((M.var Γ A).wk pAA).cast (M.wkTy_comp pAA pA A).symm
  let y := (M.var (M.ext Γ A) (M.wkTy pA A)).cast (M.wkTy_comp pAA pA A).symm
  have hfx : π.appArr f' x = x := by
    rw [show f' = π.idFunc (M.wkTy σ A) from π.idFunc_wk σ A, π.appArr_idFunc]
  have hfy : π.appArr f' y = y := by
    rw [show f' = π.idFunc (M.wkTy σ A) from π.idFunc_wk σ A, π.appArr_idFunc]
  have hI : ι.idTy (M.wkTy σ A) x y = ι.idTy (M.wkTy σ A) (π.appArr f' x) (π.appArr f' y) :=
    ι.idTy_congr rfl (congrArg Tm.val hfx.symm) (congrArg Tm.val hfy.symm)
  let g := (π.idFunc (ι.idTy (M.wkTy σ A) x y)).cast
    (congrArg (fun X ↦ π.arr X (ι.idTy (M.wkTy σ A) x y)) hI)
  refine isEquivOfStrictInv π ς ι (apFunc π ι f' x y) g ?_ ?_
  · exact setArr_ext fun δ u ↦ @Subsingleton.elim _ (setId_fiber_subsingleton _ _ δ) _ _
  · exact setArr_ext fun δ u ↦ @Subsingleton.elim _ (setId_fiber_subsingleton _ _ δ) _ _

end SetBaseConnectives

end NaturalModel

end PaperLib.CategoryTheory
