module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.SetModelClosure

/-!
# Base Connectives, Set-Pushouts, and Non-Degeneracy for the Closed Small Set Universe

This module completes the cumulative universe closure of `closedSmallCumulativeLift` (introduced
in `SetModelClosure.lean`) by constructing the five base type-former structures (`Empty`, `Unit`,
`Bool`, `Coprod`, `Nat`), the 0-truncated set-pushout structure (`HomotopyPushoutUP`, HoTT Book
§§6.8–6.9), all six corresponding strict cumulative compatibility witnesses (following
Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15), `@[simp]` fiberwise characterization lemmas,
and non-degeneracy witnesses for `𝟎`, `𝟐`, `+`, `ℕ`, and pushouts (`𝟏 ← 𝟎 → 𝟏`).

## Main definitions

* `PaperLib.CategoryTheory.NaturalModel.closedSmallEmptyStructure`, `closedSmallUnitStructure`,
  `closedSmallBoolStructure`, `closedSmallCoprodStructure`, `closedSmallNatStructure`: base
  inductive type structures on `closedSmallNaturalModel`.
* `PaperLib.CategoryTheory.NaturalModel.closedSmallHomotopyPushoutUP`: 0-truncated set-pushout
  realization of `HomotopyPushoutUP` on `closedSmallNaturalModel`.

## Main results

* `PaperLib.CategoryTheory.NaturalModel.csTyFn_emptyTy`, `csTyFn_unitTy`, `csTyFn_boolTy`,
  `csTyFn_coprod`, `csTyFn_natTy`: `@[simp]` fiberwise characterizations for `module` importers.
* `PaperLib.CategoryTheory.NaturalModel.closedSmallCumulativeEmpty`, `closedSmallCumulativeUnit`,
  `closedSmallCumulativeBool`, `closedSmallCumulativeCoprod`, `closedSmallCumulativeNat`,
  `closedSmallCumulativePushout`: strict cumulative compatibility witnesses.
* `PaperLib.CategoryTheory.NaturalModel.isEmpty_closedSmallEmptyStructure_tm`,
  `closedSmallBoolStructure_btrue_ne_bfalse`, `closedSmallCoprodStructure_inl_ne_inr`,
  `closedSmallNatStructure_zero_ne_succ_zero`, `closedSmallPushoutInl_ne_inr`: non-degeneracy
  witnesses for `𝟎`, `𝟐`, `+`, `ℕ`, and pushouts on `closedSmallNaturalModel`.

## Implementation notes

* **Direct fiberwise eliminators**: `closedSmallBoolStructure`, `closedSmallCoprodStructure`, and
  `closedSmallNatStructure` define their eliminators directly by case analysis and structural
  recursion on `closedSmallNaturalModel`, then prove strict compatibility with `setNaturalModel`.
* **0-truncated set-pushouts**: `closedSmallHomotopyPushoutUP` inherits the `Nonempty`-truncated
  universal property from `setHomotopyPushoutUP` (HoTT Book §6.9, `‖A ⊔^C B‖₀`) via the term-fiber
  bijection `closedSmallCumulativeLift.liftTmEquiv`.

## References

* P. Martin-Löf, *Intuitionistic Type Theory*, Notes by Giovanni Sambin, Bibliopolis, Naples,
  1984, ISBN 88-7088-105-9.
* M. Hofmann, *Syntax and semantics of dependent types*, in *Semantics and Logics of Computation*,
  Publications of the Newton Institute **14**, Cambridge University Press, 1997, §3.3 (Exercises
  E3.24–E3.26 & E3.28), pp. 79–130, doi:10.1017/CBO9780511526619.004.
* The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of Mathematics*,
  Institute for Advanced Study, Princeton, NJ, 2013, §§1.5–1.9 & §§6.8–6.9, arXiv:1308.0729.
* S. Awodey, *Natural models of homotopy type theory*, Math. Struct. Comput. Sci. **28** (2018),
  no. 2, 241–286, doi:10.1017/S0960129516000268.
* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, J. Eur. Math. Soc. (JEMS) **23** (2021), no. 6, 2071–2126, Def. 1.4.14 & Thm. 1.4.15,
  doi:10.4171/JEMS/1050.
-/

public section

universe v

open CategoryTheory

namespace PaperLib.CategoryTheory

namespace NaturalModel

section ClosedSmallBaseConnectives

private lemma sigma_mk_eq_b {α : Type (v + 1)} {β : α → Type (v + 1)} {a₁ a₂ : α} (ha : a₁ = a₂)
    {b₁ : β a₁} {b₂ : β a₂} (hb : cast (congrArg β ha) b₁ = b₂) :
    (⟨a₁, b₁⟩ : Σ x : α, β x) = ⟨a₂, b₂⟩ := by
  subst ha
  cases hb
  rfl

/-- Empty type (`𝟎`) structure on `closedSmallNaturalModel`. -/
noncomputable def closedSmallEmptyStructure : (closedSmallNaturalModel.{v}).EmptyStructure where
  emptyTy _ := mkClosedSmallTy fun _ ↦ ⟨PEmpty.{v + 2}, pempty_mem_closedSmallTypes⟩
  emptyTy_wk _ := rfl
  indEmpty _ e := mkCsTm _ fun γ ↦ PEmpty.elim (csTmFn e γ)
  indEmpty_wk_val σ P e := csTm_wk_val_ext σ _ _ (csSec_liftSubEq_ty σ rfl e P)
    fun δ ↦ PEmpty.elim (csTmFn e (σ δ))

/-- Fiberwise characterization of `closedSmallEmptyStructure.emptyTy`. -/
@[simp] lemma csTyFn_emptyTy (Γ : Type (v + 1)) (γ : Γ) :
    csTyFn (closedSmallEmptyStructure.{v}.emptyTy Γ) γ = PEmpty.{v + 2} := by rfl

/-- `CumulativeEmpty` compatibility of `closedSmallCumulativeLift`
(Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15). -/
theorem closedSmallCumulativeEmpty :
    CumulativeEmpty closedSmallCumulativeLift.{v} closedSmallEmptyStructure.{v}
      setEmptyStructure.{v} where
  liftTy_emptyTy Γ := setTy_ext fun γ ↦ (setTyFn_emptyTy Γ γ).symm
  liftTm_indEmpty_val {Γ} P e :=
    have he : closedSmallCumulativeLift.{v}.liftTy (closedSmallEmptyStructure.emptyTy Γ) =
        setEmptyStructure.emptyTy Γ := setTy_ext fun γ ↦ (setTyFn_emptyTy Γ γ).symm
    setTm_val_ext (csWkTy_sec_liftExtFrom he P e) fun γ ↦ PEmpty.elim (csTmFn e γ)

/-- Unit type (`𝟏`) structure on `closedSmallNaturalModel` (with strict judgmental `η`). -/
noncomputable def closedSmallUnitStructure : (closedSmallNaturalModel.{v}).UnitStructure where
  unitTy _ := mkClosedSmallTy fun _ ↦ ⟨PUnit.{v + 2}, punit_mem_closedSmallTypes⟩
  unitTy_wk _ := rfl
  star _ := mkCsTm _ fun _ ↦ PUnit.unit
  subsingleton_tm _ := ⟨fun _ _ ↦ Tm.ext <| csTm_val_ext rfl fun _ ↦ rfl⟩

/-- Fiberwise characterization of `closedSmallUnitStructure.unitTy`. -/
@[simp] lemma csTyFn_unitTy (Γ : Type (v + 1)) (γ : Γ) :
    csTyFn (closedSmallUnitStructure.{v}.unitTy Γ) γ = PUnit.{v + 2} := by rfl

/-- `CumulativeUnit` compatibility of `closedSmallCumulativeLift`
(Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15). -/
theorem closedSmallCumulativeUnit :
    CumulativeUnit closedSmallCumulativeLift.{v} closedSmallUnitStructure.{v}
      setUnitStructure.{v} where
  liftTy_unitTy Γ := setTy_ext fun γ ↦ (setTyFn_unitTy Γ γ).symm

private noncomputable abbrev csBoolTy (Γ : Type (v + 1)) : (closedSmallNaturalModel.{v}).Ty Γ :=
  mkClosedSmallTy fun _ ↦ ⟨ULift.{v + 1, 0} Bool, ubool_mem_closedSmallTypes⟩

private noncomputable def csBoolFormation : (closedSmallNaturalModel.{v}).BoolFormation where
  boolTy := csBoolTy
  boolTy_wk _ := rfl
  btrue _ := mkCsTm _ fun _ ↦ ULift.up true
  bfalse _ := mkCsTm _ fun _ ↦ ULift.up false
  btrue_wk_val σ := csTm_wk_val_ext σ _ _ rfl fun δ ↦
    (csTmFn_mkCsTm (csBoolTy _) (fun _ ↦ ULift.up true) (σ δ)).trans
      (csTmFn_mkCsTm (csBoolTy _) (fun _ ↦ ULift.up true) δ).symm
  bfalse_wk_val σ := csTm_wk_val_ext σ _ _ rfl fun δ ↦
    (csTmFn_mkCsTm (csBoolTy _) (fun _ ↦ ULift.up false) (σ δ)).trans
      (csTmFn_mkCsTm (csBoolTy _) (fun _ ↦ ULift.up false) δ).symm

private lemma csTmFn_btrue (Γ : Type (v + 1)) (γ : Γ) :
    csTmFn (csBoolFormation.{v}.btrue Γ) γ = ULift.up true := csTmFn_mkCsTm _ _ γ

private lemma csTmFn_bfalse (Γ : Type (v + 1)) (γ : Γ) :
    csTmFn (csBoolFormation.{v}.bfalse Γ) γ = ULift.up false := csTmFn_mkCsTm _ _ γ

private noncomputable def csBoolElim {Γ : Type (v + 1)}
    (P : (closedSmallNaturalModel.{v}).Ty
      ((closedSmallNaturalModel.{v}).ext Γ (csBoolFormation.boolTy Γ)))
    (pt : (closedSmallNaturalModel.{v}).Tm Γ ((closedSmallNaturalModel.{v}).wkTy
      ((closedSmallNaturalModel.{v}).sec (csBoolFormation.btrue Γ)) P))
    (pf : (closedSmallNaturalModel.{v}).Tm Γ ((closedSmallNaturalModel.{v}).wkTy
      ((closedSmallNaturalModel.{v}).sec (csBoolFormation.bfalse Γ)) P))
    (b : (closedSmallNaturalModel.{v}).Tm Γ (csBoolFormation.boolTy Γ)) (γ : Γ) :
    csTyFn ((closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).sec b) P) γ :=
  match h : (csTmFn b γ).down with
  | true => cast (by
      rw [csTyFn_wk, csTyFn_wk, csSec_apply, csSec_apply]
      exact congrArg (fun p ↦ csTyFn P p) (sigma_mk_eq_b rfl
        ((csTmFn_btrue Γ γ).trans (ULift.ext h.symm)))) (csTmFn pt γ)
  | false => cast (by
      rw [csTyFn_wk, csTyFn_wk, csSec_apply, csSec_apply]
      exact congrArg (fun p ↦ csTyFn P p) (sigma_mk_eq_b rfl
        ((csTmFn_bfalse Γ γ).trans (ULift.ext h.symm)))) (csTmFn pf γ)

/-- Boolean type (`𝟐`) structure on `closedSmallNaturalModel`. -/
noncomputable def closedSmallBoolStructure : (closedSmallNaturalModel.{v}).BoolStructure where
  toBoolFormation := csBoolFormation.{v}
  indBool P pt pf b := mkCsTm _ (csBoolElim P pt pf b)
  indBool_btrue _ _ _ := Tm.ext <| csTm_val_ext rfl fun γ ↦ by
    rw [csTmFn_mkCsTm]
    dsimp only [csBoolElim]
    split <;> rename_i h1
    · rfl
    · exact Bool.noConfusion ((congrArg ULift.down (csTmFn_btrue _ γ)).symm.trans h1)
  indBool_bfalse _ _ _ := Tm.ext <| csTm_val_ext rfl fun γ ↦ by
    rw [csTmFn_mkCsTm]
    dsimp only [csBoolElim]
    split <;> rename_i h1
    · exact Bool.noConfusion ((congrArg ULift.down (csTmFn_bfalse _ γ)).symm.trans h1)
    · rfl
  indBool_wk_val {Δ Γ} σ P pt pf b := by
    let M₀ := closedSmallNaturalModel.{v}
    let b' := (b.wk σ).cast (csBoolFormation.boolTy_wk σ)
    refine csTm_wk_val_ext σ _ _ (csSec_liftSubEq_ty σ (csBoolFormation.boolTy_wk σ) b P) fun δ ↦ ?_
    rw [csTmFn_mkCsTm, csTmFn_mkCsTm]
    dsimp only [csBoolElim]
    have hbv : (csTmFn b' δ).down = (csTmFn b (σ δ)).down :=
      congrArg ULift.down ((csTmFn_wk σ b δ).trans (cast_eq _ _))
    split <;> split <;> rename_i h1 h2
    · exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
        ((csTmFn_cast_wk_heq σ _ pt δ).trans (cast_heq _ _).symm)))
    · exact Bool.noConfusion (h1.symm.trans (hbv.symm.trans h2))
    · exact Bool.noConfusion (h2.symm.trans (hbv.trans h1))
    · exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
        ((csTmFn_cast_wk_heq σ _ pf δ).trans (cast_heq _ _).symm)))

/-- `closedSmallCumulativeLift.liftTy` maps `closedSmallBoolStructure.boolTy` to
`setBoolStructure.boolTy`. -/
@[simp] lemma csLiftTy_boolTy (Γ : Type (v + 1)) :
    closedSmallCumulativeLift.{v}.liftTy (closedSmallBoolStructure.{v}.boolTy Γ) =
      setBoolStructure.{v}.boolTy Γ := setTy_ext fun γ ↦ (setTyFn_boolTy Γ γ).symm

private lemma csLiftTm_btrue (Γ : Type (v + 1)) :
    (closedSmallCumulativeLift.{v}.liftTm (closedSmallBoolStructure.{v}.btrue Γ)).cast
      (csLiftTy_boolTy Γ) = setBoolStructure.{v}.btrue Γ := Tm.ext <| setTm_val_ext rfl fun γ ↦
  (congrArg (cast _) (setTmFn_cast _ _ γ)).trans (eq_of_heq ((cast_heq _ _).trans
    ((cast_heq _ _).trans ((heq_of_eq ((csTmFn_btrue Γ γ).trans (setTmFn_btrue Γ γ).symm)).trans
      (cast_heq _ _)))))

private lemma csLiftTm_bfalse (Γ : Type (v + 1)) :
    (closedSmallCumulativeLift.{v}.liftTm (closedSmallBoolStructure.{v}.bfalse Γ)).cast
      (csLiftTy_boolTy Γ) = setBoolStructure.{v}.bfalse Γ := Tm.ext <| setTm_val_ext rfl fun γ ↦
  (congrArg (cast _) (setTmFn_cast _ _ γ)).trans (eq_of_heq ((cast_heq _ _).trans
    ((cast_heq _ _).trans ((heq_of_eq ((csTmFn_bfalse Γ γ).trans (setTmFn_bfalse Γ γ).symm)).trans
      (cast_heq _ _)))))

/-- Fiberwise characterization of `closedSmallBoolStructure.boolTy`. -/
@[simp] lemma csTyFn_boolTy (Γ : Type (v + 1)) (γ : Γ) :
    csTyFn (closedSmallBoolStructure.{v}.boolTy Γ) γ = ULift.{v + 1, 0} Bool := by rfl

/-- `CumulativeBool` compatibility of `closedSmallCumulativeLift`
(Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15). -/
theorem closedSmallCumulativeBool :
    CumulativeBool closedSmallCumulativeLift.{v} closedSmallBoolStructure.{v}
      setBoolStructure.{v} where
  liftTy_boolTy := csLiftTy_boolTy
  liftTm_btrue := csLiftTm_btrue
  liftTm_bfalse := csLiftTm_bfalse
  liftTm_indBool_val {Γ} P pt pf b := by
    let L := closedSmallCumulativeLift.{v}
    refine setTm_val_eq_of_const_wk
      (L.wkTy_sec_liftExtCast (csLiftTy_boolTy Γ) P rfl) _ _ fun γ ↦ ?_
    let σ : PUnit.{v + 2} ⟶ Γ := TypeCat.ofHom fun _ ↦ γ
    have hLwk := congrArg (· ≫ L.liftTmMor) (closedSmallBoolStructure.indBool_wk_val σ P pt pf b)
    change (uliftYoneda.{v + 2}.map σ ≫ (closedSmallBoolStructure.indBool P pt pf b).val) ≫
        L.liftTmMor = _
    rw [hLwk, Tm.wk_val, setBoolStructure.indBool_wk_val]
    have hpt (bv : Bool) (hv : (csTmFn b γ).down = bv) :
        cast (setTyFn_boolTy PUnit.{v + 2} PUnit.unit) (setTmFn ((((L.liftTm b).cast
          (csLiftTy_boolTy Γ)).wk σ).cast (setBoolStructure.boolTy_wk σ)) PUnit.unit) =
          ULift.up bv := by
      rw [setTmFn_cast, setTmFn_wk, setTmFn_cast]
      exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
        ((cast_heq _ _).trans (heq_of_eq (ULift.ext hv))))))
    cases hv : (csTmFn b γ).down with
    | true =>
      have hb₀ : (b.wk σ).cast (closedSmallBoolStructure.boolTy_wk σ) =
          closedSmallBoolStructure.btrue PUnit.{v + 2} := Tm.ext <| csTm_val_ext rfl fun _ ↦ by
        rw [csTmFn_cast, csTmFn_wk, cast_eq, show csTmFn (closedSmallBoolStructure.btrue _) _ =
          ULift.up true from csTmFn_btrue _ _]
        exact ULift.ext hv
      have hb₁ : (((L.liftTm b).cast (csLiftTy_boolTy Γ)).wk σ).cast
          (setBoolStructure.boolTy_wk σ) = setBoolStructure.btrue PUnit.{v + 2} :=
        Tm.ext <| setTm_val_ext rfl fun _ ↦ eq_of_heq ((cast_heq _ _).symm.trans
          ((heq_of_eq ((hpt true hv).trans (setTmFn_btrue _ _).symm)).trans (cast_heq _ _)))
      rw [hb₀, hb₁, closedSmallBoolStructure.indBool_btrue, setBoolStructure.indBool_btrue]
      rfl
    | false =>
      have hb₀ : (b.wk σ).cast (closedSmallBoolStructure.boolTy_wk σ) =
          closedSmallBoolStructure.bfalse PUnit.{v + 2} := Tm.ext <| csTm_val_ext rfl fun _ ↦ by
        rw [csTmFn_cast, csTmFn_wk, cast_eq, show csTmFn (closedSmallBoolStructure.bfalse _) _ =
          ULift.up false from csTmFn_bfalse _ _]
        exact ULift.ext hv
      have hb₁ : (((L.liftTm b).cast (csLiftTy_boolTy Γ)).wk σ).cast
          (setBoolStructure.boolTy_wk σ) = setBoolStructure.bfalse PUnit.{v + 2} :=
        Tm.ext <| setTm_val_ext rfl fun _ ↦ eq_of_heq ((cast_heq _ _).symm.trans
          ((heq_of_eq ((hpt false hv).trans (setTmFn_bfalse _ _).symm)).trans (cast_heq _ _)))
      rw [hb₀, hb₁, closedSmallBoolStructure.indBool_bfalse, setBoolStructure.indBool_bfalse]
      rfl

private lemma sum_inl_heq_b {A₁ A₂ B₁ B₂ : Type (v + 1)} (eA : A₁ = A₂) (eB : B₁ = B₂)
    {a₁ : A₁} {a₂ : A₂} (ha : HEq a₁ a₂) :
    HEq (Sum.inl (β := B₁) a₁) (Sum.inl (β := B₂) a₂) := by
  subst eA eB
  cases eq_of_heq ha
  rfl

private lemma sum_inr_heq_b {A₁ A₂ B₁ B₂ : Type (v + 1)} (eA : A₁ = A₂) (eB : B₁ = B₂)
    {b₁ : B₁} {b₂ : B₂} (hb : HEq b₁ b₂) :
    HEq (Sum.inr (α := A₁) b₁) (Sum.inr (α := A₂) b₂) := by
  subst eA eB
  cases eq_of_heq hb
  rfl

private noncomputable abbrev csCoprodTy {Γ : Type (v + 1)}
    (A B : (closedSmallNaturalModel.{v}).Ty Γ) : (closedSmallNaturalModel.{v}).Ty Γ :=
  mkClosedSmallTy fun γ ↦
    ⟨csTyFn A γ ⊕ csTyFn B γ, sum_mem_closedSmallTypes (csTyFn_mem A γ) (csTyFn_mem B γ)⟩

private noncomputable def csCoprodFormation :
    (closedSmallNaturalModel.{v}).CoprodFormation where
  coprod := csCoprodTy
  coprod_wk σ A B := csTy_ext fun δ ↦ (csTyFn_wk σ _ δ).trans
    (congrArg₂ Sum (csTyFn_wk σ A δ).symm (csTyFn_wk σ B δ).symm)
  inl {_ _} _ a := mkCsTm _ fun γ ↦ Sum.inl (csTmFn a γ)
  inr {_} _ {_} b := mkCsTm _ fun γ ↦ Sum.inr (csTmFn b γ)
  inl_wk_val {_ _} σ {A} B a := csTm_wk_val_ext σ _ _ (csTy_ext fun δ ↦ (csTyFn_wk σ _ δ).trans
      (congrArg₂ Sum (csTyFn_wk σ A δ).symm (csTyFn_wk σ B δ).symm)) fun δ ↦
    eq_of_heq ((cast_heq _ _).trans ((heq_of_eq (csTmFn_mkCsTm (csCoprodTy A B)
        (fun γ ↦ Sum.inl (csTmFn a γ)) (σ δ))).trans
      ((sum_inl_heq_b (csTyFn_wk σ A δ).symm (csTyFn_wk σ B δ).symm
        ((heq_of_eq (csTmFn_wk σ a δ)).trans (cast_heq _ _)).symm).trans
        (heq_of_eq (csTmFn_mkCsTm (csCoprodTy _ _) (fun γ ↦ Sum.inl (csTmFn (a.wk σ) γ)) δ)).symm)))
  inr_wk_val {_ _} σ A {B} b := csTm_wk_val_ext σ _ _ (csTy_ext fun δ ↦ (csTyFn_wk σ _ δ).trans
      (congrArg₂ Sum (csTyFn_wk σ A δ).symm (csTyFn_wk σ B δ).symm)) fun δ ↦
    eq_of_heq ((cast_heq _ _).trans ((heq_of_eq (csTmFn_mkCsTm (csCoprodTy A B)
        (fun γ ↦ Sum.inr (csTmFn b γ)) (σ δ))).trans
      ((sum_inr_heq_b (csTyFn_wk σ A δ).symm (csTyFn_wk σ B δ).symm
        ((heq_of_eq (csTmFn_wk σ b δ)).trans (cast_heq _ _)).symm).trans
        (heq_of_eq (csTmFn_mkCsTm (csCoprodTy _ _) (fun γ ↦ Sum.inr (csTmFn (b.wk σ) γ)) δ)).symm)))

private lemma csTmFn_inl {Γ : Type (v + 1)} {A : (closedSmallNaturalModel.{v}).Ty Γ}
    (B : (closedSmallNaturalModel.{v}).Ty Γ) (a : (closedSmallNaturalModel.{v}).Tm Γ A) (γ : Γ) :
    csTmFn (csCoprodFormation.inl B a) γ = Sum.inl (csTmFn a γ) := csTmFn_mkCsTm _ _ γ

private lemma csTmFn_inr {Γ : Type (v + 1)} (A : (closedSmallNaturalModel.{v}).Ty Γ)
    {B : (closedSmallNaturalModel.{v}).Ty Γ} (b : (closedSmallNaturalModel.{v}).Tm Γ B) (γ : Γ) :
    csTmFn (csCoprodFormation.inr A b) γ = Sum.inr (csTmFn b γ) := csTmFn_mkCsTm _ _ γ

private lemma csInlSub_apply {Γ : Type (v + 1)} (A B : (closedSmallNaturalModel.{v}).Ty Γ)
    (γ : Γ) (a : csTyFn A γ) :
    csCoprodFormation.inlSub A B (⟨γ, a⟩ : (closedSmallNaturalModel.{v}).ext Γ A) =
      ⟨γ, Sum.inl a⟩ :=
  (csCons_apply ((closedSmallNaturalModel.{v}).proj Γ A) _
    (⟨γ, a⟩ : (closedSmallNaturalModel.{v}).ext Γ A)).trans (sigma_mk_eq_b rfl
    (eq_of_heq ((cast_heq _ _).trans ((heq_of_eq (csTmFn_cast _ _ _)).trans ((cast_heq _ _).trans
      ((heq_of_eq (csTmFn_inl _ _ _)).trans (sum_inl_heq_b
        (csTyFn_wk _ A (⟨γ, a⟩ : (closedSmallNaturalModel.{v}).ext Γ A))
        (csTyFn_wk _ B (⟨γ, a⟩ : (closedSmallNaturalModel.{v}).ext Γ A))
        ((heq_of_eq (csTmFn_var A (⟨γ, a⟩ : (closedSmallNaturalModel.{v}).ext Γ A))).trans
          (cast_heq _ _)))))))))

private lemma csInrSub_apply {Γ : Type (v + 1)} (A B : (closedSmallNaturalModel.{v}).Ty Γ)
    (γ : Γ) (b : csTyFn B γ) :
    csCoprodFormation.inrSub A B (⟨γ, b⟩ : (closedSmallNaturalModel.{v}).ext Γ B) =
      ⟨γ, Sum.inr b⟩ :=
  (csCons_apply ((closedSmallNaturalModel.{v}).proj Γ B) _
    (⟨γ, b⟩ : (closedSmallNaturalModel.{v}).ext Γ B)).trans (sigma_mk_eq_b rfl
    (eq_of_heq ((cast_heq _ _).trans ((heq_of_eq (csTmFn_cast _ _ _)).trans ((cast_heq _ _).trans
      ((heq_of_eq (csTmFn_inr _ _ _)).trans (sum_inr_heq_b
        (csTyFn_wk _ A (⟨γ, b⟩ : (closedSmallNaturalModel.{v}).ext Γ B))
        (csTyFn_wk _ B (⟨γ, b⟩ : (closedSmallNaturalModel.{v}).ext Γ B))
        ((heq_of_eq (csTmFn_var B (⟨γ, b⟩ : (closedSmallNaturalModel.{v}).ext Γ B))).trans
          (cast_heq _ _)))))))))

private noncomputable def csCoprodElim {Γ : Type (v + 1)} {A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (P : (closedSmallNaturalModel.{v}).Ty
      ((closedSmallNaturalModel.{v}).ext Γ (csCoprodFormation.coprod A B)))
    (pl : (closedSmallNaturalModel.{v}).Tm ((closedSmallNaturalModel.{v}).ext Γ A)
      ((closedSmallNaturalModel.{v}).wkTy (csCoprodFormation.inlSub A B) P))
    (pr : (closedSmallNaturalModel.{v}).Tm ((closedSmallNaturalModel.{v}).ext Γ B)
      ((closedSmallNaturalModel.{v}).wkTy (csCoprodFormation.inrSub A B) P))
    (s : (closedSmallNaturalModel.{v}).Tm Γ (csCoprodFormation.coprod A B)) (γ : Γ) :
    csTyFn ((closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).sec s) P) γ :=
  match h : csTmFn s γ with
  | Sum.inl a => cast
      ((csTyFn_wk (csCoprodFormation.inlSub A B) P
        (⟨γ, a⟩ : (closedSmallNaturalModel.{v}).ext Γ A)).trans
        ((congrArg (fun q ↦ csTyFn P q) ((csInlSub_apply A B γ a).trans
          ((congrArg (Sigma.mk γ) h.symm).trans (csSec_apply s γ).symm))).trans
          (csTyFn_wk _ P γ).symm))
      (csTmFn pl (⟨γ, a⟩ : (closedSmallNaturalModel.{v}).ext Γ A))
  | Sum.inr b => cast
      ((csTyFn_wk (csCoprodFormation.inrSub A B) P
        (⟨γ, b⟩ : (closedSmallNaturalModel.{v}).ext Γ B)).trans
        ((congrArg (fun q ↦ csTyFn P q) ((csInrSub_apply A B γ b).trans
          ((congrArg (Sigma.mk γ) h.symm).trans (csSec_apply s γ).symm))).trans
          (csTyFn_wk _ P γ).symm))
      (csTmFn pr (⟨γ, b⟩ : (closedSmallNaturalModel.{v}).ext Γ B))

/-- Binary coproduct (`+`) structure on `closedSmallNaturalModel`. -/
noncomputable def closedSmallCoprodStructure : (closedSmallNaturalModel.{v}).CoprodStructure where
  toCoprodFormation := csCoprodFormation.{v}
  indCoprod P pl pr s := mkCsTm _ (csCoprodElim P pl pr s)
  indCoprod_inl_val {Γ} {A B} P pl pr a := (csTm_wk_val_ext ((closedSmallNaturalModel.{v}).sec a)
      pl (mkCsTm _ (csCoprodElim P pl pr (csCoprodFormation.inl B a))) (by
        rw [← (closedSmallNaturalModel.{v}).wkTy_comp]
        refine congrArg (fun ρ ↦ (closedSmallNaturalModel.{v}).wkTy ρ P)
          (ConcreteCategory.hom_ext _ _ fun γ ↦ ?_)
        change csCoprodFormation.inlSub A B ((closedSmallNaturalModel.{v}).sec a γ) = _
        rw [csSec_apply, csSec_apply, csInlSub_apply, csTmFn_inl]) fun γ ↦ by
      have h1 := csTmFn_mkCsTm _ (csCoprodElim P pl pr (csCoprodFormation.inl B a)) γ
      refine (eq_of_heq ?_).trans h1.symm
      dsimp only [csCoprodElim]
      split <;> rename_i x hx
      · have hxa : x = csTmFn a γ := Sum.inl.inj (hx.symm.trans (csTmFn_inl B a γ))
        subst hxa
        exact (cast_heq _ _).trans ((congr_arg_heq (csTmFn pl) (csSec_apply a γ)).trans
          (cast_heq _ _).symm)
      · exact False.elim (Sum.inl_ne_inr ((csTmFn_inl B a γ).symm.trans hx))).symm
  indCoprod_inr_val {Γ} {A B} P pl pr b := (csTm_wk_val_ext ((closedSmallNaturalModel.{v}).sec b)
      pr (mkCsTm _ (csCoprodElim P pl pr (csCoprodFormation.inr A b))) (by
        rw [← (closedSmallNaturalModel.{v}).wkTy_comp]
        refine congrArg (fun ρ ↦ (closedSmallNaturalModel.{v}).wkTy ρ P)
          (ConcreteCategory.hom_ext _ _ fun γ ↦ ?_)
        change csCoprodFormation.inrSub A B ((closedSmallNaturalModel.{v}).sec b γ) = _
        rw [csSec_apply, csSec_apply, csInrSub_apply, csTmFn_inr]) fun γ ↦ by
      have h1 := csTmFn_mkCsTm _ (csCoprodElim P pl pr (csCoprodFormation.inr A b)) γ
      refine (eq_of_heq ?_).trans h1.symm
      dsimp only [csCoprodElim]
      split <;> rename_i x hx
      · exact False.elim (Sum.inr_ne_inl ((csTmFn_inr A b γ).symm.trans hx))
      · have hxb : x = csTmFn b γ := Sum.inr.inj (hx.symm.trans (csTmFn_inr A b γ))
        subst hxb
        exact (cast_heq _ _).trans ((congr_arg_heq (csTmFn pr) (csSec_apply b γ)).trans
          (cast_heq _ _).symm)).symm
  indCoprod_wk_val {Δ Γ} σ {A B} P pl pr s := by
    let M₀ := closedSmallNaturalModel.{v}
    let κ := csCoprodFormation.{v}
    let P' := M₀.wkTy (κ.liftCoprodCtx σ A B) P
    let pl' := (pl.wk (M₀.liftSub σ A)).cast
      (M₀.wkTy_eq_of_comp_eq (κ.inlSub_liftCoprodCtx σ A B).symm P)
    let pr' := (pr.wk (M₀.liftSub σ B)).cast
      (M₀.wkTy_eq_of_comp_eq (κ.inrSub_liftCoprodCtx σ A B).symm P)
    let s' := (s.wk σ).cast (κ.coprod_wk σ A B)
    refine csTm_wk_val_ext σ _ _ (csSec_liftSubEq_ty σ (κ.coprod_wk σ A B) s P) fun δ ↦ ?_
    have h1 := csTmFn_mkCsTm _ (csCoprodElim P pl pr s) (σ δ)
    have h2 := csTmFn_mkCsTm _ (csCoprodElim P' pl' pr' s') δ
    refine (congrArg (cast _) h1).trans ((eq_of_heq ?_).trans h2.symm)
    have hSum : ∀ {X₁ X₂ Y₁ Y₂ : Type (v + 1)} (eX : X₁ = X₂) (eY : Y₁ = Y₂)
        {x₁ : X₁ ⊕ Y₁} {x₂ : X₂ ⊕ Y₂}, HEq x₁ x₂ →
        (∀ a₁ a₂, x₁ = Sum.inl a₁ → x₂ = Sum.inl a₂ → a₁ = cast eX.symm a₂) ∧
        (∀ b₁ b₂, x₁ = Sum.inr b₁ → x₂ = Sum.inr b₂ → b₁ = cast eY.symm b₂) ∧
        (∀ a₁ b₂, x₁ = Sum.inl a₁ → x₂ = Sum.inr b₂ → False) ∧
        (∀ b₁ a₂, x₁ = Sum.inr b₁ → x₂ = Sum.inl a₂ → False) := by
      rintro _ _ _ _ rfl rfl _ _ hx
      cases eq_of_heq hx
      exact ⟨fun _ _ h₁ h₂ ↦ Sum.inl.inj (h₁.symm.trans h₂),
        fun _ _ h₁ h₂ ↦ Sum.inr.inj (h₁.symm.trans h₂),
        fun _ _ h₁ h₂ ↦ Sum.inl_ne_inr (h₁.symm.trans h₂),
        fun _ _ h₁ h₂ ↦ Sum.inr_ne_inl (h₁.symm.trans h₂)⟩
    have hS := hSum (csTyFn_wk σ A δ).symm (csTyFn_wk σ B δ).symm
      (csTmFn_cast_wk_heq σ (κ.coprod_wk σ A B) s δ)
    dsimp only [csCoprodElim]
    split <;> split <;> rename_i x1 hx1 x2 hx2
    · refine (cast_heq _ _).trans ((cast_heq _ _).trans ((congr_arg_heq (csTmFn pl) ?_).trans
        ((csTmFn_cast_wk_heq (M₀.liftSub σ A) _ pl ⟨δ, x2⟩).trans (cast_heq _ _).symm)))
      rw [csLiftSub_apply]
      exact congrArg (Sigma.mk (σ δ)) (hS.left _ _ hx1 hx2)
    · exact False.elim (hS.right.right.left _ _ hx1 hx2)
    · exact False.elim (hS.right.right.right _ _ hx1 hx2)
    · refine (cast_heq _ _).trans ((cast_heq _ _).trans ((congr_arg_heq (csTmFn pr) ?_).trans
        ((csTmFn_cast_wk_heq (M₀.liftSub σ B) _ pr ⟨δ, x2⟩).trans (cast_heq _ _).symm)))
      rw [csLiftSub_apply]
      exact congrArg (Sigma.mk (σ δ)) (hS.right.left _ _ hx1 hx2)

/-- Fiberwise characterization of `closedSmallCoprodStructure.coprod`. -/
@[simp] lemma csTyFn_coprod {Γ : Type (v + 1)} (A B : (closedSmallNaturalModel.{v}).Ty Γ) (γ : Γ) :
    csTyFn (closedSmallCoprodStructure.{v}.coprod A B) γ = (csTyFn A γ ⊕ csTyFn B γ) := by rfl

/-- `closedSmallCumulativeLift.liftTy` commutes strictly with binary coproducts `coprod`. -/
@[simp] lemma csLiftTy_coprod {Γ : Type (v + 1)}
    (A B : (closedSmallNaturalModel.{v}).Ty Γ) :
    closedSmallCumulativeLift.{v}.liftTy (closedSmallCoprodStructure.coprod A B) =
      setCoprodStructure.coprod (closedSmallCumulativeLift.{v}.liftTy A)
        (closedSmallCumulativeLift.{v}.liftTy B) := setTy_ext fun γ ↦ by
  rw [setTyFn_coprod]
  rfl

/-- `CumulativeCoprod` compatibility of `closedSmallCumulativeLift`
(Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15). -/
theorem closedSmallCumulativeCoprod :
    CumulativeCoprod closedSmallCumulativeLift.{v} closedSmallCoprodStructure.{v}
      setCoprodStructure.{v} where
  liftTy_coprod := csLiftTy_coprod
  liftTm_inl {Γ} {A} B a := Tm.ext <| setTm_val_ext rfl fun γ ↦ by
    rw [setTmFn_cast]
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
      ((heq_of_eq ((csTmFn_inl B a γ).trans (setTmFn_inl _ _ γ).symm)).trans (cast_heq _ _))))
  liftTm_inr {Γ} A {B} b := Tm.ext <| setTm_val_ext rfl fun γ ↦ by
    rw [setTmFn_cast]
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
      ((heq_of_eq ((csTmFn_inr A b γ).trans (setTmFn_inr _ _ γ).symm)).trans (cast_heq _ _))))
  liftTm_indCoprod_val {Γ} {A B} P pl pr s := by
    let M₀ := closedSmallNaturalModel.{v}
    let M₁ := setNaturalModel.{v}
    let L := closedSmallCumulativeLift.{v}
    refine setTm_val_eq_of_const_wk (L.wkTy_sec_liftExtCast (csLiftTy_coprod A B) P rfl) _ _
      fun γ ↦ ?_
    let σ : PUnit.{v + 2} ⟶ Γ := TypeCat.ofHom fun _ ↦ γ
    have hLwk := congrArg (· ≫ L.liftTmMor)
      (closedSmallCoprodStructure.indCoprod_wk_val σ P pl pr s)
    change (uliftYoneda.{v + 2}.map σ ≫ (closedSmallCoprodStructure.indCoprod P pl pr s).val) ≫
        L.liftTmMor = _
    rw [hLwk, Tm.wk_val, setCoprodStructure.indCoprod_wk_val]
    let s₀ := (s.wk σ).cast (closedSmallCoprodStructure.coprod_wk σ A B)
    let s₁ := (((L.liftTm s).cast (csLiftTy_coprod A B)).wk σ).cast
      (setCoprodStructure.coprod_wk σ (L.liftTy A) (L.liftTy B))
    have hsHeq : HEq (cast (setTyFn_coprod _ _ PUnit.unit) (setTmFn s₁ PUnit.unit))
        (csTmFn s₀ PUnit.unit) :=
      (cast_heq _ _).trans ((heq_of_eq (setTmFn_cast _ _ _)).trans ((cast_heq _ _).trans
        ((heq_of_eq (setTmFn_wk _ _ _)).trans ((cast_heq _ _).trans
          ((heq_of_eq (setTmFn_cast _ _ _)).trans ((cast_heq _ _).trans
            (csTmFn_cast_wk_heq σ (closedSmallCoprodStructure.coprod_wk σ A B) s PUnit.unit)))))))
    cases hs : csTmFn s₀ PUnit.unit with
    | inl a0 =>
      let aTm : M₀.Tm PUnit.{v + 2} (M₀.wkTy σ A) := mkCsTm _ fun _ ↦ a0
      have hs₀ : s₀ = closedSmallCoprodStructure.inl (M₀.wkTy σ B) aTm :=
        Tm.ext <| csTm_val_ext rfl fun _ ↦
          hs.trans ((congrArg Sum.inl (csTmFn_mkCsTm _ _ PUnit.unit)).symm.trans
            (csTmFn_inl _ aTm PUnit.unit).symm)
      have hs₁ : s₁ = setCoprodStructure.inl (M₁.wkTy σ (L.liftTy B))
          ((L.liftTm aTm).cast (L.liftTy_wk σ A).symm) := Tm.ext <| setTm_val_ext rfl fun _ ↦
        eq_of_heq ((cast_heq _ _).symm.trans ((hsHeq.trans (heq_of_eq hs)).trans
          ((sum_inl_heq_b (congrFun (congrArg setTyFn (L.liftTy_wk σ A)) PUnit.unit).symm
            (congrFun (congrArg setTyFn (L.liftTy_wk σ B)) PUnit.unit).symm
            ((heq_of_eq (setTmFn_cast _ _ _)).trans ((cast_heq _ _).trans
              (heq_of_eq (csTmFn_mkCsTm _ _ _))))).symm.trans
            ((heq_of_eq (setTmFn_inl _ _ PUnit.unit)).symm.trans (cast_heq _ _)))))
      rw [show (s.wk σ).cast (closedSmallCoprodStructure.coprod_wk σ A B) = s₀ from rfl,
        show (((L.liftTm s).cast (csLiftTy_coprod A B)).wk σ).cast
          (setCoprodStructure.coprod_wk σ _ _) = s₁ from rfl,
        hs₀, hs₁, closedSmallCoprodStructure.indCoprod_inl_val,
        setCoprodStructure.indCoprod_inl_val, Category.assoc]
      simp only [Tm.cast_val, Tm.wk_val, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
      have hsec := csSec_liftSub_liftExtFrom σ aTm
      change (uliftYoneda.{v + 2}.map (M₀.sec aTm ≫ M₀.liftSub σ A) ≫ pl.val) ≫ L.liftTmMor =
        uliftYoneda.{v + 2}.map ((M₁.sec ((L.liftTm aTm).cast (L.liftTy_wk σ A).symm) ≫
          M₁.liftSub σ (L.liftTy A)) ≫ L.liftExtFrom Γ A) ≫ (L.liftTm pl).val
      rw [Category.assoc (M₁.sec _), hsec, Category.assoc]
      rfl
    | inr b0 =>
      let bTm : M₀.Tm PUnit.{v + 2} (M₀.wkTy σ B) := mkCsTm _ fun _ ↦ b0
      have hs₀ : s₀ = closedSmallCoprodStructure.inr (M₀.wkTy σ A) bTm :=
        Tm.ext <| csTm_val_ext rfl fun _ ↦
          hs.trans ((congrArg Sum.inr (csTmFn_mkCsTm _ _ PUnit.unit)).symm.trans
            (csTmFn_inr _ bTm PUnit.unit).symm)
      have hs₁ : s₁ = setCoprodStructure.inr (M₁.wkTy σ (L.liftTy A))
          ((L.liftTm bTm).cast (L.liftTy_wk σ B).symm) := Tm.ext <| setTm_val_ext rfl fun _ ↦
        eq_of_heq ((cast_heq _ _).symm.trans ((hsHeq.trans (heq_of_eq hs)).trans
          ((sum_inr_heq_b (congrFun (congrArg setTyFn (L.liftTy_wk σ A)) PUnit.unit).symm
            (congrFun (congrArg setTyFn (L.liftTy_wk σ B)) PUnit.unit).symm
            ((heq_of_eq (setTmFn_cast _ _ _)).trans ((cast_heq _ _).trans
              (heq_of_eq (csTmFn_mkCsTm _ _ _))))).symm.trans
            ((heq_of_eq (setTmFn_inr _ _ PUnit.unit)).symm.trans (cast_heq _ _)))))
      rw [show (s.wk σ).cast (closedSmallCoprodStructure.coprod_wk σ A B) = s₀ from rfl,
        show (((L.liftTm s).cast (csLiftTy_coprod A B)).wk σ).cast
          (setCoprodStructure.coprod_wk σ _ _) = s₁ from rfl,
        hs₀, hs₁, closedSmallCoprodStructure.indCoprod_inr_val,
        setCoprodStructure.indCoprod_inr_val, Category.assoc]
      simp only [Tm.cast_val, Tm.wk_val, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
      have hsec := csSec_liftSub_liftExtFrom σ bTm
      change (uliftYoneda.{v + 2}.map (M₀.sec bTm ≫ M₀.liftSub σ B) ≫ pr.val) ≫ L.liftTmMor =
        uliftYoneda.{v + 2}.map ((M₁.sec ((L.liftTm bTm).cast (L.liftTy_wk σ B).symm) ≫
          M₁.liftSub σ (L.liftTy B)) ≫ L.liftExtFrom Γ B) ≫ (L.liftTm pr).val
      rw [Category.assoc (M₁.sec _), hsec, Category.assoc]
      rfl

private noncomputable abbrev csNatTy (Γ : Type (v + 1)) : (closedSmallNaturalModel.{v}).Ty Γ :=
  mkClosedSmallTy fun _ ↦ ⟨ULift.{v + 1, 0} ℕ, unat_mem_closedSmallTypes⟩

private noncomputable def csNatFormation : (closedSmallNaturalModel.{v}).NatFormation where
  natTy := csNatTy
  natTy_wk _ := rfl
  zero _ := mkCsTm _ fun _ ↦ ULift.up 0
  zero_wk_val σ := csTm_wk_val_ext σ _ _ rfl fun δ ↦
    (csTmFn_mkCsTm (csNatTy _) (fun _ ↦ ULift.up 0) (σ δ)).trans
      (csTmFn_mkCsTm (csNatTy _) (fun _ ↦ ULift.up 0) δ).symm
  succ n := mkCsTm _ fun γ ↦ ULift.up ((csTmFn n γ).down + 1)
  succ_wk_val σ n := csTm_wk_val_ext σ _ _ rfl fun δ ↦ by
    refine (csTmFn_mkCsTm (csNatTy _) (fun γ ↦ ULift.up ((csTmFn n γ).down + 1)) (σ δ)).trans
      ((congrArg (fun u : ULift.{v + 1, 0} ℕ ↦ ULift.up (u.down + 1)) ?_).trans
        (csTmFn_mkCsTm (csNatTy _)
          (fun δ' ↦ ULift.up ((csTmFn ((n.wk σ).cast rfl) δ').down + 1)) δ).symm)
    rw [csTmFn_cast, csTmFn_wk]
    rfl

private lemma csTmFn_zero (Γ : Type (v + 1)) (γ : Γ) :
    csTmFn (csNatFormation.{v}.zero Γ) γ = ULift.up 0 := csTmFn_mkCsTm _ _ γ

private lemma csTmFn_succ {Γ : Type (v + 1)}
    (n : (closedSmallNaturalModel.{v}).Tm Γ (csNatFormation.{v}.natTy Γ)) (γ : Γ) :
    csTmFn (csNatFormation.{v}.succ n) γ = ULift.up ((csTmFn n γ).down + 1) := csTmFn_mkCsTm _ _ γ

private lemma csNat_stepSuccSub_apply {Γ : Type (v + 1)}
    (P : (closedSmallNaturalModel.{v}).Ty
      ((closedSmallNaturalModel.{v}).ext Γ (csNatFormation.natTy Γ)))
    (γ : Γ) (k : ℕ) (ih : csTyFn P ⟨γ, ULift.up k⟩) :
    csNatFormation.stepSuccSub P ⟨⟨γ, ULift.up k⟩, ih⟩ = ⟨γ, ULift.up (k + 1)⟩ := by
  let M₀ := closedSmallNaturalModel.{v}
  let ν := csNatFormation.{v}
  refine (csCons_apply (A := ν.natTy Γ) (M₀.proj _ P ≫ M₀.proj Γ (ν.natTy Γ))
    (((ν.succ ((M₀.var Γ (ν.natTy Γ)).cast (ν.natTy_wk _))).wk (M₀.proj _ P)).cast rfl)
    ⟨⟨γ, ULift.up k⟩, ih⟩).trans (sigma_mk_eq_b rfl ?_)
  have h2 := csTmFn_cast_wk_heq (M₀.proj (M₀.ext Γ (ν.natTy Γ)) P) rfl
    (ν.succ ((M₀.var Γ (ν.natTy Γ)).cast (ν.natTy_wk _))) ⟨⟨γ, ULift.up k⟩, ih⟩
  have hv : csTmFn ((M₀.var Γ (ν.natTy Γ)).cast (ν.natTy_wk _)) ⟨γ, ULift.up k⟩ = ULift.up k :=
    eq_of_heq ((heq_of_eq (csTmFn_cast _ _ _)).trans ((cast_heq _ _).trans
      ((heq_of_eq (csTmFn_var (ν.natTy Γ) ⟨γ, ULift.up k⟩)).trans (cast_heq _ _))))
  exact eq_of_heq ((cast_heq _ _).trans (h2.symm.trans ((heq_of_eq (csTmFn_succ _ _)).trans
    (heq_of_eq (congrArg (fun u : ULift.{v + 1, 0} ℕ ↦ ULift.up (u.down + 1)) hv)))))

private noncomputable def csIndNatRec {Γ : Type (v + 1)}
    (P : (closedSmallNaturalModel.{v}).Ty
      ((closedSmallNaturalModel.{v}).ext Γ (csNatFormation.natTy Γ)))
    (pz : (closedSmallNaturalModel.{v}).Tm Γ ((closedSmallNaturalModel.{v}).wkTy
      ((closedSmallNaturalModel.{v}).sec (csNatFormation.zero Γ)) P))
    (ps : (closedSmallNaturalModel.{v}).Tm (csNatFormation.stepCtx P)
      ((closedSmallNaturalModel.{v}).wkTy (csNatFormation.stepSuccSub P) P)) (γ : Γ) :
    ∀ k : ℕ, csTyFn P ⟨γ, ULift.up k⟩
  | 0 => cast (by
      rw [csTyFn_wk]
      exact congrArg (fun q ↦ csTyFn P q) ((csSec_apply _ γ).trans
        (sigma_mk_eq_b rfl (csTmFn_zero Γ γ)))) (csTmFn pz γ)
  | k + 1 =>
    let ih := csIndNatRec P pz ps γ k
    cast ((csTyFn_wk (csNatFormation.stepSuccSub P) P
        (⟨⟨γ, ULift.up k⟩, ih⟩ : csNatFormation.stepCtx P)).trans
        (congrArg (fun q ↦ csTyFn P q) (csNat_stepSuccSub_apply P γ k ih)))
      (csTmFn ps (⟨⟨γ, ULift.up k⟩, ih⟩ : csNatFormation.stepCtx P))

private lemma csLiftSubEq_apply {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {A : (closedSmallNaturalModel.{v}).Ty Γ} {B : (closedSmallNaturalModel.{v}).Ty Δ}
    (h : (closedSmallNaturalModel.{v}).wkTy σ A = B) (δ : Δ) (b : csTyFn B δ) :
    (closedSmallNaturalModel.{v}).liftSubEq σ h ⟨δ, b⟩ =
      ⟨σ δ, cast ((congrArg (fun X ↦ csTyFn X δ) h).symm.trans (csTyFn_wk σ A δ)) b⟩ := by
  subst h
  rw [(closedSmallNaturalModel.{v}).liftSubEq_rfl, csLiftSub_apply]

private noncomputable def csIndNatElim {Γ : Type (v + 1)}
    (P : (closedSmallNaturalModel.{v}).Ty
      ((closedSmallNaturalModel.{v}).ext Γ (csNatFormation.natTy Γ)))
    (pz : (closedSmallNaturalModel.{v}).Tm Γ ((closedSmallNaturalModel.{v}).wkTy
      ((closedSmallNaturalModel.{v}).sec (csNatFormation.zero Γ)) P))
    (ps : (closedSmallNaturalModel.{v}).Tm (csNatFormation.stepCtx P)
      ((closedSmallNaturalModel.{v}).wkTy (csNatFormation.stepSuccSub P) P))
    (n : (closedSmallNaturalModel.{v}).Tm Γ (csNatFormation.natTy Γ)) (γ : Γ) :
    csTyFn ((closedSmallNaturalModel.{v}).wkTy ((closedSmallNaturalModel.{v}).sec n) P) γ :=
  cast (by
      rw [csTyFn_wk]
      exact congrArg (fun q ↦ csTyFn P q) (csSec_apply n γ).symm)
    (csIndNatRec P pz ps γ (csTmFn n γ).down)

/-- Natural numbers (`ℕ`) structure on `closedSmallNaturalModel`. -/
noncomputable def closedSmallNatStructure : (closedSmallNaturalModel.{v}).NatStructure where
  toNatFormation := csNatFormation.{v}
  indNat P pz ps n := mkCsTm _ (csIndNatElim P pz ps n)
  indNat_zero {Γ} P pz ps := Tm.ext <| csTm_val_ext rfl fun γ ↦ by
    refine (csTmFn_mkCsTm _ (csIndNatElim P pz ps _) γ).trans
      (eq_of_heq ((cast_heq _ _).trans ?_))
    rw [congrArg ULift.down (csTmFn_zero Γ γ)]
    exact cast_heq _ _
  indNat_succ_val {Γ} P pz ps n := by
    let M₀ := closedSmallNaturalModel.{v}
    let ν := csNatFormation.{v}
    let ind : M₀.Tm Γ (M₀.wkTy (M₀.sec n) P) := mkCsTm _ (csIndNatElim P pz ps n)
    have hcons (γ : Γ) : M₀.cons (M₀.sec n) ind γ =
        ⟨⟨γ, ULift.up (csTmFn n γ).down⟩, csIndNatRec P pz ps γ (csTmFn n γ).down⟩ := by
      rw [csCons_apply]
      refine sigma_mk_eq_b (csSec_apply n γ) (eq_of_heq ((cast_heq _ _).trans
        ((cast_heq _ _).trans ((heq_of_eq (csTmFn_mkCsTm _ (csIndNatElim P pz ps n) γ)).trans
          (cast_heq _ _)))))
    have hty : M₀.wkTy (M₀.cons (M₀.sec n) ind) (M₀.wkTy (ν.stepSuccSub P) P) =
        M₀.wkTy (M₀.sec (ν.succ n)) P := csTy_ext fun γ ↦ by
      rw [csTyFn_wk, csTyFn_wk, csTyFn_wk]
      refine congrArg (fun q ↦ csTyFn P q) (((congrArg (ν.stepSuccSub P) (hcons γ)).trans
        (csNat_stepSuccSub_apply P γ _ _)).trans ?_)
      rw [csSec_apply, csTmFn_succ]
    refine (csTm_wk_val_ext (M₀.cons (M₀.sec n) ind) ps _ hty fun γ ↦ ?_).symm
    refine (eq_of_heq ?_).trans (csTmFn_mkCsTm _ (csIndNatElim P pz ps (ν.succ n)) γ).symm
    have hs : (csTmFn (ν.succ n) γ).down = (csTmFn n γ).down + 1 :=
      congrArg ULift.down (csTmFn_succ n γ)
    refine (cast_heq _ _).trans ((congr_arg_heq (csTmFn ps) (hcons γ)).trans ?_)
    have hstep : ∀ k (hk : (csTmFn (ν.succ n) γ).down = k + 1) (hk' : (csTmFn n γ).down = k),
        HEq (csTmFn ps ⟨⟨γ, ULift.up (csTmFn n γ).down⟩, csIndNatRec P pz ps γ (csTmFn n γ).down⟩)
          (csIndNatRec P pz ps γ (csTmFn (ν.succ n) γ).down) := by
      intro k hk hk'
      rw [hk, hk']
      exact (cast_heq _ _).symm
    exact (hstep _ hs rfl).trans (cast_heq _ _).symm
  indNat_wk_val {Δ Γ} σ P pz ps n := by
    let M₀ := closedSmallNaturalModel.{v}
    let ν := csNatFormation.{v}
    let P' := M₀.wkTy (ν.liftNatCtx σ) P
    let pz' := (pz.wk σ).cast (M₀.wkTy_eq_of_comp_eq (ν.sec_zero_liftNatCtx σ).symm P)
    let ps' := (ps.wk (M₀.liftSub (ν.liftNatCtx σ) P)).cast
      (M₀.wkTy_eq_of_comp_eq (ν.stepSuccSub_liftNatCtx σ P).symm P)
    let n' := (n.wk σ).cast (ν.natTy_wk σ)
    refine csTm_wk_val_ext σ _ _ (csSec_liftSubEq_ty σ (ν.natTy_wk σ) n P) fun δ ↦ ?_
    have hLift (k : ℕ) : ν.liftNatCtx σ ⟨δ, ULift.up k⟩ = ⟨σ δ, ULift.up k⟩ :=
      (csLiftSubEq_apply σ (ν.natTy_wk σ) δ (ULift.up k)).trans (sigma_mk_eq_b rfl rfl)
    have hind : ∀ k : ℕ, HEq (csIndNatRec P pz ps (σ δ) k) (csIndNatRec P' pz' ps' δ k) := by
      intro k
      induction k with
      | zero =>
        exact (cast_heq _ _).trans ((csTmFn_cast_wk_heq σ _ pz δ).trans (cast_heq _ _).symm)
      | succ k ih =>
        refine (cast_heq _ _).trans ((HEq.trans (congr_arg_heq (csTmFn ps) ?_)
          (csTmFn_cast_wk_heq (M₀.liftSub (ν.liftNatCtx σ) P) _ ps _)).trans (cast_heq _ _).symm)
        exact ((csLiftSub_apply (ν.liftNatCtx σ) P ⟨δ, ULift.up k⟩ _).trans
          (sigma_mk_eq_b (hLift k) (eq_of_heq ((cast_heq _ _).trans
            ((cast_heq _ _).trans ih.symm))))).symm
    have hkn : (csTmFn n (σ δ)).down = (csTmFn n' δ).down :=
      (congrArg ULift.down ((csTmFn_wk σ n δ).trans (cast_eq _ _))).symm
    refine (congrArg (cast _) (csTmFn_mkCsTm _ (csIndNatElim P pz ps n) (σ δ))).trans
      ((eq_of_heq ?_).trans (csTmFn_mkCsTm _ (csIndNatElim P' pz' ps' n') δ).symm)
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    rw [hkn]
    exact (hind _).trans (cast_heq _ _).symm

/-- `closedSmallCumulativeLift.liftTy` maps `closedSmallNatStructure.natTy` to
`setNatStructure.natTy`. -/
@[simp] lemma csLiftTy_natTy (Γ : Type (v + 1)) :
    closedSmallCumulativeLift.{v}.liftTy (closedSmallNatStructure.{v}.natTy Γ) =
      setNatStructure.{v}.natTy Γ := setTy_ext fun γ ↦ (setTyFn_natTy Γ γ).symm

private lemma csLiftTm_zero (Γ : Type (v + 1)) :
    (closedSmallCumulativeLift.{v}.liftTm (closedSmallNatStructure.{v}.zero Γ)).cast
      (csLiftTy_natTy Γ) = setNatStructure.{v}.zero Γ := Tm.ext <| setTm_val_ext rfl fun γ ↦
  (congrArg (cast _) (setTmFn_cast _ _ γ)).trans (eq_of_heq ((cast_heq _ _).trans
    ((cast_heq _ _).trans ((heq_of_eq ((csTmFn_zero Γ γ).trans (setTmFn_zero Γ γ).symm)).trans
      (cast_heq _ _)))))

private lemma csLiftTm_succ {Γ : Type (v + 1)}
    (n : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallNatStructure.{v}.natTy Γ)) :
    (closedSmallCumulativeLift.{v}.liftTm (closedSmallNatStructure.{v}.succ n)).cast
      (csLiftTy_natTy Γ) =
      setNatStructure.{v}.succ ((closedSmallCumulativeLift.{v}.liftTm n).cast
        (csLiftTy_natTy Γ)) := Tm.ext <| setTm_val_ext rfl fun γ ↦ by
  rw [setTmFn_cast]
  have h1 := setTmFn_succ ((closedSmallCumulativeLift.{v}.liftTm n).cast (csLiftTy_natTy Γ)) γ
  have hdn : (cast (setTyFn_natTy Γ γ)
      (setTmFn ((closedSmallCumulativeLift.{v}.liftTm n).cast (csLiftTy_natTy Γ)) γ)).down =
      (csTmFn n γ).down :=
    congrArg ULift.down (eq_of_heq ((cast_heq _ _).trans ((heq_of_eq (setTmFn_cast _ _ γ)).trans
      (cast_heq _ _))))
  rw [hdn] at h1
  exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
    ((heq_of_eq ((csTmFn_succ n γ).trans h1.symm)).trans (cast_heq _ _))))

private noncomputable def csNatNum :
    ℕ → (closedSmallNaturalModel.{v}).Tm PUnit.{v + 2}
      (closedSmallNatStructure.{v}.natTy PUnit.{v + 2})
  | 0 => closedSmallNatStructure.zero PUnit.{v + 2}
  | k + 1 => closedSmallNatStructure.succ (csNatNum k)

private noncomputable def setNatNum :
    ℕ → (setNaturalModel.{v}).Tm PUnit.{v + 2} (setNatStructure.{v}.natTy PUnit.{v + 2})
  | 0 => setNatStructure.zero PUnit.{v + 2}
  | k + 1 => setNatStructure.succ (setNatNum k)

private lemma csTmFn_csNatNum : ∀ k : ℕ, csTmFn (csNatNum.{v} k) PUnit.unit = ULift.up k
  | 0 => csTmFn_zero PUnit.{v + 2} PUnit.unit
  | k + 1 => (csTmFn_succ (csNatNum k) PUnit.unit).trans
      (congrArg (fun u : ULift.{v + 1, 0} ℕ ↦ ULift.up (u.down + 1)) (csTmFn_csNatNum k))

private lemma csLiftTm_csNatNum : ∀ k : ℕ,
    (closedSmallCumulativeLift.{v}.liftTm (csNatNum.{v} k)).cast (csLiftTy_natTy PUnit.{v + 2}) =
      setNatNum.{v} k
  | 0 => csLiftTm_zero PUnit.{v + 2}
  | k + 1 =>
      (csLiftTm_succ (csNatNum k)).trans (congrArg setNatStructure.succ (csLiftTm_csNatNum k))

/-- Fiberwise characterization of `closedSmallNatStructure.natTy`. -/
@[simp] lemma csTyFn_natTy (Γ : Type (v + 1)) (γ : Γ) :
    csTyFn (closedSmallNatStructure.{v}.natTy Γ) γ = ULift.{v + 1, 0} ℕ := by rfl

/-- `CumulativeNat` compatibility of `closedSmallCumulativeLift`
(Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15). -/
theorem closedSmallCumulativeNat :
    CumulativeNat closedSmallCumulativeLift.{v} closedSmallNatStructure.{v}
      setNatStructure.{v} where
  liftTy_natTy := csLiftTy_natTy
  liftTm_zero := csLiftTm_zero
  liftTm_succ := csLiftTm_succ
  liftTm_indNat_val {Γ} P pz ps n := by
    let M₀ := closedSmallNaturalModel.{v}
    let M₁ := setNaturalModel.{v}
    let L := closedSmallCumulativeLift.{v}
    refine setTm_val_eq_of_const_wk (L.wkTy_sec_liftExtCast (csLiftTy_natTy Γ) P rfl) _ _ fun γ ↦ ?_
    let σ : PUnit.{v + 2} ⟶ Γ := TypeCat.ofHom fun _ ↦ γ
    let τ := L.liftExtCast (csLiftTy_natTy Γ)
    let P₁ := M₁.wkTy τ (L.liftTy P)
    have hLwk := congrArg (· ≫ L.liftTmMor) (closedSmallNatStructure.indNat_wk_val σ P pz ps n)
    change (uliftYoneda.{v + 2}.map σ ≫ (closedSmallNatStructure.indNat P pz ps n).val) ≫
        L.liftTmMor = _
    rw [hLwk, Tm.wk_val, setNatStructure.indNat_wk_val]
    let P₀' := M₀.wkTy (closedSmallNatStructure.liftNatCtx σ) P
    let pz₀' := (pz.wk σ).cast
      (M₀.wkTy_eq_of_comp_eq (closedSmallNatStructure.sec_zero_liftNatCtx σ).symm P)
    let ps₀' := (ps.wk (M₀.liftSub (closedSmallNatStructure.liftNatCtx σ) P)).cast
      (M₀.wkTy_eq_of_comp_eq (closedSmallNatStructure.stepSuccSub_liftNatCtx σ P).symm P)
    let P₁' := M₁.wkTy (setNatStructure.liftNatCtx σ) P₁
    have hind : ∀ (pz₁ : M₁.Tm Γ (M₁.wkTy (M₁.sec (setNatStructure.zero Γ)) P₁))
        (hpz : pz₁.val = (L.liftTm pz).val)
        (ps₁ : M₁.Tm (setNatStructure.stepCtx P₁) (M₁.wkTy (setNatStructure.stepSuccSub P₁) P₁))
        (hps : ps₁.val = uliftYoneda.{v + 2}.map (M₁.liftSub τ (L.liftTy P) ≫
          L.liftExtFrom (M₀.ext Γ (closedSmallNatStructure.natTy Γ)) P) ≫ (L.liftTm ps).val)
        (k : ℕ),
        (closedSmallNatStructure.indNat P₀' pz₀' ps₀' (csNatNum k)).val ≫ L.liftTmMor =
          (setNatStructure.indNat P₁'
            ((pz₁.wk σ).cast
              (M₁.wkTy_eq_of_comp_eq (setNatStructure.sec_zero_liftNatCtx σ).symm P₁))
            ((ps₁.wk (M₁.liftSub (setNatStructure.liftNatCtx σ) P₁)).cast
              (M₁.wkTy_eq_of_comp_eq (setNatStructure.stepSuccSub_liftNatCtx σ P₁).symm P₁))
            (setNatNum k)).val := by
      intro pz₁ hpz ps₁ hps k
      induction k with
      | zero =>
        rw [csNatNum, setNatNum, closedSmallNatStructure.indNat_zero, setNatStructure.indNat_zero,
          Tm.cast_val, Tm.wk_val, Tm.cast_val, Tm.wk_val, hpz]
        rfl
      | succ k ih =>
        rw [csNatNum, setNatNum, closedSmallNatStructure.indNat_succ_val,
          setNatStructure.indNat_succ_val, Category.assoc]
        dsimp only [ps₀']
        simp only [Tm.cast_val, Tm.wk_val, hps, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
        have hsecNat : M₁.sec (setNatNum k) ≫ setNatStructure.liftNatCtx σ ≫ τ =
            M₀.sec (csNatNum k) ≫ closedSmallNatStructure.liftNatCtx σ := by
          have hp : (M₁.sec (setNatNum k) ≫ setNatStructure.liftNatCtx σ ≫ τ) ≫
              M₀.proj Γ (closedSmallNatStructure.natTy Γ) =
              (M₀.sec (csNatNum k) ≫ closedSmallNatStructure.liftNatCtx σ) ≫
                M₀.proj Γ (closedSmallNatStructure.natTy Γ) := by
            change (M₁.sec _ ≫ M₁.liftSubEq σ _ ≫ M₁.castExt _ ≫ L.liftExtFrom Γ _) ≫ M₀.proj _ _ =
              (M₀.sec _ ≫ M₀.liftSubEq σ _) ≫ M₀.proj _ _
            rw [Category.assoc, Category.assoc, Category.assoc, L.liftExtFrom_proj,
              M₁.castExt_proj, M₁.liftSubEq_proj, M₁.sec_proj_assoc, Category.assoc,
              M₀.liftSubEq_proj, M₀.sec_proj_assoc]
          refine M₀.ext_hom hp (L.isPullback_lift.hom_ext ?_ ?_)
          · change uliftYoneda.{v + 2}.map (M₁.sec _ ≫ M₁.liftSubEq σ _ ≫ M₁.castExt _ ≫
                L.liftExtFrom Γ _) ≫ (M₀.var _ _).val ≫ L.liftTmMor =
              (uliftYoneda.{v + 2}.map (M₀.sec _ ≫ M₀.liftSubEq σ _) ≫ (M₀.var _ _).val) ≫
                L.liftTmMor
            simp only [CategoryTheory.Functor.map_comp, Category.assoc]
            rw [L.liftExtFrom_var_val, M₁.castExt_var_val, M₁.liftSubEq_var_val, M₁.sec_var_val,
              ← Category.assoc (uliftYoneda.{v + 2}.map (M₀.liftSubEq σ _)), M₀.liftSubEq_var_val,
              ← Category.assoc (uliftYoneda.{v + 2}.map (M₀.sec _)), M₀.sec_var_val,
              ← csLiftTm_csNatNum k, Tm.cast_val]
            rfl
          · rw [Category.assoc, (M₀.var _ _).over, Category.assoc, (M₀.var _ _).over]
            exact (M₀.wkTy_comp _ _ _).symm.trans
              ((congrArg (fun ρ ↦ M₀.wkTy ρ _) hp).trans (M₀.wkTy_comp _ _ _))
        let pz₁' := (pz₁.wk σ).cast
          (M₁.wkTy_eq_of_comp_eq (setNatStructure.sec_zero_liftNatCtx σ).symm P₁)
        let ps₁' := (ps₁.wk (M₁.liftSub (setNatStructure.liftNatCtx σ) P₁)).cast
          (M₁.wkTy_eq_of_comp_eq (setNatStructure.stepSuccSub_liftNatCtx σ P₁).symm P₁)
        have hcons : ((M₁.cons (M₁.sec (setNatNum k))
              (setNatStructure.indNat P₁' pz₁' ps₁' (setNatNum k)) ≫
              M₁.liftSub (setNatStructure.liftNatCtx σ) P₁) ≫
              M₁.liftSub τ (L.liftTy P)) ≫
              L.liftExtFrom (M₀.ext Γ (closedSmallNatStructure.natTy Γ)) P =
            M₀.cons (M₀.sec (csNatNum k))
              (closedSmallNatStructure.indNat P₀' pz₀' ps₀' (csNatNum k)) ≫
              M₀.liftSub (closedSmallNatStructure.liftNatCtx σ) P := by
          have hp : (((M₁.cons (M₁.sec (setNatNum k))
                (setNatStructure.indNat P₁' pz₁' ps₁' (setNatNum k)) ≫
                M₁.liftSub (setNatStructure.liftNatCtx σ) P₁) ≫
                M₁.liftSub τ (L.liftTy P)) ≫
                L.liftExtFrom (M₀.ext Γ (closedSmallNatStructure.natTy Γ)) P) ≫ M₀.proj _ P =
              (M₀.cons (M₀.sec (csNatNum k))
                (closedSmallNatStructure.indNat P₀' pz₀' ps₀' (csNatNum k)) ≫
                M₀.liftSub (closedSmallNatStructure.liftNatCtx σ) P) ≫ M₀.proj _ P := by
            rw [Category.assoc, L.liftExtFrom_proj, Category.assoc, M₁.liftSub_proj,
              Category.assoc, M₁.liftSub_proj_assoc, M₁.proj_cons_assoc,
              Category.assoc, M₀.liftSub_proj, M₀.proj_cons_assoc]
            exact hsecNat
          refine M₀.ext_hom hp (L.isPullback_lift.hom_ext ?_ ?_)
          · simp only [CategoryTheory.Functor.map_comp, Category.assoc]
            rw [L.liftExtFrom_var_val, M₁.liftSub_var_val, M₁.liftSub_var_val, M₁.var_cons_val,
              ← Category.assoc (uliftYoneda.{v + 2}.map (M₀.liftSub _ P)), M₀.liftSub_var_val,
              ← Category.assoc (uliftYoneda.{v + 2}.map (M₀.cons _ _)), M₀.var_cons_val, ih]
          · change (uliftYoneda.{v + 2}.map _ ≫ (M₀.var _ _).val) ≫ M₀.tp =
              (uliftYoneda.{v + 2}.map _ ≫ (M₀.var _ _).val) ≫ M₀.tp
            rw [Category.assoc, (M₀.var _ _).over,
              Category.assoc (uliftYoneda.{v + 2}.map (M₀.cons _ _ ≫ _)), (M₀.var _ _).over]
            exact (M₀.wkTy_comp _ _ _).symm.trans
              ((congrArg (fun ρ ↦ M₀.wkTy ρ _) hp).trans (M₀.wkTy_comp _ _ _))
        change (uliftYoneda.{v + 2}.map (M₀.cons (M₀.sec (csNatNum k))
              (closedSmallNatStructure.indNat P₀' pz₀' ps₀' (csNatNum k)) ≫
              M₀.liftSub (closedSmallNatStructure.liftNatCtx σ) P) ≫ ps.val) ≫ L.liftTmMor =
          uliftYoneda.{v + 2}.map (((M₁.cons (M₁.sec (setNatNum k))
              (setNatStructure.indNat P₁' pz₁' ps₁' (setNatNum k)) ≫
              M₁.liftSub (setNatStructure.liftNatCtx σ) P₁) ≫
              M₁.liftSub τ (L.liftTy P)) ≫
              L.liftExtFrom (M₀.ext Γ (closedSmallNatStructure.natTy Γ)) P) ≫ (L.liftTm ps).val
        rw [hcons, Category.assoc]
        rfl
    let k := (csTmFn n γ).down
    have hn₀ : (n.wk σ).cast (closedSmallNatStructure.natTy_wk σ) = csNatNum k :=
      Tm.ext <| csTm_val_ext rfl fun _ ↦ by
        rw [csTmFn_cast, csTmFn_wk, cast_eq, csTmFn_csNatNum]
        rfl
    have hn₁ : (((L.liftTm n).cast (csLiftTy_natTy Γ)).wk σ).cast
        (setNatStructure.natTy_wk σ) = setNatNum k := by
      rw [← csLiftTm_csNatNum k, ← hn₀]
      exact Tm.ext rfl
    rw [hn₀, hn₁]
    exact hind _ rfl _ rfl k

end ClosedSmallBaseConnectives

section ClosedSmallPushouts

private noncomputable abbrev setCoconeFib {Γ : Type (v + 1)} {S A B Y : (setNaturalModel.{v}).Ty Γ}
    (u : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (w : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) :
    (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ
      (setSigmaStructure.prod (setPiStructure.arr A Y) (setPiStructure.arr B Y))) :=
  htpyArr setPiStructure setIdStructure
    (setPiStructure.compFunc ((setSigmaStructure.fstProd (((setNaturalModel.{v}).var Γ _).cast
      (setSigmaStructure.prod_wk _ _ _))).cast (setPiStructure.arr_wk _ A Y))
      ((u.wk _).cast (setPiStructure.arr_wk _ S A)))
    (setPiStructure.compFunc ((setSigmaStructure.sndProd (((setNaturalModel.{v}).var Γ _).cast
      (setSigmaStructure.prod_wk _ _ _))).cast (setPiStructure.arr_wk _ B Y))
      ((w.wk _).cast (setPiStructure.arr_wk _ S B)))

private lemma csLiftTy_isEquivTy {Γ : Type (v + 1)} {A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (f : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr A B)) :
    closedSmallCumulativeLift.{v}.liftTy
      (isEquivTy closedSmallPiStructure closedSmallSigmaStructure closedSmallIdStructure f) =
      isEquivTy setPiStructure setSigmaStructure setIdStructure
        ((closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr A B)) := by
  let M₀ := closedSmallNaturalModel.{v}
  let M₁ := setNaturalModel.{v}
  let L := closedSmallCumulativeLift.{v}
  let f₁ := (L.liftTm f).cast (csLiftTy_arr A B)
  have hproj (Z : M₀.Ty Γ) : M₁.wkTy (L.liftExtFrom Γ (closedSmallPiStructure.arr B A))
      (L.liftTy (M₀.wkTy (M₀.proj Γ (closedSmallPiStructure.arr B A)) Z)) =
      M₁.wkTy (M₁.castExt (csLiftTy_arr B A))
        (M₁.wkTy (M₁.proj Γ (setPiStructure.arr (L.liftTy B) (L.liftTy A))) (L.liftTy Z)) := by
    rw [L.liftTy_wk, ← M₀.wkTy_comp, L.liftExtFrom_proj, ← M₁.wkTy_comp, M₁.castExt_proj,
      L.liftTy_wk]
  have hvar : uliftYoneda.{v + 2}.map (L.liftExtFrom Γ (closedSmallPiStructure.arr B A)) ≫
      (L.liftTm ((M₀.var Γ (closedSmallPiStructure.arr B A)).cast
        (closedSmallPiStructure.arr_wk _ B A))).val =
      uliftYoneda.{v + 2}.map (M₁.castExt (csLiftTy_arr B A)) ≫
        ((M₁.var Γ (setPiStructure.arr (L.liftTy B) (L.liftTy A))).cast
          (setPiStructure.arr_wk _ _ _)).val := by
    rw [Tm.cast_val, M₁.castExt_var_val]
    exact L.liftExtFrom_var_val Γ _
  have hfwk : uliftYoneda.{v + 2}.map (L.liftExtFrom Γ (closedSmallPiStructure.arr B A)) ≫
      (L.liftTm ((f.wk (M₀.proj Γ (closedSmallPiStructure.arr B A))).cast
        (closedSmallPiStructure.arr_wk _ A B))).val =
      uliftYoneda.{v + 2}.map (M₁.castExt (csLiftTy_arr B A)) ≫
        ((f₁.wk (M₁.proj Γ (setPiStructure.arr (L.liftTy B) (L.liftTy A)))).cast
          (setPiStructure.arr_wk _ _ _)).val := by
    rw [Tm.cast_val, Tm.wk_val]
    change uliftYoneda.{v + 2}.map (L.liftExtFrom Γ _) ≫
        (uliftYoneda.{v + 2}.map (M₀.proj Γ _) ≫ f.val) ≫ L.liftTmMor =
      uliftYoneda.{v + 2}.map (M₁.castExt (csLiftTy_arr B A)) ≫
        uliftYoneda.{v + 2}.map (M₁.proj Γ _) ≫ f.val ≫ L.liftTmMor
    rw [Category.assoc, ← Category.assoc (uliftYoneda.{v + 2}.map (L.liftExtFrom Γ _)),
      ← CategoryTheory.Functor.map_comp, L.liftExtFrom_proj,
      ← Category.assoc (uliftYoneda.{v + 2}.map (M₁.castExt _)),
      ← CategoryTheory.Functor.map_comp, M₁.castExt_proj]
  have hSecRetr {X Y : M₀.Ty Γ}
      (u₀ : M₀.Tm (M₀.ext Γ (closedSmallPiStructure.arr B A))
        (closedSmallPiStructure.arr (M₀.wkTy (M₀.proj Γ (closedSmallPiStructure.arr B A)) Y)
          (M₀.wkTy (M₀.proj Γ (closedSmallPiStructure.arr B A)) X)))
      (v₀ : M₀.Tm (M₀.ext Γ (closedSmallPiStructure.arr B A))
        (closedSmallPiStructure.arr (M₀.wkTy (M₀.proj Γ (closedSmallPiStructure.arr B A)) X)
          (M₀.wkTy (M₀.proj Γ (closedSmallPiStructure.arr B A)) Y)))
      (u₁ : M₁.Tm (M₁.ext Γ (setPiStructure.arr (L.liftTy B) (L.liftTy A)))
        (setPiStructure.arr (M₁.wkTy (M₁.proj Γ _) (L.liftTy Y))
          (M₁.wkTy (M₁.proj Γ _) (L.liftTy X))))
      (v₁ : M₁.Tm (M₁.ext Γ (setPiStructure.arr (L.liftTy B) (L.liftTy A)))
        (setPiStructure.arr (M₁.wkTy (M₁.proj Γ _) (L.liftTy X))
          (M₁.wkTy (M₁.proj Γ _) (L.liftTy Y))))
      (hu : uliftYoneda.{v + 2}.map (L.liftExtFrom Γ (closedSmallPiStructure.arr B A)) ≫
        (L.liftTm u₀).val = uliftYoneda.{v + 2}.map (M₁.castExt (csLiftTy_arr B A)) ≫ u₁.val)
      (hv : uliftYoneda.{v + 2}.map (L.liftExtFrom Γ (closedSmallPiStructure.arr B A)) ≫
        (L.liftTm v₀).val = uliftYoneda.{v + 2}.map (M₁.castExt (csLiftTy_arr B A)) ≫ v₁.val) :
      L.liftTy (closedSmallSigmaStructure.sigma (closedSmallPiStructure.arr B A)
        (htpyArr closedSmallPiStructure closedSmallIdStructure
          (closedSmallPiStructure.compFunc u₀ v₀)
          (closedSmallPiStructure.idFunc (M₀.wkTy (M₀.proj Γ _) X)))) =
      setSigmaStructure.sigma (setPiStructure.arr (L.liftTy B) (L.liftTy A))
        (htpyArr setPiStructure setIdStructure (setPiStructure.compFunc u₁ v₁)
          (setPiStructure.idFunc (M₁.wkTy (M₁.proj Γ _) (L.liftTy X)))) := by
    rw [closedSmallCumulativeSigma.liftTy_sigma]
    refine setSigmaStructure.sigma_congr (csLiftTy_arr B A) ?_
    rw [csLiftTy_htpyArr, htpyArr_wk, htpyArr_wk]
    refine htpyArr_congr setPiStructure setIdStructure (hproj X) (hproj X) ?_ ?_
    · rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, csLiftTm_compFunc_val,
        setPiStructure.compFunc_wk_val, Tm.cast_val, Tm.wk_val, setPiStructure.compFunc_wk_val]
      exact setPiStructure.compFunc_val_congr (hproj X) (hproj Y) (hproj X) hu hv
    · rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, csLiftTm_idFunc_val, setPiStructure.idFunc_wk_val,
        Tm.cast_val, Tm.wk_val, setPiStructure.idFunc_wk_val]
      exact setPiStructure.idFunc_val_congr (hproj X)
  change L.liftTy (closedSmallSigmaStructure.prod _ _) = setSigmaStructure.prod _ _
  rw [csLiftTy_prod]
  exact congrArg₂ setSigmaStructure.prod (hSecRetr _ _ _ _ hfwk hvar) (hSecRetr _ _ _ _ hvar hfwk)

private lemma csLiftTy_coconeTy_fiber {Γ : Type (v + 1)}
    {S A B Y : (closedSmallNaturalModel.{v}).Ty Γ}
    (f : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S A))
    (g : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S B)) :
    let M₀ := closedSmallNaturalModel.{v}
    let M₁ := setNaturalModel.{v}
    let L := closedSmallCumulativeLift.{v}
    let IJ₀ := closedSmallSigmaStructure.prod
      (closedSmallPiStructure.arr A Y) (closedSmallPiStructure.arr B Y)
    let hIJ : L.liftTy IJ₀ = setSigmaStructure.prod
      (setPiStructure.arr (L.liftTy A) (L.liftTy Y))
      (setPiStructure.arr (L.liftTy B) (L.liftTy Y)) := by
      rw [csLiftTy_prod, csLiftTy_arr, csLiftTy_arr]
    M₁.wkTy (L.liftExtFrom Γ IJ₀) (L.liftTy (htpyArr closedSmallPiStructure closedSmallIdStructure
      (closedSmallPiStructure.compFunc
        ((closedSmallSigmaStructure.fstProd ((M₀.var Γ IJ₀).cast
          (closedSmallSigmaStructure.prod_wk _ _ _))).cast (closedSmallPiStructure.arr_wk _ A Y))
        ((f.wk _).cast (closedSmallPiStructure.arr_wk _ S A)))
      (closedSmallPiStructure.compFunc
        ((closedSmallSigmaStructure.sndProd ((M₀.var Γ IJ₀).cast
          (closedSmallSigmaStructure.prod_wk _ _ _))).cast (closedSmallPiStructure.arr_wk _ B Y))
        ((g.wk _).cast (closedSmallPiStructure.arr_wk _ S B))))) =
    M₁.wkTy (M₁.castExt hIJ) (setCoconeFib (Y := L.liftTy Y)
      ((L.liftTm f).cast (csLiftTy_arr S A)) ((L.liftTm g).cast (csLiftTy_arr S B))) := by
  intro M₀ M₁ L IJ₀ hIJ
  let IJ₁ := setSigmaStructure.prod
    (setPiStructure.arr (L.liftTy A) (L.liftTy Y)) (setPiStructure.arr (L.liftTy B) (L.liftTy Y))
  have hproj (Z : M₀.Ty Γ) : M₁.wkTy (L.liftExtFrom Γ IJ₀)
      (L.liftTy (M₀.wkTy (M₀.proj Γ IJ₀) Z)) =
      M₁.wkTy (M₁.castExt hIJ) (M₁.wkTy (M₁.proj Γ IJ₁) (L.liftTy Z)) := by
    rw [L.liftTy_wk, ← M₀.wkTy_comp, L.liftExtFrom_proj, ← M₁.wkTy_comp, M₁.castExt_proj,
      L.liftTy_wk]
  have hArr (Z : M₀.Ty Γ) : M₁.wkTy (L.liftExtFrom Γ IJ₀)
      (L.liftTy (M₀.wkTy (M₀.proj Γ IJ₀) (closedSmallPiStructure.arr Z Y))) =
      M₁.wkTy (M₁.castExt hIJ) (M₁.wkTy (M₁.proj Γ IJ₁)
        (setPiStructure.arr (L.liftTy Z) (L.liftTy Y))) := by
    rw [hproj, csLiftTy_arr]
  have hvar : uliftYoneda.{v + 2}.map (L.liftExtFrom Γ IJ₀) ≫ (L.liftTm (M₀.var Γ IJ₀)).val =
      uliftYoneda.{v + 2}.map (M₁.castExt hIJ) ≫ (M₁.var Γ IJ₁).val := by
    rw [M₁.castExt_var_val]
    exact L.liftExtFrom_var_val Γ IJ₀
  have hwk (Z : M₀.Ty Γ) (u : M₀.Tm Γ (closedSmallPiStructure.arr S Z)) :
      uliftYoneda.{v + 2}.map (L.liftExtFrom Γ IJ₀) ≫
        (L.liftTm ((u.wk (M₀.proj Γ IJ₀)).cast (closedSmallPiStructure.arr_wk _ S Z))).val =
      uliftYoneda.{v + 2}.map (M₁.castExt hIJ) ≫
        ((((L.liftTm u).cast (csLiftTy_arr S Z)).wk (M₁.proj Γ IJ₁)).cast
          (setPiStructure.arr_wk _ _ _)).val := by
    rw [Tm.cast_val, Tm.wk_val]
    change uliftYoneda.{v + 2}.map (L.liftExtFrom Γ IJ₀) ≫
        (uliftYoneda.{v + 2}.map (M₀.proj Γ IJ₀) ≫ u.val) ≫ L.liftTmMor =
      uliftYoneda.{v + 2}.map (M₁.castExt hIJ) ≫
        uliftYoneda.{v + 2}.map (M₁.proj Γ IJ₁) ≫ u.val ≫ L.liftTmMor
    rw [Category.assoc, ← Category.assoc (uliftYoneda.{v + 2}.map (L.liftExtFrom Γ IJ₀)),
      ← CategoryTheory.Functor.map_comp, L.liftExtFrom_proj,
      ← Category.assoc (uliftYoneda.{v + 2}.map (M₁.castExt hIJ)),
      ← CategoryTheory.Functor.map_comp, M₁.castExt_proj]
  rw [csLiftTy_htpyArr, htpyArr_wk, htpyArr_wk]
  refine htpyArr_congr setPiStructure setIdStructure (hproj S) (hproj Y) ?_ ?_
  · rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, csLiftTm_compFunc_val, setPiStructure.compFunc_wk_val,
      Tm.cast_val, Tm.wk_val, setPiStructure.compFunc_wk_val]
    refine setPiStructure.compFunc_val_congr (hproj S) (hproj A) (hproj Y) ?_ (hwk A f)
    simp only [Tm.cast_val, Tm.wk_val]
    rw [setSigmaStructure.fstProd_wk_val]
    have hfst := congrArg Tm.val (closedSmallCumulativeSigma.liftTm_fst
      ((M₀.var Γ IJ₀).cast (closedSmallSigmaStructure.prod_wk (M₀.proj Γ IJ₀) _ _)))
    have hfst' : uliftYoneda.{v + 2}.map (L.liftExtFrom Γ IJ₀) ≫
        (L.liftTm ((closedSmallSigmaStructure.fstProd ((M₀.var Γ IJ₀).cast
          (closedSmallSigmaStructure.prod_wk (M₀.proj Γ IJ₀) _ _))).cast
          (closedSmallPiStructure.arr_wk _ A Y))).val =
        uliftYoneda.{v + 2}.map (L.liftExtFrom Γ IJ₀) ≫
          (setSigmaStructure.fstProd ((L.liftTm ((M₀.var Γ IJ₀).cast
            (closedSmallSigmaStructure.prod_wk (M₀.proj Γ IJ₀) _ _))).cast
            (csLiftTy_prod _ _))).val :=
      congrArg (uliftYoneda.{v + 2}.map _ ≫ ·) (hfst.trans ((show ∀ {U : M₁.Ty (M₀.ext Γ IJ₀)}
        {V₁ V₂ : M₁.Ty (M₁.ext (M₀.ext Γ IJ₀) U)}, V₁ = V₂ →
        ∀ {q₁ : M₁.Tm _ (setSigmaStructure.sigma U V₁)}
          {q₂ : M₁.Tm _ (setSigmaStructure.sigma U V₂)},
          q₁.val = q₂.val → (setSigmaStructure.fst q₁).val = (setSigmaStructure.fst q₂).val by
        rintro _ _ _ rfl _ _ hq
        rw [Tm.ext hq])
        (by rw [L.liftTy_wk, ← M₀.wkTy_comp, L.liftExtFrom_proj, L.liftTy_wk]) rfl))
    rw [hfst', setSigmaStructure.fstProd_wk_val]
    exact setSigmaStructure.fstProd_val_congr (hArr A) (hArr B) hvar
  · rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, csLiftTm_compFunc_val, setPiStructure.compFunc_wk_val,
      Tm.cast_val, Tm.wk_val, setPiStructure.compFunc_wk_val]
    refine setPiStructure.compFunc_val_congr (hproj S) (hproj B) (hproj Y) ?_ (hwk B g)
    simp only [Tm.cast_val, Tm.wk_val]
    rw [setSigmaStructure.sndProd_wk_val]
    have hsnd := closedSmallCumulativeSigma.liftTm_snd_val
      ((M₀.var Γ IJ₀).cast (closedSmallSigmaStructure.prod_wk (M₀.proj Γ IJ₀) _ _))
    have hsnd' : uliftYoneda.{v + 2}.map (L.liftExtFrom Γ IJ₀) ≫
        (L.liftTm ((closedSmallSigmaStructure.sndProd ((M₀.var Γ IJ₀).cast
          (closedSmallSigmaStructure.prod_wk (M₀.proj Γ IJ₀) _ _))).cast
          (closedSmallPiStructure.arr_wk _ B Y))).val =
        uliftYoneda.{v + 2}.map (L.liftExtFrom Γ IJ₀) ≫
          (setSigmaStructure.sndProd ((L.liftTm ((M₀.var Γ IJ₀).cast
            (closedSmallSigmaStructure.prod_wk (M₀.proj Γ IJ₀) _ _))).cast
            (csLiftTy_prod _ _))).val :=
      congrArg (uliftYoneda.{v + 2}.map _ ≫ ·) (hsnd.trans ((show ∀ {U : M₁.Ty (M₀.ext Γ IJ₀)}
        {V₁ V₂ : M₁.Ty (M₁.ext (M₀.ext Γ IJ₀) U)}, V₁ = V₂ →
        ∀ {q₁ : M₁.Tm _ (setSigmaStructure.sigma U V₁)}
          {q₂ : M₁.Tm _ (setSigmaStructure.sigma U V₂)},
          q₁.val = q₂.val → (setSigmaStructure.snd q₁).val = (setSigmaStructure.snd q₂).val by
        rintro _ _ _ rfl _ _ hq
        rw [Tm.ext hq])
        (by rw [L.liftTy_wk, ← M₀.wkTy_comp, L.liftExtFrom_proj, L.liftTy_wk]) rfl))
    rw [hsnd', setSigmaStructure.sndProd_wk_val]
    exact setSigmaStructure.sndProd_val_congr (hArr A) (hArr B) hvar

private lemma csLiftTy_coconeTy {Γ : Type (v + 1)} {S A B Y : (closedSmallNaturalModel.{v}).Ty Γ}
    (f : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S A))
    (g : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S B)) :
    closedSmallCumulativeLift.{v}.liftTy
      (coconeTy closedSmallPiStructure closedSmallSigmaStructure closedSmallIdStructure f g Y) =
      coconeTy setPiStructure setSigmaStructure setIdStructure
        ((closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr S A))
        ((closedSmallCumulativeLift.{v}.liftTm g).cast (csLiftTy_arr S B))
        (closedSmallCumulativeLift.{v}.liftTy Y) := by
  change closedSmallCumulativeLift.{v}.liftTy (closedSmallSigmaStructure.sigma _ _) =
    setSigmaStructure.sigma _ _
  rw [closedSmallCumulativeSigma.liftTy_sigma]
  exact setSigmaStructure.sigma_congr (by rw [csLiftTy_prod, csLiftTy_arr, csLiftTy_arr])
    (csLiftTy_coconeTy_fiber f g)

private noncomputable def csPushoutTy {Γ : Type (v + 1)}
    {S A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (f : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S A))
    (g : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S B)) :
    (closedSmallNaturalModel.{v}).Ty Γ :=
  mkClosedSmallTy fun γ ↦
    ⟨setTyFn (setHomotopyPushoutUP.pushout
      ((closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr S A))
      ((closedSmallCumulativeLift.{v}.liftTm g).cast (csLiftTy_arr S B))) γ, by
      rw [setHomotopyPushoutUP_pushout, setTyFn_pushoutTy]
      exact pushout_mem_closedSmallTypes (csTyFn_mem S γ) (csTyFn_mem A γ) (csTyFn_mem B γ) _ _⟩

private lemma csLiftTy_pushout {Γ : Type (v + 1)} {S A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (f : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S A))
    (g : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S B)) :
    closedSmallCumulativeLift.{v}.liftTy (csPushoutTy f g) =
      setHomotopyPushoutUP.pushout
        ((closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr S A))
        ((closedSmallCumulativeLift.{v}.liftTm g).cast (csLiftTy_arr S B)) := setTy_ext fun _ ↦ rfl

private lemma csPushoutTy_wk {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {S A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (f : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S A))
    (g : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S B)) :
    (closedSmallNaturalModel.{v}).wkTy σ (csPushoutTy f g) =
      csPushoutTy ((f.wk σ).cast (closedSmallPiStructure.arr_wk σ S A))
        ((g.wk σ).cast (closedSmallPiStructure.arr_wk σ S B)) := csTy_ext fun δ ↦ by
  change setTyFn ((setNaturalModel.{v}).wkTy σ
    (closedSmallCumulativeLift.{v}.liftTy (csPushoutTy f g))) δ =
    setTyFn (closedSmallCumulativeLift.{v}.liftTy (csPushoutTy _ _)) δ
  rw [csLiftTy_pushout, csLiftTy_pushout]
  exact congrFun (congrArg setTyFn (setHomotopyPushoutUP.pushout_wk σ _ _)) δ

private lemma csUnlift_wk_val {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {A : (closedSmallNaturalModel.{v}).Ty Γ} {B : (closedSmallNaturalModel.{v}).Ty Δ}
    (hB : (closedSmallNaturalModel.{v}).wkTy σ A = B)
    (t : (setNaturalModel.{v}).Tm Γ (closedSmallCumulativeLift.{v}.liftTy A))
    (u : (setNaturalModel.{v}).Tm Δ (closedSmallCumulativeLift.{v}.liftTy B))
    (h : uliftYoneda.{v + 2}.map σ ≫ t.val = u.val) :
    uliftYoneda.{v + 2}.map σ ≫ ((closedSmallCumulativeLift.{v}.liftTmEquiv Γ A).symm t).val =
      ((closedSmallCumulativeLift.{v}.liftTmEquiv Δ B).symm u).val :=
  closedSmallCumulativeLift.{v}.isPullback_lift.hom_ext
    (by rw [Category.assoc, closedSmallCumulativeLift.{v}.liftTmEquiv_symm_val_comp,
      closedSmallCumulativeLift.{v}.liftTmEquiv_symm_val_comp, h])
    (by
      rw [Category.assoc, ((closedSmallCumulativeLift.{v}.liftTmEquiv Γ A).symm t).over,
        ((closedSmallCumulativeLift.{v}.liftTmEquiv Δ B).symm u).over]
      exact hB)

private noncomputable def csPushoutInl {Γ : Type (v + 1)}
    {S A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (f : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S A))
    (g : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S B)) :
    (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr A (csPushoutTy f g)) :=
  (closedSmallCumulativeLift.{v}.liftTmEquiv Γ _).symm ((setHomotopyPushoutUP.inl
    ((closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr S A))
    ((closedSmallCumulativeLift.{v}.liftTm g).cast (csLiftTy_arr S B))).cast
    ((csLiftTy_arr A (csPushoutTy f g)).trans (by rw [csLiftTy_pushout])).symm)

private noncomputable def csPushoutInr {Γ : Type (v + 1)}
    {S A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (f : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S A))
    (g : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S B)) :
    (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr B (csPushoutTy f g)) :=
  (closedSmallCumulativeLift.{v}.liftTmEquiv Γ _).symm ((setHomotopyPushoutUP.inr
    ((closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr S A))
    ((closedSmallCumulativeLift.{v}.liftTm g).cast (csLiftTy_arr S B))).cast
    ((csLiftTy_arr B (csPushoutTy f g)).trans (by rw [csLiftTy_pushout])).symm)

private noncomputable def csPushoutGlue {Γ : Type (v + 1)}
    {S A B : (closedSmallNaturalModel.{v}).Ty Γ}
    (f : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S A))
    (g : (closedSmallNaturalModel.{v}).Tm Γ (closedSmallPiStructure.arr S B)) :
    (closedSmallNaturalModel.{v}).Tm Γ (htpyArr closedSmallPiStructure closedSmallIdStructure
      (closedSmallPiStructure.compFunc (csPushoutInl f g) f)
      (closedSmallPiStructure.compFunc (csPushoutInr f g) g)) :=
  (closedSmallCumulativeLift.{v}.liftTmEquiv Γ _).symm ((setHomotopyPushoutUP.glue
    ((closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr S A))
    ((closedSmallCumulativeLift.{v}.liftTm g).cast (csLiftTy_arr S B))).cast (by
      rw [csLiftTy_htpyArr]
      exact htpyArr_congr setPiStructure setIdStructure rfl (csLiftTy_pushout f g).symm
        ((csLiftTm_compFunc_val _ f).trans (setPiStructure.compFunc_val_congr rfl rfl
          (csLiftTy_pushout f g) (closedSmallCumulativeLift.{v}.liftTmEquiv_symm_val_comp _)
          rfl)).symm
        ((csLiftTm_compFunc_val _ g).trans (setPiStructure.compFunc_val_congr rfl rfl
          (csLiftTy_pushout f g) (closedSmallCumulativeLift.{v}.liftTmEquiv_symm_val_comp _)
          rfl)).symm))

private lemma setCoconeFib_cast_congr {Γ : Type (v + 1)} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ W₁ W₂ :
      (setNaturalModel.{v}).Ty Γ} (eX : X₁ = X₂) (eY : Y₁ = Y₂) (eZ : Z₁ = Z₂) (eW : W₁ = W₂)
    {u₁ : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr X₁ Y₁)}
    {u₂ : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr X₂ Y₂)} (hu : u₁.val = u₂.val)
    {v₁ : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr X₁ Z₁)}
    {v₂ : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr X₂ Z₂)} (hv : v₁.val = v₂.val)
    {K : (setNaturalModel.{v}).Ty Γ}
    (h₁ : K = setSigmaStructure.prod (setPiStructure.arr Y₁ W₁) (setPiStructure.arr Z₁ W₁))
    (h₂ : K = setSigmaStructure.prod (setPiStructure.arr Y₂ W₂) (setPiStructure.arr Z₂ W₂)) :
    (setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).castExt h₁) (setCoconeFib (Y := W₁) u₁ v₁) =
      (setNaturalModel.{v}).wkTy ((setNaturalModel.{v}).castExt h₂)
        (setCoconeFib (Y := W₂) u₂ v₂) := by
  subst eX eY eZ eW
  cases Tm.ext hu
  cases Tm.ext hv
  rfl

/-- 0-truncated set-pushout (`‖A ⊔^C B‖₀`, HoTT Book §§6.8–6.9) realization of `HomotopyPushoutUP`
on `closedSmallNaturalModel`. -/
noncomputable def closedSmallHomotopyPushoutUP :
    (closedSmallNaturalModel.{v}).HomotopyPushoutUP
      closedSmallPiStructure closedSmallSigmaStructure closedSmallIdStructure where
  pushout := csPushoutTy
  pushout_wk := csPushoutTy_wk
  inl := csPushoutInl
  inr := csPushoutInr
  inl_wk_val {_ _} σ {_ _ _} f g :=
    csUnlift_wk_val σ (by rw [closedSmallPiStructure.arr_wk, csPushoutTy_wk]) _ _
      (setHomotopyPushoutUP.inl_wk_val σ _ _)
  inr_wk_val {_ _} σ {_ _ _} f g :=
    csUnlift_wk_val σ (by rw [closedSmallPiStructure.arr_wk, csPushoutTy_wk]) _ _
      (setHomotopyPushoutUP.inr_wk_val σ _ _)
  glue := csPushoutGlue
  glue_wk_val {_ _} σ {_ _ _} f g := csUnlift_wk_val σ (by
      rw [htpyArr_wk]
      refine htpyArr_congr closedSmallPiStructure closedSmallIdStructure rfl (csPushoutTy_wk σ f g)
        ?_ ?_
      · rw [Tm.cast_val, Tm.wk_val, closedSmallPiStructure.compFunc_wk_val]
        exact closedSmallPiStructure.compFunc_val_congr rfl rfl (csPushoutTy_wk σ f g)
          (csUnlift_wk_val σ (by rw [closedSmallPiStructure.arr_wk, csPushoutTy_wk]) _ _
            (setHomotopyPushoutUP.inl_wk_val σ _ _)) rfl
      · rw [Tm.cast_val, Tm.wk_val, closedSmallPiStructure.compFunc_wk_val]
        exact closedSmallPiStructure.compFunc_val_congr rfl rfl (csPushoutTy_wk σ f g)
          (csUnlift_wk_val σ (by rw [closedSmallPiStructure.arr_wk, csPushoutTy_wk]) _ _
            (setHomotopyPushoutUP.inr_wk_val σ _ _)) rfl)
    _ _ (setHomotopyPushoutUP.glue_wk_val σ _ _)
  isPushout {Γ} {S A B} f g Y := by
    let M₀ := closedSmallNaturalModel.{v}
    let M₁ := setNaturalModel.{v}
    let L := closedSmallCumulativeLift.{v}
    let f₁ := (L.liftTm f).cast (csLiftTy_arr S A)
    let g₁ := (L.liftTm g).cast (csLiftTy_arr S B)
    let c₀ := coconeMap closedSmallPiStructure closedSmallSigmaStructure closedSmallIdStructure
      f g (csPushoutInl f g) (csPushoutInr f g) (csPushoutGlue f g) Y
    let c₁ := coconeMap setPiStructure setSigmaStructure setIdStructure f₁ g₁
      (setHomotopyPushoutUP.inl f₁ g₁) (setHomotopyPushoutUP.inr f₁ g₁)
      (setHomotopyPushoutUP.glue f₁ g₁) (L.liftTy Y)
    have hDom : L.liftTy (closedSmallPiStructure.arr (csPushoutTy f g) Y) =
        setPiStructure.arr (setHomotopyPushoutUP.pushout f₁ g₁) (L.liftTy Y) := by
      rw [csLiftTy_arr, csLiftTy_pushout]
    have hCod := csLiftTy_coconeTy f g (Y := Y)
    have hMap : (L.liftTm c₀).val = c₁.val := by
      have hTy : L.liftTy (closedSmallPiStructure.arr
          (closedSmallPiStructure.arr (csPushoutTy f g) Y)
          (coconeTy closedSmallPiStructure closedSmallSigmaStructure closedSmallIdStructure
            f g Y)) =
          setPiStructure.arr (setPiStructure.arr (setHomotopyPushoutUP.pushout f₁ g₁) (L.liftTy Y))
            (coconeTy setPiStructure setSigmaStructure setIdStructure f₁ g₁ (L.liftTy Y)) := by
        rw [csLiftTy_arr, hDom, hCod]
      refine congrArg Tm.val (show (L.liftTm c₀).cast hTy = c₁ from setArr_ext fun γ h ↦ ?_)
      let σ : PUnit.{v + 2} ⟶ Γ := TypeCat.ofHom fun _ ↦ γ
      let hTm : M₀.Tm PUnit.{v + 2}
          (closedSmallPiStructure.arr (M₀.wkTy σ (csPushoutTy f g)) (M₀.wkTy σ Y)) :=
        (mkCsTm (M₀.wkTy σ (closedSmallPiStructure.arr (csPushoutTy f g) Y)) fun _ ↦
          cast (csTyFn_wk σ _ PUnit.unit).symm
            (cast (congrFun (congrArg setTyFn hDom.symm) γ) h)).cast
          (closedSmallPiStructure.arr_wk σ (csPushoutTy f g) Y)
      let h₁ : M₁.Tm PUnit.{v + 2} (setPiStructure.arr
          (M₁.wkTy σ (setHomotopyPushoutUP.pushout f₁ g₁)) (M₁.wkTy σ (L.liftTy Y))) :=
        (L.liftTm hTm).cast (by rw [csLiftTy_arr, ← L.liftTy_wk, csLiftTy_pushout, ← L.liftTy_wk])
      let lhs := (setPiStructure.appArr (((L.liftTm c₀).cast hTy).wk σ |>.cast
        (setPiStructure.arr_wk σ _ _)) (h₁.cast (setPiStructure.arr_wk σ _ _).symm)).cast
        (coconeTy_wk setPiStructure setSigmaStructure setIdStructure σ f₁ g₁ (L.liftTy Y))
      let rhs := (setPiStructure.appArr ((c₁.wk σ).cast (setPiStructure.arr_wk σ _ _))
        (h₁.cast (setPiStructure.arr_wk σ _ _).symm)).cast
        (coconeTy_wk setPiStructure setSigmaStructure setIdStructure σ f₁ g₁ (L.liftTy Y))
      have hCocEq : lhs = rhs := by
        apply (setSigmaStructure.equiv _ _).injective
        have hFst : setSigmaStructure.fst lhs = setSigmaStructure.fst rhs := by
          let lhs₀ := (closedSmallPiStructure.appArr
            ((c₀.wk σ).cast (closedSmallPiStructure.arr_wk σ _ _))
            (hTm.cast (closedSmallPiStructure.arr_wk σ _ _).symm)).cast
            (coconeTy_wk closedSmallPiStructure closedSmallSigmaStructure
              closedSmallIdStructure σ f g Y)
          have hL0 := fst_appArr_coconeMap_wk closedSmallPiStructure closedSmallSigmaStructure
            closedSmallIdStructure σ f g (csPushoutInl f g) (csPushoutInr f g)
            (csPushoutGlue f g) hTm
          have hR0 := fst_appArr_coconeMap_wk setPiStructure setSigmaStructure setIdStructure
            σ f₁ g₁ (setHomotopyPushoutUP.inl f₁ g₁) (setHomotopyPushoutUP.inr f₁ g₁)
            (setHomotopyPushoutUP.glue f₁ g₁) h₁
          have hAppEq : lhs.val = (L.liftTm lhs₀).val := by
            have h1' := csLiftTm_appArr_val
              ((c₀.wk σ).cast (closedSmallPiStructure.arr_wk σ _ _))
              (hTm.cast (closedSmallPiStructure.arr_wk σ _ _).symm)
            rw [Tm.cast_val]
            refine Eq.trans ?_ h1'.symm
            refine setPiStructure.appArr_val_congr
              ((congrArg (M₁.wkTy σ) hDom.symm).trans (L.liftTy_wk σ _))
              ((congrArg (M₁.wkTy σ) hCod.symm).trans (L.liftTy_wk σ _)) rfl rfl
          have hFstL : (setSigmaStructure.fst lhs).val =
              (L.liftTm (closedSmallSigmaStructure.fst lhs₀)).val := by
            have h1' := congrArg Tm.val (closedSmallCumulativeSigma.liftTm_fst lhs₀)
            have hFib := csLiftTy_coconeTy_fiber
              ((f.wk σ).cast (closedSmallPiStructure.arr_wk σ S A))
              ((g.wk σ).cast (closedSmallPiStructure.arr_wk σ S B)) (Y := M₀.wkTy σ Y)
            have hProd : L.liftTy (closedSmallSigmaStructure.prod
                (closedSmallPiStructure.arr (M₀.wkTy σ A) (M₀.wkTy σ Y))
                (closedSmallPiStructure.arr (M₀.wkTy σ B) (M₀.wkTy σ Y))) =
                setSigmaStructure.prod
                  (setPiStructure.arr (M₁.wkTy σ (L.liftTy A)) (M₁.wkTy σ (L.liftTy Y)))
                  (setPiStructure.arr (M₁.wkTy σ (L.liftTy B)) (M₁.wkTy σ (L.liftTy Y))) := by
              rw [csLiftTy_prod, csLiftTy_arr, csLiftTy_arr, L.liftTy_wk, L.liftTy_wk, L.liftTy_wk]
            refine (show ∀ {U₁ U₂ : M₁.Ty PUnit.{v + 2}} (eU : U₁ = U₂)
                {V₁ : M₁.Ty (M₁.ext PUnit.{v + 2} U₁)} {V₂ : M₁.Ty (M₁.ext PUnit.{v + 2} U₂)},
                V₁ = M₁.wkTy (M₁.castExt eU) V₂ →
                ∀ {q₁ : M₁.Tm PUnit.{v + 2} (setSigmaStructure.sigma U₁ V₁)}
                  {q₂ : M₁.Tm PUnit.{v + 2} (setSigmaStructure.sigma U₂ V₂)},
                  q₁.val = q₂.val → (setSigmaStructure.fst q₁).val = (setSigmaStructure.fst q₂).val
              by
                rintro _ _ rfl _ _ hV _ _ hq
                rw [M₁.castExt_rfl, M₁.wkTy_id] at hV
                subst hV
                rw [Tm.ext hq]) hProd ?_ hAppEq.symm |>.symm.trans h1'.symm
            rw [hFib]
            exact setCoconeFib_cast_congr (L.liftTy_wk σ S).symm (L.liftTy_wk σ A).symm
              (L.liftTy_wk σ B).symm (L.liftTy_wk σ Y).symm rfl rfl _ _
          refine Tm.ext (hFstL.trans ?_)
          refine (congrArg (fun u ↦ (L.liftTm u).val) hL0).trans (Eq.trans ?_
            (congrArg Tm.val hR0).symm)
          change (L.liftTm (closedSmallSigmaStructure.pair _ _)).val =
            (setSigmaStructure.pair _ _).val
          rw [closedSmallCumulativeSigma.liftTm_pair_val]
          refine setSigmaStructure.pair_val_congr
            (by rw [csLiftTy_arr, ← L.liftTy_wk, ← L.liftTy_wk]) (by
              rw [L.liftTy_wk, ← M₀.wkTy_comp, L.liftExtFrom_proj, ← M₁.wkTy_comp, M₁.castExt_proj,
                ← L.liftTy_wk]
              exact congrArg (M₁.wkTy (M₁.proj _ _))
                (by rw [csLiftTy_arr, ← L.liftTy_wk, ← L.liftTy_wk])) ?_ ?_
          · rw [csLiftTm_compFunc_val]
            refine setPiStructure.compFunc_val_congr (L.liftTy_wk σ A).symm
              ((L.liftTy_wk σ (csPushoutTy f g)).symm.trans
                (congrArg (M₁.wkTy σ) (csLiftTy_pushout f g)))
              (L.liftTy_wk σ Y).symm rfl ?_
            rw [Tm.cast_val, Tm.cast_val, Tm.wk_val]
            change (uliftYoneda.{v + 2}.map σ ≫ (csPushoutInl f g).val) ≫ L.liftTmMor = _
            rw [Category.assoc]
            exact congrArg (uliftYoneda.{v + 2}.map σ ≫ ·) (L.liftTmEquiv_symm_val_comp _)
          · rw [Tm.cast_val, Tm.cast_val]
            change (L.liftTm (closedSmallPiStructure.compFunc hTm
              (((csPushoutInr f g).wk σ).cast _))).val = _
            rw [csLiftTm_compFunc_val]
            refine setPiStructure.compFunc_val_congr (L.liftTy_wk σ B).symm
              ((L.liftTy_wk σ (csPushoutTy f g)).symm.trans
                (congrArg (M₁.wkTy σ) (csLiftTy_pushout f g)))
              (L.liftTy_wk σ Y).symm rfl ?_
            rw [Tm.cast_val, Tm.cast_val, Tm.wk_val]
            change (uliftYoneda.{v + 2}.map σ ≫ (csPushoutInr f g).val) ≫ L.liftTmMor = _
            rw [Category.assoc]
            exact congrArg (uliftYoneda.{v + 2}.map σ ≫ ·) (L.liftTmEquiv_symm_val_comp _)
        refine Sigma.ext hFst ?_
        have hstep : ∀ {U : M₁.Ty PUnit.{v + 2}} {x y : M₁.Tm PUnit.{v + 2} U} (_ : x = y)
            {V : M₁.Ty (M₁.ext PUnit.{v + 2} U)}
            (_ : ∀ a, Subsingleton (setTyFn (M₁.wkTy (M₁.sec a) V) PUnit.unit))
            (u : M₁.Tm PUnit.{v + 2} (M₁.wkTy (M₁.sec x) V))
            (v : M₁.Tm PUnit.{v + 2} (M₁.wkTy (M₁.sec y) V)), HEq u v := by
          rintro _ _ _ rfl _ hsub u v
          exact heq_of_eq (Tm.ext <| setTm_val_ext rfl fun _ ↦ @Subsingleton.elim _ (hsub _) _ _)
        refine hstep hFst (fun a ↦ ?_) _ _
        rw [coconeTy_sec_htpy]
        exact setHtpyPi_subsingleton _ _ PUnit.unit
      have hAppEq' : setPiStructure.appArr (((L.liftTm c₀).cast hTy).wk σ |>.cast
          (setPiStructure.arr_wk σ _ _)) (h₁.cast (setPiStructure.arr_wk σ _ _).symm) =
          setPiStructure.appArr ((c₁.wk σ).cast (setPiStructure.arr_wk σ _ _))
            (h₁.cast (setPiStructure.arr_wk σ _ _).symm) :=
        Tm.ext ((Tm.cast_val _ _).symm.trans ((congrArg Tm.val hCocEq).trans (Tm.cast_val _ _)))
      have hpt := congrFun (congrArg setTmFn hAppEq') PUnit.unit
      rw [setTmFn_appArr, setTmFn_appArr, setArrFn_wk, setArrFn_wk] at hpt
      have hh_eq : cast (congrFun (setTyFn_wk σ (setPiStructure.arr
          (setHomotopyPushoutUP.pushout f₁ g₁) (L.liftTy Y))) PUnit.unit)
          (setTmFn (h₁.cast (setPiStructure.arr_wk σ _ _).symm) PUnit.unit) = h :=
        eq_of_heq ((cast_heq _ _).trans ((heq_of_eq (setTmFn_cast _ _ _)).trans
          ((cast_heq _ _).trans ((heq_of_eq (setTmFn_cast _ _ _)).trans
            ((cast_heq _ _).trans ((heq_of_eq (csTmFn_cast _ _ _)).trans
              ((cast_heq _ _).trans ((heq_of_eq (csTmFn_mkCsTm _ _ _)).trans
                ((cast_heq _ _).trans (cast_heq _ _))))))))))
      rw [hh_eq] at hpt
      exact eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq hpt).trans (cast_heq _ _)))
    obtain ⟨t⟩ := setHomotopyPushoutUP.isPushout f₁ g₁ (L.liftTy Y)
    have hIsEq : L.liftTy (isEquivTy closedSmallPiStructure closedSmallSigmaStructure
        closedSmallIdStructure c₀) =
        isEquivTy setPiStructure setSigmaStructure setIdStructure c₁ :=
      (csLiftTy_isEquivTy c₀).trans
        (isEquivTy_congr setPiStructure setSigmaStructure setIdStructure hDom hCod hMap)
    exact ⟨(L.liftTmEquiv Γ _).symm (t.cast hIsEq.symm)⟩

/-- `CumulativePushout` compatibility of `closedSmallCumulativeLift`
(Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15). -/
theorem closedSmallCumulativePushout :
    CumulativePushout closedSmallCumulativeLift.{v} closedSmallCumulativePi.{v}
      closedSmallHomotopyPushoutUP.{v} setHomotopyPushoutUP.{v} where
  liftTy_pushout := csLiftTy_pushout
  liftTm_inl_val _ _ := closedSmallCumulativeLift.{v}.liftTmEquiv_symm_val_comp _
  liftTm_inr_val _ _ := closedSmallCumulativeLift.{v}.liftTmEquiv_symm_val_comp _
  liftTm_glue_val _ _ := closedSmallCumulativeLift.{v}.liftTmEquiv_symm_val_comp _

end ClosedSmallPushouts

section NonDegeneracy

/-- Non-degeneracy of `closedSmallEmptyStructure`: `𝟎` has no terms over `PUnit`. -/
theorem isEmpty_closedSmallEmptyStructure_tm :
    IsEmpty ((closedSmallNaturalModel.{v}).Tm PUnit.{v + 2}
      (closedSmallEmptyStructure.{v}.emptyTy PUnit.{v + 2})) :=
  ⟨fun e ↦ isEmpty_setEmptyStructure_tm.false
    ((closedSmallCumulativeLift.{v}.liftTm e).cast
      (closedSmallCumulativeEmpty.liftTy_emptyTy PUnit.{v + 2}))⟩

/-- Non-degeneracy of `closedSmallBoolStructure`: `btrue ≠ bfalse` over `PUnit`. -/
theorem closedSmallBoolStructure_btrue_ne_bfalse :
    closedSmallBoolStructure.{v}.btrue PUnit.{v + 2} ≠
      closedSmallBoolStructure.{v}.bfalse PUnit.{v + 2} := fun h ↦
  setBoolStructure_btrue_ne_bfalse <| by
    rw [← closedSmallCumulativeBool.liftTm_btrue, ← closedSmallCumulativeBool.liftTm_bfalse, h]

/-- Non-degeneracy of `closedSmallCoprodStructure`: `inl star ≠ inr star` in `𝟏 + 𝟏`. -/
theorem closedSmallCoprodStructure_inl_ne_inr :
    closedSmallCoprodStructure.{v}.inl (closedSmallUnitStructure.{v}.unitTy PUnit.{v + 2})
        (closedSmallUnitStructure.{v}.star PUnit.{v + 2}) ≠
      closedSmallCoprodStructure.{v}.inr (closedSmallUnitStructure.{v}.unitTy PUnit.{v + 2})
        (closedSmallUnitStructure.{v}.star PUnit.{v + 2}) := fun h ↦
  setCoprodStructure_inl_ne_inr <| by
    have h1 := congrArg (fun t ↦ (closedSmallCumulativeLift.{v}.liftTm t).cast
      (closedSmallCumulativeCoprod.liftTy_coprod _ _)) h
    rw [closedSmallCumulativeCoprod.liftTm_inl, closedSmallCumulativeCoprod.liftTm_inr] at h1
    have hstar : (closedSmallCumulativeLift.{v}.liftTm
        (closedSmallUnitStructure.{v}.star PUnit.{v + 2})).val =
        (setUnitStructure.{v}.star PUnit.{v + 2}).val :=
      congrArg Tm.val (closedSmallCumulativeUnit.liftTm_star PUnit.{v + 2})
    exact Tm.ext ((setCoprodStructure.toCoprodFormation.inl_val_congr
      (closedSmallCumulativeUnit.liftTy_unitTy PUnit.{v + 2}).symm
      (closedSmallCumulativeUnit.liftTy_unitTy PUnit.{v + 2}).symm hstar.symm).trans
      ((congrArg Tm.val h1).trans (setCoprodStructure.toCoprodFormation.inr_val_congr
        (closedSmallCumulativeUnit.liftTy_unitTy PUnit.{v + 2})
        (closedSmallCumulativeUnit.liftTy_unitTy PUnit.{v + 2}) hstar)))

/-- Non-degeneracy of `closedSmallNatStructure`: `0 ≠ succ 0` over `PUnit`. -/
theorem closedSmallNatStructure_zero_ne_succ_zero :
    closedSmallNatStructure.{v}.zero PUnit.{v + 2} ≠
      closedSmallNatStructure.{v}.succ (closedSmallNatStructure.{v}.zero PUnit.{v + 2}) := fun h ↦
  setNatStructure_zero_ne_succ_zero <| by
    have h1 := congrArg (fun t ↦ (closedSmallCumulativeLift.{v}.liftTm t).cast
      (closedSmallCumulativeNat.liftTy_natTy PUnit.{v + 2})) h
    rw [closedSmallCumulativeNat.liftTm_zero, closedSmallCumulativeNat.liftTm_succ,
      closedSmallCumulativeNat.liftTm_zero] at h1
    exact h1

/-- Non-degeneracy of `closedSmallHomotopyPushoutUP`: for any empty span `𝟏 ← 𝟎 → 𝟏` over `PUnit`,
the left and right pushout injections `inl` and `inr` are distinct. -/
theorem closedSmallPushoutInl_ne_inr
    (f g : (closedSmallNaturalModel.{v}).Tm PUnit.{v + 2}
      (closedSmallPiStructure.arr (closedSmallEmptyStructure.{v}.emptyTy PUnit.{v + 2})
        (closedSmallUnitStructure.{v}.unitTy PUnit.{v + 2}))) :
    closedSmallHomotopyPushoutUP.{v}.inl f g ≠
      closedSmallHomotopyPushoutUP.{v}.inr f g := fun h ↦ by
  let f₁ := (closedSmallCumulativeLift.{v}.liftTm f).cast (csLiftTy_arr _ _)
  let g₁ := (closedSmallCumulativeLift.{v}.liftTm g).cast (csLiftTy_arr _ _)
  have hval : (setPushoutInl f₁ g₁).val = (setPushoutInr f₁ g₁).val := by
    have hL := congrArg (fun t ↦ (closedSmallCumulativeLift.{v}.liftTm t).val) h
    rw [closedSmallCumulativePushout.liftTm_inl_val, closedSmallCumulativePushout.liftTm_inr_val,
      setHomotopyPushoutUP_inl_val, setHomotopyPushoutUP_inr_val] at hL
    exact hL
  let tag : Limits.Types.Pushout (TypeCat.ofHom (setArrFn f₁ PUnit.unit))
      (TypeCat.ofHom (setArrFn g₁ PUnit.unit)) → Bool :=
    Quot.lift (Sum.elim (fun _ ↦ true) (fun _ ↦ false)) fun _ _ hr ↦ by
      cases hr with
      | inl_inr s => exact PEmpty.elim (cast (csTyFn_emptyTy PUnit.{v + 2} PUnit.unit) s)
  have hpt := congrArg (fun u ↦ tag (cast (setTyFn_pushoutTy f₁ g₁ PUnit.unit)
    (setArrFn u PUnit.unit (cast (csTyFn_unitTy PUnit.{v + 2} PUnit.unit).symm PUnit.unit))))
    (Tm.ext hval)
  rw [setArrFn_pushoutInl, setArrFn_pushoutInr] at hpt
  exact Bool.noConfusion hpt

end NonDegeneracy

end NaturalModel

end PaperLib.CategoryTheory
