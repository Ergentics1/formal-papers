module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.SetModel
public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Quotient Pushouts, Set-Model Universe Lifts, Non-Univalence, and Propositional Univalence

This module extends `SetModel.lean` over `C = Type (v + 1)` with:
* 0-truncated set-quotient pushouts (`setPushoutTy`, `setHomotopyPushoutUP`, HoTT Book §§6.8–6.9)
  via Mathlib's `CategoryTheory.Limits.Types.Pushout`, with `setTyFn_pushoutTy`, `@[simp]` lemmas
  for `setPushoutInl`/`setPushoutInr`/`setCogapTm`, `setPushoutInl_ne_inr` (non-degeneracy on
  `1 ← 0 → 1`), `not_isPushout_constUnit` (the constant `PUnit` cocone over `1 ← 0 → 1` fails
  `isPushout`), `subsingleton_setPushout_circle` (the pushout of `1 ← 2 → 1` collapses to a
  subsingleton), and locality witnesses `setIdFunc_isMapLocalTy` / `setIdFunc_isFamLocalTy`;
* the `ULift`-based small-family universe lift `setCumulativeLift : CumulativeLift
  setSmallNaturalModel setNaturalModel` and its non-univalence theorem
  `not_isUnivalent_setCumulativeLift` (Hofmann–Streicher 1998; HoTT Book Example 3.1.9);
* the universe of propositions `propCumulativeLift : CumulativeLift propNaturalModel
  setNaturalModel` (Hofmann 1997, §3.3, after Def. 3.20: `Prop` and `Prf` in the set-theoretic
  model), with `propCumulativeLift_code_true_ne_false` (two distinct codes, unlike
  `terminalNaturalModel`) and `isUnivalent_propCumulativeLift` (via `propext`, noting every fiber
  is a subsingleton).

## Main definitions

* `PaperLib.CategoryTheory.NaturalModel.setPushoutTy`, `setPushoutInl`, `setPushoutInr`,
  `setPushoutGlue`, `setCogapTm`, `setHomotopyPushoutUP`: 0-truncated set-pushouts on
  `setNaturalModel`.
* `PaperLib.CategoryTheory.NaturalModel.setSmallTyObj`, `setSmallTmObj`, `setSmallTp`,
  `setSmallNaturalModel`, `setSmallUnivPt`, `setCumulativeLift`: `ULift`-based Tarski-style
  universe lift from `Type v`-families into `Type (v + 1)`-families.
* `PaperLib.CategoryTheory.NaturalModel.propTyObj`, `propTmObj`, `propTp`, `propNaturalModel`,
  `propUnivPt`, `propCumulativeLift`: Hofmann's (1997, §3.3) universe of propositions in
  `setNaturalModel`.

## Main results

* `PaperLib.CategoryTheory.NaturalModel.setTyFn_pushoutTy`, `setArrFn_pushoutInl`,
  `setArrFn_pushoutInr`, `setCogapTm_comp_inl`, `setCogapTm_comp_inr`,
  `setHomotopyPushoutUP_pushout`, `setHomotopyPushoutUP_inl_val`, `setHomotopyPushoutUP_inr_val`,
  `setHomotopyPushoutUP_glue_val`, `setPushoutInl_ne_inr`, `not_isPushout_constUnit`,
  `subsingleton_setPushout_circle`: set-pushout evaluation, non-degeneracy, non-pushout
  counterexample, and 0-truncation on `1 ← 2 → 1`.
* `PaperLib.CategoryTheory.NaturalModel.setIdFunc_isMapLocalTy`, `setIdFunc_isFamLocalTy`:
  concrete non-degenerate witnesses of `isMapLocalTy` and `isFamLocalTy` in `setNaturalModel`.
* `PaperLib.CategoryTheory.NaturalModel.not_isUnivalent_setCumulativeLift`: non-univalence of
  `setCumulativeLift`.
* `PaperLib.CategoryTheory.NaturalModel.propCumulativeLift_code_true_ne_false`,
  `isUnivalent_propCumulativeLift`: distinctness of `True`/`False` codes and propositional
  univalence of `propCumulativeLift`.

## Implementation notes

* **0-truncated set-pushouts**: `setHomotopyPushoutUP` realizes set-pushouts `‖A ⊔^C B‖₀`
  (HoTT Book §6.9) fiberwise by `Limits.Types.Pushout`; homotopy obligations hold by proof
  irrelevance, `setPushoutInl_ne_inr` shows `inl ≠ inr` on `1 ← 0 → 1`, `not_isPushout_constUnit`
  shows the constant `PUnit` cocone over `1 ← 0 → 1` fails `isPushout`, and
  `subsingleton_setPushout_circle` proves that the pushout of `1 ← 2 → 1` is a `Subsingleton`.
* **Strict closure**: `setCumulativeLift` (lifting via `ULift`) is not shown to satisfy strict
  type-equality closure; a genuinely non-degenerate model with strict closure is built downstream:
  `CumulativePi`, `CumulativeSigma`, `CumulativeId`, and `CumulativeConnectives` in
  `SetModelClosure.lean`, and the six base/pushout `Cumulative*` structures in `SetModelBase.lean`.
* **Propositional univalence and subsingleton fibers**: Because `setNaturalModel` has UIP
  (`setId_subsingleton`) and equality reflection (`setId_eq_of_tm`), any univalent lift into
  `setNaturalModel` necessarily has subsingleton fibers. `propCumulativeLift` (Hofmann 1997, §3.3,
  after Def. 3.20) is non-degenerate in having two distinct codes (`True ≠ False`) rather than
  being the terminal model, while every fiber `el c` is a subsingleton, so the conclusions of
  `eq_idEquiv_of_isUnivalent_eqReflection` and `eq_idFunc_of_isUnivalent_eqReflection` hold
  trivially on it (exercised in a `private example` below).

## References

* P. Dybjer, *Internal type theory*, in *Types for Proofs and Programs*, Lecture Notes in Computer
  Science **1158**, Springer, Berlin, 1996, §2.1, pp. 120–134, doi:10.1007/3-540-61780-9_66.
* M. Hofmann, *Syntax and semantics of dependent types*, in *Semantics and Logics of Computation*,
  Publications of the Newton Institute **14**, Cambridge University Press, 1997, §§3.1 & 3.3 (after
  Def. 3.20 for `Prop`/`Prf`; Exercise E3.28), pp. 79–130, doi:10.1017/CBO9780511526619.004.
* M. Hofmann and T. Streicher, *The groupoid interpretation of type theory*, in *Twenty-Five Years
  of Constructive Type Theory*, Oxford Logic Guides **36**, Oxford University Press, 1998,
  pp. 83–111, doi:10.1093/oso/9780198501275.003.0008.
* The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of Mathematics*,
  Institute for Advanced Study, Princeton, NJ, 2013, Example 3.1.9, Lemma 6.5.1 & §§6.8–6.9,
  arXiv:1308.0729.
* S. Awodey, *Natural models of homotopy type theory*, Math. Structures Comput. Sci. **28**
  (2018), 241–286, doi:10.1017/s0960129516000268, arXiv:1406.3219v4.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe w v u

namespace NaturalModel

section SetPushouts

private lemma sum_inl_heq_u {A₁ A₂ B₁ B₂ : Type (v + 1)} (eA : A₁ = A₂) (eB : B₁ = B₂)
    {a₁ : A₁} {a₂ : A₂} (ha : HEq a₁ a₂) :
    HEq (Sum.inl (β := B₁) a₁) (Sum.inl (β := B₂) a₂) := by
  subst eA eB
  cases eq_of_heq ha
  rfl

private lemma sum_inr_heq_u {A₁ A₂ B₁ B₂ : Type (v + 1)} (eA : A₁ = A₂) (eB : B₁ = B₂)
    {b₁ : B₁} {b₂ : B₂} (hb : HEq b₁ b₂) :
    HEq (Sum.inr (α := A₁) b₁) (Sum.inr (α := A₂) b₂) := by
  subst eA eB
  cases eq_of_heq hb
  rfl

private lemma types_pushout_eq {S₁ S₂ A₁ A₂ B₁ B₂ : Type (v + 1)} (eS : S₁ = S₂) (eA : A₁ = A₂)
    (eB : B₁ = B₂) {f₁ : S₁ → A₁} {f₂ : S₂ → A₂} {g₁ : S₁ → B₁} {g₂ : S₂ → B₂}
    (hf : ∀ s, f₁ s = cast eA.symm (f₂ (cast eS s)))
    (hg : ∀ s, g₁ s = cast eB.symm (g₂ (cast eS s))) :
    Limits.Types.Pushout (TypeCat.ofHom f₂) (TypeCat.ofHom g₂) =
      Limits.Types.Pushout (TypeCat.ofHom f₁) (TypeCat.ofHom g₁) := by
  subst eS eA eB
  have hf' : f₁ = f₂ := funext hf
  have hg' : g₁ = g₂ := funext hg
  subst hf' hg'
  rfl

private lemma types_pushout_mk_heq {S₁ S₂ A₁ A₂ B₁ B₂ : Type (v + 1)} (eS : S₁ = S₂) (eA : A₁ = A₂)
    (eB : B₁ = B₂) {f₁ : S₁ → A₁} {f₂ : S₂ → A₂} {g₁ : S₁ → B₁} {g₂ : S₂ → B₂}
    (hf : ∀ s, f₁ s = cast eA.symm (f₂ (cast eS s)))
    (hg : ∀ s, g₁ s = cast eB.symm (g₂ (cast eS s)))
    {x₂ : A₂ ⊕ B₂} {x₁ : A₁ ⊕ B₁} (hx : HEq x₂ x₁) :
    HEq (Quot.mk (Limits.Types.Pushout.Rel (TypeCat.ofHom f₂) (TypeCat.ofHom g₂)) x₂)
      (Quot.mk (Limits.Types.Pushout.Rel (TypeCat.ofHom f₁) (TypeCat.ofHom g₁)) x₁) := by
  subst eS eA eB
  have hf' : f₁ = f₂ := funext hf
  have hg' : g₁ = g₂ := funext hg
  subst hf' hg'
  cases eq_of_heq hx
  rfl

/-- Fiberwise 0-truncated quotient pushout type on `setNaturalModel`, constructed via Mathlib's
`CategoryTheory.Limits.Types.Pushout`. -/
@[expose] noncomputable def setPushoutTy {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) : (setNaturalModel.{v}).Ty Γ :=
  mkSetTy fun γ ↦ Limits.Types.Pushout (TypeCat.ofHom (setArrFn f γ)) (TypeCat.ofHom (setArrFn g γ))

/-- Fiberwise characterization of `setPushoutTy` as `Limits.Types.Pushout`. -/
@[simp] lemma setTyFn_pushoutTy {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) (γ : Γ) :
    setTyFn (setPushoutTy f g) γ =
      Limits.Types.Pushout (TypeCat.ofHom (setArrFn f γ)) (TypeCat.ofHom (setArrFn g γ)) := by rfl

/-- Left cocone leg into `setPushoutTy`, given by `Limits.Types.Pushout.inl`. -/
noncomputable def setPushoutInl {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) :
    (setNaturalModel.{v}).Tm Γ (setPiStructure.arr A (setPushoutTy f g)) :=
  mkSetArr A (setPushoutTy f g) fun γ a ↦
    Limits.Types.Pushout.inl (TypeCat.ofHom (setArrFn f γ)) (TypeCat.ofHom (setArrFn g γ)) a

/-- Right cocone leg into `setPushoutTy`, given by `Limits.Types.Pushout.inr`. -/
noncomputable def setPushoutInr {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) :
    (setNaturalModel.{v}).Tm Γ (setPiStructure.arr B (setPushoutTy f g)) :=
  mkSetArr B (setPushoutTy f g) fun γ b ↦
    Limits.Types.Pushout.inr (TypeCat.ofHom (setArrFn f γ)) (TypeCat.ofHom (setArrFn g γ)) b

/-- Pointwise evaluation of `setPushoutInl`. -/
@[simp] lemma setArrFn_pushoutInl {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) (γ : Γ) (a : setTyFn A γ) :
    setArrFn (setPushoutInl f g) γ a =
      Limits.Types.Pushout.inl (TypeCat.ofHom (setArrFn f γ)) (TypeCat.ofHom (setArrFn g γ)) a :=
  setArrFn_mkSetArr A (setPushoutTy f g) _ γ a

/-- Pointwise evaluation of `setPushoutInr`. -/
@[simp] lemma setArrFn_pushoutInr {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) (γ : Γ) (b : setTyFn B γ) :
    setArrFn (setPushoutInr f g) γ b =
      Limits.Types.Pushout.inr (TypeCat.ofHom (setArrFn f γ)) (TypeCat.ofHom (setArrFn g γ)) b :=
  setArrFn_mkSetArr B (setPushoutTy f g) _ γ b

/-- Gluing homotopy on `setPushoutTy` induced by `Limits.Types.Pushout.condition`. -/
noncomputable def setPushoutGlue {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) :
    (setNaturalModel.{v}).Tm Γ (htpyArr setPiStructure setIdStructure
      (setPiStructure.compFunc (setPushoutInl f g) f)
      (setPiStructure.compFunc (setPushoutInr f g) g)) :=
  let π := setPiStructure.{v}
  π.lam <| mkSetTm _ fun p ↦ cast (setTyFn_idTy _ _ _ p).symm <| ULift.up <| PLift.up <| by
    rw [setTmFn_app_arr, setTmFn_app_arr, setArrFn_compFunc, setArrFn_compFunc,
      setArrFn_pushoutInl, setArrFn_pushoutInr]
    exact congrArg (cast _) (ConcreteCategory.congr_hom
      (Limits.Types.Pushout.condition (TypeCat.ofHom (setArrFn f (setExtBase p)))
        (TypeCat.ofHom (setArrFn g (setExtBase p)))) (setExtVal p))

private lemma setPushoutTy_wk {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ) {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) :
    (setNaturalModel.{v}).wkTy σ (setPushoutTy f g) = setPushoutTy ((f.wk σ).cast
      (setPiStructure.arr_wk σ S A)) ((g.wk σ).cast (setPiStructure.arr_wk σ S B)) :=
  setTy_ext fun δ ↦ (congrFun (setTyFn_wk σ _) δ).trans (types_pushout_eq
    (congrFun (setTyFn_wk σ S) δ) (congrFun (setTyFn_wk σ A) δ) (congrFun (setTyFn_wk σ B) δ)
    (setArrFn_wk σ f δ) (setArrFn_wk σ g δ))

private lemma setPushoutInj_wk_val {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {S A B X : (setNaturalModel.{v}).Ty Γ} (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B))
    (h1 : ∀ γ : Γ, setTyFn X γ → setTyFn A γ ⊕ setTyFn B γ)
    (h2 : ∀ δ : Δ, setTyFn ((setNaturalModel.{v}).wkTy σ X) δ →
      setTyFn ((setNaturalModel.{v}).wkTy σ A) δ ⊕ setTyFn ((setNaturalModel.{v}).wkTy σ B) δ)
    (hheq : ∀ (δ : Δ) (x : setTyFn ((setNaturalModel.{v}).wkTy σ X) δ),
      HEq (h1 (σ δ) (cast (congrFun (setTyFn_wk σ X) δ) x)) (h2 δ x)) :
    let u1 : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr X (setPushoutTy f g)) :=
      mkSetArr X (setPushoutTy f g) fun γ x ↦ Quot.mk _ (h1 γ x)
    let u2 : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr ((setNaturalModel.{v}).wkTy σ X)
        (setPushoutTy ((f.wk σ).cast (setPiStructure.arr_wk σ S A))
          ((g.wk σ).cast (setPiStructure.arr_wk σ S B)))) :=
      mkSetArr _ _ fun δ x ↦ Quot.mk _ (h2 δ x)
    uliftYoneda.{v + 2}.map σ ≫ u1.val = u2.val := by
  intro u1 u2
  have hP := setPushoutTy_wk σ f g
  refine congrArg Tm.val (show ((u1.wk σ).cast (by rw [setPiStructure.arr_wk, hP])) = u2 from
    setArr_ext fun δ x ↦ ?_)
  rw [show ((u1.wk σ).cast (by rw [setPiStructure.arr_wk, hP])) =
    ((u1.wk σ).cast (setPiStructure.arr_wk σ X _)).cast (by rw [hP]) from rfl,
    setArrFn_cast_cod hP, setArrFn_wk,
    show setArrFn u1 (σ δ) (cast (congrFun (setTyFn_wk σ X) δ) x) =
      Quot.mk _ (h1 (σ δ) (cast (congrFun (setTyFn_wk σ X) δ) x)) from
      setArrFn_mkSetArr X (setPushoutTy f g) _ _ _,
    show setArrFn u2 δ x = Quot.mk _ (h2 δ x) from
      setArrFn_mkSetArr _ (setPushoutTy _ _) _ _ _]
  exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (types_pushout_mk_heq
    (congrFun (setTyFn_wk σ S) δ) (congrFun (setTyFn_wk σ A) δ) (congrFun (setTyFn_wk σ B) δ)
    (setArrFn_wk σ f δ) (setArrFn_wk σ g δ) (hheq δ x))))

private lemma setPushoutInl_wk_val {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {S A B : (setNaturalModel.{v}).Ty Γ} (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) :
    uliftYoneda.{v + 2}.map σ ≫ (setPushoutInl f g).val = (setPushoutInl ((f.wk σ).cast
      (setPiStructure.arr_wk σ S A)) ((g.wk σ).cast (setPiStructure.arr_wk σ S B))).val :=
  setPushoutInj_wk_val σ f g (fun _ ↦ Sum.inl) (fun _ ↦ Sum.inl) fun δ _ ↦
    sum_inl_heq_u (congrFun (setTyFn_wk σ A) δ).symm (congrFun (setTyFn_wk σ B) δ).symm
      (cast_heq _ _)

private lemma setPushoutInr_wk_val {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {S A B : (setNaturalModel.{v}).Ty Γ} (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) :
    uliftYoneda.{v + 2}.map σ ≫ (setPushoutInr f g).val = (setPushoutInr ((f.wk σ).cast
      (setPiStructure.arr_wk σ S A)) ((g.wk σ).cast (setPiStructure.arr_wk σ S B))).val :=
  setPushoutInj_wk_val σ f g (fun _ ↦ Sum.inr) (fun _ ↦ Sum.inr) fun δ _ ↦
    sum_inr_heq_u (congrFun (setTyFn_wk σ A) δ).symm (congrFun (setTyFn_wk σ B) δ).symm
      (cast_heq _ _)

private lemma setCogapTm_rel {Δ : Type (v + 1)} {S A B Y : (setNaturalModel.{v}).Ty Δ}
    (f : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S B))
    (c : (setNaturalModel.{v}).Tm Δ
      (coconeTy setPiStructure setSigmaStructure setIdStructure f g Y))
    (δ : Δ) (x y : setTyFn A δ ⊕ setTyFn B δ)
    (h : Limits.Types.Pushout.Rel (TypeCat.ofHom (setArrFn f δ))
      (TypeCat.ofHom (setArrFn g δ)) x y) :
    Sum.elim (setArrFn (setSigmaStructure.fstProd (setSigmaStructure.fst c)) δ)
      (setArrFn (setSigmaStructure.sndProd (setSigmaStructure.fst c)) δ) x =
      Sum.elim (setArrFn (setSigmaStructure.fstProd (setSigmaStructure.fst c)) δ)
        (setArrFn (setSigmaStructure.sndProd (setSigmaStructure.fst c)) δ) y := by
  let π := setPiStructure.{v}
  let ς := setSigmaStructure.{v}
  let ι := setIdStructure.{v}
  cases h with
  | inl_inr s =>
    have hH : π.compFunc (ς.fstProd (ς.fst c)) f = π.compFunc (ς.sndProd (ς.fst c)) g :=
      (π.equiv S _).injective
        (setId_eq_of_tm (π.app ((ς.snd c).cast (coconeTy_sec_htpy π ς ι f g (ς.fst c)))))
    have hpt := congrFun (congrArg (fun u ↦ setArrFn u δ) hH) s
    rw [setArrFn_compFunc, setArrFn_compFunc] at hpt
    exact hpt

/-- Mediating pushout map `setPushoutTy f g → Y` induced by an internal cocone `c`. -/
noncomputable def setCogapTm {Δ : Type (v + 1)} {S A B Y : (setNaturalModel.{v}).Ty Δ}
    (f : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S B))
    (c : (setNaturalModel.{v}).Tm Δ
      (coconeTy setPiStructure setSigmaStructure setIdStructure f g Y)) :
    (setNaturalModel.{v}).Tm Δ (setPiStructure.arr (setPushoutTy f g) Y) :=
  mkSetArr (setPushoutTy f g) Y fun δ q ↦
    Quot.lift (Sum.elim (setArrFn (setSigmaStructure.fstProd (setSigmaStructure.fst c)) δ)
      (setArrFn (setSigmaStructure.sndProd (setSigmaStructure.fst c)) δ))
      (setCogapTm_rel f g c δ) q

/-- Composing `setCogapTm f g c` with `setPushoutInl f g` recovers the left leg of `c`. -/
@[simp] lemma setCogapTm_comp_inl {Δ : Type (v + 1)} {S A B Y : (setNaturalModel.{v}).Ty Δ}
    (f : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S B))
    (c : (setNaturalModel.{v}).Tm Δ
      (coconeTy setPiStructure setSigmaStructure setIdStructure f g Y)) :
    setPiStructure.compFunc (setCogapTm f g c) (setPushoutInl f g) =
      setSigmaStructure.fstProd (setSigmaStructure.fst c) := setArr_ext fun δ a ↦ by
  rw [setArrFn_compFunc, setArrFn_pushoutInl]
  exact setArrFn_mkSetArr (setPushoutTy f g) Y _ δ _

/-- Composing `setCogapTm f g c` with `setPushoutInr f g` recovers the right leg of `c`. -/
@[simp] lemma setCogapTm_comp_inr {Δ : Type (v + 1)} {S A B Y : (setNaturalModel.{v}).Ty Δ}
    (f : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S B))
    (c : (setNaturalModel.{v}).Tm Δ
      (coconeTy setPiStructure setSigmaStructure setIdStructure f g Y)) :
    setPiStructure.compFunc (setCogapTm f g c) (setPushoutInr f g) =
      setSigmaStructure.sndProd (setSigmaStructure.fst c) := setArr_ext fun δ b ↦ by
  rw [setArrFn_compFunc, setArrFn_pushoutInr]
  exact setArrFn_mkSetArr (setPushoutTy f g) Y _ δ _

private lemma setCogapTm_val_congr {Δ : Type (v + 1)}
    {S₁ S₂ A₁ A₂ B₁ B₂ Y₁ Y₂ : (setNaturalModel.{v}).Ty Δ}
    (eS : S₁ = S₂) (eA : A₁ = A₂) (eB : B₁ = B₂) (eY : Y₁ = Y₂)
    {f₁ : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S₁ A₁)}
    {f₂ : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S₂ A₂)} (ef : f₁.val = f₂.val)
    {g₁ : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S₁ B₁)}
    {g₂ : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S₂ B₂)} (eg : g₁.val = g₂.val)
    {c₁ : (setNaturalModel.{v}).Tm Δ
      (coconeTy setPiStructure setSigmaStructure setIdStructure f₁ g₁ Y₁)}
    {c₂ : (setNaturalModel.{v}).Tm Δ
      (coconeTy setPiStructure setSigmaStructure setIdStructure f₂ g₂ Y₂)}
    (ec : c₁.val = c₂.val) : (setCogapTm f₁ g₁ c₁).val = (setCogapTm f₂ g₂ c₂).val := by
  subst eS eA eB eY
  cases Tm.ext ef
  cases Tm.ext eg
  rw [Tm.ext ec]

private lemma setCogapTm_wk_val {Θ Δ : Type (v + 1)} (σ : Θ ⟶ Δ)
    {S A B Y : (setNaturalModel.{v}).Ty Δ}
    (f : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Δ (setPiStructure.arr S B))
    (c : (setNaturalModel.{v}).Tm Δ
      (coconeTy setPiStructure setSigmaStructure setIdStructure f g Y)) :
    uliftYoneda.{v + 2}.map σ ≫ (setCogapTm f g c).val =
      (setCogapTm ((f.wk σ).cast (setPiStructure.arr_wk σ S A))
        ((g.wk σ).cast (setPiStructure.arr_wk σ S B))
        ((c.wk σ).cast
          (coconeTy_wk setPiStructure setSigmaStructure setIdStructure σ f g Y))).val := by
  let π := setPiStructure.{v}
  let ς := setSigmaStructure.{v}
  let ι := setIdStructure.{v}
  let c' := (c.wk σ).cast (coconeTy_wk π ς ι σ f g Y)
  have hP := setPushoutTy_wk σ f g
  refine congrArg Tm.val (show ((setCogapTm f g c).wk σ).cast (by rw [π.arr_wk, hP]) =
      setCogapTm _ _ c' from setArr_ext fun θ q ↦ ?_)
  rw [show (((setCogapTm f g c).wk σ).cast (by rw [π.arr_wk, hP])) =
      (((setCogapTm f g c).wk σ).cast (π.arr_wk σ (setPushoutTy f g) Y)).cast (by rw [hP]) from rfl,
    setArrFn_cast_dom hP, setArrFn_wk, setCogapTm, setCogapTm, setArrFn_mkSetArr, setArrFn_mkSetArr]
  have hfst_c := fst_cocone_wk π ς ι σ f g c
  have hi_eq : ((ς.fstProd (ς.fst c)).wk σ).cast (π.arr_wk σ A Y) = ς.fstProd (ς.fst c') :=
    Tm.ext <| (ς.fstProd_wk_val σ (ς.fst c)).trans
      (ς.fstProd_val_congr (π.arr_wk σ A Y) (π.arr_wk σ B Y) (congrArg Tm.val hfst_c))
  have hj_eq : ((ς.sndProd (ς.fst c)).wk σ).cast (π.arr_wk σ B Y) = ς.sndProd (ς.fst c') :=
    Tm.ext <| (ς.sndProd_wk_val σ (ς.fst c)).trans
      (ς.sndProd_val_congr (π.arr_wk σ A Y) (π.arr_wk σ B Y) (congrArg Tm.val hfst_c))
  exact (show ∀ {S₁ S₂ A₁ A₂ B₁ B₂ Y₁ Y₂ : Type (v + 1)} (eS : S₁ = S₂) (eA : A₁ = A₂)
      (eB : B₁ = B₂) (eY : Y₁ = Y₂) (f₁ : S₁ → A₁) (f₂ : S₂ → A₂) (g₁ : S₁ → B₁) (g₂ : S₂ → B₂)
      (i₁ : A₁ → Y₁) (i₂ : A₂ → Y₂) (j₁ : B₁ → Y₁) (j₂ : B₂ → Y₂) (r₁) (r₂),
      (∀ s, f₁ s = cast eA.symm (f₂ (cast eS s))) → (∀ s, g₁ s = cast eB.symm (g₂ (cast eS s))) →
      (∀ a, i₁ a = cast eY.symm (i₂ (cast eA a))) → (∀ b, j₁ b = cast eY.symm (j₂ (cast eB b))) →
      ∀ (q₁ : Limits.Types.Pushout (TypeCat.ofHom f₁) (TypeCat.ofHom g₁))
        (q₂ : Limits.Types.Pushout (TypeCat.ofHom f₂) (TypeCat.ofHom g₂)), HEq q₁ q₂ →
        cast eY.symm (Quot.lift (Sum.elim i₂ j₂) r₂ q₂) = Quot.lift (Sum.elim i₁ j₁) r₁ q₁ by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl f₁ f₂ g₁ g₂ i₁ i₂ j₁ j₂ r₁ r₂ hf' hg' hi' hj' q₁ q₂ hq
    have hf'' : f₁ = f₂ := funext hf'
    have hg'' : g₁ = g₂ := funext hg'
    have hi'' : i₁ = i₂ := funext hi'
    have hj'' : j₁ = j₂ := funext hj'
    subst hf'' hg'' hi'' hj''
    cases eq_of_heq hq
    rfl)
    (congrFun (setTyFn_wk σ S) θ) (congrFun (setTyFn_wk σ A) θ) (congrFun (setTyFn_wk σ B) θ)
    (congrFun (setTyFn_wk σ Y) θ) _ _ _ _ _ _ _ _ _ _ (setArrFn_wk σ f θ) (setArrFn_wk σ g θ)
    (fun a ↦ by
      rw [← hi_eq]
      exact setArrFn_wk σ (ς.fstProd (ς.fst c)) θ a)
    (fun b ↦ by
      rw [← hj_eq]
      exact setArrFn_wk σ (ς.sndProd (ς.fst c)) θ b) _ _
    ((cast_heq _ _).symm.trans (cast_heq _ _).symm)

private lemma setPushoutGlue_wk_val {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ)
    {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) :
    uliftYoneda.{v + 2}.map σ ≫ (setPushoutGlue f g).val =
      (setPushoutGlue ((f.wk σ).cast (setPiStructure.arr_wk σ S A))
        ((g.wk σ).cast (setPiStructure.arr_wk σ S B))).val := by
  let π := setPiStructure.{v}
  let f' := (f.wk σ).cast (π.arr_wk σ S A)
  let g' := (g.wk σ).cast (π.arr_wk σ S B)
  have hP := setPushoutTy_wk σ f g
  have hTy : (setNaturalModel.{v}).wkTy σ (htpyArr π setIdStructure
      (π.compFunc (setPushoutInl f g) f) (π.compFunc (setPushoutInr f g) g)) =
      htpyArr π setIdStructure (π.compFunc (setPushoutInl f' g') f')
        (π.compFunc (setPushoutInr f' g') g') := by
    rw [htpyArr_wk]
    refine htpyArr_congr π setIdStructure rfl hP ?_ ?_
    · rw [Tm.cast_val, Tm.wk_val, π.compFunc_wk_val]
      exact π.compFunc_val_congr rfl rfl hP (setPushoutInl_wk_val σ f g) rfl
    · rw [Tm.cast_val, Tm.wk_val, π.compFunc_wk_val]
      exact π.compFunc_val_congr rfl rfl hP (setPushoutInr_wk_val σ f g) rfl
  refine setTm_wk_val_ext σ _ _ (fun δ ↦ by
    have h := congrFun (congrArg setTyFn hTy) δ
    rw [setTyFn_wk] at h
    exact h)
    fun δ ↦ @Subsingleton.elim _ (setHtpyPi_subsingleton _ _ δ) _ _

private noncomputable def setCogapArr {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) (Y : (setNaturalModel.{v}).Ty Γ) :
    (setNaturalModel.{v}).Tm Γ
      (setPiStructure.arr (coconeTy setPiStructure setSigmaStructure setIdStructure f g Y)
        (setPiStructure.arr (setPushoutTy f g) Y)) :=
  let M := setNaturalModel.{v}
  let π := setPiStructure.{v}
  let coc := coconeTy π setSigmaStructure setIdStructure f g Y
  let pCoc := M.proj Γ coc
  let fC := (f.wk pCoc).cast (π.arr_wk pCoc S A)
  let gC := (g.wk pCoc).cast (π.arr_wk pCoc S B)
  let cVar := (M.var Γ coc).cast (coconeTy_wk π setSigmaStructure setIdStructure pCoc f g Y)
  π.lamArr coc ((setCogapTm fC gC cVar).cast (by rw [(setPushoutTy_wk pCoc f g).symm, ← π.arr_wk]))

private lemma setHomotopyPushoutUP_sec {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) (Y : (setNaturalModel.{v}).Ty Γ) :
    setPiStructure.compFunc
      (coconeMap setPiStructure setSigmaStructure setIdStructure f g
        (setPushoutInl f g) (setPushoutInr f g) (setPushoutGlue f g) Y)
      (setCogapArr f g Y) =
      setPiStructure.idFunc (coconeTy setPiStructure setSigmaStructure setIdStructure f g Y) := by
  let M := setNaturalModel.{v}
  let π := setPiStructure.{v}
  let ς := setSigmaStructure.{v}
  let ι := setIdStructure.{v}
  let P := setPushoutTy f g
  let inlTm := setPushoutInl f g
  let inrTm := setPushoutInr f g
  let cmap := coconeMap π ς ι f g inlTm inrTm (setPushoutGlue f g) Y
  let coc := coconeTy π ς ι f g Y
  let pCoc := M.proj Γ coc
  let fC := (f.wk pCoc).cast (π.arr_wk pCoc S A)
  let gC := (g.wk pCoc).cast (π.arr_wk pCoc S B)
  let cVar : M.Tm (M.ext Γ coc) (coconeTy π ς ι fC gC (M.wkTy pCoc Y)) :=
    (M.var Γ coc).cast (coconeTy_wk π ς ι pCoc f g Y)
  have hP_C : setPushoutTy fC gC = M.wkTy pCoc P := (setPushoutTy_wk pCoc f g).symm
  apply (π.equiv coc _).injective
  change π.app (π.compFunc cmap (setCogapArr f g Y)) = π.app (π.idFunc coc)
  rw [π.app_compFunc, π.appArr_wk_var, setCogapArr, π.app_lamArr,
    show π.app (π.idFunc coc) = M.var Γ coc from π.app_lamArr _]
  let lhs : M.Tm (M.ext Γ coc) (coconeTy π ς ι fC gC (M.wkTy pCoc Y)) :=
    (π.appArr ((cmap.wk pCoc).cast (π.arr_wk pCoc (π.arr P Y) coc))
      ((setCogapTm fC gC cVar).cast (by rw [hP_C, ← π.arr_wk]))).cast
      (coconeTy_wk π ς ι pCoc f g Y)
  have hcast_eq : lhs = cVar := by
    have hfst : ς.fst lhs = ς.fst cVar := by
      have hf1 := fst_appArr_coconeMap_wk π ς ι pCoc f g inlTm inrTm (setPushoutGlue f g)
        ((setCogapTm fC gC cVar).cast (by rw [hP_C]))
      have hL : π.compFunc ((setCogapTm fC gC cVar).cast (by rw [hP_C]))
          ((inlTm.wk pCoc).cast (π.arr_wk pCoc A P)) = ς.fstProd (ς.fst cVar) :=
        (Tm.ext (π.compFunc_val_congr rfl hP_C.symm rfl (Tm.cast_val _ _)
          (setPushoutInl_wk_val pCoc f g))).trans (setCogapTm_comp_inl fC gC cVar)
      have hR : π.compFunc ((setCogapTm fC gC cVar).cast (by rw [hP_C]))
          ((inrTm.wk pCoc).cast (π.arr_wk pCoc B P)) = ς.sndProd (ς.fst cVar) :=
        (Tm.ext (π.compFunc_val_congr rfl hP_C.symm rfl (Tm.cast_val _ _)
          (setPushoutInr_wk_val pCoc f g))).trans (setCogapTm_comp_inr fC gC cVar)
      exact hf1.trans (by rw [hL, hR, ς.pairProd_eta])
    rw [← ς.pair_fst_snd cVar, ← ς.pair_fst_snd lhs]
    exact ς.pair_congr hfst (setTm_val_ext (congrArg (fun x ↦ M.wkTy (M.sec x) _) hfst)
      fun δ ↦ @Subsingleton.elim _ (by
        rw [setTyFn_wk]
        exact setHtpyPi_subsingleton _ _ _) _ _)
  exact Tm.ext ((Tm.cast_val _ _).symm.trans ((congrArg Tm.val hcast_eq).trans (Tm.cast_val _ _)))

private lemma setHomotopyPushoutUP_retr {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) (Y : (setNaturalModel.{v}).Ty Γ) :
    setPiStructure.compFunc (setCogapArr f g Y)
      (coconeMap setPiStructure setSigmaStructure setIdStructure f g
        (setPushoutInl f g) (setPushoutInr f g) (setPushoutGlue f g) Y) =
      setPiStructure.idFunc (setPiStructure.arr (setPushoutTy f g) Y) := by
  let M := setNaturalModel.{v}
  let π := setPiStructure.{v}
  let ς := setSigmaStructure.{v}
  let ι := setIdStructure.{v}
  let P := setPushoutTy f g
  let inlTm := setPushoutInl f g
  let inrTm := setPushoutInr f g
  let cmap := coconeMap π ς ι f g inlTm inrTm (setPushoutGlue f g) Y
  let coc := coconeTy π ς ι f g Y
  let pCoc := M.proj Γ coc
  let fC := (f.wk pCoc).cast (π.arr_wk pCoc S A)
  let gC := (g.wk pCoc).cast (π.arr_wk pCoc S B)
  let cVar := (M.var Γ coc).cast (coconeTy_wk π ς ι pCoc f g Y)
  apply (π.equiv (π.arr P Y) _).injective
  change π.app (π.compFunc (setCogapArr f g Y) cmap) = π.app (π.idFunc (π.arr P Y))
  rw [π.app_compFunc, π.appArr_wk_var,
    show π.app (π.idFunc (π.arr P Y)) = M.var Γ (π.arr P Y) from π.app_lamArr _]
  let pPY := M.proj Γ (π.arr P Y)
  let fP := (f.wk pPY).cast (π.arr_wk pPY S A)
  let gP := (g.wk pPY).cast (π.arr_wk pPY S B)
  have hP_P : setPushoutTy fP gP = M.wkTy pPY P := (setPushoutTy_wk pPY f g).symm
  let hVar : M.Tm (M.ext Γ (π.arr P Y)) (π.arr (M.wkTy pPY P) (M.wkTy pPY Y)) :=
    (M.var Γ (π.arr P Y)).cast (π.arr_wk pPY P Y)
  let cApp : M.Tm (M.ext Γ (π.arr P Y)) (coconeTy π ς ι fP gP (M.wkTy pPY Y)) :=
    (π.app cmap).cast (coconeTy_wk π ς ι pPY f g Y)
  have hcogap_app : π.appArr (((setCogapArr f g Y).wk pPY).cast (π.arr_wk pPY coc (π.arr P Y)))
      (π.app cmap) = (setCogapTm fP gP cApp).cast (by rw [hP_P, ← π.arr_wk]) := by
    ext1
    refine (π.eval_val_congr (M.wkTy_liftSub_proj pPY coc (π.arr P Y)).symm
      (f₂ := ((setCogapArr f g Y).wk pPY).cast (π.pi_wk pPY coc (M.wkTy pCoc (π.arr P Y))))
      rfl (π.app cmap)).trans ?_
    change uliftYoneda.{v + 2}.map (M.sec (π.app cmap)) ≫ (π.equiv _ _ _).val = _
    rw [← π.app_wk_val pPY coc _ (setCogapArr f g Y), ← Category.assoc, ← Functor.map_comp]
    let τ := M.sec (π.app cmap) ≫ M.liftSub pPY coc
    have hτ_proj : τ ≫ pCoc = pPY := by
      dsimp only [τ, pCoc]
      rw [Category.assoc, M.liftSub_proj, ← Category.assoc, M.sec_proj, Category.id_comp]
    have hτ_var : uliftYoneda.{v + 2}.map τ ≫ (M.var Γ coc).val = (π.app cmap).val := by
      dsimp only [τ]
      rw [Functor.map_comp, Category.assoc, M.liftSub_var_val, M.sec_var_val]
    change uliftYoneda.{v + 2}.map τ ≫ (π.app (setCogapArr f g Y)).val = _
    dsimp only [setCogapArr]
    rw [π.app_lamArr, Tm.cast_val, setCogapTm_wk_val τ fC gC cVar]
    have hτ_ty (Z : M.Ty Γ) : M.wkTy τ (M.wkTy pCoc Z) = M.wkTy pPY Z := by
      rw [← M.wkTy_comp, hτ_proj]
    have hτ_val {F : (Type (v + 1))ᵒᵖ ⥤ Type (v + 2)} (t : uliftYoneda.{v + 2}.obj Γ ⟶ F) :
        uliftYoneda.{v + 2}.map τ ≫ uliftYoneda.{v + 2}.map pCoc ≫ t =
          uliftYoneda.{v + 2}.map pPY ≫ t := by
      rw [← Category.assoc, ← Functor.map_comp, hτ_proj]
    exact setCogapTm_val_congr (hτ_ty S) (hτ_ty A) (hτ_ty B) (hτ_ty Y)
      (hτ_val f.val) (hτ_val g.val) hτ_var
  rw [hcogap_app]
  have hEq : (setCogapTm fP gP cApp).cast (by rw [hP_P]) = hVar := by
    have hfst_cApp : ς.fst cApp = ς.pairProd
        (π.compFunc hVar ((inlTm.wk pPY).cast (π.arr_wk pPY A P)))
        (π.compFunc hVar ((inrTm.wk pPY).cast (π.arr_wk pPY B P))) :=
      (congrArg ς.fst (Tm.ext (show (π.appArr _ _).val = (π.app cmap).val from
        congrArg Tm.val (π.appArr_wk_var cmap)))).symm.trans
        (fst_appArr_coconeMap_wk π ς ι pPY f g inlTm inrTm (setPushoutGlue f g) hVar)
    refine setArr_ext fun δ q ↦ ?_
    rw [setArrFn_cast_dom hP_P]
    dsimp only [setCogapTm]
    rw [setArrFn_mkSetArr]
    have hrec (hrel : _) (q₀ : Limits.Types.Pushout (TypeCat.ofHom (setArrFn fP δ))
          (TypeCat.ofHom (setArrFn gP δ))) :
        Quot.lift (Sum.elim (setArrFn (ς.fstProd (ς.fst cApp)) δ)
          (setArrFn (ς.sndProd (ς.fst cApp)) δ)) hrel q₀ =
          setArrFn hVar δ (cast (congrFun (congrArg setTyFn hP_P) δ) q₀) :=
      Quot.inductionOn q₀ fun x ↦ by
        cases x with
        | inl a =>
          change setArrFn (ς.fstProd (ς.fst cApp)) δ a = _
          rw [hfst_cApp, ς.fstProd_pairProd, setArrFn_compFunc, show ((inlTm.wk pPY).cast
            (π.arr_wk pPY A P)) = (setPushoutInl fP gP).cast (by rw [hP_P]) from
            Tm.ext (setPushoutInl_wk_val pPY f g), setArrFn_cast_cod hP_P, setArrFn_pushoutInl]
          rfl
        | inr b =>
          change setArrFn (ς.sndProd (ς.fst cApp)) δ b = _
          rw [hfst_cApp, ς.sndProd_pairProd, setArrFn_compFunc, show ((inrTm.wk pPY).cast
            (π.arr_wk pPY B P)) = (setPushoutInr fP gP).cast (by rw [hP_P]) from
            Tm.ext (setPushoutInr_wk_val pPY f g), setArrFn_cast_cod hP_P, setArrFn_pushoutInr]
          rfl
    exact (hrec _ _).trans (congrArg (setArrFn hVar δ) (cast_cast _ _ _))
  exact Tm.ext ((Tm.cast_val _ _).trans ((congrArg Tm.val hEq).trans (Tm.cast_val _ _)))

/-- 0-truncated set-pushout (`‖A ⊔^C B‖₀`, HoTT Book §§6.8–6.9) realization of `HomotopyPushoutUP`
on `setNaturalModel`, using Mathlib's `Limits.Types.Pushout`. Path components are discharged by
proof irrelevance. -/
noncomputable def setHomotopyPushoutUP :
    (setNaturalModel.{v}).HomotopyPushoutUP setPiStructure setSigmaStructure setIdStructure where
  pushout := setPushoutTy
  pushout_wk := setPushoutTy_wk
  inl := setPushoutInl
  inr := setPushoutInr
  inl_wk_val := setPushoutInl_wk_val
  inr_wk_val := setPushoutInr_wk_val
  glue := setPushoutGlue
  glue_wk_val := setPushoutGlue_wk_val
  isPushout f g Y :=
    ⟨isEquivOfStrictInv setPiStructure setSigmaStructure setIdStructure
      (coconeMap setPiStructure setSigmaStructure setIdStructure f g
        (setPushoutInl f g) (setPushoutInr f g) (setPushoutGlue f g) Y)
      (setCogapArr f g Y)
      (setHomotopyPushoutUP_sec f g Y)
      (setHomotopyPushoutUP_retr f g Y)⟩

/-- `setHomotopyPushoutUP.pushout` agrees with `setPushoutTy`. -/
@[simp] lemma setHomotopyPushoutUP_pushout {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) :
    setHomotopyPushoutUP.{v}.pushout f g = setPushoutTy f g := by rfl

/-- `setHomotopyPushoutUP.inl` agrees with `setPushoutInl` on `.val`. -/
@[simp] lemma setHomotopyPushoutUP_inl_val {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) :
    (setHomotopyPushoutUP.{v}.inl f g).val = (setPushoutInl f g).val := by rfl

/-- `setHomotopyPushoutUP.inr` agrees with `setPushoutInr` on `.val`. -/
@[simp] lemma setHomotopyPushoutUP_inr_val {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) :
    (setHomotopyPushoutUP.{v}.inr f g).val = (setPushoutInr f g).val := by rfl

/-- `setHomotopyPushoutUP.glue` agrees with `setPushoutGlue` on `.val`. -/
@[simp] lemma setHomotopyPushoutUP_glue_val {Γ : Type (v + 1)} {S A B : (setNaturalModel.{v}).Ty Γ}
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S A))
    (g : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr S B)) :
    (setHomotopyPushoutUP.{v}.glue f g).val = (setPushoutGlue f g).val := by rfl

/-- Non-degeneracy of `setPushoutTy` (and `setHomotopyPushoutUP`): for the empty span
`𝟏 ← 𝟎 → 𝟏` over `PUnit`, the left and right injections `inl` and `inr` are distinct. -/
theorem setPushoutInl_ne_inr :
    setPushoutInl
      (mkSetArr (setEmptyStructure.{v}.emptyTy PUnit.{v + 2})
        (setUnitStructure.{v}.unitTy PUnit.{v + 2})
        fun γ e ↦ PEmpty.elim (cast (setTyFn_emptyTy PUnit.{v + 2} γ) e))
      (mkSetArr (setEmptyStructure.{v}.emptyTy PUnit.{v + 2})
        (setUnitStructure.{v}.unitTy PUnit.{v + 2})
        fun γ e ↦ PEmpty.elim (cast (setTyFn_emptyTy PUnit.{v + 2} γ) e)) ≠
    setPushoutInr
      (mkSetArr (setEmptyStructure.{v}.emptyTy PUnit.{v + 2})
        (setUnitStructure.{v}.unitTy PUnit.{v + 2})
        fun γ e ↦ PEmpty.elim (cast (setTyFn_emptyTy PUnit.{v + 2} γ) e))
      (mkSetArr (setEmptyStructure.{v}.emptyTy PUnit.{v + 2})
        (setUnitStructure.{v}.unitTy PUnit.{v + 2})
        fun γ e ↦ PEmpty.elim (cast (setTyFn_emptyTy PUnit.{v + 2} γ) e)) := fun h ↦ by
  let E := setEmptyStructure.{v}.emptyTy PUnit.{v + 2}
  let U := setUnitStructure.{v}.unitTy PUnit.{v + 2}
  let f : (setNaturalModel.{v}).Tm PUnit.{v + 2} (setPiStructure.arr E U) :=
    mkSetArr E U fun γ e ↦ PEmpty.elim (cast (setTyFn_emptyTy PUnit.{v + 2} γ) e)
  let tag : Limits.Types.Pushout (TypeCat.ofHom (setArrFn f PUnit.unit))
      (TypeCat.ofHom (setArrFn f PUnit.unit)) → Bool :=
    Quot.lift (Sum.elim (fun _ ↦ true) (fun _ ↦ false)) fun _ _ hr ↦ by
      cases hr with
      | inl_inr s => exact PEmpty.elim (cast (setTyFn_emptyTy PUnit.{v + 2} PUnit.unit) s)
  have hpt := congrArg (fun u ↦ tag (cast (setTyFn_pushoutTy f f PUnit.unit)
    (setArrFn u PUnit.unit (setTmFn (setUnitStructure.{v}.star PUnit.{v + 2}) PUnit.unit)))) h
  rw [setArrFn_pushoutInl, setArrFn_pushoutInr] at hpt
  exact Bool.noConfusion hpt

/-- Sharpness counterexample: the constant `𝟏` cocone over `𝟏 ← 𝟎 → 𝟏` fails the internal
pushout universal property `isPushout` in `setNaturalModel` (detected at target `𝟐`). -/
theorem not_isPushout_constUnit :
    ¬ Nonempty ((setNaturalModel.{v}).Tm PUnit.{v + 2}
      (isEquivTy setPiStructure setSigmaStructure setIdStructure
        (coconeMap setPiStructure setSigmaStructure setIdStructure
          (mkSetArr (setEmptyStructure.{v}.emptyTy PUnit.{v + 2})
            (setUnitStructure.{v}.unitTy PUnit.{v + 2})
            fun γ e ↦ PEmpty.elim (cast (setTyFn_emptyTy PUnit.{v + 2} γ) e))
          (mkSetArr (setEmptyStructure.{v}.emptyTy PUnit.{v + 2})
            (setUnitStructure.{v}.unitTy PUnit.{v + 2})
            fun γ e ↦ PEmpty.elim (cast (setTyFn_emptyTy PUnit.{v + 2} γ) e))
          (setPiStructure.idFunc (setUnitStructure.{v}.unitTy PUnit.{v + 2}))
          (setPiStructure.idFunc (setUnitStructure.{v}.unitTy PUnit.{v + 2}))
          (reflHtpy setPiStructure setIdStructure
            (setPiStructure.compFunc
              (setPiStructure.idFunc (setUnitStructure.{v}.unitTy PUnit.{v + 2}))
              (mkSetArr (setEmptyStructure.{v}.emptyTy PUnit.{v + 2})
                (setUnitStructure.{v}.unitTy PUnit.{v + 2})
                fun γ e ↦ PEmpty.elim (cast (setTyFn_emptyTy PUnit.{v + 2} γ) e))))
          (setBoolStructure.{v}.boolTy PUnit.{v + 2})))) := by
  rintro ⟨heq⟩
  let M := setNaturalModel.{v}
  let π := setPiStructure.{v}
  let ς := setSigmaStructure.{v}
  let ι := setIdStructure.{v}
  let Γ := PUnit.{v + 2}
  let E := setEmptyStructure.{v}.emptyTy Γ
  let U := setUnitStructure.{v}.unitTy Γ
  let B := setBoolStructure.{v}.boolTy Γ
  let f : M.Tm Γ (π.arr E U) :=
    mkSetArr E U fun γ e ↦ PEmpty.elim (cast (setTyFn_emptyTy Γ γ) e)
  let cmap := coconeMap π ς ι f f (π.idFunc U) (π.idFunc U)
    (reflHtpy π ι (π.compFunc (π.idFunc U) f)) B
  let secPair := ς.fstProd heq
  let g := ς.fst secPair
  let K := ς.snd secPair
  have hKty : M.wkTy (M.sec g) (htpyArr π ι
      (π.compFunc ((cmap.wk (M.proj Γ _)).cast (π.arr_wk _ _ _))
        ((M.var Γ _).cast (π.arr_wk _ _ _)))
      (π.idFunc (M.wkTy (M.proj Γ _) _))) =
      htpyArr π ι (π.compFunc cmap g) (π.idFunc (coconeTy π ς ι f f B)) := by
    rw [htpyArr_wk]
    refine htpyArr_congr π ι (M.wkTy_sec_proj g _) (M.wkTy_sec_proj g _) ?_ ?_
    · rw [Tm.cast_val, Tm.wk_val, π.compFunc_wk_val]
      exact π.compFunc_val_congr (M.wkTy_sec_proj g _) (M.wkTy_sec_proj g _) (M.wkTy_sec_proj g _)
        (M.wk_sec_proj_val g cmap.val) (by rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, M.sec_var_val])
    · rw [Tm.cast_val, Tm.wk_val, π.idFunc_wk_val]
      exact π.idFunc_val_congr (M.wkTy_sec_proj g _)
  have hsec : π.compFunc cmap g = π.idFunc (coconeTy π ς ι f f B) :=
    (π.equiv _ _).injective (setId_eq_of_tm (π.app (K.cast hKty)))
  let cTrue : M.Tm Γ (π.arr U B) := mkSetArr U B fun γ _ ↦ setTmFn (setBoolStructure.{v}.btrue Γ) γ
  let cFalse : M.Tm Γ (π.arr U B) :=
    mkSetArr U B fun γ _ ↦ setTmFn (setBoolStructure.{v}.bfalse Γ) γ
  let hEmpty : M.Tm Γ (htpyArr π ι (π.compFunc cTrue f) (π.compFunc cFalse f)) :=
    π.lam <| mkSetTm _ fun p ↦ PEmpty.elim (cast (setTyFn_emptyTy Γ (setExtBase p)) (setExtVal p))
  let coc : M.Tm Γ (coconeTy π ς ι f f B) := mkCocone π ς ι f f cTrue cFalse hEmpty
  have happ : π.appArr cmap (π.appArr g coc) = coc := by
    rw [← π.appArr_compFunc, hsec, π.appArr_idFunc]
  let h : M.Tm Γ (π.arr U B) := π.appArr g coc
  have hlegs : ς.fst (π.appArr cmap h) = ς.pairProd h h := by
    have hwk := fst_appArr_coconeMap_wk π ς ι (𝟙 Γ) f f (π.idFunc U) (π.idFunc U)
      (reflHtpy π ι (π.compFunc (π.idFunc U) f)) ((h.wk (𝟙 Γ)).cast (π.arr_wk (𝟙 Γ) U B))
    have hL : (ς.fst ((π.appArr (((cmap.wk (𝟙 Γ)).cast (π.arr_wk (𝟙 Γ) _ _)))
        (((h.wk (𝟙 Γ)).cast (π.arr_wk (𝟙 Γ) U B)).cast (π.arr_wk (𝟙 Γ) U B).symm)).cast
        (coconeTy_wk π ς ι (𝟙 Γ) f f B))).val = (ς.fst (π.appArr cmap h)).val := by
      have hAppEq : (π.appArr (((cmap.wk (𝟙 Γ)).cast (π.arr_wk (𝟙 Γ) _ _)))
          (((h.wk (𝟙 Γ)).cast (π.arr_wk (𝟙 Γ) U B)).cast (π.arr_wk (𝟙 Γ) U B).symm)).cast
          (coconeTy_wk π ς ι (𝟙 Γ) f f B) =
          ((π.appArr cmap h).wk (𝟙 Γ)).cast (coconeTy_wk π ς ι (𝟙 Γ) f f B) := Tm.ext <| by
        rw [Tm.cast_val, Tm.cast_val, Tm.wk_val, π.appArr_wk_val]
        exact π.appArr_val_congr rfl rfl rfl rfl
      exact (congrArg (fun x ↦ (ς.fst x).val) hAppEq).trans
        ((congrArg Tm.val (fst_cocone_wk π ς ι (𝟙 Γ) f f (π.appArr cmap h))).symm.trans (by
          rw [Tm.cast_val, Tm.wk_val, CategoryTheory.Functor.map_id, Category.id_comp]
          rfl))
    have hR : (ς.pairProd (π.compFunc ((h.wk (𝟙 Γ)).cast (π.arr_wk (𝟙 Γ) U B))
          (((π.idFunc U).wk (𝟙 Γ)).cast (π.arr_wk (𝟙 Γ) U U)))
        (π.compFunc ((h.wk (𝟙 Γ)).cast (π.arr_wk (𝟙 Γ) U B))
          (((π.idFunc U).wk (𝟙 Γ)).cast (π.arr_wk (𝟙 Γ) U U)))).val = (ς.pairProd h h).val := by
      rw [π.idFunc_wk, π.compFunc_idFunc_right]
      exact ς.pairProd_val_congr (by rw [M.wkTy_id, M.wkTy_id]) (by rw [M.wkTy_id, M.wkTy_id])
        (by rw [Tm.cast_val, Tm.wk_val, CategoryTheory.Functor.map_id, Category.id_comp])
        (by rw [Tm.cast_val, Tm.wk_val, CategoryTheory.Functor.map_id, Category.id_comp])
    exact Tm.ext (hL.symm.trans ((congrArg Tm.val hwk).trans hR))
  have hpair : ς.pairProd h h = ς.pairProd cTrue cFalse :=
    hlegs.symm.trans ((congrArg ς.fst happ).trans (fst_mkCocone π ς ι f f cTrue cFalse hEmpty))
  have h1 : h = cTrue := (ς.fstProd_pairProd h h).symm.trans
    ((congrArg ς.fstProd hpair).trans (ς.fstProd_pairProd cTrue cFalse))
  have h2 : h = cFalse := (ς.sndProd_pairProd h h).symm.trans
    ((congrArg ς.sndProd hpair).trans (ς.sndProd_pairProd cTrue cFalse))
  have htf := congrArg (fun u ↦ cast (setTyFn_boolTy Γ PUnit.unit)
    (setArrFn u PUnit.unit (setTmFn (setUnitStructure.{v}.star Γ) PUnit.unit))) (h1.symm.trans h2)
  dsimp only [cTrue, cFalse] at htf
  rw [setArrFn_mkSetArr, setArrFn_mkSetArr, setTmFn_btrue, setTmFn_bfalse] at htf
  exact Bool.noConfusion (congrArg ULift.down htf)

/-- Every identity function `idFunc A` satisfies the internal locality predicate `isMapLocalTy`
for any target type `X` in `setNaturalModel`. -/
theorem setIdFunc_isMapLocalTy {Γ : Type (v + 1)} (A X : (setNaturalModel.{v}).Ty Γ) :
    Nonempty ((setNaturalModel.{v}).Tm Γ
      (isMapLocalTy setPiStructure setSigmaStructure setIdStructure
        (setPiStructure.idFunc A) X)) := by
  let M := setNaturalModel.{v}
  let π := setPiStructure.{v}
  let ς := setSigmaStructure.{v}
  let ι := setIdStructure.{v}
  have hpre : precompArr π (π.idFunc A) X = π.idFunc (π.arr A X) := (π.equiv _ _).injective <|
    Tm.ext <| by
      change (π.app (precompArr π (π.idFunc A) X)).val = (π.app (π.idFunc (π.arr A X))).val
      rw [← π.appArr_wk_var (precompArr π (π.idFunc A) X),
        ← π.appArr_wk_var (π.idFunc (π.arr A X)), π.idFunc_wk, π.appArr_idFunc]
      let p := M.proj Γ (π.arr A X)
      have h1 : (π.appArr (((precompArr π (π.idFunc A) X).wk p).cast (π.arr_wk p _ _))
          (M.var Γ (π.arr A X))).val =
          (π.appArr (precompArr π (π.idFunc (M.wkTy p A)) (M.wkTy p X))
            ((M.var Γ (π.arr A X)).cast (π.arr_wk p A X))).val :=
        π.appArr_val_congr (π.arr_wk p A X) (π.arr_wk p A X)
          ((precompArr_wk_val π p (π.idFunc A) X).trans (by rw [π.idFunc_wk])) rfl
      rw [h1, appArr_precompArr, π.compFunc_idFunc_right, Tm.cast_val]
  change Nonempty (M.Tm Γ (isEquivTy π ς ι (precompArr π (π.idFunc A) X)))
  rw [hpre]
  exact ⟨idIsEquiv π ς ι (π.arr A X)⟩

/-- The constant identity-map family over any index type `I` and family `A` satisfies the internal
family-locality predicate `isFamLocalTy` for any target type `X` in `setNaturalModel`. -/
theorem setIdFunc_isFamLocalTy {Γ : Type (v + 1)} (I : (setNaturalModel.{v}).Ty Γ)
    (A : (setNaturalModel.{v}).Ty ((setNaturalModel.{v}).ext Γ I))
    (X : (setNaturalModel.{v}).Ty Γ) :
    Nonempty ((setNaturalModel.{v}).Tm Γ
      (isFamLocalTy setPiStructure setSigmaStructure setIdStructure
        (setPiStructure.idFunc A) X)) :=
  ⟨setPiStructure.lam (setIdFunc_isMapLocalTy A _).some⟩

/-- In the 0-truncated set-pushout `setPushoutTy` (HoTT Book §6.9), the pushout of `1 ← 2 → 1`
(the suspension of `𝟐`, HoTT Book Lemma 6.5.1) over `PUnit` collapses to a `Subsingleton`. -/
theorem subsingleton_setPushout_circle (γ : PUnit.{v + 2}) :
    let A := setUnitStructure.{v}.unitTy PUnit.{v + 2}
    let S := setBoolStructure.{v}.boolTy PUnit.{v + 2}
    let f : (setNaturalModel.{v}).Tm PUnit.{v + 2} (setPiStructure.arr S A) :=
      mkSetArr S A fun γ' _ ↦ setTmFn (setUnitStructure.{v}.star PUnit.{v + 2}) γ'
    Subsingleton (setTyFn (setPushoutTy f f) γ) := by
  intro A S f
  rw [setTyFn_pushoutTy]
  have hSubA : Subsingleton (setTyFn A γ) := by
    rw [setTyFn_unitTy]
    infer_instance
  let pt : setTyFn A γ := setTmFn (setUnitStructure.{v}.star PUnit.{v + 2}) γ
  let s0 : setTyFn S γ := setTmFn (setBoolStructure.{v}.btrue PUnit.{v + 2}) γ
  have hglue : Limits.Types.Pushout.inl (TypeCat.ofHom (setArrFn f γ))
      (TypeCat.ofHom (setArrFn f γ)) pt =
      Limits.Types.Pushout.inr (TypeCat.ofHom (setArrFn f γ))
        (TypeCat.ofHom (setArrFn f γ)) pt := by
    have hc := ConcreteCategory.congr_hom
      (Limits.Types.Pushout.condition (TypeCat.ofHom (setArrFn f γ))
        (TypeCat.ofHom (setArrFn f γ))) s0
    have hf : setArrFn f γ s0 = pt := @Subsingleton.elim _ hSubA _ _
    change Limits.Types.Pushout.inl _ _ (setArrFn f γ s0) =
      Limits.Types.Pushout.inr _ _ (setArrFn f γ s0) at hc
    rw [hf] at hc
    exact hc
  refine ⟨fun x y ↦ ?_⟩
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      cases a with
      | inl a₁ =>
        have ha : a₁ = pt := @Subsingleton.elim _ hSubA a₁ pt
        subst ha
        cases b with
        | inl b₁ =>
          have hb : b₁ = pt := @Subsingleton.elim _ hSubA b₁ pt
          subst hb
          rfl
        | inr b₂ =>
          have hb : b₂ = pt := @Subsingleton.elim _ hSubA b₂ pt
          subst hb
          exact hglue
      | inr a₂ =>
        have ha : a₂ = pt := @Subsingleton.elim _ hSubA a₂ pt
        subst ha
        cases b with
        | inl b₁ =>
          have hb : b₁ = pt := @Subsingleton.elim _ hSubA b₁ pt
          subst hb
          exact hglue.symm
        | inr b₂ =>
          have hb : b₂ = pt := @Subsingleton.elim _ hSubA b₂ pt
          subst hb
          rfl

end SetPushouts

section SetUniverseLift

private lemma sigma_fun_ext_u {X : Type (v + 1)} {F₁ F₂ : X → Type u} (hF : F₁ = F₂)
    {f₁ : ∀ x, F₁ x} {f₂ : ∀ x, F₂ x} (hf : ∀ x, cast (congrFun hF x) (f₁ x) = f₂ x) :
    (⟨F₁, f₁⟩ : Σ F : X → Type u, ∀ x, F x) = ⟨F₂, f₂⟩ := by
  subst hF
  exact congrArg _ (funext hf)

private lemma sigma_mk_eq_u {α : Type (v + 1)} {β : α → Type (v + 1)} {a₁ a₂ : α} (ha : a₁ = a₂)
    {b₁ : β a₁} {b₂ : β a₂} (hb : cast (congrArg β ha) b₁ = b₂) :
    (⟨a₁, b₁⟩ : Σ x : α, β x) = ⟨a₂, b₂⟩ := by
  subst ha
  cases hb
  rfl

private lemma sigma_heq_app_u {X : Type (v + 1)} {F₁ F₂ : X → Type u} (hF : F₁ = F₂)
    {f₁ : ∀ x, F₁ x} {f₂ : ∀ x, F₂ x} (hf : HEq f₁ f₂) (x : X) : HEq (f₁ x) (f₂ x) := by
  subst hF
  cases eq_of_heq hf
  rfl

private example {C : Type u} [Category.{v} C]
    (L : CumulativeLift (terminalNaturalModel.{w, v, u} C) (terminalNaturalModel.{w, v, u} C))
    (π : (terminalNaturalModel.{w, v, u} C).PiStructure)
    (ς : (terminalNaturalModel.{w, v, u} C).SigmaStructure)
    (ι : (terminalNaturalModel.{w, v, u} C).IdStructure) :
    L.IsUnivalent π ς ι :=
  fun {Γ} _ _ ↦ ⟨⟨toConstPUnit.{w} Γ,
    NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)⟩⟩

/-- Presheaf of small (`Type v`-valued) type families over `C = Type (v + 1)`. -/
@[expose] def setSmallTyObj : (Type (v + 1))ᵒᵖ ⥤ Type (v + 2) where
  obj Γ := ULift.{v + 2, v + 1} (Γ.unop → Type v)
  map σ := TypeCat.ofHom fun A ↦ ULift.up fun δ ↦ A.down (σ.unop δ)

/-- Presheaf of small dependent sections over `setSmallTyObj`. -/
@[expose] def setSmallTmObj : (Type (v + 1))ᵒᵖ ⥤ Type (v + 2) where
  obj Γ := ULift.{v + 2, v + 1} (Σ A : Γ.unop → Type v, ∀ γ : Γ.unop, A γ)
  map σ := TypeCat.ofHom fun p ↦ ULift.up ⟨fun δ ↦ p.down.fst (σ.unop δ),
    fun δ ↦ p.down.snd (σ.unop δ)⟩

/-- Typing projection `setSmallTmObj ⟶ setSmallTyObj`. -/
@[expose] def setSmallTp : setSmallTmObj.{v} ⟶ setSmallTyObj.{v} where
  app _ := TypeCat.ofHom fun p ↦ ULift.up p.down.fst

/-- Small-family natural model over `C = Type (v + 1)` classifying `Type v`-valued families. -/
@[expose] noncomputable def setSmallNaturalModel :
    NaturalModel.{v + 2, v + 1, v + 2} (Type (v + 1)) where
  tyObj := setSmallTyObj.{v}
  tmObj := setSmallTmObj.{v}
  tp := setSmallTp.{v}
  pullback Γ A :=
    let Afn : Γ → Type v := (A.app (Opposite.op Γ) (ULift.up (𝟙 Γ))).down
    let extObj : Type (v + 1) := Σ γ : Γ, ULift.{v + 1, v} (Afn γ)
    let projHom : extObj ⟶ Γ := TypeCat.ofHom Sigma.fst
    let varHom : uliftYoneda.{v + 2}.obj extObj ⟶ setSmallTmObj.{v} :=
      { app := fun _ ↦ TypeCat.ofHom fun f ↦ ULift.up
          ⟨fun δ ↦ Afn (ConcreteCategory.hom f.down δ).fst,
           fun δ ↦ (ConcreteCategory.hom f.down δ).snd.down⟩ }
    have hA_app (Δ : (Type (v + 1))ᵒᵖ) (f : ULift.{v + 2} (Δ.unop ⟶ Γ)) :
        A.app Δ f = ULift.up fun δ ↦ Afn (f.down δ) := ConcreteCategory.congr_hom
      (A.naturality f.down.op) (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))
    have hw : varHom ≫ setSmallTp.{v} = uliftYoneda.{v + 2}.map projHom ≫ A := by
      ext Δ ⟨f⟩
      exact (hA_app Δ (ULift.up (f ≫ projHom))).symm
    let sndHom (s : Limits.PullbackCone setSmallTp.{v} A) (Δ : (Type (v + 1))ᵒᵖ) (x : s.pt.obj Δ) :
        Δ.unop ⟶ Γ := (s.snd.app Δ x).down
    have hcond (s : Limits.PullbackCone setSmallTp.{v} A) (Δ : (Type (v + 1))ᵒᵖ) (x : s.pt.obj Δ) :
        (s.fst.app Δ x).down.fst = fun δ ↦ Afn (sndHom s Δ x δ) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) x
      change ULift.up (s.fst.app Δ x).down.fst = A.app Δ (s.snd.app Δ x) at h
      rw [hA_app] at h
      exact congrArg ULift.down h
    { ext := extObj
      proj := projHom
      var := varHom
      w := hw
      isLimit := Limits.PullbackCone.IsLimit.mk hw
        (fun s ↦
          { app := fun Δ ↦ TypeCat.ofHom fun x ↦ ULift.up (TypeCat.ofHom fun δ ↦
              ⟨sndHom s Δ x δ, ULift.up (cast (congrFun (hcond s Δ x) δ)
                ((s.fst.app Δ x).down.snd δ))⟩)
            naturality := fun {Δ Θ} φ ↦ by
              ext x
              apply ULift.ext
              refine ConcreteCategory.hom_ext _ _ fun θ ↦ ?_
              have hsnd : sndHom s Θ (s.pt.map φ x) = φ.unop ≫ sndHom s Δ x :=
                congrArg ULift.down (ConcreteCategory.congr_hom (s.snd.naturality φ) x)
              have hfst : (s.fst.app Θ (s.pt.map φ x)).down =
                  ⟨fun θ' ↦ (s.fst.app Δ x).down.fst (φ.unop θ'),
                    fun θ' ↦ (s.fst.app Δ x).down.snd (φ.unop θ')⟩ :=
                congrArg ULift.down (ConcreteCategory.congr_hom (s.fst.naturality φ) x)
              refine sigma_mk_eq_u (ConcreteCategory.congr_hom hsnd θ) ?_
              have h2θ := sigma_heq_app_u (Sigma.ext_iff.mp hfst).left
                (Sigma.ext_iff.mp hfst).right θ
              exact eq_of_heq ((cast_heq _ _).trans ((show ∀ {α β : Type v} (a : α) (b : β),
                HEq a b → HEq (ULift.up.{v + 1, v} a) (ULift.up.{v + 1, v} b) by
                intro _ _ _ _ hh
                cases type_eq_of_heq hh
                cases eq_of_heq hh
                rfl) _ _ ((cast_heq _ _).trans (h2θ.trans (cast_heq _ _).symm)))) })
        (fun s ↦ by
          ext Δ x
          apply ULift.ext
          exact sigma_fun_ext_u (hcond s Δ x).symm fun _ ↦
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
          have h1 : (⟨fun δ' ↦ Afn (mf δ').fst, fun δ' ↦ (mf δ').snd.down⟩ :
              Σ B : Δ.unop → Type v, ∀ δ', B δ') = (s.fst.app Δ x).down :=
            congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ Δ) x)
          refine sigma_mk_eq_u h2 ?_
          have h2δ := sigma_heq_app_u (Sigma.ext_iff.mp h1).left (Sigma.ext_iff.mp h1).right δ
          exact eq_of_heq ((cast_heq _ _).trans ((show ∀ {α β : Type v} (a : ULift.{v + 1, v} α)
            (b : β), HEq a.down b → HEq a (ULift.up.{v + 1, v} b) by
            intro _ _ ⟨_⟩ _ hh
            cases type_eq_of_heq hh
            cases eq_of_heq hh
            rfl) _ _ (h2δ.trans (cast_heq _ _).symm)))) }

/-- Underlying `Type v`-valued family of a type in `setSmallNaturalModel`. -/
@[expose] noncomputable def setSmallTyFn {Γ : Type (v + 1)} (A : (setSmallNaturalModel.{v}).Ty Γ) :
    Γ → Type v := (A.app (Opposite.op Γ) (ULift.up (𝟙 Γ))).down

/-- Assemble a `Type v`-valued family into a semantic type in `setSmallNaturalModel`. -/
@[expose] noncomputable def mkSetSmallTy {Γ : Type (v + 1)} (F : Γ → Type v) :
    (setSmallNaturalModel.{v}).Ty Γ :=
  { app := fun _ ↦ TypeCat.ofHom fun f ↦ ULift.up fun δ ↦ F (ConcreteCategory.hom f.down δ) }

/-- Global universe constant `U₀ : (Functor.const (Type (v + 1))ᵒᵖ).obj PUnit ⟶
setNaturalModel.tyObj` classifying `Type v`-families. -/
@[expose] noncomputable def setSmallUnivPt : (Functor.const (Type (v + 1))ᵒᵖ).obj PUnit.{v + 3} ⟶
    (setNaturalModel.{v}).tyObj where
  app _ := TypeCat.ofHom fun _ _ ↦ Type v

/-- Tarski-style cumulative universe lift `setSmallNaturalModel.{v} → setNaturalModel.{v}` over
`Type (v + 1)` lifting `Type v`-families via `ULift` (is not shown to satisfy strict type-equality
closure `Cumulative*`; see `closedSmallCumulativeLift` in `SetModelClosure.lean` for a strict
witness). -/
@[expose] noncomputable def setCumulativeLift :
    CumulativeLift (setSmallNaturalModel.{v}) (setNaturalModel.{v}) where
  liftTyMor := { app := fun _ ↦ TypeCat.ofHom fun A δ ↦ ULift.{v + 1, v} (A.down δ) }
  liftTmMor := { app := fun _ ↦ TypeCat.ofHom fun p ↦
    ⟨fun δ ↦ ULift.{v + 1, v} (p.down.fst δ), fun δ ↦ ULift.up (p.down.snd δ)⟩ }
  isPullback_lift :=
    IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk (rfl : _ ≫ setTp.{v} = setSmallTp.{v} ≫ _)
      (fun s ↦
        ({  app := fun Δ ↦ TypeCat.ofHom fun x ↦
              let F : Δ.unop → Type v := (s.snd.app Δ x).down
              let p : Σ G : Δ.unop → Type (v + 1), ∀ δ, G δ := s.fst.app Δ x
              have hp : p.fst = fun δ ↦ ULift.{v + 1, v} (F δ) := by
                have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) x
                exact h
              ULift.up ⟨F, fun δ ↦ (cast (congrFun hp δ) (p.snd δ)).down⟩
            naturality := fun {Δ Θ} φ ↦ by
              ext x
              apply ULift.ext
              have hsnd : (s.snd.app Θ (s.pt.map φ x)).down =
                  fun θ ↦ (s.snd.app Δ x).down (φ.unop θ) :=
                congrArg ULift.down (ConcreteCategory.congr_hom (s.snd.naturality φ) x)
              have hfst : s.fst.app Θ (s.pt.map φ x) =
                  ⟨fun θ ↦ (s.fst.app Δ x).fst (φ.unop θ),
                    fun θ ↦ (s.fst.app Δ x).snd (φ.unop θ)⟩ :=
                ConcreteCategory.congr_hom (s.fst.naturality φ) x
              refine sigma_fun_ext_u hsnd fun θ ↦ ?_
              have h2θ := sigma_heq_app_u (Sigma.ext_iff.mp hfst).left
                (Sigma.ext_iff.mp hfst).right θ
              exact eq_of_heq ((cast_heq _ _).trans ((show ∀ {α β : Type v} (_ : α = β)
                (a : ULift.{v + 1, v} α) (b : ULift.{v + 1, v} β), HEq a b → HEq a.down b.down by
                rintro _ _ rfl _ _ hh
                cases eq_of_heq hh
                rfl) (congrFun hsnd θ) _ _
                ((cast_heq _ _).trans (h2θ.trans (cast_heq _ _).symm)))) }
          : s.pt ⟶ setSmallTmObj.{v}))
      (fun s ↦ by
        ext Δ x
        have hp : (s.fst.app Δ x).fst = fun δ ↦ ULift.{v + 1, v} ((s.snd.app Δ x).down δ) := by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) x
          exact h
        exact sigma_fun_ext_u hp.symm fun _ ↦ eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
      (fun _ ↦ by
        ext _ _
        rfl)
      (fun s m hm₁ hm₂ ↦ by
        ext Δ x
        apply ULift.ext
        have h2 : (m.app Δ x).down.fst = (s.snd.app Δ x).down := by
          have h := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ Δ) x)
          exact h
        have h1 : (⟨fun δ ↦ ULift.{v + 1, v} ((m.app Δ x).down.fst δ),
            fun δ ↦ ULift.up ((m.app Δ x).down.snd δ)⟩ :
            Σ G : Δ.unop → Type (v + 1), ∀ δ, G δ) = s.fst.app Δ x :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ Δ) x
        refine sigma_fun_ext_u h2 fun δ ↦ ?_
        have h1δ := sigma_heq_app_u (Sigma.ext_iff.mp h1).left (Sigma.ext_iff.mp h1).right δ
        exact eq_of_heq ((cast_heq _ _).trans ((show ∀ {α β : Type v} (_ : α = β) (a : α)
          (b : ULift.{v + 1, v} β), HEq (ULift.up.{v + 1, v} a) b → HEq a b.down by
          rintro _ _ rfl _ ⟨_⟩ hh
          cases eq_of_heq hh
          rfl) (congrFun h2 δ) _ _ (h1δ.trans (cast_heq _ _).symm)))))
  uPt := setSmallUnivPt.{v}
  codeEquiv Γ :=
    let U : (setNaturalModel.{v}).Ty Γ := toConstPUnit.{v + 2} Γ ≫ setSmallUnivPt.{v}
    { toFun := fun A ↦ mkSetTm U fun γ ↦ setSmallTyFn A γ
      invFun := fun c ↦ mkSetSmallTy fun γ ↦ setTmFn c γ
      left_inv := fun A ↦ by
        ext Δ ⟨f⟩
        exact (ConcreteCategory.congr_hom (A.naturality f.op)
          (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))).symm
      right_inv := fun _ ↦ Tm.ext (setTm_val_ext rfl fun _ ↦ rfl) }
  code_wk_val σ A := setTm_wk_val_ext σ _ _ (fun _ ↦ rfl) fun δ ↦ by
    change setSmallTyFn A (σ δ) = setSmallTyFn ((setSmallNaturalModel.{v}).wkTy σ A) δ
    exact congrFun (congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op)
      (ULift.up (𝟙 _) : (uliftYoneda.{v + 2}.obj _).obj (Opposite.op _))).symm) δ

/-- Non-univalence of `setCumulativeLift` (Hofmann–Streicher 1998; HoTT Book Example 3.1.9):
unique universe loops, equality reflection, and Boolean negation on `ULift (ULift Bool)` refute
`IsUnivalent`. -/
theorem not_isUnivalent_setCumulativeLift : ¬ (setCumulativeLift.{v}).IsUnivalent
    (setPiStructure.{v}) (setSigmaStructure.{v}) (setIdStructure.{v}) := by
  intro huniv
  let M₀ := setSmallNaturalModel.{v}
  let M₁ := setNaturalModel.{v}
  let L := setCumulativeLift.{v}
  let π₁ := setPiStructure.{v}
  let ς₁ := setSigmaStructure.{v}
  let ι₁ := setIdStructure.{v}
  let boolSmall : M₀.Ty PUnit.{v + 2} := mkSetSmallTy fun _ ↦ ULift.{v, 0} Bool
  let c : M₁.Tm PUnit.{v + 2} (L.univTy PUnit.{v + 2}) := L.code boolSmall
  have hel : ∀ γ : PUnit.{v + 2}, setTyFn (L.el c) γ = ULift.{v + 1, v} (ULift.{v, 0} Bool) :=
    fun _ ↦ by
      rw [L.el_code]
      rfl
  let negMap : M₁.Tm PUnit.{v + 2} (π₁.arr (L.el c) (L.el c)) := mkSetArr (L.el c) (L.el c)
    fun γ x ↦ cast (hel γ).symm (ULift.up (ULift.up !(cast (hel γ) x).down.down))
  have hinv : π₁.compFunc negMap negMap = π₁.idFunc (L.el c) := setArr_ext fun γ x ↦ by
    rw [setArrFn_compFunc, setArrFn_idFunc]
    dsimp only [negMap]
    rw [setArrFn_mkSetArr, setArrFn_mkSetArr, cast_cast, cast_eq, Bool.not_not]
    exact (congrArg (cast _) (show ULift.up (ULift.up (cast (hel γ) x).down.down) = cast (hel γ) x
      by
        rcases cast (hel γ) x with ⟨⟨_⟩⟩
        rfl)).trans (by rw [cast_cast, cast_eq])
  have heq_map : negMap = π₁.idFunc (L.el c) := eq_idFunc_of_isUnivalent_eqReflection
    L π₁ ς₁ ι₁ huniv c (setId_subsingleton c c) (fun p ↦ setId_eq_of_tm p) negMap hinv
  let t0 : setTyFn (L.el c) PUnit.unit := cast (hel PUnit.unit).symm (ULift.up (ULift.up true))
  have hfn := congrFun (congrArg (fun f ↦ setArrFn f PUnit.unit) heq_map) t0
  rw [setArrFn_idFunc] at hfn
  dsimp only [negMap, t0] at hfn
  rw [setArrFn_mkSetArr, cast_cast, cast_eq] at hfn
  have h1 := congrArg (fun z ↦ (cast (hel PUnit.unit) z).down.down) hfn
  rw [cast_cast, cast_eq, cast_cast, cast_eq] at h1
  exact Bool.noConfusion h1

end SetUniverseLift

section PropUniverse

private lemma plift_heq {P Q : Prop} (h : P = Q) (a : PLift P) (b : PLift Q) : HEq a b := by
  subst h
  cases a
  cases b
  rfl

/-- Presheaf of `Prop`-valued families over `C = Type (v + 1)`. -/
@[expose] def propTyObj : (Type (v + 1))ᵒᵖ ⥤ Type (v + 2) where
  obj Γ := ULift.{v + 2, v + 1} (Γ.unop → Prop)
  map σ := TypeCat.ofHom fun P ↦ ULift.up fun δ ↦ P.down (σ.unop δ)

/-- Presheaf of proofs of `Prop`-valued families over `propTyObj`. -/
@[expose] def propTmObj : (Type (v + 1))ᵒᵖ ⥤ Type (v + 2) where
  obj Γ := ULift.{v + 2, v + 1} (Σ P : Γ.unop → Prop, PLift (∀ γ : Γ.unop, P γ))
  map σ := TypeCat.ofHom fun p ↦ ULift.up ⟨fun δ ↦ p.down.fst (σ.unop δ),
    PLift.up fun δ ↦ p.down.snd.down (σ.unop δ)⟩

/-- Typing projection `propTmObj ⟶ propTyObj`. -/
@[expose] def propTp : propTmObj.{v} ⟶ propTyObj.{v} where
  app _ := TypeCat.ofHom fun p ↦ ULift.up p.down.fst

/-- Natural model of propositions over `C = Type (v + 1)` (Hofmann 1997, §3.3, after Def. 3.20:
`Prop` and `Prf` in the set-theoretic model), with types `Γ → Prop`, terms as proofs `∀ γ, P γ`,
and context extension `Σ γ : Γ, ULift (PLift (P γ))`. -/
@[expose] noncomputable def propNaturalModel :
    NaturalModel.{v + 2, v + 1, v + 2} (Type (v + 1)) where
  tyObj := propTyObj.{v}
  tmObj := propTmObj.{v}
  tp := propTp.{v}
  pullback Γ P :=
    let Pfn : Γ → Prop := (P.app (Opposite.op Γ) (ULift.up (𝟙 Γ))).down
    let extObj : Type (v + 1) := Σ γ : Γ, ULift.{v + 1, 0} (PLift (Pfn γ))
    let projHom : extObj ⟶ Γ := TypeCat.ofHom Sigma.fst
    let varHom : uliftYoneda.{v + 2}.obj extObj ⟶ propTmObj.{v} :=
      { app := fun _ ↦ TypeCat.ofHom fun f ↦ ULift.up
          ⟨fun δ ↦ Pfn (ConcreteCategory.hom f.down δ).fst,
           PLift.up fun δ ↦ (ConcreteCategory.hom f.down δ).snd.down.down⟩ }
    have hP_app (Δ : (Type (v + 1))ᵒᵖ) (f : ULift.{v + 2} (Δ.unop ⟶ Γ)) :
        P.app Δ f = ULift.up fun δ ↦ Pfn (f.down δ) := ConcreteCategory.congr_hom
      (P.naturality f.down.op) (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))
    have hw : varHom ≫ propTp.{v} = uliftYoneda.{v + 2}.map projHom ≫ P := by
      ext Δ ⟨f⟩
      exact (hP_app Δ (ULift.up (f ≫ projHom))).symm
    let sndHom (s : Limits.PullbackCone propTp.{v} P) (Δ : (Type (v + 1))ᵒᵖ) (x : s.pt.obj Δ) :
        Δ.unop ⟶ Γ := (s.snd.app Δ x).down
    have hcond (s : Limits.PullbackCone propTp.{v} P) (Δ : (Type (v + 1))ᵒᵖ) (x : s.pt.obj Δ) :
        (s.fst.app Δ x).down.fst = fun δ ↦ Pfn (sndHom s Δ x δ) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) x
      change ULift.up (s.fst.app Δ x).down.fst = P.app Δ (s.snd.app Δ x) at h
      rw [hP_app] at h
      exact congrArg ULift.down h
    { ext := extObj
      proj := projHom
      var := varHom
      w := hw
      isLimit := Limits.PullbackCone.IsLimit.mk hw
        (fun s ↦
          { app := fun Δ ↦ TypeCat.ofHom fun x ↦ ULift.up (TypeCat.ofHom fun δ ↦
              ⟨sndHom s Δ x δ, ULift.up (PLift.up (Eq.mp (congrFun (hcond s Δ x) δ)
                ((s.fst.app Δ x).down.snd.down δ)))⟩)
            naturality := fun {Δ Θ} φ ↦ by
              ext x
              apply ULift.ext
              refine ConcreteCategory.hom_ext _ _ fun θ ↦ ?_
              have hsnd : sndHom s Θ (s.pt.map φ x) = φ.unop ≫ sndHom s Δ x :=
                congrArg ULift.down (ConcreteCategory.congr_hom (s.snd.naturality φ) x)
              exact sigma_mk_eq_u (β := fun γ ↦ ULift.{v + 1, 0} (PLift (Pfn γ)))
                (ConcreteCategory.congr_hom hsnd θ) (Subsingleton.elim _ _) })
        (fun s ↦ by
          ext Δ x
          apply ULift.ext
          exact Sigma.ext (hcond s Δ x).symm
            (plift_heq (congrArg (fun F : Δ.unop → Prop ↦ ∀ δ, F δ) (hcond s Δ x).symm) _ _))
        (fun _ ↦ by
          ext _ _
          rfl)
        (fun s m _ hm₂ ↦ by
          ext Δ x
          apply ULift.ext
          refine ConcreteCategory.hom_ext _ _ fun δ ↦ ?_
          let mf : Δ.unop ⟶ extObj := (m.app Δ x).down
          have h2 : (mf ≫ projHom) δ = sndHom s Δ x δ := ConcreteCategory.congr_hom
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ Δ) x)) δ
          exact sigma_mk_eq_u (β := fun γ ↦ ULift.{v + 1, 0} (PLift (Pfn γ)))
            h2 (Subsingleton.elim _ _)) }

/-- Underlying `Prop`-valued family of a type in `propNaturalModel`. -/
@[expose] noncomputable def propTyFn {Γ : Type (v + 1)} (P : (propNaturalModel.{v}).Ty Γ) :
    Γ → Prop := (P.app (Opposite.op Γ) (ULift.up (𝟙 Γ))).down

/-- Assemble a `Prop`-valued family into a semantic type in `propNaturalModel`. -/
@[expose] noncomputable def mkPropTy {Γ : Type (v + 1)} (F : Γ → Prop) :
    (propNaturalModel.{v}).Ty Γ :=
  { app := fun _ ↦ TypeCat.ofHom fun f ↦ ULift.up fun δ ↦ F (ConcreteCategory.hom f.down δ) }

/-- Global universe constant `Ω : (Functor.const (Type (v + 1))ᵒᵖ).obj PUnit ⟶
setNaturalModel.tyObj` classifying propositions `ULift Prop`. -/
@[expose] noncomputable def propUnivPt : (Functor.const (Type (v + 1))ᵒᵖ).obj PUnit.{v + 3} ⟶
    (setNaturalModel.{v}).tyObj where
  app _ := TypeCat.ofHom fun _ _ ↦ ULift.{v + 1, 0} Prop

/-- Tarski-style universe of propositions `propNaturalModel.{v} → setNaturalModel.{v}` over
`Type (v + 1)` (Hofmann 1997, §3.3, after Def. 3.20: `Prop` and `Prf` in the set-theoretic model),
lifting `P : Γ → Prop` to `fun γ ↦ ULift (PLift (P γ))`. -/
@[expose] noncomputable def propCumulativeLift :
    CumulativeLift (propNaturalModel.{v}) (setNaturalModel.{v}) where
  liftTyMor := { app := fun _ ↦ TypeCat.ofHom fun P δ ↦ ULift.{v + 1, 0} (PLift (P.down δ)) }
  liftTmMor := { app := fun _ ↦ TypeCat.ofHom fun p ↦
    ⟨fun δ ↦ ULift.{v + 1, 0} (PLift (p.down.fst δ)),
     fun δ ↦ ULift.up (PLift.up (p.down.snd.down δ))⟩ }
  isPullback_lift :=
    IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk (rfl : _ ≫ setTp.{v} = propTp.{v} ≫ _)
      (fun s ↦
        ({  app := fun Δ ↦ TypeCat.ofHom fun x ↦
              let F : Δ.unop → Prop := (s.snd.app Δ x).down
              let p : Σ G : Δ.unop → Type (v + 1), ∀ δ, G δ := s.fst.app Δ x
              have hp : p.fst = fun δ ↦ ULift.{v + 1, 0} (PLift (F δ)) := by
                have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) x
                exact h
              ULift.up ⟨F, PLift.up fun δ ↦ (cast (congrFun hp δ) (p.snd δ)).down.down⟩
            naturality := fun {Δ Θ} φ ↦ by
              ext x
              apply ULift.ext
              have hsnd : (s.snd.app Θ (s.pt.map φ x)).down =
                  fun θ ↦ (s.snd.app Δ x).down (φ.unop θ) :=
                congrArg ULift.down (ConcreteCategory.congr_hom (s.snd.naturality φ) x)
              exact Sigma.ext hsnd
                (plift_heq (congrArg (fun G : Θ.unop → Prop ↦ ∀ θ, G θ) hsnd) _ _) }
          : s.pt ⟶ propTmObj.{v}))
      (fun s ↦ by
        ext Δ x
        have hp : (s.fst.app Δ x).fst =
            fun δ ↦ ULift.{v + 1, 0} (PLift ((s.snd.app Δ x).down δ)) := by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) x
          exact h
        refine sigma_fun_ext_u hp.symm fun δ ↦ ?_
        have hsub : Subsingleton ((s.fst.app Δ x).fst δ) := by
          rw [congrFun hp δ]
          infer_instance
        exact @Subsingleton.elim _ hsub _ _)
      (fun _ ↦ by
        ext _ _
        rfl)
      (fun s m _ hm₂ ↦ by
        ext Δ x
        apply ULift.ext
        have h2 : (m.app Δ x).down.fst = (s.snd.app Δ x).down := by
          have h := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ Δ) x)
          exact h
        exact Sigma.ext h2
          (plift_heq (congrArg (fun G : Δ.unop → Prop ↦ ∀ δ, G δ) h2) _ _)))
  uPt := propUnivPt.{v}
  codeEquiv Γ :=
    let U : (setNaturalModel.{v}).Ty Γ := toConstPUnit.{v + 2} Γ ≫ propUnivPt.{v}
    { toFun := fun P ↦ mkSetTm U fun γ ↦ ULift.up (propTyFn P γ)
      invFun := fun c ↦ mkPropTy fun γ ↦ (setTmFn c γ).down
      left_inv := fun P ↦ by
        ext Δ ⟨f⟩
        exact (ConcreteCategory.congr_hom (P.naturality f.op)
          (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))).symm
      right_inv := fun _ ↦ Tm.ext (setTm_val_ext rfl fun _ ↦ rfl) }
  code_wk_val {Δ Γ} σ P := setTm_wk_val_ext σ _ _ (fun _ ↦ rfl) fun δ ↦ by
    change ULift.up (propTyFn P (σ δ)) = ULift.up (propTyFn ((propNaturalModel.{v}).wkTy σ P) δ)
    refine congrArg ULift.up ?_
    have h := congrFun (congrArg ULift.down (ConcreteCategory.congr_hom (P.naturality σ.op)
      (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ)))) δ
    exact h.symm

/-- Non-degeneracy of `propCumulativeLift`: the codes of `True` and `False` are distinct in
`propCumulativeLift.univTy PUnit`. -/
theorem propCumulativeLift_code_true_ne_false :
    propCumulativeLift.{v}.code (mkPropTy (Γ := PUnit.{v + 2}) fun _ ↦ True) ≠
      propCumulativeLift.{v}.code (mkPropTy (Γ := PUnit.{v + 2}) fun _ ↦ False) := fun h ↦ by
  have hdec : mkPropTy (Γ := PUnit.{v + 2}) (fun _ ↦ True) =
      mkPropTy (Γ := PUnit.{v + 2}) (fun _ ↦ False) := by
    rw [← propCumulativeLift.{v}.decode_code (mkPropTy (Γ := PUnit.{v + 2}) fun _ ↦ True),
      ← propCumulativeLift.{v}.decode_code (mkPropTy (Γ := PUnit.{v + 2}) fun _ ↦ False), h]
  have htf : True = False := congrArg (fun P ↦ propTyFn P PUnit.unit) hdec
  exact Eq.mp htf trivial

private lemma propTy_ext {Γ : Type (v + 1)} {P Q : (propNaturalModel.{v}).Ty Γ}
    (h : ∀ γ, propTyFn P γ = propTyFn Q γ) : P = Q := by
  ext Δ ⟨f⟩
  have hP := ConcreteCategory.congr_hom (P.naturality f.op)
    (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))
  have hQ := ConcreteCategory.congr_hom (Q.naturality f.op)
    (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ))
  have hP' : P.app Δ (ULift.up f) = ULift.up fun δ ↦ propTyFn P (ConcreteCategory.hom f δ) := hP
  have hQ' : Q.app Δ (ULift.up f) = ULift.up fun δ ↦ propTyFn Q (ConcreteCategory.hom f δ) := hQ
  change P.app Δ (ULift.up f) = Q.app Δ (ULift.up f)
  rw [hP', hQ']
  exact congrArg ULift.up (funext fun δ ↦ h (ConcreteCategory.hom f δ))

private lemma propTyFn_wk {Δ Γ : Type (v + 1)} (σ : Δ ⟶ Γ) (P : (propNaturalModel.{v}).Ty Γ)
    (δ : Δ) : propTyFn ((propNaturalModel.{v}).wkTy σ P) δ = propTyFn P (σ δ) := by
  have h := congrFun (congrArg ULift.down (ConcreteCategory.congr_hom (P.naturality σ.op)
    (ULift.up (𝟙 Γ) : (uliftYoneda.{v + 2}.obj Γ).obj (Opposite.op Γ)))) δ
  exact h

private lemma propEl_subsingleton {Γ : Type (v + 1)}
    (c : (setNaturalModel.{v}).Tm Γ (propCumulativeLift.{v}.univTy Γ)) (γ : Γ) :
    Subsingleton (setTyFn (propCumulativeLift.{v}.el c) γ) := by
  change Subsingleton (ULift.{v + 1, 0} (PLift (propTyFn (propCumulativeLift.{v}.decode c) γ)))
  infer_instance

private lemma propEquivTy_subsingleton {Γ : Type (v + 1)}
    (c₁ c₂ : (setNaturalModel.{v}).Tm Γ (propCumulativeLift.{v}.univTy Γ)) (γ : Γ) :
    Subsingleton (setTyFn (equivTy setPiStructure setSigmaStructure setIdStructure
      (propCumulativeLift.{v}.el c₁) (propCumulativeLift.{v}.el c₂)) γ) := by
  let M := setNaturalModel.{v}
  let π := setPiStructure.{v}
  let ς := setSigmaStructure.{v}
  let ι := setIdStructure.{v}
  let A := propCumulativeLift.{v}.el c₁
  let B := propCumulativeLift.{v}.el c₂
  have hSubA : ∀ x : Γ, Subsingleton (setTyFn A x) := propEl_subsingleton c₁
  have hSubB : ∀ x : Γ, Subsingleton (setTyFn B x) := propEl_subsingleton c₂
  have hArr : ∀ {X Y : M.Ty Γ}, (∀ x, Subsingleton (setTyFn Y x)) →
      ∀ x, Subsingleton (setTyFn (π.arr X Y) x) := fun hY x ↦ by
    change Subsingleton (setTyFn (π.pi _ _) x)
    rw [setTyFn_pi]
    refine ⟨fun u v ↦ funext fun a ↦ @Subsingleton.elim _ ?_ (u a) (v a)⟩
    rw [setTyFn_wk]
    exact hY _
  have hSubEquiv : ∀ (f : setTyFn (π.arr A B) γ),
      Subsingleton (setTyFn (isEquivTy π ς ι ((M.var Γ (π.arr A B)).cast (π.arr_wk _ A B)))
        (setMkExt (π.arr A B) γ f)) := fun f ↦ by
    let p := setMkExt (π.arr A B) γ f
    have hSec : Subsingleton (setTyFn (secTy π ς ι ((M.var Γ (π.arr A B)).cast (π.arr_wk _ A B)))
        p) := by
      change Subsingleton (setTyFn (ς.sigma _ _) p)
      rw [setTyFn_sigma]
      refine ⟨fun ⟨g₁, H₁⟩ ⟨g₂, H₂⟩ ↦ ?_⟩
      have hBA : Subsingleton (setTyFn (π.arr (M.wkTy (M.proj Γ (π.arr A B)) B)
          (M.wkTy (M.proj Γ (π.arr A B)) A)) p) := by
        rw [← π.arr_wk, setTyFn_wk]
        exact hArr hSubA _
      have hg : g₁ = g₂ := @Subsingleton.elim _ hBA g₁ g₂
      subst hg
      exact congrArg (Sigma.mk g₁) (@Subsingleton.elim _ (setHtpyPi_subsingleton _ _ _) H₁ H₂)
    have hRetr : Subsingleton (setTyFn (retrTy π ς ι ((M.var Γ (π.arr A B)).cast (π.arr_wk _ A B)))
        p) := by
      change Subsingleton (setTyFn (ς.sigma _ _) p)
      rw [setTyFn_sigma]
      refine ⟨fun ⟨g₁, H₁⟩ ⟨g₂, H₂⟩ ↦ ?_⟩
      have hBA : Subsingleton (setTyFn (π.arr (M.wkTy (M.proj Γ (π.arr A B)) B)
          (M.wkTy (M.proj Γ (π.arr A B)) A)) p) := by
        rw [← π.arr_wk, setTyFn_wk]
        exact hArr hSubA _
      have hg : g₁ = g₂ := @Subsingleton.elim _ hBA g₁ g₂
      subst hg
      exact congrArg (Sigma.mk g₁) (@Subsingleton.elim _ (setHtpyPi_subsingleton _ _ _) H₁ H₂)
    change Subsingleton (setTyFn (ς.sigma _ _) p)
    rw [setTyFn_sigma]
    refine ⟨fun ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ ↦ ?_⟩
    have hs : s₁ = s₂ := @Subsingleton.elim _ hSec s₁ s₂
    subst hs
    exact congrArg (Sigma.mk s₁) (@Subsingleton.elim _ (by
      rw [setTyFn_wk]
      exact hRetr) r₁ r₂)
  change Subsingleton (setTyFn (ς.sigma _ _) γ)
  rw [setTyFn_sigma]
  refine ⟨fun ⟨f₁, e₁⟩ ⟨f₂, e₂⟩ ↦ ?_⟩
  have hf : f₁ = f₂ := @Subsingleton.elim _ (hArr hSubB γ) f₁ f₂
  subst hf
  exact congrArg (Sigma.mk f₁) (@Subsingleton.elim _ (hSubEquiv f₁) e₁ e₂)

/-- Propositional univalence (`IsUnivalent`) of Hofmann's (1997, §3.3, after Def. 3.20) universe
of propositions `propCumulativeLift` in `setNaturalModel`, proved via `propext`.

Because `setNaturalModel` has UIP (`setId_subsingleton`) and equality reflection (`setId_eq_of_tm`),
any univalent lift into `setNaturalModel` necessarily has subsingleton fibers; `propCumulativeLift`
is non-degenerate in having two distinct codes (`propCumulativeLift_code_true_ne_false`) rather
than being the terminal model, while every fiber `el c` is a subsingleton. -/
theorem isUnivalent_propCumulativeLift :
    propCumulativeLift.{v}.IsUnivalent setPiStructure setSigmaStructure setIdStructure := by
  intro Γ c₁ c₂
  let M := setNaturalModel.{v}
  let π := setPiStructure.{v}
  let ς := setSigmaStructure.{v}
  let ι := setIdStructure.{v}
  let L := propCumulativeLift.{v}
  let E := equivTy π ς ι (L.el c₁) (L.el c₂)
  let I := ι.idTy (L.univTy Γ) c₁ c₂
  let inv : M.Tm Γ (π.arr E I) := mkSetArr E I fun γ e ↦ by
    let σ : PUnit.{v + 2} ⟶ Γ := TypeCat.ofHom fun _ ↦ γ
    let X : M.Ty PUnit.{v + 2} := M.wkTy σ (L.el c₁)
    let Y : M.Ty PUnit.{v + 2} := M.wkTy σ (L.el c₂)
    let eTm : M.Tm PUnit.{v + 2} (equivTy π ς ι X Y) :=
      (mkSetTm (M.wkTy σ E) fun _ ↦ cast (congrFun (setTyFn_wk σ E) PUnit.unit).symm e).cast
        (equivTy_wk π ς ι σ (L.el c₁) (L.el c₂))
    let f : M.Tm PUnit.{v + 2} (π.arr X Y) := ς.fst eTm
    have hIsEq : M.wkTy (M.sec f) (isEquivTy π ς ι ((M.var PUnit.{v + 2} (π.arr X Y)).cast
        (π.arr_wk _ X Y))) = isEquivTy π ς ι f := by
      rw [isEquivTy_wk]
      refine isEquivTy_congr π ς ι (M.wkTy_sec_proj f X) (M.wkTy_sec_proj f Y) ?_
      rw [Tm.cast_val, Tm.wk_val, Tm.cast_val]
      exact M.sec_var_val f
    let g : M.Tm PUnit.{v + 2} (π.arr Y X) := ς.fst (ς.fstProd ((ς.snd eTm).cast hIsEq))
    have hiff : propTyFn (L.decode c₁) γ ↔ propTyFn (L.decode c₂) γ := by
      constructor
      · intro h1
        have h2 := setArrFn f PUnit.unit
          (cast (congrFun (setTyFn_wk σ (L.el c₁)) PUnit.unit).symm (ULift.up (PLift.up h1)))
        exact (cast (congrFun (setTyFn_wk σ (L.el c₂)) PUnit.unit) h2).down.down
      · intro h2
        have h1 := setArrFn g PUnit.unit
          (cast (congrFun (setTyFn_wk σ (L.el c₂)) PUnit.unit).symm (ULift.up (PLift.up h2)))
        exact (cast (congrFun (setTyFn_wk σ (L.el c₁)) PUnit.unit) h1).down.down
    have hwkP : (propNaturalModel.{v}).wkTy σ (L.decode c₁) =
        (propNaturalModel.{v}).wkTy σ (L.decode c₂) := propTy_ext fun _ ↦ by
      rw [propTyFn_wk, propTyFn_wk]
      exact propext hiff
    have hwkC : (c₁.wk σ).cast (L.univTy_wk σ) = (c₂.wk σ).cast (L.univTy_wk σ) := by
      rw [← L.code_decode ((c₁.wk σ).cast (L.univTy_wk σ)),
        ← L.code_decode ((c₂.wk σ).cast (L.univTy_wk σ)),
        ← L.decode_wk σ c₁, ← L.decode_wk σ c₂, hwkP]
    have hEq : setTmFn c₁ γ = setTmFn c₂ γ := by
      have hc : c₁.wk σ = c₂.wk σ := Tm.ext (congrArg Tm.val hwkC)
      have hpt := congrFun (congrArg setTmFn hc) PUnit.unit
      rw [setTmFn_wk, setTmFn_wk] at hpt
      exact eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq hpt).trans (cast_heq _ _)))
    exact cast (setTyFn_idTy _ _ _ γ).symm (ULift.up (PLift.up hEq))
  exact ⟨isEquivOfStrictInv π ς ι (L.idToEquiv π ς ι c₁ c₂) inv
    (setArr_ext fun γ _ ↦ @Subsingleton.elim _ (propEquivTy_subsingleton c₁ c₂ γ) _ _)
    (setArr_ext fun γ _ ↦ @Subsingleton.elim _ (setId_fiber_subsingleton c₁ c₂ γ) _ _)⟩

private example {Γ : Type (v + 1)}
    (c : (setNaturalModel.{v}).Tm Γ (propCumulativeLift.{v}.univTy Γ))
    (e : (setNaturalModel.{v}).Tm Γ (equivTy setPiStructure setSigmaStructure setIdStructure
      (propCumulativeLift.{v}.el c) (propCumulativeLift.{v}.el c)))
    (f : (setNaturalModel.{v}).Tm Γ (setPiStructure.arr
      (propCumulativeLift.{v}.el c) (propCumulativeLift.{v}.el c)))
    (hinv : setPiStructure.compFunc f f = setPiStructure.idFunc (propCumulativeLift.{v}.el c)) :
    e = idEquiv setPiStructure setSigmaStructure setIdStructure (propCumulativeLift.{v}.el c) ∧
    f = setPiStructure.idFunc (propCumulativeLift.{v}.el c) :=
  ⟨eq_idEquiv_of_isUnivalent_eqReflection propCumulativeLift.{v}
      setPiStructure setSigmaStructure setIdStructure isUnivalent_propCumulativeLift c
      (setId_subsingleton c c) (fun p ↦ setId_eq_of_tm p) e,
   eq_idFunc_of_isUnivalent_eqReflection propCumulativeLift.{v}
      setPiStructure setSigmaStructure setIdStructure isUnivalent_propCumulativeLift c
      (setId_subsingleton c c) (fun p ↦ setId_eq_of_tm p) f hinv⟩

end PropUniverse

end NaturalModel

end PaperLib.CategoryTheory
