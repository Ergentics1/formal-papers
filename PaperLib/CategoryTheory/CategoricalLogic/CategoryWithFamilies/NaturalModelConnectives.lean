module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.NaturalModel

/-!
# Intensional Martin-Löf Connectives on Natural Models

This module equips an arbitrary natural model `M : PaperLib.CategoryTheory.NaturalModel C` with
modular structures for standard intensional Martin-Löf type formers:
dependent products (`PiStructure`, with strict `β` and `η`), strong dependent sums
(`SigmaStructure`, with strict `β` and surjective pairing `η`), intensional identity types
(`IdFormation`, `IdStructure`, with Paulin-Mohring based path induction and strict computation at
`refl`), and base inductive types (`EmptyStructure`, strict-`η` `UnitStructure`, `BoolFormation`,
`BoolStructure`, `CoprodFormation`, `CoprodStructure`, `NatFormation`, `NatStructure`), together
with their derived substitution-stability, congruence, and computation lemmas.

## Main definitions

* `PaperLib.CategoryTheory.NaturalModel.PiStructure`,
  `PaperLib.CategoryTheory.NaturalModel.PiStructure.app`, `lam`, `eval`, `arr`, `appArr`, `lamArr`,
  `idFunc`, `compFunc`, `constFunc`: dependent products and derived non-dependent function calculus.
* `PaperLib.CategoryTheory.NaturalModel.SigmaStructure`,
  `PaperLib.CategoryTheory.NaturalModel.SigmaStructure.fst`, `snd`, `pair`, `prod`, `fstProd`,
  `sndProd`, `pairProd`: strong dependent sums and derived cartesian products.
* `PaperLib.CategoryTheory.NaturalModel.IdFormation`,
  `PaperLib.CategoryTheory.NaturalModel.IdFormation.basedFam`, `basedCtx`, `basedSub`,
  `liftBasedCtx`, `PaperLib.CategoryTheory.NaturalModel.IdStructure`: intensional Martin-Löf
  identity types with Paulin-Mohring based path induction.
* `PaperLib.CategoryTheory.NaturalModel.EmptyStructure`,
  `PaperLib.CategoryTheory.NaturalModel.UnitStructure`,
  `PaperLib.CategoryTheory.NaturalModel.UnitStructure.indUnit`: empty type `𝟎` and strict-`η` unit
  type `𝟏`.
* `PaperLib.CategoryTheory.NaturalModel.BoolFormation`,
  `PaperLib.CategoryTheory.NaturalModel.BoolFormation.liftBoolCtx`,
  `PaperLib.CategoryTheory.NaturalModel.BoolStructure`: boolean type `𝟐`.
* `PaperLib.CategoryTheory.NaturalModel.CoprodFormation`,
  `PaperLib.CategoryTheory.NaturalModel.CoprodFormation.inlSub`, `inrSub`, `liftCoprodCtx`,
  `PaperLib.CategoryTheory.NaturalModel.CoprodStructure`: binary coproducts `A + B`.
* `PaperLib.CategoryTheory.NaturalModel.NatFormation`,
  `PaperLib.CategoryTheory.NaturalModel.NatFormation.stepCtx`, `stepSuccSub`, `liftNatCtx`,
  `PaperLib.CategoryTheory.NaturalModel.NatStructure`: natural numbers `ℕ`.

## Main results

* `PaperLib.CategoryTheory.NaturalModel.PiStructure.app_lam`, `lam_app`, `eval_lam`, `lam_wk_val`,
  `eval_wk_val`, `arr_wk`, `appArr_wk_val`, `appArr_lamArr`, `appArr_idFunc`, `appArr_compFunc`,
  `app_constFunc`, `appArr_constFunc`, `constFunc_wk_val`: `β`/`η`, evaluation, and
  substitution-stability laws for `Π`.
* `PaperLib.CategoryTheory.NaturalModel.SigmaStructure.fst_pair`, `snd_pair_val`, `snd_pair`,
  `pair_fst_snd`, `pair_wk_val`, `prod_wk`, `fstProd_pairProd`, `sndProd_pairProd`, `pairProd_eta`:
  `β`/`η` and substitution-stability laws for strong `Σ`.
* `PaperLib.CategoryTheory.NaturalModel.IdFormation.idTy_congr`, `basedFam_sec`, `basedFam_liftSub`,
  `liftBasedCtx_proj`, `liftBasedCtx_var_val`, `basedSub_liftBasedCtx`,
  `refl_basedSub_liftBasedCtx`: substitution naturality for based path contexts.
* `PaperLib.CategoryTheory.NaturalModel.UnitStructure.indUnit_star`, `star_wk_val`,
  `indUnit_wk_val`: computation and stability laws for strict-`η` unit elimination.
* `PaperLib.CategoryTheory.NaturalModel.BoolFormation.sec_btrue_liftBoolCtx`,
  `sec_bfalse_liftBoolCtx`, `CoprodFormation.inlSub_liftCoprodCtx`, `inrSub_liftCoprodCtx`,
  `NatFormation.sec_zero_liftNatCtx`, `stepSuccSub_liftNatCtx`: context-lifting naturality for base
  inductive eliminators.

## Implementation notes

* `PiStructure` gives a natural-bijection presentation of `Π`-types with strict `β` and `η`
  (known to be equivalent to—though not formally compared here with—Dybjer 1996 §2.2's operator
  rules, Hofmann 1997 Def. 3.17's `Π`-types in the strict sense, and Awodey 2018 §2.1's
  polynomial-functor pullback square).
* `SigmaStructure` gives a natural-bijection presentation of `Σ`-types with strict `β` and
  surjective pairing `η` (known to be equivalent to—though not formally compared here with—Hofmann
  1997 Def. 3.18 & Exercise E3.22's `Σ`-types in the strict sense and Awodey 2018 §2.2's pullback
  square).
* Eliminators (`indId`, `indEmpty`, `indUnit`, `indBool`, `indCoprod`, `indNat`) take their
  scrutinee and produce their result in context `Γ` (while the branch hypotheses of `indCoprod` and
  `indNat` live in the extended contexts `M.ext Γ A`, `M.ext Γ B`, and `stepCtx P`); computation
  rules for `+` and `succ` are stated on `.val` (equivalent to typed equations via `Tm.ext`).

## References

* P. Martin-Löf, *An intuitionistic theory of types: predicative part*, in *Logic Colloquium '73*,
  Studies in Logic and the Foundations of Mathematics **80**, North-Holland, Amsterdam, 1975,
  pp. 73–118, doi:10.1016/S0049-237X(08)71945-1 (intensional identity types).
* P. Martin-Löf, *Intuitionistic Type Theory*, Notes by Giovanni Sambin, Bibliopolis, Naples,
  1984, ISBN 88-7088-105-9 (base inductive types `𝟎`, `𝟏`, `𝟐`, `+`, `ℕ`).
* C. Paulin-Mohring, *Inductive definitions in the system Coq: rules and properties*, in *Typed
  Lambda Calculi and Applications (TLCA)*, Lecture Notes in Computer Science **664**, Springer,
  Berlin, 1993, pp. 328–345, doi:10.1007/BFb0037116.
* T. Streicher, *Investigations into Intensional Type Theory*, Habilitationsschrift, LMU München,
  1993 (§1.3 & Addendum, per HoTT Book Ch. 1 Notes).
* P. Dybjer, *Internal type theory*, in *Types for Proofs and Programs*, Lecture Notes in Computer
  Science **1158**, Springer, Berlin, 1996, §2.2, pp. 120–134, doi:10.1007/3-540-61780-9_66.
* M. Hofmann, *Syntax and semantics of dependent types*, in *Semantics and Logics of Computation*,
  Publications of the Newton Institute **14**, Cambridge University Press, 1997, Defs. 3.17 & 3.18
  and Exercises E3.22 & E3.24–E3.26, pp. 79–130, doi:10.1017/CBO9780511526619.004.
* The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of Mathematics*,
  Institute for Advanced Study, Princeton, NJ, 2013, §§1.5–1.9, §1.12.1 & Ch. 1 Notes,
  arXiv:1308.0729.
* S. Awodey, *Natural models of homotopy type theory*, Math. Structures Comput. Sci. **28**
  (2018), 241–286, §§2.1–2.2, doi:10.1017/s0960129516000268, arXiv:1406.3219v4.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe w v u

namespace NaturalModel

section Connectives

variable {C : Type u} [Category.{v} C] (M : NaturalModel.{w, v, u} C)

/-- Natural-bijection presentation of dependent products (`Π`-types) with strict `β` and `η` on a
natural model `M` (known to be equivalent to—though not formally compared here with—Dybjer 1996
§2.2's operator rules, Hofmann 1997 Def. 3.17's `Π`-types in the strict sense, and Awodey 2018
§2.1's polynomial-functor pullback square). -/
structure PiStructure where
  /-- Type formation `Π A B` in context `Γ`. -/
  pi {Γ : C} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) : M.Ty Γ
  /-- Substitution stability of `pi`. -/
  pi_wk {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) :
    M.wkTy σ (pi A B) = pi (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B)
  /-- Currying equivalence `M.Tm Γ (pi A B) ≃ M.Tm (M.ext Γ A) B`. -/
  equiv {Γ : C} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) :
    M.Tm Γ (pi A B) ≃ M.Tm (M.ext Γ A) B
  /-- Naturality of uncurrying (`equiv`) under context substitution `σ : Δ ⟶ Γ`. -/
  app_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A))
      (f : M.Tm Γ (pi A B)) :
    uliftYoneda.{w}.map (M.liftSub σ A) ≫ (equiv A B f).val =
      (equiv (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B) ((f.wk σ).cast (pi_wk σ A B))).val

namespace PiStructure

variable {M} (π : M.PiStructure)

/-- Uncurried application of `f : M.Tm Γ (π.pi A B)` in the extended context `M.ext Γ A`. -/
@[expose] def app {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (f : M.Tm Γ (π.pi A B)) : M.Tm (M.ext Γ A) B :=
  π.equiv A B f

/-- Lambda abstraction of `b : M.Tm (M.ext Γ A) B`. -/
@[expose] def lam {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (b : M.Tm (M.ext Γ A) B) : M.Tm Γ (π.pi A B) :=
  (π.equiv A B).symm b

/-- Strict `β`-rule for uncurried application: `app (lam b) = b`. -/
@[simp, grind =]
lemma app_lam {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (b : M.Tm (M.ext Γ A) B) :
    π.app (π.lam b) = b :=
  (π.equiv A B).apply_symm_apply b

/-- Strict `η`-rule for dependent products: `lam (app f) = f`. -/
@[simp, grind =]
lemma lam_app {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f : M.Tm Γ (π.pi A B)) :
    π.lam (π.app f) = f :=
  (π.equiv A B).symm_apply_apply f

/-- Pointwise evaluation `f(a) : M.Tm Γ (B[sec a])` at a term `a : M.Tm Γ A`. -/
@[expose] def eval {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (f : M.Tm Γ (π.pi A B)) (a : M.Tm Γ A) : M.Tm Γ (M.wkTy (M.sec a) B) :=
  (π.app f).wk (M.sec a)

/-- Pointwise `β`-rule: evaluating `lam b` at `a` substitutes `sec a` into `b`. -/
@[simp, grind =]
lemma eval_lam {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (b : M.Tm (M.ext Γ A) B) (a : M.Tm Γ A) :
    π.eval (π.lam b) a = b.wk (M.sec a) := by
  simp [eval]

/-- Substitution stability of lambda abstraction on `.val`. -/
lemma lam_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (b : M.Tm (M.ext Γ A) B) :
    uliftYoneda.{w}.map σ ≫ (π.lam b).val = (π.lam (b.wk (M.liftSub σ A))).val := by
  have h1 : π.equiv (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B)
      (((π.lam b).wk σ).cast (π.pi_wk σ A B)) = b.wk (M.liftSub σ A) := by
    ext1
    rw [← π.app_wk_val σ A B (π.lam b)]
    change uliftYoneda.{w}.map (M.liftSub σ A) ≫ (π.app (π.lam b)).val = _
    rw [π.app_lam]
    rfl
  have h2 := congrArg (π.equiv (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B)).symm h1
  rw [(π.equiv _ _).symm_apply_apply] at h2
  exact congrArg Tm.val h2

/-- Substitution stability of pointwise evaluation on `.val`. -/
lemma eval_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (f : M.Tm Γ (π.pi A B)) (a : M.Tm Γ A) :
    uliftYoneda.{w}.map σ ≫ (π.eval f a).val =
      (π.eval ((f.wk σ).cast (π.pi_wk σ A B)) (a.wk σ)).val := by
  change uliftYoneda.{w}.map σ ≫ uliftYoneda.{w}.map (M.sec a) ≫ (π.app f).val =
    uliftYoneda.{w}.map (M.sec (a.wk σ)) ≫ (π.app _).val
  rw [← Category.assoc, ← Functor.map_comp, ← M.sec_liftSub σ a, Functor.map_comp, Category.assoc]
  exact congrArg (uliftYoneda.{w}.map (M.sec (a.wk σ)) ≫ ·) (π.app_wk_val σ A B f)

/-- Congruence of pointwise evaluation on `.val` across equal codomains and function values. -/
lemma eval_val_congr {Γ : C} {A : M.Ty Γ} {B₁ B₂ : M.Ty (M.ext Γ A)}
    (hB : B₁ = B₂) {f₁ : M.Tm Γ (π.pi A B₁)} {f₂ : M.Tm Γ (π.pi A B₂)}
    (hf : f₁.val = f₂.val) (a : M.Tm Γ A) :
    (π.eval f₁ a).val = (π.eval f₂ a).val := by
  subst hB
  cases Tm.ext hf
  rfl

/-- Non-dependent function space `A → B` in context `Γ`. -/
abbrev arr {Γ : C} (A B : M.Ty Γ) : M.Ty Γ :=
  π.pi A (M.wkTy (M.proj Γ A) B)

/-- Substitution stability of non-dependent function types `arr`. -/
lemma arr_wk {Δ Γ : C} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    M.wkTy σ (π.arr A B) = π.arr (M.wkTy σ A) (M.wkTy σ B) := by
  dsimp [arr]
  rw [π.pi_wk, M.wkTy_liftSub_proj]

/-- Application `f $ a : M.Tm Γ B` of a non-dependent function `f : M.Tm Γ (π.arr A B)`. -/
@[expose] def appArr {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) (a : M.Tm Γ A) :
    M.Tm Γ B :=
  (π.eval f a).cast (M.wkTy_sec_proj a B)

/-- Congruence of non-dependent application on `.val`. -/
lemma appArr_val_congr {Γ : C} {A₁ A₂ B₁ B₂ : M.Ty Γ}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f₁ : M.Tm Γ (π.arr A₁ B₁)} {f₂ : M.Tm Γ (π.arr A₂ B₂)} (hf : f₁.val = f₂.val)
    {a₁ : M.Tm Γ A₁} {a₂ : M.Tm Γ A₂} (ha : a₁.val = a₂.val) :
    (π.appArr f₁ a₁).val = (π.appArr f₂ a₂).val := by
  subst hA
  subst hB
  cases Tm.ext hf
  cases Tm.ext ha
  rfl

/-- Substitution stability of non-dependent application on `.val`. -/
lemma appArr_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) {A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr A B)) (a : M.Tm Γ A) :
    uliftYoneda.{w}.map σ ≫ (π.appArr f a).val =
      (π.appArr ((f.wk σ).cast (π.arr_wk σ A B)) (a.wk σ)).val :=
  (π.eval_wk_val σ f a).trans (π.eval_val_congr (M.wkTy_liftSub_proj σ A B) rfl (a.wk σ))

/-- Lambda constructor for a non-dependent function `A → B`. -/
@[expose] def lamArr {Γ : C} (A : M.Ty Γ) {B : M.Ty Γ}
    (b : M.Tm (M.ext Γ A) (M.wkTy (M.proj Γ A) B)) : M.Tm Γ (π.arr A B) :=
  π.lam b

/-- Uncurrying `lamArr A b` recovers `b`. -/
@[simp, grind =]
lemma app_lamArr {Γ : C} {A B : M.Ty Γ}
    (b : M.Tm (M.ext Γ A) (M.wkTy (M.proj Γ A) B)) :
    π.app (π.lamArr A b) = b :=
  π.app_lam b

/-- Non-dependent `β`-rule: applying `lamArr A b` to `a` substitutes `sec a` into `b`. -/
@[simp, grind =]
lemma appArr_lamArr {Γ : C} {A B : M.Ty Γ}
    (b : M.Tm (M.ext Γ A) (M.wkTy (M.proj Γ A) B)) (a : M.Tm Γ A) :
    π.appArr (π.lamArr A b) a = (b.wk (M.sec a)).cast (M.wkTy_sec_proj a B) := by
  ext1
  dsimp [appArr, lamArr, eval]
  rw [π.app_lam]

/-- Semantic identity function `id_A : A → A`. -/
@[expose] def idFunc {Γ : C} (A : M.Ty Γ) : M.Tm Γ (π.arr A A) :=
  π.lamArr A (M.var Γ A)

/-- Applying `idFunc A` to `a` returns `a`. -/
@[simp, grind =]
lemma appArr_idFunc {Γ : C} {A : M.Ty Γ} (a : M.Tm Γ A) :
    π.appArr (π.idFunc A) a = a := by
  ext1
  rw [idFunc, appArr_lamArr, Tm.cast_val, Tm.wk_val, M.sec_var_val]

/-- Semantic composite `g ∘ f : A → D` of `f : A → B` and `g : B → D`. -/
def compFunc {Γ : C} {A B D : M.Ty Γ}
    (g : M.Tm Γ (π.arr B D)) (f : M.Tm Γ (π.arr A B)) : M.Tm Γ (π.arr A D) :=
  π.lamArr A <|
    π.appArr ((g.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) B D))
      (π.appArr ((f.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A B)) (M.var Γ A))

/-- Uncurrying `compFunc g f` applies the weakened `g` to the weakened `f` on `var Γ A`. -/
lemma app_compFunc {Γ : C} {A B D : M.Ty Γ}
    (g : M.Tm Γ (π.arr B D)) (f : M.Tm Γ (π.arr A B)) :
    π.app (π.compFunc g f) =
      π.appArr ((g.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) B D))
        (π.appArr ((f.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A B)) (M.var Γ A)) :=
  π.app_lam _

/-- Pointwise evaluation of `compFunc g f` at `a` equals `g (f a)`. -/
@[simp, grind =]
lemma appArr_compFunc {Γ : C} {A B D : M.Ty Γ}
    (g : M.Tm Γ (π.arr B D)) (f : M.Tm Γ (π.arr A B)) (a : M.Tm Γ A) :
    π.appArr (π.compFunc g f) a = π.appArr g (π.appArr f a) := by
  ext1
  rw [compFunc, appArr_lamArr, Tm.cast_val, Tm.wk_val, π.appArr_wk_val]
  refine π.appArr_val_congr (M.wkTy_sec_proj a B) (M.wkTy_sec_proj a D) ?_ ?_
  · change uliftYoneda.{w}.map (M.sec a) ≫ uliftYoneda.{w}.map (M.proj Γ A) ≫ g.val = g.val
    rw [← Category.assoc, ← Functor.map_comp, M.sec_proj,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [Tm.wk_val, π.appArr_wk_val]
    refine π.appArr_val_congr (M.wkTy_sec_proj a A) (M.wkTy_sec_proj a B) ?_ (M.sec_var_val a)
    change uliftYoneda.{w}.map (M.sec a) ≫ uliftYoneda.{w}.map (M.proj Γ A) ≫ f.val = f.val
    rw [← Category.assoc, ← Functor.map_comp, M.sec_proj,
      CategoryTheory.Functor.map_id, Category.id_comp]

/-- Semantic constant function `const_b : A → B`. -/
def constFunc {Γ : C} (A : M.Ty Γ) {B : M.Ty Γ} (b : M.Tm Γ B) :
    M.Tm Γ (π.arr A B) :=
  π.lamArr A (b.wk (M.proj Γ A))

/-- Uncurrying `constFunc A b` weakens `b` along `proj Γ A`. -/
@[simp, grind =]
lemma app_constFunc {Γ : C} (A : M.Ty Γ) {B : M.Ty Γ} (b : M.Tm Γ B) :
    π.app (π.constFunc A b) = b.wk (M.proj Γ A) := by
  exact π.app_lam _

/-- Applying `constFunc A b` to any `a` returns `b`. -/
@[simp, grind =]
lemma appArr_constFunc {Γ : C} {A B : M.Ty Γ} (b : M.Tm Γ B) (a : M.Tm Γ A) :
    π.appArr (π.constFunc A b) a = b := by
  ext1
  rw [constFunc, appArr_lamArr, Tm.cast_val, Tm.wk_val, Tm.wk_val,
    ← Category.assoc, ← Functor.map_comp, M.sec_proj,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Substitution stability of `constFunc` on `.val`. -/
lemma constFunc_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) {B : M.Ty Γ} (b : M.Tm Γ B) :
    uliftYoneda.{w}.map σ ≫ (π.constFunc A b).val =
      (π.constFunc (M.wkTy σ A) (b.wk σ)).val := by
  have hlam : ∀ {B₁ B₂ : M.Ty (M.ext Δ (M.wkTy σ A))} (_hB : B₁ = B₂)
      {t₁ : M.Tm (M.ext Δ (M.wkTy σ A)) B₁} {t₂ : M.Tm (M.ext Δ (M.wkTy σ A)) B₂},
      t₁.val = t₂.val → (π.lam t₁).val = (π.lam t₂).val := by
    rintro _ _ rfl _ _ ht
    cases Tm.ext ht
    rfl
  rw [constFunc, lamArr, π.lam_wk_val]
  refine hlam (M.wkTy_liftSub_proj σ A B) ?_
  simp only [Tm.wk_val, ← Category.assoc, ← Functor.map_comp, M.liftSub_proj]

end PiStructure

/-- Natural-bijection presentation of dependent sums (`Σ`-types) with strict `β` and surjective
pairing `η` on a natural model `M` (known to be equivalent to—though not formally compared here
with—Hofmann 1997 Def. 3.18 & Exercise E3.22's `Σ`-types in the strict sense and Awodey 2018
§2.2's pullback square). -/
structure SigmaStructure where
  /-- Type formation `Σ A B` in context `Γ`. -/
  sigma {Γ : C} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) : M.Ty Γ
  /-- Substitution stability of `sigma`. -/
  sigma_wk {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) :
    M.wkTy σ (sigma A B) = sigma (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B)
  /-- Pairing equivalence `M.Tm Γ (sigma A B) ≃ Σ a : M.Tm Γ A, M.Tm Γ (B[sec a])`. -/
  equiv {Γ : C} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) :
    M.Tm Γ (sigma A B) ≃ Σ a : M.Tm Γ A, M.Tm Γ (M.wkTy (M.sec a) B)
  /-- Naturality of the first projection under `σ : Δ ⟶ Γ`. -/
  fst_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A))
      (p : M.Tm Γ (sigma A B)) :
    uliftYoneda.{w}.map σ ≫ (equiv A B p).fst.val =
      (equiv (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B) ((p.wk σ).cast (sigma_wk σ A B))).fst.val
  /-- Naturality of the second projection under `σ : Δ ⟶ Γ`. -/
  snd_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) (B : M.Ty (M.ext Γ A))
      (p : M.Tm Γ (sigma A B)) :
    uliftYoneda.{w}.map σ ≫ (equiv A B p).snd.val =
      (equiv (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B) ((p.wk σ).cast (sigma_wk σ A B))).snd.val

namespace SigmaStructure

variable {M} (ς : M.SigmaStructure)

/-- First projection `pr₁(p) : M.Tm Γ A` of a semantic `Σ`-term. -/
@[expose] def fst {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (p : M.Tm Γ (ς.sigma A B)) : M.Tm Γ A :=
  (ς.equiv A B p).fst

/-- Second projection `pr₂(p) : M.Tm Γ (B[sec (fst p)])` of a semantic `Σ`-term. -/
@[expose] def snd {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (p : M.Tm Γ (ς.sigma A B)) : M.Tm Γ (M.wkTy (M.sec (ς.fst p)) B) :=
  (ς.equiv A B p).snd

/-- Dependent pairing `(a, b) : M.Tm Γ (ς.sigma A B)`. -/
@[expose] def pair {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (a : M.Tm Γ A) (b : M.Tm Γ (M.wkTy (M.sec a) B)) : M.Tm Γ (ς.sigma A B) :=
  (ς.equiv A B).symm ⟨a, b⟩

/-- First `β`-rule for dependent sums: `fst (pair a b) = a`. -/
@[simp, grind =]
lemma fst_pair {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (a : M.Tm Γ A) (b : M.Tm Γ (M.wkTy (M.sec a) B)) :
    ς.fst (ς.pair a b) = a :=
  congrArg Sigma.fst ((ς.equiv A B).apply_symm_apply ⟨a, b⟩)

/-- Underlying morphism form of the second `β`-rule for dependent sums. -/
@[simp, grind =]
lemma snd_pair_val {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (a : M.Tm Γ A) (b : M.Tm Γ (M.wkTy (M.sec a) B)) :
    (ς.snd (ς.pair a b)).val = b.val :=
  congrArg (fun q : Σ x : M.Tm Γ A, M.Tm Γ (M.wkTy (M.sec x) B) ↦ q.snd.val)
    ((ς.equiv A B).apply_symm_apply ⟨a, b⟩)

/-- Second `β`-rule for dependent sums: `snd (pair a b) = b` (up to `Tm.cast`). -/
@[simp, grind =]
lemma snd_pair {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (a : M.Tm Γ A) (b : M.Tm Γ (M.wkTy (M.sec a) B)) :
    (ς.snd (ς.pair a b)).cast (congrArg (fun x ↦ M.wkTy (M.sec x) B) (ς.fst_pair a b)) = b := by
  ext1
  exact ς.snd_pair_val a b

/-- Strict `η`-rule (surjective pairing) for dependent sums: `pair (fst p) (snd p) = p`. -/
@[simp, grind =]
lemma pair_fst_snd {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (p : M.Tm Γ (ς.sigma A B)) :
    ς.pair (ς.fst p) (ς.snd p) = p :=
  (ς.equiv A B).symm_apply_apply p

/-- Congruence for dependent pairing from equal components. -/
lemma pair_congr {Γ : C} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    {a₁ a₂ : M.Tm Γ A} (ha : a₁ = a₂)
    {b₁ : M.Tm Γ (M.wkTy (M.sec a₁) B)} {b₂ : M.Tm Γ (M.wkTy (M.sec a₂) B)}
    (hb : b₁.val = b₂.val) :
    ς.pair a₁ b₁ = ς.pair a₂ b₂ := by
  subst ha
  cases Tm.ext hb
  rfl

/-- Substitution stability of dependent pairing on `.val`. -/
lemma pair_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (a : M.Tm Γ A) (b : M.Tm Γ (M.wkTy (M.sec a) B)) :
    uliftYoneda.{w}.map σ ≫ (ς.pair a b).val =
      (ς.pair (a.wk σ) ((b.wk σ).cast (M.wkTy_sec_liftSub σ a B))).val := by
  let q : M.Tm Δ (ς.sigma (M.wkTy σ A) (M.wkTy (M.liftSub σ A) B)) :=
    ((ς.pair a b).wk σ).cast (ς.sigma_wk σ A B)
  have hf : ς.fst q = a.wk σ := by
    ext1
    dsimp [fst, q]
    rw [← ς.fst_wk_val σ A B (ς.pair a b)]
    change uliftYoneda.{w}.map σ ≫ (ς.fst (ς.pair a b)).val = _
    rw [ς.fst_pair]
  have hs : (ς.snd q).val = (b.wk σ).val := by
    dsimp [snd, q]
    rw [← ς.snd_wk_val σ A B (ς.pair a b)]
    change uliftYoneda.{w}.map σ ≫ (ς.snd (ς.pair a b)).val = _
    rw [ς.snd_pair_val]
  have heq : q = ς.pair (a.wk σ) ((b.wk σ).cast (M.wkTy_sec_liftSub σ a B)) := by
    rw [← ς.pair_fst_snd q]
    exact ς.pair_congr hf hs
  exact congrArg Tm.val heq

/-- Non-dependent cartesian product `A × B` in context `Γ`. -/
abbrev prod {Γ : C} (A B : M.Ty Γ) : M.Ty Γ :=
  ς.sigma A (M.wkTy (M.proj Γ A) B)

/-- Substitution stability of non-dependent cartesian products `prod`. -/
lemma prod_wk {Δ Γ : C} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    M.wkTy σ (ς.prod A B) = ς.prod (M.wkTy σ A) (M.wkTy σ B) := by
  dsimp [prod]
  rw [ς.sigma_wk, M.wkTy_liftSub_proj]

/-- First projection `A × B → A`. -/
@[expose] def fstProd {Γ : C} {A B : M.Ty Γ} (p : M.Tm Γ (ς.prod A B)) : M.Tm Γ A :=
  ς.fst p

/-- Second projection `A × B → B`. -/
@[expose] def sndProd {Γ : C} {A B : M.Ty Γ} (p : M.Tm Γ (ς.prod A B)) : M.Tm Γ B :=
  (ς.snd p).cast (M.wkTy_sec_proj (ς.fst p) B)

/-- Non-dependent pairing `(a, b) : M.Tm Γ (ς.prod A B)`. -/
@[expose] def pairProd {Γ : C} {A B : M.Ty Γ} (a : M.Tm Γ A) (b : M.Tm Γ B) :
    M.Tm Γ (ς.prod A B) :=
  ς.pair a (b.cast (M.wkTy_sec_proj a B).symm)

/-- First `β`-rule for non-dependent products. -/
@[simp, grind =]
lemma fstProd_pairProd {Γ : C} {A B : M.Ty Γ} (a : M.Tm Γ A) (b : M.Tm Γ B) :
    ς.fstProd (ς.pairProd a b) = a :=
  ς.fst_pair a _

/-- Second `β`-rule for non-dependent products. -/
@[simp, grind =]
lemma sndProd_pairProd {Γ : C} {A B : M.Ty Γ} (a : M.Tm Γ A) (b : M.Tm Γ B) :
    ς.sndProd (ς.pairProd a b) = b := by
  ext1
  exact ς.snd_pair_val a _

/-- Strict `η`-rule for non-dependent products. -/
@[simp, grind =]
lemma pairProd_eta {Γ : C} {A B : M.Ty Γ} (p : M.Tm Γ (ς.prod A B)) :
    ς.pairProd (ς.fstProd p) (ς.sndProd p) = p :=
  ς.pair_fst_snd p

end SigmaStructure

/-- Formation and reflexivity rules for intensional Martin-Löf identity types on `M`
(Martin-Löf 1975; HoTT Book 2013, §1.12.1). -/
structure IdFormation where
  /-- Identity type `a =_A b` in context `Γ`. -/
  idTy {Γ : C} (A : M.Ty Γ) (a b : M.Tm Γ A) : M.Ty Γ
  /-- Substitution stability of `idTy`. -/
  idTy_wk {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) (a b : M.Tm Γ A) :
    M.wkTy σ (idTy A a b) = idTy (M.wkTy σ A) (a.wk σ) (b.wk σ)
  /-- Reflexivity identification `refl a : M.Tm Γ (idTy A a a)`. -/
  refl {Γ : C} {A : M.Ty Γ} (a : M.Tm Γ A) : M.Tm Γ (idTy A a a)
  /-- Substitution stability of `refl`. -/
  refl_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A) :
    uliftYoneda.{w}.map σ ≫ (refl a).val = (refl (a.wk σ)).val

namespace IdFormation

variable {M} (ι₀ : M.IdFormation)

/-- Congruence of `idTy` from equal ambient types and endpoint values. -/
lemma idTy_congr {Γ : C} {A₁ A₂ : M.Ty Γ} (hA : A₁ = A₂)
    {a₁ b₁ : M.Tm Γ A₁} {a₂ b₂ : M.Tm Γ A₂}
    (ha : a₁.val = a₂.val) (hb : b₁.val = b₂.val) :
    ι₀.idTy A₁ a₁ b₁ = ι₀.idTy A₂ a₂ b₂ := by
  subst hA
  congr 1 <;> ext1 <;> assumption

/-- Based identity family `(x : A) ⊢ (a =_A x)` in context `M.ext Γ A`. -/
@[expose] def basedFam {Γ : C} {A : M.Ty Γ} (a : M.Tm Γ A) : M.Ty (M.ext Γ A) :=
  ι₀.idTy (M.wkTy (M.proj Γ A) A) (a.wk (M.proj Γ A)) (M.var Γ A)

/-- Context `(Γ, x : A, α : a =_A x)` of based paths starting at `a`. -/
abbrev basedCtx {Γ : C} {A : M.Ty Γ} (a : M.Tm Γ A) : C :=
  M.ext (M.ext Γ A) (ι₀.basedFam a)

/-- Substituting `basedFam a` along `sec x` yields `idTy A a x`. -/
lemma basedFam_sec {Γ : C} {A : M.Ty Γ} (a x : M.Tm Γ A) :
    M.wkTy (M.sec x) (ι₀.basedFam a) = ι₀.idTy A a x := by
  dsimp [basedFam]
  rw [ι₀.idTy_wk]
  refine ι₀.idTy_congr (M.wkTy_sec_proj x A) ?_ (M.sec_var_val x)
  change uliftYoneda.{w}.map (M.sec x) ≫ uliftYoneda.{w}.map (M.proj Γ A) ≫ a.val = a.val
  rw [← Category.assoc, ← Functor.map_comp, M.sec_proj,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Substitution `⟨sec x, p⟩ : Γ ⟶ ι₀.basedCtx a` pairing `x : A` and `p : a =_A x`. -/
def basedSub {Γ : C} {A : M.Ty Γ} (a x : M.Tm Γ A) (p : M.Tm Γ (ι₀.idTy A a x)) :
    Γ ⟶ ι₀.basedCtx a :=
  M.cons (M.sec x) (p.cast (ι₀.basedFam_sec a x).symm)

/-- Composing `basedSub a x p` with the outer projection yields `sec x`. -/
@[reassoc (attr := simp), grind =]
lemma basedSub_proj {Γ : C} {A : M.Ty Γ} (a x : M.Tm Γ A) (p : M.Tm Γ (ι₀.idTy A a x)) :
    ι₀.basedSub a x p ≫ M.proj _ _ = M.sec x :=
  M.proj_cons _ _

/-- Action of `basedSub a x p` on the generic path variable's underlying morphism. -/
@[simp, grind =]
lemma basedSub_var_val {Γ : C} {A : M.Ty Γ} (a x : M.Tm Γ A) (p : M.Tm Γ (ι₀.idTy A a x)) :
    uliftYoneda.{w}.map (ι₀.basedSub a x p) ≫ (M.var _ _).val = p.val := by
  rw [basedSub, M.var_cons_val, Tm.cast_val]

/-- Substitution stability of the based identity family `basedFam`. -/
lemma basedFam_liftSub {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A) :
    M.wkTy (M.liftSub σ A) (ι₀.basedFam a) = ι₀.basedFam (a.wk σ) := by
  dsimp [basedFam]
  rw [ι₀.idTy_wk]
  refine ι₀.idTy_congr (M.wkTy_liftSub_proj σ A A) ?_ (M.liftSub_var_val σ A)
  change uliftYoneda.{w}.map (M.liftSub σ A) ≫ uliftYoneda.{w}.map (M.proj Γ A) ≫ a.val =
    uliftYoneda.{w}.map (M.proj Δ (M.wkTy σ A)) ≫ uliftYoneda.{w}.map σ ≫ a.val
  rw [← Category.assoc, ← Functor.map_comp, M.liftSub_proj, Functor.map_comp, Category.assoc]

/-- Lifted substitution `ι₀.basedCtx (a.wk σ) ⟶ ι₀.basedCtx a` across `σ : Δ ⟶ Γ`. -/
@[expose] def liftBasedCtx {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A) :
    ι₀.basedCtx (a.wk σ) ⟶ ι₀.basedCtx a :=
  M.liftSubEq (M.liftSub σ A) (ι₀.basedFam_liftSub σ a)

/-- Commutation of `liftBasedCtx` with the outer projection. -/
@[reassoc (attr := simp), grind =]
lemma liftBasedCtx_proj {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A) :
    ι₀.liftBasedCtx σ a ≫ M.proj _ _ = M.proj _ _ ≫ M.liftSub σ A :=
  M.liftSubEq_proj _ _

/-- Action of `liftBasedCtx` on the generic path variable's `.val`. -/
@[simp, grind =]
lemma liftBasedCtx_var_val {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A) :
    uliftYoneda.{w}.map (ι₀.liftBasedCtx σ a) ≫ (M.var _ _).val = (M.var _ _).val :=
  M.liftSubEq_var_val _ _

/-- Naturality of `basedSub` under `liftBasedCtx`. -/
lemma basedSub_liftBasedCtx {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ}
    (a x : M.Tm Γ A) (p : M.Tm Γ (ι₀.idTy A a x)) :
    ι₀.basedSub (a.wk σ) (x.wk σ) ((p.wk σ).cast (ι₀.idTy_wk σ A a x)) ≫
      ι₀.liftBasedCtx σ a = σ ≫ ι₀.basedSub a x p := by
  refine M.ext_hom ?_ ?_
  · simp [basedSub, liftBasedCtx, Category.assoc]
  · simp [basedSub, liftBasedCtx, Functor.map_comp, Category.assoc]

/-- Naturality of the reflexivity section `basedSub a a (refl a)` under `liftBasedCtx`. -/
lemma refl_basedSub_liftBasedCtx {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A) :
    ι₀.basedSub (a.wk σ) (a.wk σ) (ι₀.refl (a.wk σ)) ≫ ι₀.liftBasedCtx σ a =
      σ ≫ ι₀.basedSub a a (ι₀.refl a) := by
  refine M.ext_hom ?_ ?_
  · simp [basedSub, liftBasedCtx, Category.assoc]
  · simp [basedSub, liftBasedCtx, Functor.map_comp, Category.assoc, ι₀.refl_wk_val]

end IdFormation

/-- Intensional Martin-Löf identity type structure on `M` (Martin-Löf 1975) with
Paulin-Mohring (1993) based path induction (`indId`) satisfying strict computation at `refl a`.

Cf. HoTT Book (2013, §1.12.1 & Ch. 1 Notes, citing Streicher 1993, §1.3 & Addendum per Ch. 1 Notes,
for the relation to Martin-Löf's two-sided `J`-eliminator); this module formalizes the based
eliminator `indId` directly. -/
structure IdStructure extends M.IdFormation where
  /-- Based path induction: given `a : M.Tm Γ A`, a motive `P` on `basedCtx a`, and a base term
  `d` at `(a, refl a)`, produces a section at `(x, p)`. -/
  indId {Γ : C} {A : M.Ty Γ} (a : M.Tm Γ A)
      (P : M.Ty (toIdFormation.basedCtx a))
      (d : M.Tm Γ (M.wkTy (toIdFormation.basedSub a a (refl a)) P))
      (x : M.Tm Γ A) (p : M.Tm Γ (idTy A a x)) :
    M.Tm Γ (M.wkTy (toIdFormation.basedSub a x p) P)
  /-- Strict computation rule `indId a P d a (refl a) = d`. -/
  indId_refl {Γ : C} {A : M.Ty Γ} (a : M.Tm Γ A)
      (P : M.Ty (toIdFormation.basedCtx a))
      (d : M.Tm Γ (M.wkTy (toIdFormation.basedSub a a (refl a)) P)) :
    indId a P d a (refl a) = d
  /-- Substitution naturality of `indId` under `σ : Δ ⟶ Γ`. -/
  indId_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A)
      (P : M.Ty (toIdFormation.basedCtx a))
      (d : M.Tm Γ (M.wkTy (toIdFormation.basedSub a a (refl a)) P))
      (x : M.Tm Γ A) (p : M.Tm Γ (idTy A a x)) :
    uliftYoneda.{w}.map σ ≫ (indId a P d x p).val =
      (indId (a.wk σ) (M.wkTy (toIdFormation.liftBasedCtx σ a) P)
        ((d.wk σ).cast
          (M.wkTy_eq_of_comp_eq (toIdFormation.refl_basedSub_liftBasedCtx σ a).symm P))
        (x.wk σ) ((p.wk σ).cast (idTy_wk σ A a x))).val

attribute [simp, grind =] IdStructure.indId_refl

/-- Empty type (`𝟎`) structure on `M` with dependent ex falso elimination
(Martin-Löf 1984; HoTT Book 2013, §1.7). -/
structure EmptyStructure where
  /-- Semantic empty type `𝟎` in context `Γ`. -/
  emptyTy (Γ : C) : M.Ty Γ
  /-- Substitution stability of `emptyTy`. -/
  emptyTy_wk {Δ Γ : C} (σ : Δ ⟶ Γ) : M.wkTy σ (emptyTy Γ) = emptyTy Δ
  /-- Dependent eliminator out of `emptyTy`. -/
  indEmpty {Γ : C} (P : M.Ty (M.ext Γ (emptyTy Γ))) (e : M.Tm Γ (emptyTy Γ)) :
    M.Tm Γ (M.wkTy (M.sec e) P)
  /-- Substitution naturality of `indEmpty`. -/
  indEmpty_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) (P : M.Ty (M.ext Γ (emptyTy Γ)))
      (e : M.Tm Γ (emptyTy Γ)) :
    uliftYoneda.{w}.map σ ≫ (indEmpty P e).val =
      (indEmpty (M.wkTy (M.liftSubEq σ (emptyTy_wk σ)) P)
        ((e.wk σ).cast (emptyTy_wk σ))).val

/-- Unit type (`𝟏`) structure on `M` with unique term `star` (strict judgmental `η`;
Martin-Löf 1984; HoTT Book 2013, §1.5). -/
structure UnitStructure where
  /-- Semantic unit type `𝟏` in context `Γ`. -/
  unitTy (Γ : C) : M.Ty Γ
  /-- Substitution stability of `unitTy`. -/
  unitTy_wk {Δ Γ : C} (σ : Δ ⟶ Γ) : M.wkTy σ (unitTy Γ) = unitTy Δ
  /-- Canonical term `star : M.Tm Γ (unitTy Γ)`. -/
  star (Γ : C) : M.Tm Γ (unitTy Γ)
  /-- Strict judgmental uniqueness (`η`) of terms of `unitTy Γ`. -/
  subsingleton_tm (Γ : C) : Subsingleton (M.Tm Γ (unitTy Γ))

namespace UnitStructure

variable {M} (υ : M.UnitStructure)

/-- Dependent eliminator for `unitTy Γ`, derived directly from strict `η`-uniqueness. -/
def indUnit {Γ : C} (P : M.Ty (M.ext Γ (υ.unitTy Γ)))
    (u : M.Tm Γ (M.wkTy (M.sec (υ.star Γ)) P)) (t : M.Tm Γ (υ.unitTy Γ)) :
    M.Tm Γ (M.wkTy (M.sec t) P) :=
  u.cast (by rw [(υ.subsingleton_tm Γ).elim t (υ.star Γ)])

/-- Computation rule for `indUnit` at `star`. -/
@[simp, grind =]
lemma indUnit_star {Γ : C} (P : M.Ty (M.ext Γ (υ.unitTy Γ)))
    (u : M.Tm Γ (M.wkTy (M.sec (υ.star Γ)) P)) :
    υ.indUnit P u (υ.star Γ) = u := by
  dsimp [indUnit]

/-- Substitution stability of `star` on `.val`. -/
lemma star_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) :
    uliftYoneda.{w}.map σ ≫ (υ.star Γ).val = (υ.star Δ).val :=
  congrArg Tm.val ((υ.subsingleton_tm Δ).elim (((υ.star Γ).wk σ).cast (υ.unitTy_wk σ)) (υ.star Δ))

/-- Substitution naturality of `indUnit` on `.val`. -/
lemma indUnit_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) (P : M.Ty (M.ext Γ (υ.unitTy Γ)))
    (u : M.Tm Γ (M.wkTy (M.sec (υ.star Γ)) P)) (t : M.Tm Γ (υ.unitTy Γ)) :
    uliftYoneda.{w}.map σ ≫ (υ.indUnit P u t).val =
      (υ.indUnit (M.wkTy (M.liftSubEq σ (υ.unitTy_wk σ)) P)
        ((u.wk σ).cast (M.wkTy_eq_of_comp_eq
          (M.sec_liftSubEq σ (υ.unitTy_wk σ) (υ.star Γ) (υ.star Δ) (υ.star_wk_val σ)).symm P))
        ((t.wk σ).cast (υ.unitTy_wk σ))).val := by
  dsimp [indUnit]

end UnitStructure

/-- Formation and constants for the boolean type (`𝟐`) on `M`
(Martin-Löf 1984; HoTT Book 2013, §1.8). -/
structure BoolFormation where
  /-- Semantic boolean type `𝟐` in context `Γ`. -/
  boolTy (Γ : C) : M.Ty Γ
  /-- Substitution stability of `boolTy`. -/
  boolTy_wk {Δ Γ : C} (σ : Δ ⟶ Γ) : M.wkTy σ (boolTy Γ) = boolTy Δ
  /-- Boolean constant `1_𝟐`. -/
  btrue (Γ : C) : M.Tm Γ (boolTy Γ)
  /-- Boolean constant `0_𝟐`. -/
  bfalse (Γ : C) : M.Tm Γ (boolTy Γ)
  /-- Substitution stability of `btrue`. -/
  btrue_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) : uliftYoneda.{w}.map σ ≫ (btrue Γ).val = (btrue Δ).val
  /-- Substitution stability of `bfalse`. -/
  bfalse_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) : uliftYoneda.{w}.map σ ≫ (bfalse Γ).val = (bfalse Δ).val

namespace BoolFormation

variable {M} (β₀ : M.BoolFormation)

/-- Lifted context morphism `M.ext Δ (boolTy Δ) ⟶ M.ext Γ (boolTy Γ)`. -/
@[expose] def liftBoolCtx {Δ Γ : C} (σ : Δ ⟶ Γ) :
    M.ext Δ (β₀.boolTy Δ) ⟶ M.ext Γ (β₀.boolTy Γ) :=
  M.liftSubEq σ (β₀.boolTy_wk σ)

/-- Commutation of `liftBoolCtx` with weakening projections. -/
@[reassoc (attr := simp), grind =]
lemma liftBoolCtx_proj {Δ Γ : C} (σ : Δ ⟶ Γ) :
    β₀.liftBoolCtx σ ≫ M.proj _ _ = M.proj _ _ ≫ σ :=
  M.liftSubEq_proj _ _

/-- Action of `liftBoolCtx` on the generic boolean variable's `.val`. -/
@[simp, grind =]
lemma liftBoolCtx_var_val {Δ Γ : C} (σ : Δ ⟶ Γ) :
    uliftYoneda.{w}.map (β₀.liftBoolCtx σ) ≫ (M.var _ _).val = (M.var _ _).val :=
  M.liftSubEq_var_val _ _

/-- Naturality of the `btrue` section under `liftBoolCtx`. -/
lemma sec_btrue_liftBoolCtx {Δ Γ : C} (σ : Δ ⟶ Γ) :
    M.sec (β₀.btrue Δ) ≫ β₀.liftBoolCtx σ = σ ≫ M.sec (β₀.btrue Γ) :=
  M.sec_liftSubEq σ (β₀.boolTy_wk σ) (β₀.btrue Γ) (β₀.btrue Δ) (β₀.btrue_wk_val σ)

/-- Naturality of the `bfalse` section under `liftBoolCtx`. -/
lemma sec_bfalse_liftBoolCtx {Δ Γ : C} (σ : Δ ⟶ Γ) :
    M.sec (β₀.bfalse Δ) ≫ β₀.liftBoolCtx σ = σ ≫ M.sec (β₀.bfalse Γ) :=
  M.sec_liftSubEq σ (β₀.boolTy_wk σ) (β₀.bfalse Γ) (β₀.bfalse Δ) (β₀.bfalse_wk_val σ)

end BoolFormation

/-- Boolean type (`𝟐`) structure on `M` with dependent case elimination. -/
structure BoolStructure extends M.BoolFormation where
  /-- Dependent boolean eliminator. -/
  indBool {Γ : C} (P : M.Ty (M.ext Γ (boolTy Γ)))
      (pt : M.Tm Γ (M.wkTy (M.sec (btrue Γ)) P))
      (pf : M.Tm Γ (M.wkTy (M.sec (bfalse Γ)) P))
      (b : M.Tm Γ (boolTy Γ)) :
    M.Tm Γ (M.wkTy (M.sec b) P)
  /-- Computation rule at `btrue`. -/
  indBool_btrue {Γ : C} (P : M.Ty (M.ext Γ (boolTy Γ)))
      (pt : M.Tm Γ (M.wkTy (M.sec (btrue Γ)) P))
      (pf : M.Tm Γ (M.wkTy (M.sec (bfalse Γ)) P)) :
    indBool P pt pf (btrue Γ) = pt
  /-- Computation rule at `bfalse`. -/
  indBool_bfalse {Γ : C} (P : M.Ty (M.ext Γ (boolTy Γ)))
      (pt : M.Tm Γ (M.wkTy (M.sec (btrue Γ)) P))
      (pf : M.Tm Γ (M.wkTy (M.sec (bfalse Γ)) P)) :
    indBool P pt pf (bfalse Γ) = pf
  /-- Substitution naturality of `indBool`. -/
  indBool_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) (P : M.Ty (M.ext Γ (boolTy Γ)))
      (pt : M.Tm Γ (M.wkTy (M.sec (btrue Γ)) P))
      (pf : M.Tm Γ (M.wkTy (M.sec (bfalse Γ)) P))
      (b : M.Tm Γ (boolTy Γ)) :
    uliftYoneda.{w}.map σ ≫ (indBool P pt pf b).val =
      (indBool (M.wkTy (toBoolFormation.liftBoolCtx σ) P)
        ((pt.wk σ).cast
          (M.wkTy_eq_of_comp_eq (toBoolFormation.sec_btrue_liftBoolCtx σ).symm P))
        ((pf.wk σ).cast
          (M.wkTy_eq_of_comp_eq (toBoolFormation.sec_bfalse_liftBoolCtx σ).symm P))
        ((b.wk σ).cast (boolTy_wk σ))).val

attribute [simp, grind =] BoolStructure.indBool_btrue BoolStructure.indBool_bfalse

/-- Formation and constructors for binary coproducts (`A + B`) on `M`
(Martin-Löf 1984; HoTT Book 2013, §1.7). -/
structure CoprodFormation where
  /-- Coproduct type `A + B` in context `Γ`. -/
  coprod {Γ : C} (A B : M.Ty Γ) : M.Ty Γ
  /-- Substitution stability of `coprod`. -/
  coprod_wk {Δ Γ : C} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    M.wkTy σ (coprod A B) = coprod (M.wkTy σ A) (M.wkTy σ B)
  /-- Left injection `inl : A → A + B`. -/
  inl {Γ : C} {A : M.Ty Γ} (B : M.Ty Γ) (a : M.Tm Γ A) : M.Tm Γ (coprod A B)
  /-- Right injection `inr : B → A + B`. -/
  inr {Γ : C} (A : M.Ty Γ) {B : M.Ty Γ} (b : M.Tm Γ B) : M.Tm Γ (coprod A B)
  /-- Substitution stability of `inl`. -/
  inl_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (B : M.Ty Γ) (a : M.Tm Γ A) :
    uliftYoneda.{w}.map σ ≫ (inl B a).val = (inl (M.wkTy σ B) (a.wk σ)).val
  /-- Substitution stability of `inr`. -/
  inr_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) {B : M.Ty Γ} (b : M.Tm Γ B) :
    uliftYoneda.{w}.map σ ≫ (inr A b).val = (inr (M.wkTy σ A) (b.wk σ)).val

namespace CoprodFormation

variable {M} (κ₀ : M.CoprodFormation)

/-- Context morphism `M.ext Γ A ⟶ M.ext Γ (coprod A B)` along `inl`. -/
@[expose] def inlSub {Γ : C} (A B : M.Ty Γ) : M.ext Γ A ⟶ M.ext Γ (κ₀.coprod A B) :=
  M.cons (M.proj Γ A)
    ((κ₀.inl (M.wkTy (M.proj Γ A) B) (M.var Γ A)).cast (κ₀.coprod_wk _ _ _).symm)

/-- Context morphism `M.ext Γ B ⟶ M.ext Γ (coprod A B)` along `inr`. -/
@[expose] def inrSub {Γ : C} (A B : M.Ty Γ) : M.ext Γ B ⟶ M.ext Γ (κ₀.coprod A B) :=
  M.cons (M.proj Γ B)
    ((κ₀.inr (M.wkTy (M.proj Γ B) A) (M.var Γ B)).cast (κ₀.coprod_wk _ _ _).symm)

/-- Lifted context morphism `M.ext Δ (coprod (A[σ]) (B[σ])) ⟶ M.ext Γ (coprod A B)`. -/
@[expose] def liftCoprodCtx {Δ Γ : C} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    M.ext Δ (κ₀.coprod (M.wkTy σ A) (M.wkTy σ B)) ⟶ M.ext Γ (κ₀.coprod A B) :=
  M.liftSubEq σ (κ₀.coprod_wk σ A B)

/-- Congruence of `inl` on `.val`. -/
lemma inl_val_congr {Γ : C} {A₁ A₂ B₁ B₂ : M.Ty Γ}
    (hA : A₁ = A₂) (hB : B₁ = B₂) {a₁ : M.Tm Γ A₁} {a₂ : M.Tm Γ A₂} (ha : a₁.val = a₂.val) :
    (κ₀.inl B₁ a₁).val = (κ₀.inl B₂ a₂).val := by
  subst hA
  subst hB
  cases Tm.ext ha
  rfl

/-- Congruence of `inr` on `.val`. -/
lemma inr_val_congr {Γ : C} {A₁ A₂ B₁ B₂ : M.Ty Γ}
    (hA : A₁ = A₂) (hB : B₁ = B₂) {b₁ : M.Tm Γ B₁} {b₂ : M.Tm Γ B₂} (hb : b₁.val = b₂.val) :
    (κ₀.inr A₁ b₁).val = (κ₀.inr A₂ b₂).val := by
  subst hA
  subst hB
  cases Tm.ext hb
  rfl

/-- Naturality of `inlSub` under `liftCoprodCtx`. -/
lemma inlSub_liftCoprodCtx {Δ Γ : C} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    κ₀.inlSub (M.wkTy σ A) (M.wkTy σ B) ≫ κ₀.liftCoprodCtx σ A B =
      M.liftSub σ A ≫ κ₀.inlSub A B := by
  refine M.ext_hom ?_ ?_
  · simp [inlSub, liftCoprodCtx, Category.assoc]
  · dsimp [inlSub, liftCoprodCtx]
    rw [Functor.map_comp, Category.assoc, M.liftSubEq_var_val, M.var_cons_val, Tm.cast_val,
      Functor.map_comp, Category.assoc, M.var_cons_val, Tm.cast_val]
    refine Eq.trans ?_ (κ₀.inl_wk_val (M.liftSub σ A) (M.wkTy (M.proj Γ A) B) (M.var Γ A)).symm
    exact κ₀.inl_val_congr (M.wkTy_liftSub_proj σ A A).symm (M.wkTy_liftSub_proj σ A B).symm
      (M.liftSub_var_val σ A).symm

/-- Naturality of `inrSub` under `liftCoprodCtx`. -/
lemma inrSub_liftCoprodCtx {Δ Γ : C} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    κ₀.inrSub (M.wkTy σ A) (M.wkTy σ B) ≫ κ₀.liftCoprodCtx σ A B =
      M.liftSub σ B ≫ κ₀.inrSub A B := by
  refine M.ext_hom ?_ ?_
  · simp [inrSub, liftCoprodCtx, Category.assoc]
  · dsimp [inrSub, liftCoprodCtx]
    rw [Functor.map_comp, Category.assoc, M.liftSubEq_var_val, M.var_cons_val, Tm.cast_val,
      Functor.map_comp, Category.assoc, M.var_cons_val, Tm.cast_val]
    refine Eq.trans ?_ (κ₀.inr_wk_val (M.liftSub σ B) (M.wkTy (M.proj Γ B) A) (M.var Γ B)).symm
    exact κ₀.inr_val_congr (M.wkTy_liftSub_proj σ B A).symm (M.wkTy_liftSub_proj σ B B).symm
      (M.liftSub_var_val σ B).symm

end CoprodFormation

/-- Binary coproduct (`A + B`) structure on `M` with dependent case analysis. -/
structure CoprodStructure extends M.CoprodFormation where
  /-- Dependent coproduct eliminator. -/
  indCoprod {Γ : C} {A B : M.Ty Γ} (P : M.Ty (M.ext Γ (coprod A B)))
      (pl : M.Tm (M.ext Γ A) (M.wkTy (toCoprodFormation.inlSub A B) P))
      (pr : M.Tm (M.ext Γ B) (M.wkTy (toCoprodFormation.inrSub A B) P))
      (s : M.Tm Γ (coprod A B)) :
    M.Tm Γ (M.wkTy (M.sec s) P)
  /-- Computation rule on `inl B a`. -/
  indCoprod_inl_val {Γ : C} {A B : M.Ty Γ} (P : M.Ty (M.ext Γ (coprod A B)))
      (pl : M.Tm (M.ext Γ A) (M.wkTy (toCoprodFormation.inlSub A B) P))
      (pr : M.Tm (M.ext Γ B) (M.wkTy (toCoprodFormation.inrSub A B) P))
      (a : M.Tm Γ A) :
    (indCoprod P pl pr (inl B a)).val = uliftYoneda.{w}.map (M.sec a) ≫ pl.val
  /-- Computation rule on `inr A b`. -/
  indCoprod_inr_val {Γ : C} {A B : M.Ty Γ} (P : M.Ty (M.ext Γ (coprod A B)))
      (pl : M.Tm (M.ext Γ A) (M.wkTy (toCoprodFormation.inlSub A B) P))
      (pr : M.Tm (M.ext Γ B) (M.wkTy (toCoprodFormation.inrSub A B) P))
      (b : M.Tm Γ B) :
    (indCoprod P pl pr (inr A b)).val = uliftYoneda.{w}.map (M.sec b) ≫ pr.val
  /-- Substitution naturality of `indCoprod`. -/
  indCoprod_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) {A B : M.Ty Γ}
      (P : M.Ty (M.ext Γ (coprod A B)))
      (pl : M.Tm (M.ext Γ A) (M.wkTy (toCoprodFormation.inlSub A B) P))
      (pr : M.Tm (M.ext Γ B) (M.wkTy (toCoprodFormation.inrSub A B) P))
      (s : M.Tm Γ (coprod A B)) :
    uliftYoneda.{w}.map σ ≫ (indCoprod P pl pr s).val =
      (indCoprod (M.wkTy (toCoprodFormation.liftCoprodCtx σ A B) P)
        ((pl.wk (M.liftSub σ A)).cast
          (M.wkTy_eq_of_comp_eq (toCoprodFormation.inlSub_liftCoprodCtx σ A B).symm P))
        ((pr.wk (M.liftSub σ B)).cast
          (M.wkTy_eq_of_comp_eq (toCoprodFormation.inrSub_liftCoprodCtx σ A B).symm P))
        ((s.wk σ).cast (coprod_wk σ A B))).val

attribute [simp, grind =] CoprodStructure.indCoprod_inl_val CoprodStructure.indCoprod_inr_val

/-- Formation and constructors (`0`, `succ`) for semantic natural numbers (`ℕ`) on `M`
(Martin-Löf 1984; HoTT Book 2013, §1.9). -/
structure NatFormation where
  /-- Semantic natural numbers type `ℕ` in context `Γ`. -/
  natTy (Γ : C) : M.Ty Γ
  /-- Substitution stability of `natTy`. -/
  natTy_wk {Δ Γ : C} (σ : Δ ⟶ Γ) : M.wkTy σ (natTy Γ) = natTy Δ
  /-- Zero constructor `0 : M.Tm Γ (natTy Γ)`. -/
  zero (Γ : C) : M.Tm Γ (natTy Γ)
  /-- Successor constructor `succ : M.Tm Γ (natTy Γ) → M.Tm Γ (natTy Γ)`. -/
  succ {Γ : C} (n : M.Tm Γ (natTy Γ)) : M.Tm Γ (natTy Γ)
  /-- Substitution stability of `zero`. -/
  zero_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) : uliftYoneda.{w}.map σ ≫ (zero Γ).val = (zero Δ).val
  /-- Substitution stability of `succ`. -/
  succ_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) (n : M.Tm Γ (natTy Γ)) :
    uliftYoneda.{w}.map σ ≫ (succ n).val = (succ ((n.wk σ).cast (natTy_wk σ))).val

namespace NatFormation

variable {M} (ν₀ : M.NatFormation)

/-- Context `(Γ, n : ℕ, ih : P(n))` for the inductive step of dependent `ℕ`-induction. -/
abbrev stepCtx {Γ : C} (P : M.Ty (M.ext Γ (ν₀.natTy Γ))) : C :=
  M.ext (M.ext Γ (ν₀.natTy Γ)) P

/-- Successor substitution `stepCtx P ⟶ M.ext Γ (natTy Γ)` sending `(γ, n, ih)` to
`(γ, succ n)`. -/
@[expose] def stepSuccSub {Γ : C} (P : M.Ty (M.ext Γ (ν₀.natTy Γ))) :
    ν₀.stepCtx P ⟶ M.ext Γ (ν₀.natTy Γ) :=
  let nVar : M.Tm (M.ext Γ (ν₀.natTy Γ)) (ν₀.natTy (M.ext Γ (ν₀.natTy Γ))) :=
    (M.var Γ (ν₀.natTy Γ)).cast (ν₀.natTy_wk _)
  M.cons (M.proj _ P ≫ M.proj Γ (ν₀.natTy Γ))
    (((ν₀.succ nVar).wk (M.proj _ P)).cast (by
      rw [ν₀.natTy_wk]
      exact (ν₀.natTy_wk _).symm))

/-- Lifted context morphism `M.ext Δ (natTy Δ) ⟶ M.ext Γ (natTy Γ)` across `σ : Δ ⟶ Γ`. -/
@[expose] def liftNatCtx {Δ Γ : C} (σ : Δ ⟶ Γ) :
    M.ext Δ (ν₀.natTy Δ) ⟶ M.ext Γ (ν₀.natTy Γ) :=
  M.liftSubEq σ (ν₀.natTy_wk σ)

/-- Naturality of the `zero` section under `liftNatCtx`. -/
lemma sec_zero_liftNatCtx {Δ Γ : C} (σ : Δ ⟶ Γ) :
    M.sec (ν₀.zero Δ) ≫ ν₀.liftNatCtx σ = σ ≫ M.sec (ν₀.zero Γ) :=
  M.sec_liftSubEq σ (ν₀.natTy_wk σ) (ν₀.zero Γ) (ν₀.zero Δ) (ν₀.zero_wk_val σ)

/-- Naturality of `stepSuccSub` under `liftNatCtx`. -/
lemma stepSuccSub_liftNatCtx {Δ Γ : C} (σ : Δ ⟶ Γ) (P : M.Ty (M.ext Γ (ν₀.natTy Γ))) :
    ν₀.stepSuccSub (M.wkTy (ν₀.liftNatCtx σ) P) ≫ ν₀.liftNatCtx σ =
      M.liftSub (ν₀.liftNatCtx σ) P ≫ ν₀.stepSuccSub P := by
  refine M.ext_hom ?_ ?_
  · simp [stepSuccSub, liftNatCtx, Category.assoc]
  · dsimp [stepSuccSub, liftNatCtx]
    rw [Functor.map_comp, Category.assoc, M.liftSubEq_var_val, M.var_cons_val, Tm.cast_val,
      Functor.map_comp, Category.assoc, M.var_cons_val, Tm.cast_val, Tm.wk_val, Tm.wk_val,
      ← Category.assoc, ← Functor.map_comp, M.liftSub_proj, Functor.map_comp, Category.assoc]
    have hs := ν₀.succ_wk_val (ν₀.liftNatCtx σ) ((M.var Γ (ν₀.natTy Γ)).cast (ν₀.natTy_wk _))
    have hvar : (((M.var Γ (ν₀.natTy Γ)).cast (ν₀.natTy_wk _)).wk (ν₀.liftNatCtx σ)).cast
        (ν₀.natTy_wk (ν₀.liftNatCtx σ)) = (M.var Δ (ν₀.natTy Δ)).cast (ν₀.natTy_wk _) := by
      ext1
      exact M.liftSubEq_var_val _ _
    rw [hvar] at hs
    exact congrArg (uliftYoneda.{w}.map (M.proj _ _) ≫ ·) hs.symm

end NatFormation

/-- Natural numbers (`ℕ`) structure on `M` with full dependent induction. -/
structure NatStructure extends M.NatFormation where
  /-- Full dependent `ℕ`-induction over `P : M.Ty (M.ext Γ (natTy Γ))`. -/
  indNat {Γ : C} (P : M.Ty (M.ext Γ (natTy Γ)))
      (pz : M.Tm Γ (M.wkTy (M.sec (zero Γ)) P))
      (ps : M.Tm (toNatFormation.stepCtx P) (M.wkTy (toNatFormation.stepSuccSub P) P))
      (n : M.Tm Γ (natTy Γ)) :
    M.Tm Γ (M.wkTy (M.sec n) P)
  /-- Computation rule at `zero`. -/
  indNat_zero {Γ : C} (P : M.Ty (M.ext Γ (natTy Γ)))
      (pz : M.Tm Γ (M.wkTy (M.sec (zero Γ)) P))
      (ps : M.Tm (toNatFormation.stepCtx P) (M.wkTy (toNatFormation.stepSuccSub P) P)) :
    indNat P pz ps (zero Γ) = pz
  /-- Computation rule at `succ n`. -/
  indNat_succ_val {Γ : C} (P : M.Ty (M.ext Γ (natTy Γ)))
      (pz : M.Tm Γ (M.wkTy (M.sec (zero Γ)) P))
      (ps : M.Tm (toNatFormation.stepCtx P) (M.wkTy (toNatFormation.stepSuccSub P) P))
      (n : M.Tm Γ (natTy Γ)) :
    (indNat P pz ps (succ n)).val =
      uliftYoneda.{w}.map (M.cons (M.sec n) (indNat P pz ps n)) ≫ ps.val
  /-- Substitution naturality of `indNat`. -/
  indNat_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) (P : M.Ty (M.ext Γ (natTy Γ)))
      (pz : M.Tm Γ (M.wkTy (M.sec (zero Γ)) P))
      (ps : M.Tm (toNatFormation.stepCtx P) (M.wkTy (toNatFormation.stepSuccSub P) P))
      (n : M.Tm Γ (natTy Γ)) :
    uliftYoneda.{w}.map σ ≫ (indNat P pz ps n).val =
      (indNat (M.wkTy (toNatFormation.liftNatCtx σ) P)
        ((pz.wk σ).cast
          (M.wkTy_eq_of_comp_eq (toNatFormation.sec_zero_liftNatCtx σ).symm P))
        ((ps.wk (M.liftSub (toNatFormation.liftNatCtx σ) P)).cast
          (M.wkTy_eq_of_comp_eq (toNatFormation.stepSuccSub_liftNatCtx σ P).symm P))
        ((n.wk σ).cast (natTy_wk σ))).val

attribute [simp, grind =] NatStructure.indNat_zero

end Connectives

private example (C : Type u) [Category.{v} C] :
    Nonempty (terminalNaturalModel.{w, v, u} C).EmptyStructure ∧
    Nonempty (terminalNaturalModel.{w, v, u} C).BoolStructure := by
  let toTerm (F : Cᵒᵖ ⥤ Type (max w v)) : F ⟶ (Functor.const Cᵒᵖ).obj PUnit.{max w v + 1} :=
    { app := fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit }
  have eqTerm : ∀ {F : Cᵒᵖ ⥤ Type (max w v)}
      (f g : F ⟶ (Functor.const Cᵒᵖ).obj PUnit.{max w v + 1}), f = g := fun _ _ ↦
    NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  refine ⟨⟨{ emptyTy := fun _ ↦ toTerm _
             emptyTy_wk := fun _ ↦ eqTerm _ _
             indEmpty := fun _ _ ↦ ⟨toTerm _, eqTerm _ _⟩
             indEmpty_wk_val := fun _ _ _ ↦ eqTerm _ _ }⟩,
          ⟨{ boolTy := fun _ ↦ toTerm _
             boolTy_wk := fun _ ↦ eqTerm _ _
             btrue := fun _ ↦ ⟨toTerm _, eqTerm _ _⟩
             bfalse := fun _ ↦ ⟨toTerm _, eqTerm _ _⟩
             btrue_wk_val := fun _ ↦ eqTerm _ _
             bfalse_wk_val := fun _ ↦ eqTerm _ _
             indBool := fun _ _ _ _ ↦ ⟨toTerm _, eqTerm _ _⟩
             indBool_btrue := fun _ _ _ ↦ by
               ext1
               exact eqTerm _ _
             indBool_bfalse := fun _ _ _ ↦ by
               ext1
               exact eqTerm _ _
             indBool_wk_val := fun _ _ _ _ _ ↦ eqTerm _ _ }⟩⟩

end NaturalModel

end PaperLib.CategoryTheory
