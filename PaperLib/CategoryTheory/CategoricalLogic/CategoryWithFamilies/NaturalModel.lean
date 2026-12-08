module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.Basic
public import PaperLib.CategoryTheory.CategoricalLogic.CSystem.UniverseCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Yoneda

/-!
# Natural Models of Dependent Type Theory

This module formalizes Awodey's natural models of Martin-Löf dependent type theory over an arbitrary
category `C` (Awodey 2018, §1, Defs. 1 & 3, building on Grothendieck's representable natural
transformations, Stacks Tag 0023): a natural transformation `tp : tmObj ⟶ tyObj` in
`Cᵒᵖ ⥤ Type (max w v)` equipped with chosen representable pullbacks along morphisms from
representables `uliftYoneda.{w}.obj Γ ⟶ tyObj`.

We connect `NaturalModel` to Mathlib's `Functor.relativelyRepresentable`, develop the substitution
and comprehension calculus, construct the translations `NaturalModel.toCwF` and
`CategoryWithFamilies.toNaturalModel` between natural models and categories with families
(Awodey 2018, §1, Prop. 2; independently observed by M. Fiore, cited in Awodey 2018, §1,
footnote 1), prove presheaf isomorphisms commuting with `tp` for `NM → CwF → NM` (without comparing
chosen pullback data), prove comparisons of types, terms (naturally in substitution), and
context-extension objects for `CwF → NM → CwF` (without comparing `proj`/`var`/`cons`) with
comprehension bridge lemmas, and bridge Voevodsky's (2015) universe categories
(`CategoryUniverse.toNaturalModel`; cf. Awodey 2018, §2, dropping `U.pt`) into `NaturalModel`.

Intensional Martin-Löf type formers (`Π`, strong `Σ`, `Id`, `𝟎`, `𝟏`, `𝟐`, `+`, `ℕ`) are split into
the companion module `NaturalModelConnectives.lean`.

## Main definitions

* `PaperLib.CategoryTheory.RepresentablePullback`, `PaperLib.CategoryTheory.NaturalModel`:
  chosen representable pullback data and natural models over `C`.
* `PaperLib.CategoryTheory.NaturalModel.Ty`, `Tm`, `wkTy`, `Tm.wk`, `ext`, `proj`, `var`, `cons`,
  `sec`, `liftSub`, `liftSubEq`: semantic types, terms, substitution, comprehension, projections,
  generic variables, pairings, sections, and lifted substitutions.
* `PaperLib.CategoryTheory.NaturalModel.toCwF`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.toNaturalModel`,
  `PaperLib.CategoryTheory.NaturalModel.toCwFToNaturalModelTyObjIso`,
  `PaperLib.CategoryTheory.NaturalModel.toCwFToNaturalModelTmObjIso`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.toNaturalModelToCwFTyIso`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.toNaturalModelToCwFTmEquiv`: translations between
  natural models and categories with families, presheaf round-trip isomorphisms for `NM → CwF → NM`,
  and type/term comparisons for `CwF → NM → CwF`.
* `PaperLib.CategoryTheory.CategoryUniverse.toNaturalModel`: natural model induced by a Voevodsky
  universe category `CategoryUniverse C` via `uliftYoneda`.

## Main results

* `PaperLib.CategoryTheory.NaturalModel.relativelyRepresentable_tp`: every natural model's `M.tp`
  satisfies Mathlib's `(uliftYoneda.{w}).relativelyRepresentable M.tp`.
* `PaperLib.CategoryTheory.NaturalModel.isPullback_ext`, `proj_cons`, `var_cons`, `cons_proj_var`,
  `comp_cons`, `sec_liftSub`, `liftSubEq_rfl`: pullback comprehension and substitution laws.
* `PaperLib.CategoryTheory.NaturalModel.toCwF_proj`, `toCwF_var`, `toCwF_cons`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.toNaturalModel_ext`, `toNaturalModel_proj`,
  `toNaturalModel_var_val`, `toNaturalModel_cons`: comprehension bridge lemmas between
  `CategoryWithFamilies` and `NaturalModel`.
* `PaperLib.CategoryTheory.NaturalModel.toCwF_toNaturalModel_tp_comm`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.toNaturalModelToCwFTmEquiv_substTm`,
  `PaperLib.CategoryTheory.CategoryWithFamilies.toNaturalModelToCwF_extObj`: compatibility of the
  `NM → CwF → NM` presheaf isomorphisms with `tp`, substitution naturality of the `CwF → NM → CwF`
  term bijection, and context-extension object comparison for `CwF → NM → CwF`.
* `PaperLib.CategoryTheory.CategoryUniverse.toNaturalModel_tyObj`, `toNaturalModel_tmObj`,
  `toNaturalModel_tp`, `toNaturalModel_ext`, `toNaturalModel_proj`: simp characterization of the
  `CategoryUniverse → NaturalModel` bridge.

## Implementation notes

* As in Awodey (2018, §1, Def. 3), `NaturalModel` does not bundle a terminal object on `C`; a
  terminal empty context enters only as a hypothesis of `NaturalModel.toCwF` (matching Awodey 2018,
  §1, Prop. 2). Following Awodey's (2018, §1, Def. 3 & §1.1) standing convention of chosen
  canonical pullback squares, `NaturalModel` carries chosen representing pullback data
  (`RepresentablePullback`); the remaining difference from Awodey §1 is that `C` need not be small
  (using `uliftYoneda.{w}`).
* Presheaves use `uliftYoneda.{w}` in `Type (max w v)` without smallness assumptions, so
  `toNaturalModel` lifts universes to `max (max w₁ w₂) v`. On the round trip `NM → CwF → NM`, we
  compare the type and term presheaves up to natural isomorphisms commuting with `tp` (not the
  chosen pullback data). On `CwF → NM → CwF`, we compare types (natural isomorphism), terms
  (bijection natural in substitution via `toNaturalModelToCwFTmEquiv_substTm`), and
  context-extension objects (`toNaturalModelToCwF_extObj`), without comparing `proj`, `var`, or
  `cons`.
* `wkTy` and `Tm.wk` denote arbitrary substitution along any `σ : Δ ⟶ Γ` (not only weakening).
* `terminalNaturalModel` is provided as a degenerate helper (every type has a unique term) for
  internal sanity checks across sibling modules.

## References

* S. Awodey, *Natural models of homotopy type theory*, Math. Structures Comput. Sci. **28**
  (2018), 241–286, §1 (Defs. 1 & 3, §1.1, Prop. 2) & §2, doi:10.1017/s0960129516000268,
  arXiv:1406.3219v4.
* P. Dybjer, *Internal type theory*, in *Types for Proofs and Programs*, Lecture Notes in Computer
  Science **1158**, Springer, Berlin, 1996, §2, pp. 120–134, doi:10.1007/3-540-61780-9_66.
* M. Hofmann, *Syntax and semantics of dependent types*, in *Semantics and Logics of Computation*,
  Publications of the Newton Institute **14**, Cambridge University Press, 1997, §3.1.3,
  pp. 79–130, doi:10.1017/CBO9780511526619.004.
* V. Voevodsky, *A C-system defined by a universe category*, Theory Appl. Categ. **30** (2015),
  no. 37, 1181–1214, doi:10.70930/tac/a8860iyd.
* S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Universitext, Springer, 1994,
  doi:10.1007/978-1-4612-0927-0.
* The Stacks Project Authors, *The Stacks Project*, Tag 0023 (after Grothendieck),
  https://stacks.math.columbia.edu/tag/0023.
* M. Fiore, *Discrete generalised polynomial functors*, talk given at ICALP 2012 (cited in
  Awodey 2018, §1, footnote 1).
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe w v u

/-- A chosen representable pullback of a natural transformation `tp : tmObj ⟶ tyObj` along a
morphism from a representable `A : uliftYoneda.{w}.obj Γ ⟶ tyObj` (Grothendieck, Stacks Tag 0023;
Awodey 2018, §1, Defs. 1 & 3). -/
structure RepresentablePullback {C : Type u} [Category.{v} C]
    {tmObj tyObj : Cᵒᵖ ⥤ Type (max w v)} (tp : tmObj ⟶ tyObj)
    (Γ : C) (A : uliftYoneda.{w}.obj Γ ⟶ tyObj) where
  /-- The extended context `Γ.A` representing the pullback presheaf. -/
  ext : C
  /-- The weakening projection `p : Γ.A ⟶ Γ` in `C`. -/
  proj : ext ⟶ Γ
  /-- The generic variable `q : y(Γ.A) ⟶ tmObj`. -/
  var : uliftYoneda.{w}.obj ext ⟶ tmObj
  /-- Commutativity of the comprehension square `q ≫ tp = y(p) ≫ A`. -/
  w : var ≫ tp = uliftYoneda.{w}.map proj ≫ A
  /-- Universal property: the comprehension square is a pullback in `Cᵒᵖ ⥤ Type (max w v)`. -/
  isLimit : Limits.IsLimit (Limits.PullbackCone.mk var (uliftYoneda.{w}.map proj) w)

/-- A natural model of dependent type theory over a category `C` (Awodey 2018, §1, Def. 3):
a natural transformation `tp : tmObj ⟶ tyObj` in `Cᵒᵖ ⥤ Type (max w v)` equipped with chosen
representable pullbacks along morphisms from representables `uliftYoneda.{w}.obj Γ ⟶ tyObj`.

As in Awodey (2018, §1, Def. 3 & §1.1), `NaturalModel` follows the standing convention of chosen
canonical pullback squares and does not bundle a terminal object on `C`; a terminal empty context
enters only as a hypothesis of `NaturalModel.toCwF` (Awodey 2018, §1, Prop. 2). The remaining
difference from Awodey §1 is that `C` need not be small (using `uliftYoneda.{w}`). -/
structure NaturalModel (C : Type u) [Category.{v} C] where
  /-- Presheaf of semantic types. -/
  tyObj : Cᵒᵖ ⥤ Type (max w v)
  /-- Presheaf of semantic terms. -/
  tmObj : Cᵒᵖ ⥤ Type (max w v)
  /-- Typing projection morphism `tmObj ⟶ tyObj`. -/
  tp : tmObj ⟶ tyObj
  /-- Chosen representable pullback for every context `Γ : C` and type `y(Γ) ⟶ tyObj`. -/
  pullback (Γ : C) (A : uliftYoneda.{w}.obj Γ ⟶ tyObj) : RepresentablePullback.{w} tp Γ A

namespace NaturalModel

section Core

variable {C : Type u} [Category.{v} C] (M : NaturalModel.{w, v, u} C)

/-- The typing projection `M.tp` of a natural model is relatively representable with respect to
`uliftYoneda.{w}` (Grothendieck, Stacks Tag 0023; Awodey 2018, §1, Defs. 1 & 3). -/
theorem relativelyRepresentable_tp : (uliftYoneda.{w}).relativelyRepresentable M.tp :=
  fun Γ A ↦ ⟨(M.pullback Γ A).ext, (M.pullback Γ A).proj, (M.pullback Γ A).var,
    IsPullback.of_isLimit (M.pullback Γ A).isLimit⟩

/-- Semantic types in context `Γ : C`, represented as `uliftYoneda.{w}.obj Γ ⟶ M.tyObj`. -/
abbrev Ty (Γ : C) : Type (max u v w) :=
  uliftYoneda.{w}.obj Γ ⟶ M.tyObj

/-- Substitution of a semantic type `A : M.Ty Γ` along an arbitrary morphism `σ : Δ ⟶ Γ`. -/
abbrev wkTy {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) : M.Ty Δ :=
  uliftYoneda.{w}.map σ ≫ A

/-- Identity substitution acts trivially on semantic types. -/
lemma wkTy_id {Γ : C} (A : M.Ty Γ) : M.wkTy (𝟙 Γ) A = A := by
  simp [wkTy]

/-- Type substitution is contravariantly functorial in context morphisms. -/
lemma wkTy_comp {E Δ Γ : C} (τ : E ⟶ Δ) (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    M.wkTy (τ ≫ σ) A = M.wkTy τ (M.wkTy σ A) := by
  simp [wkTy, Functor.map_comp, Category.assoc]

/-- Equal composite context morphisms induce equal iterated type substitutions. -/
lemma wkTy_eq_of_comp_eq {E Δ₁ Δ₂ Γ : C} {f₁ : E ⟶ Δ₁} {g₁ : Δ₁ ⟶ Γ}
    {f₂ : E ⟶ Δ₂} {g₂ : Δ₂ ⟶ Γ} (h : f₁ ≫ g₁ = f₂ ≫ g₂) (A : M.Ty Γ) :
    M.wkTy f₁ (M.wkTy g₁ A) = M.wkTy f₂ (M.wkTy g₂ A) := by
  rw [← M.wkTy_comp, h, M.wkTy_comp]

/-- Semantic terms of type `A : M.Ty Γ` in context `Γ : C`, represented as presheaf morphisms
`val : uliftYoneda.{w}.obj Γ ⟶ M.tmObj` over `A`. -/
@[ext]
structure Tm (Γ : C) (A : M.Ty Γ) : Type (max u v w) where
  /-- Underlying morphism `uliftYoneda.{w}.obj Γ ⟶ M.tmObj`. -/
  val : uliftYoneda.{w}.obj Γ ⟶ M.tmObj
  /-- Typing equation `val ≫ M.tp = A`. -/
  over : val ≫ M.tp = A

/-- Transport a semantic term across an equality of semantic types without changing `val`. -/
@[expose] def Tm.cast {M : NaturalModel.{w, v, u} C} {Γ : C} {A A' : M.Ty Γ}
    (h : A = A') (t : M.Tm Γ A) : M.Tm Γ A' where
  val := t.val
  over := t.over.trans h

/-- Transporting a term along a type equality preserves its underlying morphism `val`. -/
@[simp, grind =]
lemma Tm.cast_val {M : NaturalModel.{w, v, u} C} {Γ : C} {A A' : M.Ty Γ}
    (h : A = A') (t : M.Tm Γ A) : (t.cast h).val = t.val :=
  rfl

/-- Transporting a term along a reflexive type equality is the identity. -/
@[simp, grind =]
lemma Tm.cast_rfl {M : NaturalModel.{w, v, u} C} {Γ : C} {A : M.Ty Γ}
    (h : A = A) (t : M.Tm Γ A) : t.cast h = t :=
  rfl

/-- Consecutive term transports compose by transitivity. -/
@[simp, grind =]
lemma Tm.cast_cast {M : NaturalModel.{w, v, u} C} {Γ : C} {A A' A'' : M.Ty Γ}
    (h₁ : A = A') (h₂ : A' = A'') (t : M.Tm Γ A) :
    (t.cast h₁).cast h₂ = t.cast (h₁.trans h₂) :=
  rfl

/-- Substitution of a semantic term `t : M.Tm Γ A` along an arbitrary morphism `σ : Δ ⟶ Γ`. -/
@[expose] def Tm.wk {M : NaturalModel.{w, v, u} C} {Δ Γ : C} (σ : Δ ⟶ Γ)
    {A : M.Ty Γ} (t : M.Tm Γ A) : M.Tm Δ (M.wkTy σ A) where
  val := uliftYoneda.{w}.map σ ≫ t.val
  over := by rw [Category.assoc, t.over]

/-- Underlying morphism of a substituted term. -/
@[simp, grind =]
lemma Tm.wk_val {M : NaturalModel.{w, v, u} C} {Δ Γ : C} (σ : Δ ⟶ Γ)
    {A : M.Ty Γ} (t : M.Tm Γ A) : (t.wk σ).val = uliftYoneda.{w}.map σ ≫ t.val :=
  rfl

/-- Identity substitution acts trivially on semantic terms. -/
lemma Tm.wk_id {M : NaturalModel.{w, v, u} C} {Γ : C} {A : M.Ty Γ} (t : M.Tm Γ A) :
    (t.wk (𝟙 Γ)).cast (M.wkTy_id A) = t := by
  ext1
  simp [Tm.wk]

/-- Term substitution is contravariantly functorial in context morphisms. -/
lemma Tm.wk_comp {M : NaturalModel.{w, v, u} C} {E Δ Γ : C}
    (τ : E ⟶ Δ) (σ : Δ ⟶ Γ) {A : M.Ty Γ} (t : M.Tm Γ A) :
    (t.wk (τ ≫ σ)).cast (M.wkTy_comp τ σ A) = (t.wk σ).wk τ := by
  ext1
  simp [Tm.wk, Functor.map_comp, Category.assoc]

/-- Term substitution commutes with `Tm.cast`. -/
@[simp, grind =]
lemma Tm.cast_wk {M : NaturalModel.{w, v, u} C} {Δ Γ : C} (σ : Δ ⟶ Γ)
    {A A' : M.Ty Γ} (h : A = A') (t : M.Tm Γ A) :
    (t.cast h).wk σ = (t.wk σ).cast (congrArg (uliftYoneda.{w}.map σ ≫ ·) h) :=
  rfl

/-- Extended context `Γ.A : C` given by the chosen representable pullback of `M.tp` along `A`. -/
@[expose] def ext (Γ : C) (A : M.Ty Γ) : C :=
  (M.pullback Γ A).ext

/-- Weakening projection `proj Γ A : M.ext Γ A ⟶ Γ`. -/
@[expose] def proj (Γ : C) (A : M.Ty Γ) : M.ext Γ A ⟶ Γ :=
  (M.pullback Γ A).proj

/-- Generic variable `var Γ A : M.Tm (M.ext Γ A) (M.wkTy (M.proj Γ A) A)`. -/
@[expose] def var (Γ : C) (A : M.Ty Γ) : M.Tm (M.ext Γ A) (M.wkTy (M.proj Γ A) A) where
  val := (M.pullback Γ A).var
  over := (M.pullback Γ A).w

/-- The context comprehension square for `M.ext Γ A` is a pullback square in
`Cᵒᵖ ⥤ Type (max w v)`. -/
theorem isPullback_ext (Γ : C) (A : M.Ty Γ) :
    IsPullback (M.var Γ A).val (uliftYoneda.{w}.map (M.proj Γ A)) M.tp A :=
  IsPullback.of_isLimit (M.pullback Γ A).isLimit

/-- Context morphism extension `⟨σ, a⟩ : Δ ⟶ M.ext Γ A`, constructed via the pullback universal
property and full faithfulness of `uliftYoneda`. -/
def cons {Δ Γ : C} {A : M.Ty Γ} (σ : Δ ⟶ Γ) (a : M.Tm Δ (M.wkTy σ A)) :
    Δ ⟶ M.ext Γ A :=
  (ULiftYoneda.fullyFaithful.{w} C).preimage
    ((M.pullback Γ A).isLimit.lift
      (Limits.PullbackCone.mk a.val (uliftYoneda.{w}.map σ) a.over))

/-- Image of `M.cons σ a` under `uliftYoneda` equals the pullback cone lift. -/
lemma uliftYoneda_map_cons {Δ Γ : C} {A : M.Ty Γ} (σ : Δ ⟶ Γ) (a : M.Tm Δ (M.wkTy σ A)) :
    uliftYoneda.{w}.map (M.cons σ a) =
      (M.pullback Γ A).isLimit.lift
        (Limits.PullbackCone.mk a.val (uliftYoneda.{w}.map σ) a.over) :=
  (ULiftYoneda.fullyFaithful.{w} C).map_preimage _

/-- Two morphisms into `M.ext Γ A` are equal if their compositions with `proj` and `var` agree. -/
lemma ext_hom {Δ Γ : C} {A : M.Ty Γ} {f g : Δ ⟶ M.ext Γ A}
    (hbase : f ≫ M.proj Γ A = g ≫ M.proj Γ A)
    (hval : uliftYoneda.{w}.map f ≫ (M.var Γ A).val =
      uliftYoneda.{w}.map g ≫ (M.var Γ A).val) :
    f = g := by
  apply (ULiftYoneda.fullyFaithful.{w} C).map_injective
  refine Limits.PullbackCone.IsLimit.hom_ext (M.pullback Γ A).isLimit hval ?_
  change uliftYoneda.{w}.map f ≫ uliftYoneda.{w}.map (M.proj Γ A) =
    uliftYoneda.{w}.map g ≫ uliftYoneda.{w}.map (M.proj Γ A)
  rw [← Functor.map_comp, ← Functor.map_comp, hbase]

/-- First comprehension `β`-law: `⟨σ, a⟩ ≫ p = σ`. -/
@[reassoc (attr := simp), grind =]
lemma proj_cons {Δ Γ : C} {A : M.Ty Γ} (σ : Δ ⟶ Γ) (a : M.Tm Δ (M.wkTy σ A)) :
    M.cons σ a ≫ M.proj Γ A = σ := by
  apply (ULiftYoneda.fullyFaithful.{w} C).map_injective
  rw [Functor.map_comp, M.uliftYoneda_map_cons]
  exact (M.pullback Γ A).isLimit.fac _ Limits.WalkingCospan.right

/-- Underlying morphism form of the second comprehension `β`-law. -/
@[reassoc (attr := simp), grind =]
lemma var_cons_val {Δ Γ : C} {A : M.Ty Γ} (σ : Δ ⟶ Γ) (a : M.Tm Δ (M.wkTy σ A)) :
    uliftYoneda.{w}.map (M.cons σ a) ≫ (M.var Γ A).val = a.val := by
  rw [M.uliftYoneda_map_cons]
  exact (M.pullback Γ A).isLimit.fac _ Limits.WalkingCospan.left

/-- Second comprehension `β`-law: `q[⟨σ, a⟩] = a`. -/
@[simp, grind =]
lemma var_cons {Δ Γ : C} {A : M.Ty Γ} (σ : Δ ⟶ Γ) (a : M.Tm Δ (M.wkTy σ A)) :
    ((M.var Γ A).wk (M.cons σ a)).cast
      ((M.wkTy_comp (M.cons σ a) (M.proj Γ A) A).symm.trans
        (congrArg (fun f ↦ M.wkTy f A) (M.proj_cons σ a))) = a := by
  ext1
  exact M.var_cons_val σ a

/-- Comprehension `η`-law: `⟨p, q⟩ = 𝟙 (Γ.A)`. -/
@[simp, grind =]
lemma cons_proj_var (Γ : C) (A : M.Ty Γ) :
    M.cons (M.proj Γ A) (M.var Γ A) = 𝟙 (M.ext Γ A) := by
  refine M.ext_hom ?_ ?_ <;> simp

/-- Naturality of context pairing under precomposition: `τ ≫ ⟨σ, a⟩ = ⟨τ ≫ σ, a[τ]⟩`. -/
lemma comp_cons {E Δ Γ : C} {A : M.Ty Γ} (τ : E ⟶ Δ) (σ : Δ ⟶ Γ) (a : M.Tm Δ (M.wkTy σ A)) :
    τ ≫ M.cons σ a = M.cons (τ ≫ σ) ((a.wk τ).cast (M.wkTy_comp τ σ A).symm) := by
  refine M.ext_hom (by rw [Category.assoc, M.proj_cons, M.proj_cons]) ?_
  rw [Functor.map_comp, Category.assoc, M.var_cons_val, M.var_cons_val, Tm.cast_val, Tm.wk_val]

/-- Section morphism `⟨𝟙 Γ, a⟩ : Γ ⟶ M.ext Γ A` associated to a term `a : M.Tm Γ A`. -/
def sec {Γ : C} {A : M.Ty Γ} (a : M.Tm Γ A) : Γ ⟶ M.ext Γ A :=
  M.cons (𝟙 Γ) (a.cast (M.wkTy_id A).symm)

/-- Composing a section `sec a` with `proj` yields the identity. -/
@[reassoc (attr := simp), grind =]
lemma sec_proj {Γ : C} {A : M.Ty Γ} (a : M.Tm Γ A) :
    M.sec a ≫ M.proj Γ A = 𝟙 Γ :=
  M.proj_cons (𝟙 Γ) _

/-- Substituting the generic variable along `sec a` recovers `a.val`. -/
@[reassoc (attr := simp), grind =]
lemma sec_var_val {Γ : C} {A : M.Ty Γ} (a : M.Tm Γ A) :
    uliftYoneda.{w}.map (M.sec a) ≫ (M.var Γ A).val = a.val :=
  M.var_cons_val (𝟙 Γ) _

/-- Lifting `σ^+ : M.ext Δ (M.wkTy σ A) ⟶ M.ext Γ A` of a substitution `σ : Δ ⟶ Γ`. -/
def liftSub {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) : M.ext Δ (M.wkTy σ A) ⟶ M.ext Γ A :=
  M.cons (M.proj Δ (M.wkTy σ A) ≫ σ)
    ((M.var Δ (M.wkTy σ A)).cast (M.wkTy_comp (M.proj Δ (M.wkTy σ A)) σ A).symm)

/-- Commutation of `liftSub` with weakening projections: `σ^+ ≫ p = p ≫ σ`. -/
@[reassoc (attr := simp), grind =]
lemma liftSub_proj {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    M.liftSub σ A ≫ M.proj Γ A = M.proj Δ (M.wkTy σ A) ≫ σ :=
  M.proj_cons _ _

/-- Action of `liftSub` on the generic variable's underlying morphism. -/
@[reassoc (attr := simp), grind =]
lemma liftSub_var_val {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    uliftYoneda.{w}.map (M.liftSub σ A) ≫ (M.var Γ A).val = (M.var Δ (M.wkTy σ A)).val :=
  M.var_cons_val _ _

/-- Naturality of sections under lifted substitutions: `sec (a[σ]) ≫ σ^+ = σ ≫ sec a`. -/
@[reassoc (attr := simp), grind =]
lemma sec_liftSub {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} (a : M.Tm Γ A) :
    M.sec (a.wk σ) ≫ M.liftSub σ A = σ ≫ M.sec a := by
  refine M.ext_hom ?_ ?_
  · rw [Category.assoc, M.liftSub_proj, ← Category.assoc, M.sec_proj, Category.id_comp,
      Category.assoc, M.sec_proj, Category.comp_id]
  · rw [Functor.map_comp, Category.assoc, M.liftSub_var_val, M.sec_var_val, Tm.wk_val,
      Functor.map_comp, Category.assoc, M.sec_var_val]

/-- Lifted context morphism `M.ext Δ B ⟶ M.ext Γ A` along `σ : Δ ⟶ Γ` and a propositional type
substitution equality `h : M.wkTy σ A = B`. -/
def liftSubEq {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} {B : M.Ty Δ}
    (h : M.wkTy σ A = B) : M.ext Δ B ⟶ M.ext Γ A :=
  M.cons (M.proj Δ B ≫ σ)
    ((M.var Δ B).cast
      ((congrArg (uliftYoneda.{w}.map (M.proj Δ B) ≫ ·) h.symm).trans
        (M.wkTy_comp (M.proj Δ B) σ A).symm))

/-- `liftSubEq` along `rfl` coincides with `liftSub`. -/
@[simp, grind =]
lemma liftSubEq_rfl {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    M.liftSubEq σ (rfl : M.wkTy σ A = M.wkTy σ A) = M.liftSub σ A := by
  rfl

/-- Commutation of `liftSubEq` with weakening projections. -/
@[reassoc (attr := simp), grind =]
lemma liftSubEq_proj {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} {B : M.Ty Δ} (h : M.wkTy σ A = B) :
    M.liftSubEq σ h ≫ M.proj Γ A = M.proj Δ B ≫ σ :=
  M.proj_cons _ _

/-- Action of `liftSubEq` on the generic variable's underlying morphism. -/
@[reassoc (attr := simp), grind =]
lemma liftSubEq_var_val {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} {B : M.Ty Δ} (h : M.wkTy σ A = B) :
    uliftYoneda.{w}.map (M.liftSubEq σ h) ≫ (M.var Γ A).val = (M.var Δ B).val :=
  M.var_cons_val _ _

/-- Naturality of sections under `liftSubEq`. -/
lemma sec_liftSubEq {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} {B : M.Ty Δ} (h : M.wkTy σ A = B)
    (a : M.Tm Γ A) (b : M.Tm Δ B) (hab : uliftYoneda.{w}.map σ ≫ a.val = b.val) :
    M.sec b ≫ M.liftSubEq σ h = σ ≫ M.sec a := by
  refine M.ext_hom ?_ ?_
  · rw [Category.assoc, M.liftSubEq_proj, ← Category.assoc, M.sec_proj, Category.id_comp,
      Category.assoc, M.sec_proj, Category.comp_id]
  · rw [Functor.map_comp, Category.assoc, M.liftSubEq_var_val, M.sec_var_val,
      Functor.map_comp, Category.assoc, M.sec_var_val, hab]

/-- Substituting a weakened type along a section cancels the weakening. -/
lemma wkTy_sec_proj {Γ : C} {A : M.Ty Γ} (a : M.Tm Γ A) (B : M.Ty Γ) :
    M.wkTy (M.sec a) (M.wkTy (M.proj Γ A) B) = B := by
  rw [← M.wkTy_comp, M.sec_proj, M.wkTy_id]

/-- Substituting a weakened type along a lifted substitution commutes with weakening. -/
lemma wkTy_liftSub_proj {Δ Γ : C} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    M.wkTy (M.liftSub σ A) (M.wkTy (M.proj Γ A) B) =
      M.wkTy (M.proj Δ (M.wkTy σ A)) (M.wkTy σ B) :=
  M.wkTy_eq_of_comp_eq (M.liftSub_proj σ A) B

/-- Substituting a type along `σ` and a section commutes with lifting `σ`. -/
lemma wkTy_sec_liftSub {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ}
    (a : M.Tm Γ A) (B : M.Ty (M.ext Γ A)) :
    M.wkTy σ (M.wkTy (M.sec a) B) =
      M.wkTy (M.sec (a.wk σ)) (M.wkTy (M.liftSub σ A) B) :=
  M.wkTy_eq_of_comp_eq (M.sec_liftSub σ a).symm B

end Core

section ToCwF

variable {C : Type u} [Category.{v} C] (M : NaturalModel.{w, v, u} C)

/-- Term functor for `M.toCwF`, taking `(Γ, A)` to the fiber `M.tp⁻¹(A)`. -/
@[expose] def cwfTm : M.tyObj.Elements ⥤ Type (max w v) where
  obj ΓA := { t : M.tmObj.obj ΓA.obj // M.tp.app ΓA.obj t = ΓA.val }
  map φ := TypeCat.ofHom fun t ↦
    ⟨M.tmObj.map φ.hom t.val, by
      have hnat := ConcreteCategory.congr_hom (M.tp.naturality φ.hom) t.val
      dsimp at hnat
      rw [hnat, t.property, φ.map_val]⟩
  map_id X := by
    ext t
    exact ConcreteCategory.congr_hom (M.tmObj.map_id X.obj) t.val
  map_comp f g := by
    ext t
    exact ConcreteCategory.congr_hom (M.tmObj.map_comp f.hom g.hom) t.val

/-- Context extension functor for `M.toCwF`. -/
@[expose] def cwfExt : M.tyObj.Elementsᵒᵖ ⥤ C where
  obj ΓA := M.ext ΓA.unop.obj.unop (uliftYonedaEquiv.{w}.symm ΓA.unop.val)
  map {X Y} φ :=
    M.liftSubEq φ.unop.hom.unop (by
      rw [wkTy, uliftYonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop, φ.unop.map_val])
  map_id X := M.ext_hom
    (by
      rw [M.liftSubEq_proj, Category.id_comp]
      exact Category.comp_id _)
    (by rw [M.liftSubEq_var_val, CategoryTheory.Functor.map_id, Category.id_comp])
  map_comp f g := M.ext_hom
    (by
      simp only [Category.assoc, M.liftSubEq_proj]
      simp [← Category.assoc])
    (by rw [Functor.map_comp, Category.assoc, M.liftSubEq_var_val, M.liftSubEq_var_val,
      M.liftSubEq_var_val])

/-- Comprehension equivalence `Hom(Δ, Γ.A) ≃ Σ γ : Hom(Δ, Γ), Tm(Δ, A[γ])` for `M.toCwF`. -/
@[expose] def cwfCompEquiv (Δ : C) (ΓA : M.tyObj.Elements) :
    (Δ ⟶ M.ext ΓA.obj.unop (uliftYonedaEquiv.{w}.symm ΓA.val)) ≃
      Σ γ : Δ ⟶ ΓA.obj.unop,
        { t : M.tmObj.obj (Opposite.op Δ) // M.tp.app (Opposite.op Δ) t = M.tyObj.map γ.op ΓA.val }
    where
  toFun σ :=
    ⟨σ ≫ M.proj ΓA.obj.unop (uliftYonedaEquiv.{w}.symm ΓA.val),
      ⟨uliftYonedaEquiv.{w} (uliftYoneda.{w}.map σ ≫
          (M.var ΓA.obj.unop (uliftYonedaEquiv.{w}.symm ΓA.val)).val), by
        rw [← uliftYonedaEquiv_comp, Category.assoc, (M.var _ _).over, wkTy, ← Category.assoc,
          ← Functor.map_comp, uliftYonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]⟩⟩
  invFun p :=
    M.cons p.fst ⟨uliftYonedaEquiv.{w}.symm p.snd.val, by
      rw [uliftYonedaEquiv_symm_comp, p.snd.property, wkTy, uliftYonedaEquiv_symm_naturality_left]⟩
  left_inv σ := M.ext_hom (M.proj_cons _ _) <| by
    rw [M.var_cons_val]
    exact Equiv.symm_apply_apply _ _
  right_inv := fun ⟨_, _, _⟩ ↦ by
    have h : ∀ {p q : Σ γ : Δ ⟶ ΓA.obj.unop, { t : M.tmObj.obj (Opposite.op Δ) //
        M.tp.app (Opposite.op Δ) t = M.tyObj.map γ.op ΓA.val }},
        p.fst = q.fst → p.snd.val = q.snd.val → p = q := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl h₂
      cases h₂
      rfl
    refine h (M.proj_cons _ _) ?_
    dsimp
    rw [M.var_cons_val, Equiv.apply_symm_apply]

/-- Category with families over `C` induced by a natural model `M` over `C` equipped with a
terminal empty context (Awodey 2018, §1, Prop. 2; M. Fiore, ICALP 2012 talk, cited in
Awodey 2018, §1, footnote 1). -/
@[expose] def toCwF (emptyCtx : C) (hTerm : Limits.IsTerminal emptyCtx) :
    CategoryWithFamilies.{max w v, max w v, v, u} C where
  emptyCtx := emptyCtx
  isTerminalEmptyCtx := hTerm
  ty := M.tyObj
  tm := M.cwfTm
  ext := M.cwfExt
  compEquiv := M.cwfCompEquiv
  compEquiv_naturality_left {Δ' Δ} ΓA δ σ := by
    let σ' : Δ ⟶ M.ext ΓA.obj.unop (uliftYonedaEquiv.{w}.symm ΓA.val) := σ
    have h : ∀ {p q : Σ γ : Δ' ⟶ ΓA.obj.unop, { t : M.tmObj.obj (Opposite.op Δ') //
        M.tp.app (Opposite.op Δ') t = M.tyObj.map γ.op ΓA.val }},
        p.fst = q.fst → p.snd.val = q.snd.val → p = q := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl h₂
      cases h₂
      rfl
    refine h (Category.assoc δ σ' _) ?_
    change uliftYonedaEquiv.{w} (uliftYoneda.{w}.map (δ ≫ σ') ≫
        (M.var ΓA.obj.unop (uliftYonedaEquiv.{w}.symm ΓA.val)).val) =
      M.tmObj.map δ.op (uliftYonedaEquiv.{w} (uliftYoneda.{w}.map σ' ≫
        (M.var ΓA.obj.unop (uliftYonedaEquiv.{w}.symm ΓA.val)).val))
    rw [uliftYonedaEquiv_naturality, Functor.map_comp, Category.assoc]
    rfl
  compEquiv_naturality_right Δ ΓA ΓA' φ σ := by
    let σ' : Δ ⟶ M.ext ΓA'.obj.unop (uliftYonedaEquiv.{w}.symm ΓA'.val) := σ
    have hφ : M.wkTy φ.hom.unop (uliftYonedaEquiv.{w}.symm ΓA.val) =
        uliftYonedaEquiv.{w}.symm ΓA'.val := by
      rw [wkTy, uliftYonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop, φ.map_val]
    have h : ∀ {p q : Σ γ : Δ ⟶ ΓA.obj.unop, { t : M.tmObj.obj (Opposite.op Δ) //
        M.tp.app (Opposite.op Δ) t = M.tyObj.map γ.op ΓA.val }},
        p.fst = q.fst → p.snd.val = q.snd.val → p = q := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl h₂
      cases h₂
      rfl
    refine h
      (by
        change (σ' ≫ M.liftSubEq φ.hom.unop hφ) ≫ M.proj _ _ = (σ' ≫ M.proj _ _) ≫ φ.hom.unop
        rw [Category.assoc, M.liftSubEq_proj, Category.assoc]) ?_
    change uliftYonedaEquiv.{w} (uliftYoneda.{w}.map (σ' ≫ M.liftSubEq φ.hom.unop hφ) ≫
        (M.var ΓA.obj.unop (uliftYonedaEquiv.{w}.symm ΓA.val)).val) =
      M.tmObj.map (𝟙 (Opposite.op Δ)) (uliftYonedaEquiv.{w} (uliftYoneda.{w}.map σ' ≫
        (M.var ΓA'.obj.unop (uliftYonedaEquiv.{w}.symm ΓA'.val)).val))
    rw [CategoryTheory.Functor.map_id, types_id_apply, Functor.map_comp, Category.assoc,
      M.liftSubEq_var_val]

/-- The empty context of `M.toCwF e h` is `e`. -/
@[simp] lemma toCwF_emptyCtx (e : C) (h : Limits.IsTerminal e) :
    (M.toCwF e h).emptyCtx = e := rfl

/-- The type presheaf of `M.toCwF e h` is `M.tyObj`. -/
@[simp] lemma toCwF_ty (e : C) (h : Limits.IsTerminal e) :
    (M.toCwF e h).ty = M.tyObj := rfl

/-- The term functor of `M.toCwF e h` is `M.cwfTm`. -/
@[simp] lemma toCwF_tm (e : C) (h : Limits.IsTerminal e) :
    (M.toCwF e h).tm = M.cwfTm := rfl

/-- The context extension functor of `M.toCwF e h` is `M.cwfExt`. -/
@[simp] lemma toCwF_ext (e : C) (h : Limits.IsTerminal e) :
    (M.toCwF e h).ext = M.cwfExt := rfl

/-- Weakening projection in `M.toCwF e h` agrees with `M.proj`. -/
@[simp] lemma toCwF_proj (e : C) (h : Limits.IsTerminal e) (Γ : C) (A : (M.toCwF e h).Ty Γ) :
    (M.toCwF e h).proj Γ A = M.proj Γ ((uliftYonedaEquiv.{w} (F := M.tyObj)).symm A) := by
  have hid : (M.toCwF e h).compEquiv _
      (Functor.elementsMk (M.toCwF e h).ty (Opposite.op Γ) A) (𝟙 _) =
      ⟨(M.toCwF e h).proj Γ A, (M.toCwF e h).var Γ A⟩ := by
    rw [← (M.toCwF e h).cons_proj_var Γ A, (M.toCwF e h).compEquiv_cons]
  exact (congrArg Sigma.fst hid.symm).trans (Category.id_comp _)

/-- Underlying element of the generic variable in `M.toCwF e h` agrees with `M.var`. -/
@[simp] lemma toCwF_var (e : C) (h : Limits.IsTerminal e) (Γ : C) (A : (M.toCwF e h).Ty Γ) :
    ((M.toCwF e h).var Γ A).val =
      uliftYonedaEquiv.{w} (M.var Γ ((uliftYonedaEquiv.{w} (F := M.tyObj)).symm A)).val := by
  have hid : (M.toCwF e h).compEquiv _
      (Functor.elementsMk (M.toCwF e h).ty (Opposite.op Γ) A) (𝟙 _) =
      ⟨(M.toCwF e h).proj Γ A, (M.toCwF e h).var Γ A⟩ := by
    rw [← (M.toCwF e h).cons_proj_var Γ A, (M.toCwF e h).compEquiv_cons]
  have hval := congrArg (fun p :
      Σ γ : M.ext Γ ((uliftYonedaEquiv.{w} (F := M.tyObj)).symm A) ⟶ Γ,
        { t : M.tmObj.obj (Opposite.op (M.ext Γ ((uliftYonedaEquiv.{w} (F := M.tyObj)).symm A))) //
          M.tp.app _ t = M.tyObj.map γ.op A } ↦ p.snd.val) hid.symm
  refine hval.trans ?_
  change uliftYonedaEquiv.{w} (uliftYoneda.{w}.map (𝟙 _) ≫
      (M.var Γ ((uliftYonedaEquiv.{w} (F := M.tyObj)).symm A)).val) = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- Substitution extension in `M.toCwF e h` agrees with `M.cons`. -/
@[simp] lemma toCwF_cons (e : C) (h : Limits.IsTerminal e) {Δ Γ : C} {A : (M.toCwF e h).Ty Γ}
    (γ : Δ ⟶ Γ) (t : (M.toCwF e h).Tm Δ ((M.toCwF e h).substTy A γ)) :
    (M.toCwF e h).cons γ t =
      M.cons γ (⟨(uliftYonedaEquiv.{w} (F := M.tmObj)).symm t.val, by
          let A' : M.tyObj.obj (Opposite.op Γ) := A
          have ht : M.tp.app (Opposite.op Δ) t.val = M.tyObj.map γ.op A' := t.property
          rw [uliftYonedaEquiv_symm_comp, ht, wkTy]
          exact (uliftYonedaEquiv_symm_naturality_left γ M.tyObj A').symm⟩ :
        M.Tm Δ (M.wkTy γ ((uliftYonedaEquiv.{w} (F := M.tyObj)).symm A))) := by
  apply ((M.toCwF e h).compEquiv Δ
    (Functor.elementsMk (M.toCwF e h).ty (Opposite.op Γ) A)).injective
  rw [(M.toCwF e h).compEquiv_cons]
  exact ((M.cwfCompEquiv Δ (Functor.elementsMk M.tyObj (Opposite.op Γ) A)).apply_symm_apply
    ⟨γ, t⟩).symm

end ToCwF

end NaturalModel

section FromCwF

universe w₁ w₂

variable {C : Type u} [Category.{v} C]

/-- Presheaf of semantic types `tyObj : Cᵒᵖ ⥤ Type (max (max w₁ w₂) v)` extracted from a
category with families `cwf`. -/
@[expose] def CategoryWithFamilies.naturalModelTyObj
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) : Cᵒᵖ ⥤ Type (max (max w₁ w₂) v) :=
  cwf.ty ⋙ uliftFunctor.{max w₂ v}

/-- Presheaf of semantic terms `tmObj : Cᵒᵖ ⥤ Type (max (max w₁ w₂) v)` extracted from a
category with families `cwf`, assigning `Σ A : Ty Γ, Tm Γ A` (universe-lifted) to `Γ`. -/
@[expose] def CategoryWithFamilies.naturalModelTmObj
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) : Cᵒᵖ ⥤ Type (max (max w₁ w₂) v) where
  obj Γ := ULift.{v} (Σ A : cwf.Ty Γ.unop, cwf.Tm Γ.unop A)
  map {Γ Δ} γ := TypeCat.ofHom fun p ↦
    ULift.up ⟨cwf.substTy p.down.fst γ.unop, cwf.substTm p.down.snd γ.unop⟩
  map_id Γ := by
    ext p
    · exact cwf.substTy_id p.down.fst
    · exact (cwf.heq_castTm _ _).trans (heq_of_eq (cwf.substTm_id p.down.snd))
  map_comp {Γ Δ Θ} γ δ := by
    ext p
    · exact cwf.substTy_comp p.down.fst δ.unop γ.unop
    · exact (cwf.heq_castTm _ _).trans (heq_of_eq (cwf.substTm_comp p.down.snd δ.unop γ.unop))

/-- Typing projection `tmObj ⟶ tyObj` extracted from a category with families `cwf`. -/
@[expose] def CategoryWithFamilies.naturalModelTp
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) :
    cwf.naturalModelTmObj ⟶ cwf.naturalModelTyObj where
  app Γ := (TypeCat.ofHom fun (p : ULift.{v} (Σ A : cwf.Ty Γ.unop, cwf.Tm Γ.unop A)) ↦
    (ULift.up p.down.fst : ULift.{max w₂ v} (cwf.ty.obj Γ)) :
    cwf.naturalModelTmObj.obj Γ ⟶ cwf.naturalModelTyObj.obj Γ)

/-- Natural model over `C` induced by a category with families
`cwf : CategoryWithFamilies.{w₁, w₂, v, u} C` (Awodey 2018, §1, Prop. 2; M. Fiore, ICALP 2012 talk,
cited in Awodey 2018, §1, footnote 1). -/
@[expose] def CategoryWithFamilies.toNaturalModel
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) :
    NaturalModel.{max w₁ w₂, v, u} C where
  tyObj := cwf.naturalModelTyObj
  tmObj := cwf.naturalModelTmObj
  tp := cwf.naturalModelTp
  pullback Γ A :=
    let A₀ : cwf.Ty Γ := (uliftYonedaEquiv.{max w₁ w₂} A).down
    let varElem : cwf.naturalModelTmObj.obj (Opposite.op (cwf.extObj Γ A₀)) :=
      (ULift.up ⟨cwf.substTy A₀ (cwf.proj Γ A₀), cwf.var Γ A₀⟩ :
        ULift.{v} (Σ B : cwf.Ty (cwf.extObj Γ A₀), cwf.Tm (cwf.extObj Γ A₀) B))
    let varHom : uliftYoneda.{max w₁ w₂}.obj (cwf.extObj Γ A₀) ⟶ cwf.naturalModelTmObj :=
      uliftYonedaEquiv.{max w₁ w₂}.symm varElem
    have hw : varHom ≫ cwf.naturalModelTp = uliftYoneda.{max w₁ w₂}.map (cwf.proj Γ A₀) ≫ A := by
      apply uliftYonedaEquiv.{max w₁ w₂}.injective
      have hn : uliftYonedaEquiv.{max w₁ w₂} (uliftYoneda.{max w₁ w₂}.map (cwf.proj Γ A₀) ≫ A) =
          cwf.naturalModelTyObj.map (cwf.proj Γ A₀).op (uliftYonedaEquiv.{max w₁ w₂} A) :=
        (uliftYonedaEquiv_naturality A (cwf.proj Γ A₀).op).symm
      rw [uliftYonedaEquiv_comp, hn]
      dsimp [varHom]
      rw [Equiv.apply_symm_apply]
      rfl
    let toPair {Δ : Cᵒᵖ} (x : cwf.naturalModelTmObj.obj Δ) :
        Σ B : cwf.Ty Δ.unop, cwf.Tm Δ.unop B :=
      (x : ULift.{v} (Σ B : cwf.Ty Δ.unop, cwf.Tm Δ.unop B)).down
    have hA_app : ∀ (Δ : Cᵒᵖ) (f : ULift.{max w₁ w₂} (Δ.unop ⟶ Γ)),
        A.app Δ f = (ULift.up (cwf.substTy A₀ f.down) : cwf.naturalModelTyObj.obj Δ) := fun Δ f ↦
      congrArg (fun τ : uliftYoneda.{max w₁ w₂}.obj Γ ⟶ cwf.naturalModelTyObj ↦ τ.app Δ f)
        (uliftYonedaEquiv.{max w₁ w₂}.symm_apply_apply A).symm
    have hcond : ∀ (s : Limits.PullbackCone cwf.naturalModelTp A) (Δ : Cᵒᵖ) (x : s.pt.obj Δ),
        (toPair (s.fst.app Δ x)).fst = cwf.substTy A₀ (s.snd.app Δ x).down := fun s Δ x ↦ by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) x
      change cwf.naturalModelTp.app Δ (s.fst.app Δ x) = A.app Δ (s.snd.app Δ x) at h
      rw [hA_app Δ (s.snd.app Δ x)] at h
      exact congrArg (fun u : ULift.{max w₂ v} (cwf.ty.obj Δ) ↦ u.down) h
    { ext := cwf.extObj Γ A₀
      proj := cwf.proj Γ A₀
      var := varHom
      w := hw
      isLimit := Limits.PullbackCone.IsLimit.mk hw
        (fun s ↦
          { app := fun Δ ↦ TypeCat.ofHom fun x ↦
              ULift.up (cwf.cons (s.snd.app Δ x).down
                (cwf.castTm (hcond s Δ x) (toPair (s.fst.app Δ x)).snd))
            naturality := fun {Δ Θ} δ ↦ by
              ext x
              apply ULift.ext
              have hsnd : (s.snd.app Θ (s.pt.map δ x)).down = δ.unop ≫ (s.snd.app Δ x).down :=
                congrArg ULift.down (ConcreteCategory.congr_hom (s.snd.naturality δ) x)
              have hfst : toPair (s.fst.app Θ (s.pt.map δ x)) =
                  ⟨cwf.substTy (toPair (s.fst.app Δ x)).fst δ.unop,
                    cwf.substTm (toPair (s.fst.app Δ x)).snd δ.unop⟩ :=
                congrArg toPair (ConcreteCategory.congr_hom (s.fst.naturality δ) x)
              change cwf.cons (s.snd.app Θ (s.pt.map δ x)).down
                  (cwf.castTm (hcond s Θ (s.pt.map δ x))
                    (toPair (s.fst.app Θ (s.pt.map δ x))).snd) =
                δ.unop ≫ cwf.cons (s.snd.app Δ x).down
                  (cwf.castTm (hcond s Δ x) (toPair (s.fst.app Δ x)).snd)
              rw [cwf.comp_cons]
              have hcons : ∀ {γ₁ γ₂ : Θ.unop ⟶ Γ} (_hγ : γ₁ = γ₂)
                  {t₁ : cwf.Tm Θ.unop (cwf.substTy A₀ γ₁)}
                  {t₂ : cwf.Tm Θ.unop (cwf.substTy A₀ γ₂)},
                  HEq t₁ t₂ → cwf.cons γ₁ t₁ = cwf.cons γ₂ t₂ := by
                rintro _ _ rfl _ _ ht
                cases eq_of_heq ht
                rfl
              refine hcons hsnd ?_
              have h1 := (cwf.heq_castTm (hcond s Θ (s.pt.map δ x))
                (toPair (s.fst.app Θ (s.pt.map δ x))).snd).symm.trans (Sigma.ext_iff.mp hfst).right
              have h2 : ∀ {A₁ A₂ : cwf.Ty Δ.unop} (h : A₁ = A₂) (t : cwf.Tm Δ.unop A₁),
                  HEq (cwf.substTm t δ.unop) (cwf.substTm (cwf.castTm h t) δ.unop) := by
                rintro _ _ rfl t
                rw [cwf.castTm_rfl]
              exact h1.trans ((h2 (hcond s Δ x) (toPair (s.fst.app Δ x)).snd).trans
                (cwf.heq_castTm _ _)) })
        (fun s ↦ by
          ext Δ x
          apply ULift.ext
          refine Sigma.ext ?_ ?_
          · change cwf.substTy (cwf.substTy A₀ (cwf.proj Γ A₀))
                (cwf.cons (s.snd.app Δ x).down
                  (cwf.castTm (hcond s Δ x) (toPair (s.fst.app Δ x)).snd)) =
              (toPair (s.fst.app Δ x)).fst
            rw [← cwf.substTy_comp, cwf.proj_cons, ← hcond s Δ x]
          · change HEq (cwf.substTm (cwf.var Γ A₀)
                (cwf.cons (s.snd.app Δ x).down
                  (cwf.castTm (hcond s Δ x) (toPair (s.fst.app Δ x)).snd)))
              (toPair (s.fst.app Δ x)).snd
            exact ((cwf.heq_castTm _ _).trans (heq_of_eq (cwf.var_cons _ _))).trans
              (cwf.heq_castTm _ _).symm)
        (fun s ↦ by
          ext Δ x
          apply ULift.ext
          exact cwf.proj_cons _ _)
        (fun s m hm₁ hm₂ ↦ by
          ext Δ x
          apply ULift.ext
          refine cwf.ext_hom ?_ ?_
          · exact (congrArg ULift.down (ConcreteCategory.congr_hom
              (NatTrans.congr_app hm₂ Δ) x)).trans (cwf.proj_cons _ _).symm
          · have hsig : (⟨cwf.substTy (cwf.substTy A₀ (cwf.proj Γ A₀)) (m.app Δ x).down,
                cwf.substTm (cwf.var Γ A₀) (m.app Δ x).down⟩ :
                  Σ B : cwf.Ty Δ.unop, cwf.Tm Δ.unop B) = toPair (s.fst.app Δ x) :=
              congrArg toPair (ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ Δ) x)
            exact (Sigma.ext_iff.mp hsig).right.trans
              (((cwf.heq_castTm _ _).trans (heq_of_eq (cwf.var_cons _ _))).trans
                (cwf.heq_castTm _ _).symm).symm) }

/-- The type presheaf of `cwf.toNaturalModel` is `cwf.naturalModelTyObj`. -/
@[simp] lemma CategoryWithFamilies.toNaturalModel_tyObj
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) :
    cwf.toNaturalModel.tyObj = cwf.naturalModelTyObj := rfl

/-- The term presheaf of `cwf.toNaturalModel` is `cwf.naturalModelTmObj`. -/
@[simp] lemma CategoryWithFamilies.toNaturalModel_tmObj
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) :
    cwf.toNaturalModel.tmObj = cwf.naturalModelTmObj := rfl

/-- The typing projection of `cwf.toNaturalModel` is `cwf.naturalModelTp`. -/
@[simp] lemma CategoryWithFamilies.toNaturalModel_tp (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) :
    cwf.toNaturalModel.tp = cwf.naturalModelTp := rfl

/-- Context extension in `cwf.toNaturalModel` agrees with `cwf.extObj`. -/
@[simp] lemma CategoryWithFamilies.toNaturalModel_ext (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C)
    (Γ : C) (A : cwf.toNaturalModel.Ty Γ) :
    cwf.toNaturalModel.ext Γ A = cwf.extObj Γ (uliftYonedaEquiv.{max w₁ w₂} A).down := rfl

/-- Weakening projection in `cwf.toNaturalModel` agrees with `cwf.proj`. -/
@[simp] lemma CategoryWithFamilies.toNaturalModel_proj (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C)
    (Γ : C) (A : cwf.toNaturalModel.Ty Γ) :
    cwf.toNaturalModel.proj Γ A = cwf.proj Γ (uliftYonedaEquiv.{max w₁ w₂} A).down := rfl

/-- Underlying morphism of the generic variable in `cwf.toNaturalModel` corresponds to `cwf.var`. -/
@[simp] lemma CategoryWithFamilies.toNaturalModel_var_val
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) (Γ : C) (A : cwf.toNaturalModel.Ty Γ) :
    (cwf.toNaturalModel.var Γ A).val =
      uliftYonedaEquiv.{max w₁ w₂}.symm
        (ULift.up ⟨cwf.substTy (uliftYonedaEquiv.{max w₁ w₂} A).down
            (cwf.proj Γ (uliftYonedaEquiv.{max w₁ w₂} A).down),
          cwf.var Γ (uliftYonedaEquiv.{max w₁ w₂} A).down⟩) := rfl

/-- The type coordinate of a term `a` in `cwf.toNaturalModel` over `wkTy σ A` equals `A[σ]`. -/
lemma CategoryWithFamilies.toNaturalModel_tm_fst (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C)
    {Δ Γ : C} {A : cwf.toNaturalModel.Ty Γ} (σ : Δ ⟶ Γ)
    (a : cwf.toNaturalModel.Tm Δ (cwf.toNaturalModel.wkTy σ A)) :
    (uliftYonedaEquiv.{max w₁ w₂} a.val).down.fst =
      cwf.substTy (uliftYonedaEquiv.{max w₁ w₂} A).down σ := by
  have h := congrArg uliftYonedaEquiv.{max w₁ w₂} a.over
  rw [uliftYonedaEquiv_comp] at h
  have hR : uliftYonedaEquiv.{max w₁ w₂} (cwf.toNaturalModel.wkTy σ A) =
      cwf.naturalModelTyObj.map σ.op (uliftYonedaEquiv.{max w₁ w₂} A) :=
    (uliftYonedaEquiv_naturality A σ.op).symm
  rw [hR] at h
  exact congrArg ULift.down h

/-- Context morphism extension in `cwf.toNaturalModel` agrees with `cwf.cons`. -/
lemma CategoryWithFamilies.toNaturalModel_cons (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C)
    {Δ Γ : C} {A : cwf.toNaturalModel.Ty Γ} (σ : Δ ⟶ Γ)
    (a : cwf.toNaturalModel.Tm Δ (cwf.toNaturalModel.wkTy σ A)) :
    cwf.toNaturalModel.cons σ a =
      cwf.cons σ (cwf.castTm (cwf.toNaturalModel_tm_fst σ a)
        (uliftYonedaEquiv.{max w₁ w₂} a.val).down.snd) := by
  refine cwf.ext_hom ((cwf.toNaturalModel.proj_cons σ a).trans (cwf.proj_cons _ _).symm) ?_
  have hvar := (uliftYonedaEquiv_naturality (cwf.toNaturalModel.var Γ A).val
    (cwf.toNaturalModel.cons σ a).op).trans
    (congrArg uliftYonedaEquiv.{max w₁ w₂} (cwf.toNaturalModel.var_cons_val σ a))
  let v : cwf.naturalModelTmObj.obj (Opposite.op (cwf.extObj Γ
      (uliftYonedaEquiv.{max w₁ w₂} A).down)) :=
    ULift.up ⟨cwf.substTy (uliftYonedaEquiv.{max w₁ w₂} A).down
        (cwf.proj Γ (uliftYonedaEquiv.{max w₁ w₂} A).down),
      cwf.var Γ (uliftYonedaEquiv.{max w₁ w₂} A).down⟩
  have hvar' : cwf.naturalModelTmObj.map (cwf.toNaturalModel.cons σ a).op v =
      uliftYonedaEquiv.{max w₁ w₂} a.val :=
    (congrArg (cwf.naturalModelTmObj.map (cwf.toNaturalModel.cons σ a).op)
      (Equiv.apply_symm_apply
        (uliftYonedaEquiv.{max w₁ w₂} (F := cwf.naturalModelTmObj)) v)).symm.trans hvar
  have hL : HEq (cwf.substTm (cwf.var Γ (uliftYonedaEquiv.{max w₁ w₂} A).down)
      (cwf.toNaturalModel.cons σ a)) (uliftYonedaEquiv.{max w₁ w₂} a.val).down.snd :=
    (Sigma.ext_iff.mp (congrArg ULift.down hvar')).right
  have hR : HEq (cwf.substTm (cwf.var Γ (uliftYonedaEquiv.{max w₁ w₂} A).down)
      (cwf.cons σ (cwf.castTm (cwf.toNaturalModel_tm_fst σ a)
        (uliftYonedaEquiv.{max w₁ w₂} a.val).down.snd)))
      (uliftYonedaEquiv.{max w₁ w₂} a.val).down.snd :=
    ((cwf.heq_castTm _ _).trans (heq_of_eq (cwf.var_cons _ _))).trans (cwf.heq_castTm _ _).symm
  exact hL.trans hR.symm

/-- Natural isomorphism `(M.toCwF e h).toNaturalModel.tyObj ≅ M.tyObj` comparing the type presheaves
on the round trip `NaturalModel → CategoryWithFamilies → NaturalModel` (the `NM → CwF → NM`
comparison here relates the presheaves over `tp`, not the chosen pullback data; cf. Awodey 2018,
§1, Prop. 2). -/
def NaturalModel.toCwFToNaturalModelTyObjIso (M : NaturalModel.{w, v, u} C)
    (e : C) (h : Limits.IsTerminal e) : (M.toCwF e h).toNaturalModel.tyObj ≅ M.tyObj :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso Equiv.ulift) fun _ ↦ rfl

/-- Forward component of `NaturalModel.toCwFToNaturalModelTyObjIso`. -/
@[simp] lemma NaturalModel.toCwFToNaturalModelTyObjIso_hom_app (M : NaturalModel.{w, v, u} C)
    (e : C) (h : Limits.IsTerminal e) (Γ : Cᵒᵖ) :
    (M.toCwFToNaturalModelTyObjIso e h).hom.app Γ = TypeCat.ofHom fun x ↦ x.down := by
  rfl

/-- Inverse component of `NaturalModel.toCwFToNaturalModelTyObjIso`. -/
@[simp] lemma NaturalModel.toCwFToNaturalModelTyObjIso_inv_app (M : NaturalModel.{w, v, u} C)
    (e : C) (h : Limits.IsTerminal e) (Γ : Cᵒᵖ) :
    (M.toCwFToNaturalModelTyObjIso e h).inv.app Γ = TypeCat.ofHom fun A ↦ ULift.up A := by
  rfl

/-- Natural isomorphism `(M.toCwF e h).toNaturalModel.tmObj ≅ M.tmObj` comparing the term presheaves
on the round trip `NaturalModel → CategoryWithFamilies → NaturalModel` (the `NM → CwF → NM`
comparison here relates the presheaves over `tp`, not the chosen pullback data; cf. Awodey 2018,
§1, Prop. 2). -/
def NaturalModel.toCwFToNaturalModelTmObjIso (M : NaturalModel.{w, v, u} C)
    (e : C) (h : Limits.IsTerminal e) : (M.toCwF e h).toNaturalModel.tmObj ≅ M.tmObj :=
  NatIso.ofComponents
    (fun Γ ↦
      { hom := TypeCat.ofHom fun p ↦ p.down.snd.val
        inv := TypeCat.ofHom fun t ↦ ULift.up ⟨M.tp.app Γ t, ⟨t, rfl⟩⟩
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun ⟨⟨A, t, ht⟩⟩ ↦ by
          have h : ∀ (B : M.tyObj.obj Γ) (s : M.tmObj.obj Γ) (hs : M.tp.app Γ s = B),
              (ULift.up ⟨M.tp.app Γ s, ⟨s, rfl⟩⟩ :
                ULift.{v} (Σ X : M.tyObj.obj Γ, { u : M.tmObj.obj Γ // M.tp.app Γ u = X })) =
              ULift.up ⟨B, ⟨s, hs⟩⟩ := by
            rintro _ s rfl
            rfl
          exact h A t ht
        inv_hom_id := by
          ext t
          rfl })
    fun _ ↦ rfl

/-- Forward component of `NaturalModel.toCwFToNaturalModelTmObjIso`. -/
@[simp] lemma NaturalModel.toCwFToNaturalModelTmObjIso_hom_app (M : NaturalModel.{w, v, u} C)
    (e : C) (h : Limits.IsTerminal e) (Γ : Cᵒᵖ) :
    (M.toCwFToNaturalModelTmObjIso e h).hom.app Γ = TypeCat.ofHom fun p ↦ p.down.snd.val := by
  rfl

/-- Inverse component of `NaturalModel.toCwFToNaturalModelTmObjIso`. -/
@[simp] lemma NaturalModel.toCwFToNaturalModelTmObjIso_inv_app (M : NaturalModel.{w, v, u} C)
    (e : C) (h : Limits.IsTerminal e) (Γ : Cᵒᵖ) :
    (M.toCwFToNaturalModelTmObjIso e h).inv.app Γ =
      TypeCat.ofHom fun t ↦ ULift.up ⟨M.tp.app Γ t, ⟨t, rfl⟩⟩ := by
  rfl

/-- The round-trip presheaf natural isomorphisms commute with the typing projections `tp`
(comparing the presheaves over `tp` for `NM → CwF → NM`; cf. Awodey 2018, §1, Prop. 2). -/
lemma NaturalModel.toCwF_toNaturalModel_tp_comm (M : NaturalModel.{w, v, u} C)
    (e : C) (h : Limits.IsTerminal e) :
    (M.toCwF e h).toNaturalModel.tp ≫ (M.toCwFToNaturalModelTyObjIso e h).hom =
      (M.toCwFToNaturalModelTmObjIso e h).hom ≫ M.tp := by
  ext Γ ⟨⟨A, t, ht⟩⟩
  dsimp [toCwFToNaturalModelTyObjIso, toCwFToNaturalModelTmObjIso]
  exact ht.symm

/-- Natural isomorphism identifying the type presheaf of the round trip
`CategoryWithFamilies → NaturalModel → CategoryWithFamilies` with the universe-lifted type
presheaf `cwf.ty ⋙ uliftFunctor` (the `CwF → NM → CwF` comparison here relates types, terms
naturally in substitution, and context-extension objects, not `proj`/`var`/`cons`; cf. Awodey 2018,
§1, Prop. 2). -/
def CategoryWithFamilies.toNaturalModelToCwFTyIso (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) :
    (cwf.toNaturalModel.toCwF cwf.emptyCtx cwf.isTerminalEmptyCtx).ty ≅
      cwf.ty ⋙ uliftFunctor.{max w₂ v} :=
  Iso.refl _

/-- Forward morphism of `CategoryWithFamilies.toNaturalModelToCwFTyIso` is the identity. -/
@[simp] lemma CategoryWithFamilies.toNaturalModelToCwFTyIso_hom
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) :
    cwf.toNaturalModelToCwFTyIso.hom = 𝟙 _ := by
  rfl

/-- Inverse morphism of `CategoryWithFamilies.toNaturalModelToCwFTyIso` is the identity. -/
@[simp] lemma CategoryWithFamilies.toNaturalModelToCwFTyIso_inv
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) :
    cwf.toNaturalModelToCwFTyIso.inv = 𝟙 _ := by
  rfl

/-- Bijection comparing the semantic terms of the round trip
`CategoryWithFamilies → NaturalModel → CategoryWithFamilies` over `ULift.up A` with `cwf.Tm Γ A`,
natural in substitution (see `toNaturalModelToCwFTmEquiv_substTm`; the `CwF → NM → CwF` comparison
does not compare `proj`, `var`, or `cons`; cf. Awodey 2018, §1, Prop. 2). -/
def CategoryWithFamilies.toNaturalModelToCwFTmEquiv
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) (Γ : C) (A : cwf.Ty Γ) :
    (cwf.toNaturalModel.toCwF cwf.emptyCtx cwf.isTerminalEmptyCtx).Tm Γ (ULift.up A) ≃
      cwf.Tm Γ A where
  toFun t := cwf.castTm (congrArg ULift.down t.property) t.val.down.snd
  invFun a := ⟨ULift.up ⟨A, a⟩, rfl⟩
  left_inv := fun ⟨⟨⟨B, b⟩⟩, h⟩ ↦ by
    have aux : ∀ (B' : cwf.Ty Γ) (b' : cwf.Tm Γ B')
        (h' : (ULift.up B' : ULift.{max w₂ v} (cwf.Ty Γ)) = ULift.up A),
        (⟨ULift.up ⟨A, cwf.castTm (congrArg ULift.down h') b'⟩, rfl⟩ :
          (cwf.toNaturalModel.toCwF cwf.emptyCtx cwf.isTerminalEmptyCtx).Tm Γ (ULift.up A)) =
          ⟨ULift.up ⟨B', b'⟩, h'⟩ := by
      rintro B' b' h'
      have hBA : B' = A := congrArg ULift.down h'
      subst hBA
      apply Subtype.ext
      dsimp
      rw [cwf.castTm_rfl]
    exact aux B b h
  right_inv a := cwf.castTm_rfl a

/-- Forward evaluation of `CategoryWithFamilies.toNaturalModelToCwFTmEquiv`. -/
@[simp] lemma CategoryWithFamilies.toNaturalModelToCwFTmEquiv_apply
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) (Γ : C) (A : cwf.Ty Γ)
    (t : (cwf.toNaturalModel.toCwF cwf.emptyCtx cwf.isTerminalEmptyCtx).Tm Γ (ULift.up A)) :
    cwf.toNaturalModelToCwFTmEquiv Γ A t =
      cwf.castTm (congrArg ULift.down t.property) t.val.down.snd := by
  rfl

/-- Inverse evaluation of `CategoryWithFamilies.toNaturalModelToCwFTmEquiv`. -/
@[simp] lemma CategoryWithFamilies.toNaturalModelToCwFTmEquiv_symm_apply
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) (Γ : C) (A : cwf.Ty Γ) (a : cwf.Tm Γ A) :
    (cwf.toNaturalModelToCwFTmEquiv Γ A).symm a = ⟨ULift.up ⟨A, a⟩, rfl⟩ := by
  rfl

/-- Substitution naturality of `CategoryWithFamilies.toNaturalModelToCwFTmEquiv`: the round-trip
term bijection commutes with `substTm`. -/
lemma CategoryWithFamilies.toNaturalModelToCwFTmEquiv_substTm
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) {Δ Γ : C} (σ : Δ ⟶ Γ) {A : cwf.Ty Γ}
    (t : (cwf.toNaturalModel.toCwF cwf.emptyCtx cwf.isTerminalEmptyCtx).Tm Γ (ULift.up A)) :
    cwf.toNaturalModelToCwFTmEquiv Δ (cwf.substTy A σ)
      ((cwf.toNaturalModel.toCwF cwf.emptyCtx cwf.isTerminalEmptyCtx).substTm t σ) =
      cwf.substTm (cwf.toNaturalModelToCwFTmEquiv Γ A t) σ := by
  have aux : ∀ (B : cwf.Ty Γ) (b : cwf.Tm Γ B)
      (h : (ULift.up B : ULift.{max w₂ v} (cwf.Ty Γ)) = ULift.up A),
      cwf.toNaturalModelToCwFTmEquiv Δ (cwf.substTy A σ)
        ((cwf.toNaturalModel.toCwF cwf.emptyCtx cwf.isTerminalEmptyCtx).substTm
          (⟨ULift.up ⟨B, b⟩, h⟩ :
            (cwf.toNaturalModel.toCwF cwf.emptyCtx cwf.isTerminalEmptyCtx).Tm Γ (ULift.up A)) σ) =
        cwf.substTm (cwf.toNaturalModelToCwFTmEquiv Γ A ⟨ULift.up ⟨B, b⟩, h⟩) σ := by
    rintro B b h
    have hBA : B = A := congrArg ULift.down h
    subst hBA
    change cwf.castTm rfl (cwf.substTm b σ) = cwf.substTm (cwf.castTm rfl b) σ
    rw [cwf.castTm_rfl, cwf.castTm_rfl]
  exact aux t.val.down.fst t.val.down.snd t.property

/-- Context-extension object in the round trip
`CategoryWithFamilies → NaturalModel → CategoryWithFamilies` at `ULift.up A` coincides with
`cwf.extObj Γ A` (this compares context-extension objects only, not `proj`, `var`, or `cons`;
cf. Awodey 2018, §1, Prop. 2). -/
@[simp] lemma CategoryWithFamilies.toNaturalModelToCwF_extObj
    (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) (Γ : C) (A : cwf.Ty Γ) :
    (cwf.toNaturalModel.toCwF cwf.emptyCtx cwf.isTerminalEmptyCtx).extObj Γ (ULift.up A) =
      cwf.extObj Γ A := by
  let a : cwf.naturalModelTyObj.obj (Opposite.op Γ) := ULift.up A
  change cwf.extObj Γ (uliftYonedaEquiv.{max w₁ w₂} (F := cwf.naturalModelTyObj)
    (uliftYonedaEquiv.{max w₁ w₂}.symm a)).down = cwf.extObj Γ A
  rw [Equiv.apply_symm_apply]

end FromCwF

section FromUniverseCategory

/-- Natural model over `C` induced by a universe category `U : CategoryUniverse C` (the notion of
universe category is due to Voevodsky 2015; Awodey 2018, §2 compares universe categories and
natural models), taking `tyObj := y(U.baseObj)`, `tmObj := y(U.totalObj)`, `tp := y(U.proj)`, and
transporting chosen pullbacks via limit preservation of `uliftYoneda.{w}`.

The chosen terminal object `U.pt` of `CategoryUniverse` is dropped when forming the natural model,
since `NaturalModel` does not bundle a terminal object. -/
@[expose] noncomputable def CategoryUniverse.toNaturalModel {C : Type u} [Category.{v} C]
    (U : CategoryUniverse.{v, u} C) : NaturalModel.{w, v, u} C where
  tyObj := uliftYoneda.{w}.obj U.baseObj
  tmObj := uliftYoneda.{w}.obj U.totalObj
  tp := uliftYoneda.{w}.map U.proj
  pullback Γ A :=
    let f : Γ ⟶ U.baseObj := (ULiftYoneda.fullyFaithful.{w} C).preimage A
    have hf : uliftYoneda.{w}.map f = A := (ULiftYoneda.fullyFaithful.{w} C).map_preimage A
    have hpb : IsPullback (uliftYoneda.{w}.map (U.pullbackSnd f))
        (uliftYoneda.{w}.map (U.pullbackFst f)) (uliftYoneda.{w}.map U.proj) A := by
      simpa only [hf] using (U.isPullback f).flip.map uliftYoneda.{w}
    { ext := U.pullbackObj f
      proj := U.pullbackFst f
      var := uliftYoneda.{w}.map (U.pullbackSnd f)
      w := hpb.w
      isLimit := hpb.isLimit }

/-- The type presheaf of `U.toNaturalModel` is `uliftYoneda.{w}.obj U.baseObj`. -/
@[simp] lemma CategoryUniverse.toNaturalModel_tyObj {C : Type u} [Category.{v} C]
    (U : CategoryUniverse.{v, u} C) :
    (U.toNaturalModel.{w}).tyObj = uliftYoneda.{w}.obj U.baseObj :=
  rfl

/-- The term presheaf of `U.toNaturalModel` is `uliftYoneda.{w}.obj U.totalObj`. -/
@[simp] lemma CategoryUniverse.toNaturalModel_tmObj {C : Type u} [Category.{v} C]
    (U : CategoryUniverse.{v, u} C) :
    (U.toNaturalModel.{w}).tmObj = uliftYoneda.{w}.obj U.totalObj :=
  rfl

/-- The typing projection of `U.toNaturalModel` is `uliftYoneda.{w}.map U.proj`. -/
@[simp] lemma CategoryUniverse.toNaturalModel_tp {C : Type u} [Category.{v} C]
    (U : CategoryUniverse.{v, u} C) :
    (U.toNaturalModel.{w}).tp = uliftYoneda.{w}.map U.proj :=
  rfl

/-- Context extension in `U.toNaturalModel` is the chosen pullback object `U.pullbackObj`. -/
@[simp] lemma CategoryUniverse.toNaturalModel_ext {C : Type u} [Category.{v} C]
    (U : CategoryUniverse.{v, u} C) (Γ : C) (A : (U.toNaturalModel.{w}).Ty Γ) :
    (U.toNaturalModel.{w}).ext Γ A =
      U.pullbackObj ((ULiftYoneda.fullyFaithful.{w} C).preimage A) :=
  rfl

/-- Weakening projection in `U.toNaturalModel` is the chosen first pullback projection
`U.pullbackFst`. -/
@[simp] lemma CategoryUniverse.toNaturalModel_proj {C : Type u} [Category.{v} C]
    (U : CategoryUniverse.{v, u} C) (Γ : C) (A : (U.toNaturalModel.{w}).Ty Γ) :
    (U.toNaturalModel.{w}).proj Γ A =
      U.pullbackFst ((ULiftYoneda.fullyFaithful.{w} C).preimage A) :=
  rfl

/-- Underlying morphism of the generic variable in `U.toNaturalModel` is
`uliftYoneda.{w}.map (U.pullbackSnd _)`. -/
@[simp] lemma CategoryUniverse.toNaturalModel_var_val {C : Type u} [Category.{v} C]
    (U : CategoryUniverse.{v, u} C) (Γ : C) (A : (U.toNaturalModel.{w}).Ty Γ) :
    ((U.toNaturalModel.{w}).var Γ A).val =
      uliftYoneda.{w}.map (U.pullbackSnd ((ULiftYoneda.fullyFaithful.{w} C).preimage A)) :=
  rfl

end FromUniverseCategory

section TerminalModel

/-- Degenerate helper: the terminal natural model over any category `C`, whose type and term
presheaves are both the constant terminal presheaf `(Functor.const Cᵒᵖ).obj PUnit`. Every type
has a unique term, so this model is used only for internal sanity checks. -/
@[expose] def terminalNaturalModel (C : Type u) [Category.{v} C] : NaturalModel.{w, v, u} C where
  tyObj := (Functor.const Cᵒᵖ).obj PUnit.{max w v + 1}
  tmObj := (Functor.const Cᵒᵖ).obj PUnit.{max w v + 1}
  tp := 𝟙 ((Functor.const Cᵒᵖ).obj PUnit.{max w v + 1})
  pullback Γ A :=
    { ext := Γ
      proj := 𝟙 Γ
      var := A
      w := by simp
      isLimit := Limits.PullbackCone.IsLimit.mk (by simp) (fun s ↦ s.snd)
        (fun _ ↦ NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
        (fun _ ↦ by simp)
        (fun _ _ _ hm₂ ↦ by simpa using hm₂) }

end TerminalModel

end PaperLib.CategoryTheory
