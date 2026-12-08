module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Categories with Families

This module defines categories with families (CwFs) over an arbitrary category `C`—introduced by
Dybjer (1996, §2.1) as a variant of Cartmell's *categories with attributes* to give a more direct
link to syntax while avoiding conditional pullback equations (with Seely 1984, Curien 1993, and
Hofmann 1995 as categorical-semantics background on strictness and coherence)—develops the derived
substitution, projection, generic variable, context-extension pairing, context-lifting, and
section calculus, proves the round-trip correspondence with Dybjer's (1996, §2.2) equational
generalized-algebraic-theory presentation (after Cartmell 1986) via
`CategoryWithFamilies.ofDybjer`, `CategoryWithFamilies.ofDybjer_toDybjer`,
`CategoryWithFamilies.liftSub_eq_ext_map`, and `CategoryWithFamilies.liftSub_eq_cons`, and
constructs the canonical set-theoretic realization on `Type u`.

## Main definitions

* `PaperLib.CategoryTheory.CategoryWithFamilies`: a category with families over `C`, comprising a
  terminal empty context `emptyCtx`, type presheaf `ty : Cᵒᵖ ⥤ Type w₁`, term functor
  `tm : ty.Elements ⥤ Type w₂`, context extension functor `ext : ty.Elementsᵒᵖ ⥤ C`, and natural
  comprehension bijection `compEquiv`.
* `PaperLib.CategoryTheory.CategoryWithFamilies.Ty`, `Tm`, `substTy`, `castTm`, `substTm`:
  context-indexed semantic types, terms, type substitution, term transport, and term substitution.
* `PaperLib.CategoryTheory.CategoryWithFamilies.extObj`, `proj`, `var`, `cons`, `liftSub`,
  `secSub`: extended contexts, weakening projections, generic variables, substitution extension,
  functorial context lifting, and section substitutions.
* `PaperLib.CategoryTheory.CategoryWithFamilies.ofDybjer`: constructs a `CategoryWithFamilies`
  directly from Dybjer's (1996, §2.2) equational generalized-algebraic-theory presentation
  `(emptyCtx, isTerminalEmptyCtx, ty, tm, extObj, proj, var, cons, proj_cons, var_cons, comp_cons,
  cons_proj_var)`.
* `PaperLib.CategoryTheory.typesTy`, `typesTm`, `typesExt`, `typesCwF`: the canonical
  set-theoretic CwF structure on `Type u`.

## Main results

* `PaperLib.CategoryTheory.CategoryWithFamilies.substTy_id`, `substTy_comp`, `substTm_id`,
  `substTm_comp`: functoriality laws for type and term substitution.
* `PaperLib.CategoryTheory.CategoryWithFamilies.proj_cons`, `var_cons`, `cons_proj_var`,
  `cons_proj_var_comp`, `comp_cons`, `ext_hom`: comprehension `β`/`η`/naturality equations and
  morphism uniqueness into extended contexts.
* `PaperLib.CategoryTheory.CategoryWithFamilies.liftSub_eq_ext_map`, `liftSub_eq_cons`,
  `liftSub_id`, `liftSub_comp`, `liftSub_proj`, `liftSub_var`, `secSub_proj`, `secSub_var`,
  `secSub_liftSub`: characterization and laws for context lifting and sections.
* `PaperLib.CategoryTheory.CategoryWithFamilies.ofDybjer_proj`, `ofDybjer_var`, `ofDybjer_cons`,
  `ofDybjer_toDybjer`: recovery of Dybjer's comprehension combinators from `ofDybjer` and the
  round-trip equality recovering any `CategoryWithFamilies` from its extracted data.
* `PaperLib.CategoryTheory.typesCwF_proj`, `typesCwF_var`, `typesCwF_cons`, `typesCwF_liftSub`,
  `typesCwF_secSub`: computation lemmas for the comprehension combinators of `typesCwF`.

## Implementation notes

* `CategoryWithFamilies` packages context extension as a functor `ext : ty.Elementsᵒᵖ ⥤ C` and
  comprehension as a natural bijection `compEquiv` (natural in both `Δ : C` and `ΓA : ty.Elements`).
  Both round trips with Dybjer's (1996, §2.2) equational generalized-algebraic-theory presentation
  `(Γ.A, p, q, ⟨-, -⟩)` plus its four equations (after Cartmell 1986) are formalized:
  `CategoryWithFamilies.ofDybjer` builds a full `CategoryWithFamilies` recovering `proj`, `var`,
  and `cons`, `CategoryWithFamilies.ofDybjer_toDybjer` shows that applying `ofDybjer` to the
  extracted data of any `cwf` recovers `cwf` identically, and `liftSub_eq_ext_map` together with
  `liftSub_eq_cons` express `ext.map` on canonical morphisms via `cons`.
* Because Mathlib's `Functor.Elements ty` is covariant over `Cᵒᵖ`, its opposite `ty.Elementsᵒᵖ` is
  the contravariant category of elements `∫ Ty`. Consequently, a presheaf `(∫ Ty)ᵒᵖ ⥤ Type w₂` of
  terms is represented directly as a covariant functor `tm : ty.Elements ⥤ Type w₂`, and context
  extension as `ext : ty.Elementsᵒᵖ ⥤ C`.
* Following Dybjer (1996, §2), `emptyCtx` and `isTerminalEmptyCtx` are included as fields of
  `CategoryWithFamilies` (and are decoupled from the remaining fields).
* Independent universe levels `w₁`, `w₂` allow the set model `typesCwF` on `Type u` to assign
  `Ty Γ = Γ → Type u : Type (u + 1)` and `Tm Γ A = (x : Γ) → A x : Type u`.

## References

* P. Dybjer, *Internal type theory*, in *Types for Proofs and Programs*, Lecture Notes in Computer
  Science **1158**, Springer, Berlin, 1996, §2, pp. 120–134, doi:10.1007/3-540-61780-9_66.
* M. Hofmann, *Syntax and semantics of dependent types*, in *Semantics and Logics of Computation*,
  Publications of the Newton Institute **14**, Cambridge University Press, 1997, §3.1, pp. 79–130,
  doi:10.1017/CBO9780511526619.004.
* J. Cartmell, *Generalised algebraic theories and contextual categories*, Ann. Pure Appl. Logic
  **32** (1986), 209–243, doi:10.1016/0168-0072(86)90053-9.
* R. A. G. Seely, *Locally cartesian closed categories and type theory*, Math. Proc. Cambridge
  Philos. Soc. **95** (1984), 33–48, doi:10.1017/S0305004100061284.
* P.-L. Curien, *Substitution up to isomorphism*, Fund. Inform. **19** (1993), 51–85,
  doi:10.3233/fi-1993-191-204.
* M. Hofmann, *On the interpretation of type theory in locally cartesian closed categories*, in
  *Computer Science Logic (CSL '94)*, Lecture Notes in Computer Science **933**, Springer, Berlin,
  1995, pp. 427–441, doi:10.1007/BFb0022273.
* B. Jacobs, *Categorical Logic and Type Theory*, Studies in Logic and the Foundations of
  Mathematics **141**, Elsevier, Amsterdam, 1999, ISBN 978-0-444-50170-7 (background on
  comprehension categories and fibred categorical semantics of dependent type theory).
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

/-- A category with families (CwF) over a category `C`, packaged with a functorial context
extension `ext : ty.Elementsᵒᵖ ⥤ C` and a natural comprehension bijection `compEquiv`
(corresponding to Dybjer's 1996, §2.2 equational generalized-algebraic-theory presentation; see
`CategoryWithFamilies.ofDybjer`, `CategoryWithFamilies.ofDybjer_toDybjer`, and
`CategoryWithFamilies.liftSub_eq_cons`).

Since Mathlib's `Functor.Elements ty` is covariant over `Cᵒᵖ`, its opposite `ty.Elementsᵒᵖ` is
the contravariant category of elements `∫ Ty`, so a presheaf `(∫ Ty)ᵒᵖ ⥤ Type w₂` of terms is
represented directly as a functor `tm : ty.Elements ⥤ Type w₂` and context extension as a functor
`ext : ty.Elementsᵒᵖ ⥤ C`. -/
structure CategoryWithFamilies.{w₁, w₂, v, u} (C : Type u) [Category.{v} C] :
    Type (max u v (w₁ + 1) (w₂ + 1)) where
  /-- The empty context, which is terminal in `C`. -/
  emptyCtx : C
  /-- Proof that `emptyCtx` is terminal in `C`. -/
  isTerminalEmptyCtx : Limits.IsTerminal emptyCtx
  /-- The presheaf of semantic types `Γ ↦ Ty Γ`. -/
  ty : Cᵒᵖ ⥤ Type w₁
  /-- The term functor `(Γ, A) ↦ Tm (Γ, A)` (a presheaf on `ty.Elementsᵒᵖ`). -/
  tm : ty.Elements ⥤ Type w₂
  /-- The context extension functor `(Γ, A) ↦ Γ.A`. -/
  ext : ty.Elementsᵒᵖ ⥤ C
  /-- Comprehension equivalence `Hom(Δ, Γ.A) ≃ Σ γ : Hom(Δ, Γ), Tm(Δ, A · γ)`. -/
  compEquiv (Δ : C) (ΓA : ty.Elements) :
    (Δ ⟶ ext.obj (Opposite.op ΓA)) ≃
      Σ γ : Δ ⟶ ΓA.obj.unop, tm.obj (Functor.elementsMk ty (Opposite.op Δ) (ty.map γ.op ΓA.val))
  /-- Left naturality of `compEquiv` with respect to morphisms `δ : Δ' ⟶ Δ`. -/
  compEquiv_naturality_left {Δ' Δ : C} (ΓA : ty.Elements) (δ : Δ' ⟶ Δ)
      (σ : Δ ⟶ ext.obj (Opposite.op ΓA)) :
    compEquiv Δ' ΓA (δ ≫ σ) =
      ⟨δ ≫ (compEquiv Δ ΓA σ).fst,
        tm.map (Functor.Elements.homMk (x := Functor.elementsMk ty (Opposite.op Δ)
            (ty.map (compEquiv Δ ΓA σ).fst.op ΓA.val))
          (y := Functor.elementsMk ty (Opposite.op Δ')
            (ty.map (δ ≫ (compEquiv Δ ΓA σ).fst).op ΓA.val))
          δ.op ((ConcreteCategory.congr_hom
            (ty.map_comp (compEquiv Δ ΓA σ).fst.op δ.op) ΓA.val).symm.trans
            (congrArg (fun f ↦ ty.map f ΓA.val) op_comp.symm)))
          (compEquiv Δ ΓA σ).snd⟩
  /-- Right naturality of `compEquiv` with respect to morphisms `φ : ΓA ⟶ ΓA'` in
  `ty.Elements`. -/
  compEquiv_naturality_right (Δ : C) {ΓA ΓA' : ty.Elements} (φ : ΓA ⟶ ΓA')
      (σ : Δ ⟶ ext.obj (Opposite.op ΓA')) :
    compEquiv Δ ΓA (σ ≫ ext.map φ.op) =
      ⟨(compEquiv Δ ΓA' σ).fst ≫ φ.hom.unop,
        tm.map (Functor.Elements.homMk (x := Functor.elementsMk ty (Opposite.op Δ)
            (ty.map (compEquiv Δ ΓA' σ).fst.op ΓA'.val))
          (y := Functor.elementsMk ty (Opposite.op Δ)
            (ty.map ((compEquiv Δ ΓA' σ).fst ≫ φ.hom.unop).op ΓA.val))
          (𝟙 (Opposite.op Δ)) ((ConcreteCategory.congr_hom (ty.map_id (Opposite.op Δ)) _).trans
            ((congrArg (ty.map (compEquiv Δ ΓA' σ).fst.op) φ.map_val.symm).trans
              ((ConcreteCategory.congr_hom (ty.map_comp φ.hom (compEquiv Δ ΓA' σ).fst.op)
                ΓA.val).symm.trans (congrArg (fun f ↦ ty.map f ΓA.val)
                ((congrArg (· ≫ (compEquiv Δ ΓA' σ).fst.op)
                  (Quiver.Hom.op_unop φ.hom).symm).trans op_comp.symm))))))
          (compEquiv Δ ΓA' σ).snd⟩

universe w₁ w₂ v u

private def tmMap {C : Type u} [Category.{v} C] {ty : Cᵒᵖ ⥤ Type w₁} (tm : ty.Elements ⥤ Type w₂)
    {Γ Δ : C} {A : ty.obj (Opposite.op Γ)} {B : ty.obj (Opposite.op Δ)} (f : Δ ⟶ Γ)
    (hf : ty.map f.op A = B) (t : tm.obj (Functor.elementsMk ty (Opposite.op Γ) A)) :
    tm.obj (Functor.elementsMk ty (Opposite.op Δ) B) :=
  tm.map (Functor.Elements.homMk (x := Functor.elementsMk ty (Opposite.op Γ) A)
    (y := Functor.elementsMk ty (Opposite.op Δ) B) f.op hf) t

private lemma tmMap_heq {C : Type u} [Category.{v} C] {ty : Cᵒᵖ ⥤ Type w₁}
    (tm : ty.Elements ⥤ Type w₂) {Γ Δ : C} {A : ty.obj (Opposite.op Γ)}
    {B₁ B₂ : ty.obj (Opposite.op Δ)} (f₁ f₂ : Δ ⟶ Γ) (hf : f₁ = f₂) (hB : B₁ = B₂)
    (hf₁ : ty.map f₁.op A = B₁) (hf₂ : ty.map f₂.op A = B₂)
    (t : tm.obj (Functor.elementsMk ty (Opposite.op Γ) A)) :
    HEq (tmMap tm f₁ hf₁ t) (tmMap tm f₂ hf₂ t) := by
  subst hf hB
  rfl

private lemma tmMap_id {C : Type u} [Category.{v} C] {ty : Cᵒᵖ ⥤ Type w₁}
    (tm : ty.Elements ⥤ Type w₂) {Γ : C} {A B : ty.obj (Opposite.op Γ)}
    (hf : ty.map (𝟙 Γ).op A = B) (t : tm.obj (Functor.elementsMk ty (Opposite.op Γ) A)) :
    HEq (tmMap tm (𝟙 Γ) hf t) t := by
  have hB : A = B := by
    rw [← hf]
    exact (ConcreteCategory.congr_hom (ty.map_id (Opposite.op Γ)) A).symm
  subst hB
  refine heq_of_eq ?_
  have hid : Functor.Elements.homMk (x := Functor.elementsMk ty (Opposite.op Γ) A)
      (y := Functor.elementsMk ty (Opposite.op Γ) A) (𝟙 Γ).op hf = 𝟙 _ :=
    Functor.Elements.hom_ext rfl
  change tm.map _ t = t
  rw [hid, Functor.map_id]
  rfl

private lemma tmMap_comp {C : Type u} [Category.{v} C] {ty : Cᵒᵖ ⥤ Type w₁}
    (tm : ty.Elements ⥤ Type w₂) {Θ Δ Γ : C} {A : ty.obj (Opposite.op Γ)}
    {B : ty.obj (Opposite.op Δ)} {D : ty.obj (Opposite.op Θ)} (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ)
    (hγ : ty.map γ.op A = B) (hδ : ty.map δ.op B = D) (hδγ : ty.map (δ ≫ γ).op A = D)
    (t : tm.obj (Functor.elementsMk ty (Opposite.op Γ) A)) :
    tmMap tm δ hδ (tmMap tm γ hγ t) = tmMap tm (δ ≫ γ) hδγ t := by
  dsimp [tmMap]
  change (tm.map _ ≫ tm.map _) t = tm.map _ t
  rw [← Functor.map_comp]
  congr 1

private lemma ty_map_comp_op {C : Type u} [Category.{v} C] {ty : Cᵒᵖ ⥤ Type w₁} {Θ Δ Γ : C}
    (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ) (A : ty.obj (Opposite.op Γ)) :
    ty.map δ.op (ty.map γ.op A) = ty.map (δ ≫ γ).op A := by
  rw [op_comp, Functor.map_comp, types_comp_apply]

private lemma ty_map_id_map_val {C : Type u} [Category.{v} C] {ty : Cᵒᵖ ⥤ Type w₁}
    {ΓA ΓA' : ty.Elements} (φ : ΓA ⟶ ΓA') {E : C} (p : E ⟶ ΓA'.obj.unop) :
    ty.map (𝟙 E).op (ty.map p.op ΓA'.val) = ty.map (p ≫ φ.hom.unop).op ΓA.val := by
  rw [← ty_map_comp_op, Quiver.Hom.op_unop, φ.map_val]
  exact ConcreteCategory.congr_hom (ty.map_id (Opposite.op E)) _

private lemma tmMap_comp_id_right {C : Type u} [Category.{v} C] {ty : Cᵒᵖ ⥤ Type w₁}
    (tm : ty.Elements ⥤ Type w₂) {Δ Γ : C} {A B : ty.obj (Opposite.op Γ)}
    {D₁ D₂ : ty.obj (Opposite.op Δ)} (f : Δ ⟶ Γ) (hid : ty.map (𝟙 Γ).op A = B)
    (hf₁ : ty.map f.op B = D₁) (hf₂ : ty.map f.op A = D₂) (hD : D₁ = D₂)
    (t : tm.obj (Functor.elementsMk ty (Opposite.op Γ) A)) :
    HEq (tmMap tm f hf₁ (tmMap tm (𝟙 Γ) hid t)) (tmMap tm f hf₂ t) := by
  have hcomp := tmMap_comp tm f (𝟙 Γ) hid hf₁ (by rw [Category.comp_id, hf₂, ← hD]) t
  exact (heq_of_eq hcomp).trans (tmMap_heq tm (f ≫ 𝟙 Γ) f (Category.comp_id f) hD _ hf₂ t)

private lemma tmMap_id_comp_left {C : Type u} [Category.{v} C] {ty : Cᵒᵖ ⥤ Type w₁}
    (tm : ty.Elements ⥤ Type w₂) {Δ Γ : C} {A : ty.obj (Opposite.op Γ)}
    {B D₁ D₂ : ty.obj (Opposite.op Δ)} (f : Δ ⟶ Γ) (hf₁ : ty.map f.op A = B)
    (hid : ty.map (𝟙 Δ).op B = D₁) (hf₂ : ty.map f.op A = D₂) (hD : D₁ = D₂)
    (t : tm.obj (Functor.elementsMk ty (Opposite.op Γ) A)) :
    HEq (tmMap tm (𝟙 Δ) hid (tmMap tm f hf₁ t)) (tmMap tm f hf₂ t) := by
  have hcomp := tmMap_comp tm (𝟙 Δ) f hf₁ hid (by rw [Category.id_comp, hf₂, ← hD]) t
  exact (heq_of_eq hcomp).trans (tmMap_heq tm (𝟙 Δ ≫ f) f (Category.id_comp f) hD _ hf₂ t)

namespace CategoryWithFamilies

section API

variable {C : Type u} [Category.{v} C] (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C)

/-- Types in context `Γ : C`. -/
abbrev Ty (Γ : C) : Type w₁ := cwf.ty.obj (Opposite.op Γ)

/-- Terms of type `A : cwf.Ty Γ` in context `Γ : C`. -/
abbrev Tm (Γ : C) (A : cwf.Ty Γ) : Type w₂ :=
  cwf.tm.obj (Functor.elementsMk cwf.ty (Opposite.op Γ) A)

/-- Type substitution `A[γ]` along a context morphism `γ : Δ ⟶ Γ`. -/
abbrev substTy {Δ Γ : C} (A : cwf.Ty Γ) (γ : Δ ⟶ Γ) : cwf.Ty Δ := cwf.ty.map γ.op A

/-- Transport a term across an equality of types in the same context. -/
def castTm {Γ : C} {A B : cwf.Ty Γ} (h : A = B) (t : cwf.Tm Γ A) : cwf.Tm Γ B := h ▸ t

/-- Transporting a term along `rfl` is the identity. -/
@[simp, grind =] lemma castTm_rfl {Γ : C} {A : cwf.Ty Γ} (t : cwf.Tm Γ A) :
    cwf.castTm rfl t = t := by rfl

/-- Transporting a term along two consecutive type equalities composes by transitivity. -/
@[simp, grind =] lemma castTm_trans {Γ : C} {A B D : cwf.Ty Γ} (h₁ : A = B) (h₂ : B = D)
    (t : cwf.Tm Γ A) : cwf.castTm h₂ (cwf.castTm h₁ t) = cwf.castTm (h₁.trans h₂) t := by
  subst h₁ h₂
  rfl

/-- Term substitution `t[γ]` along a context morphism `γ : Δ ⟶ Γ`. -/
@[expose] def substTm {Δ Γ : C} {A : cwf.Ty Γ} (t : cwf.Tm Γ A) (γ : Δ ⟶ Γ) :
    cwf.Tm Δ (cwf.substTy A γ) :=
  cwf.tm.map (Functor.Elements.homMk (x := Functor.elementsMk cwf.ty (Opposite.op Γ) A)
    (y := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ)) γ.op rfl) t

/-- Identity substitution acts trivially on semantic types. -/
@[simp, grind =] lemma substTy_id {Γ : C} (A : cwf.Ty Γ) : cwf.substTy A (𝟙 Γ) = A :=
  ConcreteCategory.congr_hom (cwf.ty.map_id (Opposite.op Γ)) A

/-- Type substitution is contravariantly functorial in context morphisms. -/
@[simp, grind =] lemma substTy_comp {Θ Δ Γ : C} (A : cwf.Ty Γ) (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ) :
    cwf.substTy A (δ ≫ γ) = cwf.substTy (cwf.substTy A γ) δ :=
  ConcreteCategory.congr_hom (cwf.ty.map_comp γ.op δ.op) A

/-- A heterogeneous equality between terms over equal types yields a `castTm` equality. -/
lemma castTm_eq_of_heq {Γ : C} {A B : cwf.Ty Γ} (h : A = B) {t : cwf.Tm Γ A}
    {u : cwf.Tm Γ B} (hheq : HEq t u) : cwf.castTm h t = u := by
  subst h
  exact eq_of_heq hheq

/-- A term is heterogeneously equal to its `castTm` transport along any type equality. -/
lemma heq_castTm {Γ : C} {A B : cwf.Ty Γ} (h : A = B) (t : cwf.Tm Γ A) :
    HEq t (cwf.castTm h t) := by
  subst h
  rfl

/-- Identity substitution acts trivially on semantic terms (up to `castTm`). -/
@[simp, grind =] lemma substTm_id {Γ : C} {A : cwf.Ty Γ} (t : cwf.Tm Γ A) :
    cwf.castTm (cwf.substTy_id A) (cwf.substTm t (𝟙 Γ)) = t :=
  cwf.castTm_eq_of_heq _ (tmMap_id cwf.tm rfl t)

/-- Term substitution is contravariantly functorial in context morphisms (up to `castTm`). -/
lemma substTm_comp {Θ Δ Γ : C} {A : cwf.Ty Γ} (t : cwf.Tm Γ A) (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ) :
    cwf.castTm (cwf.substTy_comp A δ γ) (cwf.substTm t (δ ≫ γ)) =
      cwf.substTm (cwf.substTm t γ) δ :=
  cwf.castTm_eq_of_heq _
    ((tmMap_heq cwf.tm (δ ≫ γ) (δ ≫ γ) rfl (cwf.substTy_comp A δ γ) rfl _ t).trans
      (heq_of_eq (tmMap_comp cwf.tm δ γ rfl rfl (cwf.substTy_comp A δ γ) t).symm))

/-- Extended context `Γ.A`. -/
abbrev extObj (Γ : C) (A : cwf.Ty Γ) : C :=
  cwf.ext.obj (Opposite.op (Functor.elementsMk cwf.ty (Opposite.op Γ) A))

/-- Canonical weakening projection `p : Γ.A ⟶ Γ`. -/
def proj (Γ : C) (A : cwf.Ty Γ) : cwf.extObj Γ A ⟶ Γ :=
  (cwf.compEquiv (cwf.extObj Γ A) (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (𝟙 _)).fst

/-- Generic variable term `q : Tm (Γ.A) (A[p])`. -/
def var (Γ : C) (A : cwf.Ty Γ) : cwf.Tm (cwf.extObj Γ A) (cwf.substTy A (cwf.proj Γ A)) :=
  (cwf.compEquiv (cwf.extObj Γ A) (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (𝟙 _)).snd

/-- Substitution extension `⟨γ, t⟩ : Δ ⟶ Γ.A`. -/
def cons {Δ Γ : C} {A : cwf.Ty Γ} (γ : Δ ⟶ Γ) (t : cwf.Tm Δ (cwf.substTy A γ)) :
    Δ ⟶ cwf.extObj Γ A :=
  (cwf.compEquiv Δ (Functor.elementsMk cwf.ty (Opposite.op Γ) A)).symm ⟨γ, t⟩

/-- Applying `compEquiv` to `cons γ t` recovers the pair `⟨γ, t⟩`. -/
@[simp, grind =] lemma compEquiv_cons {Δ Γ : C} {A : cwf.Ty Γ} (γ : Δ ⟶ Γ)
    (t : cwf.Tm Δ (cwf.substTy A γ)) :
    cwf.compEquiv Δ (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (cwf.cons γ t) = ⟨γ, t⟩ :=
  (cwf.compEquiv Δ (Functor.elementsMk cwf.ty (Opposite.op Γ) A)).apply_symm_apply ⟨γ, t⟩

/-- First comprehension `β`-law: `⟨γ, t⟩ ≫ p = γ`. -/
@[simp, grind =] lemma proj_cons {Δ Γ : C} {A : cwf.Ty Γ} (γ : Δ ⟶ Γ)
    (t : cwf.Tm Δ (cwf.substTy A γ)) : cwf.cons γ t ≫ cwf.proj Γ A = γ := by
  have hnat := cwf.compEquiv_naturality_left
    (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (cwf.cons γ t) (𝟙 _)
  rw [Category.comp_id, cwf.compEquiv_cons] at hnat
  exact congrArg Sigma.fst hnat.symm

/-- Second comprehension `β`-law: `q[⟨γ, t⟩] = t` (up to `castTm`). -/
lemma var_cons {Δ Γ : C} {A : cwf.Ty Γ} (γ : Δ ⟶ Γ) (t : cwf.Tm Δ (cwf.substTy A γ)) :
    cwf.castTm
      ((cwf.substTy_comp A (cwf.cons γ t) (cwf.proj Γ A)).symm.trans
        (congrArg (cwf.substTy A) (cwf.proj_cons γ t)))
      (cwf.substTm (cwf.var Γ A) (cwf.cons γ t)) = t := by
  have hnat := cwf.compEquiv_naturality_left
    (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (cwf.cons γ t) (𝟙 _)
  rw [Category.comp_id, cwf.compEquiv_cons] at hnat
  exact cwf.castTm_eq_of_heq _
    ((tmMap_heq cwf.tm (cwf.cons γ t) (cwf.cons γ t) rfl
      (cwf.substTy_comp A (cwf.cons γ t) (cwf.proj Γ A)).symm rfl _ (cwf.var Γ A)).trans
      (Sigma.ext_iff.mp hnat).right.symm)

/-- Comprehension `η`-law at the identity: `⟨p, q⟩ = 𝟙 (Γ.A)`. -/
@[simp, grind =] lemma cons_proj_var (Γ : C) (A : cwf.Ty Γ) :
    cwf.cons (cwf.proj Γ A) (cwf.var Γ A) = 𝟙 (cwf.extObj Γ A) :=
  (cwf.compEquiv (cwf.extObj Γ A) (Functor.elementsMk cwf.ty (Opposite.op Γ) A)).symm_apply_apply
    (𝟙 _)

/-- Naturality of substitution extension: `δ ≫ ⟨γ, t⟩ = ⟨δ ≫ γ, t[δ]⟩`. -/
lemma comp_cons {Θ Δ Γ : C} {A : cwf.Ty Γ} (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ)
    (t : cwf.Tm Δ (cwf.substTy A γ)) :
    δ ≫ cwf.cons γ t = cwf.cons (δ ≫ γ) (cwf.castTm (cwf.substTy_comp A δ γ).symm
      (cwf.substTm t δ)) := by
  apply (cwf.compEquiv Θ (Functor.elementsMk cwf.ty (Opposite.op Γ) A)).injective
  rw [cwf.compEquiv_cons, cwf.compEquiv_naturality_left]
  have aux : ∀ (p : Σ γ' : Δ ⟶ Γ, cwf.Tm Δ (cwf.substTy A γ')), p = ⟨γ, t⟩ →
      (⟨δ ≫ p.fst, tmMap cwf.tm δ (cwf.substTy_comp A δ p.fst).symm p.snd⟩ :
        Σ γ'' : Θ ⟶ Γ, cwf.Tm Θ (cwf.substTy A γ'')) =
      ⟨δ ≫ γ, cwf.castTm (cwf.substTy_comp A δ γ).symm (cwf.substTm t δ)⟩ := by
    rintro p rfl
    refine Sigma.ext rfl ?_
    exact (tmMap_heq cwf.tm δ δ rfl (cwf.substTy_comp A δ γ) _ rfl t).trans
      (cwf.heq_castTm (cwf.substTy_comp A δ γ).symm (cwf.substTm t δ))
  exact aux _ (cwf.compEquiv_cons γ t)

/-- Lifting of a context morphism `γ : Δ ⟶ Γ` across a type `A : Ty Γ`,
`γ^+ : Δ.(A[γ]) ⟶ Γ.A`. -/
def liftSub {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) :
    cwf.extObj Δ (cwf.substTy A γ) ⟶ cwf.extObj Γ A :=
  cwf.ext.map (Functor.Elements.homMk (x := Functor.elementsMk cwf.ty (Opposite.op Γ) A)
    (y := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ)) γ.op rfl).op

/-- Context lifting `liftSub γ A` is the action of `cwf.ext.map` on `homMk γ.op rfl`. -/
lemma liftSub_eq_ext_map {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) :
    cwf.liftSub γ A = cwf.ext.map (Functor.Elements.homMk γ.op rfl).op := by
  rfl

private lemma elements_eqToHom_hom {ty : Cᵒᵖ ⥤ Type w₁} {E₁ E₂ : ty.Elements} (h : E₁ = E₂) :
    (eqToHom h).hom = eqToHom (congrArg Functor.Elements.obj h) := by
  subst h
  rfl

/-- Identity law for context lifting `liftSub`. -/
lemma liftSub_id {Γ : C} (A : cwf.Ty Γ) :
    cwf.liftSub (𝟙 Γ) A =
      cwf.ext.map (eqToHom (congrArg (fun B ↦ Functor.elementsMk cwf.ty (Opposite.op Γ) B)
        (cwf.substTy_id A).symm)).op := by
  dsimp [liftSub]
  congr 2
  apply Functor.Elements.hom_ext
  rw [elements_eqToHom_hom]
  rfl

/-- Functorial composition law for context lifting `liftSub`. -/
lemma liftSub_comp {Θ Δ Γ : C} (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) :
    cwf.liftSub (δ ≫ γ) A =
      cwf.ext.map (eqToHom (congrArg (fun B ↦ Functor.elementsMk cwf.ty (Opposite.op Θ) B)
        (cwf.substTy_comp A δ γ).symm)).op ≫
      cwf.liftSub δ (cwf.substTy A γ) ≫ cwf.liftSub γ A := by
  dsimp [liftSub]
  rw [← cwf.ext.map_comp, ← cwf.ext.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply Functor.Elements.hom_ext
  simp [elements_eqToHom_hom]

/-- Commutation of context lifting with weakening projections: `γ^+ ≫ p = p ≫ γ`. -/
lemma liftSub_proj {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) :
    cwf.liftSub γ A ≫ cwf.proj Γ A = cwf.proj Δ (cwf.substTy A γ) ≫ γ := by
  have hnat := cwf.compEquiv_naturality_right (cwf.extObj Δ (cwf.substTy A γ))
    (Functor.Elements.homMk (x := Functor.elementsMk cwf.ty (Opposite.op Γ) A)
      (y := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ)) γ.op rfl) (𝟙 _)
  rw [Category.id_comp] at hnat
  exact (congrArg Sigma.fst (cwf.compEquiv_naturality_left
    (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (cwf.liftSub γ A) (𝟙 _))).symm.trans
    (by simpa [proj, liftSub] using congrArg Sigma.fst hnat)

/-- Section substitution `⟨𝟙 Γ, a⟩ : Γ ⟶ Γ.A` associated to a term `a : Tm Γ A`. -/
def secSub {Γ : C} {A : cwf.Ty Γ} (a : cwf.Tm Γ A) : Γ ⟶ cwf.extObj Γ A :=
  cwf.cons (𝟙 Γ) (cwf.castTm (cwf.substTy_id A).symm a)

/-- Composing a section substitution with the weakening projection yields the identity. -/
@[simp, grind =] lemma secSub_proj {Γ : C} {A : cwf.Ty Γ} (a : cwf.Tm Γ A) :
    cwf.secSub a ≫ cwf.proj Γ A = 𝟙 Γ := cwf.proj_cons (𝟙 Γ) _

/-- Two morphisms into `cwf.extObj Γ A` coincide whenever their projections and substituted
generic variables agree. -/
lemma ext_hom {Δ Γ : C} {A : cwf.Ty Γ} {f g : Δ ⟶ cwf.extObj Γ A}
    (hproj : f ≫ cwf.proj Γ A = g ≫ cwf.proj Γ A)
    (hvar : HEq (cwf.substTm (cwf.var Γ A) f) (cwf.substTm (cwf.var Γ A) g)) :
    f = g := by
  apply (cwf.compEquiv Δ (Functor.elementsMk cwf.ty (Opposite.op Γ) A)).injective
  have hf := cwf.compEquiv_naturality_left (Functor.elementsMk cwf.ty (Opposite.op Γ) A) f (𝟙 _)
  have hg := cwf.compEquiv_naturality_left (Functor.elementsMk cwf.ty (Opposite.op Γ) A) g (𝟙 _)
  rw [Category.comp_id] at hf hg
  rw [hf, hg]
  refine Sigma.ext hproj ?_
  have heq₁ := tmMap_heq cwf.tm f f rfl (cwf.substTy_comp A f (cwf.proj Γ A)).symm rfl
    (cwf.substTy_comp A f (cwf.proj Γ A)).symm (cwf.var Γ A)
  have heq₂ := tmMap_heq cwf.tm g g rfl (cwf.substTy_comp A g (cwf.proj Γ A)).symm rfl
    (cwf.substTy_comp A g (cwf.proj Γ A)).symm (cwf.var Γ A)
  exact heq₁.symm.trans (hvar.trans heq₂)

/-- General comprehension `η`-law: every morphism `f : Δ ⟶ cwf.extObj Γ A` factors as
`⟨f ≫ p, q[f]⟩`. -/
lemma cons_proj_var_comp {Δ Γ : C} {A : cwf.Ty Γ} (f : Δ ⟶ cwf.extObj Γ A) :
    cwf.cons (f ≫ cwf.proj Γ A)
      (cwf.castTm (cwf.substTy_comp A f (cwf.proj Γ A)).symm
        (cwf.substTm (cwf.var Γ A) f)) = f :=
  cwf.ext_hom (cwf.proj_cons _ _)
    (((cwf.heq_castTm _ _).trans (heq_of_eq (cwf.var_cons _ _))).trans (cwf.heq_castTm _ _).symm)

/-- Substituting the generic variable along a section `secSub a` recovers `a`. -/
lemma secSub_var {Γ : C} {A : cwf.Ty Γ} (a : cwf.Tm Γ A) :
    cwf.castTm
      (((cwf.substTy_comp A (cwf.secSub a) (cwf.proj Γ A)).symm.trans
        (congrArg (cwf.substTy A) (cwf.secSub_proj a))).trans (cwf.substTy_id A))
      (cwf.substTm (cwf.var Γ A) (cwf.secSub a)) = a :=
  cwf.castTm_eq_of_heq _ (((cwf.heq_castTm _ _).trans
    (heq_of_eq (cwf.var_cons (𝟙 Γ) (cwf.castTm (cwf.substTy_id A).symm a)))).trans
    (cwf.heq_castTm _ _).symm)

/-- Substituting the generic variable along `liftSub γ A` yields the generic variable over
`A[γ]`. -/
lemma liftSub_var {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) :
    cwf.castTm
      (((cwf.substTy_comp A (cwf.liftSub γ A) (cwf.proj Γ A)).symm.trans
        (congrArg (cwf.substTy A) (cwf.liftSub_proj γ A))).trans
        (cwf.substTy_comp A (cwf.proj Δ (cwf.substTy A γ)) γ))
      (cwf.substTm (cwf.var Γ A) (cwf.liftSub γ A)) = cwf.var Δ (cwf.substTy A γ) := by
  have hnatR := cwf.compEquiv_naturality_right (cwf.extObj Δ (cwf.substTy A γ))
    (Functor.Elements.homMk (x := Functor.elementsMk cwf.ty (Opposite.op Γ) A)
      (y := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ)) γ.op rfl) (𝟙 _)
  have hnatL := cwf.compEquiv_naturality_left
    (Functor.elementsMk cwf.ty (Opposite.op Γ) A) (cwf.liftSub γ A) (𝟙 _)
  rw [Category.id_comp] at hnatR
  rw [Category.comp_id] at hnatL
  refine cwf.castTm_eq_of_heq _
    ((tmMap_heq cwf.tm (cwf.liftSub γ A) (cwf.liftSub γ A) rfl
      (cwf.substTy_comp A (cwf.liftSub γ A) (cwf.proj Γ A)).symm rfl
      (cwf.substTy_comp A (cwf.liftSub γ A) (cwf.proj Γ A)).symm (cwf.var Γ A)).trans
      ((Sigma.ext_iff.mp (hnatL.symm.trans hnatR)).right.trans
        (tmMap_id cwf.tm (ty_map_id_map_val (Functor.Elements.homMk
          (x := Functor.elementsMk cwf.ty (Opposite.op Γ) A)
          (y := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.substTy A γ)) γ.op rfl)
          (cwf.proj Δ (cwf.substTy A γ))) (cwf.var Δ (cwf.substTy A γ)))))

/-- Context lifting `liftSub γ A` is uniquely determined by Dybjer's pairing combinator as
`⟨p ≫ γ, castTm _ q⟩` (combining with `liftSub_eq_ext_map` expresses `ext.map` on canonical
morphisms via `cons`). -/
lemma liftSub_eq_cons {Δ Γ : C} (γ : Δ ⟶ Γ) (A : cwf.Ty Γ) :
    cwf.liftSub γ A =
      cwf.cons (cwf.proj Δ (cwf.substTy A γ) ≫ γ)
        (cwf.castTm (cwf.substTy_comp A (cwf.proj Δ (cwf.substTy A γ)) γ).symm
          (cwf.var Δ (cwf.substTy A γ))) :=
  cwf.ext_hom (by rw [cwf.liftSub_proj, cwf.proj_cons])
    (((cwf.heq_castTm _ _).trans (heq_of_eq (cwf.liftSub_var γ A))).trans
      (((cwf.heq_castTm _ _).trans (heq_of_eq (cwf.var_cons _ _))).trans
        (cwf.heq_castTm _ _).symm).symm)

private lemma heq_substTm_of_heq {Δ Γ : C} {A₁ A₂ : cwf.Ty Γ} (hA : A₁ = A₂)
    {t₁ : cwf.Tm Γ A₁} {t₂ : cwf.Tm Γ A₂} (ht : HEq t₁ t₂) (γ : Δ ⟶ Γ) :
    HEq (cwf.substTm t₁ γ) (cwf.substTm t₂ γ) := by
  subst hA
  cases eq_of_heq ht
  rfl

private lemma substTm_comp_heq {Θ Δ Γ : C} {A : cwf.Ty Γ} (t : cwf.Tm Γ A)
    (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ) :
    HEq (cwf.substTm t (δ ≫ γ)) (cwf.substTm (cwf.substTm t γ) δ) :=
  (cwf.heq_castTm (cwf.substTy_comp A δ γ) _).trans (heq_of_eq (cwf.substTm_comp t δ γ))

/-- Naturality of section substitutions with respect to context lifting:
`secSub (a[γ]) ≫ γ^+ = γ ≫ secSub a`. -/
lemma secSub_liftSub {Δ Γ : C} (γ : Δ ⟶ Γ) {A : cwf.Ty Γ} (a : cwf.Tm Γ A) :
    cwf.secSub (cwf.substTm a γ) ≫ cwf.liftSub γ A = γ ≫ cwf.secSub a := by
  refine cwf.ext_hom ?_ ?_
  · rw [Category.assoc, cwf.liftSub_proj, ← Category.assoc, cwf.secSub_proj, Category.id_comp,
      Category.assoc, cwf.secSub_proj, Category.comp_id]
  · have hL := (cwf.substTm_comp_heq (cwf.var Γ A) (cwf.secSub (cwf.substTm a γ))
        (cwf.liftSub γ A)).trans
      ((cwf.heq_substTm_of_heq (by rw [← cwf.substTy_comp, cwf.liftSub_proj, cwf.substTy_comp])
        ((cwf.heq_castTm _ _).trans (heq_of_eq (cwf.liftSub_var γ A))) _).trans
      ((cwf.heq_castTm _ _).trans (heq_of_eq (cwf.secSub_var (cwf.substTm a γ)))))
    have hR := (cwf.substTm_comp_heq (cwf.var Γ A) γ (cwf.secSub a)).trans
      (cwf.heq_substTm_of_heq (by rw [← cwf.substTy_comp, cwf.secSub_proj, cwf.substTy_id])
        ((cwf.heq_castTm _ _).trans (heq_of_eq (cwf.secSub_var a))) γ)
    exact hL.trans hR.symm

end API

end CategoryWithFamilies

section OfDybjer

variable {C : Type u} [Category.{v} C]
  (emptyCtx : C) (isTerminalEmptyCtx : Limits.IsTerminal emptyCtx)
  (ty : Cᵒᵖ ⥤ Type w₁) (tm : ty.Elements ⥤ Type w₂)
  (extObj : (Γ : C) → ty.obj (Opposite.op Γ) → C)
  (proj : (Γ : C) → (A : ty.obj (Opposite.op Γ)) → (extObj Γ A ⟶ Γ))
  (var : (Γ : C) → (A : ty.obj (Opposite.op Γ)) →
    tm.obj (Functor.elementsMk ty (Opposite.op (extObj Γ A)) (ty.map (proj Γ A).op A)))
  (cons : {Δ Γ : C} → {A : ty.obj (Opposite.op Γ)} → (γ : Δ ⟶ Γ) →
    tm.obj (Functor.elementsMk ty (Opposite.op Δ) (ty.map γ.op A)) → (Δ ⟶ extObj Γ A))
  (proj_cons : ∀ {Δ Γ : C} {A : ty.obj (Opposite.op Γ)} (γ : Δ ⟶ Γ)
    (t : tm.obj (Functor.elementsMk ty (Opposite.op Δ) (ty.map γ.op A))),
    cons γ t ≫ proj Γ A = γ)
  (var_cons : ∀ {Δ Γ : C} {A : ty.obj (Opposite.op Γ)} (γ : Δ ⟶ Γ)
    (t : tm.obj (Functor.elementsMk ty (Opposite.op Δ) (ty.map γ.op A))),
    tm.map (Functor.Elements.homMk
      (x := Functor.elementsMk ty (Opposite.op (extObj Γ A)) (ty.map (proj Γ A).op A))
      (y := Functor.elementsMk ty (Opposite.op Δ) (ty.map γ.op A))
      (cons γ t).op
      ((ConcreteCategory.congr_hom (ty.map_comp (proj Γ A).op (cons γ t).op) A).symm.trans
        (congrArg (fun f ↦ ty.map f A)
          (op_comp.symm.trans (congrArg Quiver.Hom.op (proj_cons γ t))))))
      (var Γ A) = t)
  (comp_cons : ∀ {Θ Δ Γ : C} {A : ty.obj (Opposite.op Γ)} (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ)
    (t : tm.obj (Functor.elementsMk ty (Opposite.op Δ) (ty.map γ.op A))),
    δ ≫ cons γ t = cons (δ ≫ γ)
      (tm.map (Functor.Elements.homMk
        (x := Functor.elementsMk ty (Opposite.op Δ) (ty.map γ.op A))
        (y := Functor.elementsMk ty (Opposite.op Θ) (ty.map (δ ≫ γ).op A))
        δ.op
        ((ConcreteCategory.congr_hom (ty.map_comp γ.op δ.op) A).symm.trans
          (congrArg (fun f ↦ ty.map f A) op_comp.symm))) t))
  (cons_proj_var : ∀ (Γ : C) (A : ty.obj (Opposite.op Γ)),
    cons (proj Γ A) (var Γ A) = 𝟙 (extObj Γ A))

private lemma cons_congr_heq {Δ Γ : C} {A : ty.obj (Opposite.op Γ)} {γ₁ γ₂ : Δ ⟶ Γ}
    (hγ : γ₁ = γ₂)
    {t₁ : tm.obj (Functor.elementsMk ty (Opposite.op Δ) (ty.map γ₁.op A))}
    {t₂ : tm.obj (Functor.elementsMk ty (Opposite.op Δ) (ty.map γ₂.op A))}
    (ht : HEq t₁ t₂) : cons γ₁ t₁ = cons γ₂ t₂ := by
  subst hγ
  cases eq_of_heq ht
  rfl

/-- Construct a `CategoryWithFamilies` over `C` directly from Dybjer's (1996, §2.2) equational
generalized-algebraic-theory presentation `(emptyCtx, isTerminalEmptyCtx, ty, tm, extObj, proj,
var, cons, proj_cons, var_cons, comp_cons, cons_proj_var)` (after Cartmell 1986), deriving the
functorial morphism action `ext.map` and the two-sided natural comprehension bijection `compEquiv`.

Together with `CategoryWithFamilies.ofDybjer_proj`, `ofDybjer_var`, `ofDybjer_cons`, and
`ofDybjer_toDybjer`, this establishes both round trips between the bundled functorial presentation
and Dybjer's (1996, §2.2) equational presentation. -/
@[expose]
def CategoryWithFamilies.ofDybjer : CategoryWithFamilies.{w₁, w₂, v, u} C where
  emptyCtx := emptyCtx
  isTerminalEmptyCtx := isTerminalEmptyCtx
  ty := ty
  tm := tm
  ext :=
    { obj := fun ΓA ↦ extObj ΓA.unop.obj.unop ΓA.unop.val
      map := fun {X Y} φ ↦
        let pX := proj X.unop.obj.unop X.unop.val
        cons (pX ≫ φ.unop.hom.unop) (tm.map (Functor.Elements.homMk
          (x := Functor.elementsMk ty (Opposite.op (extObj X.unop.obj.unop X.unop.val))
            (ty.map pX.op X.unop.val))
          (y := Functor.elementsMk ty (Opposite.op (extObj X.unop.obj.unop X.unop.val))
            (ty.map (pX ≫ φ.unop.hom.unop).op Y.unop.val))
          (𝟙 _) (by
            change ty.map (𝟙 _) (ty.map pX.op X.unop.val) =
              ty.map (pX ≫ φ.unop.hom.unop).op Y.unop.val
            rw [Functor.map_id, types_id_apply, op_comp, Quiver.Hom.op_unop,
              Functor.map_comp, types_comp_apply, φ.unop.map_val]))
          (var X.unop.obj.unop X.unop.val))
      map_id := fun X ↦ by
        exact (cons_congr_heq ty tm extObj cons (Category.comp_id _)
          (tmMap_id tm _ (var X.unop.obj.unop X.unop.val))).trans (cons_proj_var _ _)
      map_comp := fun {X Y Z} φ ψ ↦ by
        let pX := proj X.unop.obj.unop X.unop.val
        let pY := proj Y.unop.obj.unop Y.unop.val
        let f := cons (pX ≫ φ.unop.hom.unop)
          (tmMap tm (𝟙 _) (ty_map_id_map_val φ.unop pX) (var X.unop.obj.unop X.unop.val))
        change cons (pX ≫ (ψ.unop ≫ φ.unop).hom.unop)
            (tmMap tm (𝟙 _) _ (var X.unop.obj.unop X.unop.val)) =
          f ≫ cons (pY ≫ ψ.unop.hom.unop) (tmMap tm (𝟙 _) _ (var Y.unop.obj.unop Y.unop.val))
        rw [comp_cons]
        have hγ : pX ≫ (ψ.unop ≫ φ.unop).hom.unop = f ≫ (pY ≫ ψ.unop.hom.unop) := by
          rw [← Category.assoc, proj_cons, Category.assoc]
          rfl
        refine cons_congr_heq ty tm extObj cons hγ ?_
        have hB : ty.map (pX ≫ (ψ.unop ≫ φ.unop).hom.unop).op Z.unop.val =
            ty.map (pX ≫ φ.unop.hom.unop).op Y.unop.val :=
          (ty_map_id_map_val (ψ.unop ≫ φ.unop) pX).symm.trans (ty_map_id_map_val φ.unop pX)
        have hfp : ty.map f.op (ty.map pY.op Y.unop.val) =
            ty.map (pX ≫ φ.unop.hom.unop).op Y.unop.val := by
          rw [ty_map_comp_op, proj_cons]
        have h1 := tmMap_heq tm (𝟙 _) (𝟙 _) rfl hB (ty_map_id_map_val (ψ.unop ≫ φ.unop) pX)
          (ty_map_id_map_val φ.unop pX) (var X.unop.obj.unop X.unop.val)
        have h2 : tmMap tm f hfp (var Y.unop.obj.unop Y.unop.val) =
            tmMap tm (𝟙 _) (ty_map_id_map_val φ.unop pX) (var X.unop.obj.unop X.unop.val) :=
          var_cons (pX ≫ φ.unop.hom.unop) _
        have h3 := tmMap_comp_id_right tm f (ty_map_id_map_val ψ.unop pY)
          (ty_map_comp_op f (pY ≫ ψ.unop.hom.unop) Z.unop.val) hfp
          ((congrArg (fun k ↦ ty.map k.op Z.unop.val) hγ.symm).trans hB)
          (var Y.unop.obj.unop Y.unop.val)
        exact h1.trans ((heq_of_eq h2.symm).trans h3.symm) }
  compEquiv Δ ΓA :=
    { toFun := fun σ ↦
        let pG := proj ΓA.obj.unop ΓA.val
        ⟨σ ≫ pG, tm.map (Functor.Elements.homMk
          (x := Functor.elementsMk ty (Opposite.op (extObj ΓA.obj.unop ΓA.val))
            (ty.map pG.op ΓA.val))
          (y := Functor.elementsMk ty (Opposite.op Δ) (ty.map (σ ≫ pG).op ΓA.val))
          σ.op (by
            change ty.map σ.op (ty.map pG.op ΓA.val) = ty.map (σ ≫ pG).op ΓA.val
            rw [op_comp, Functor.map_comp, types_comp_apply])) (var ΓA.obj.unop ΓA.val)⟩
      invFun := fun p ↦ cons p.fst p.snd
      left_inv := fun σ ↦ by
        dsimp only
        exact (comp_cons σ (proj ΓA.obj.unop ΓA.val) (var ΓA.obj.unop ΓA.val)).symm.trans
          (by rw [cons_proj_var, Category.comp_id])
      right_inv := fun ⟨γ, t⟩ ↦ by
        dsimp only
        refine Sigma.ext (proj_cons γ t) ?_
        have hvc : tmMap tm (cons γ t) (by rw [ty_map_comp_op, proj_cons])
            (var ΓA.obj.unop ΓA.val) = t := var_cons γ t
        exact (tmMap_heq tm (cons γ t) (cons γ t) rfl
          (congrArg (fun f ↦ ty.map f.op ΓA.val) (proj_cons γ t))
          (ty_map_comp_op (cons γ t) (proj ΓA.obj.unop ΓA.val) ΓA.val)
          (by rw [ty_map_comp_op, proj_cons]) (var ΓA.obj.unop ΓA.val)).trans (heq_of_eq hvc) }
  compEquiv_naturality_left {Δ' Δ} ΓA δ σ := by
    dsimp only
    let pG := proj ΓA.obj.unop ΓA.val
    refine Sigma.ext (Category.assoc δ σ pG) ?_
    have hD := congrArg (fun f ↦ ty.map f.op ΓA.val) (Category.assoc δ σ pG)
    have hcomp := tmMap_comp tm δ σ (ty_map_comp_op σ pG ΓA.val)
      (ty_map_comp_op δ (σ ≫ pG) ΓA.val) ((ty_map_comp_op (δ ≫ σ) pG ΓA.val).trans hD)
      (var ΓA.obj.unop ΓA.val)
    exact (tmMap_heq tm (δ ≫ σ) (δ ≫ σ) rfl hD (ty_map_comp_op (δ ≫ σ) pG ΓA.val)
      ((ty_map_comp_op (δ ≫ σ) pG ΓA.val).trans hD) (var ΓA.obj.unop ΓA.val)).trans
      (heq_of_eq hcomp.symm)
  compEquiv_naturality_right Δ {ΓA ΓA'} φ σ := by
    dsimp only
    let pG := proj ΓA.obj.unop ΓA.val
    let pG' := proj ΓA'.obj.unop ΓA'.val
    let f := cons (pG' ≫ φ.hom.unop)
      (tmMap tm (𝟙 _) (ty_map_id_map_val φ pG') (var ΓA'.obj.unop ΓA'.val))
    have hfst : (σ ≫ f) ≫ pG = (σ ≫ pG') ≫ φ.hom.unop := by
      rw [Category.assoc, proj_cons, Category.assoc]
    refine Sigma.ext hfst ?_
    have hmid : ty.map f.op (ty.map pG.op ΓA.val) = ty.map (pG' ≫ φ.hom.unop).op ΓA.val := by
      rw [ty_map_comp_op, proj_cons]
    have hσf : ty.map σ.op (ty.map (pG' ≫ φ.hom.unop).op ΓA.val) =
        ty.map ((σ ≫ f) ≫ pG).op ΓA.val :=
      (ty_map_comp_op σ _ ΓA.val).trans
        (congrArg (fun k ↦ ty.map k.op ΓA.val) ((Category.assoc _ _ _).symm.trans hfst.symm))
    have h1 := tmMap_comp tm σ f hmid hσf (ty_map_comp_op (σ ≫ f) pG ΓA.val)
      (var ΓA.obj.unop ΓA.val)
    have h2 : tmMap tm f hmid (var ΓA.obj.unop ΓA.val) =
        tmMap tm (𝟙 _) (ty_map_id_map_val φ pG') (var ΓA'.obj.unop ΓA'.val) :=
      var_cons (pG' ≫ φ.hom.unop) _
    have hD : ty.map ((σ ≫ f) ≫ pG).op ΓA.val = ty.map (σ ≫ pG').op ΓA'.val := by
      rw [hfst, ← ty_map_comp_op, Quiver.Hom.op_unop, φ.map_val]
    have h3 := tmMap_comp_id_right tm σ (ty_map_id_map_val φ pG') hσf
      (ty_map_comp_op σ pG' ΓA'.val) hD (var ΓA'.obj.unop ΓA'.val)
    have h4 := tmMap_id_comp_left tm σ (ty_map_comp_op σ pG' ΓA'.val)
      (ty_map_id_map_val φ (σ ≫ pG')) (ty_map_comp_op σ pG' ΓA'.val)
      ((congrArg (fun k ↦ ty.map k.op ΓA.val) hfst.symm).trans hD) (var ΓA'.obj.unop ΓA'.val)
    exact (heq_of_eq (h1.symm.trans (congrArg _ h2))).trans (h3.trans h4.symm)

/-- The weakening projection `proj` of `ofDybjer` recovers the input `proj`. -/
@[simp] lemma CategoryWithFamilies.ofDybjer_proj (Γ : C) (A : ty.obj (Opposite.op Γ)) :
    (CategoryWithFamilies.ofDybjer emptyCtx isTerminalEmptyCtx ty tm extObj proj var cons
      proj_cons var_cons comp_cons cons_proj_var).proj Γ A = proj Γ A :=
  Category.id_comp (proj Γ A)

/-- The generic variable `var` of `ofDybjer` recovers the input `var` (up to `castTm`). -/
@[simp] lemma CategoryWithFamilies.ofDybjer_var (Γ : C) (A : ty.obj (Opposite.op Γ)) :
    (CategoryWithFamilies.ofDybjer emptyCtx isTerminalEmptyCtx ty tm extObj proj var cons
      proj_cons var_cons comp_cons cons_proj_var).castTm
      (congrArg (fun f ↦ ty.map f.op A)
        (CategoryWithFamilies.ofDybjer_proj emptyCtx isTerminalEmptyCtx ty tm extObj proj var cons
          proj_cons var_cons comp_cons cons_proj_var Γ A))
      ((CategoryWithFamilies.ofDybjer emptyCtx isTerminalEmptyCtx ty tm extObj proj var cons
        proj_cons var_cons comp_cons cons_proj_var).var Γ A) = var Γ A :=
  CategoryWithFamilies.castTm_eq_of_heq _ _ (tmMap_id tm _ (var Γ A))

/-- The substitution extension `cons` of `ofDybjer` recovers the input `cons`. -/
@[simp] lemma CategoryWithFamilies.ofDybjer_cons {Δ Γ : C} {A : ty.obj (Opposite.op Γ)} (γ : Δ ⟶ Γ)
    (t : tm.obj (Functor.elementsMk ty (Opposite.op Δ) (ty.map γ.op A))) :
    (CategoryWithFamilies.ofDybjer emptyCtx isTerminalEmptyCtx ty tm extObj proj var cons
      proj_cons var_cons comp_cons cons_proj_var).cons γ t = cons γ t := by rfl

end OfDybjer

section OfDybjerRoundTrip

variable {C : Type u} [Category.{v} C]

/-- Unbundled `tm.map` form of `var_cons` for a `CategoryWithFamilies`, matching the `var_cons`
input of `CategoryWithFamilies.ofDybjer`. -/
lemma CategoryWithFamilies.toDybjer_var_cons (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C)
    {Δ Γ : C} {A : cwf.Ty Γ} (γ : Δ ⟶ Γ) (t : cwf.Tm Δ (cwf.substTy A γ)) :
    cwf.tm.map (Functor.Elements.homMk
      (x := Functor.elementsMk cwf.ty (Opposite.op (cwf.extObj Γ A))
        (cwf.ty.map (cwf.proj Γ A).op A))
      (y := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.ty.map γ.op A))
      (cwf.cons γ t).op
      ((ConcreteCategory.congr_hom (cwf.ty.map_comp (cwf.proj Γ A).op (cwf.cons γ t).op)
        A).symm.trans (congrArg (fun f ↦ cwf.ty.map f A)
          (op_comp.symm.trans (congrArg Quiver.Hom.op (cwf.proj_cons γ t))))))
      (cwf.var Γ A) = t := by
  have h1 := tmMap_heq cwf.tm (cwf.cons γ t) (cwf.cons γ t) rfl
    ((cwf.substTy_comp A (cwf.cons γ t) (cwf.proj Γ A)).symm.trans
      (congrArg (cwf.substTy A) (cwf.proj_cons γ t))).symm
    ((ConcreteCategory.congr_hom (cwf.ty.map_comp (cwf.proj Γ A).op (cwf.cons γ t).op)
      A).symm.trans (congrArg (fun f ↦ cwf.ty.map f A)
        (op_comp.symm.trans (congrArg Quiver.Hom.op (cwf.proj_cons γ t)))))
    rfl (cwf.var Γ A)
  exact eq_of_heq (h1.trans ((cwf.heq_castTm _ _).trans (heq_of_eq (cwf.var_cons γ t))))

/-- Unbundled `tm.map` form of `comp_cons` for a `CategoryWithFamilies`, matching the `comp_cons`
input of `CategoryWithFamilies.ofDybjer`. -/
lemma CategoryWithFamilies.toDybjer_comp_cons (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C)
    {Θ Δ Γ : C} {A : cwf.Ty Γ} (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ) (t : cwf.Tm Δ (cwf.substTy A γ)) :
    δ ≫ cwf.cons γ t = cwf.cons (δ ≫ γ)
      (cwf.tm.map (Functor.Elements.homMk
        (x := Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.ty.map γ.op A))
        (y := Functor.elementsMk cwf.ty (Opposite.op Θ) (cwf.ty.map (δ ≫ γ).op A))
        δ.op
        ((ConcreteCategory.congr_hom (cwf.ty.map_comp γ.op δ.op) A).symm.trans
          (congrArg (fun f ↦ cwf.ty.map f A) op_comp.symm))) t) := by
  rw [cwf.comp_cons]
  congr 1
  exact eq_of_heq ((cwf.heq_castTm _ _).symm.trans
    (tmMap_heq cwf.tm δ δ rfl (cwf.substTy_comp A δ γ).symm rfl _ t))

/-- Round-trip equality: applying `CategoryWithFamilies.ofDybjer` to the extracted comprehension
data of any `cwf : CategoryWithFamilies C` recovers `cwf` identically. -/
lemma CategoryWithFamilies.ofDybjer_toDybjer (cwf : CategoryWithFamilies.{w₁, w₂, v, u} C) :
    CategoryWithFamilies.ofDybjer cwf.emptyCtx cwf.isTerminalEmptyCtx cwf.ty cwf.tm
      cwf.extObj cwf.proj cwf.var cwf.cons
      cwf.proj_cons cwf.toDybjer_var_cons cwf.toDybjer_comp_cons cwf.cons_proj_var = cwf := by
  let cwf' := CategoryWithFamilies.ofDybjer cwf.emptyCtx cwf.isTerminalEmptyCtx cwf.ty cwf.tm
    cwf.extObj cwf.proj cwf.var cwf.cons
    cwf.proj_cons cwf.toDybjer_var_cons cwf.toDybjer_comp_cons cwf.cons_proj_var
  have hext : (cwf'.ext : cwf.ty.Elementsᵒᵖ ⥤ C) = cwf.ext := by
    refine @Functor.ext cwf.ty.Elementsᵒᵖ _ C _ cwf'.ext cwf.ext (fun _ ↦ rfl) fun {X Y} φ ↦ ?_
    change cwf'.ext.map φ = eqToHom (rfl : cwf.ext.obj X = cwf.ext.obj X) ≫
      cwf.ext.map φ ≫ eqToHom (rfl : cwf.ext.obj Y = cwf.ext.obj Y)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    have hnatR := cwf.compEquiv_naturality_right (cwf.ext.obj (Opposite.op X.unop)) φ.unop (𝟙 _)
    have hnatL := cwf.compEquiv_naturality_left Y.unop (cwf.ext.map φ.unop.op) (𝟙 _)
    rw [Category.id_comp] at hnatR
    rw [Category.comp_id] at hnatL
    have heq := hnatL.symm.trans hnatR
    refine cwf.ext_hom (A := Y.unop.val) ?_ ?_
    · change cwf.cons _ _ ≫ cwf.proj _ _ = cwf.ext.map φ ≫ cwf.proj _ _
      rw [cwf.proj_cons]
      exact (congrArg Sigma.fst heq).symm
    · have hL : HEq (cwf.substTm (cwf.var Y.unop.obj.unop Y.unop.val) (cwf'.ext.map φ))
          (cwf.var X.unop.obj.unop X.unop.val) :=
        (((cwf.heq_castTm _ _).trans (heq_of_eq (cwf.var_cons _ _))).trans
          (tmMap_id cwf.tm _ (cwf.var X.unop.obj.unop X.unop.val)))
      have hR : HEq (cwf.substTm (cwf.var Y.unop.obj.unop Y.unop.val) (cwf.ext.map φ))
          (cwf.var X.unop.obj.unop X.unop.val) :=
        (tmMap_heq cwf.tm (cwf.ext.map φ) (cwf.ext.map φ) rfl
          (cwf.substTy_comp Y.unop.val (cwf.ext.map φ)
            (cwf.proj Y.unop.obj.unop Y.unop.val)).symm rfl _
          (cwf.var Y.unop.obj.unop Y.unop.val)).trans
          ((Sigma.ext_iff.mp heq).right.trans
            (tmMap_id cwf.tm (ty_map_id_map_val φ.unop (cwf.proj X.unop.obj.unop X.unop.val))
              (cwf.var X.unop.obj.unop X.unop.val)))
      exact hL.trans hR.symm
  have hcomp : ∀ Δ ΓA, cwf'.compEquiv Δ ΓA = cwf.compEquiv Δ ΓA := fun Δ ΓA ↦
    Equiv.symm_bijective.injective (Equiv.ext fun _ ↦ rfl)
  have hmk : ∀ {ext₁ ext₂ : cwf.ty.Elementsᵒᵖ ⥤ C}
      {ce₁ : (Δ : C) → (ΓA : cwf.ty.Elements) → (Δ ⟶ ext₁.obj (Opposite.op ΓA)) ≃
        Σ γ : Δ ⟶ ΓA.obj.unop,
          cwf.tm.obj (Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.ty.map γ.op ΓA.val))}
      {ce₂ : (Δ : C) → (ΓA : cwf.ty.Elements) → (Δ ⟶ ext₂.obj (Opposite.op ΓA)) ≃
        Σ γ : Δ ⟶ ΓA.obj.unop,
          cwf.tm.obj (Functor.elementsMk cwf.ty (Opposite.op Δ) (cwf.ty.map γ.op ΓA.val))}
      {nl₁ nr₁ nl₂ nr₂},
      ext₁ = ext₂ → HEq ce₁ ce₂ →
      (⟨cwf.emptyCtx, cwf.isTerminalEmptyCtx, cwf.ty, cwf.tm, ext₁, ce₁, nl₁, nr₁⟩ :
        CategoryWithFamilies.{w₁, w₂, v, u} C) =
      ⟨cwf.emptyCtx, cwf.isTerminalEmptyCtx, cwf.ty, cwf.tm, ext₂, ce₂, nl₂, nr₂⟩ := by
    rintro _ _ _ _ _ _ _ _ rfl hce
    cases eq_of_heq hce
    rfl
  exact hmk hext (heq_of_eq (funext fun Δ ↦ funext fun ΓA ↦ hcomp Δ ΓA))

end OfDybjerRoundTrip

section TypeModel

/-- Presheaf of type families over `Type u`. -/
@[expose] def typesTy : (Type u)ᵒᵖ ⥤ Type (u + 1) where
  obj Γ := Γ.unop → Type u
  map γ := ↾fun A x ↦ A (γ.unop x)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Term functor of dependent sections over `typesTy`. -/
@[expose] def typesTm : typesTy.{u}.Elements ⥤ Type u where
  obj ΓA := ∀ x : ΓA.obj.unop, ΓA.val x
  map φ := ↾fun t x ↦ cast (congrFun φ.map_val x) (t (φ.hom.unop x))
  map_id _ := by
    ext t x
    rfl
  map_comp _ _ := by
    ext t x
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)

/-- Context extension functor `(Γ, A) ↦ Σ x : Γ, A x` on `Type u`. -/
@[expose] def typesExt : typesTy.{u}.Elementsᵒᵖ ⥤ Type u where
  obj ΓA := Σ x : ΓA.unop.obj.unop, ΓA.unop.val x
  map φ := ↾fun p ↦ ⟨φ.unop.hom.unop p.fst, cast (congrFun φ.unop.map_val p.fst).symm p.snd⟩
  map_id _ := by
    ext p
    · rfl
    · dsimp
      exact cast_heq _ _
  map_comp _ _ := by
    ext p
    · rfl
    · dsimp
      exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm

/-- The canonical set-theoretic category with families structure on `Type u` (Dybjer 1996, §2;
Hofmann 1997), where types in context `Γ` are families `Γ → Type u`, terms are dependent sections
`(x : Γ) → A x`, and context extension is the dependent sum `(x : Γ) × A x`. -/
@[expose, simps! emptyCtx ty tm ext compEquiv_apply compEquiv_symm_apply]
def typesCwF : CategoryWithFamilies.{u + 1, u, u, u + 1} (Type u) where
  emptyCtx := PUnit.{u + 1}
  isTerminalEmptyCtx :=
    Limits.IsTerminal.ofUniqueHom (fun _ ↦ ↾fun _ ↦ PUnit.unit) fun _ _ ↦ by ext x
  ty := typesTy
  tm := typesTm
  ext := typesExt
  compEquiv Δ ΓA :=
    { toFun := fun σ ↦ ⟨↾fun d ↦ (σ d).fst, fun d ↦ (σ d).snd⟩
      invFun := fun p ↦ ↾fun d ↦ ⟨p.fst d, p.snd d⟩
      left_inv := fun σ ↦ by
        ext d
        rfl
      right_inv := fun _ ↦ rfl }
  compEquiv_naturality_left _ _ _ := rfl
  compEquiv_naturality_right Δ ΓA ΓA' φ σ := by
    refine Sigma.ext rfl ?_
    have hfun : ∀ (F G : Δ → Type u) (h : ∀ d, F d = G d) (f : ∀ d, F d) (g : ∀ d, G d),
        (∀ d, HEq (f d) (g d)) → HEq g (fun d ↦ cast (h d) (f d)) := by
      rintro F G h f g hg
      have heqFG : F = G := funext h
      subst heqFG
      exact heq_of_eq (funext fun d ↦ (eq_of_heq (hg d)).symm)
    exact hfun _ _ _ _ _ fun d ↦ (cast_heq _ _).symm

/-- The weakening projection of `typesCwF` is the first projection `Sigma.fst`. -/
@[simp] lemma typesCwF_proj (Γ : Type u) (A : typesCwF.Ty Γ) :
    typesCwF.proj Γ A = ↾fun p ↦ p.fst := by rfl

/-- The generic variable of `typesCwF` is the second projection `Sigma.snd` (after transporting
along `typesCwF_proj`). -/
@[simp] lemma typesCwF_var (Γ : Type u) (A : typesCwF.Ty Γ) :
    typesCwF.castTm (congrArg (typesCwF.substTy A) (typesCwF_proj Γ A)) (typesCwF.var Γ A) =
      fun p ↦ p.snd := by rfl

/-- Substitution extension in `typesCwF` pairs the base map `γ` with the section `t`. -/
@[simp] lemma typesCwF_cons {Δ Γ : Type u} {A : typesCwF.Ty Γ} (γ : Δ ⟶ Γ)
    (t : typesCwF.Tm Δ (typesCwF.substTy A γ)) : typesCwF.cons γ t = ↾fun d ↦ ⟨γ d, t d⟩ := by rfl

/-- Context lifting in `typesCwF` acts on the first coordinate by `γ` and fixes the fiber. -/
@[simp] lemma typesCwF_liftSub {Δ Γ : Type u} (γ : Δ ⟶ Γ) (A : typesCwF.Ty Γ) :
    typesCwF.liftSub γ A = ↾fun p ↦ ⟨γ p.fst, p.snd⟩ := by rfl

/-- Section substitution in `typesCwF` sends `x` to `⟨x, a x⟩`. -/
@[simp] lemma typesCwF_secSub {Γ : Type u} {A : typesCwF.Ty Γ} (a : typesCwF.Tm Γ A) :
    typesCwF.secSub a = ↾fun x ↦ ⟨x, a x⟩ := by rfl

private example :
    CategoryWithFamilies.ofDybjer typesCwF.{u}.emptyCtx typesCwF.isTerminalEmptyCtx
      typesCwF.ty typesCwF.tm typesCwF.extObj typesCwF.proj typesCwF.var typesCwF.cons
      typesCwF.proj_cons typesCwF.toDybjer_var_cons typesCwF.toDybjer_comp_cons
      typesCwF.cons_proj_var = typesCwF.{u} :=
  typesCwF.ofDybjer_toDybjer

end TypeModel

end PaperLib.CategoryTheory
