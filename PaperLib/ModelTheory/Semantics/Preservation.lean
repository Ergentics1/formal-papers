module

public import PaperLib.ModelTheory.UniversalAlgebra.Congruence
public import PaperLib.ModelTheory.UniversalAlgebra.Product

import TauCeti.ModelTheory.Complexity

/-!
# Positive Homomorphism Preservation, Direct Products, and Horn Formulas

This module develops syntactic fragments and semantic preservation theorems for first-order
homomorphisms, congruence quotients, and direct products over an arbitrary first-order language `L`,
building on the canonical direct/binary product structures and `BoundedFormula.IsStrictHornMatrix`
from `PaperLib.ModelTheory.UniversalAlgebra.Product` and the congruence quotient API
`Congruence` from `PaperLib.ModelTheory.UniversalAlgebra.Congruence`:

1. **Positive existential and positive formulas** (`BoundedFormula.IsPositiveExistential`,
   `BoundedFormula.IsPositiveBotTop`): structural closure, unconditional forward preservation of
   positive existential formulas along arbitrary `L`-homomorphisms, and Lyndon's forward
   preservation of positive formulas (with `⊥` and `⊤`) along surjective `L`-homomorphisms, Mathlib
   prestructure quotients (`Quotient.mkHom`, `Prestructure.realize_quotient_of_isPositive`), and
   general congruence quotients (`Congruence.realize_quotient_of_isPositive`), together with the
   compatibility bridge `Quotient.quotientEquivMathlibQuotient_comp_quotMk`.
2. **Conjunctions of atoms and McKinsey–Horn direct-product preservation**
   (`BoundedFormula.IsConjAtoms`, `BoundedFormula.IsStrictHorn`, `BoundedFormula.IsHorn`,
   `Theory.IsStrictHorn`, `Theory.IsHorn`): coordinatewise realization of conjunctions of atoms in
   direct and binary products, inclusion of strict Horn matrices and their universal closures into
   strict Horn formulas (`BoundedFormula.IsStrictHornMatrix.isStrictHorn`,
   `BoundedFormula.IsStrictHornMatrix.isStrictHorn_alls`), preservation of strict Horn formulas and
   theories under arbitrary direct products (including over empty index sets), and preservation of
   general Horn formulas and theories under nonempty direct products and binary products.
3. **Sharpness counterexamples on nontrivial carriers**: failure of negated atomic preservation
   along `ℤ → ZMod 2`, failure of positive universal sentence preservation along a non-surjective
   homomorphism on `Fin 2`, failure of `⊥` in an empty direct product of `Fin 2` factors, and
   failure of the integral-domain zero-product disjunction in `ℤ × ℤ`.

## Main declarations

- `FirstOrder.Language.BoundedFormula.isAtomic_subst_iff`,
  `FirstOrder.Language.BoundedFormula.IsPositiveExistential`,
  `FirstOrder.Language.BoundedFormula.IsPositiveBotTop`,
  `FirstOrder.Language.BoundedFormula.IsPositiveExistential.realize_hom`,
  `FirstOrder.Language.BoundedFormula.IsPositiveBotTop.realize_hom_of_surjective`,
  `FirstOrder.Language.Quotient.mkHom`,
  `FirstOrder.Language.Prestructure.realize_quotient_of_isPositive`,
  `FirstOrder.Language.Congruence.realize_quotient_of_isPositive`,
  `FirstOrder.Language.Quotient.quotientEquivMathlibQuotient_comp_quotMk`.
- `FirstOrder.Language.BoundedFormula.IsConjAtoms`,
  `FirstOrder.Language.BoundedFormula.IsStrictHorn`, `FirstOrder.Language.BoundedFormula.IsHorn`,
  `FirstOrder.Language.BoundedFormula.IsStrictHornMatrix.isStrictHorn`,
  `FirstOrder.Language.BoundedFormula.IsStrictHornMatrix.isStrictHorn_alls`,
  `FirstOrder.Language.Theory.IsStrictHorn`, `FirstOrder.Language.Theory.IsHorn`,
  `FirstOrder.Language.BoundedFormula.IsStrictHorn.realize_pi`,
  `FirstOrder.Language.Theory.IsStrictHorn.model_pi`,
  `FirstOrder.Language.BoundedFormula.IsHorn.realize_pi`,
  `FirstOrder.Language.Theory.IsHorn.model_pi`,
  `FirstOrder.Language.BoundedFormula.IsHorn.realize_prod`,
  `FirstOrder.Language.Theory.IsHorn.model_prod`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure

/-! ### 1. Positive Formulas, Direct Products, and Horn Syntactic Classes -/

namespace BoundedFormula

section SyntacticDefinitions

variable {L : Language} {α : Type*} {n : ℕ}

/-- A bounded `L`-formula is *positive existential* if it belongs to the smallest family across all
bound arities containing `⊥`, `⊤`, and atomic formulas, and closed under `⊓`, `⊔`, and `ex`. -/
inductive IsPositiveExistential {L : Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Falsum `⊥` is positive existential. -/
  | bot {n : ℕ} : IsPositiveExistential (⊥ : L.BoundedFormula α n)
  /-- Verum `⊤` is positive existential. -/
  | top {n : ℕ} : IsPositiveExistential (⊤ : L.BoundedFormula α n)
  /-- Every atomic bounded formula is positive existential. -/
  | of_isAtomic {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : IsPositiveExistential φ
  /-- Positive existential formulas are closed under conjunction `⊓`. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n}
      (hφ : IsPositiveExistential φ) (hψ : IsPositiveExistential ψ) :
      IsPositiveExistential (φ ⊓ ψ)
  /-- Positive existential formulas are closed under disjunction `⊔`. -/
  | sup {n : ℕ} {φ ψ : L.BoundedFormula α n}
      (hφ : IsPositiveExistential φ) (hψ : IsPositiveExistential ψ) :
      IsPositiveExistential (φ ⊔ ψ)
  /-- Positive existential formulas are closed under existential quantification `ex`. -/
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)}
      (hφ : IsPositiveExistential φ) : IsPositiveExistential φ.ex

/-- Every atomic bounded formula is positive existential. -/
theorem IsAtomic.isPositiveExistential {φ : L.BoundedFormula α n} (h : φ.IsAtomic) :
    φ.IsPositiveExistential := .of_isAtomic h

/-- Falsum `⊥` is positive existential. -/
@[simp] theorem isPositiveExistential_bot : (⊥ : L.BoundedFormula α n).IsPositiveExistential := .bot

/-- Verum `⊤` is positive existential. -/
@[simp] theorem isPositiveExistential_top : (⊤ : L.BoundedFormula α n).IsPositiveExistential := .top

/-- A bounded `L`-formula is *positive (with `⊥` and `⊤`)* if it belongs to the smallest family
across all bound arities containing `⊥`, `⊤`, and atomic formulas, and closed under `⊓`, `⊔`, `ex`,
and `all`. -/
inductive IsPositiveBotTop {L : Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Falsum `⊥` is positive. -/
  | bot {n : ℕ} : IsPositiveBotTop (⊥ : L.BoundedFormula α n)
  /-- Verum `⊤` is positive. -/
  | top {n : ℕ} : IsPositiveBotTop (⊤ : L.BoundedFormula α n)
  /-- Every atomic bounded formula is positive. -/
  | of_isAtomic {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : IsPositiveBotTop φ
  /-- Positive formulas are closed under conjunction `⊓`. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n}
      (hφ : IsPositiveBotTop φ) (hψ : IsPositiveBotTop ψ) : IsPositiveBotTop (φ ⊓ ψ)
  /-- Positive formulas are closed under disjunction `⊔`. -/
  | sup {n : ℕ} {φ ψ : L.BoundedFormula α n}
      (hφ : IsPositiveBotTop φ) (hψ : IsPositiveBotTop ψ) : IsPositiveBotTop (φ ⊔ ψ)
  /-- Positive formulas are closed under existential quantification `ex`. -/
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsPositiveBotTop φ) : IsPositiveBotTop φ.ex
  /-- Positive formulas are closed under universal quantification `all`. -/
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsPositiveBotTop φ) : IsPositiveBotTop φ.all

/-- Every atomic bounded formula is positive (with `⊥` and `⊤`). -/
theorem IsAtomic.isPositiveBotTop {φ : L.BoundedFormula α n} (h : φ.IsAtomic) :
    φ.IsPositiveBotTop :=
  .of_isAtomic h

/-- Falsum `⊥` is positive (with `⊥` and `⊤`). -/
@[simp] theorem isPositiveBotTop_bot : (⊥ : L.BoundedFormula α n).IsPositiveBotTop := .bot

/-- Verum `⊤` is positive (with `⊥` and `⊤`). -/
@[simp] theorem isPositiveBotTop_top : (⊤ : L.BoundedFormula α n).IsPositiveBotTop := .top

/-- A bounded `L`-formula is a *conjunction of atoms* if it belongs to the smallest family
containing `⊤` and atomic formulas and closed under binary conjunction `⊓`. -/
inductive IsConjAtoms {L : Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Verum `⊤` is an empty conjunction of atoms. -/
  | top {n : ℕ} : IsConjAtoms (⊤ : L.BoundedFormula α n)
  /-- Every atomic bounded formula is a conjunction of atoms. -/
  | of_isAtomic {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : IsConjAtoms φ
  /-- Conjunctions of atoms are closed under binary conjunction `⊓`. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n} (hφ : IsConjAtoms φ) (hψ : IsConjAtoms ψ) :
      IsConjAtoms (φ ⊓ ψ)

/-- Every atomic bounded formula is a conjunction of atoms. -/
theorem IsAtomic.isConjAtoms {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : φ.IsConjAtoms :=
  .of_isAtomic h

/-- Verum `⊤` is a conjunction of atoms. -/
@[simp] theorem isConjAtoms_top : (⊤ : L.BoundedFormula α n).IsConjAtoms := .top

/-- A bounded `L`-formula is *strict Horn* if it belongs to the smallest family across all bound
arities containing `⊤` and atomic formulas, and closed under Horn implications `η.imp ψ` (`η` a
conjunction of atoms, `ψ` strict Horn), `⊓`, `all`, and `ex`. -/
inductive IsStrictHorn {L : Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Verum `⊤` is strict Horn. -/
  | top {n : ℕ} : IsStrictHorn (⊤ : L.BoundedFormula α n)
  /-- Every atomic bounded formula is strict Horn. -/
  | of_isAtomic {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : IsStrictHorn φ
  /-- Implication `η.imp ψ` from a conjunction of atoms `η` to a strict Horn formula `ψ` is
  strict Horn. -/
  | imp_of_isConjAtoms {n : ℕ} {η ψ : L.BoundedFormula α n}
      (hη : η.IsConjAtoms) (hψ : IsStrictHorn ψ) : IsStrictHorn (η.imp ψ)
  /-- Strict Horn formulas are closed under conjunction `⊓`. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n} (hφ : IsStrictHorn φ) (hψ : IsStrictHorn ψ) :
      IsStrictHorn (φ ⊓ ψ)
  /-- Strict Horn formulas are closed under universal quantification `all`. -/
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsStrictHorn φ) : IsStrictHorn φ.all
  /-- Strict Horn formulas are closed under existential quantification `ex`. -/
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsStrictHorn φ) : IsStrictHorn φ.ex

/-- Every atomic bounded formula is strict Horn. -/
theorem IsAtomic.isStrictHorn {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : φ.IsStrictHorn :=
  .of_isAtomic h

/-- Verum `⊤` is strict Horn. -/
@[simp] theorem isStrictHorn_top : (⊤ : L.BoundedFormula α n).IsStrictHorn := .top

/-- A bounded `L`-formula is *Horn* if it belongs to the smallest family across all bound arities
containing `⊥`, `⊤`, and atomic formulas, and closed under Horn implications `η.imp ψ` (`η` a
conjunction of atoms, `ψ` Horn), `⊓`, `all`, and `ex`. -/
inductive IsHorn {L : Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Falsum `⊥` is Horn. -/
  | bot {n : ℕ} : IsHorn (⊥ : L.BoundedFormula α n)
  /-- Verum `⊤` is Horn. -/
  | top {n : ℕ} : IsHorn (⊤ : L.BoundedFormula α n)
  /-- Every atomic bounded formula is Horn. -/
  | of_isAtomic {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : IsHorn φ
  /-- Implication `η.imp ψ` from a conjunction of atoms `η` to a Horn formula `ψ` is Horn. -/
  | imp_of_isConjAtoms {n : ℕ} {η ψ : L.BoundedFormula α n}
      (hη : η.IsConjAtoms) (hψ : IsHorn ψ) : IsHorn (η.imp ψ)
  /-- Horn formulas are closed under conjunction `⊓`. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n} (hφ : IsHorn φ) (hψ : IsHorn ψ) : IsHorn (φ ⊓ ψ)
  /-- Horn formulas are closed under universal quantification `all`. -/
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsHorn φ) : IsHorn φ.all
  /-- Horn formulas are closed under existential quantification `ex`. -/
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsHorn φ) : IsHorn φ.ex

/-- Every atomic bounded formula is Horn. -/
theorem IsAtomic.isHorn {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : φ.IsHorn := .of_isAtomic h

/-- Falsum `⊥` is Horn. -/
@[simp] theorem isHorn_bot : (⊥ : L.BoundedFormula α n).IsHorn := .bot

/-- Verum `⊤` is Horn. -/
@[simp] theorem isHorn_top : (⊤ : L.BoundedFormula α n).IsHorn := .top

/-- The negation `η.not` (`η ⟹ ⊥`) of any conjunction of atoms `η` is a Horn bounded formula. -/
theorem IsHorn.not_of_isConjAtoms {η : L.BoundedFormula α n} (hη : η.IsConjAtoms) :
    η.not.IsHorn := .imp_of_isConjAtoms hη .bot

end SyntacticDefinitions

end BoundedFormula

section HornTheories

variable {L : Language}

/-- An `L`-theory `T` is a *strict Horn theory* if every sentence in `T` is strict Horn. -/
class Theory.IsStrictHorn (T : L.Theory) : Prop where
  /-- Every sentence belonging to `T` is strict Horn. -/
  isStrictHorn_of_mem : ∀ ⦃φ⦄, φ ∈ T → φ.IsStrictHorn

/-- An `L`-theory `T` is a *Horn theory* if every sentence in `T` is Horn. -/
class Theory.IsHorn (T : L.Theory) : Prop where
  /-- Every sentence belonging to `T` is Horn. -/
  isHorn_of_mem : ∀ ⦃φ⦄, φ ∈ T → φ.IsHorn

namespace BoundedFormula

variable {α : Type*} {n : ℕ}

/-- Every conjunction of atoms is a strict Horn bounded formula. -/
theorem IsConjAtoms.isStrictHorn {φ : L.BoundedFormula α n} (hφ : φ.IsConjAtoms) :
    φ.IsStrictHorn :=
  IsConjAtoms.recOn hφ .top (fun h ↦ .of_isAtomic h) fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂

/-- Every strict Horn matrix (iterated implication of atomic premises into an atomic conclusion)
is a strict Horn bounded formula. -/
theorem IsStrictHornMatrix.isStrictHorn {φ : L.BoundedFormula α n} (hφ : φ.IsStrictHornMatrix) :
    φ.IsStrictHorn :=
  IsStrictHornMatrix.recOn hφ (fun h ↦ .of_isAtomic h)
    fun hψ _ ih ↦ .imp_of_isConjAtoms hψ.isConjAtoms ih

/-- Every strict Horn bounded formula is a Horn bounded formula. -/
theorem IsStrictHorn.isHorn {φ : L.BoundedFormula α n} (hφ : φ.IsStrictHorn) : φ.IsHorn :=
  IsStrictHorn.recOn hφ .top (fun h ↦ .of_isAtomic h) (fun hη _ ih ↦ .imp_of_isConjAtoms hη ih)
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) (fun _ ih ↦ ih.all) fun _ ih ↦ ih.ex

/-- Every conjunction of atoms is positive existential. -/
theorem IsConjAtoms.isPositiveExistential {φ : L.BoundedFormula α n} (hφ : φ.IsConjAtoms) :
    φ.IsPositiveExistential :=
  IsConjAtoms.recOn hφ .top (fun h ↦ .of_isAtomic h) fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂

end BoundedFormula

namespace Theory

/-- Unbundled characterization of strict Horn theories. -/
@[grind =]
theorem isStrictHorn_iff {T : L.Theory} : T.IsStrictHorn ↔ ∀ φ ∈ T, φ.IsStrictHorn :=
  ⟨fun h ↦ h.isStrictHorn_of_mem, fun h ↦ ⟨h⟩⟩

/-- Unbundled characterization of Horn theories. -/
@[grind =]
theorem isHorn_iff {T : L.Theory} : T.IsHorn ↔ ∀ φ ∈ T, φ.IsHorn :=
  ⟨fun h ↦ h.isHorn_of_mem, fun h ↦ ⟨h⟩⟩

namespace IsStrictHorn

/-- Every strict Horn theory is a Horn theory. -/
instance isHorn {T : L.Theory} [hT : T.IsStrictHorn] : T.IsHorn :=
  ⟨fun _ hφ ↦ (hT.isStrictHorn_of_mem hφ).isHorn⟩

/-- The empty `L`-theory is strict Horn. -/
instance empty : (∅ : L.Theory).IsStrictHorn := ⟨fun _ hφ ↦ False.elim hφ⟩

/-- Inserting a strict Horn sentence into a strict Horn theory yields a strict Horn theory. -/
theorem insert {T : L.Theory} [hT : T.IsStrictHorn] {φ : L.Sentence}
    (hφ : φ.IsStrictHorn) : (insert φ T).IsStrictHorn :=
  ⟨fun _ hψ ↦ hψ.elim (fun h ↦ h ▸ hφ) (fun h ↦ hT.isStrictHorn_of_mem h)⟩

/-- The union of two strict Horn theories is strict Horn. -/
instance union (T₁ T₂ : L.Theory) [h₁ : T₁.IsStrictHorn] [h₂ : T₂.IsStrictHorn] :
    (T₁ ∪ T₂).IsStrictHorn :=
  ⟨fun _ hφ ↦ hφ.elim (fun h ↦ h₁.isStrictHorn_of_mem h) (fun h ↦ h₂.isStrictHorn_of_mem h)⟩

/-- Subtheories of a strict Horn theory are strict Horn. -/
theorem mono {T₁ T₂ : L.Theory} [h₂ : T₂.IsStrictHorn] (hsub : T₁ ⊆ T₂) :
    T₁.IsStrictHorn := ⟨fun _ hφ ↦ h₂.isStrictHorn_of_mem (hsub hφ)⟩

end IsStrictHorn

namespace IsHorn

/-- The empty `L`-theory is Horn. -/
instance empty : (∅ : L.Theory).IsHorn := inferInstance

/-- Inserting a Horn sentence into a Horn theory yields a Horn theory. -/
theorem insert {T : L.Theory} [hT : T.IsHorn] {φ : L.Sentence} (hφ : φ.IsHorn) :
    (insert φ T).IsHorn :=
  ⟨fun _ hψ ↦ hψ.elim (fun h ↦ h ▸ hφ) (fun h ↦ hT.isHorn_of_mem h)⟩

/-- The union of two Horn theories is Horn. -/
instance union (T₁ T₂ : L.Theory) [h₁ : T₁.IsHorn] [h₂ : T₂.IsHorn] :
    (T₁ ∪ T₂).IsHorn :=
  ⟨fun _ hφ ↦ hφ.elim (fun h ↦ h₁.isHorn_of_mem h) (fun h ↦ h₂.isHorn_of_mem h)⟩

/-- Subtheories of a Horn theory are Horn. -/
theorem mono {T₁ T₂ : L.Theory} [h₂ : T₂.IsHorn] (hsub : T₁ ⊆ T₂) : T₁.IsHorn :=
  ⟨fun _ hφ ↦ h₂.isHorn_of_mem (hsub hφ)⟩

end IsHorn

end Theory

end HornTheories

/-! ### 2. Structural Closure and Homomorphism Preservation of Positive Formulas -/

namespace BoundedFormula

section StructuralClosure

variable {L L' : Language} {α β : Type*} {l m n : ℕ}

/-- Free-variable term substitution preserves and reflects atomicity of bounded formulas. -/
@[simp, grind =]
theorem isAtomic_subst_iff {φ : L.BoundedFormula α n} {tf : α → L.Term β} :
    (φ.subst tf).IsAtomic ↔ φ.IsAtomic := by
  cases φ with
  | equal _ _ => exact ⟨fun _ ↦ .equal _ _, fun _ ↦ .equal _ _⟩
  | rel _ _ => exact ⟨fun _ ↦ .rel _ _, fun _ ↦ .rel _ _⟩
  | falsum | imp _ _ | all _ => exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩

private lemma foldr_map_prop {P : L.BoundedFormula α n → Prop}
    {op : L.BoundedFormula α n → L.BoundedFormula α n → L.BoundedFormula α n}
    {init : L.BoundedFormula α n} (hinit : P init)
    (hop : ∀ {ψ₁ ψ₂}, P ψ₁ → P ψ₂ → P (op ψ₁ ψ₂)) {f : β → L.BoundedFormula α n}
    (hf : ∀ b, P (f b)) (as : List β) : P ((as.map f).foldr op init) := by
  induction as with
  | nil => exact hinit
  | cons b as ih => exact hop (hf b) ih

/-- Every positive existential bounded formula is positive (with `⊥` and `⊤`). -/
theorem IsPositiveExistential.isPositive {φ : L.BoundedFormula α n}
    (hφ : φ.IsPositiveExistential) : φ.IsPositiveBotTop :=
  IsPositiveExistential.recOn hφ .bot .top (fun h ↦ .of_isAtomic h) (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂)
    (fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂) fun _ ih ↦ ih.ex

/-- Every conjunction of atoms is positive (with `⊥` and `⊤`). -/
theorem IsConjAtoms.isPositive {φ : L.BoundedFormula α n} (hφ : φ.IsConjAtoms) :
    φ.IsPositiveBotTop :=
  hφ.isPositiveExistential.isPositive

/-- Positive existential formulas are closed under free-variable relabeling. -/
theorem IsPositiveExistential.relabel {k : ℕ} {φ : L.BoundedFormula α k}
    (hφ : φ.IsPositiveExistential) (g : α → β ⊕ Fin m) :
    (φ.relabel g).IsPositiveExistential :=
  IsPositiveExistential.recOn hφ .bot .top (fun h ↦ .of_isAtomic (h.relabel g))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) (fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂)
    fun _ ih ↦ by rw [relabel_ex]; exact ih.ex

/-- Positive existential formulas are closed under bound-slot weakening `BoundedFormula.castLE`. -/
theorem IsPositiveExistential.castLE {φ : L.BoundedFormula α l} (hφ : φ.IsPositiveExistential) :
    ∀ {n : ℕ} {h : l ≤ n}, (φ.castLE h).IsPositiveExistential :=
  IsPositiveExistential.recOn
    (motive := @fun l φ _ ↦ ∀ {n : ℕ} {h : l ≤ n}, (φ.castLE h).IsPositiveExistential) hφ
    .bot .top (fun ha ↦ .of_isAtomic ha.castLE) (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂)
    (fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂) fun _ ih ↦ ih.ex

/-- Positive existential formulas are closed under bound-slot lifting `BoundedFormula.liftAt`. -/
theorem IsPositiveExistential.liftAt {k : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsPositiveExistential) : (φ.liftAt k m).IsPositiveExistential :=
  IsPositiveExistential.recOn hφ .bot .top (fun ha ↦ .of_isAtomic ha.liftAt)
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) (fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂) fun _ ih ↦ ih.castLE.ex

/-- Positive existential formulas are closed under free-variable term substitution. -/
theorem IsPositiveExistential.subst {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveExistential)
    (tf : α → L.Term β) : (φ.subst tf).IsPositiveExistential :=
  IsPositiveExistential.recOn hφ .bot .top (fun ha ↦ .of_isAtomic (isAtomic_subst_iff.mpr ha))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) (fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂) fun _ ih ↦ ih.ex

/-- Positive existential formulas are closed under translation along a language homomorphism. -/
theorem IsPositiveExistential.onBoundedFormula {φ : L.BoundedFormula α n}
    (hφ : φ.IsPositiveExistential) (ϕ : L →ᴸ L') :
    (ϕ.onBoundedFormula φ).IsPositiveExistential :=
  IsPositiveExistential.recOn hφ .bot .top (fun ha ↦ .of_isAtomic (ha.onBoundedFormula ϕ))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) (fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂) fun _ ih ↦ ih.ex

/-- A finite indexed conjunction of positive existential formulas is positive existential. -/
theorem IsPositiveExistential.iInf [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsPositiveExistential) : (BoundedFormula.iInf f).IsPositiveExistential := by
  let _ := Fintype.ofFinite β
  exact foldr_map_prop .top .inf hf _

/-- A finite indexed disjunction of positive existential formulas is positive existential. -/
theorem IsPositiveExistential.iSup [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsPositiveExistential) : (BoundedFormula.iSup f).IsPositiveExistential := by
  let _ := Fintype.ofFinite β
  exact foldr_map_prop .bot .sup hf _

/-- Iterated existential closure of a positive existential bounded formula is positive
existential. -/
theorem IsPositiveExistential.exs {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveExistential) :
    φ.exs.IsPositiveExistential := by
  induction n with
  | zero => exact hφ
  | succ _ ih => exact ih hφ.ex

/-- Positive formulas are closed under free-variable relabeling. -/
theorem IsPositiveBotTop.relabel {k : ℕ} {φ : L.BoundedFormula α k} (hφ : φ.IsPositiveBotTop)
    (g : α → β ⊕ Fin m) : (φ.relabel g).IsPositiveBotTop :=
  IsPositiveBotTop.recOn hφ .bot .top (fun h ↦ .of_isAtomic (h.relabel g))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) (fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂)
    (fun _ ih ↦ by rw [relabel_ex]; exact ih.ex) fun _ ih ↦ by rw [relabel_all]; exact ih.all

/-- Positive formulas are closed under bound-slot weakening `BoundedFormula.castLE`. -/
theorem IsPositiveBotTop.castLE {φ : L.BoundedFormula α l} (hφ : φ.IsPositiveBotTop) :
    ∀ {n : ℕ} {h : l ≤ n}, (φ.castLE h).IsPositiveBotTop :=
  IsPositiveBotTop.recOn
    (motive := @fun l φ _ ↦ ∀ {n : ℕ} {h : l ≤ n}, (φ.castLE h).IsPositiveBotTop) hφ
    .bot .top (fun ha ↦ .of_isAtomic ha.castLE) (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂)
    (fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂) (fun _ ih ↦ ih.ex) fun _ ih ↦ ih.all

/-- Positive formulas are closed under bound-slot lifting `BoundedFormula.liftAt`. -/
theorem IsPositiveBotTop.liftAt {k : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveBotTop) :
    (φ.liftAt k m).IsPositiveBotTop :=
  IsPositiveBotTop.recOn hφ .bot .top (fun ha ↦ .of_isAtomic ha.liftAt)
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) (fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂)
    (fun _ ih ↦ ih.castLE.ex) fun _ ih ↦ ih.castLE.all

/-- Positive formulas are closed under free-variable term substitution. -/
theorem IsPositiveBotTop.subst {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveBotTop)
    (tf : α → L.Term β) : (φ.subst tf).IsPositiveBotTop :=
  IsPositiveBotTop.recOn hφ .bot .top (fun ha ↦ .of_isAtomic (isAtomic_subst_iff.mpr ha))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) (fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂)
    (fun _ ih ↦ ih.ex) fun _ ih ↦ ih.all

/-- Positive formulas are closed under translation along a language homomorphism. -/
theorem IsPositiveBotTop.onBoundedFormula {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveBotTop)
    (ϕ : L →ᴸ L') : (ϕ.onBoundedFormula φ).IsPositiveBotTop :=
  IsPositiveBotTop.recOn hφ .bot .top (fun ha ↦ .of_isAtomic (ha.onBoundedFormula ϕ))
    (fun _ _ ih₁ ih₂ ↦ ih₁.inf ih₂) (fun _ _ ih₁ ih₂ ↦ ih₁.sup ih₂)
    (fun _ ih ↦ ih.ex) fun _ ih ↦ ih.all

/-- A finite indexed conjunction of positive formulas is positive. -/
theorem IsPositiveBotTop.iInf [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsPositiveBotTop) : (BoundedFormula.iInf f).IsPositiveBotTop := by
  let _ := Fintype.ofFinite β
  exact foldr_map_prop .top .inf hf _

/-- A finite indexed disjunction of positive formulas is positive. -/
theorem IsPositiveBotTop.iSup [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsPositiveBotTop) : (BoundedFormula.iSup f).IsPositiveBotTop := by
  let _ := Fintype.ofFinite β
  exact foldr_map_prop .bot .sup hf _

/-- Iterated existential closure of a positive bounded formula is positive. -/
theorem IsPositiveBotTop.exs {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveBotTop) :
    φ.exs.IsPositiveBotTop := by
  induction n with
  | zero => exact hφ
  | succ _ ih => exact ih hφ.ex

/-- Iterated universal closure of a positive bounded formula is positive. -/
theorem IsPositiveBotTop.alls {φ : L.BoundedFormula α n} (hφ : φ.IsPositiveBotTop) :
    φ.alls.IsPositiveBotTop := by
  induction n with
  | zero => exact hφ
  | succ _ ih => exact ih hφ.all

/-- A finite indexed conjunction of conjunctions of atoms is a conjunction of atoms. -/
theorem IsConjAtoms.iInf [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsConjAtoms) : (BoundedFormula.iInf f).IsConjAtoms := by
  let _ := Fintype.ofFinite β
  exact foldr_map_prop .top .inf hf _

/-- Iterated universal closure of a strict Horn bounded formula is strict Horn. -/
theorem IsStrictHorn.alls {φ : L.BoundedFormula α n} (hφ : φ.IsStrictHorn) :
    φ.alls.IsStrictHorn := by
  induction n with
  | zero => exact hφ
  | succ _ ih => exact ih hφ.all

/-- The iterated universal closure of any strict Horn matrix is strict Horn. -/
theorem IsStrictHornMatrix.isStrictHorn_alls {φ : L.BoundedFormula α n}
    (hφ : φ.IsStrictHornMatrix) : φ.alls.IsStrictHorn :=
  hφ.isStrictHorn.alls

/-- Iterated existential closure of a strict Horn bounded formula is strict Horn. -/
theorem IsStrictHorn.exs {φ : L.BoundedFormula α n} (hφ : φ.IsStrictHorn) :
    φ.exs.IsStrictHorn := by
  induction n with
  | zero => exact hφ
  | succ _ ih => exact ih hφ.ex

/-- Iterated universal closure of a Horn bounded formula is Horn. -/
theorem IsHorn.alls {φ : L.BoundedFormula α n} (hφ : φ.IsHorn) : φ.alls.IsHorn := by
  induction n with
  | zero => exact hφ
  | succ _ ih => exact ih hφ.all

/-- Iterated existential closure of a Horn bounded formula is Horn. -/
theorem IsHorn.exs {φ : L.BoundedFormula α n} (hφ : φ.IsHorn) : φ.exs.IsHorn := by
  induction n with
  | zero => exact hφ
  | succ _ ih => exact ih hφ.ex

end StructuralClosure

section HomPreservation

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]
variable {F : Type*} [FunLike F M N] [HomClass L F M N] {α : Type*} {n : ℕ}

private lemma isAtomic_realize_hom {φ : L.BoundedFormula α n} (hφ : φ.IsAtomic) (f : F)
    {v : α → M} {xs : Fin n → M} : φ.Realize v xs → φ.Realize (f ∘ v) (f ∘ xs) := by
  cases hφ with
  | equal _ _ =>
    simp only [realize_bdEqual, ← Sum.comp_elim, HomClass.realize_term]
    exact congrArg f
  | rel R ts =>
    simp only [realize_rel, ← Sum.comp_elim, HomClass.realize_term]
    exact HomClass.map_rel f R (fun i ↦ Term.realize (Sum.elim v xs) (ts i))

/-- Every positive existential bounded `L`-formula is preserved forward unconditionally along any
`L`-homomorphism `f : M → N`. -/
theorem IsPositiveExistential.realize_hom {φ : L.BoundedFormula α n}
    (hφ : φ.IsPositiveExistential) (f : F) {v : α → M} {xs : Fin n → M} :
    φ.Realize v xs → φ.Realize (f ∘ v) (f ∘ xs) := by
  induction hφ with
  | bot | top => simp
  | of_isAtomic ha => exact isAtomic_realize_hom ha f
  | inf _ _ ih₁ ih₂ => simp only [realize_inf]; exact fun ⟨h₁, h₂⟩ ↦ ⟨ih₁ h₁, ih₂ h₂⟩
  | sup _ _ ih₁ ih₂ => simp only [realize_sup]; exact Or.imp ih₁ ih₂
  | ex _ ih =>
    simp only [realize_ex]
    exact fun ⟨a, ha⟩ ↦ ⟨f a, by rw [← Fin.comp_snoc]; exact ih ha⟩

/-- Lyndon's homomorphism preservation theorem for bounded formulas: every positive bounded
`L`-formula is preserved forward along any surjective `L`-homomorphism `f : M → N`. -/
theorem IsPositiveBotTop.realize_hom_of_surjective {φ : L.BoundedFormula α n}
    (hφ : φ.IsPositiveBotTop) {f : F} (hf : Function.Surjective f)
    {v : α → M} {xs : Fin n → M} :
    φ.Realize v xs → φ.Realize (f ∘ v) (f ∘ xs) := by
  induction hφ with
  | bot | top => simp
  | of_isAtomic ha => exact isAtomic_realize_hom ha f
  | inf _ _ ih₁ ih₂ => simp only [realize_inf]; exact fun ⟨h₁, h₂⟩ ↦ ⟨ih₁ h₁, ih₂ h₂⟩
  | sup _ _ ih₁ ih₂ => simp only [realize_sup]; exact Or.imp ih₁ ih₂
  | ex _ ih =>
    simp only [realize_ex]
    exact fun ⟨a, ha⟩ ↦ ⟨f a, by rw [← Fin.comp_snoc]; exact ih ha⟩
  | all _ ih =>
    simp only [realize_all]
    intro h b
    obtain ⟨a, rfl⟩ := hf b
    simpa only [Fin.comp_snoc] using ih (h a)

end HomPreservation

end BoundedFormula

section SentenceAndQuotientPreservation

variable {L : Language} {M N : Type*}

/-- Every positive existential `L`-formula is preserved forward along any `L`-homomorphism. -/
theorem Formula.realize_hom_of_isPositiveExistential [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [HomClass L F M N] {α : Type*} {φ : L.Formula α}
    (hφ : φ.IsPositiveExistential) (f : F) {v : α → M} (h : φ.Realize v) :
    φ.Realize (f ∘ v) := by
  rw [Formula.Realize] at h ⊢
  simpa [Unique.eq_default (f ∘ default)] using hφ.realize_hom f h

/-- Every positive existential `L`-sentence realized in `M` is realized in `N` whenever there is
an `L`-homomorphism `f : M → N`. -/
theorem Sentence.realize_hom_of_isPositiveExistential [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [HomClass L F M N] (f : F) {φ : L.Sentence}
    (hφ : φ.IsPositiveExistential) (h : M ⊨ φ) : N ⊨ φ := by
  rw [Sentence.Realize] at h ⊢
  simpa [Unique.eq_default (f ∘ default)] using
    Formula.realize_hom_of_isPositiveExistential hφ f h

/-- Every positive `L`-formula is preserved forward along any surjective `L`-homomorphism. -/
theorem Formula.realize_hom_of_isPositive_of_surjective [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [HomClass L F M N] {α : Type*} {φ : L.Formula α}
    (hφ : φ.IsPositiveBotTop) {f : F} (hf : Function.Surjective f) {v : α → M} (h : φ.Realize v) :
    φ.Realize (f ∘ v) := by
  rw [Formula.Realize] at h ⊢
  simpa [Unique.eq_default (f ∘ default)] using hφ.realize_hom_of_surjective hf h

/-- Lyndon's homomorphism preservation theorem for sentences: every positive `L`-sentence realized
in `M` is realized in `N` whenever there is a surjective `L`-homomorphism `f : M → N`. -/
theorem Sentence.realize_hom_of_isPositive_of_surjective [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [HomClass L F M N] {f : F} (hf : Function.Surjective f)
    {φ : L.Sentence} (hφ : φ.IsPositiveBotTop) (h : M ⊨ φ) : N ⊨ φ := by
  rw [Sentence.Realize] at h ⊢
  simpa [Unique.eq_default (f ∘ default)] using
    Formula.realize_hom_of_isPositive_of_surjective hφ hf h

/-- The canonical quotient projection `M → Quotient s` from a congruence prestructure
`ps : L.Prestructure s` onto `Quotient s` bundled as an `L`-homomorphism. -/
def Quotient.mkHom (s : Setoid M) [ps : L.Prestructure s] :
    @Hom L M (Quotient s) ps.toStructure inferInstance :=
  let _ : L.Structure M := ps.toStructure
  { toFun := Quotient.mk s
    map_fun' f x := (funMap_quotient_mk' s f x).symm
    map_rel' r x h := (relMap_quotient_mk' s r x).2 h }

/-- `Quotient.mkHom s` evaluates to the quotient class `⟦x⟧`. -/
@[simp, grind =]
theorem Quotient.mkHom_apply (s : Setoid M) [L.Prestructure s] (x : M) :
    Quotient.mkHom (L := L) s x = ⟦x⟧ := rfl

/-- The canonical quotient homomorphism `Quotient.mkHom s` onto `Quotient s` is surjective. -/
theorem Quotient.surjective_mkHom (s : Setoid M) [L.Prestructure s] :
    Function.Surjective (Quotient.mkHom (L := L) s) :=
  Quotient.mk_surjective

/-- Every positive `L`-sentence realized in `(M, ps.toStructure)` is realized in the congruence
quotient `Quotient s`. -/
theorem Prestructure.realize_quotient_of_isPositive (s : Setoid M) [ps : L.Prestructure s]
    {φ : L.Sentence} (hφ : φ.IsPositiveBotTop)
    (h : @Sentence.Realize L M ps.toStructure φ) : (Quotient s) ⊨ φ := by
  let _ : L.Structure M := ps.toStructure
  exact Sentence.realize_hom_of_isPositive_of_surjective (Quotient.surjective_mkHom (L := L) s) hφ h

/-- Every positive `L`-sentence realized in `M` is realized in any congruence quotient
`c.Quotient`. -/
theorem Congruence.realize_quotient_of_isPositive [L.Structure M] (c : L.Congruence M)
    {φ : L.Sentence} (hφ : φ.IsPositiveBotTop) (h : M ⊨ φ) : c.Quotient ⊨ φ :=
  Sentence.realize_hom_of_isPositive_of_surjective c.quotMk_surjective hφ h

/-- For a Mathlib prestructure `ps : L.Prestructure s`, composing the congruence quotient
projection `(Prestructure.toCongruence s).quotMk` with the canonical isomorphism
`Congruence.quotientEquivMathlibQuotient` recovers `Quotient.mkHom s`. -/
theorem Quotient.quotientEquivMathlibQuotient_comp_quotMk (s : Setoid M) [ps : L.Prestructure s] :
    let _ : L.Structure M := ps.toStructure
    let c := Prestructure.toCongruence (L := L) s
    let e : c.Quotient ≃[L] Quotient s :=
      c.quotientEquivMathlibQuotient (Prestructure.isStrong_toCongruence s)
    e.toHom.comp c.quotMk = Quotient.mkHom (L := L) s := by
  let _ : L.Structure M := ps.toStructure
  ext x
  rfl

end SentenceAndQuotientPreservation

/-! ### 3. McKinsey–Horn Direct-Product Preservation -/

section HornPreservation

namespace BoundedFormula

variable {L : Language} {α : Type*} {n : ℕ}

private lemma snoc_pi_apply {ι : Type*} {M : ι → Type*} (xs : Fin n → ∀ i, M i)
    (a : ∀ i, M i) (i : ι) :
    (fun k ↦ (Fin.snoc xs a : Fin (n + 1) → ∀ j, M j) k i) =
      Fin.snoc (fun k ↦ xs k i) (a i) :=
  funext (Fin.lastCases (by simp) fun k ↦ by simp)

/-- A conjunction of atoms holds in a direct product `∀ i, M i` if and only if it holds in every
coordinate factor `M i`. -/
theorem IsConjAtoms.realize_pi_iff {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
    {φ : L.BoundedFormula α n} (hφ : φ.IsConjAtoms) {v : α → ∀ i, M i}
    {xs : Fin n → ∀ i, M i} :
    φ.Realize v xs ↔ ∀ i, φ.Realize (fun a ↦ v a i) (fun k ↦ xs k i) := by
  induction hφ with
  | top => simp
  | of_isAtomic ha => exact ha.realize_pi _ _
  | inf _ _ ih₁ ih₂ => simp only [realize_inf, ih₁, ih₂, forall_and]

/-- A conjunction of atoms holds in a binary product `M × N` if and only if it holds in both
factors `M` and `N`. -/
theorem IsConjAtoms.realize_prod_iff {M N : Type*} [L.Structure M] [L.Structure N]
    {φ : L.BoundedFormula α n} (hφ : φ.IsConjAtoms) {v : α → M × N} {xs : Fin n → M × N} :
    φ.Realize v xs ↔
      φ.Realize (Prod.fst ∘ v) (Prod.fst ∘ xs) ∧ φ.Realize (Prod.snd ∘ v) (Prod.snd ∘ xs) := by
  induction hφ with
  | top => simp
  | of_isAtomic ha => exact ha.realize_prod _ _
  | inf _ _ ih₁ ih₂ => simp only [realize_inf, ih₁, ih₂]; exact and_and_and_comm

/-- McKinsey–Horn preservation for strict Horn bounded formulas over arbitrary index sets `ι`
(with no nonemptiness assumption on `ι`). -/
theorem IsStrictHorn.realize_pi {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
    {φ : L.BoundedFormula α n} (hφ : φ.IsStrictHorn) {v : α → ∀ i, M i}
    {xs : Fin n → ∀ i, M i}
    (h : ∀ i, φ.Realize (fun a ↦ v a i) (fun k ↦ xs k i)) : φ.Realize v xs := by
  induction hφ with
  | top => simp
  | of_isAtomic ha => exact (ha.realize_pi _ _).mpr h
  | imp_of_isConjAtoms hη _ ihψ =>
    exact realize_imp.mpr fun hηP ↦
      ihψ fun i ↦ realize_imp.mp (h i) (hη.realize_pi_iff.mp hηP i)
  | inf _ _ ih₁ ih₂ =>
    exact realize_inf.mpr ⟨ih₁ fun i ↦ (realize_inf.mp (h i)).1,
      ih₂ fun i ↦ (realize_inf.mp (h i)).2⟩
  | all _ ih =>
    refine realize_all.mpr fun a ↦ ih fun i ↦ ?_
    simpa only [snoc_pi_apply] using realize_all.mp (h i) (a i)
  | ex _ ih =>
    choose a ha using fun i ↦ realize_ex.mp (h i)
    refine realize_ex.mpr ⟨a, ih fun i ↦ ?_⟩
    simpa only [snoc_pi_apply] using ha i

/-- McKinsey–Horn preservation for general Horn bounded formulas over any nonempty index set
`ι`. -/
theorem IsHorn.realize_pi {ι : Type*} [Nonempty ι] {M : ι → Type*} [∀ i, L.Structure (M i)]
    {φ : L.BoundedFormula α n} (hφ : φ.IsHorn) {v : α → ∀ i, M i}
    {xs : Fin n → ∀ i, M i}
    (h : ∀ i, φ.Realize (fun a ↦ v a i) (fun k ↦ xs k i)) : φ.Realize v xs := by
  induction hφ with
  | bot => obtain ⟨i₀⟩ := ‹Nonempty ι›; exact False.elim (realize_bot.mp (h i₀))
  | top => simp
  | of_isAtomic ha => exact (ha.realize_pi _ _).mpr h
  | imp_of_isConjAtoms hη _ ihψ =>
    exact realize_imp.mpr fun hηP ↦
      ihψ fun i ↦ realize_imp.mp (h i) (hη.realize_pi_iff.mp hηP i)
  | inf _ _ ih₁ ih₂ =>
    exact realize_inf.mpr ⟨ih₁ fun i ↦ (realize_inf.mp (h i)).1,
      ih₂ fun i ↦ (realize_inf.mp (h i)).2⟩
  | all _ ih =>
    refine realize_all.mpr fun a ↦ ih fun i ↦ ?_
    simpa only [snoc_pi_apply] using realize_all.mp (h i) (a i)
  | ex _ ih =>
    choose a ha using fun i ↦ realize_ex.mp (h i)
    refine realize_ex.mpr ⟨a, ih fun i ↦ ?_⟩
    simpa only [snoc_pi_apply] using ha i

/-- McKinsey–Horn preservation for general Horn bounded formulas over binary products `M × N`. -/
theorem IsHorn.realize_prod {M N : Type*} [L.Structure M] [L.Structure N]
    {φ : L.BoundedFormula α n} (hφ : φ.IsHorn) {v : α → M × N} {xs : Fin n → M × N}
    (hM : φ.Realize (Prod.fst ∘ v) (Prod.fst ∘ xs))
    (hN : φ.Realize (Prod.snd ∘ v) (Prod.snd ∘ xs)) : φ.Realize v xs := by
  induction hφ with
  | bot => exact False.elim (realize_bot.mp hM)
  | top => simp
  | of_isAtomic ha => exact (ha.realize_prod _ _).mpr ⟨hM, hN⟩
  | imp_of_isConjAtoms hη _ ihψ =>
    refine realize_imp.mpr fun hηP ↦ ?_
    obtain ⟨hηM, hηN⟩ := hη.realize_prod_iff.mp hηP
    exact ihψ (realize_imp.mp hM hηM) (realize_imp.mp hN hηN)
  | inf _ _ ih₁ ih₂ =>
    exact realize_inf.mpr ⟨ih₁ (realize_inf.mp hM).1 (realize_inf.mp hN).1,
      ih₂ (realize_inf.mp hM).2 (realize_inf.mp hN).2⟩
  | all _ ih =>
    refine realize_all.mpr fun p ↦ ih ?_ ?_
    · simpa only [Fin.comp_snoc] using realize_all.mp hM p.1
    · simpa only [Fin.comp_snoc] using realize_all.mp hN p.2
  | ex _ ih =>
    obtain ⟨a, ha⟩ := realize_ex.mp hM
    obtain ⟨b, hb⟩ := realize_ex.mp hN
    refine realize_ex.mpr ⟨(a, b), ih ?_ ?_⟩
    · simpa only [Fin.comp_snoc] using ha
    · simpa only [Fin.comp_snoc] using hb

end BoundedFormula

section SentenceAndTheoryHornPreservation

variable {L : Language}

/-- Every strict Horn sentence holding in every factor `M i` holds in `∀ i, M i` (including when
the index set `ι` is empty). -/
theorem Sentence.realize_pi_of_isStrictHorn {ι : Type*} {M : ι → Type*}
    [∀ i, L.Structure (M i)] {φ : L.Sentence} (hφ : φ.IsStrictHorn)
    (h : ∀ i, M i ⊨ φ) : (∀ i, M i) ⊨ φ := by
  simp only [Sentence.Realize, Formula.Realize] at h ⊢
  refine hφ.realize_pi fun i ↦ ?_
  simpa only [Unique.eq_default (fun a : Empty ↦ (default : Empty → ∀ j, M j) a i),
    Unique.eq_default (fun k : Fin 0 ↦ (default : Fin 0 → ∀ j, M j) k i)] using h i

namespace Theory.IsStrictHorn

/-- Every strict Horn theory `T` is modeled by `∀ i, M i` whenever every factor `M i` models `T`
(with no nonemptiness assumption on `ι`). -/
instance model_pi {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
    {T : L.Theory} [hT : T.IsStrictHorn] [hM : ∀ i, M i ⊨ T] : (∀ i, M i) ⊨ T :=
  ⟨fun _ hφ ↦ Sentence.realize_pi_of_isStrictHorn (hT.isStrictHorn_of_mem hφ) fun i ↦
    (hM i).realize_of_mem _ hφ⟩

end Theory.IsStrictHorn

/-- Every Horn sentence holding in every factor `M i` over a nonempty index set `ι` holds in
`∀ i, M i`. -/
theorem Sentence.realize_pi_of_isHorn {ι : Type*} [Nonempty ι] {M : ι → Type*}
    [∀ i, L.Structure (M i)] {φ : L.Sentence} (hφ : φ.IsHorn)
    (h : ∀ i, M i ⊨ φ) : (∀ i, M i) ⊨ φ := by
  simp only [Sentence.Realize, Formula.Realize] at h ⊢
  refine hφ.realize_pi fun i ↦ ?_
  simpa only [Unique.eq_default (fun a : Empty ↦ (default : Empty → ∀ j, M j) a i),
    Unique.eq_default (fun k : Fin 0 ↦ (default : Fin 0 → ∀ j, M j) k i)] using h i

/-- Every Horn sentence holding in both `M` and `N` holds in the binary product `M × N`. -/
theorem Sentence.realize_prod_of_isHorn {M N : Type*} [L.Structure M] [L.Structure N]
    {φ : L.Sentence} (hφ : φ.IsHorn) (hM : M ⊨ φ) (hN : N ⊨ φ) : (M × N) ⊨ φ := by
  simp only [Sentence.Realize, Formula.Realize] at hM hN ⊢
  refine hφ.realize_prod ?_ ?_
  · simpa only [Unique.eq_default (Prod.fst ∘ (default : Empty → M × N)),
      Unique.eq_default (Prod.fst ∘ (default : Fin 0 → M × N))] using hM
  · simpa only [Unique.eq_default (Prod.snd ∘ (default : Empty → M × N)),
      Unique.eq_default (Prod.snd ∘ (default : Fin 0 → M × N))] using hN

namespace Theory.IsHorn

/-- Every Horn theory `T` is modeled by `∀ i, M i` over a nonempty index set `ι` whenever every
factor `M i` models `T`. -/
instance model_pi {ι : Type*} [Nonempty ι] {M : ι → Type*} [∀ i, L.Structure (M i)]
    {T : L.Theory} [hT : T.IsHorn] [hM : ∀ i, M i ⊨ T] : (∀ i, M i) ⊨ T :=
  ⟨fun _ hφ ↦ Sentence.realize_pi_of_isHorn (hT.isHorn_of_mem hφ) fun i ↦
    (hM i).realize_of_mem _ hφ⟩

/-- Every Horn theory `T` is modeled by `M × N` whenever `M ⊨ T` and `N ⊨ T`. -/
instance model_prod {M N : Type*} [L.Structure M] [L.Structure N]
    {T : L.Theory} [hT : T.IsHorn] [hM : M ⊨ T] [hN : N ⊨ T] : (M × N) ⊨ T :=
  ⟨fun _ hφ ↦ Sentence.realize_prod_of_isHorn (hT.isHorn_of_mem hφ)
    (hM.realize_of_mem _ hφ) (hN.realize_of_mem _ hφ)⟩

end Theory.IsHorn

end SentenceAndTheoryHornPreservation

end HornPreservation

/-! ### 4. Sharpness Counterexamples and Nontrivial Non-Vacuity Witnesses -/

section SharpnessWitnesses

/-- Canonical `Language.ring`-homomorphism from `ℤ` onto `ZMod 2` given by reduction modulo `2`. -/
def intToZModTwoHom :
    @Hom Language.ring ℤ (ZMod 2)
      (Ring.compatibleRingOfRing ℤ).toStructure
      (Ring.compatibleRingOfRing (ZMod 2)).toStructure :=
  let _ : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ
  let _ : Ring.CompatibleRing (ZMod 2) := Ring.compatibleRingOfRing (ZMod 2)
  { toFun := Int.castRingHom (ZMod 2)
    map_fun' := fun {n} f x ↦ by cases f <;> simp
    map_rel' := fun {n} r ↦ by cases r }

/-- Applying `intToZModTwoHom` coerces an integer to `ZMod 2`. -/
@[simp, grind =]
theorem intToZModTwoHom_apply (z : ℤ) : intToZModTwoHom z = (z : ZMod 2) := rfl

/-- The reduction homomorphism `intToZModTwoHom : ℤ →[Language.ring] ZMod 2` is surjective. -/
theorem surjective_intToZModTwoHom : Function.Surjective intToZModTwoHom := fun y ↦
  ⟨y.val, by simp⟩

/-- The quantifier-free negated atomic formula `∼(&0 =' &1)` over `Language.ring`. -/
def ringNotEqualFormula : Language.ring.BoundedFormula Empty 2 := ∼((&0).bdEqual &1)

/-- `ringNotEqualFormula` is quantifier-free. -/
theorem isQF_ringNotEqualFormula : ringNotEqualFormula.IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF.not

/-- `ringNotEqualFormula` is a Horn bounded formula. -/
theorem isHorn_ringNotEqualFormula : ringNotEqualFormula.IsHorn :=
  BoundedFormula.IsHorn.not_of_isConjAtoms (BoundedFormula.IsAtomic.equal _ _).isConjAtoms

/-- In `ℤ`, `∼(&0 =' &1)` holds at `![0, 2]`. -/
theorem realize_int_ringNotEqualFormula_zero_two :
    @BoundedFormula.Realize Language.ring ℤ (Ring.compatibleRingOfRing ℤ).toStructure Empty 2
      ringNotEqualFormula Empty.elim ![(0 : ℤ), 2] := by
  let _ : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ
  simp [ringNotEqualFormula]

/-- Along `intToZModTwoHom : ℤ → ZMod 2`, `∼(&0 =' &1)` fails at the image of `![0, 2]`. -/
theorem not_realize_zmodTwo_ringNotEqualFormula_zero_two :
    ¬ @BoundedFormula.Realize Language.ring (ZMod 2)
        (Ring.compatibleRingOfRing (ZMod 2)).toStructure Empty 2
        ringNotEqualFormula (intToZModTwoHom ∘ Empty.elim)
        (intToZModTwoHom ∘ ![(0 : ℤ), 2]) := by
  let _ : Ring.CompatibleRing (ZMod 2) := Ring.compatibleRingOfRing (ZMod 2)
  rw [ringNotEqualFormula, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual]
  push Not
  decide

/-- `ringNotEqualFormula` is not positive. -/
theorem not_isPositive_ringNotEqualFormula : ¬ ringNotEqualFormula.IsPositiveBotTop := by
  let _ : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ
  let _ : Ring.CompatibleRing (ZMod 2) := Ring.compatibleRingOfRing (ZMod 2)
  exact fun hpos ↦ not_realize_zmodTwo_ringNotEqualFormula_zero_two
    (hpos.realize_hom_of_surjective surjective_intToZModTwoHom
      realize_int_ringNotEqualFormula_zero_two)

/-- Sharpness of positivity in Lyndon's surjective homomorphism theorem on nontrivial carriers:
`intToZModTwoHom : ℤ → ZMod 2` is surjective, yet fails to preserve `∼(&0 =' &1)` at `![0, 2]`. -/
theorem exists_surjective_hom_not_realize_not_equal :
    Nontrivial ℤ ∧ Nontrivial (ZMod 2) ∧ Function.Surjective intToZModTwoHom ∧
      ringNotEqualFormula.IsQF ∧
      @BoundedFormula.Realize Language.ring ℤ (Ring.compatibleRingOfRing ℤ).toStructure Empty 2
        ringNotEqualFormula Empty.elim ![(0 : ℤ), 2] ∧
      ¬ @BoundedFormula.Realize Language.ring (ZMod 2)
          (Ring.compatibleRingOfRing (ZMod 2)).toStructure Empty 2
          ringNotEqualFormula (intToZModTwoHom ∘ Empty.elim)
          (intToZModTwoHom ∘ ![(0 : ℤ), 2]) :=
  ⟨inferInstance, inferInstance, surjective_intToZModTwoHom, isQF_ringNotEqualFormula,
    realize_int_ringNotEqualFormula_zero_two, not_realize_zmodTwo_ringNotEqualFormula_zero_two⟩

/-- Relational first-order language generated by a single unary predicate symbol. -/
def unaryRelLanguage : Language where
  Functions _ := Empty
  Relations
    | 1 => Unit
    | _ => Empty

/-- The unique unary predicate symbol of `unaryRelLanguage`. -/
def unaryRelSymb : unaryRelLanguage.Relations 1 := Unit.unit

/-- The positive universal sentence `∀' P(&0)` over `unaryRelLanguage`. -/
def forallUnaryRelSentence : unaryRelLanguage.Sentence := ∀' unaryRelSymb.boundedFormula₁ (&0)

/-- `forallUnaryRelSentence` is a positive sentence. -/
theorem isPositive_forallUnaryRelSentence : forallUnaryRelSentence.IsPositiveBotTop :=
  (BoundedFormula.IsAtomic.rel _ _).isPositiveBotTop.all

/-- `forallUnaryRelSentence` is a strict Horn sentence. -/
theorem isStrictHorn_forallUnaryRelSentence : forallUnaryRelSentence.IsStrictHorn :=
  (BoundedFormula.IsAtomic.rel _ _).isStrictHorn.all

/-- Structure on `Fin 2` interpreting `unaryRelSymb` as `Set.univ`. -/
@[instance_reducible]
def unaryRelUnivStructure : unaryRelLanguage.Structure (Fin 2) where
  funMap f _ := f.elim
  RelMap {n} r _ := match n, r with | 1, () => True | 0, r => r.elim | _ + 2, r => r.elim

/-- Structure on `Fin 2` interpreting `unaryRelSymb` as `{0}`. -/
@[instance_reducible]
def unaryRelZeroStructure : unaryRelLanguage.Structure (Fin 2) where
  funMap f _ := f.elim
  RelMap {n} r x := match n, r with | 1, () => x 0 = 0 | 0, r => r.elim | _ + 2, r => r.elim

/-- Constant `0` map on `Fin 2` as a `unaryRelLanguage`-homomorphism from `unaryRelUnivStructure`
to `unaryRelZeroStructure`. -/
def constZeroUnaryRelHom :
    @Hom unaryRelLanguage (Fin 2) (Fin 2) unaryRelUnivStructure unaryRelZeroStructure :=
  @Hom.mk unaryRelLanguage (Fin 2) (Fin 2) unaryRelUnivStructure unaryRelZeroStructure
    (fun _ ↦ 0) (fun f _ ↦ f.elim) fun {n} r _ _ ↦ match n, r with | 1, () => rfl

/-- Applying `constZeroUnaryRelHom` sends every element of `Fin 2` to `0`. -/
@[simp, grind =]
theorem constZeroUnaryRelHom_apply (x : Fin 2) : constZeroUnaryRelHom x = 0 := rfl

/-- `constZeroUnaryRelHom` is not surjective on the nontrivial carrier `Fin 2`. -/
theorem not_surjective_constZeroUnaryRelHom : ¬ Function.Surjective constZeroUnaryRelHom := by
  rintro h; obtain ⟨_, hx⟩ := h 1; exact Fin.zero_ne_one hx

/-- `forallUnaryRelSentence` holds in `(Fin 2, unaryRelUnivStructure)`. -/
theorem realize_univ_forallUnaryRelSentence :
    @Sentence.Realize unaryRelLanguage (Fin 2) unaryRelUnivStructure forallUnaryRelSentence := by
  let _ := unaryRelUnivStructure; intro _; trivial

/-- `forallUnaryRelSentence` fails in `(Fin 2, unaryRelZeroStructure)` at `1 : Fin 2`. -/
theorem not_realize_zero_forallUnaryRelSentence :
    ¬ @Sentence.Realize unaryRelLanguage (Fin 2) unaryRelZeroStructure forallUnaryRelSentence := by
  let _ := unaryRelZeroStructure
  rw [Sentence.Realize, Formula.Realize, forallUnaryRelSentence, BoundedFormula.realize_all]
  intro h
  have h1 := h 1
  rw [Relations.boundedFormula₁, BoundedFormula.realize_rel] at h1
  exact Fin.zero_ne_one.symm h1

/-- `forallUnaryRelSentence` is positive but not positive existential. -/
theorem not_isPositiveExistential_forallUnaryRelSentence :
    ¬ forallUnaryRelSentence.IsPositiveExistential := fun hpe ↦
  not_realize_zero_forallUnaryRelSentence
    (@Sentence.realize_hom_of_isPositiveExistential unaryRelLanguage (Fin 2) (Fin 2)
      unaryRelUnivStructure unaryRelZeroStructure _ _ _ constZeroUnaryRelHom _ hpe
      realize_univ_forallUnaryRelSentence)

/-- Sharpness of surjectivity for positive universal sentences on the nontrivial carrier `Fin 2`. -/
theorem exists_hom_not_realize_sentence_of_isPositive :
    Nontrivial (Fin 2) ∧ ¬ Function.Surjective constZeroUnaryRelHom ∧
      forallUnaryRelSentence.IsPositiveBotTop ∧
      @Sentence.Realize unaryRelLanguage (Fin 2) unaryRelUnivStructure forallUnaryRelSentence ∧
      ¬ @Sentence.Realize unaryRelLanguage (Fin 2) unaryRelZeroStructure forallUnaryRelSentence :=
  ⟨inferInstance, not_surjective_constZeroUnaryRelHom, isPositive_forallUnaryRelSentence,
    realize_univ_forallUnaryRelSentence, not_realize_zero_forallUnaryRelSentence⟩

/-- Over `Empty` with nontrivial factor `(Fin 2, unaryRelUnivStructure)`, `⊥` holds vacuously in
every factor. -/
theorem realize_empty_pi_factor_bot (i : Empty) :
    @Sentence.Realize unaryRelLanguage ((fun _ : Empty ↦ Fin 2) i) unaryRelUnivStructure ⊥ :=
  i.elim

/-- In the empty direct product `∀ i : Empty, Fin 2`, the Horn sentence `⊥` fails. -/
theorem not_realize_empty_pi_bot :
    ¬ @Sentence.Realize unaryRelLanguage (∀ _ : Empty, Fin 2)
        (@piStructure unaryRelLanguage Empty (fun _ ↦ Fin 2) fun _ ↦ unaryRelUnivStructure)
        ⊥ := by
  let _ : unaryRelLanguage.Structure (Fin 2) := unaryRelUnivStructure
  exact @Sentence.not_realize_bot unaryRelLanguage (∀ _ : Empty, Fin 2) inferInstance

/-- The Horn sentence `⊥` is not strict Horn. -/
theorem not_isStrictHorn_bot : ¬ (⊥ : unaryRelLanguage.Sentence).IsStrictHorn := by
  let _ : unaryRelLanguage.Structure (Fin 2) := unaryRelUnivStructure
  exact fun hsh ↦ not_realize_empty_pi_bot
    (Sentence.realize_pi_of_isStrictHorn hsh realize_empty_pi_factor_bot)

/-- Sharpness of `[Nonempty ι]` for general Horn direct-product preservation on `Fin 2`. -/
theorem exists_empty_pi_not_realize_sentence_of_isHorn :
    Nontrivial (Fin 2) ∧ (⊥ : unaryRelLanguage.Sentence).IsHorn ∧
      (∀ i : Empty,
        @Sentence.Realize unaryRelLanguage ((fun _ : Empty ↦ Fin 2) i) unaryRelUnivStructure ⊥) ∧
      ¬ @Sentence.Realize unaryRelLanguage (∀ _ : Empty, Fin 2)
          (@piStructure unaryRelLanguage Empty (fun _ ↦ Fin 2) fun _ ↦ unaryRelUnivStructure)
          ⊥ :=
  ⟨inferInstance, .bot, realize_empty_pi_factor_bot, not_realize_empty_pi_bot⟩

/-- The integral-domain zero-product sentence `∀ x ∀ y (x * y = 0 ⟹ x = 0 ⊔ y = 0)` over
`Language.ring`. -/
def noZeroDivisorsSentence : Language.ring.Sentence :=
  ∀' ∀' (((&0 * &1 : Language.ring.Term (Empty ⊕ Fin 2)).bdEqual 0) ⟹
    (((&0).bdEqual 0) ⊔ ((&1).bdEqual 0)))

/-- `noZeroDivisorsSentence` is a universal sentence. -/
theorem isUniversal_noZeroDivisorsSentence : noZeroDivisorsSentence.IsUniversal :=
  (((BoundedFormula.IsAtomic.equal _ _).isQF).imp
    (((BoundedFormula.IsAtomic.equal _ _).isQF).sup
      ((BoundedFormula.IsAtomic.equal _ _).isQF))).isUniversal.all.all

/-- The integral domain `ℤ` models `noZeroDivisorsSentence`. -/
theorem realize_int_noZeroDivisorsSentence :
    @Sentence.Realize Language.ring ℤ (Ring.compatibleRingOfRing ℤ).toStructure
      noZeroDivisorsSentence := by
  let _ : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ
  simp [noZeroDivisorsSentence, Sentence.Realize, Formula.Realize]

/-- The binary product `ℤ × ℤ` fails to model `noZeroDivisorsSentence`, witnessed at `x = (1, 0)`
and `y = (0, 1)`. -/
theorem not_realize_int_prod_noZeroDivisorsSentence :
    ¬ @Sentence.Realize Language.ring (ℤ × ℤ)
        (@prodStructure Language.ring ℤ ℤ
          (Ring.compatibleRingOfRing ℤ).toStructure (Ring.compatibleRingOfRing ℤ).toStructure)
        noZeroDivisorsSentence := by
  let _ : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ
  intro h
  simp only [noZeroDivisorsSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual] at h
  rcases h ((1 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ)) rfl with h10 | h01'
  · exact one_ne_zero (congrArg Prod.fst h10)
  · exact one_ne_zero (congrArg Prod.snd h01')

/-- `noZeroDivisorsSentence` is not a Horn sentence. -/
theorem not_isHorn_noZeroDivisorsSentence : ¬ noZeroDivisorsSentence.IsHorn := by
  let _ : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ
  exact fun hH ↦ not_realize_int_prod_noZeroDivisorsSentence
    (Sentence.realize_prod_of_isHorn hH realize_int_noZeroDivisorsSentence
      realize_int_noZeroDivisorsSentence)

/-- The singleton theory `{noZeroDivisorsSentence}` is not a Horn theory. -/
theorem not_isHorn_singleton_noZeroDivisorsSentence :
    ¬ ({noZeroDivisorsSentence} : Language.ring.Theory).IsHorn := fun hT ↦
  not_isHorn_noZeroDivisorsSentence (hT.isHorn_of_mem (Set.mem_singleton _))

/-- Sharpness of Horn structure for binary products on the nontrivial carrier `ℤ`:
`noZeroDivisorsSentence` holds in `ℤ` yet fails in `ℤ × ℤ`. -/
theorem exists_prod_not_realize_noZeroDivisorsSentence :
    Nontrivial ℤ ∧ noZeroDivisorsSentence.IsUniversal ∧ ¬ noZeroDivisorsSentence.IsHorn ∧
      @Sentence.Realize Language.ring ℤ (Ring.compatibleRingOfRing ℤ).toStructure
        noZeroDivisorsSentence ∧
      ¬ @Sentence.Realize Language.ring (ℤ × ℤ)
          (@prodStructure Language.ring ℤ ℤ
            (Ring.compatibleRingOfRing ℤ).toStructure (Ring.compatibleRingOfRing ℤ).toStructure)
          noZeroDivisorsSentence :=
  ⟨inferInstance, isUniversal_noZeroDivisorsSentence, not_isHorn_noZeroDivisorsSentence,
    realize_int_noZeroDivisorsSentence, not_realize_int_prod_noZeroDivisorsSentence⟩

end SharpnessWitnesses

end FirstOrder.Language
