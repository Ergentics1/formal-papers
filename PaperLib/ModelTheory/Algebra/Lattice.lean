module

public import PaperLib.ModelTheory.Algebra.ModelCompleteness
public import PaperLib.ModelTheory.Algebra.Ring
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Semantics.Preservation
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Irreducible

import TauCeti.ModelTheory.Complexity

/-!
# First-Order Theory of Lattices, Breadth, and Join-Irreducibility

Formalizes `FirstOrder.Language.lattice` (`{⊔, ⊓}`), its finite computable syntax, canonical
structure and morphism equivalences, equational axiomatization `FirstOrder.Language.Theory.lattice`
with model extraction and strict universal Horn complexity, first-order formulas for order, extrema,
join- and meet-irreducibility, join- and meet-primality, and join-dependency, finite lattice
breadth with tuple redundancy, self-duality, and universal-positive axiomatization
`breadthLeSentence`, universal/existential theory equality (`SameUniversalTheory`,
`SameExistentialTheory`) and positive theory helpers (`positiveTheory`), and `[Nontrivial]`
separation witnesses.

## Main declarations

- `FirstOrder.LatticeFunc`, `FirstOrder.Language.lattice`, `symbolsEquivFinTwo`,
  `instFintypeSymbols`, `card_lattice`, `instComputableLanguageLattice`.
- `FirstOrder.Lattice.CompatibleLattice`, `structureOfLattice`, `LatticeHom.toLHom`,
  `FirstOrder.Language.latticeHomEquiv`, `latticeEmbeddingEquiv`, `latticeEquivEquiv`.
- `FirstOrder.Lattice.LatticeAxiom`, `FirstOrder.Language.Theory.lattice`,
  `instIsUniversalLattice`, `isStrictHorn_lattice`, `models_lattice_iff`, `latticeOfModel`.
- `FirstOrder.Lattice.leFormula`, `realize_leFormula`, `botElementFormula`, `topElementFormula`,
  `joinIrredFormula`, `meetIrredFormula`, `joinPrimeFormula`, `meetPrimeFormula`,
  `joinDepFormula` and realization equivalences.
- `Lattice.HasBreadthLe`, `HasBreadthGt`, `breadth`, `hasBreadthLe_iff_tupleRedundancy`,
  `hasBreadthLe_orderDual_iff`, `breadth_orderDual`, `breadthLeSentence`,
  `realize_breadthLeSentence_iff`.
- `FirstOrder.Language.SameUniversalTheory`, `SameExistentialTheory`,
  `sameUniversalTheory_iff_sameExistentialTheory`, `positiveTheory`,
  `model_positiveTheory_of_surjective`.
- `[Nontrivial]` witnesses on `Bool`, `Fin 3`, `Fin n → Bool`, `Bool × Bool`, `Finset ℕ`, and
  `Submodule (ZMod 2) (Fin 2 → ZMod 2)`.
-/

@[expose] public section

namespace FirstOrder

/-! ### 1. First-Order Language of Lattices and Computability -/

/-- Function symbols for the join (`⊔`) and meet (`⊓`) operations of a lattice. -/
inductive LatticeFunc : ℕ → Type
  | sup : LatticeFunc 2
  | inf : LatticeFunc 2
  deriving DecidableEq

/-- The first-order language of lattices (`⊔`, `⊓`, empty relations). -/
def Language.lattice : Language.{0, 0} where
  Functions := LatticeFunc
  Relations := fun _ ↦ Empty
  deriving IsAlgebraic

namespace Lattice
open LatticeFunc Language

/-- The join symbol `⊔` in `Language.lattice`. -/
abbrev supFunc : Language.lattice.Functions 2 := .sup

/-- The meet symbol `⊓` in `Language.lattice`. -/
abbrev infFunc : Language.lattice.Functions 2 := .inf

/-- Term-level binary join `⊔` on `Language.lattice.Term α`. -/
instance (α : Type*) : Max (Language.lattice.Term α) := ⟨supFunc.apply₂⟩

/-- Term-level binary meet `⊓` on `Language.lattice.Term α`. -/
instance (α : Type*) : Min (Language.lattice.Term α) := ⟨infFunc.apply₂⟩

/-- Definitional unfolding of term-level join `t₁ ⊔ t₂` in `Language.lattice`. -/
theorem sup_def (α : Type*) (t₁ t₂ : Language.lattice.Term α) :
    t₁ ⊔ t₂ = supFunc.apply₂ t₁ t₂ := rfl

/-- Definitional unfolding of term-level meet `t₁ ⊓ t₂` in `Language.lattice`. -/
theorem inf_def (α : Type*) (t₁ t₂ : Language.lattice.Term α) :
    t₁ ⊓ t₂ = infFunc.apply₂ t₁ t₂ := rfl

end Lattice

namespace Language.lattice
open FirstOrder FirstOrder.Lattice

/-- Explicit bijection between the symbols of `FirstOrder.Language.lattice` and `Fin 2`. -/
def symbolsEquivFinTwo : Language.lattice.Symbols ≃ Fin 2 where
  toFun
    | .inl ⟨_, .sup⟩ => 0 | .inl ⟨_, .inf⟩ => 1 | .inr ⟨_, r⟩ => nomatch r
  invFun
    | 0 => .inl ⟨2, .sup⟩ | 1 => .inl ⟨2, .inf⟩
  left_inv
    | .inl ⟨_, .sup⟩ => rfl | .inl ⟨_, .inf⟩ => rfl | .inr ⟨_, r⟩ => nomatch r
  right_inv
    | 0 => rfl | 1 => rfl

/-- Finite symbol-type instance for `FirstOrder.Language.lattice`. -/
instance instFintypeSymbols : Fintype Language.lattice.Symbols :=
  Fintype.ofEquiv (Fin 2) symbolsEquivFinTwo.symm

/-- The first-order language `FirstOrder.Language.lattice` has cardinality `2`. -/
@[simp, grind =] theorem card_lattice : Language.lattice.card = 2 := by
  rw [Language.card, Cardinal.mk_congr symbolsEquivFinTwo, Cardinal.mk_fin]; rfl

private lemma computablePred_finiteRange (F : ℕ → Type) (enc : ∀ n, F n → ℕ)
    (l : List (Σ n, F n)) (hl : ∀ n (x : F n), ⟨n, x⟩ ∈ l) :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ x : F p.1, enc p.1 x = p.2 := by
  let pairs := l.map fun s ↦ (s.1, enc s.1 s.2)
  have hmem : Primrec fun p : ℕ × ℕ ↦ pairs.foldr (fun q acc ↦ decide (p = q) || acc) false :=
    Primrec.list_foldr (Primrec.const pairs) (Primrec.const false)
      (Primrec.or.comp ((Primrec.eq (α := ℕ × ℕ)).decide.comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  have hiff : ∀ (l' : List (ℕ × ℕ)) (p : ℕ × ℕ),
      (l'.foldr (fun q acc ↦ decide (p = q) || acc) false = true) ↔ p ∈ l' := by
    intro l' p; induction l' with | nil => simp | cons _ _ ih => simp [ih]
  refine ((Computable.computablePred (p := fun p : ℕ × ℕ ↦
      (pairs.foldr (fun q acc ↦ decide (p = q) || acc) false) = true)
    (hmem.to_comp.of_eq fun _ ↦ by simp)).of_eq (hiff pairs)).of_eq fun p ↦ ?_
  rcases p with ⟨n, c⟩
  simp only [pairs, List.mem_map, Prod.mk.injEq, Sigma.exists]
  exact ⟨fun ⟨_, x, _, h1, h2⟩ ↦ by subst h1; exact ⟨x, h2⟩, fun ⟨x, hx⟩ ↦ ⟨n, x, hl n x, rfl, hx⟩⟩

@[instance_reducible]
private def ofFiniteLists (L : Language.{0, 0})
    (ef : ∀ n, L.Functions n → ℕ) (hef : ∀ n, Function.Injective (ef n))
    (lf : List (Σ n, L.Functions n)) (hlf : ∀ n (f : L.Functions n), ⟨n, f⟩ ∈ lf)
    (er : ∀ n, L.Relations n → ℕ) (her : ∀ n, Function.Injective (er n))
    (lr : List (Σ n, L.Relations n)) (hlr : ∀ n (r : L.Relations n), ⟨n, r⟩ ∈ lr) :
    ComputableLanguage L where
  encodeFunc {n} := ef n; encodeFunc_injective {n} := hef n
  encodeRel {n} := er n; encodeRel_injective {n} := her n
  computablePred_funcRange := computablePred_finiteRange L.Functions ef lf hlf
  computablePred_relRange := computablePred_finiteRange L.Relations er lr hlr

/-- `FirstOrder.Language.lattice` is a computable language (`ComputableLanguage`). -/
@[no_expose]
instance instComputableLanguageLattice : ComputableLanguage Language.lattice :=
  ofFiniteLists Language.lattice
    (fun _ f ↦ match f with | .sup => 0 | .inf => 1)
    (fun _ f₁ f₂ h ↦ by cases f₁ <;> cases f₂ <;> first | rfl | cases h)
    [⟨2, .sup⟩, ⟨2, .inf⟩] (fun _ f ↦ by cases f <;> simp)
    (fun _ ↦ Empty.elim) (fun _ r ↦ r.elim) [] (fun _ r ↦ r.elim)

end Language.lattice

/-! ### 2. Compatible Lattice Structures and Morphism Equivalences -/

namespace Lattice
open Language Structure

/-- A type `L` with `[Max L]` and `[Min L]` is a `CompatibleLattice` when its
`Language.lattice.Structure` interprets `supFunc` and `infFunc` as `⊔` and `⊓`. -/
class CompatibleLattice (L : Type*) [Max L] [Min L] extends Language.lattice.Structure L where
  funMap_sup : ∀ x : Fin 2 → L, funMap supFunc x = x 0 ⊔ x 1
  funMap_inf : ∀ x : Fin 2 → L, funMap infFunc x = x 0 ⊓ x 1

export CompatibleLattice (funMap_sup funMap_inf)
attribute [simp] funMap_sup funMap_inf

section CompatibleRealize
variable {L : Type*} [Max L] [Min L] [CompatibleLattice L]

/-- Realizing a term join `x ⊔ y` evaluates to the lattice join. -/
@[simp, grind =] theorem realize_sup {α : Type*} (x y : Language.lattice.Term α) (v : α → L) :
    (x ⊔ y).realize v = x.realize v ⊔ y.realize v := by simp [sup_def]

/-- Realizing a term meet `x ⊓ y` evaluates to the lattice meet. -/
@[simp, grind =] theorem realize_inf {α : Type*} (x y : Language.lattice.Term α) (v : α → L) :
    (x ⊓ y).realize v = x.realize v ⊓ y.realize v := by simp [inf_def]

end CompatibleRealize

/-- Canonical `CompatibleLattice L` induced by `[Max L] [Min L]`. -/
@[instance_reducible]
def compatibleLatticeOfOps (L : Type*) [Max L] [Min L] : CompatibleLattice L where
  funMap {n} f := match n, f with | _, .sup => fun x ↦ x 0 ⊔ x 1 | _, .inf => fun x ↦ x 0 ⊓ x 1
  RelMap r := nomatch r
  funMap_sup _ := rfl; funMap_inf _ := rfl

/-- Canonical `Language.lattice.Structure` on a lattice `L` (marked `@[instance_reducible]`). -/
@[instance_reducible]
def structureOfLattice (L : Type*) [_root_.Lattice L] : Language.lattice.Structure L :=
  (compatibleLatticeOfOps L).toStructure

end Lattice

section LatticeMorphisms
open FirstOrder.Lattice

/-- Every `LatticeHom L₁ L₂` induces a `Language.lattice`-homomorphism `L₁ →[Language.lattice] L₂`.
-/
def _root_.LatticeHom.toLHom {L₁ L₂ : Type*} [_root_.Lattice L₁] [_root_.Lattice L₂]
    [CompatibleLattice L₁] [CompatibleLattice L₂] (φ : LatticeHom L₁ L₂) :
    L₁ →[Language.lattice] L₂ where
  toFun := φ; map_fun' {n} f x := by cases f <;> simp [map_sup, map_inf]
  map_rel' {_} r := nomatch r

/-- Evaluation of `φ.toLHom` at `x` equals `φ x`. -/
@[simp, grind =] theorem _root_.LatticeHom.toLHom_apply {L₁ L₂ : Type*} [_root_.Lattice L₁]
    [_root_.Lattice L₂] [CompatibleLattice L₁] [CompatibleLattice L₂] (φ : LatticeHom L₁ L₂)
    (x : L₁) : φ.toLHom x = φ x := rfl

namespace Language
variable (L₁ L₂ : Type*) [_root_.Lattice L₁] [_root_.Lattice L₂]
  [CompatibleLattice L₁] [CompatibleLattice L₂]

/-- Bijection between `L₁ →[Language.lattice] L₂` and `LatticeHom L₁ L₂`. -/
def latticeHomEquiv : (L₁ →[Language.lattice] L₂) ≃ LatticeHom L₁ L₂ where
  toFun f := { toFun := f, map_sup' := fun x y ↦ by simpa using f.map_fun supFunc ![x, y]
               map_inf' := fun x y ↦ by simpa using f.map_fun infFunc ![x, y] }
  invFun φ := φ.toLHom
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl

/-- Applying `latticeHomEquiv` preserves underlying values. -/
@[simp, grind =] theorem latticeHomEquiv_apply (f : L₁ →[Language.lattice] L₂) (x : L₁) :
    latticeHomEquiv L₁ L₂ f x = f x := rfl

/-- Applying `(latticeHomEquiv _ _).symm` preserves underlying values. -/
@[simp, grind =] theorem latticeHomEquiv_symm_apply (φ : LatticeHom L₁ L₂) (x : L₁) :
    (latticeHomEquiv L₁ L₂).symm φ x = φ x := rfl

/-- Bijection between `L₁ ↪[Language.lattice] L₂` and injective lattice homomorphisms. -/
def latticeEmbeddingEquiv :
    (L₁ ↪[Language.lattice] L₂) ≃ {f : LatticeHom L₁ L₂ // Function.Injective f} where
  toFun f := ⟨latticeHomEquiv L₁ L₂ f.toHom, f.injective⟩
  invFun f := Embedding.ofInjective (f := (latticeHomEquiv L₁ L₂).symm f.1) f.2
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl

/-- Applying `latticeEmbeddingEquiv` preserves underlying values. -/
@[simp, grind =] theorem latticeEmbeddingEquiv_apply (f : L₁ ↪[Language.lattice] L₂) (x : L₁) :
    (latticeEmbeddingEquiv L₁ L₂ f).1 x = f x := rfl

/-- Applying `(latticeEmbeddingEquiv _ _).symm` preserves underlying values. -/
@[simp, grind =] theorem latticeEmbeddingEquiv_symm_apply
    (f : {f : LatticeHom L₁ L₂ // Function.Injective f}) (x : L₁) :
    (latticeEmbeddingEquiv L₁ L₂).symm f x = f.1 x := rfl

/-- Bijection between `L₁ ≃[Language.lattice] L₂` and order isomorphisms `L₁ ≃o L₂`. -/
def latticeEquivEquiv : (L₁ ≃[Language.lattice] L₂) ≃ (L₁ ≃o L₂) where
  toFun e :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {x y} ↦ by
        have hsup : e (x ⊔ y) = e x ⊔ e y := by simpa using e.map_fun supFunc ![x, y]
        change e x ≤ e y ↔ x ≤ y
        rw [← sup_eq_right, ← sup_eq_right, ← hsup, e.injective.eq_iff] }
  invFun e :=
    { toEquiv := e.toEquiv
      map_fun' := fun {n} f x ↦ by cases f <;> simp [map_sup, map_inf]
      map_rel' := fun {_} r ↦ nomatch r }
  left_inv _ := Language.Equiv.ext fun _ ↦ rfl
  right_inv _ := RelIso.ext fun _ ↦ rfl

/-- Applying `latticeEquivEquiv` preserves underlying values. -/
@[simp, grind =] theorem latticeEquivEquiv_apply (e : L₁ ≃[Language.lattice] L₂) (x : L₁) :
    latticeEquivEquiv L₁ L₂ e x = e x := rfl

/-- Applying `(latticeEquivEquiv _ _).symm` preserves underlying values. -/
@[simp, grind =] theorem latticeEquivEquiv_symm_apply (e : L₁ ≃o L₂) (x : L₁) :
    (latticeEquivEquiv L₁ L₂).symm e x = e x := rfl

end Language
end LatticeMorphisms

/-! ### 3. Equational Lattice Theory, Complexity, and Model Extraction -/

namespace Lattice
open Language Structure BoundedFormula

/-- Index type for the six minimal equational lattice axioms (`Lattice.mk'`). -/
inductive LatticeAxiom : Type
  | supComm | supAssoc | infComm | infAssoc | supInfSelf | infSupSelf
  deriving DecidableEq

/-- Explicit finite enumeration of all six minimal lattice axioms. -/
instance instFintypeLatticeAxiom : Fintype LatticeAxiom where
  elems := {.supComm, .supAssoc, .infComm, .infAssoc, .supInfSelf, .infSupSelf}
  complete := fun ax ↦ by cases ax <;> decide

/-- Universal equational `Language.lattice`-sentence for each `LatticeAxiom`. -/
@[simp] def LatticeAxiom.toSentence : LatticeAxiom → Language.lattice.Sentence
  | .supComm => ∀' ∀' ((&0 ⊔ &1 : Language.lattice.Term (Empty ⊕ Fin 2)) =' (&1 ⊔ &0))
  | .supAssoc =>
    ∀' ∀' ∀' (((&0 ⊔ &1 : Language.lattice.Term (Empty ⊕ Fin 3)) ⊔ &2) =' (&0 ⊔ (&1 ⊔ &2)))
  | .infComm => ∀' ∀' ((&0 ⊓ &1 : Language.lattice.Term (Empty ⊕ Fin 2)) =' (&1 ⊓ &0))
  | .infAssoc =>
    ∀' ∀' ∀' (((&0 ⊓ &1 : Language.lattice.Term (Empty ⊕ Fin 3)) ⊓ &2) =' (&0 ⊓ (&1 ⊓ &2)))
  | .supInfSelf => ∀' ∀' ((&0 ⊔ (&0 ⊓ &1) : Language.lattice.Term (Empty ⊕ Fin 2)) =' &0)
  | .infSupSelf => ∀' ∀' ((&0 ⊓ (&0 ⊔ &1) : Language.lattice.Term (Empty ⊕ Fin 2)) =' &0)

/-- Algebraic law on `L` corresponding to each `LatticeAxiom`. -/
@[simp] def LatticeAxiom.toProp (L : Type*) [Max L] [Min L] : LatticeAxiom → Prop
  | .supComm => ∀ a b : L, a ⊔ b = b ⊔ a
  | .supAssoc => ∀ a b c : L, (a ⊔ b) ⊔ c = a ⊔ (b ⊔ c)
  | .infComm => ∀ a b : L, a ⊓ b = b ⊓ a
  | .infAssoc => ∀ a b c : L, (a ⊓ b) ⊓ c = a ⊓ (b ⊓ c)
  | .supInfSelf => ∀ a b : L, a ⊔ (a ⊓ b) = a
  | .infSupSelf => ∀ a b : L, a ⊓ (a ⊔ b) = a

/-- In a compatible structure `L`, `ax.toSentence` holds iff `ax.toProp L` holds. -/
@[grind =] theorem LatticeAxiom.realize_toSentence_iff_toProp {L : Type*} [Max L] [Min L]
    [CompatibleLattice L] (ax : LatticeAxiom) : L ⊨ ax.toSentence ↔ ax.toProp L := by
  cases ax <;> simp [Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Every minimal lattice axiom sentence is universal (`IsUniversal`). -/
theorem LatticeAxiom.isUniversal_toSentence (ax : LatticeAxiom) : ax.toSentence.IsUniversal := by
  cases ax <;> first | exact (IsAtomic.equal _ _).isUniversal.all.all.all
                      | exact (IsAtomic.equal _ _).isUniversal.all.all

/-- Every minimal lattice axiom sentence is the universal closure of a strict Horn matrix. -/
theorem LatticeAxiom.exists_isStrictHorn_alls (ax : LatticeAxiom) :
    ∃ (n : ℕ) (φ : Language.lattice.BoundedFormula Empty n),
      φ.IsStrictHornMatrix ∧ ax.toSentence = φ.alls := by
  cases ax with
  | supComm | infComm | supInfSelf | infSupSelf => exact ⟨2, _, .of_isAtomic (.equal _ _), rfl⟩
  | supAssoc | infAssoc => exact ⟨3, _, .of_isAtomic (.equal _ _), rfl⟩

/-- The first-order equational theory of lattices over `FirstOrder.Language.lattice`. -/
def _root_.FirstOrder.Language.Theory.lattice : Language.lattice.Theory :=
  Set.range LatticeAxiom.toSentence

/-- Membership characterization for `FirstOrder.Language.Theory.lattice`. -/
@[simp, grind =] theorem _root_.FirstOrder.Language.Theory.mem_lattice_iff
    {σ : Language.lattice.Sentence} : σ ∈ Theory.lattice ↔ ∃ ax : LatticeAxiom, ax.toSentence = σ :=
  Iff.rfl

end Lattice

namespace Language.Theory
open FirstOrder.Lattice

/-- `Theory.lattice` is a universal (`Π₁`) first-order theory. -/
instance instIsUniversalLattice : Theory.lattice.IsUniversal :=
  ⟨by rintro _ ⟨ax, rfl⟩; exact ax.isUniversal_toSentence⟩

/-- `Theory.lattice` is a strict universal Horn theory (`IsUniversalStrictHorn`). -/
instance isUniversalStrictHorn_lattice : Theory.lattice.IsUniversalStrictHorn :=
  ⟨by rintro _ ⟨ax, rfl⟩; exact ax.exists_isStrictHorn_alls⟩

/-- `Theory.lattice` is a strict Horn theory (`Theory.IsStrictHorn`). -/
instance isStrictHorn_lattice : Theory.lattice.IsStrictHorn :=
  ⟨by rintro _ ⟨ax, rfl⟩; obtain ⟨_, _, hφ, heq⟩ := ax.exists_isStrictHorn_alls
      exact heq ▸ hφ.isStrictHorn_alls⟩

end Language.Theory

namespace Lattice
open Language Structure

/-- Semantic characterization of `Theory.lattice` on any compatible `[Max L] [Min L]`. -/
@[simp, grind =] theorem models_lattice_iff {L : Type*} [Max L] [Min L] [CompatibleLattice L] :
    L ⊨ Theory.lattice ↔
      (∀ a b : L, a ⊔ b = b ⊔ a) ∧ (∀ a b c : L, a ⊔ b ⊔ c = a ⊔ (b ⊔ c)) ∧
      (∀ a b : L, a ⊓ b = b ⊓ a) ∧ (∀ a b c : L, a ⊓ b ⊓ c = a ⊓ (b ⊓ c)) ∧
      (∀ a b : L, a ⊔ a ⊓ b = a) ∧ (∀ a b : L, a ⊓ (a ⊔ b) = a) := by
  rw [Theory.model_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ σ hσ ↦ ?_⟩
  · exact (LatticeAxiom.realize_toSentence_iff_toProp .supComm).mp (h _ ⟨.supComm, rfl⟩)
  · exact (LatticeAxiom.realize_toSentence_iff_toProp .supAssoc).mp (h _ ⟨.supAssoc, rfl⟩)
  · exact (LatticeAxiom.realize_toSentence_iff_toProp .infComm).mp (h _ ⟨.infComm, rfl⟩)
  · exact (LatticeAxiom.realize_toSentence_iff_toProp .infAssoc).mp (h _ ⟨.infAssoc, rfl⟩)
  · exact (LatticeAxiom.realize_toSentence_iff_toProp .supInfSelf).mp (h _ ⟨.supInfSelf, rfl⟩)
  · exact (LatticeAxiom.realize_toSentence_iff_toProp .infSupSelf).mp (h _ ⟨.infSupSelf, rfl⟩)
  · rcases hσ with ⟨ax, rfl⟩; rw [ax.realize_toSentence_iff_toProp]; cases ax <;> assumption

/-- Every compatible lattice models `Theory.lattice`. -/
instance instModelLatticeOfCompatibleLattice {L : Type*} [_root_.Lattice L] [CompatibleLattice L] :
    L ⊨ Theory.lattice :=
  models_lattice_iff.mpr
    ⟨sup_comm, sup_assoc, inf_comm, inf_assoc, @sup_inf_self L _, @inf_sup_self L _⟩

/-- The `Max` operation extracted from a `Language.lattice.Structure`. -/
@[instance_reducible] def supOfLatticeStructure (L : Type*) [Language.lattice.Structure L] :
    Max L := ⟨fun x y ↦ funMap supFunc ![x, y]⟩

/-- The `Min` operation extracted from a `Language.lattice.Structure`. -/
@[instance_reducible] def infOfLatticeStructure (L : Type*) [Language.lattice.Structure L] :
    Min L := ⟨fun x y ↦ funMap infFunc ![x, y]⟩

section ExtractLattice
attribute [local instance] supOfLatticeStructure infOfLatticeStructure

/-- Compatibility of extracted operations with the ambient `Language.lattice.Structure`. -/
@[instance_reducible] def compatibleLatticeOfLatticeStructure (L : Type*)
    [Language.lattice.Structure L] : CompatibleLattice L where
  funMap_sup x := congrArg (funMap supFunc) (funext fun i ↦ by fin_cases i <;> rfl)
  funMap_inf x := congrArg (funMap infFunc) (funext fun i ↦ by fin_cases i <;> rfl)

attribute [local instance] compatibleLatticeOfLatticeStructure

/-- Algebraic axiom extraction from a model of `Theory.lattice`. -/
theorem latticeAxiom_toProp_of_model (L : Type*) [Language.lattice.Structure L]
    [L ⊨ Theory.lattice] (ax : LatticeAxiom) : ax.toProp L :=
  (ax.realize_toSentence_iff_toProp).mp
    (Theory.realize_sentence_of_mem Theory.lattice (Set.mem_range_self ax))

/-- Canonical `_root_.Lattice` structure extracted from any model of `Theory.lattice`. -/
@[instance_reducible] def latticeOfModel (L : Type*) [Language.lattice.Structure L]
    [L ⊨ Theory.lattice] : _root_.Lattice L :=
  _root_.Lattice.mk'
    (latticeAxiom_toProp_of_model L .supComm) (latticeAxiom_toProp_of_model L .supAssoc)
    (latticeAxiom_toProp_of_model L .infComm) (latticeAxiom_toProp_of_model L .infAssoc)
    (latticeAxiom_toProp_of_model L .supInfSelf) (latticeAxiom_toProp_of_model L .infSupSelf)

end ExtractLattice

/-- Compatibility of `latticeOfModel L` with the ambient `Language.lattice.Structure L`. -/
@[instance_reducible] def compatibleLatticeOfModel (L : Type*) [Language.lattice.Structure L]
    [L ⊨ Theory.lattice] :
    @CompatibleLattice L (latticeOfModel L).toMax (latticeOfModel L).toMin :=
  compatibleLatticeOfLatticeStructure L

/-- Interpreting `latticeOfModel L` via `structureOfLattice` recovers the ambient structure. -/
theorem structureOfLattice_latticeOfModel (L : Type*) [Language.lattice.Structure L]
    [L ⊨ Theory.lattice] :
    @structureOfLattice L (latticeOfModel L) = ‹Language.lattice.Structure L› := by
  apply Language.Structure.ext
  · funext n f xs
    cases f with
    | sup => change funMap supFunc ![xs 0, xs 1] = funMap supFunc xs
             congr 1; funext i; fin_cases i <;> rfl
    | inf => change funMap infFunc ![xs 0, xs 1] = funMap infFunc xs
             congr 1; funext i; fin_cases i <;> rfl
  · funext _ r _; exact nomatch r

end Lattice

/-! ### 4. First-Order Lattice Formulas: Order, Extrema, Irreducibility, and Dependency -/

namespace Lattice
open Language BoundedFormula

/-- First-order order formula `s ≤ t` defined as `(s ⊔ t) =' t`. -/
def leFormula {α : Type*} (s t : Language.lattice.Term α) : Language.lattice.Formula α :=
  (s ⊔ t).equal t

/-- Definitional unfolding of `leFormula`. -/
theorem leFormula_def {α : Type*} (s t : Language.lattice.Term α) :
    leFormula s t = (s ⊔ t).equal t := rfl

/-- Bounded version of the order formula `(s ⊔ t) =' t`. -/
def leBdFormula {α : Type*} {n : ℕ} (s t : Language.lattice.Term (α ⊕ Fin n)) :
    Language.lattice.BoundedFormula α n := (s ⊔ t) =' t

section FormulaRealize
variable {L : Type*} [_root_.Lattice L] [CompatibleLattice L]

/-- Realization of `leFormula s t` is `s.realize v ≤ t.realize v`. -/
@[simp, grind =] theorem realize_leFormula {α : Type*} (s t : Language.lattice.Term α) (v : α → L) :
    (leFormula s t).Realize v ↔ s.realize v ≤ t.realize v := by
  simp [leFormula, Formula.realize_equal, sup_eq_right]

/-- Realization of `leBdFormula s t` is `s.realize (Sum.elim v xs) ≤ t.realize (Sum.elim v xs)`. -/
@[simp, grind =] theorem realize_leBdFormula {α : Type*} {n : ℕ}
    (s t : Language.lattice.Term (α ⊕ Fin n)) (v : α → L) (xs : Fin n → L) :
    (leBdFormula s t).Realize v xs ↔
      s.realize (Sum.elim v xs) ≤ t.realize (Sum.elim v xs) := by
  simp [leBdFormula, sup_eq_right]

end FormulaRealize

/-- Bounded unary formula `∀ y, x ≤ y` expressing minimality (`IsMin`). -/
def botElementFormula : Language.lattice.BoundedFormula Empty 1 :=
  ∀' leBdFormula (&0 : Language.lattice.Term (Empty ⊕ Fin 2)) &1

/-- Bounded unary formula `∀ y, y ≤ x` expressing maximality (`IsMax`). -/
def topElementFormula : Language.lattice.BoundedFormula Empty 1 :=
  ∀' leBdFormula (&1 : Language.lattice.Term (Empty ⊕ Fin 2)) &0

/-- Bounded unary formula expressing join-irreducibility (`SupIrred`) of `&0`. -/
def joinIrredFormula : Language.lattice.BoundedFormula Empty 1 :=
  (∼botElementFormula) ⊓ (∀' ∀' (((&1 ⊔ &2 : Language.lattice.Term (Empty ⊕ Fin 3)) =' &0) ⟹
    ((&1 =' &0) ⊔ (&2 =' &0))))

/-- Bounded unary formula expressing meet-irreducibility (`InfIrred`) of `&0`. -/
def meetIrredFormula : Language.lattice.BoundedFormula Empty 1 :=
  (∼topElementFormula) ⊓ (∀' ∀' (((&1 ⊓ &2 : Language.lattice.Term (Empty ⊕ Fin 3)) =' &0) ⟹
    ((&1 =' &0) ⊔ (&2 =' &0))))

/-- Bounded unary formula expressing join-primality (`SupPrime`) of `&0`. -/
def joinPrimeFormula : Language.lattice.BoundedFormula Empty 1 :=
  (∼botElementFormula) ⊓
    (∀' ∀' (leBdFormula (&0 : Language.lattice.Term (Empty ⊕ Fin 3)) (&1 ⊔ &2) ⟹
      (leBdFormula &0 &1 ⊔ leBdFormula &0 &2)))

/-- Bounded unary formula expressing meet-primality (`InfPrime`) of `&0`. -/
def meetPrimeFormula : Language.lattice.BoundedFormula Empty 1 :=
  (∼topElementFormula) ⊓ (∀' ∀' (leBdFormula (&1 ⊓ &2 : Language.lattice.Term (Empty ⊕ Fin 3)) &0 ⟹
    (leBdFormula &1 &0 ⊔ leBdFormula &2 &0)))

/-- Bounded binary formula expressing join-dependency `u D v`. -/
def joinDepFormula : Language.lattice.BoundedFormula Empty 2 :=
  (∼((&0 : Language.lattice.Term (Empty ⊕ Fin 2)) =' &1)) ⊓ (joinIrredFormula.liftAt 1 0) ⊓
    (∃' (leBdFormula (&0 : Language.lattice.Term (Empty ⊕ Fin 3)) (&1 ⊔ &2) ⊓
      ∀' ((leBdFormula (&3 : Language.lattice.Term (Empty ⊕ Fin 4)) &1 ⊓ ∼(&3 =' &1)) ⟹
        ∼(leBdFormula &0 (&3 ⊔ &2)))))

section BoundedFormulaRealize
variable {L : Type*} [_root_.Lattice L] [CompatibleLattice L]

omit [CompatibleLattice L] in
private lemma isMin_iff_forall_le (x : L) : IsMin x ↔ ∀ y : L, x ≤ y :=
  ⟨fun hx _ ↦ le_trans (hx inf_le_left) inf_le_right, fun h _ _ ↦ h _⟩

omit [CompatibleLattice L] in
private lemma isMax_iff_forall_ge (x : L) : IsMax x ↔ ∀ y : L, y ≤ x :=
  ⟨fun hx _ ↦ le_trans le_sup_left (hx le_sup_right), fun h _ _ ↦ h _⟩

/-- `botElementFormula` holds at `xs` iff `IsMin (xs 0)`. -/
@[simp, grind =] theorem realize_botElementFormula_iff (v : Empty → L) (xs : Fin 1 → L) :
    botElementFormula.Realize v xs ↔ IsMin (xs 0) := by
  simp [botElementFormula, isMin_iff_forall_le, Fin.snoc]

/-- In `[OrderBot L]`, `botElementFormula` holds at `xs` iff `xs 0 = ⊥`. -/
theorem realize_botElementFormula_iff_eq_bot [_root_.OrderBot L] (v : Empty → L) (xs : Fin 1 → L) :
    botElementFormula.Realize v xs ↔ xs 0 = ⊥ := by
  rw [realize_botElementFormula_iff, isMin_iff_eq_bot]

/-- `topElementFormula` holds at `xs` iff `IsMax (xs 0)`. -/
@[simp, grind =] theorem realize_topElementFormula_iff (v : Empty → L) (xs : Fin 1 → L) :
    topElementFormula.Realize v xs ↔ IsMax (xs 0) := by
  simp [topElementFormula, isMax_iff_forall_ge, Fin.snoc]

/-- In `[OrderTop L]`, `topElementFormula` holds at `xs` iff `xs 0 = ⊤`. -/
theorem realize_topElementFormula_iff_eq_top [_root_.OrderTop L] (v : Empty → L) (xs : Fin 1 → L) :
    topElementFormula.Realize v xs ↔ xs 0 = ⊤ := by
  rw [realize_topElementFormula_iff, isMax_iff_eq_top]

/-- `joinIrredFormula` holds at `xs` iff `SupIrred (xs 0)`. -/
@[simp, grind =] theorem realize_joinIrredFormula_iff (v : Empty → L) (xs : Fin 1 → L) :
    joinIrredFormula.Realize v xs ↔ SupIrred (xs 0) := by
  simp [joinIrredFormula, SupIrred, Fin.snoc]

/-- `meetIrredFormula` holds at `xs` iff `InfIrred (xs 0)`. -/
@[simp, grind =] theorem realize_meetIrredFormula_iff (v : Empty → L) (xs : Fin 1 → L) :
    meetIrredFormula.Realize v xs ↔ InfIrred (xs 0) := by
  simp [meetIrredFormula, InfIrred, Fin.snoc]

/-- `joinPrimeFormula` holds at `xs` iff `SupPrime (xs 0)`. -/
@[simp, grind =] theorem realize_joinPrimeFormula_iff (v : Empty → L) (xs : Fin 1 → L) :
    joinPrimeFormula.Realize v xs ↔ SupPrime (xs 0) := by
  simp [joinPrimeFormula, SupPrime, Fin.snoc]

/-- `meetPrimeFormula` holds at `xs` iff `InfPrime (xs 0)`. -/
@[simp, grind =] theorem realize_meetPrimeFormula_iff (v : Empty → L) (xs : Fin 1 → L) :
    meetPrimeFormula.Realize v xs ↔ InfPrime (xs 0) := by
  simp [meetPrimeFormula, InfPrime, Fin.snoc]

/-- `joinDepFormula` holds at `xs : Fin 2 → L` iff `xs 0` is join-dependent on `xs 1`. -/
@[simp, grind =] theorem realize_joinDepFormula_iff (v : Empty → L) (xs : Fin 2 → L) :
    joinDepFormula.Realize v xs ↔
      xs 0 ≠ xs 1 ∧ SupIrred (xs 1) ∧
        ∃ q : L, xs 0 ≤ xs 1 ⊔ q ∧ ∀ s : L, s < xs 1 → ¬ (xs 0 ≤ s ⊔ q) := by
  rw [joinDepFormula, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_liftAt_one (m := 0) (n := 1) (Nat.zero_le 1),
    realize_joinIrredFormula_iff]
  simp [Fin.snoc, lt_iff_le_and_ne, and_assoc]

end BoundedFormulaRealize
end Lattice

/-! ### 5. Lattice Breadth, Tuple Redundancy, Self-Duality, and Universal Sentence -/

namespace Lattice
section Breadth

/-- A lattice `L` has *breadth at most `n`* if every join `a` of a nonempty finite subset `S`
equals the join of a nonempty subset `T ⊆ S` with `T.card ≤ n`. -/
def HasBreadthLe (L : Type*) [_root_.Lattice L] (n : ℕ) : Prop :=
  ∀ (a : L) (S : Finset L) (hS : S.Nonempty),
    S.sup' hS id = a → ∃ (T : Finset L) (hT : T.Nonempty), T ⊆ S ∧ T.card ≤ n ∧ T.sup' hT id = a

/-- Definitional unfolding of `Lattice.HasBreadthLe`. -/
theorem hasBreadthLe_def (L : Type*) [_root_.Lattice L] (n : ℕ) :
    HasBreadthLe L n = ∀ (a : L) (S : Finset L) (hS : S.Nonempty), S.sup' hS id = a →
      ∃ (T : Finset L) (hT : T.Nonempty), T ⊆ S ∧ T.card ≤ n ∧ T.sup' hT id = a := rfl

/-- A lattice `L` has *breadth strictly greater than `n`* if `¬ HasBreadthLe L n`. -/
def HasBreadthGt (L : Type*) [_root_.Lattice L] (n : ℕ) : Prop := ¬ HasBreadthLe L n

/-- Characterization of `HasBreadthGt L n`. -/
@[simp, grind =] theorem hasBreadthGt_iff {L : Type*} [_root_.Lattice L] {n : ℕ} :
    HasBreadthGt L n ↔ ¬ HasBreadthLe L n := Iff.rfl

/-- The *breadth* `breadth L : ℕ∞` is the infimum of all `n : ℕ` with `HasBreadthLe L n`. -/
noncomputable def breadth (L : Type*) [_root_.Lattice L] : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = n ∧ HasBreadthLe L n}

/-- Definitional unfolding of `Lattice.breadth`. -/
theorem breadth_def (L : Type*) [_root_.Lattice L] :
    breadth L = sInf {k : ℕ∞ | ∃ n : ℕ, k = n ∧ HasBreadthLe L n} := rfl

/-- Monotonicity of `HasBreadthLe L` in the breadth bound `n`. -/
theorem HasBreadthLe.mono {L : Type*} [_root_.Lattice L] {m n : ℕ}
    (h : HasBreadthLe L m) (hmn : m ≤ n) : HasBreadthLe L n := fun a S hS ha ↦ by
  obtain ⟨T, hT, hTS, hcard, hjoin⟩ := h a S hS ha
  exact ⟨T, hT, hTS, hcard.trans hmn, hjoin⟩

/-- `HasBreadthLe L 0` holds if and only if `L` is empty. -/
theorem hasBreadthLe_zero_iff (L : Type*) [_root_.Lattice L] : HasBreadthLe L 0 ↔ IsEmpty L := by
  refine ⟨fun h ↦ ⟨fun a ↦ ?_⟩, fun h a _ _ _ ↦ False.elim (h.false a)⟩
  obtain ⟨T, hT, -, hcard, -⟩ := h a {a} (Finset.singleton_nonempty a) (Finset.sup'_singleton id)
  have hpos : 0 < T.card := Finset.card_pos.mpr hT; omega

/-- `HasBreadthLe L n` holds if and only if `breadth L ≤ n`. -/
@[simp, grind =] theorem hasBreadthLe_iff_breadth_le {L : Type*} [_root_.Lattice L] {n : ℕ} :
    HasBreadthLe L n ↔ breadth L ≤ n := by
  refine ⟨fun h ↦ sInf_le ⟨n, rfl, h⟩, fun h ↦ ?_⟩
  have hlt : breadth L < (n + 1 : ℕ∞) := lt_of_le_of_lt h (by norm_cast; omega)
  rw [breadth_def, sInf_lt_iff] at hlt
  obtain ⟨k, ⟨m, rfl, hm⟩, hkm⟩ := hlt
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Nat.cast_lt.mp
    (by simpa [Nat.cast_add, Nat.cast_one] using hkm : (m : ℕ∞) < ((n + 1 : ℕ) : ℕ∞)))
  exact hm.mono hmn

/-- `HasBreadthGt L n` holds if and only if `(n : ℕ∞) < breadth L`. -/
theorem hasBreadthGt_iff_lt_breadth {L : Type*} [_root_.Lattice L] {n : ℕ} :
    HasBreadthGt L n ↔ (n : ℕ∞) < breadth L := by
  rw [hasBreadthGt_iff, hasBreadthLe_iff_breadth_le, not_le]

/-- `breadth L = ⊤` if and only if `L` fails `HasBreadthLe L n` for every `n : ℕ`. -/
theorem breadth_eq_top_iff {L : Type*} [_root_.Lattice L] :
    breadth L = ⊤ ↔ ∀ n : ℕ, ¬ HasBreadthLe L n := by
  refine ⟨fun h n hn ↦ ?_, fun h ↦ eq_top_iff.mpr <| le_sInf ?_⟩
  · have hle : breadth L ≤ n := hasBreadthLe_iff_breadth_le.mp hn
    rw [h] at hle; exact not_le_of_gt (WithTop.coe_lt_top n) hle
  · rintro k ⟨n, rfl, hn⟩; exact False.elim (h n hn)

private lemma hasBreadthLe_of_orderIso {A B : Type*} [_root_.Lattice A] [_root_.Lattice B]
    (φ : A ≃o B) {n : ℕ} (hA : HasBreadthLe A n) : HasBreadthLe B n := by
  classical
  intro b S hS hb
  let S' : Finset A := S.image φ.symm
  have hS' : S'.Nonempty := hS.image φ.symm
  have hsup : S'.sup' hS' id = φ.symm b := by
    rw [Finset.sup'_image, ← hb]
    exact le_antisymm
      (Finset.sup'_le hS _ fun x hx ↦ OrderHomClass.mono φ.symm (Finset.le_sup' id hx))
      (φ.symm_apply_le.mpr (Finset.sup'_le hS _ fun x hx ↦
        (φ.apply_symm_apply x).symm ▸ OrderHomClass.mono φ (Finset.le_sup' (f := id ∘ φ.symm) hx)))
  obtain ⟨T', hT', hT'S', hcard, hjoin⟩ := hA (φ.symm b) S' hS' hsup
  refine ⟨T'.image φ, hT'.image φ, ?_, Finset.card_image_le.trans hcard, ?_⟩
  · intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp (hT'S' hx) with ⟨z, hz, rfl⟩; simpa using hz
  · rw [Finset.sup'_image]
    refine le_antisymm
      (Finset.sup'_le hT' _ fun x hx ↦
        (φ.apply_symm_apply b) ▸ OrderHomClass.mono φ (hjoin ▸ Finset.le_sup' id hx)) ?_
    have hb' : φ (T'.sup' hT' id) = b := by rw [hjoin, φ.apply_symm_apply]
    rw [← hb', ← φ.apply_symm_apply (T'.sup' hT' (id ∘ φ))]
    exact φ.le_iff_le.mpr (Finset.sup'_le hT' id fun x hx ↦
      φ.le_symm_apply.mpr (Finset.le_sup' (id ∘ φ) hx))

/-- `HasBreadthLe` is invariant under order isomorphism. -/
theorem _root_.OrderIso.hasBreadthLe_iff {L₁ L₂ : Type*} [_root_.Lattice L₁] [_root_.Lattice L₂]
    (e : L₁ ≃o L₂) {n : ℕ} : HasBreadthLe L₁ n ↔ HasBreadthLe L₂ n :=
  ⟨hasBreadthLe_of_orderIso e, hasBreadthLe_of_orderIso e.symm⟩

/-- `breadth` is invariant under order isomorphism. -/
theorem _root_.OrderIso.breadth_eq {L₁ L₂ : Type*} [_root_.Lattice L₁] [_root_.Lattice L₂]
    (e : L₁ ≃o L₂) : breadth L₁ = breadth L₂ := by
  simp only [breadth_def]
  exact congrArg sInf (Set.ext fun k ↦ exists_congr fun n ↦ and_congr_right fun _ ↦
    e.hasBreadthLe_iff)

/-- Equivalence between `HasBreadthLe L n` and `(n + 1)`-tuple redundancy for `n ≥ 1`. -/
theorem hasBreadthLe_iff_tupleRedundancy (L : Type*) [_root_.Lattice L] {n : ℕ} (hn : 1 ≤ n) :
    HasBreadthLe L n ↔ ∀ f : Fin (n + 1) → L, ∃ i : Fin (n + 1),
      f i ≤ (Finset.univ.erase i).sup' (Finset.card_pos.mp (by simp; omega)) f := by
  classical
  constructor
  · intro h f
    by_cases hinj : Function.Injective f
    · let S : Finset L := Finset.univ.image f
      have hS : S.Nonempty := Finset.univ_nonempty.image f
      obtain ⟨T, hT, hTS, hTcard, hTjoin⟩ := h (S.sup' hS id) S hS rfl
      have hScard : S.card = n + 1 := by
        rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
      obtain ⟨x, hxS, hxT⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, fun hEq ↦ by subst hEq; omega⟩)
      rcases Finset.mem_image.mp hxS with ⟨i, -, rfl⟩
      refine ⟨i, le_trans (Finset.le_sup' id hxS) (hTjoin ▸ Finset.sup'_le hT _ fun y hyT ↦ ?_)⟩
      rcases Finset.mem_image.mp (hTS hyT) with ⟨j, -, rfl⟩
      exact Finset.le_sup' f (Finset.mem_erase.mpr
        ⟨fun hEq ↦ hxT (by subst hEq; exact hyT), Finset.mem_univ j⟩)
    · rw [Function.not_injective_iff] at hinj; obtain ⟨i, j, hij, hne⟩ := hinj
      exact ⟨i, hij ▸ Finset.le_sup' f (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)⟩
  · intro hred a S hS ha; subst ha
    induction hk : S.card using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      by_cases hle : S.card ≤ n
      · exact ⟨S, hS, Finset.Subset.rfl, hle, rfl⟩
      · have hgt : n + 1 ≤ S.card := by omega
        let eS : ↥S ≃ Fin S.card := S.equivFin
        let g : Fin (n + 1) → L := fun i ↦ (eS.symm (Fin.castLE hgt i)).1
        have hg_inj : Function.Injective g := fun i j hij ↦ Fin.ext
          (by simpa using congrArg Fin.val (eS.symm.injective (Subtype.ext hij)))
        have hg_mem : ∀ i, g i ∈ S := fun i ↦ (eS.symm (Fin.castLE hgt i)).2
        obtain ⟨i, hi⟩ := hred g
        let S' : Finset L := S.erase (g i)
        have h_erase : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by simp; omega)
        have ⟨j₀, hj₀⟩ := h_erase
        have hS' : S'.Nonempty :=
          ⟨g j₀, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj₀).1 (hg_inj h), hg_mem j₀⟩⟩
        have hS'sub : S' ⊆ S := Finset.erase_subset _ _
        have hS'card : S'.card < k := hk ▸ Finset.card_erase_lt_of_mem (hg_mem i)
        have hS'sup : S'.sup' hS' id = S.sup' hS id := by
          refine le_antisymm (Finset.sup'_le hS' _ fun x hx ↦ Finset.le_sup' id (hS'sub hx))
            (Finset.sup'_le hS _ fun x hx ↦ ?_)
          by_cases hxi : x = g i
          · subst hxi
            exact le_trans hi (Finset.sup'_le h_erase _ fun j hj ↦ Finset.le_sup' id
              (Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (hg_inj h), hg_mem j⟩))
          · exact Finset.le_sup' id (Finset.mem_erase.mpr ⟨hxi, hx⟩)
        obtain ⟨T, hT, hTS', hTcard, hTjoin⟩ := ih S'.card hS'card S' hS' rfl
        exact ⟨T, hT, hTS'.trans hS'sub, hTcard, hTjoin.trans hS'sup⟩

private lemma hasBreadthLe_orderDual_of {A : Type*} [_root_.Lattice A] {n : ℕ}
    (hA : HasBreadthLe A n) : HasBreadthLe Aᵒᵈ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hasBreadthLe_zero_iff] at hA ⊢; exact ⟨fun x ↦ hA.false (OrderDual.ofDual x)⟩
  · rw [hasBreadthLe_iff_tupleRedundancy _ hn] at hA ⊢
    intro f
    let g : Fin (n + 1) → A := fun i ↦ OrderDual.ofDual (f i)
    have hne : ∀ i : Fin (n + 1), (Finset.univ.erase i).Nonempty :=
      fun i ↦ Finset.card_pos.mp (by simp; omega)
    obtain ⟨i, hi⟩ := hA (fun i ↦ (Finset.univ.erase i).inf' (hne i) g)
    refine ⟨i, ?_⟩; change (Finset.univ.erase i).inf' (hne i) g ≤ g i
    exact le_trans hi (Finset.sup'_le (hne i) _ fun j hj ↦ Finset.inf'_le g
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩))

/-- **Self-duality of lattice breadth**: `Lᵒᵈ` has breadth at most `n` iff `L` does. -/
theorem hasBreadthLe_orderDual_iff (L : Type*) [_root_.Lattice L] (n : ℕ) :
    HasBreadthLe Lᵒᵈ n ↔ HasBreadthLe L n :=
  ⟨fun h ↦ hasBreadthLe_orderDual_of (A := Lᵒᵈ) h, fun h ↦ hasBreadthLe_orderDual_of h⟩

/-- The breadth of the order dual `Lᵒᵈ` equals the breadth of `L`. -/
@[simp] theorem breadth_orderDual (L : Type*) [_root_.Lattice L] : breadth Lᵒᵈ = breadth L := by
  simp only [breadth_def]
  exact congrArg sInf (Set.ext fun k ↦ exists_congr fun n ↦ and_congr_right fun _ ↦
    hasBreadthLe_orderDual_iff L n)

open Language BoundedFormula

private lemma foldl_sup_ge_init {L : Type*} [_root_.SemilatticeSup L] (a : L) (l : List L) :
    a ≤ l.foldl (· ⊔ ·) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons _ _ ih => exact le_sup_left.trans (ih _)

private lemma le_foldl_sup_of_mem {L : Type*} [_root_.SemilatticeSup L] {a x : L} {l : List L}
    (hx : x ∈ l) : x ≤ l.foldl (· ⊔ ·) a := by
  induction l generalizing a with
  | nil => cases hx
  | cons _ _ ih =>
    rcases List.mem_cons.mp hx with rfl | hxl
    · exact le_sup_right.trans (foldl_sup_ge_init _ _)
    · exact ih hxl

private lemma foldl_sup_le {L : Type*} [_root_.SemilatticeSup L] {a b : L} {l : List L}
    (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) : l.foldl (· ⊔ ·) a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons c l ih =>
    exact ih (sup_le ha (hl c List.mem_cons_self)) fun x hx ↦ hl x (List.mem_cons_of_mem c hx)

/-- Term representing the join of all variables `Fin (k + 2)` except `i`. -/
def eraseSupTerm {α : Type*} (k : ℕ) (i : Fin (k + 2)) :
    Language.lattice.Term (α ⊕ Fin (k + 2)) :=
  match (List.finRange (k + 2)).filter (· ≠ i) with
  | [] => &i
  | j₀ :: js =>
    js.foldl (fun t j ↦ t ⊔ (&j : Language.lattice.Term (α ⊕ Fin (k + 2)))) (&j₀)

private lemma realize_eraseSupTerm {α L : Type*} [_root_.Lattice L] [CompatibleLattice L]
    (k : ℕ) (i : Fin (k + 2)) (v : α → L) (xs : Fin (k + 2) → L) :
    (eraseSupTerm (α := α) k i).realize (Sum.elim v xs) =
      (Finset.univ.erase i).sup' (Finset.card_pos.mp (by simp)) xs := by
  let l := (List.finRange (k + 2)).filter (· ≠ i)
  have hl_ne : l ≠ [] := fun hnil ↦ by
    let j : Fin (k + 2) := ⟨(i.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩
    have hj_ne : j ≠ i := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [j] at hv
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [Nat.succ_eq_add_one] at heq; rw [heq, Nat.mod_self] at hv; omega
    have hmem : j ∈ l := by simp [l, hj_ne]
    rw [hnil] at hmem; cases hmem
  obtain ⟨j₀, js, hls⟩ := List.exists_cons_of_ne_nil hl_ne
  have hmem_l : ∀ j : Fin (k + 2), j ∈ l ↔ j ≠ i := fun j ↦ by simp [l]
  have hj₀_ne : j₀ ≠ i := (hmem_l j₀).mp (hls ▸ List.mem_cons_self)
  have hjs_ne : ∀ j ∈ js, j ≠ i := fun j hj ↦ (hmem_l j).mp (hls ▸ List.mem_cons_of_mem j₀ hj)
  have herase_mem : ∀ j ∈ Finset.univ.erase i, j = j₀ ∨ j ∈ js := fun j hj ↦
    List.mem_cons.mp (hls ▸ (hmem_l j).mpr (Finset.mem_erase.mp hj).1)
  have hfold_gen : ∀ (t₀ : Language.lattice.Term (α ⊕ Fin (k + 2))) (l' : List (Fin (k + 2))),
      (l'.foldl (fun t j ↦ t ⊔ (&j : Language.lattice.Term (α ⊕ Fin (k + 2)))) t₀).realize
          (Sum.elim v xs) =
        (l'.map xs).foldl (· ⊔ ·) (t₀.realize (Sum.elim v xs)) := by
    intro t₀ l'; induction l' generalizing t₀ with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldl_cons, List.map_cons, ih, realize_sup]; rfl
  have hdef : eraseSupTerm (α := α) k i =
      js.foldl (fun t j ↦ t ⊔ (&j : Language.lattice.Term (α ⊕ Fin (k + 2)))) (&j₀) := by
    dsimp only [eraseSupTerm]; rw [show (List.finRange (k + 2)).filter (· ≠ i) = j₀ :: js from hls]
  rw [hdef, hfold_gen]; change (js.map xs).foldl (· ⊔ ·) (xs j₀) = _
  refine le_antisymm ?_ ?_
  · refine foldl_sup_le (Finset.le_sup' xs (Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩)) ?_
    rintro _ hmem; rcases List.mem_map.mp hmem with ⟨j, hj, rfl⟩
    exact Finset.le_sup' xs (Finset.mem_erase.mpr ⟨hjs_ne j hj, Finset.mem_univ j⟩)
  · refine Finset.sup'_le _ _ fun j hj ↦ ?_
    rcases herase_mem j hj with rfl | hjs
    · exact foldl_sup_ge_init _ _
    · exact le_foldl_sup_of_mem (List.mem_map.mpr ⟨j, hjs, rfl⟩)

/-- Universal positive `Language.lattice`-sentence characterizing `HasBreadthLe L n`. -/
noncomputable def breadthLeSentence : ℕ → Language.lattice.Sentence
  | 0 => ∀' (⊥ : Language.lattice.BoundedFormula Empty 1)
  | n + 1 => (BoundedFormula.iSup fun i : Fin (n + 2) ↦
      leBdFormula (&i : Language.lattice.Term (Empty ⊕ Fin (n + 2))) (eraseSupTerm n i)).alls

/-- Every sentence `breadthLeSentence n` is universal (`IsUniversal`). -/
theorem isUniversal_breadthLeSentence (n : ℕ) : (breadthLeSentence n).IsUniversal := by
  cases n with
  | zero => exact isQF_bot.isUniversal.all
  | succ _ => exact (IsQF.iSup fun _ ↦ (IsAtomic.equal _ _).isQF).isUniversal.alls

/-- Every sentence `breadthLeSentence n` is positive (`IsPositiveBotTop`). -/
theorem isPositive_breadthLeSentence (n : ℕ) : (breadthLeSentence n).IsPositiveBotTop := by
  cases n with
  | zero => exact IsPositiveBotTop.bot.all
  | succ _ => exact (IsPositiveBotTop.iSup fun _ ↦ (IsAtomic.equal _ _).isPositiveBotTop).alls

/-- In any compatible lattice `L`, `L ⊨ breadthLeSentence n` iff `HasBreadthLe L n`. -/
@[simp, grind =] theorem realize_breadthLeSentence_iff {L : Type*} [_root_.Lattice L]
    [CompatibleLattice L] (n : ℕ) : L ⊨ breadthLeSentence n ↔ HasBreadthLe L n := by
  cases n with
  | zero =>
    rw [breadthLeSentence, hasBreadthLe_zero_iff]
    simp only [Sentence.Realize, Formula.Realize, realize_all, realize_bot]
    exact ⟨fun h ↦ ⟨h⟩, fun h a ↦ h.false a⟩
  | succ n =>
    rw [hasBreadthLe_iff_tupleRedundancy _ (Nat.succ_pos n), breadthLeSentence,
      Sentence.Realize, BoundedFormula.realize_alls]
    refine forall_congr' fun f ↦ ?_
    rw [BoundedFormula.realize_iSup]
    refine exists_congr fun i ↦ ?_
    rw [realize_leBdFormula, realize_eraseSupTerm]
    rfl

/-- Surjective `Language.lattice`-homomorphisms preserve `HasBreadthLe _ n`. -/
theorem hasBreadthLe_of_surjective {L₁ L₂ : Type*} [_root_.Lattice L₁] [_root_.Lattice L₂]
    [CompatibleLattice L₁] [CompatibleLattice L₂] {f : L₁ →[Language.lattice] L₂}
    (hf : Function.Surjective f) {n : ℕ} (h : HasBreadthLe L₁ n) : HasBreadthLe L₂ n :=
  (realize_breadthLeSentence_iff n).mp
    (Sentence.realize_hom_of_isPositive_of_surjective hf (isPositive_breadthLeSentence n)
      ((realize_breadthLeSentence_iff n).mpr h))

/-- `Language.lattice`-embeddings reflect `HasBreadthLe _ n`. -/
theorem hasBreadthLe_of_embedding {L₁ L₂ : Type*} [_root_.Lattice L₁] [_root_.Lattice L₂]
    [CompatibleLattice L₁] [CompatibleLattice L₂] (f : L₁ ↪[Language.lattice] L₂) {n : ℕ}
    (h : HasBreadthLe L₂ n) : HasBreadthLe L₁ n := by
  have h1 := (realize_breadthLeSentence_iff (L := L₂) n).mpr h
  have h2 := (isUniversal_breadthLeSentence n).realize_embedding f
    (v := (default : Empty → L₁)) (xs := default)
  rw [Subsingleton.elim (f ∘ default) default, Subsingleton.elim (f ∘ default) default] at h2
  exact (realize_breadthLeSentence_iff (L := L₁) n).mp (h2 h1)

end Breadth
end Lattice

/-! ### 6. Universal/Existential Theory Equality and Positive Theory Helpers -/

namespace Language
section TheoryFragments
universe u v w w₁ w₂ w₃

/-- Two `L`-structures agree on all universal sentences (`σ.IsUniversal`). -/
def SameUniversalTheory (L : Language.{u, v}) (M : Type w₁) (N : Type w₂)
    [L.Structure M] [L.Structure N] : Prop :=
  ∀ σ : L.Sentence, σ.IsUniversal → (M ⊨ σ ↔ N ⊨ σ)

/-- Characterization of `SameUniversalTheory`. -/
@[simp, grind =] theorem sameUniversalTheory_iff {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] :
    L.SameUniversalTheory M N ↔ ∀ σ : L.Sentence, σ.IsUniversal → (M ⊨ σ ↔ N ⊨ σ) := Iff.rfl

/-- Two `L`-structures agree on all existential sentences (`σ.IsExistential`). -/
def SameExistentialTheory (L : Language.{u, v}) (M : Type w₁) (N : Type w₂)
    [L.Structure M] [L.Structure N] : Prop :=
  ∀ σ : L.Sentence, σ.IsExistential → (M ⊨ σ ↔ N ⊨ σ)

/-- Characterization of `SameExistentialTheory`. -/
@[simp, grind =] theorem sameExistentialTheory_iff {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] :
    L.SameExistentialTheory M N ↔ ∀ σ : L.Sentence, σ.IsExistential → (M ⊨ σ ↔ N ⊨ σ) := Iff.rfl

/-- Two `L`-structures have the same universal theory iff they have the same existential theory. -/
theorem sameUniversalTheory_iff_sameExistentialTheory (L : Language.{u, v})
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N] :
    L.SameUniversalTheory M N ↔ L.SameExistentialTheory M N := by
  have hneg : ∀ σ : L.Sentence,
      (M ⊨ BoundedFormula.pushNeg σ ↔ N ⊨ BoundedFormula.pushNeg σ) → (M ⊨ σ ↔ N ⊨ σ) := by
    intro σ h
    have hM := BoundedFormula.realize_pushNeg (M := M) σ default default
    have hN := BoundedFormula.realize_pushNeg (M := N) σ default default
    change (M ⊨ BoundedFormula.pushNeg σ ↔ ¬ M ⊨ σ) at hM
    change (N ⊨ BoundedFormula.pushNeg σ ↔ ¬ N ⊨ σ) at hN
    tauto
  exact ⟨fun hU σ hσ ↦ hneg σ (hU _ hσ.isUniversal_pushNeg),
    fun hE σ hσ ↦ hneg σ (hE _ hσ.isExistential_pushNeg)⟩

/-- Reflexivity of `SameUniversalTheory`. -/
theorem SameUniversalTheory.refl (L : Language.{u, v}) (M : Type w₁) [L.Structure M] :
    L.SameUniversalTheory M M := fun _ _ ↦ Iff.rfl

/-- Symmetry of `SameUniversalTheory`. -/
theorem SameUniversalTheory.symm {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (h : L.SameUniversalTheory M N) :
    L.SameUniversalTheory N M := fun σ hσ ↦ (h σ hσ).symm

/-- Transitivity of `SameUniversalTheory`. -/
theorem SameUniversalTheory.trans {L : Language.{u, v}} {M : Type w₁} {N : Type w₂} {P : Type w₃}
    [L.Structure M] [L.Structure N] [L.Structure P]
    (h₁ : L.SameUniversalTheory M N) (h₂ : L.SameUniversalTheory N P) :
    L.SameUniversalTheory M P := fun σ hσ ↦ (h₁ σ hσ).trans (h₂ σ hσ)

/-- Elementarily equivalent structures have the same universal theory. -/
theorem SameUniversalTheory.of_elementarilyEquivalent {L : Language.{u, v}}
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N] (h : M ≅[L] N) :
    L.SameUniversalTheory M N := fun σ _ ↦ h.realize_sentence σ

/-- Isomorphic structures have the same universal theory. -/
theorem SameUniversalTheory.of_equiv {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) : L.SameUniversalTheory M N :=
  SameUniversalTheory.of_elementarilyEquivalent e.toElementaryEmbedding.elementarilyEquivalent

/-- The *positive theory* of `M` is `{σ : L.Sentence | σ.IsPositiveBotTop ∧ M ⊨ σ}`. -/
def positiveTheory (L : Language.{u, v}) (M : Type w) [L.Structure M] : L.Theory :=
  {σ : L.Sentence | σ.IsPositiveBotTop ∧ M ⊨ σ}

/-- Membership characterization for `FirstOrder.Language.positiveTheory`. -/
@[simp, grind =] theorem mem_positiveTheory {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {σ : L.Sentence} : σ ∈ L.positiveTheory M ↔ σ.IsPositiveBotTop ∧ M ⊨ σ := Iff.rfl

/-- `L.positiveTheory M` is contained in `L.completeTheory M`. -/
theorem positiveTheory_subset_completeTheory (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    L.positiveTheory M ⊆ L.completeTheory M := fun _ h ↦ h.2

/-- Every structure `M` models its own positive theory `L.positiveTheory M`. -/
instance model_positiveTheory_self (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    M ⊨ L.positiveTheory M := ⟨fun _ h ↦ h.2⟩

/-- Along any surjective `f : M →[L] N`, `N` models `L.positiveTheory M`. -/
theorem model_positiveTheory_of_surjective {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {f : M →[L] N} (hf : Function.Surjective f) :
    N ⊨ L.positiveTheory M :=
  ⟨fun _ h ↦ Sentence.realize_hom_of_isPositive_of_surjective hf h.1 h.2⟩

/-- Along any surjective `f : M →[L] N`, `L.positiveTheory M ⊆ L.positiveTheory N`. -/
theorem positiveTheory_subset_of_surjective {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {f : M →[L] N} (hf : Function.Surjective f) :
    L.positiveTheory M ⊆ L.positiveTheory N :=
  fun _ h ↦ ⟨h.1, Sentence.realize_hom_of_isPositive_of_surjective hf h.1 h.2⟩

/-- Isomorphic structures have identical positive theories. -/
theorem positiveTheory_eq_of_equiv {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    L.positiveTheory M = L.positiveTheory N :=
  Set.Subset.antisymm (positiveTheory_subset_of_surjective (f := e.toHom) e.surjective)
    (positiveTheory_subset_of_surjective (f := e.symm.toHom) e.symm.surjective)

end TheoryFragments
end Language

/-! ### 7. Non-Vacuity and Separation Witnesses on Nontrivial Carriers -/

namespace Lattice
open Language BoundedFormula
section Witnesses

/-- `Bool` with its compatible `Language.lattice`-structure models `Theory.lattice`. -/
theorem bool_models_lattice :
    let _ := compatibleLatticeOfOps Bool
    Nontrivial Bool ∧ Bool ⊨ Theory.lattice := by
  intro _; exact ⟨inferInstance, inferInstance⟩

/-- A non-lattice structure on `Bool` (left projection `x 0`) fails `Theory.lattice`. -/
theorem bool_leftProj_not_models_lattice :
    let S : Language.lattice.Structure Bool :=
      ⟨fun {_} f x ↦ match f with | .sup => x 0 | .inf => x 0, fun r ↦ nomatch r⟩
    Nontrivial Bool ∧ ¬ @Theory.Model Language.lattice Bool S Theory.lattice := by
  intro S
  refine ⟨inferInstance, fun hmod ↦ ?_⟩
  have hcomm := @Theory.realize_sentence_of_mem Language.lattice Bool S Theory.lattice hmod
    LatticeAxiom.supComm.toSentence ⟨.supComm, rfl⟩
  simp only [LatticeAxiom.toSentence, Sentence.Realize, Formula.Realize, realize_all,
    realize_bdEqual] at hcomm
  have htf := hcomm false true
  change S.funMap supFunc ![false, true] = S.funMap supFunc ![true, false] at htf
  exact Bool.false_ne_true htf

/-- The 3-element chain `Fin 3` has breadth `1`. -/
theorem breadth_fin3 :
    let _ := compatibleLatticeOfOps (Fin 3)
    Nontrivial (Fin 3) ∧ HasBreadthLe (Fin 3) 1 ∧ ¬ HasBreadthLe (Fin 3) 0 ∧
      breadth (Fin 3) = 1 ∧ Fin 3 ⊨ breadthLeSentence 1 := by
  intro _
  have h1 : HasBreadthLe (Fin 3) 1 := (hasBreadthLe_iff_tupleRedundancy _ le_rfl).mpr fun f ↦ by
    rcases le_total (f 0) (f 1) with h01 | h10
    · exact ⟨0, h01.trans (Finset.le_sup' f (by decide))⟩
    · exact ⟨1, h10.trans (Finset.le_sup' f (by decide))⟩
  have h0 : ¬ HasBreadthLe (Fin 3) 0 :=
    (hasBreadthLe_zero_iff (Fin 3)).not.mpr (not_isEmpty_iff.mpr ⟨0⟩)
  have hbr : breadth (Fin 3) = 1 := by
    refine le_antisymm (hasBreadthLe_iff_breadth_le.mp h1) (le_sInf ?_)
    rintro k ⟨m, rfl, hm⟩
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact (h0 hm).elim
    · exact_mod_cast hmpos
  exact ⟨inferInstance, h1, h0, hbr, (realize_breadthLeSentence_iff 1).mpr h1⟩

/-- For every `n ≥ 1`, the Boolean cube `Fin n → Bool` has breadth `n`. -/
theorem breadth_fin_fun_bool {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (Fin n → Bool) ∧ HasBreadthLe (Fin n → Bool) n ∧
      HasBreadthGt (Fin n → Bool) (n - 1) ∧ breadth (Fin n → Bool) = n := by
  have hnt : Nontrivial (Fin n → Bool) :=
    ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h ⟨0, hn⟩)⟩⟩
  have hle : HasBreadthLe (Fin n → Bool) n := by
    classical
    intro a S hS ha
    have ⟨s₀, hs₀⟩ := hS
    have hcoord : ∀ i : Fin n, a i = true → ∃ s ∈ S, s i = true := fun i hi ↦ by
      by_contra! hall
      have hfalse : S.sup' hS id ≤ fun j ↦ if j = i then false else true :=
        Finset.sup'_le hS _ fun s hs j ↦ by
          split_ifs with hji
          · subst hji; simp [hall s hs]
          · exact Bool.le_true _
      have h' := hfalse i; simp only [ite_true] at h'
      rw [ha, hi] at h'; exact Bool.false_ne_true (le_antisymm h' (Bool.false_le true)).symm
    choose s_of hs_mem hs_true using hcoord
    let pick : Fin n → Fin n → Bool := fun i ↦ if h : a i = true then s_of i h else s₀
    let T₀ : Finset (Fin n → Bool) := (Finset.univ.filter fun i : Fin n ↦ a i = true).image pick
    by_cases hT₀ : T₀.Nonempty
    · refine ⟨T₀, hT₀, ?_, ?_, ?_⟩
      · intro s hs; rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
        simp only [pick, (Finset.mem_filter.mp hi).2, ↓reduceDIte]; exact hs_mem i _
      · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))
      · refine le_antisymm ?_ fun i ↦ ?_
        · refine Finset.sup'_le hT₀ _ fun s hs ↦ ha ▸ Finset.le_sup' id ?_
          rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
          simp only [pick, (Finset.mem_filter.mp hi).2, ↓reduceDIte]; exact hs_mem i _
        · by_cases hai : a i = true
          · rw [hai]
            have hm : pick i ∈ T₀ :=
              Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩, rfl⟩
            exact le_trans (by simp [pick, hai, hs_true i hai]) (Finset.le_sup' id hm i)
          · rw [Bool.eq_false_iff.mpr hai]; exact bot_le
    · refine ⟨{s₀}, Finset.singleton_nonempty s₀, Finset.singleton_subset_iff.mpr hs₀, by simpa, ?_⟩
      rw [Finset.sup'_singleton]
      refine le_antisymm (ha ▸ Finset.le_sup' id hs₀) fun i ↦ ?_
      have hai : a i ≠ true := fun h ↦ hT₀
        ⟨pick i, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩, rfl⟩⟩
      rw [Bool.eq_false_iff.mpr hai]; exact bot_le
  have hgt : HasBreadthGt (Fin n → Bool) (n - 1) := by
    rw [hasBreadthGt_iff]
    rcases Nat.eq_or_lt_of_le hn with rfl | hn1
    · rw [show (1 - 1 : ℕ) = 0 from rfl, hasBreadthLe_zero_iff]
      exact not_isEmpty_iff.mpr ⟨fun _ ↦ false⟩
    · rw [hasBreadthLe_iff_tupleRedundancy _ (by omega)]; push Not
      let f : Fin (n - 1 + 1) → Fin n → Bool := fun i j ↦ decide (j.val = i.val)
      refine ⟨f, fun i hle_erase ↦ ?_⟩
      let i' : Fin n := ⟨i.val, by omega⟩
      have hle_fun : (Finset.univ.erase i).sup' (Finset.card_pos.mp (by simp; omega)) f ≤
          fun j : Fin n ↦ if j = i' then false else true :=
        Finset.sup'_le _ _ fun k hk j ↦ by
          split_ifs with hj
          · subst hj; simp [f, i', Ne.symm (Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1)]
          · exact Bool.le_true _
      have hcontr := le_trans (hle_erase i') (hle_fun i')
      simp only [f, i', decide_true, ite_true] at hcontr
      exact Bool.false_ne_true (le_antisymm hcontr (Bool.false_le true)).symm
  have hbr : breadth (Fin n → Bool) = n := by
    refine le_antisymm (hasBreadthLe_iff_breadth_le.mp hle) (le_sInf ?_)
    rintro k ⟨m, rfl, hm⟩
    by_contra! hlt
    have hlt' : m < n := Nat.cast_lt.mp hlt
    exact hgt (hm.mono (by omega))
  exact ⟨hnt, hle, hgt, hbr⟩

/-- The four-element Boolean algebra `Bool × Bool` has breadth `2`. -/
theorem breadth_bool_prod_bool :
    let _ := compatibleLatticeOfOps (Bool × Bool)
    Nontrivial (Bool × Bool) ∧ HasBreadthLe (Bool × Bool) 2 ∧ HasBreadthGt (Bool × Bool) 1 ∧
      breadth (Bool × Bool) = 2 ∧ (Bool × Bool) ⊨ breadthLeSentence 2 ∧
      ¬ ((Bool × Bool) ⊨ breadthLeSentence 1) := by
  intro _
  let e : (Bool × Bool) ≃o (Fin 2 → Bool) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, Pi.le_def, Fin.forall_fin_two, Prod.le_def]; rfl }
  have hfin2 := breadth_fin_fun_bool (n := 2) (by omega)
  have h2 : HasBreadthLe (Bool × Bool) 2 := e.hasBreadthLe_iff.mpr hfin2.2.1
  have hgt1 : HasBreadthGt (Bool × Bool) 1 := fun h ↦ hfin2.2.2.1 (e.hasBreadthLe_iff.mp h)
  have hbr : breadth (Bool × Bool) = 2 := e.breadth_eq.trans hfin2.2.2.2
  exact ⟨inferInstance, h2, hgt1, hbr, (realize_breadthLeSentence_iff 2).mpr h2,
    fun hmod ↦ hgt1 ((realize_breadthLeSentence_iff 1).mp hmod)⟩

/-- The lattice `Finset ℕ` of finite subsets of `ℕ` has infinite breadth (`breadth = ⊤`). -/
theorem breadth_finset_nat : Nontrivial (Finset ℕ) ∧ breadth (Finset ℕ) = ⊤ := by
  refine ⟨inferInstance, breadth_eq_top_iff.mpr fun n hn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · rw [hasBreadthLe_zero_iff] at hn; exact hn.false ∅
  · rw [hasBreadthLe_iff_tupleRedundancy _ hnpos] at hn
    let f : Fin (n + 1) → Finset ℕ := fun i ↦ {i.val}
    obtain ⟨i, hi⟩ := hn f
    have hsub : (Finset.univ.erase i).sup' (Finset.card_pos.mp (by simp; omega)) f ⊆
        (Finset.univ.erase i).biUnion f :=
      Finset.sup'_le _ _ fun j hj ↦ Finset.subset_biUnion_of_mem f hj
    rcases Finset.mem_biUnion.mp (hsub (hi (Finset.mem_singleton_self i.val))) with ⟨j, hj, hij⟩
    exact (Finset.mem_erase.mp hj).1 (Fin.ext (Finset.mem_singleton.mp hij).symm)

private def f2Span (x : Fin 2 → ZMod 2) : Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
  Submodule.span (ZMod 2) {x}

private lemma mem_f2Span_iff (x y : Fin 2 → ZMod 2) : y ∈ f2Span x ↔ y = 0 ∨ y = x := by
  rw [f2Span, Submodule.mem_span_singleton]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with rfl | rfl <;>
      [left; right] <;> simpa using ha.symm
  · rcases h with rfl | rfl
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private lemma f2Span_supIrred {x : Fin 2 → ZMod 2} (hx : x ≠ 0) : SupIrred (f2Span x) := by
  refine ⟨fun hmin ↦ hx ?_, fun S T hST ↦ ?_⟩
  · simpa using (hmin bot_le) (Submodule.subset_span (Set.mem_singleton x))
  · by_cases hS : S = f2Span x
    · exact Or.inl hS
    · right
      have hSbot : S = ⊥ := eq_bot_iff.mpr fun y hyS ↦ by
        rcases (mem_f2Span_iff x y).mp (hST ▸ Submodule.mem_sup_left hyS) with rfl | rfl
        · exact Submodule.zero_mem _
        · exact (hS (le_antisymm (hST ▸ le_sup_left)
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyS)))).elim
      rw [hSbot, bot_sup_eq] at hST; exact hST

private lemma f2Span_01_sup_11 : f2Span ![0, 1] ⊔ f2Span ![1, 1] = ⊤ := by
  refine eq_top_iff.mpr fun v _ ↦ ?_
  have h : ∀ a b : ZMod 2, a = (a + b) * 0 + a * 1 ∧ b = (a + b) * 1 + a * 1 := by decide
  have hv : v = (v 0 + v 1) • ![0, 1] + v 0 • ![1, 1] := by
    ext i; fin_cases i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (h (v 0) (v 1)).1
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (h (v 0) (v 1)).2
  rw [hv]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))

/-- In `Submodule (ZMod 2) (Fin 2 → ZMod 2)`, `span {(1, 0)}` is `SupIrred` but not `SupPrime`. -/
theorem m3_supIrred_not_supPrime :
    let _ := compatibleLatticeOfOps (Submodule (ZMod 2) (Fin 2 → ZMod 2))
    Nontrivial (Submodule (ZMod 2) (Fin 2 → ZMod 2)) ∧
      SupIrred (Submodule.span (ZMod 2) {![(1 : ZMod 2), 0]}) ∧
      ¬ SupPrime (Submodule.span (ZMod 2) {![(1 : ZMod 2), 0]}) ∧
      @BoundedFormula.Realize Language.lattice (Submodule (ZMod 2) (Fin 2 → ZMod 2)) _ Empty 1
        joinIrredFormula Empty.elim ![Submodule.span (ZMod 2) {![(1 : ZMod 2), 0]}] ∧
      ¬ @BoundedFormula.Realize Language.lattice (Submodule (ZMod 2) (Fin 2 → ZMod 2)) _ Empty 1
        joinPrimeFormula Empty.elim ![Submodule.span (ZMod 2) {![(1 : ZMod 2), 0]}] := by
  intro _
  have h10 : (![(1 : ZMod 2), 0] : Fin 2 → ZMod 2) ≠ 0 := by
    intro h; have := congrFun h 0; revert this; decide
  have hirr : SupIrred (f2Span ![1, 0]) := f2Span_supIrred h10
  have hnle1 : ¬ f2Span ![1, 0] ≤ f2Span ![0, 1] := fun h ↦ by
    rcases (mem_f2Span_iff ![0, 1] ![1, 0]).mp (h (Submodule.subset_span rfl)) with h0 | h01
    · exact h10 h0
    · have := congrFun h01 0; revert this; decide
  have hnle2 : ¬ f2Span ![1, 0] ≤ f2Span ![1, 1] := fun h ↦ by
    rcases (mem_f2Span_iff ![1, 1] ![1, 0]).mp (h (Submodule.subset_span rfl)) with h0 | h11
    · exact h10 h0
    · have := congrFun h11 1; revert this; decide
  have hnprime : ¬ SupPrime (f2Span ![1, 0]) := fun hp ↦
    (@hp.2 (f2Span ![0, 1]) (f2Span ![1, 1]) (f2Span_01_sup_11 ▸ le_top)).elim hnle1 hnle2
  exact ⟨inferInstance, hirr, hnprime,
    (realize_joinIrredFormula_iff Empty.elim ![f2Span ![1, 0] ]).mpr hirr,
    fun h ↦ hnprime ((realize_joinPrimeFormula_iff Empty.elim ![f2Span ![1, 0] ]).mp h)⟩

/-- In `Submodule (ZMod 2) (Fin 2 → ZMod 2)`, `joinDepFormula` holds on
`(span {(1, 0)}, span {(0, 1)})`. -/
theorem m3_realize_joinDepFormula :
    let _ := compatibleLatticeOfOps (Submodule (ZMod 2) (Fin 2 → ZMod 2))
    @BoundedFormula.Realize Language.lattice (Submodule (ZMod 2) (Fin 2 → ZMod 2)) _ Empty 2
      joinDepFormula Empty.elim
      ![Submodule.span (ZMod 2) {![(1 : ZMod 2), 0]},
        Submodule.span (ZMod 2) {![(0 : ZMod 2), 1]}] := by
  intro _
  rw [realize_joinDepFormula_iff]
  have h01 : (![(0 : ZMod 2), 1] : Fin 2 → ZMod 2) ≠ 0 := by
    intro h; have := congrFun h 1; revert this; decide
  have hne : f2Span ![1, 0] ≠ f2Span ![0, 1] := fun h ↦ by
    have hm : (![(1 : ZMod 2), 0] : Fin 2 → ZMod 2) ∈ f2Span ![0, 1] :=
      h ▸ Submodule.subset_span (Set.mem_singleton _)
    rcases (mem_f2Span_iff ![0, 1] ![1, 0]).mp hm with h0 | h1
    · have := congrFun h0 0; revert this; decide
    · have := congrFun h1 0; revert this; decide
  refine ⟨hne, f2Span_supIrred h01, f2Span ![1, 1], f2Span_01_sup_11 ▸ le_top, fun S hS hle ↦ ?_⟩
  have hSbot : S = ⊥ := eq_bot_iff.mpr fun v hvS ↦ by
    rcases (mem_f2Span_iff ![0, 1] v).mp (hS.le hvS) with rfl | rfl
    · exact Submodule.zero_mem _
    · exact (hS.ne (le_antisymm hS.le (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr hvS)))).elim
  rw [hSbot, bot_sup_eq] at hle
  rcases (mem_f2Span_iff ![1, 1] ![1, 0]).mp (hle (Submodule.subset_span rfl)) with h0 | h11
  · have := congrFun h0 0; revert this; decide
  · have := congrFun h11 1; revert this; decide

/-- In the chain `Fin 3`, `joinDepFormula` fails for every pair `(u, v)`. -/
theorem fin3_not_realize_joinDepFormula (u v : Fin 3) :
    let _ := compatibleLatticeOfOps (Fin 3)
    ¬ @BoundedFormula.Realize Language.lattice (Fin 3) _ Empty 2
        joinDepFormula Empty.elim ![u, v] := by
  intro _
  rw [realize_joinDepFormula_iff]
  rintro ⟨huv, hv, q, hle, havoid⟩
  fin_cases v
  · exact hv.not_isMin isMin_bot
  · have h0 := havoid 0 (show (0 : Fin 3) < 1 by decide)
    clear hv havoid
    fin_cases u <;> fin_cases q <;> simp_all
  · have h1 := havoid 1 (show (1 : Fin 3) < 2 by decide)
    clear hv havoid
    fin_cases u <;> fin_cases q <;> simp_all

/-- `positiveTheory (Bool × Bool) ⊂ positiveTheory Bool`, separated by `breadthLeSentence 1`. -/
theorem positiveTheory_bool_prod_bool_ssubset_bool :
    let _ := compatibleLatticeOfOps (Bool × Bool)
    let _ := compatibleLatticeOfOps Bool
    Language.lattice.positiveTheory (Bool × Bool) ⊂ Language.lattice.positiveTheory Bool := by
  intro _ _
  let fstHom : (Bool × Bool) →[Language.lattice] Bool :=
    (latticeHomEquiv (Bool × Bool) Bool).symm LatticeHom.fst
  have hsub :
      Language.lattice.positiveTheory (Bool × Bool) ⊆ Language.lattice.positiveTheory Bool :=
    Language.positiveTheory_subset_of_surjective (f := fstHom) fun b ↦ ⟨(b, b), rfl⟩
  refine ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ ?_⟩
  have hb1 : breadthLeSentence 1 ∈ Language.lattice.positiveTheory Bool := by
    refine ⟨isPositive_breadthLeSentence 1, (realize_breadthLeSentence_iff 1).mpr ?_⟩
    rw [hasBreadthLe_iff_tupleRedundancy _ le_rfl]
    intro f
    rcases le_total (f 0) (f 1) with h01 | h10
    · exact ⟨0, h01.trans (Finset.le_sup' f (by decide))⟩
    · exact ⟨1, h10.trans (Finset.le_sup' f (by decide))⟩
  rw [← hEq, Language.mem_positiveTheory, realize_breadthLeSentence_iff] at hb1
  exact breadth_bool_prod_bool.2.2.1 hb1.2

/-- `Bool` and `Boolᵒᵈ` have the same universal and existential theory in `Language.lattice`. -/
theorem bool_sameUniversalTheory_orderDual :
    let _ := compatibleLatticeOfOps Bool
    let _ := compatibleLatticeOfOps Boolᵒᵈ
    Language.lattice.SameUniversalTheory Bool Boolᵒᵈ ∧
      Language.lattice.SameExistentialTheory Bool Boolᵒᵈ := by
  intro _ _
  let isoOrder : Bool ≃o Boolᵒᵈ :=
    { toFun := fun b ↦ OrderDual.toDual (!b)
      invFun := fun b ↦ !(OrderDual.ofDual b)
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl
      map_rel_iff' := fun {a b} ↦ by cases a <;> cases b <;> decide }
  have hU : Language.lattice.SameUniversalTheory Bool Boolᵒᵈ :=
    Language.SameUniversalTheory.of_equiv ((Language.latticeEquivEquiv Bool Boolᵒᵈ).symm isoOrder)
  exact ⟨hU, (Language.sameUniversalTheory_iff_sameExistentialTheory _ _ _).mp hU⟩

/-- `Bool` and `Fin 3` fail `SameUniversalTheory` and `SameExistentialTheory`. -/
theorem bool_not_sameUniversalTheory_fin3 :
    let _ := compatibleLatticeOfOps Bool
    let _ := compatibleLatticeOfOps (Fin 3)
    ¬ Language.lattice.SameUniversalTheory Bool (Fin 3) ∧
      ¬ Language.lattice.SameExistentialTheory Bool (Fin 3) := by
  intro _ _
  let atMostTwo : Language.lattice.Sentence :=
    ∀' ∀' ∀' ((&0 =' &1) ⊔ ((&0 =' &2) ⊔ (&1 =' &2)))
  have hU : atMostTwo.IsUniversal :=
    (((IsAtomic.equal _ _).isQF).sup
      (((IsAtomic.equal _ _).isQF).sup ((IsAtomic.equal _ _).isQF))).isUniversal.all.all.all
  have hBool : Bool ⊨ atMostTwo := by
    rw [Sentence.Realize, Formula.Realize]
    simp only [atMostTwo, BoundedFormula.realize_all, BoundedFormula.realize_sup,
      BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, Fin.snoc]
    decide
  have hFin3 : ¬ Fin 3 ⊨ atMostTwo := by
    rw [Sentence.Realize, Formula.Realize]
    simp only [atMostTwo, BoundedFormula.realize_all, BoundedFormula.realize_sup,
      BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, Fin.snoc]
    intro h; exact absurd (h 0 1 2) (by decide)
  have hnotU : ¬ Language.lattice.SameUniversalTheory Bool (Fin 3) :=
    fun h ↦ hFin3 ((h atMostTwo hU).mp hBool)
  exact ⟨hnotU, fun hE ↦
    hnotU ((Language.sameUniversalTheory_iff_sameExistentialTheory _ _ _).mpr hE)⟩

end Witnesses
end Lattice
end FirstOrder
