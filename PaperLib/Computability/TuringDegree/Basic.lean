module

public import CslibFrontier.Foundations.Computability.RecursiveInCode
public import PaperLib.Computability.Halting.Completeness
public import Mathlib.Data.Set.Countable
public import TauCeti.Computability.Join
public import TauCeti.Computability.Jump.Iterate

import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Universal

/-!
# The Poset of Turing Degrees, Total Degrees, Countability Bounds, and the $\omega$-Jump

Mathlib defines `TuringDegree` as the `Antisymmetrization` quotient of partial functions `ℕ →. ℕ`
under `TuringReducible` (`≤ᵀ`), and `TauCeti` equips `TuringDegree` with its upper-semilattice
join via `PFun.turingJoin` and identifies set degrees via characteristic oracles `Set.oracle`
and the parity joins `Set.turingJoin` and `Set.join`.

Building directly on `Mathlib` and `TauCeti`, this module develops the foundational structural
theory of Turing degrees:
- **Representative constructors, computable bottom, and nontriviality**: degree constructors
  `TuringDegree.ofPFun`, `TuringDegree.ofSet`, and `TuringDegree.ofFun`; the `OrderBot` structure
  identifying `⊥` with partial recursive functions, computable sets, and computable total
  functions; strict jump separation `ofSet Z < ofSet Z.jump`; and `Nontrivial TuringDegree`.
- **Boolean set operations and finite-modification invariance**: injectivity of `Set.oracle`;
  complementation invariance `ofSet Aᶜ = ofSet A`; Turing closure under intersection, set
  difference, and symmetric difference; computability of finite and cofinite sets via binary
  finite-set codes (`Finset.equivBitIndices`); and Turing invariance under finite symmetric
  difference `(symmDiff A B).Finite → ofSet A = ofSet B`.
- **Total degrees, function graphs, and quasi-minimal partial characteristic degrees**: the
  totality predicate `TuringDegree.IsTotal`, Turing equivalence of a total function `g : ℕ → ℕ`
  with its paired graph `Set.funGraph g`, graph-extension monotonicity of single-oracle program
  evaluation (`TauCeti.Oracle.Single.Code.mem_eval_mono`), quasi-minimality of partial
  characteristic functions `Set.partialChar S` over total degrees, and existence of strictly
  positive non-total degrees witnessed by `(∅ : Set ℕ).jumpᶜ.partialChar`.
- **Embedding of many-one degrees**: the monotone supremum-preserving map
  `ManyOneDegree.toTuringDegree` onto `{d | d.IsTotal}` and its non-injectivity witnessed by
  `(∅ : Set ℕ).jump` and its complement.
- **Countable predecessors, uncountability, and absence of maximal degrees**: countability of
  Turing lower cones `{f | f ≤ᵀ g}`, `{A | ofSet A ≤ d}`, and `Set.Iic d`; Cantor avoidance of
  every countable family of degrees by a set degree; uncountability of total degrees, upper cones,
  and `TuringDegree`; and `NoMaxOrder TuringDegree`.
- **Uniform countable joins and the $\omega$-jump**: `Set.uniformJoin`, countable upper bounds in
  the total degrees, non-cofinality of countable degree sequences, uniform upper-bound reduction
  via `TauCeti.Oracle.Single.Code.universal`, and the transfinite jump `Set.omegaJump Z` strictly
  bounding every finite iterate `Set.jump^[n] Z`.

## Main declarations

- `TuringDegree.ofPFun`, `TuringDegree.ofSet`, `TuringDegree.ofFun`,
  `TuringDegree.instOrderBot`, `TuringDegree.instNontrivial`: representative constructors, bottom
  degree of computable objects, and nontriviality of `TuringDegree`.
- `Set.oracle_injective`, `Set.turingReducible_compl`, `Set.turingEquivalent_compl`,
  `TuringDegree.ofSet_compl`, `Set.inter_turingReducible`, `Set.sdiff_turingReducible`,
  `Set.symmDiff_turingReducible`, `Set.computablePred_of_finite`,
  `Set.turingEquivalent_of_symmDiff_finite`, `TuringDegree.ofSet_eq_ofSet_of_symmDiff_finite`:
  Boolean closure and finite-difference invariance.
- `TuringDegree.IsTotal`, `TuringDegree.IsTotal.jump`, `Set.funGraph`,
  `Set.oracle_funGraph_turingEquivalent`, `Set.partialChar`, `Set.rePred_turingJoin`,
  `Set.rePred_jump_empty`, `Set.not_computablePred_jump_empty`, `Set.not_rePred_compl_jump_empty`,
  `ComputableIn.mono_oracle`, `TauCeti.Oracle.Single.Code.mem_eval_mono`,
  `TuringReducible.computable_of_partialChar`, `TuringDegree.exists_not_isTotal`,
  `TuringDegree.eq_bot_of_isTotal_of_le_ofPFun_partialChar`,
  `TuringDegree.not_isTotal_ofPFun_partialChar_compl_jump_empty`: total degrees, function graphs,
  c.e. join and halting predicates, oracle monotonicity, and quasi-minimal non-total partial
  characteristic degrees.
- `ManyOneDegree.toTuringDegree`, `ManyOneDegree.toTuringDegree_mono`,
  `ManyOneDegree.toTuringDegree_sup`, `ManyOneDegree.not_injective_toTuringDegree`: canonical
  join-homomorphism from many-one degrees onto total Turing degrees.
- `List.ofNatBool`, `Primrec.list_ofNatBool`, `countable_turingReducible_le`,
  `TuringDegree.countable_ofSet_le`, `TuringDegree.countable_Iio`,
  `TuringDegree.exists_set_not_le_of_countable`,
  `TuringDegree.not_countable_isTotal`, `TuringDegree.instUncountable`,
  `TuringDegree.instNoMaxOrder`, `TuringDegree.instNoMaxOrderSubtypeIsTotal`,
  `TuringDegree.not_isCofinal_of_countable`,
  `TuringDegree.not_isCofinal_subtype_isTotal_of_countable`: binary-prefix enumeration, countable
  lower cones, countable-family avoidance, uncountability, non-cofinality, and absence of maximal
  degrees.
- `Set.uniformJoin`, `Set.uniformJoin_turingReducible_of_uniform`, `Set.omegaJump`,
  `TuringDegree.ofSet_iterate_jump_lt_ofSet_omegaJump`: uniform countable join and strict
  upper-bound properties of the $\omega$-jump.
-/

public section

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single

/-! ### Canonical primitive-recursive enumeration of binary prefixes -/

namespace List

/-- Canonical computable enumeration `(τ_m)_{m ∈ ℕ}` of finite binary strings `List Bool`. -/
def ofNatBool (m : ℕ) : List Bool := (Encodable.decode m).getD []

/-- Definitional unfolding of `List.ofNatBool`. -/
theorem ofNatBool_def (m : ℕ) : ofNatBool m = (Encodable.decode m).getD [] := (rfl)

/-- Code `0` decodes to the empty binary string `[]`. -/
@[simp, grind =] theorem ofNatBool_zero : ofNatBool 0 = [] := by simp [ofNatBool_def]

/-- `List.ofNatBool` is a left inverse to `Encodable.encode` on `List Bool`. -/
@[simp, grind =] theorem ofNatBool_encode (τ : List Bool) :
    ofNatBool (Encodable.encode τ) = τ := by simp [ofNatBool_def, Encodable.encodek]

/-- Every finite binary string `τ : List Bool` appears in `List.ofNatBool` at `encode τ`. -/
theorem surjective_ofNatBool : Function.Surjective ofNatBool :=
  fun τ ↦ ⟨Encodable.encode τ, ofNatBool_encode τ⟩

end List

/-- The canonical enumeration `List.ofNatBool : ℕ → List Bool` is primitive recursive. -/
theorem Primrec.list_ofNatBool : Primrec List.ofNatBool :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

/-! ### Parity join compatibility on sets -/

namespace Set

/-- The two parity-join definitions `Set.turingJoin` and `Set.join` coincide as subsets of `ℕ`. -/
theorem turingJoin_eq_join (A B : Set ℕ) : A.turingJoin B = A.join B := by
  ext n
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp

end Set

/-! ### Representative constructors, `OrderBot`, and `Nontrivial` on `TuringDegree` -/

namespace TuringDegree

/-- The Turing degree of a partial function `f : ℕ →. ℕ`. -/
def ofPFun (f : ℕ →. ℕ) : TuringDegree := toAntisymmetrization TuringReducible f

/-- Definitional unfolding of `TuringDegree.ofPFun`. -/
theorem ofPFun_def (f : ℕ →. ℕ) : ofPFun f = toAntisymmetrization TuringReducible f := (rfl)

/-- The Turing degree of a set `A : Set ℕ`, represented by its characteristic oracle `A.oracle`. -/
noncomputable def ofSet (A : Set ℕ) : TuringDegree := toAntisymmetrization TuringReducible A.oracle

/-- Definitional unfolding of `TuringDegree.ofSet`. -/
theorem ofSet_def (A : Set ℕ) : ofSet A = toAntisymmetrization TuringReducible A.oracle := (rfl)

/-- The degree of a set `A` is the partial-function degree of its oracle `A.oracle`. -/
theorem ofSet_eq_ofPFun_oracle (A : Set ℕ) : ofSet A = ofPFun A.oracle := (rfl)

/-- The Turing degree of a total function `g : ℕ → ℕ`, coerced to a partial function `ℕ →. ℕ`. -/
def ofFun (g : ℕ → ℕ) : TuringDegree := toAntisymmetrization TuringReducible (g : ℕ →. ℕ)

/-- Definitional unfolding of `TuringDegree.ofFun`. -/
theorem ofFun_def (g : ℕ → ℕ) : ofFun g = toAntisymmetrization TuringReducible (g : ℕ →. ℕ) := (rfl)

/-- The degree of a total function `g` is the partial-function degree of `(g : ℕ →. ℕ)`. -/
theorem ofFun_eq_ofPFun_coe (g : ℕ → ℕ) : ofFun g = ofPFun (g : ℕ →. ℕ) := (rfl)

/-- Quotient induction principle for `TuringDegree` in terms of `TuringDegree.ofPFun`. -/
@[elab_as_elim]
protected theorem ind {motive : TuringDegree → Prop} (h : ∀ f : ℕ →. ℕ, motive (ofPFun f))
    (d : TuringDegree) : motive d := by
  induction d using Antisymmetrization.ind with | _ f => exact h f

/-- Order comparison on partial-function Turing degrees reduces to `TuringReducible`. -/
@[simp, grind =] theorem ofPFun_le_ofPFun_iff {f g : ℕ →. ℕ} : ofPFun f ≤ ofPFun g ↔ f ≤ᵀ g :=
  TauCeti.turingDegree_le_iff

/-- Equality of partial-function Turing degrees reduces to `TuringEquivalent`. -/
@[simp, grind =] theorem ofPFun_eq_ofPFun_iff {f g : ℕ →. ℕ} : ofPFun f = ofPFun g ↔ f ≡ᵀ g :=
  toAntisymmetrization_eq TuringReducible f g

/-- The supremum of two partial-function Turing degrees is represented by `PFun.turingJoin`. -/
@[simp, grind =]
theorem ofPFun_sup_ofPFun (f g : ℕ →. ℕ) : ofPFun f ⊔ ofPFun g = ofPFun (f.turingJoin g) :=
  toAntisymmetrization_sup_toAntisymmetrization f g

/-- Order comparison on set Turing degrees reduces to Turing reducibility of oracles. -/
@[simp, grind =]
theorem ofSet_le_ofSet_iff {A B : Set ℕ} : ofSet A ≤ ofSet B ↔ A.oracle ≤ᵀ B.oracle :=
  TauCeti.turingDegree_le_iff

/-- Equality of set Turing degrees reduces to Turing equivalence of oracles. -/
@[simp, grind =]
theorem ofSet_eq_ofSet_iff {A B : Set ℕ} : ofSet A = ofSet B ↔ A.oracle ≡ᵀ B.oracle :=
  toAntisymmetrization_eq TuringReducible A.oracle B.oracle

/-- The supremum of two set Turing degrees is represented by `Set.turingJoin`. -/
@[simp, grind =]
theorem ofSet_sup_ofSet (A B : Set ℕ) : ofSet A ⊔ ofSet B = ofSet (A.turingJoin B) :=
  (toAntisymmetrization_oracle_turingJoin A B).symm

/-- The supremum of two set degrees is also represented by `Set.join`. -/
theorem ofSet_sup_ofSet_eq_ofSet_join (A B : Set ℕ) : ofSet A ⊔ ofSet B = ofSet (A.join B) := by
  rw [ofSet_sup_ofSet, Set.turingJoin_eq_join]

/-- The degree of the parity join `A.turingJoin B` equals `ofSet A ⊔ ofSet B`. -/
theorem ofSet_turingJoin (A B : Set ℕ) : ofSet (A.turingJoin B) = ofSet A ⊔ ofSet B :=
  (ofSet_sup_ofSet A B).symm

/-- The degree of the parity join `A.join B` equals `ofSet A ⊔ ofSet B`. -/
theorem ofSet_join (A B : Set ℕ) : ofSet (A.join B) = ofSet A ⊔ ofSet B :=
  (ofSet_sup_ofSet_eq_ofSet_join A B).symm

/-- Order comparison on total-function Turing degrees reduces to `TuringReducible`. -/
@[simp, grind =] theorem ofFun_le_ofFun_iff {g₁ g₂ : ℕ → ℕ} :
    ofFun g₁ ≤ ofFun g₂ ↔ (g₁ : ℕ →. ℕ) ≤ᵀ (g₂ : ℕ →. ℕ) := TauCeti.turingDegree_le_iff

/-- Equality of total-function Turing degrees reduces to `TuringEquivalent`. -/
@[simp, grind =] theorem ofFun_eq_ofFun_iff {g₁ g₂ : ℕ → ℕ} :
    ofFun g₁ = ofFun g₂ ↔ (g₁ : ℕ →. ℕ) ≡ᵀ (g₂ : ℕ →. ℕ) :=
  toAntisymmetrization_eq TuringReducible (g₁ : ℕ →. ℕ) (g₂ : ℕ →. ℕ)

/-- A total function `g` has degree at most `ofPFun f` if and only if `g` is computable in `f`. -/
theorem ofFun_le_ofPFun_iff {g : ℕ → ℕ} {f : ℕ →. ℕ} :
    ofFun g ≤ ofPFun f ↔ ComputableIn {f} g := Iff.rfl

/-- A total function `g` has degree at most `ofSet A` if and only if `g` is computable in
`A.oracle`. -/
theorem ofFun_le_ofSet_iff {g : ℕ → ℕ} {A : Set ℕ} :
    ofFun g ≤ ofSet A ↔ ComputableIn {A.oracle} g := Iff.rfl

/-- The computable Turing degree `⊥`, represented by the constant zero total partial function, is
the least element of `TuringDegree`. -/
instance instOrderBot : OrderBot TuringDegree where
  bot := ofPFun (fun _ ↦ Part.some 0 : ℕ →. ℕ)
  bot_le d := by
    induction d using Antisymmetrization.ind with
    | _ _ => exact (Computable.const 0).partrec.turingReducible

/-- Definitional unfolding of `(⊥ : TuringDegree)`. -/
theorem bot_def : (⊥ : TuringDegree) = ofPFun (fun _ ↦ Part.some 0 : ℕ →. ℕ) := (rfl)

/-- A partial function `f` has degree `⊥` if and only if `f` is partial recursive. -/
@[simp, grind =] theorem ofPFun_eq_bot_iff {f : ℕ →. ℕ} : ofPFun f = ⊥ ↔ Partrec f :=
  eq_bot_iff.trans
    (show (f ≤ᵀ fun _ ↦ Part.some 0) ↔ Partrec f from
      ⟨TuringReducible.partrec_of_const, Partrec.turingReducible⟩)

/-- A set `A : Set ℕ` has degree `⊥` if and only if membership in `A` is computable. -/
@[simp, grind =] theorem ofSet_eq_bot_iff {A : Set ℕ} : ofSet A = ⊥ ↔ ComputablePred (· ∈ A) :=
  ofPFun_eq_bot_iff.trans (Set.partrec_oracle_iff A)

/-- The empty set has computable Turing degree `⊥`. -/
@[simp, grind =] theorem ofSet_empty : ofSet ∅ = ⊥ :=
  ofSet_eq_bot_iff.mpr ((Set.turingReducible_empty_iff ∅).mp (TuringReducible.refl _))

/-- The universal set `Set.univ` has computable Turing degree `⊥`. -/
@[simp] theorem ofSet_univ : ofSet Set.univ = ⊥ :=
  ofSet_eq_bot_iff.mpr <| Computable.computablePred <|
    (Computable.const true).of_eq fun _ ↦ by simp

/-- A total function `g : ℕ → ℕ` has degree `⊥` if and only if `g` is computable. -/
@[simp, grind =] theorem ofFun_eq_bot_iff {g : ℕ → ℕ} : ofFun g = ⊥ ↔ Computable g :=
  ofPFun_eq_bot_iff

/-- The Turing degree of `Z.jump` is strictly above the Turing degree of `Z`. -/
theorem ofSet_lt_ofSet_jump (Z : Set ℕ) : ofSet Z < ofSet Z.jump :=
  lt_iff_le_not_ge.mpr ⟨ofSet_le_ofSet_iff.mpr Z.turingReducible_jump, by
    simpa only [ofSet_le_ofSet_iff] using Z.not_jump_turingReducible⟩

/-- For every set `Z : Set ℕ`, the degree of `Z.jump` is strictly above `⊥`. -/
theorem bot_lt_ofSet_jump (Z : Set ℕ) : ⊥ < ofSet Z.jump := bot_le.trans_lt (ofSet_lt_ofSet_jump Z)

/-- `TuringDegree` is nontrivial: the computable degree `⊥` is strictly below the halting degree
`ofSet (∅ : Set ℕ).jump`. -/
instance instNontrivial : Nontrivial TuringDegree :=
  ⟨⟨⊥, ofSet (∅ : Set ℕ).jump, (bot_lt_ofSet_jump ∅).ne⟩⟩

end TuringDegree

/-! ### Boolean set operations and finite-modification invariance -/

namespace Set

/-- Characteristic oracles separate sets of natural numbers. -/
theorem oracle_injective : Function.Injective Set.oracle := by
  intro A B h
  ext n
  have hn := congrFun h n
  rw [oracle_apply, oracle_apply, Part.some_inj] at hn
  by_cases hA : n ∈ A <;> by_cases hB : n ∈ B <;> simp [hA, hB] at hn ⊢

/-- Two sets of natural numbers have the same characteristic oracle iff they are equal. -/
@[simp, grind =] theorem oracle_inj {A B : Set ℕ} : A.oracle = B.oracle ↔ A = B :=
  oracle_injective.eq_iff

/-- The complement of a set of natural numbers is Turing reducible to the set itself. -/
theorem turingReducible_compl (A : Set ℕ) : Aᶜ.oracle ≤ᵀ A.oracle := by
  rw [turingReducible_iff_computableIn_indicator]
  have hsub : ComputableIn {A.oracle} fun n : ℕ ↦ 1 - A.indicator (1 : ℕ → ℕ) n :=
    (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).computableIn.comp A.computableIn_indicator
  refine hsub.of_eq fun n ↦ ?_
  by_cases hn : n ∈ A <;> simp [hn]

/-- Every set of natural numbers is Turing equivalent to its complement. -/
theorem turingEquivalent_compl (A : Set ℕ) : Aᶜ.oracle ≡ᵀ A.oracle :=
  ⟨turingReducible_compl A, by simpa only [compl_compl] using turingReducible_compl Aᶜ⟩

/-- If two sets are Turing reducible to an oracle `g`, then so is their intersection. -/
theorem inter_turingReducible {A B : Set ℕ} {g : ℕ →. ℕ} (hA : A.oracle ≤ᵀ g)
    (hB : B.oracle ≤ᵀ g) : (A ∩ B).oracle ≤ᵀ g := by
  rw [← compl_compl (A ∩ B), compl_inter]
  exact (turingReducible_compl _).trans
    (union_turingReducible ((turingReducible_compl A).trans hA)
      ((turingReducible_compl B).trans hB))

/-- If two sets are Turing reducible to an oracle `g`, then so is their set difference. -/
theorem sdiff_turingReducible {A B : Set ℕ} {g : ℕ →. ℕ} (hA : A.oracle ≤ᵀ g)
    (hB : B.oracle ≤ᵀ g) : (A \ B).oracle ≤ᵀ g := by
  rw [sdiff_eq]
  exact inter_turingReducible hA ((turingReducible_compl B).trans hB)

/-- If two sets are Turing reducible to an oracle `g`, then so is their symmetric difference. -/
theorem symmDiff_turingReducible {A B : Set ℕ} {g : ℕ →. ℕ} (hA : A.oracle ≤ᵀ g)
    (hB : B.oracle ≤ᵀ g) : (symmDiff A B).oracle ≤ᵀ g := by
  rw [symmDiff_def]
  exact union_turingReducible (sdiff_turingReducible hA hB) (sdiff_turingReducible hB hA)

/-- Every finite set of natural numbers is computable, decided via its binary finite-set code in
`Finset.equivBitIndices`. -/
theorem computablePred_of_finite {A : Set ℕ} (hA : A.Finite) : ComputablePred (· ∈ A) := by
  let c : ℕ := Finset.equivBitIndices.symm hA.toFinset
  have hp : PrimrecPred fun x ↦ x ∈ Finset.equivBitIndices c :=
    Primrec.mem_equivBitIndices.comp (Primrec.const c) Primrec.id
  exact hp.computablePred.of_eq fun x ↦ by simp [c]

/-- Every cofinite set of natural numbers is computable. -/
theorem computablePred_of_cofinite {A : Set ℕ} (hA : Aᶜ.Finite) : ComputablePred (· ∈ A) := by
  classical
  exact (computablePred_of_finite hA).not.of_eq fun _ ↦ not_not

/-- If the symmetric difference of `A` and `B` is finite, then `A` is Turing reducible to `B`. -/
theorem turingReducible_of_symmDiff_finite {A B : Set ℕ} (h : (symmDiff A B).Finite) :
    A.oracle ≤ᵀ B.oracle := by
  have hfin : (symmDiff B A).oracle ≤ᵀ B.oracle :=
    ((partrec_oracle_iff _).mpr (computablePred_of_finite (symmDiff_comm A B ▸ h))).turingReducible
  simpa only [symmDiff_symmDiff_cancel_left] using
    symmDiff_turingReducible (TuringReducible.refl B.oracle) hfin

/-- Sets with finite symmetric difference have Turing equivalent oracles. -/
theorem turingEquivalent_of_symmDiff_finite {A B : Set ℕ} (h : (symmDiff A B).Finite) :
    A.oracle ≡ᵀ B.oracle :=
  ⟨turingReducible_of_symmDiff_finite h,
    turingReducible_of_symmDiff_finite (symmDiff_comm A B ▸ h)⟩

end Set

namespace TuringDegree

/-- Complementation preserves the Turing degree of every set of natural numbers. -/
@[simp, grind =] theorem ofSet_compl (A : Set ℕ) : ofSet Aᶜ = ofSet A :=
  ofSet_eq_ofSet_iff.mpr (Set.turingEquivalent_compl A)

/-- The degree of `A ∪ B` is bounded above by `ofSet A ⊔ ofSet B`. -/
theorem ofSet_union_le (A B : Set ℕ) : ofSet (A ∪ B) ≤ ofSet A ⊔ ofSet B := by
  rw [ofSet_sup_ofSet, ofSet_le_ofSet_iff]
  exact Set.union_turingReducible (Set.oracle_turingReducible_turingJoin_left A B)
    (Set.oracle_turingReducible_turingJoin_right A B)

/-- The degree of `A ∩ B` is bounded above by `ofSet A ⊔ ofSet B`. -/
theorem ofSet_inter_le (A B : Set ℕ) : ofSet (A ∩ B) ≤ ofSet A ⊔ ofSet B := by
  rw [ofSet_sup_ofSet, ofSet_le_ofSet_iff]
  exact Set.inter_turingReducible (Set.oracle_turingReducible_turingJoin_left A B)
    (Set.oracle_turingReducible_turingJoin_right A B)

/-- The degree of `A \ B` is bounded above by `ofSet A ⊔ ofSet B`. -/
theorem ofSet_sdiff_le (A B : Set ℕ) : ofSet (A \ B) ≤ ofSet A ⊔ ofSet B := by
  rw [ofSet_sup_ofSet, ofSet_le_ofSet_iff]
  exact Set.sdiff_turingReducible (Set.oracle_turingReducible_turingJoin_left A B)
    (Set.oracle_turingReducible_turingJoin_right A B)

/-- The degree of `symmDiff A B` is bounded above by `ofSet A ⊔ ofSet B`. -/
theorem ofSet_symmDiff_le (A B : Set ℕ) : ofSet (symmDiff A B) ≤ ofSet A ⊔ ofSet B := by
  rw [ofSet_sup_ofSet, ofSet_le_ofSet_iff]
  exact Set.symmDiff_turingReducible (Set.oracle_turingReducible_turingJoin_left A B)
    (Set.oracle_turingReducible_turingJoin_right A B)

/-- Every finite set has computable Turing degree `⊥`. -/
theorem ofSet_eq_bot_of_finite {A : Set ℕ} (hA : A.Finite) : ofSet A = ⊥ :=
  ofSet_eq_bot_iff.mpr (Set.computablePred_of_finite hA)

/-- Every cofinite set has computable Turing degree `⊥`. -/
theorem ofSet_eq_bot_of_cofinite {A : Set ℕ} (hA : Aᶜ.Finite) : ofSet A = ⊥ :=
  ofSet_eq_bot_iff.mpr (Set.computablePred_of_cofinite hA)

/-- Modifying a set on finitely many elements preserves its Turing degree. -/
theorem ofSet_eq_ofSet_of_symmDiff_finite {A B : Set ℕ} (h : (symmDiff A B).Finite) :
    ofSet A = ofSet B := ofSet_eq_ofSet_iff.mpr (Set.turingEquivalent_of_symmDiff_finite h)

end TuringDegree

/-! ### Total degrees, function graphs, and quasi-minimal partial characteristic degrees -/

namespace Set

/-- The Cantor-paired graph `{p | p.unpair.2 = g p.unpair.1}` of a total function `g : ℕ → ℕ`. -/
def funGraph (g : ℕ → ℕ) : Set ℕ := {p | p.unpair.2 = g p.unpair.1}

/-- Definitional unfolding of `Set.funGraph`. -/
theorem funGraph_def (g : ℕ → ℕ) : funGraph g = {p | p.unpair.2 = g p.unpair.1} := (rfl)

/-- Membership in `Set.funGraph g` in terms of `Nat.unpair`. -/
theorem mem_funGraph {g : ℕ → ℕ} {p : ℕ} : p ∈ funGraph g ↔ p.unpair.2 = g p.unpair.1 := Iff.rfl

/-- A Cantor pair `Nat.pair x y` belongs to `Set.funGraph g` if and only if `y = g x`. -/
@[simp, grind =]
theorem pair_mem_funGraph (g : ℕ → ℕ) (x y : ℕ) : Nat.pair x y ∈ funGraph g ↔ y = g x := by
  simp [mem_funGraph]

/-- The oracle of `Set.funGraph g` is Turing reducible to `g`: evaluate `g` on the first
coordinate and compare with the second coordinate. -/
theorem oracle_funGraph_turingReducible (g : ℕ → ℕ) : (funGraph g).oracle ≤ᵀ (g : ℕ →. ℕ) := by
  rw [turingReducible_iff_computableIn_indicator]
  have hg : ComputableIn {(g : ℕ →. ℕ)} g := RecursiveIn.oracle _ rfl
  have hpair : ComputableIn {(g : ℕ →. ℕ)} fun p : ℕ ↦ (p.unpair.2, g p.unpair.1) :=
    (Primrec.snd.comp Primrec.unpair).computableIn.pair
      (hg.comp (Primrec.fst.comp Primrec.unpair).computableIn)
  have hcmp : Primrec fun q : ℕ × ℕ ↦ cond (decide (q.1 = q.2)) 1 0 :=
    Primrec.cond Primrec.eq.decide (Primrec.const 1) (Primrec.const 0)
  refine (hcmp.computableIn.comp hpair).of_eq fun p ↦ ?_
  by_cases hp : p.unpair.2 = g p.unpair.1 <;> simp [mem_funGraph, hp]

/-- A total function `g : ℕ → ℕ` is Turing reducible to the oracle of its graph `Set.funGraph g`
by unbounded search for the unique output paired with the input. -/
theorem turingReducible_oracle_funGraph (g : ℕ → ℕ) : (g : ℕ →. ℕ) ≤ᵀ (funGraph g).oracle := by
  have hneg : Nat.RecursiveIn {(funGraph g).oracle}
      fun p ↦ ((funGraph g).oracle p).map (1 - ·) :=
    (Nat.RecursiveIn.oracle _ rfl).map_primrec <|
      Primrec.nat_iff.mp (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)
  refine RecursiveIn.iff_nat.mpr (hneg.rfind.of_eq_tot fun x ↦ ?_)
  refine Nat.mem_rfind.mpr ⟨?_, fun {m} hm ↦ ?_⟩
  · simp
  · have hne : m ≠ g x := hm.ne
    simp [hne]

/-- The oracle of the paired graph `Set.funGraph g` is Turing equivalent to `g`. -/
theorem oracle_funGraph_turingEquivalent (g : ℕ → ℕ) : (funGraph g).oracle ≡ᵀ (g : ℕ →. ℕ) :=
  ⟨oracle_funGraph_turingReducible g, turingReducible_oracle_funGraph g⟩

/-- The partial characteristic (semicharacteristic) function of `S : Set ℕ`, returning `0` on `S`
and diverging outside `S`. -/
def partialChar (S : Set ℕ) : ℕ →. ℕ := fun n ↦ Part.assert (n ∈ S) fun _ ↦ Part.some 0

/-- Definitional unfolding of `Set.partialChar`. -/
theorem partialChar_def (S : Set ℕ) :
    S.partialChar = fun n ↦ Part.assert (n ∈ S) fun _ ↦ Part.some 0 := (rfl)

/-- Evaluation of `Set.partialChar` at `n`. -/
theorem partialChar_apply (S : Set ℕ) (n : ℕ) :
    S.partialChar n = Part.assert (n ∈ S) fun _ ↦ Part.some 0 := (rfl)

/-- The domain of `S.partialChar` is membership in `S`. -/
@[simp, grind =] theorem dom_partialChar (S : Set ℕ) (n : ℕ) : (S.partialChar n).Dom ↔ n ∈ S := by
  simp [partialChar_apply, Part.assert]

/-- An output `y` belongs to `S.partialChar n` if and only if `n ∈ S` and `y = 0`. -/
@[simp, grind =]
theorem mem_partialChar {S : Set ℕ} {n y : ℕ} : y ∈ S.partialChar n ↔ n ∈ S ∧ y = 0 := by
  simp [partialChar_apply]

/-- `S.partialChar` is partial recursive if and only if `S` is computably enumerable. -/
@[simp, grind =]
theorem partrec_partialChar_iff {S : Set ℕ} : Partrec S.partialChar ↔ REPred (· ∈ S) := by
  constructor
  · intro h
    exact h.dom_re.of_eq (dom_partialChar S)
  · intro h
    exact (h.map (Computable.const 0).to₂).of_eq fun n ↦ Part.ext fun y ↦ by simp [eq_comm]

/-- The parity join `U.turingJoin V` of two computably enumerable sets is computably
enumerable. -/
theorem rePred_turingJoin {U V : Set ℕ} (hU : REPred (· ∈ U)) (hV : REPred (· ∈ V)) :
    REPred (· ∈ U.turingJoin V) := by
  refine (Partrec.cond Computable.nat_bodd (Partrec.comp hV Computable.nat_div2)
    (Partrec.comp hU Computable.nat_div2)).dom_re.of_eq fun n ↦ ?_
  rw [mem_turingJoin]
  cases n.bodd <;> simp [Part.assert]

/-- The diagonal halting set `(∅ : Set ℕ).jump` is computably enumerable. -/
theorem rePred_jump_empty : REPred (· ∈ (∅ : Set ℕ).jump) := by
  have hdiag := (∅ : Set ℕ).recursiveIn_eval_diag
  rw [oracle_empty] at hdiag
  exact (TuringReducible.partrec_of_const (RecursiveIn.iff_nat.mpr hdiag)).dom_re.of_eq
    fun e ↦ by simp only [mem_jump, oracle_empty]

/-- The diagonal halting set `(∅ : Set ℕ).jump` is not computable. -/
theorem not_computablePred_jump_empty : ¬ ComputablePred (· ∈ (∅ : Set ℕ).jump) := by
  rw [← turingReducible_empty_iff]
  exact (∅ : Set ℕ).not_jump_turingReducible

/-- The complement `(∅ : Set ℕ).jumpᶜ` of the halting set is not computably enumerable. -/
theorem not_rePred_compl_jump_empty : ¬ REPred (· ∈ (∅ : Set ℕ).jumpᶜ) := fun hre ↦
  not_computablePred_jump_empty
    (ComputablePred.computable_iff_re_compl_re'.mpr ⟨rePred_jump_empty, hre⟩)

end Set

/-- A total function computable in an oracle `O₁` remains computable in any oracle `O₂` with
`O₁ ≤ᵀ O₂`. -/
theorem ComputableIn.mono_oracle {α σ : Type*} [Primcodable α] [Primcodable σ]
    {O₁ O₂ : ℕ →. ℕ} {f : α → σ} (hO : O₁ ≤ᵀ O₂) (hf : ComputableIn {O₁} f) :
    ComputableIn {O₂} f :=
  RecursiveIn.subst hf fun _ hg ↦ Set.mem_singleton_iff.mp hg ▸ hO

/-- Graph-extension monotonicity of single-oracle evaluation: if `f₂` extends `f₁` as a partial
function (`∀ z y, y ∈ f₁ z → y ∈ f₂ z`), then every halting output of a program `c` relative to
`f₁` is also a halting output of `c` relative to `f₂`. -/
theorem TauCeti.Oracle.Single.Code.mem_eval_mono {f₁ f₂ : ℕ →. ℕ}
    (hf : ∀ z y, y ∈ f₁ z → y ∈ f₂ z) (c : Code) (x y : ℕ) (hy : y ∈ Code.eval f₁ c x) :
    y ∈ Code.eval f₂ c x := by
  classical
  let σ : ℕ → Option ℕ := fun z ↦ if h : (f₁ z).Dom then some ((f₁ z).get h) else none
  have hσ₁ : ∀ z w, w ∈ f₁ z → σ z = some w := fun z w hw ↦ by
    simp [σ, hw.fst, Part.get_eq_of_mem hw]
  obtain ⟨k, d, hd, rfl⟩ := Code.exists_evaln_eq_some_of_mem_eval hσ₁ hy
  refine Code.evaln_sound hd fun z _ w hw ↦ ?_
  dsimp only [σ] at hw
  split_ifs at hw with hdom
  rw [Option.some.injEq] at hw
  exact hf z w (hw ▸ Part.get_mem hdom)

/-- Every total function `g : ℕ → ℕ` Turing reducible to a partial characteristic function
`S.partialChar` is computable: replacing `S.partialChar` by its total constant-zero extension
preserves every halting computation of `g`. -/
theorem TuringReducible.computable_of_partialChar {g : ℕ → ℕ} {S : Set ℕ}
    (hg : (g : ℕ →. ℕ) ≤ᵀ S.partialChar) : Computable g := by
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.mp hg
  have hext : ∀ z y, y ∈ S.partialChar z → y ∈ (Part.some 0 : Part ℕ) := by
    intro z y hy
    rw [(Set.mem_partialChar.mp hy).2]
    exact Part.mem_some 0
  have htot : Code.eval (fun _ ↦ Part.some 0) c = (g : ℕ →. ℕ) := by
    ext x y
    have hmem : g x ∈ Code.eval (fun _ ↦ Part.some 0) c x :=
      Code.mem_eval_mono hext c x (g x) (by simp [hc])
    rw [Part.eq_some_iff.mpr hmem]
    rfl
  exact TuringReducible.partrec_of_const (Code.turingReducible_iff_exists_code.mpr ⟨c, htot⟩)

/-- Every set `A : Set ℕ` whose oracle is Turing reducible to `S.partialChar` is computable. -/
theorem Set.computablePred_of_turingReducible_partialChar {A S : Set ℕ}
    (h : A.oracle ≤ᵀ S.partialChar) : ComputablePred (· ∈ A) := by
  have hχ : ((A.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) ≤ᵀ S.partialChar :=
    (A.turingReducible_iff_computableIn_indicator S.partialChar).mp h
  have hpart : Partrec A.oracle :=
    Partrec.of_eq hχ.computable_of_partialChar.partrec fun n ↦ (A.oracle_apply n).symm
  exact (A.partrec_oracle_iff).mp hpart

namespace TuringDegree

/-- A Turing degree is **total** if it is represented by the characteristic oracle of a set of
natural numbers. -/
def IsTotal (d : TuringDegree) : Prop := ∃ A : Set ℕ, ofSet A = d

/-- Definitional unfolding of `TuringDegree.IsTotal`. -/
theorem isTotal_def (d : TuringDegree) : d.IsTotal = ∃ A : Set ℕ, ofSet A = d := (rfl)

/-- A Turing degree `d` is total if and only if `d = ofSet A` for some `A : Set ℕ`. -/
@[simp, grind =] theorem isTotal_iff {d : TuringDegree} : d.IsTotal ↔ ∃ A : Set ℕ, ofSet A = d :=
  Iff.rfl

/-- Every set degree `ofSet A` is total. -/
theorem isTotal_ofSet (A : Set ℕ) : (ofSet A).IsTotal := ⟨A, rfl⟩

/-- The computable degree `⊥` is total. -/
theorem isTotal_bot : (⊥ : TuringDegree).IsTotal := ⟨∅, ofSet_empty⟩

/-- Total Turing degrees are closed under binary supremum. -/
theorem IsTotal.sup {d₁ d₂ : TuringDegree} (h₁ : d₁.IsTotal) (h₂ : d₂.IsTotal) :
    (d₁ ⊔ d₂).IsTotal := by
  obtain ⟨A, rfl⟩ := h₁
  obtain ⟨B, rfl⟩ := h₂
  exact ⟨A.turingJoin B, (ofSet_sup_ofSet A B).symm⟩

/-- The Turing degree of the paired graph `Set.funGraph g` equals `ofFun g`. -/
@[simp, grind =] theorem ofSet_funGraph (g : ℕ → ℕ) : ofSet (Set.funGraph g) = ofFun g :=
  ofPFun_eq_ofPFun_iff.mpr (Set.oracle_funGraph_turingEquivalent g)

/-- Every total-function degree `ofFun g` is a total Turing degree. -/
theorem isTotal_ofFun (g : ℕ → ℕ) : (ofFun g).IsTotal := ⟨Set.funGraph g, ofSet_funGraph g⟩

/-- A Turing degree is total if and only if it is the degree of a total function `ℕ → ℕ`. -/
theorem isTotal_iff_exists_ofFun {d : TuringDegree} :
    d.IsTotal ↔ ∃ g : ℕ → ℕ, ofFun g = d := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨A.indicator 1, ?_⟩
    rw [ofFun_eq_ofPFun_coe, ofSet_eq_ofPFun_oracle]
    congr 1
    exact funext fun n ↦ (A.oracle_apply n).symm
  · rintro ⟨g, rfl⟩
    exact isTotal_ofFun g

/-- The degree of `S.partialChar` equals `⊥` if and only if `S` is computably enumerable. -/
theorem ofPFun_partialChar_eq_bot_iff {S : Set ℕ} :
    ofPFun S.partialChar = ⊥ ↔ REPred (· ∈ S) := ofPFun_eq_bot_iff.trans Set.partrec_partialChar_iff

/-- **Quasi-minimality of partial characteristic degrees**: every total Turing degree bounded
above by `ofPFun S.partialChar` equals `⊥`. -/
theorem eq_bot_of_isTotal_of_le_ofPFun_partialChar {d : TuringDegree} {S : Set ℕ}
    (hd : d.IsTotal) (hle : d ≤ ofPFun S.partialChar) : d = ⊥ := by
  obtain ⟨g, rfl⟩ := isTotal_iff_exists_ofFun.mp hd
  exact ofFun_eq_bot_iff.mpr (TuringReducible.computable_of_partialChar hle)

/-- When `S` is not computably enumerable, `ofPFun S.partialChar` is strictly above `⊥`. -/
theorem bot_lt_ofPFun_partialChar_of_not_rePred {S : Set ℕ} (hS : ¬ REPred (· ∈ S)) :
    ⊥ < ofPFun S.partialChar := bot_lt_iff_ne_bot.mpr (mt ofPFun_partialChar_eq_bot_iff.mp hS)

/-- When `S` is not computably enumerable, `ofPFun S.partialChar` is a non-total Turing degree. -/
theorem not_isTotal_ofPFun_partialChar_of_not_rePred {S : Set ℕ} (hS : ¬ REPred (· ∈ S)) :
    ¬ (ofPFun S.partialChar).IsTotal :=
  fun ht ↦ (bot_lt_ofPFun_partialChar_of_not_rePred hS).ne'
    (eq_bot_of_isTotal_of_le_ofPFun_partialChar ht le_rfl)

/-- The partial characteristic degree of `(∅ : Set ℕ).jumpᶜ` is strictly above `⊥`. -/
theorem bot_lt_ofPFun_partialChar_compl_jump_empty :
    ⊥ < ofPFun (∅ : Set ℕ).jumpᶜ.partialChar :=
  bot_lt_ofPFun_partialChar_of_not_rePred Set.not_rePred_compl_jump_empty

/-- The partial characteristic degree of `(∅ : Set ℕ).jumpᶜ` is not a total Turing degree. -/
theorem not_isTotal_ofPFun_partialChar_compl_jump_empty :
    ¬ (ofPFun (∅ : Set ℕ).jumpᶜ.partialChar).IsTotal :=
  not_isTotal_ofPFun_partialChar_of_not_rePred Set.not_rePred_compl_jump_empty

/-- There exists a total Turing degree. -/
theorem exists_isTotal : ∃ d : TuringDegree, d.IsTotal := ⟨⊥, isTotal_bot⟩

/-- There exists a partial Turing degree that is not total. -/
theorem exists_not_isTotal : ∃ d : TuringDegree, ¬ d.IsTotal :=
  ⟨ofPFun (∅ : Set ℕ).jumpᶜ.partialChar, not_isTotal_ofPFun_partialChar_compl_jump_empty⟩

/-- The total Turing degrees form a proper subset of `TuringDegree`. -/
theorem isTotal_ssubset_univ : {d : TuringDegree | d.IsTotal} ⊂ Set.univ :=
  Set.ssubset_univ_iff.mpr fun h ↦
    let ⟨d, hd⟩ := exists_not_isTotal
    hd (Set.mem_ofPred_eq.mp (h.symm ▸ Set.mem_univ d))

/-! ### The Turing jump operator on total degrees -/

/-- The **Turing jump** on a total Turing degree `d` (`hd : d.IsTotal`), mapping `ofSet Z` to
`ofSet Z.jump`. -/
noncomputable def IsTotal.jump {d : TuringDegree} (hd : d.IsTotal) : TuringDegree :=
  ofSet (isTotal_iff.mp hd).choose.jump

/-- Definitional unfolding of `TuringDegree.IsTotal.jump`. -/
theorem IsTotal.jump_def {d : TuringDegree} (hd : d.IsTotal) :
    hd.jump = ofSet (isTotal_iff.mp hd).choose.jump := (rfl)

/-- If `ofSet Z = d`, then `hd.jump = ofSet Z.jump`. -/
theorem IsTotal.jump_eq_ofSet_jump {d : TuringDegree} (hd : d.IsTotal) {Z : Set ℕ}
    (hZ : ofSet Z = d) : hd.jump = ofSet Z.jump := by
  have heq : ofSet (isTotal_iff.mp hd).choose = ofSet Z :=
    (isTotal_iff.mp hd).choose_spec.trans hZ.symm
  exact ofSet_eq_ofSet_iff.mpr (Set.turingEquivalent_jump_jump (ofSet_eq_ofSet_iff.mp heq))

/-- The total-degree jump of `ofSet Z` equals `ofSet Z.jump`. -/
@[simp, grind =] theorem isTotal_ofSet_jump (Z : Set ℕ) : (isTotal_ofSet Z).jump = ofSet Z.jump :=
  (isTotal_ofSet Z).jump_eq_ofSet_jump rfl

/-- The jump of any total Turing degree is again a total Turing degree. -/
theorem IsTotal.isTotal_jump {d : TuringDegree} (hd : d.IsTotal) : hd.jump.IsTotal :=
  isTotal_ofSet _

/-- Every total Turing degree lies strictly below its jump (`d < hd.jump`). -/
theorem IsTotal.lt_jump {d : TuringDegree} (hd : d.IsTotal) : d < hd.jump := by
  conv_lhs => rw [← (isTotal_iff.mp hd).choose_spec]
  exact ofSet_lt_ofSet_jump (isTotal_iff.mp hd).choose

/-- Every total Turing degree lies at or below its jump (`d ≤ hd.jump`). -/
theorem IsTotal.le_jump {d : TuringDegree} (hd : d.IsTotal) : d ≤ hd.jump := hd.lt_jump.le

/-- The Turing jump operator on total degrees is monotone. -/
theorem IsTotal.jump_mono {d₁ d₂ : TuringDegree} (hd₁ : d₁.IsTotal) (hd₂ : d₂.IsTotal)
    (hle : d₁ ≤ d₂) : hd₁.jump ≤ hd₂.jump := by
  have hle' : ofSet (isTotal_iff.mp hd₁).choose ≤ ofSet (isTotal_iff.mp hd₂).choose := by
    rwa [(isTotal_iff.mp hd₁).choose_spec, (isTotal_iff.mp hd₂).choose_spec]
  exact ofSet_le_ofSet_iff.mpr (Set.turingReducible_jump_jump (ofSet_le_ofSet_iff.mp hle'))

/-- The halting degree `ofSet (∅ : Set ℕ).jump` lies at or below the jump of every total degree. -/
theorem ofSet_jump_empty_le_jump {d : TuringDegree} (hd : d.IsTotal) :
    ofSet (∅ : Set ℕ).jump ≤ hd.jump := by
  simpa only [isTotal_ofSet_jump] using (isTotal_ofSet (∅ : Set ℕ)).jump_mono hd (by simp)

end TuringDegree

/-! ### Embedding of `ManyOneDegree` into `TuringDegree` -/

/-- Many-one equivalent sets of natural numbers have Turing equivalent characteristic oracles. -/
theorem ManyOneEquiv.turingEquivalent_oracle {A B : Set ℕ} (h : ManyOneEquiv (· ∈ A) (· ∈ B)) :
    A.oracle ≡ᵀ B.oracle := ⟨h.1.turingReducible_oracle, h.2.turingReducible_oracle⟩

namespace ManyOneDegree

/-- Canonical projection from many-one degrees to Turing degrees, lifting `TuringDegree.ofSet`. -/
noncomputable def toTuringDegree (d : ManyOneDegree) : TuringDegree :=
  d.liftOn TuringDegree.ofSet fun _ _ h ↦
    TuringDegree.ofSet_eq_ofSet_iff.mpr h.turingEquivalent_oracle

/-- Definitional unfolding of `ManyOneDegree.toTuringDegree`. -/
theorem toTuringDegree_def (d : ManyOneDegree) :
    d.toTuringDegree = d.liftOn TuringDegree.ofSet
      (fun _ _ h ↦ TuringDegree.ofSet_eq_ofSet_iff.mpr h.turingEquivalent_oracle) := (rfl)

/-- `ManyOneDegree.toTuringDegree` maps `of p` to `TuringDegree.ofSet (toNat p)`. -/
@[simp, grind =] theorem toTuringDegree_of {α : Type*} [Primcodable α] [Inhabited α] (p : Set α) :
    (of p).toTuringDegree = TuringDegree.ofSet (toNat p) := by
  have hp : of p = of (toNat p) := of_eq_of.mpr toNat_manyOneEquiv.symm
  rw [hp, toTuringDegree_def, ManyOneDegree.liftOn_eq]

/-- On sets of natural numbers, `ManyOneDegree.toTuringDegree` maps `of A` directly to
`TuringDegree.ofSet A`. -/
@[grind =]
theorem toTuringDegree_of_nat (A : Set ℕ) :
    (of A).toTuringDegree = TuringDegree.ofSet A := by simp only [toTuringDegree_of, toNat_nat]

/-- `ManyOneDegree.toTuringDegree` is monotone with respect to many-one and Turing reducibility. -/
theorem toTuringDegree_mono : Monotone toTuringDegree := by
  intro d₁ d₂ h
  induction d₁ using ManyOneDegree.ind_on with | h A
  induction d₂ using ManyOneDegree.ind_on with | h B
  simpa only [toTuringDegree_of_nat, TuringDegree.ofSet_le_ofSet_iff] using
    (of_le_of.mp h).turingReducible_oracle

/-- `ManyOneDegree.toTuringDegree` preserves binary suprema. -/
@[simp, grind =] theorem toTuringDegree_sup (d₁ d₂ : ManyOneDegree) :
    (d₁ ⊔ d₂).toTuringDegree = d₁.toTuringDegree ⊔ d₂.toTuringDegree := by
  refine le_antisymm ?_ (toTuringDegree_mono.le_map_sup d₁ d₂)
  induction d₁ using ManyOneDegree.ind_on with | h A
  induction d₂ using ManyOneDegree.ind_on with | h B
  have hle : of A ⊔ of B ≤ of (A.join B) :=
    sup_le (of_le_of.mpr Set.oneOneReducible_join_left.to_many_one)
      (of_le_of.mpr Set.oneOneReducible_join_right.to_many_one)
  simpa only [toTuringDegree_of_nat, TuringDegree.ofSet_join] using toTuringDegree_mono hle

/-- `ManyOneDegree.toTuringDegree` maps disjoint-union addition `+` to Turing supremum `⊔`. -/
theorem toTuringDegree_add (d₁ d₂ : ManyOneDegree) :
    (d₁ + d₂).toTuringDegree = d₁.toTuringDegree ⊔ d₂.toTuringDegree := toTuringDegree_sup d₁ d₂

/-- For any set `p : Set α` on an inhabited `Primcodable` type, `(of p).toTuringDegree = ⊥` holds
if and only if membership in `p` is computable. -/
theorem toTuringDegree_of_eq_bot_iff {α : Type*} [Primcodable α] [Inhabited α] {p : Set α} :
    (of p).toTuringDegree = ⊥ ↔ ComputablePred (· ∈ p) := by
  rw [toTuringDegree_of, TuringDegree.ofSet_eq_bot_iff]
  exact ⟨ComputablePred.computable_of_manyOneReducible manyOneReducible_toNat,
    ComputablePred.computable_of_manyOneReducible toNat_manyOneReducible⟩

/-- On sets of natural numbers, `(of A).toTuringDegree = ⊥` holds if and only if `A` is
computable. -/
theorem toTuringDegree_eq_bot_iff {A : Set ℕ} :
    (of A).toTuringDegree = ⊥ ↔ ComputablePred (· ∈ A) := toTuringDegree_of_eq_bot_iff

/-- Every Turing degree in the image of `ManyOneDegree.toTuringDegree` is total. -/
theorem isTotal_toTuringDegree (d : ManyOneDegree) : d.toTuringDegree.IsTotal := by
  induction d using ManyOneDegree.ind_on with | h A
  rw [toTuringDegree_of_nat]
  exact TuringDegree.isTotal_ofSet A

/-- The range of `ManyOneDegree.toTuringDegree` is precisely the set of total Turing degrees. -/
theorem range_toTuringDegree :
    Set.range toTuringDegree = {d : TuringDegree | d.IsTotal} := by
  ext d
  simp only [Set.mem_range, Set.mem_ofPred_eq, TuringDegree.isTotal_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ isTotal_toTuringDegree m,
    fun ⟨A, hA⟩ ↦ ⟨of A, (toTuringDegree_of_nat A).trans hA⟩⟩

/-- The halting set `(∅ : Set ℕ).jump` and its complement represent distinct many-one degrees. -/
theorem of_jump_empty_ne_of_compl_jump_empty :
    of (∅ : Set ℕ).jump ≠ of (∅ : Set ℕ).jumpᶜ := fun h ↦
  Set.not_rePred_compl_jump_empty (Set.rePred_jump_empty.of_manyOneReducible (of_eq_of.mp h).2)

/-- The canonical map `ManyOneDegree.toTuringDegree` is not injective: `(∅ : Set ℕ).jump` and its
complement lie in distinct many-one degrees yet share the same Turing degree. -/
theorem not_injective_toTuringDegree : ¬ Function.Injective toTuringDegree := fun hinj ↦
  of_jump_empty_ne_of_compl_jump_empty <| hinj <| by
    rw [toTuringDegree_of_nat, toTuringDegree_of_nat, TuringDegree.ofSet_compl]

end ManyOneDegree

/-! ### Countable predecessors, uncountability, and absence of maximal degrees -/

/-- For every partial function `g : ℕ →. ℕ`, only countably many partial functions are Turing
reducible to `g`. -/
theorem countable_turingReducible_le (g : ℕ →. ℕ) : {f : ℕ →. ℕ | f ≤ᵀ g}.Countable := by
  have heq : {f : ℕ →. ℕ | f ≤ᵀ g} = Set.range (Code.eval g) := by
    ext f
    exact Code.turingReducible_iff_exists_code
  exact heq ▸ Set.countable_range (Code.eval g)

/-- Every Turing equivalence class of partial functions is countable. -/
theorem countable_turingEquivalent (g : ℕ →. ℕ) : {f : ℕ →. ℕ | f ≡ᵀ g}.Countable :=
  (countable_turingReducible_le g).mono fun _ hf ↦ hf.1

namespace TuringDegree

/-- For every Turing degree `d`, only countably many sets of natural numbers have degree at most
`d`. -/
theorem countable_ofSet_le (d : TuringDegree) : {A : Set ℕ | ofSet A ≤ d}.Countable := by
  induction d using TuringDegree.ind with | h g
  exact (countable_turingReducible_le g).preimage Set.oracle_injective

/-- Every strict lower cone `Set.Iio d` in `TuringDegree` is countable. -/
theorem countable_Iio (d : TuringDegree) : (Set.Iio d : Set TuringDegree).Countable :=
  (countable_Iic d).mono Set.Iio_subset_Iic_self

/-- **Countable-family avoidance**: for every countable set `S` of Turing degrees, there exists a
set `A : Set ℕ` whose Turing degree does not lie below any member of `S`. -/
theorem exists_set_not_le_of_countable {S : Set TuringDegree} (hS : S.Countable) :
    ∃ A : Set ℕ, ∀ d ∈ S, ¬ ofSet A ≤ d := by
  have hU : (⋃ d ∈ S, {A : Set ℕ | ofSet A ≤ d}).Countable :=
    hS.biUnion fun d _ ↦ countable_ofSet_le d
  obtain ⟨F, hF⟩ := Set.countable_iff_exists_subset_range.mp hU
  refine ⟨{n | n ∉ F n}, fun d hd hle ↦ ?_⟩
  obtain ⟨n, hn⟩ := hF (Set.mem_biUnion hd hle)
  exact absurd (Set.ext_iff.mp hn n) (by simp)

/-- The set of total Turing degrees is uncountable. -/
theorem not_countable_isTotal : ¬ {d : TuringDegree | d.IsTotal}.Countable := fun h ↦
  let ⟨A, hA⟩ := exists_set_not_le_of_countable h
  hA (ofSet A) (isTotal_ofSet A) le_rfl

/-- The type `TuringDegree` is uncountable. -/
instance instUncountable : Uncountable TuringDegree :=
  not_countable_iff.mp fun _ ↦
    not_countable_isTotal (Set.countable_univ.mono (Set.subset_univ _))

/-- For every total Turing degree `d`, the set of total degrees above `d` is uncountable. -/
theorem not_countable_Ici_inter_isTotal {d : TuringDegree} (hd : d.IsTotal) :
    ¬ {e : TuringDegree | d ≤ e ∧ e.IsTotal}.Countable := fun h ↦
  let ⟨A, hA⟩ := exists_set_not_le_of_countable h
  hA (d ⊔ ofSet A) ⟨le_sup_left, hd.sup (isTotal_ofSet A)⟩ le_sup_right

/-- Every principal filter `Set.Ici d` in `TuringDegree` is uncountable. -/
theorem not_countable_Ici (d : TuringDegree) : ¬ (Set.Ici d : Set TuringDegree).Countable :=
  fun h ↦
    let ⟨A, hA⟩ := exists_set_not_le_of_countable h
    hA (d ⊔ ofSet A) (Set.mem_Ici.mpr le_sup_left) le_sup_right

/-- For every Turing degree `d`, there exists a set `A : Set ℕ` with `¬ ofSet A ≤ d` and
`d < d ⊔ ofSet A`. -/
theorem exists_set_not_le_and_lt_sup (d : TuringDegree) :
    ∃ A : Set ℕ, ¬ ofSet A ≤ d ∧ d < d ⊔ ofSet A := by
  obtain ⟨A, hA⟩ := exists_set_not_le_of_countable (Set.countable_singleton d)
  have hnot : ¬ ofSet A ≤ d := hA d rfl
  exact ⟨A, hnot, lt_iff_le_not_ge.mpr ⟨le_sup_left, fun hle ↦ hnot (le_sup_right.trans hle)⟩⟩

/-- There is no maximal Turing degree. -/
instance instNoMaxOrder : NoMaxOrder TuringDegree :=
  ⟨fun d ↦ let ⟨A, _, hlt⟩ := exists_set_not_le_and_lt_sup d; ⟨d ⊔ ofSet A, hlt⟩⟩

/-- There is no maximal total Turing degree. -/
instance instNoMaxOrderSubtypeIsTotal : NoMaxOrder {d : TuringDegree // d.IsTotal} :=
  ⟨fun ⟨d, hd⟩ ↦
    let ⟨A, _, hlt⟩ := exists_set_not_le_and_lt_sup d
    ⟨⟨d ⊔ ofSet A, hd.sup (isTotal_ofSet A)⟩, hlt⟩⟩

end TuringDegree

/-! ### Uniform countable join and the $\omega$-jump -/

namespace Set

/-- The **uniform countable join** `⊕_{i ∈ ℕ} F i` of a sequence of sets `F : ℕ → Set ℕ`, encoded
via `Nat.unpair` as `{p | p.unpair.2 ∈ F p.unpair.1}`. -/
def uniformJoin (F : ℕ → Set ℕ) : Set ℕ := {p | p.unpair.2 ∈ F p.unpair.1}

/-- Definitional unfolding of `Set.uniformJoin`. -/
theorem uniformJoin_def (F : ℕ → Set ℕ) : uniformJoin F = {p | p.unpair.2 ∈ F p.unpair.1} := (rfl)

/-- A Cantor pair `Nat.pair i x` belongs to `Set.uniformJoin F` if and only if `x ∈ F i`. -/
@[simp, grind =] theorem pair_mem_uniformJoin (F : ℕ → Set ℕ) (i x : ℕ) :
    Nat.pair i x ∈ uniformJoin F ↔ x ∈ F i := by simp [uniformJoin_def]

/-- Membership of `p : ℕ` in `Set.uniformJoin F` read off via `Nat.unpair`. -/
theorem mem_uniformJoin {F : ℕ → Set ℕ} {p : ℕ} :
    p ∈ uniformJoin F ↔ p.unpair.2 ∈ F p.unpair.1 := Iff.rfl

/-- Each slice `F i` reduces one-one to `Set.uniformJoin F` via `x ↦ Nat.pair i x`. -/
theorem oneOneReducible_uniformJoin (F : ℕ → Set ℕ) (i : ℕ) :
    OneOneReducible (· ∈ F i) (· ∈ uniformJoin F) :=
  ⟨fun x ↦ Nat.pair i x, (Primrec₂.natPair.comp (Primrec.const i) Primrec.id).to_comp,
    fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2, fun x ↦ (pair_mem_uniformJoin F i x).symm⟩

/-- Each slice `F i` is Turing reducible to `Set.uniformJoin F`. -/
theorem turingReducible_uniformJoin (F : ℕ → Set ℕ) (i : ℕ) :
    (F i).oracle ≤ᵀ (uniformJoin F).oracle :=
  (oneOneReducible_uniformJoin F i).to_many_one.turingReducible_oracle

/-- **Uniform upper-bound reduction** against a total oracle `O : ℕ → ℕ`: if a sequence of
programs `c : ℕ → Code` is computable in `O` and `c i` computes `(F i).oracle` relative to `O` for
every `i`, then `(Set.uniformJoin F).oracle` is Turing reducible to `O`. -/
theorem uniformJoin_turingReducible_of_computableIn_code {F : ℕ → Set ℕ} {O : ℕ → ℕ}
    {c : ℕ → Code} (hc : ComputableIn {(O : ℕ →. ℕ)} c)
    (heval : ∀ i, Code.eval (O : ℕ →. ℕ) (c i) = (F i).oracle) :
    (uniformJoin F).oracle ≤ᵀ (O : ℕ →. ℕ) := by
  have harg : ComputableIn {(O : ℕ →. ℕ)}
      fun p : ℕ ↦ Nat.pair (encode (c p.unpair.1)) p.unpair.2 :=
    Primrec₂.natPair.computableIn.comp <|
      (Primrec.encode.computableIn.comp (hc.comp (Primrec.fst.comp Primrec.unpair).computableIn))
        |>.pair (Primrec.snd.comp Primrec.unpair).computableIn
  have hcomp : Nat.RecursiveIn {(O : ℕ →. ℕ)} fun p ↦
      Code.eval (O : ℕ →. ℕ) Code.universal (Nat.pair (encode (c p.unpair.1)) p.unpair.2) :=
    ((Code.recursiveIn_eval (O : ℕ →. ℕ) Code.universal).comp
      (RecursiveIn.iff_nat.mp harg)).of_eq fun p ↦ Part.bind_some _ _
  refine RecursiveIn.iff_nat.mpr (hcomp.of_eq fun p ↦ ?_)
  rw [Code.eval_universal, ofNat_encode, heval, oracle_apply, oracle_apply]
  by_cases hp : p.unpair.2 ∈ F p.unpair.1 <;> simp [mem_uniformJoin, hp]

/-- **Uniform upper-bound reduction** against a set oracle `B`: if `c : ℕ → Code` is computable in
`B.oracle` and `c i` computes `(F i).oracle` relative to `B.oracle` for every `i`, then
`(Set.uniformJoin F).oracle ≤ᵀ B.oracle`. -/
theorem uniformJoin_turingReducible_of_uniform {F : ℕ → Set ℕ} {B : Set ℕ} {c : ℕ → Code}
    (hc : ComputableIn {B.oracle} c)
    (heval : ∀ i, Code.eval B.oracle (c i) = (F i).oracle) :
    (uniformJoin F).oracle ≤ᵀ B.oracle := by
  have hB : B.oracle = ((B.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) := funext B.oracle_apply
  rw [hB] at hc heval ⊢
  exact uniformJoin_turingReducible_of_computableIn_code hc heval

/-- The **$\omega$-jump** `Z⁽ω⁾` of a set `Z : Set ℕ`: the uniform countable join of its finite
iterated jumps `Set.jump^[n] Z`. -/
def omegaJump (Z : Set ℕ) : Set ℕ := uniformJoin fun n ↦ jump^[n] Z

/-- Definitional unfolding of `Set.omegaJump`. -/
theorem omegaJump_def (Z : Set ℕ) : Z.omegaJump = uniformJoin fun n ↦ jump^[n] Z := (rfl)

/-- A Cantor pair `Nat.pair n x` belongs to `Z.omegaJump` if and only if `x ∈ jump^[n] Z`. -/
@[simp, grind =] theorem pair_mem_omegaJump (Z : Set ℕ) (n x : ℕ) :
    Nat.pair n x ∈ Z.omegaJump ↔ x ∈ jump^[n] Z := pair_mem_uniformJoin _ n x

/-- Membership of `p : ℕ` in `Z.omegaJump` read off via `Nat.unpair`. -/
theorem mem_omegaJump {Z : Set ℕ} {p : ℕ} :
    p ∈ Z.omegaJump ↔ p.unpair.2 ∈ jump^[p.unpair.1] Z := Iff.rfl

/-- Every finite iterated jump `Set.jump^[n] Z` reduces one-one to `Z.omegaJump`. -/
theorem oneOneReducible_iterate_jump_omegaJump (Z : Set ℕ) (n : ℕ) :
    OneOneReducible (· ∈ jump^[n] Z) (· ∈ Z.omegaJump) :=
  oneOneReducible_uniformJoin (fun k ↦ jump^[k] Z) n

/-- Every finite iterated jump `Set.jump^[n] Z` is Turing reducible to `Z.omegaJump`. -/
theorem turingReducible_iterate_jump_omegaJump (Z : Set ℕ) (n : ℕ) :
    (jump^[n] Z).oracle ≤ᵀ Z.omegaJump.oracle := turingReducible_uniformJoin _ n

/-- The $\omega$-jump `Z.omegaJump` is not Turing reducible to any finite iterated jump
`Set.jump^[n] Z`. -/
theorem not_omegaJump_turingReducible_iterate_jump (Z : Set ℕ) (n : ℕ) :
    ¬ Z.omegaJump.oracle ≤ᵀ (jump^[n] Z).oracle :=
  fun h ↦ Z.not_iterate_jump_turingReducible_of_lt (Nat.lt_succ_self n)
    ((turingReducible_iterate_jump_omegaJump Z (n + 1)).trans h)

end Set

namespace TuringDegree

/-- Every slice `F i` has Turing degree at most `ofSet (Set.uniformJoin F)`. -/
theorem ofSet_le_ofSet_uniformJoin (F : ℕ → Set ℕ) (i : ℕ) :
    ofSet (F i) ≤ ofSet (Set.uniformJoin F) :=
  ofSet_le_ofSet_iff.mpr (Set.turingReducible_uniformJoin F i)

/-- If a sequence of programs `c : ℕ → Code` is computable in `B.oracle` and computes each slice
`(F i).oracle` relative to `B.oracle`, then `ofSet (Set.uniformJoin F) ≤ ofSet B`. -/
theorem ofSet_uniformJoin_le_of_uniform {F : ℕ → Set ℕ} {B : Set ℕ} {c : ℕ → Code}
    (hc : ComputableIn {B.oracle} c)
    (heval : ∀ i, Code.eval B.oracle (c i) = (F i).oracle) :
    ofSet (Set.uniformJoin F) ≤ ofSet B :=
  ofSet_le_ofSet_iff.mpr (Set.uniformJoin_turingReducible_of_uniform hc heval)

/-- Every countable sequence of total Turing degrees has an upper bound among the total degrees. -/
theorem exists_isTotal_forall_le {d : ℕ → TuringDegree} (hd : ∀ n, (d n).IsTotal) :
    ∃ u : TuringDegree, u.IsTotal ∧ ∀ n, d n ≤ u := by
  choose F hF using hd
  refine ⟨ofSet (Set.uniformJoin F), isTotal_ofSet _, fun n ↦ ?_⟩
  rw [← hF n]
  exact ofSet_le_ofSet_uniformJoin F n

/-- Every countable sequence of total Turing degrees has a strict upper bound among the total
degrees. -/
theorem exists_isTotal_forall_lt {d : ℕ → TuringDegree} (hd : ∀ n, (d n).IsTotal) :
    ∃ u : TuringDegree, u.IsTotal ∧ ∀ n, d n < u := by
  obtain ⟨v, ⟨B, rfl⟩, hv⟩ := exists_isTotal_forall_le hd
  exact ⟨ofSet B.jump, isTotal_ofSet B.jump, fun n ↦ (hv n).trans_lt (ofSet_lt_ofSet_jump B)⟩

/-- For every countable sequence of Turing degrees `d : ℕ → TuringDegree`, there exists a set
`A : Set ℕ` whose degree lies below none of the `d n`. -/
theorem exists_set_forall_not_le (d : ℕ → TuringDegree) :
    ∃ A : Set ℕ, ∀ n, ¬ ofSet A ≤ d n := by
  obtain ⟨A, hA⟩ := exists_set_not_le_of_countable (Set.countable_range d)
  exact ⟨A, fun n ↦ hA (d n) (Set.mem_range_self n)⟩

/-- No countable subset `S` of `TuringDegree` bounds every total Turing degree; in particular, no
countable subset of total degrees is cofinal among total degrees. -/
theorem not_forall_isTotal_exists_le_of_countable {S : Set TuringDegree} (hS : S.Countable) :
    ¬ ∀ e : TuringDegree, e.IsTotal → ∃ d ∈ S, e ≤ d := fun hcof ↦
  let ⟨A, hA⟩ := exists_set_not_le_of_countable hS
  let ⟨d, hdS, hle⟩ := hcof (ofSet A) (isTotal_ofSet A)
  hA d hdS hle

/-- No countable subset of `{d : TuringDegree // d.IsTotal}` is cofinal in the poset of total
Turing degrees. -/
theorem not_isCofinal_subtype_isTotal_of_countable
    {S : Set {d : TuringDegree // d.IsTotal}} (hS : S.Countable) : ¬ IsCofinal S := fun hcof ↦
  not_forall_isTotal_exists_le_of_countable (hS.image Subtype.val) fun e he ↦
    let ⟨⟨d, hd⟩, hdS, hle⟩ := hcof ⟨e, he⟩
    ⟨d, ⟨⟨d, hd⟩, hdS, rfl⟩, hle⟩

/-- No countable subset of `TuringDegree` is cofinal in `TuringDegree`. -/
theorem not_isCofinal_of_countable {S : Set TuringDegree} (hS : S.Countable) :
    ¬ IsCofinal S := fun hcof ↦
  not_forall_isTotal_exists_le_of_countable hS fun e _ ↦ hcof e

/-- No countable sequence of Turing degrees is cofinal in `TuringDegree`. -/
theorem not_exists_forall_le_seq :
    ¬ ∃ d : ℕ → TuringDegree, ∀ e : TuringDegree, ∃ n, e ≤ d n := fun ⟨d, hd⟩ ↦
  not_isCofinal_of_countable (Set.countable_range d) fun e ↦
    let ⟨n, hn⟩ := hd e; ⟨d n, Set.mem_range_self n, hn⟩

/-- Every finite iterated jump `Set.jump^[n] Z` has Turing degree strictly below `Z.omegaJump`. -/
theorem ofSet_iterate_jump_lt_ofSet_omegaJump (Z : Set ℕ) (n : ℕ) :
    ofSet (Set.jump^[n] Z) < ofSet Z.omegaJump :=
  lt_iff_le_not_ge.mpr ⟨ofSet_le_ofSet_uniformJoin _ n, by
    simpa only [ofSet_le_ofSet_iff] using Z.not_omegaJump_turingReducible_iterate_jump n⟩

/-- The Turing degree of `Z` is strictly below the Turing degree of its $\omega$-jump
`Z.omegaJump`. -/
theorem ofSet_lt_ofSet_omegaJump (Z : Set ℕ) : ofSet Z < ofSet Z.omegaJump := by
  simpa only [Function.iterate_zero_apply] using ofSet_iterate_jump_lt_ofSet_omegaJump Z 0

end TuringDegree
