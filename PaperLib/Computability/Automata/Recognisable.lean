module

public import PaperLib.Computability.Automata.MyhillNerode
public import Mathlib.Computability.Primrec.List
public import Mathlib.Geometry.Group.WordProd
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.IndexNormal

/-!
# Effective Finite Automata and Recognisable Subsets of Groups

This module develops computable, `Fin`-indexed deterministic finite automata (`FinDFA`) and the
theory of recognisable and rational subsets of groups (`Group.Generators.IsRecognisable` and
`Group.Generators.IsRational`):

1. **Effective finite automata (`FinDFA`)**: explicit `Fin stateCount`-indexed deterministic finite
   automata with computable Boolean transition evaluation (`FinDFA.evalBool`), embedding into
   Mathlib's `DFA` (`FinDFA.toDFA`, `FinDFA.isRegular_accepts`), effective Boolean closure
   constructors (`FinDFA.compl`, `FinDFA.prod`, `FinDFA.prodInter`, `FinDFA.prodUnion`,
   `FinDFA.sdiff`), primitive recursive table coding (`FinDFA.instPrimcodable`,
   `FinDFA.primrec₂_evalBool`), and finite-quotient group automata (`FinDFA.ofFiniteQuotient`).
2. **Recognisable and rational subsets of groups**: `Group.Generators.IsRecognisable` and
   `Group.Generators.IsRational` over arbitrary generating families `P : Group.Generators G ι`,
   Boolean closure of recognisability, rationality of recognisable and finite subsets,
   Herbst–Thomas's finite-index coset and normal-subgroup characterizations
   (`Group.Generators.isRecognisable_iff_exists_finiteIndex_leftCosets`,
   `Group.Generators.isRecognisable_iff_exists_normal_finiteIndex`), independence of the choice of
   generating family (`Group.Generators.isRecognisable_iff_of_generators`), homomorphism preimage
   stability (`Group.Generators.isRecognisable_preimage`), finite-abelianization recognisability
   (`Group.Generators.isRecognisable_preimage_abelianization`, `FinDFA.ofAbelianization`),
   recognisability in finite groups, and infinite-group obstruction with concrete witnesses on
   `Multiplicative ℤ` and `Equiv.Perm (Fin 3)`.

## Main declarations

* `FinDFA`, `FinDFA.toDFA`, `FinDFA.evalFrom`, `FinDFA.eval`, `FinDFA.evalBool`, `FinDFA.accepts`,
  `FinDFA.isRegular_accepts`: computable `Fin`-indexed finite automata and their regularity.
* `FinDFA.compl`, `FinDFA.prod`, `FinDFA.prodInter`, `FinDFA.prodUnion`, `FinDFA.sdiff`:
  computable Boolean closure operations on `FinDFA`.
* `FinDFA.IsTableCode`, `FinDFA.equivTableCode`, `FinDFA.instPrimcodable`,
  `FinDFA.primrec₂_evalBool`: primitive recursive encoding and evaluation of `FinDFA`.
* `FinDFA.ofFiniteQuotient`, `FinDFA.accepts_ofFiniteQuotient`, `FinDFA.ofAbelianization`,
  `FinDFA.accepts_ofAbelianization`: finite-quotient and finite-abelianization group automata.
* `Group.Generators.IsRecognisable`, `Group.Generators.IsRational`,
  `Group.Generators.IsRecognisable.isRational`: recognisable and rational subsets of a group.
* `Group.Generators.isRecognisable_iff_exists_normal_finiteIndex`,
  `Group.Generators.isRecognisable_iff_exists_finiteIndex_leftCosets`: Herbst–Thomas
  characterizations of recognisable subsets.
* `Group.Generators.isRecognisable_iff_of_generators`, `Group.Generators.isRecognisable_preimage`,
  `Group.Generators.isRecognisable_preimage_abelianization`,
  `Group.Generators.isRecognisable_of_finite`,
  `Group.Generators.not_isRecognisable_of_infinite_of_finite_of_nonempty`: invariance, stability,
  and obstruction theorems for recognisability.
-/

@[expose] public section

section EffectiveDFA

/-- An effective deterministic finite automaton over alphabet `α` with `stateCount` states indexed
by `Fin stateCount`. Having `start : Fin stateCount` ensures `0 < stateCount`. -/
structure FinDFA (α : Type*) where
  /-- Number of states of the automaton. -/
  stateCount : ℕ
  /-- Transition function mapping a state and an input symbol to the next state. -/
  step : Fin stateCount → α → Fin stateCount
  /-- Initial state (which witnesses `0 < stateCount`). -/
  start : Fin stateCount
  /-- Decidable acceptance predicate on states. -/
  accept : Fin stateCount → Bool

namespace FinDFA

variable {α : Type*}

/-- Every `FinDFA` has strictly positive state count. -/
theorem stateCount_pos (M : FinDFA α) : 0 < M.stateCount :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt

/-- Converts an effective `FinDFA α` into a Mathlib `DFA α (Fin M.stateCount)`. -/
@[simps]
def toDFA (M : FinDFA α) : DFA α (Fin M.stateCount) where
  step := M.step
  start := M.start
  accept := {q | M.accept q = true}

/-- Definitional unfolding of `FinDFA.toDFA`. -/
theorem toDFA_def (M : FinDFA α) :
    M.toDFA = { step := M.step, start := M.start, accept := {q | M.accept q = true} } := rfl

/-- Extended transition function of `M : FinDFA α` starting from state `q` on word `w`. -/
def evalFrom (M : FinDFA α) (q : Fin M.stateCount) (w : List α) : Fin M.stateCount :=
  List.foldl M.step q w

/-- Definitional unfolding of `FinDFA.evalFrom`. -/
theorem evalFrom_def (M : FinDFA α) (q : Fin M.stateCount) (w : List α) :
    M.evalFrom q w = List.foldl M.step q w := rfl

@[simp, grind =]
theorem evalFrom_nil (M : FinDFA α) (q : Fin M.stateCount) :
    M.evalFrom q [] = q := rfl

@[simp, grind =]
theorem evalFrom_cons (M : FinDFA α) (q : Fin M.stateCount) (a : α) (w : List α) :
    M.evalFrom q (a :: w) = M.evalFrom (M.step q a) w := rfl

@[simp, grind =]
theorem evalFrom_singleton (M : FinDFA α) (q : Fin M.stateCount) (a : α) :
    M.evalFrom q [a] = M.step q a := rfl

@[simp, grind =]
theorem evalFrom_append_singleton (M : FinDFA α) (q : Fin M.stateCount) (w : List α) (a : α) :
    M.evalFrom q (w ++ [a]) = M.step (M.evalFrom q w) a := by
  simp [evalFrom]

/-- Word concatenation identity for `FinDFA.evalFrom`. -/
theorem evalFrom_append (M : FinDFA α) (q : Fin M.stateCount) (u v : List α) :
    M.evalFrom q (u ++ v) = M.evalFrom (M.evalFrom q u) v :=
  List.foldl_append

/-- `FinDFA.evalFrom` agrees definitionally with `M.toDFA.evalFrom`. -/
theorem evalFrom_eq_toDFA (M : FinDFA α) (q : Fin M.stateCount) (w : List α) :
    M.evalFrom q w = M.toDFA.evalFrom q w := rfl

/-- Evaluates `M : FinDFA α` on word `w` starting from `M.start`. -/
def eval (M : FinDFA α) (w : List α) : Fin M.stateCount :=
  M.evalFrom M.start w

/-- Definitional unfolding of `FinDFA.eval`. -/
theorem eval_def (M : FinDFA α) (w : List α) :
    M.eval w = M.evalFrom M.start w := rfl

@[simp, grind =]
theorem eval_nil (M : FinDFA α) : M.eval [] = M.start := rfl

@[simp, grind =]
theorem eval_singleton (M : FinDFA α) (a : α) : M.eval [a] = M.step M.start a := rfl

@[simp, grind =]
theorem eval_append_singleton (M : FinDFA α) (w : List α) (a : α) :
    M.eval (w ++ [a]) = M.step (M.eval w) a :=
  M.evalFrom_append_singleton M.start w a

/-- Word concatenation identity for `FinDFA.eval`. -/
theorem eval_append (M : FinDFA α) (u v : List α) :
    M.eval (u ++ v) = M.evalFrom (M.eval u) v :=
  M.evalFrom_append M.start u v

/-- `FinDFA.eval` agrees definitionally with `M.toDFA.eval`. -/
theorem eval_eq_toDFA (M : FinDFA α) (w : List α) :
    M.eval w = M.toDFA.eval w := rfl

/-- Computable Boolean acceptance test for `M : FinDFA α` on input word `w`. -/
def evalBool (M : FinDFA α) (w : List α) : Bool :=
  M.accept (M.eval w)

/-- Definitional unfolding of `FinDFA.evalBool`. -/
theorem evalBool_def (M : FinDFA α) (w : List α) :
    M.evalBool w = M.accept (M.eval w) := rfl

@[simp, grind =]
theorem evalBool_nil (M : FinDFA α) : M.evalBool [] = M.accept M.start := rfl

/-- The formal language accepted by `M : FinDFA α`. -/
def accepts (M : FinDFA α) : Language α :=
  {w | M.evalBool w = true}

/-- Definitional unfolding of `FinDFA.accepts`. -/
theorem accepts_def (M : FinDFA α) : M.accepts = {w | M.evalBool w = true} := rfl

@[simp, grind =]
theorem mem_accepts_iff (M : FinDFA α) (w : List α) :
    w ∈ M.accepts ↔ M.evalBool w = true := Iff.rfl

/-- `FinDFA.accepts` coincides with `M.toDFA.accepts`. -/
theorem accepts_eq_toDFA_accepts (M : FinDFA α) :
    M.accepts = M.toDFA.accepts := by
  ext w; rfl

/-- The language accepted by any `FinDFA` is regular. -/
theorem isRegular_accepts (M : FinDFA α) : M.accepts.IsRegular :=
  Language.isRegular_iff.mpr
    ⟨Fin M.stateCount, inferInstance, M.toDFA, M.accepts_eq_toDFA_accepts.symm⟩

/-- Complement automaton `M.compl` flipping the Boolean acceptance predicate. -/
def compl (M : FinDFA α) : FinDFA α where
  stateCount := M.stateCount
  step := M.step
  start := M.start
  accept := fun q ↦ !(M.accept q)

/-- Definitional unfolding of `FinDFA.compl`. -/
theorem compl_def (M : FinDFA α) :
    M.compl = ⟨M.stateCount, M.step, M.start, fun q ↦ !(M.accept q)⟩ := rfl

@[simp, grind =]
theorem evalFrom_compl (M : FinDFA α) (q : Fin M.stateCount) (w : List α) :
    M.compl.evalFrom q w = M.evalFrom q w := rfl

@[simp, grind =]
theorem eval_compl (M : FinDFA α) (w : List α) :
    M.compl.eval w = M.eval w := rfl

@[simp, grind =]
theorem evalBool_compl (M : FinDFA α) (w : List α) :
    M.compl.evalBool w = !(M.evalBool w) := rfl

@[simp, grind =]
theorem accepts_compl (M : FinDFA α) : M.compl.accepts = (M.accepts)ᶜ := by
  ext w
  change M.compl.evalBool w = true ↔ w ∉ M.accepts
  simp [evalBool_compl, mem_accepts_iff]

/-- Synchronous product `FinDFA` of `M₁` and `M₂` with Boolean acceptance combiner `F`. -/
def prod (M₁ M₂ : FinDFA α) (F : Fin M₁.stateCount → Fin M₂.stateCount → Bool) : FinDFA α where
  stateCount := M₁.stateCount * M₂.stateCount
  step q a :=
    let p := finProdFinEquiv.symm q
    finProdFinEquiv (M₁.step p.1 a, M₂.step p.2 a)
  start := finProdFinEquiv (M₁.start, M₂.start)
  accept q :=
    let p := finProdFinEquiv.symm q
    F p.1 p.2

/-- Definitional unfolding of `FinDFA.prod`. -/
theorem prod_def (M₁ M₂ : FinDFA α) (F : Fin M₁.stateCount → Fin M₂.stateCount → Bool) :
    M₁.prod M₂ F =
      { stateCount := M₁.stateCount * M₂.stateCount
        step := fun q a ↦
          let p := finProdFinEquiv.symm q
          finProdFinEquiv (M₁.step p.1 a, M₂.step p.2 a)
        start := finProdFinEquiv (M₁.start, M₂.start)
        accept := fun q ↦
          let p := finProdFinEquiv.symm q
          F p.1 p.2 } := rfl

@[simp, grind =]
theorem evalFrom_prod (M₁ M₂ : FinDFA α) (F : Fin M₁.stateCount → Fin M₂.stateCount → Bool)
    (q₁ : Fin M₁.stateCount) (q₂ : Fin M₂.stateCount) (w : List α) :
    (M₁.prod M₂ F).evalFrom (finProdFinEquiv (q₁, q₂)) w =
      finProdFinEquiv (M₁.evalFrom q₁ w, M₂.evalFrom q₂ w) := by
  induction w generalizing q₁ q₂ with
  | nil => rfl
  | cons a w ih =>
    change (M₁.prod M₂ F).evalFrom ((M₁.prod M₂ F).step (finProdFinEquiv (q₁, q₂)) a) w = _
    have hstep : (M₁.prod M₂ F).step (finProdFinEquiv (q₁, q₂)) a =
        finProdFinEquiv (M₁.step q₁ a, M₂.step q₂ a) := by
      simp [prod]
    rw [hstep]
    exact ih (M₁.step q₁ a) (M₂.step q₂ a)

@[simp, grind =]
theorem eval_prod (M₁ M₂ : FinDFA α) (F : Fin M₁.stateCount → Fin M₂.stateCount → Bool)
    (w : List α) :
    (M₁.prod M₂ F).eval w = finProdFinEquiv (M₁.eval w, M₂.eval w) :=
  evalFrom_prod M₁ M₂ F M₁.start M₂.start w

@[simp, grind =]
theorem evalBool_prod (M₁ M₂ : FinDFA α) (F : Fin M₁.stateCount → Fin M₂.stateCount → Bool)
    (w : List α) :
    (M₁.prod M₂ F).evalBool w = F (M₁.eval w) (M₂.eval w) := by
  rw [evalBool_def, eval_prod]
  dsimp only [prod]
  rw [Equiv.symm_apply_apply]

@[grind =]
theorem mem_accepts_prod_iff (M₁ M₂ : FinDFA α)
    (F : Fin M₁.stateCount → Fin M₂.stateCount → Bool) (w : List α) :
    w ∈ (M₁.prod M₂ F).accepts ↔ F (M₁.eval w) (M₂.eval w) = true := by
  simp

/-- Product `FinDFA` recognizing the intersection `M₁.accepts ⊓ M₂.accepts`. -/
def prodInter (M₁ M₂ : FinDFA α) : FinDFA α :=
  M₁.prod M₂ fun q₁ q₂ ↦ M₁.accept q₁ && M₂.accept q₂

/-- Definitional unfolding of `FinDFA.prodInter`. -/
theorem prodInter_def (M₁ M₂ : FinDFA α) :
    M₁.prodInter M₂ = M₁.prod M₂ fun q₁ q₂ ↦ M₁.accept q₁ && M₂.accept q₂ := rfl

@[simp, grind =]
theorem evalFrom_prodInter (M₁ M₂ : FinDFA α) (q₁ : Fin M₁.stateCount) (q₂ : Fin M₂.stateCount)
    (w : List α) :
    (M₁.prodInter M₂).evalFrom (finProdFinEquiv (q₁, q₂)) w =
      finProdFinEquiv (M₁.evalFrom q₁ w, M₂.evalFrom q₂ w) :=
  evalFrom_prod M₁ M₂ _ q₁ q₂ w

@[simp, grind =]
theorem eval_prodInter (M₁ M₂ : FinDFA α) (w : List α) :
    (M₁.prodInter M₂).eval w = finProdFinEquiv (M₁.eval w, M₂.eval w) :=
  eval_prod M₁ M₂ _ w

@[simp, grind =]
theorem evalBool_prodInter (M₁ M₂ : FinDFA α) (w : List α) :
    (M₁.prodInter M₂).evalBool w = (M₁.evalBool w && M₂.evalBool w) :=
  evalBool_prod M₁ M₂ _ w

@[simp, grind =]
theorem accepts_prodInter (M₁ M₂ : FinDFA α) :
    (M₁.prodInter M₂).accepts = M₁.accepts ⊓ M₂.accepts := by
  ext w; simp [Language.mem_inf]

/-- Product `FinDFA` recognizing the union `M₁.accepts + M₂.accepts`. -/
def prodUnion (M₁ M₂ : FinDFA α) : FinDFA α :=
  M₁.prod M₂ fun q₁ q₂ ↦ M₁.accept q₁ || M₂.accept q₂

/-- Definitional unfolding of `FinDFA.prodUnion`. -/
theorem prodUnion_def (M₁ M₂ : FinDFA α) :
    M₁.prodUnion M₂ = M₁.prod M₂ fun q₁ q₂ ↦ M₁.accept q₁ || M₂.accept q₂ := rfl

@[simp, grind =]
theorem evalFrom_prodUnion (M₁ M₂ : FinDFA α) (q₁ : Fin M₁.stateCount) (q₂ : Fin M₂.stateCount)
    (w : List α) :
    (M₁.prodUnion M₂).evalFrom (finProdFinEquiv (q₁, q₂)) w =
      finProdFinEquiv (M₁.evalFrom q₁ w, M₂.evalFrom q₂ w) :=
  evalFrom_prod M₁ M₂ _ q₁ q₂ w

@[simp, grind =]
theorem eval_prodUnion (M₁ M₂ : FinDFA α) (w : List α) :
    (M₁.prodUnion M₂).eval w = finProdFinEquiv (M₁.eval w, M₂.eval w) :=
  eval_prod M₁ M₂ _ w

@[simp, grind =]
theorem evalBool_prodUnion (M₁ M₂ : FinDFA α) (w : List α) :
    (M₁.prodUnion M₂).evalBool w = (M₁.evalBool w || M₂.evalBool w) :=
  evalBool_prod M₁ M₂ _ w

@[simp, grind =]
theorem accepts_prodUnion (M₁ M₂ : FinDFA α) :
    (M₁.prodUnion M₂).accepts = M₁.accepts + M₂.accepts := by
  ext w; simp [Language.mem_add]

/-- Product `FinDFA` recognizing the language difference `M₁.accepts - M₂.accepts`. -/
def sdiff (M₁ M₂ : FinDFA α) : FinDFA α :=
  M₁.prod M₂ fun q₁ q₂ ↦ M₁.accept q₁ && !(M₂.accept q₂)

/-- Definitional unfolding of `FinDFA.sdiff`. -/
theorem sdiff_def (M₁ M₂ : FinDFA α) :
    M₁.sdiff M₂ = M₁.prod M₂ fun q₁ q₂ ↦ M₁.accept q₁ && !(M₂.accept q₂) := rfl

@[simp, grind =]
theorem accepts_sdiff (M₁ M₂ : FinDFA α) :
    (M₁.sdiff M₂).accepts = M₁.accepts - M₂.accepts := by
  ext w
  rw [sdiff_def, mem_accepts_prod_iff, Bool.and_eq_true, Bool.not_eq_true',
    Language.mem_sub, mem_accepts_iff, mem_accepts_iff, evalBool_def, evalBool_def]
  simp

section Primcodable

/-- Table-validity predicate for explicit list-encoded `FinDFA`s over a `k`-letter alphabet:
a tuple `(n, table, s, acc)` is well-formed iff `table` has `n` rows each of length `k` with
entries `< n`, `s < n`, and `acc` has length `n`. -/
def IsTableCode (k : ℕ) (p : ℕ × List (List ℕ) × ℕ × List Bool) : Prop :=
  p.2.1.length = p.1 ∧
    (∀ r ∈ p.2.1, r.length = k ∧ ∀ x ∈ r, x < p.1) ∧
    p.2.2.1 < p.1 ∧
    p.2.2.2.length = p.1

/-- Decidability of `FinDFA.IsTableCode k`. -/
instance instDecidablePredIsTableCode (k : ℕ) : DecidablePred (IsTableCode k) := by
  intro p
  unfold IsTableCode
  infer_instance

/-- `FinDFA.IsTableCode k` is a primitive recursive predicate. -/
theorem primrecPred_isTableCode (k : ℕ) : PrimrecPred (IsTableCode k) := by
  have h1 : PrimrecPred fun p : ℕ × List (List ℕ) × ℕ × List Bool ↦ p.2.1.length = p.1 :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst
  have hrow1 : PrimrecRel fun (r : List ℕ) (n : ℕ) ↦ r.length = k :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const k)
  have hrow2 : PrimrecRel fun (r : List ℕ) (n : ℕ) ↦ ∀ x ∈ r, x < n :=
    PrimrecRel.forall_mem_list Primrec.nat_lt
  have hrow : PrimrecRel fun (r : List ℕ) (n : ℕ) ↦ r.length = k ∧ ∀ x ∈ r, x < n :=
    PrimrecPred.and hrow1 hrow2
  have h2 : PrimrecPred fun p : ℕ × List (List ℕ) × ℕ × List Bool ↦
      ∀ r ∈ p.2.1, r.length = k ∧ ∀ x ∈ r, x < p.1 :=
    (PrimrecRel.forall_mem_list hrow).comp (Primrec.fst.comp Primrec.snd) Primrec.fst
  have h3 : PrimrecPred fun p : ℕ × List (List ℕ) × ℕ × List Bool ↦ p.2.2.1 < p.1 :=
    Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst
  have h4 : PrimrecPred fun p : ℕ × List (List ℕ) × ℕ × List Bool ↦ p.2.2.2.length = p.1 :=
    Primrec.eq.comp
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) Primrec.fst
  exact ((h1.and h2).and (h3.and h4)).of_eq fun p ↦ by simp [IsTableCode, and_assoc]

/-- `Primcodable` structure on well-formed table encodings `{ p // IsTableCode k p }`. -/
instance instPrimcodableTableCode (k : ℕ) :
    Primcodable { p : ℕ × List (List ℕ) × ℕ × List Bool // IsTableCode k p } :=
  Primcodable.subtype (primrecPred_isTableCode k)

/-- Equivalence between `FinDFA α` and well-formed transition-table encodings
`{ p // IsTableCode (Fintype.card α) p }`. -/
noncomputable def equivTableCode [Fintype α] :
    FinDFA α ≃ { p : ℕ × List (List ℕ) × ℕ × List Bool // IsTableCode (Fintype.card α) p } where
  toFun M :=
    let e := Fintype.equivFin α
    ⟨(M.stateCount,
      List.ofFn fun q : Fin M.stateCount ↦
        List.ofFn fun j : Fin (Fintype.card α) ↦ (M.step q (e.symm j)).val,
      M.start.val,
      List.ofFn M.accept),
      by
        refine ⟨by simp, fun r hr ↦ ?_, M.start.isLt, by simp⟩
        rw [List.mem_ofFn] at hr
        obtain ⟨q, rfl⟩ := hr
        refine ⟨by simp, fun x hx ↦ ?_⟩
        rw [List.mem_ofFn] at hx
        obtain ⟨j, rfl⟩ := hx
        exact (M.step q (e.symm j)).isLt⟩
  invFun c :=
    let e := Fintype.equivFin α
    { stateCount := c.1.1
      step := fun q a ↦
        have hq : q.val < c.1.2.1.length := c.2.1.symm ▸ q.isLt
        have hrow := c.2.2.1 _ (List.getElem_mem hq)
        have ha : (e a).val < c.1.2.1[q.val].length := hrow.1.symm ▸ (e a).isLt
        ⟨c.1.2.1[q.val][e a], hrow.2 _ (List.getElem_mem ha)⟩
      start := ⟨c.1.2.2.1, c.2.2.2.1⟩
      accept := fun q ↦
        have hq : q.val < c.1.2.2.2.length := c.2.2.2.2.symm ▸ q.isLt
        c.1.2.2.2[q.val] }
  left_inv M := by
    cases M with
    | mk n step start accept =>
      dsimp only
      congr 1
      · funext q a
        ext
        simp [List.getElem_ofFn]
      · funext q
        simp [List.getElem_ofFn]
  right_inv c := by
    rcases c with ⟨⟨n, table, s, acc⟩, h1, h2, h3, h4⟩
    apply Subtype.ext
    dsimp only
    ext1
    · rfl
    ext1
    · refine List.ext_getElem (by simp [h1]) fun i hi1 hi2 ↦ ?_
      rw [List.getElem_ofFn]
      refine List.ext_getElem (by simp [(h2 _ (List.getElem_mem hi2)).1]) fun j hj1 hj2 ↦ ?_
      simp [List.getElem_ofFn]
    ext1
    · rfl
    · refine List.ext_getElem (by simp [h4]) fun i hi1 hi2 ↦ ?_
      simp [List.getElem_ofFn]

/-- Canonical `Primcodable` encoding of `FinDFA α` over any finite alphabet `α`. -/
noncomputable instance instPrimcodable [Fintype α] : Primcodable (FinDFA α) :=
  Primcodable.ofEquiv _ equivTableCode

/-- Evaluating `FinDFA.evalBool` is primitive recursive in `(M, w)` over any finite
`Primcodable` alphabet. -/
theorem primrec₂_evalBool [Fintype α] [Primcodable α] :
    Primrec₂ (fun (M : FinDFA α) (w : List α) ↦ M.evalBool w) := by
  let e := Fintype.equivFin α
  have hcode : Primrec (fun M : FinDFA α ↦ (equivTableCode M).1) :=
    Primrec.subtype_val.comp (Primrec.of_equiv (e := equivTableCode))
  have htable : Primrec (fun M : FinDFA α ↦ (equivTableCode M).1.2.1) :=
    (Primrec.fst.comp Primrec.snd).comp hcode
  have hstart : Primrec (fun M : FinDFA α ↦ (equivTableCode M).1.2.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp hcode
  have hacc : Primrec (fun M : FinDFA α ↦ (equivTableCode M).1.2.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp hcode
  have hmap : Primrec (fun w : List α ↦ w.map (fun a ↦ (e a).val)) :=
    Primrec.list_map Primrec.id
      (Primrec.to₂ (Primrec.fin_val.comp ((Primrec.dom_finite e).comp Primrec.snd)))
  have hstep : Primrec₂ (fun (x : FinDFA α × List α) (sj : ℕ × ℕ) ↦
      ((equivTableCode x.1).1.2.1.getD sj.1 []).getD sj.2 0) := by
    refine Primrec₂.mk ?_
    have hrow : Primrec fun y : (FinDFA α × List α) × (ℕ × ℕ) ↦
        (equivTableCode y.1.1).1.2.1.getD y.2.1 [] :=
      Primrec.comp (Primrec₂.uncurry.mpr (Primrec.list_getD (α := List ℕ) []))
        (Primrec.pair (htable.comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))
    exact Primrec.comp (Primrec₂.uncurry.mpr (Primrec.list_getD (α := ℕ) 0))
      (Primrec.pair hrow (Primrec.snd.comp Primrec.snd))
  have hfold : Primrec (fun x : FinDFA α × List α ↦
      (x.2.map (fun a ↦ (e a).val)).foldl
        (fun s j ↦ ((equivTableCode x.1).1.2.1.getD s []).getD j 0)
        (equivTableCode x.1).1.2.2.1) :=
    Primrec.list_foldl (hmap.comp Primrec.snd) (hstart.comp Primrec.fst) hstep
  have hbool : Primrec₂ (fun (M : FinDFA α) (w : List α) ↦
      (equivTableCode M).1.2.2.2.getD
        ((w.map (fun a ↦ (e a).val)).foldl
          (fun s j ↦ ((equivTableCode M).1.2.1.getD s []).getD j 0)
          (equivTableCode M).1.2.2.1)
        false) := by
    have hbase : Primrec (fun x : FinDFA α × List α ↦
        (equivTableCode x.1).1.2.2.2.getD
          ((x.2.map (fun a ↦ (e a).val)).foldl
            (fun s j ↦ ((equivTableCode x.1).1.2.1.getD s []).getD j 0)
            (equivTableCode x.1).1.2.2.1)
          false) :=
      Primrec.comp (Primrec₂.uncurry.mpr (Primrec.list_getD (α := Bool) false))
        (Primrec.pair (hacc.comp Primrec.fst) hfold)
    exact Primrec.to₂ hbase
  refine hbool.of_eq fun M w ↦ ?_
  have hval (q : Fin M.stateCount) (u : List α) :
      (u.map (fun a ↦ (e a).val)).foldl
        (fun s j ↦ ((equivTableCode M).1.2.1.getD s []).getD j 0) q.val =
      (M.evalFrom q u).val := by
    induction u generalizing q with
    | nil => rfl
    | cons a u ih =>
      simp only [List.map_cons, List.foldl_cons, evalFrom_cons]
      have hstep' :
          ((equivTableCode M).1.2.1.getD q.val []).getD (e a).val 0 = (M.step q a).val := by
        simp [e, equivTableCode, List.getD_eq_getElem?_getD, List.getElem_ofFn]
      rw [hstep']
      exact ih (M.step q a)
  have hev := hval M.start w
  rw [← eval_def] at hev
  have hstart_eq : (equivTableCode M).1.2.2.1 = M.start.val := rfl
  rw [hstart_eq, hev]
  simp [evalBool, equivTableCode, List.getD_eq_getElem?_getD, List.getElem_ofFn]

end Primcodable

section FiniteQuotient

variable {G Q ι : Type*} [Group G] [Group Q] [Fintype Q]

/-- Given a generating family `P : Group.Generators G ι`, a homomorphism `φ : G →* Q` into a
finite group `Q`, and a decidable target subset `T : Set Q`, constructs a `FinDFA (ι × Bool)`
recognizing `{w : List (ι × Bool) | φ (P.wordProd w) ∈ T}`. -/
noncomputable def ofFiniteQuotient (P : Group.Generators G ι) (φ : G →* Q)
    (T : Set Q) [DecidablePred (· ∈ T)] : FinDFA (ι × Bool) where
  stateCount := Fintype.card Q
  step q a :=
    (Fintype.equivFin Q)
      ((Fintype.equivFin Q).symm q * φ (cond a.2 (P.val a.1) (P.val a.1)⁻¹))
  start := Fintype.equivFin Q 1
  accept q := decide ((Fintype.equivFin Q).symm q ∈ T)

/-- Definitional unfolding of `FinDFA.ofFiniteQuotient`. -/
theorem ofFiniteQuotient_def (P : Group.Generators G ι) (φ : G →* Q)
    (T : Set Q) [DecidablePred (· ∈ T)] :
    ofFiniteQuotient P φ T =
      { stateCount := Fintype.card Q
        step := fun q a ↦
          (Fintype.equivFin Q)
            ((Fintype.equivFin Q).symm q * φ (cond a.2 (P.val a.1) (P.val a.1)⁻¹))
        start := Fintype.equivFin Q 1
        accept := fun q ↦ decide ((Fintype.equivFin Q).symm q ∈ T) } := rfl

/-- Extended transition evaluation of `FinDFA.ofFiniteQuotient` multiplies the current quotient
element on the right by `φ (P.wordProd w)`. -/
theorem evalFrom_ofFiniteQuotient (P : Group.Generators G ι) (φ : G →* Q)
    (T : Set Q) [DecidablePred (· ∈ T)] (q : Fin (Fintype.card Q)) (w : List (ι × Bool)) :
    (Fintype.equivFin Q).symm ((ofFiniteQuotient P φ T).evalFrom q w) =
      (Fintype.equivFin Q).symm q * φ (P.wordProd w) := by
  induction w generalizing q with
  | nil =>
    change (Fintype.equivFin Q).symm q = (Fintype.equivFin Q).symm q * φ (P.wordProd [])
    simp [P.wordProd_nil]
  | cons a w ih =>
    let q' : Fin (Fintype.card Q) := (ofFiniteQuotient P φ T).step q a
    change (Fintype.equivFin Q).symm ((ofFiniteQuotient P φ T).evalFrom q' w) =
      (Fintype.equivFin Q).symm q * φ (P.wordProd (a :: w))
    rw [ih q', P.wordProd_cons, map_mul]
    have hstep : (Fintype.equivFin Q).symm q' =
        (Fintype.equivFin Q).symm q * φ (cond a.2 (P.val a.1) (P.val a.1)⁻¹) := by
      simp [q', ofFiniteQuotient]
    rw [hstep, mul_assoc]

/-- Evaluating `FinDFA.ofFiniteQuotient` on `w` from its initial state recovers `φ (P.wordProd w)`
under `Fintype.equivFin Q`. -/
theorem eval_ofFiniteQuotient (P : Group.Generators G ι) (φ : G →* Q)
    (T : Set Q) [DecidablePred (· ∈ T)] (w : List (ι × Bool)) :
    (Fintype.equivFin Q).symm ((ofFiniteQuotient P φ T).eval w) = φ (P.wordProd w) := by
  change (Fintype.equivFin Q).symm
      ((ofFiniteQuotient P φ T).evalFrom (Fintype.equivFin Q 1) w) = φ (P.wordProd w)
  rw [evalFrom_ofFiniteQuotient]
  simp

/-- `FinDFA.ofFiniteQuotient P φ T` accepts `{w : List (ι × Bool) | φ (P.wordProd w) ∈ T}`. -/
@[simp, grind =]
theorem accepts_ofFiniteQuotient (P : Group.Generators G ι) (φ : G →* Q)
    (T : Set Q) [DecidablePred (· ∈ T)] :
    (ofFiniteQuotient P φ T).accepts = {w : List (ι × Bool) | φ (P.wordProd w) ∈ T} := by
  ext w
  change (ofFiniteQuotient P φ T).accept ((ofFiniteQuotient P φ T).eval w) = true ↔
    φ (P.wordProd w) ∈ T
  have hacc : (ofFiniteQuotient P φ T).accept ((ofFiniteQuotient P φ T).eval w) =
      decide ((Fintype.equivFin Q).symm ((ofFiniteQuotient P φ T).eval w) ∈ T) := rfl
  rw [hacc, eval_ofFiniteQuotient, decide_eq_true_eq]

end FiniteQuotient

end FinDFA

end EffectiveDFA

section RecognisableAndRational

namespace Group.Generators

variable {G ι : Type*} [Group G]

/-- A subset `L : Set G` is *recognisable* with respect to a generating family
`P : Group.Generators G ι` if the language `{w : List (ι × Bool) | P.wordProd w ∈ L}` of words
evaluating into `L` is regular. -/
def IsRecognisable (P : Group.Generators G ι) (L : Set G) : Prop :=
  Language.IsRegular {w : List (ι × Bool) | P.wordProd w ∈ L}

/-- Definitional unfolding of `Group.Generators.IsRecognisable`. -/
theorem isRecognisable_def (P : Group.Generators G ι) (L : Set G) :
    P.IsRecognisable L = Language.IsRegular {w : List (ι × Bool) | P.wordProd w ∈ L} := rfl

/-- `P.IsRecognisable L` iff `{w | P.wordProd w ∈ L}` is a regular language. -/
@[simp, grind =]
theorem isRecognisable_iff (P : Group.Generators G ι) (L : Set G) :
    P.IsRecognisable L ↔ Language.IsRegular {w : List (ι × Bool) | P.wordProd w ∈ L} := Iff.rfl

/-- A subset `L : Set G` is *rational* with respect to a generating family
`P : Group.Generators G ι` if `L = P.wordProd '' R` for some regular language
`R : Language (ι × Bool)`. -/
def IsRational (P : Group.Generators G ι) (L : Set G) : Prop :=
  ∃ R : Language (ι × Bool), R.IsRegular ∧ L = P.wordProd '' R

/-- Definitional unfolding of `Group.Generators.IsRational`. -/
theorem isRational_def (P : Group.Generators G ι) (L : Set G) :
    P.IsRational L = ∃ R : Language (ι × Bool), R.IsRegular ∧ L = P.wordProd '' R := rfl

/-- `P.IsRational L` iff `L` is the image under `P.wordProd` of some regular language. -/
@[simp, grind =]
theorem isRational_iff (P : Group.Generators G ι) (L : Set G) :
    P.IsRational L ↔ ∃ R : Language (ι × Bool), R.IsRegular ∧ L = P.wordProd '' R := Iff.rfl

/-- Every recognisable subset of a group is rational. -/
theorem IsRecognisable.isRational {P : Group.Generators G ι} {L : Set G}
    (h : P.IsRecognisable L) : P.IsRational L := by
  refine ⟨{w : List (ι × Bool) | P.wordProd w ∈ L}, h, ?_⟩
  ext g
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun hg ↦ let ⟨w, hw⟩ := P.wordProd_surjective g; ⟨w, hw ▸ hg, hw⟩,
    fun ⟨w, hw, hwg⟩ ↦ hwg ▸ hw⟩

/-- The empty set is recognisable. -/
theorem isRecognisable_empty (P : Group.Generators G ι) : P.IsRecognisable ∅ := by
  let M : FinDFA (ι × Bool) := ⟨1, fun q _ ↦ q, 0, fun _ ↦ false⟩
  have hM : M.accepts = {w : List (ι × Bool) | P.wordProd w ∈ (∅ : Set G)} := by
    ext w
    change M.evalBool w = true ↔ False
    simp [M, FinDFA.evalBool_def]
  rw [isRecognisable_iff, ← hM]
  exact M.isRegular_accepts

/-- The whole group `Set.univ` is recognisable. -/
theorem isRecognisable_univ (P : Group.Generators G ι) : P.IsRecognisable Set.univ := by
  let M : FinDFA (ι × Bool) := ⟨1, fun q _ ↦ q, 0, fun _ ↦ true⟩
  have hM : M.accepts = {w : List (ι × Bool) | P.wordProd w ∈ (Set.univ : Set G)} := by
    ext w
    change M.evalBool w = true ↔ True
    simp [M, FinDFA.evalBool_def]
  rw [isRecognisable_iff, ← hM]
  exact M.isRegular_accepts

/-- Recognisable subsets are closed under complement. -/
theorem IsRecognisable.compl {P : Group.Generators G ι} {L : Set G}
    (h : P.IsRecognisable L) : P.IsRecognisable Lᶜ :=
  Language.IsRegular.compl h

/-- A subset `L` has recognisable complement iff `L` is recognisable. -/
theorem isRecognisable_compl_iff (P : Group.Generators G ι) (L : Set G) :
    P.IsRecognisable Lᶜ ↔ P.IsRecognisable L :=
  ⟨fun h ↦ by simpa using h.compl, IsRecognisable.compl⟩

/-- Recognisable subsets are closed under binary union. -/
theorem IsRecognisable.union {P : Group.Generators G ι} {L₁ L₂ : Set G}
    (h₁ : P.IsRecognisable L₁) (h₂ : P.IsRecognisable L₂) : P.IsRecognisable (L₁ ∪ L₂) := by
  let A : Language (ι × Bool) := {w | P.wordProd w ∈ L₁}
  let B : Language (ι × Bool) := {w | P.wordProd w ∈ L₂}
  have hun : ({w : List (ι × Bool) | P.wordProd w ∈ L₁ ∪ L₂} : Language (ι × Bool)) = A + B := by
    refine Language.ext fun w ↦ ?_
    rw [Language.mem_add]
    rfl
  rw [isRecognisable_iff, hun]
  exact h₁.add h₂

/-- Recognisable subsets are closed under binary intersection. -/
theorem IsRecognisable.inter {P : Group.Generators G ι} {L₁ L₂ : Set G}
    (h₁ : P.IsRecognisable L₁) (h₂ : P.IsRecognisable L₂) : P.IsRecognisable (L₁ ∩ L₂) := by
  let A : Language (ι × Bool) := {w | P.wordProd w ∈ L₁}
  let B : Language (ι × Bool) := {w | P.wordProd w ∈ L₂}
  have hinter : ({w : List (ι × Bool) | P.wordProd w ∈ L₁ ∩ L₂} : Language (ι × Bool)) =
      A ⊓ B := by
    refine Language.ext fun w ↦ ?_
    rfl
  rw [isRecognisable_iff, hinter]
  exact h₁.inf h₂

/-- Recognisable subsets are closed under set difference. -/
theorem IsRecognisable.sdiff {P : Group.Generators G ι} {L₁ L₂ : Set G}
    (h₁ : P.IsRecognisable L₁) (h₂ : P.IsRecognisable L₂) : P.IsRecognisable (L₁ \ L₂) := by
  let A : Language (ι × Bool) := {w | P.wordProd w ∈ L₁}
  let B : Language (ι × Bool) := {w | P.wordProd w ∈ L₂}
  have hsdiff : ({w : List (ι × Bool) | P.wordProd w ∈ L₁ \ L₂} : Language (ι × Bool)) =
      A - B := by
    refine Language.ext fun w ↦ ?_
    rw [Language.mem_sub]
    rfl
  rw [isRecognisable_iff, hsdiff]
  exact h₁.sub h₂

/-- The empty set is rational. -/
theorem isRational_empty (P : Group.Generators G ι) : P.IsRational ∅ :=
  (isRecognisable_empty P).isRational

/-- The whole group `Set.univ` is rational. -/
theorem isRational_univ (P : Group.Generators G ι) : P.IsRational Set.univ :=
  (isRecognisable_univ P).isRational

/-- Rational subsets are closed under binary union. -/
theorem IsRational.union {P : Group.Generators G ι} {L₁ L₂ : Set G}
    (h₁ : P.IsRational L₁) (h₂ : P.IsRational L₂) : P.IsRational (L₁ ∪ L₂) := by
  obtain ⟨R₁, hR₁, rfl⟩ := h₁
  obtain ⟨R₂, hR₂, rfl⟩ := h₂
  refine ⟨R₁ + R₂, hR₁.add hR₂, ?_⟩
  ext g
  simp only [Set.mem_union]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact ⟨w, (Language.mem_add R₁ R₂ w).mpr (Or.inl hw), rfl⟩
    · exact ⟨w, (Language.mem_add R₁ R₂ w).mpr (Or.inr hw), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rcases (Language.mem_add R₁ R₂ w).mp hw with hw₁ | hw₂
    · exact Or.inl ⟨w, hw₁, rfl⟩
    · exact Or.inr ⟨w, hw₂, rfl⟩

private theorem isRegular_singleton_word {α : Type*} (w : List α) :
    ({w} : Language α).IsRegular := by
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  refine (Set.finite_range (fun n : Fin (w.length + 1) ↦ ({w.drop n} : Language α)) |>.insert
    (0 : Language α)).subset ?_
  rintro _ ⟨u, rfl⟩
  by_cases h : u <+: w
  · obtain ⟨v, hv⟩ := h
    have hlen : u.length < w.length + 1 := by
      have hlen_eq := congrArg List.length hv
      rw [List.length_append] at hlen_eq
      omega
    right
    refine ⟨⟨u.length, hlen⟩, Language.ext fun z ↦ ?_⟩
    simp only [Language.mem_leftQuotient]
    change z = w.drop u.length ↔ u ++ z = w
    have hdrop : w.drop u.length = v := by
      rw [← hv, List.drop_left]
    rw [hdrop, ← hv]
    exact ⟨fun hz ↦ by rw [hz], fun huz ↦ List.append_cancel_left huz⟩
  · left
    refine Language.ext fun z ↦ ?_
    simp only [Language.mem_leftQuotient]
    change u ++ z = w ↔ False
    exact ⟨fun huz ↦ h ⟨z, huz⟩, False.elim⟩

/-- Every singleton subset `{g}` of a group is rational. -/
theorem isRational_singleton (P : Group.Generators G ι) (g : G) : P.IsRational {g} := by
  obtain ⟨w, rfl⟩ := P.wordProd_surjective g
  refine ⟨({w} : Language (ι × Bool)), isRegular_singleton_word w, ?_⟩
  ext x
  change x = P.wordProd w ↔ x ∈ P.wordProd '' ({w} : Set (List (ι × Bool)))
  simp

/-- Every finite subset of a group is rational. -/
theorem isRational_of_finite (P : Group.Generators G ι) {L : Set G} (hL : L.Finite) :
    P.IsRational L := by
  induction L, hL using Set.Finite.induction_on with
  | empty => exact isRational_empty P
  | insert ha _ ih =>
    rw [Set.insert_eq]
    exact (isRational_singleton P _).union ih

/-- Preimages of arbitrary subsets under a homomorphism into a finite group are recognisable. -/
theorem isRecognisable_preimage_of_finiteQuotient (P : Group.Generators G ι)
    {Q : Type*} [Group Q] [Finite Q] (φ : G →* Q) (T : Set Q) :
    P.IsRecognisable (φ ⁻¹' T) := by
  classical
  let _ := Fintype.ofFinite Q
  have hacc := FinDFA.accepts_ofFiniteQuotient P φ T
  rw [isRecognisable_iff]
  have heq : ({w : List (ι × Bool) | P.wordProd w ∈ φ ⁻¹' T} : Language (ι × Bool)) =
      (FinDFA.ofFiniteQuotient P φ T).accepts := by
    rw [hacc]; rfl
  rw [heq]
  exact (FinDFA.ofFiniteQuotient P φ T).isRegular_accepts

/-- **Herbst–Thomas characterization (normal finite-index version)**: a subset `L ⊆ G` is
recognisable with respect to `P` if and only if `L` is a union of cosets of some normal subgroup
`N ⊴ G` of finite index. -/
theorem isRecognisable_iff_exists_normal_finiteIndex (P : Group.Generators G ι) (L : Set G) :
    P.IsRecognisable L ↔
      ∃ (N : Subgroup G) (_ : N.Normal) (_ : N.FiniteIndex),
        ∀ g h : G, QuotientGroup.mk' N g = QuotientGroup.mk' N h → (g ∈ L ↔ h ∈ L) := by
  constructor
  · intro hL
    let L' : Language (ι × Bool) := {w | P.wordProd w ∈ L}
    have hreg : L'.IsRegular := hL
    have hfin : Finite (PaperLib.Automata.NerodeQuotient L') :=
      (Language.isRegular_iff_finite_nerodeQuotient L').mp hreg
    let M₀ := L'.nerodeDFA
    have hcong : ∀ q : PaperLib.Automata.NerodeQuotient L', ∀ u v : List (ι × Bool),
        P.wordProd u = P.wordProd v → M₀.evalFrom q u = M₀.evalFrom q v := by
      intro q u v huv
      obtain ⟨r, rfl⟩ := L'.nerodeQuotientMk_surjective q
      simp only [M₀, Language.nerodeDFA_evalFrom, Language.nerodeQuotientMk_eq_iff,
        Language.nerodeCongruence_iff_forall]
      intro z
      change P.wordProd ((r ++ u) ++ z) ∈ L ↔ P.wordProd ((r ++ v) ++ z) ∈ L
      rw [P.wordProd_append, P.wordProd_append, P.wordProd_append, P.wordProd_append, huv]
    let act (g : G) (q : PaperLib.Automata.NerodeQuotient L') :
        PaperLib.Automata.NerodeQuotient L' :=
      M₀.evalFrom q (P.wordProd_surjective g).choose
    have hact_word (w : List (ι × Bool)) (q : PaperLib.Automata.NerodeQuotient L') :
        act (P.wordProd w) q = M₀.evalFrom q w :=
      hcong q _ w (P.wordProd_surjective (P.wordProd w)).choose_spec
    have hact_one (q : PaperLib.Automata.NerodeQuotient L') : act 1 q = q := by
      have h := hact_word [] q
      rw [P.wordProd_nil] at h
      exact h.trans (by simp)
    have hact_mul (g₁ g₂ : G) (q : PaperLib.Automata.NerodeQuotient L') :
        act (g₁ * g₂) q = act g₂ (act g₁ q) := by
      obtain ⟨w₁, rfl⟩ := P.wordProd_surjective g₁
      obtain ⟨w₂, rfl⟩ := P.wordProd_surjective g₂
      rw [← P.wordProd_append, hact_word (w₁ ++ w₂), DFA.evalFrom_of_append,
        ← hact_word w₁, ← hact_word w₂]
    let φ : G →* Equiv.Perm (PaperLib.Automata.NerodeQuotient L') :=
      { toFun := fun g ↦
          { toFun := act g⁻¹
            invFun := act g
            left_inv := fun q ↦ by rw [← hact_mul, inv_mul_cancel, hact_one]
            right_inv := fun q ↦ by rw [← hact_mul, mul_inv_cancel, hact_one] }
        map_one' := by ext q; simp [hact_one]
        map_mul' := fun g₁ g₂ ↦ by
          ext q
          simp [Equiv.Perm.mul_apply, mul_inv_rev, hact_mul] }
    let N := φ.ker
    have hfinQ : Finite (G ⧸ N) :=
      Finite.of_equiv φ.range (QuotientGroup.quotientKerEquivRange φ).toEquiv.symm
    have hfi : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    refine ⟨N, inferInstance, hfi, fun g h hgh ↦ ?_⟩
    have hker : g⁻¹ * h ∈ N := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, hgh,
        inv_mul_cancel]
    have hφeq : φ g = φ h := by
      rw [MonoidHom.mem_ker, map_mul, map_inv] at hker
      exact inv_mul_eq_one.mp hker
    have hact_eq : act g M₀.start = act h M₀.start := by
      have hφinv := congrArg
        (fun p : Equiv.Perm (PaperLib.Automata.NerodeQuotient L') ↦ p M₀.start)
        (congrArg Inv.inv hφeq)
      simpa [φ] using hφinv
    obtain ⟨w₁, rfl⟩ := P.wordProd_surjective g
    obtain ⟨w₂, rfl⟩ := P.wordProd_surjective h
    rw [hact_word w₁, hact_word w₂] at hact_eq
    have hw₁ : P.wordProd w₁ ∈ L ↔ M₀.evalFrom M₀.start w₁ ∈ M₀.accept := by
      change w₁ ∈ L' ↔ w₁ ∈ M₀.accepts
      rw [show M₀.accepts = L' from Language.nerodeDFA_accepts L']
    have hw₂ : P.wordProd w₂ ∈ L ↔ M₀.evalFrom M₀.start w₂ ∈ M₀.accept := by
      change w₂ ∈ L' ↔ w₂ ∈ M₀.accepts
      rw [show M₀.accepts = L' from Language.nerodeDFA_accepts L']
    rw [hw₁, hw₂, hact_eq]
  · rintro ⟨N, _, _, hL⟩
    have hpre : L = QuotientGroup.mk' N ⁻¹' (QuotientGroup.mk' N '' L) := by
      ext h
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hh ↦ ⟨h, hh, rfl⟩, fun ⟨g, hg, hgh⟩ ↦ (hL g h hgh).mp hg⟩
    rw [hpre]
    exact isRecognisable_preimage_of_finiteQuotient P (QuotientGroup.mk' N) _

/-- **Herbst–Thomas characterization (left-coset finite-index version)**: a subset `L ⊆ G` is
recognisable with respect to `P` if and only if `L` is a union of left cosets of some subgroup
`H ≤ G` of finite index. -/
theorem isRecognisable_iff_exists_finiteIndex_leftCosets (P : Group.Generators G ι) (L : Set G) :
    P.IsRecognisable L ↔
      ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ g h : G, g ∈ L → g⁻¹ * h ∈ H → h ∈ L := by
  rw [isRecognisable_iff_exists_normal_finiteIndex]
  constructor
  · rintro ⟨N, _, hfi, hL⟩
    refine ⟨N, hfi, fun g h hg hgh ↦ ?_⟩
    have hmk : QuotientGroup.mk' N g = QuotientGroup.mk' N h := by
      rw [← inv_mul_eq_one, ← map_inv, ← map_mul, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact hgh
    exact (hL g h hmk).mp hg
  · rintro ⟨H, _, hL⟩
    refine ⟨H.normalCore, inferInstance, inferInstance, fun g h hmk ↦ ?_⟩
    have hgh : g⁻¹ * h ∈ H.normalCore := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, hmk,
        inv_mul_cancel]
    have hgh' : g⁻¹ * h ∈ H := H.normalCore_le hgh
    have hhg' : h⁻¹ * g ∈ H := by
      have : (g⁻¹ * h)⁻¹ = h⁻¹ * g := by simp [mul_inv_rev]
      rw [← this]
      exact H.inv_mem hgh'
    exact ⟨fun hg ↦ hL g h hg hgh', fun hh ↦ hL h g hh hhg'⟩

/-- **Generating-set independence**: recognisability of a subset `L ⊆ G` does not depend on the
choice of generating family `P`. -/
theorem isRecognisable_iff_of_generators {ι₁ ι₂ : Type*}
    (P₁ : Group.Generators G ι₁) (P₂ : Group.Generators G ι₂) (L : Set G) :
    P₁.IsRecognisable L ↔ P₂.IsRecognisable L := by
  rw [isRecognisable_iff_exists_normal_finiteIndex, isRecognisable_iff_exists_normal_finiteIndex]

/-- Preimages under arbitrary group homomorphisms preserve recognisability. -/
theorem isRecognisable_preimage {H κ : Type*} [Group H]
    (P : Group.Generators G ι) (Q : Group.Generators H κ) (φ : G →* H)
    {L : Set H} (hL : Q.IsRecognisable L) : P.IsRecognisable (φ ⁻¹' L) := by
  rw [isRecognisable_iff_exists_normal_finiteIndex] at hL ⊢
  obtain ⟨N, _, _, hN⟩ := hL
  let ψ : G →* H ⧸ N := (QuotientGroup.mk' N).comp φ
  have hker : ψ.ker = N.comap φ := by
    ext g
    simp [ψ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  have hfinQ : Finite (G ⧸ N.comap φ) := by
    rw [← hker]
    exact Finite.of_equiv ψ.range (QuotientGroup.quotientKerEquivRange ψ).toEquiv.symm
  have hfi : (N.comap φ).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨N.comap φ, inferInstance, hfi, fun g h hgh ↦ ?_⟩
  have hker_gh : g⁻¹ * h ∈ N.comap φ := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, hgh,
      inv_mul_cancel]
  have hmk : QuotientGroup.mk' N (φ g) = QuotientGroup.mk' N (φ h) := by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    simpa [map_mul, map_inv] using hker_gh
  exact hN (φ g) (φ h) hmk

/-- If the abelianization of `G` is finite, then the preimage of every subset of `Abelianization G`
under `Abelianization.of` is recognisable in `G`. -/
theorem isRecognisable_preimage_abelianization (P : Group.Generators G ι)
    [Finite (Group.Abelianization G)] (S : Set (Group.Abelianization G)) :
    P.IsRecognisable (Group.Abelianization.of ⁻¹' S) :=
  isRecognisable_preimage_of_finiteQuotient P Group.Abelianization.of S

end Group.Generators

namespace FinDFA

/-- Explicit `FinDFA` recognizing words evaluating into `Abelianization.of ⁻¹' S` when
`Abelianization G` is finite. -/
noncomputable def ofAbelianization {G ι : Type*} [Group G] (P : Group.Generators G ι)
    [Fintype (Group.Abelianization G)] (S : Set (Group.Abelianization G)) [DecidablePred (· ∈ S)] :
    FinDFA (ι × Bool) :=
  ofFiniteQuotient P Group.Abelianization.of S

/-- Definitional unfolding of `FinDFA.ofAbelianization`. -/
theorem ofAbelianization_def {G ι : Type*} [Group G] (P : Group.Generators G ι)
    [Fintype (Group.Abelianization G)] (S : Set (Group.Abelianization G)) [DecidablePred (· ∈ S)] :
    ofAbelianization P S = ofFiniteQuotient P Group.Abelianization.of S := rfl

@[simp, grind =]
theorem accepts_ofAbelianization {G ι : Type*} [Group G] (P : Group.Generators G ι)
    [Fintype (Group.Abelianization G)] (S : Set (Group.Abelianization G)) [DecidablePred (· ∈ S)] :
    (ofAbelianization P S).accepts =
      {w : List (ι × Bool) | Group.Abelianization.of (P.wordProd w) ∈ S} :=
  accepts_ofFiniteQuotient P Group.Abelianization.of S

end FinDFA

namespace Group.Generators

/-- Every subset of a finite group is recognisable. -/
theorem isRecognisable_of_finite {G ι : Type*} [Group G] [Finite G]
    (P : Group.Generators G ι) (L : Set G) : P.IsRecognisable L := by
  simpa using isRecognisable_preimage_of_finiteQuotient P (MonoidHom.id G) L

/-- In an infinite group, no nonempty finite subset is recognisable. -/
theorem not_isRecognisable_of_infinite_of_finite_of_nonempty {G ι : Type*} [Group G] [Infinite G]
    (P : Group.Generators G ι) {L : Set G} (hfin : L.Finite) (hne : L.Nonempty) :
    ¬ P.IsRecognisable L := by
  intro hrec
  rw [isRecognisable_iff_exists_normal_finiteIndex] at hrec
  obtain ⟨N, _, hfi, hL⟩ := hrec
  obtain ⟨g, hg⟩ := hne
  have hsub : (fun n : N ↦ g * n.1) '' Set.univ ⊆ L := by
    rintro _ ⟨n, _, rfl⟩
    have hmk : QuotientGroup.mk' N g = QuotientGroup.mk' N (g * n.1) := by
      simp [QuotientGroup.mk'_apply]
    exact (hL g (g * n.1) hmk).mp hg
  have hinj : Function.Injective (fun n : N ↦ g * n.1) := fun _ _ h ↦
    Subtype.ext (mul_left_cancel h)
  have hN_fin : Finite N := by
    have himg_fin : ((fun n : N ↦ g * n.1) '' Set.univ).Finite := hfin.subset hsub
    have huniv_fin : (Set.univ : Set N).Finite :=
      Set.Finite.of_finite_image himg_fin hinj.injOn
    exact Set.finite_univ_iff.mp huniv_fin
  have hG_fin : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex N).mpr ⟨hN_fin, hfi⟩
  exact not_finite G

/-- Canonical single-generator family for `Multiplicative ℤ`. -/
def intGenerators : Group.Generators (Multiplicative ℤ) Unit where
  val := fun _ ↦ Multiplicative.ofAdd 1
  closure_eq_top := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd x) := by
      simp [← ofAdd_zsmul]
    rw [hx]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self ())) _

/-- Positive witness: the even-integer subgroup of `Multiplicative ℤ` is recognisable. -/
theorem isRecognisable_even_multiplicative_int :
    intGenerators.IsRecognisable {x : Multiplicative ℤ | Even (Multiplicative.toAdd x)} := by
  let φ : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))
  have _ : Finite (Multiplicative (ZMod 2)) :=
    Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  have hpre : {x : Multiplicative ℤ | Even (Multiplicative.toAdd x)} = φ ⁻¹' {1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    change Even (Multiplicative.toAdd x) ↔
      Multiplicative.ofAdd ((Multiplicative.toAdd x : ℤ) : ZMod 2) = 1
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact even_iff_two_dvd
  rw [hpre]
  exact isRecognisable_preimage_of_finiteQuotient intGenerators φ {1}

/-- Negative witness: the singleton `{1}` in `Multiplicative ℤ` is not recognisable. -/
theorem not_isRecognisable_singleton_one_int :
    ¬ intGenerators.IsRecognisable ({1} : Set (Multiplicative ℤ)) := by
  have _ : Infinite (Multiplicative ℤ) :=
    Infinite.of_surjective Multiplicative.toAdd Multiplicative.toAdd.surjective
  exact not_isRecognisable_of_infinite_of_finite_of_nonempty intGenerators
    (Set.finite_singleton 1) (Set.singleton_nonempty 1)

/-- Separation witness: `{1}` in `Multiplicative ℤ` is rational (yet not recognisable). -/
theorem isRational_singleton_one_int :
    intGenerators.IsRational ({1} : Set (Multiplicative ℤ)) :=
  isRational_singleton intGenerators 1

/-- Canonical generating family for the symmetric group `Equiv.Perm (Fin 3)`. -/
def permThreeGenerators : Group.Generators (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) where
  val := id
  closure_eq_top := by simp [Set.range_id]

/-- Non-abelian positive witness: the alternating subgroup `A₃` in `S₃` is recognisable. -/
theorem isRecognisable_permThree_even :
    permThreeGenerators.IsRecognisable
      {σ : Equiv.Perm (Fin 3) | Equiv.Perm.sign σ = 1} :=
  isRecognisable_of_finite permThreeGenerators _

end Group.Generators

end RecognisableAndRational
