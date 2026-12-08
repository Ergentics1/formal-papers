/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Computability.Partrec
public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Computability.Automata.AutomaticStructure

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card.Arithmetic
import PaperLib.Computability.Automata.RawDFATable
import TauCeti.Computability.Primrec.Bitwise

/-!
# First-Order Counting Quantifiers on Automatic Graphs

This module formalizes first-order graph logic $\mathrm{FO}(\exists^{\mathrm{even}},
\exists^{\mathrm{odd}}, \exists^\infty)$ extended with modulo-2 and infinity counting quantifiers,
its effective finite-automaton projections on synchronous word convolutions, Kuske–Lohrey uniform
decidability on automatic graphs, and the Erdős–Grünwald–Weiszfeld Eulerian degree sentences:

1. **Syntax, postfix coding, and exact cardinality semantics**: `Computability.CountingFOFormula`,
   `Computability.CountingFOSentence`, derived connectives, single-pass postfix stack coding
   (`Primcodable`), and graph satisfaction `Computability.CountingFOFormula.Realize`.
2. **Effective infinity and parity projections on `FinDFA`**: unary-tail path counts
   `Computability.tailCount`, pumping and finite-cardinality characterizations, and the counting
   projections `Computability.projInfDFA`, `Computability.projOddDFA`, `Computability.projEvenDFA`.
3. **Kuske–Lohrey automaton compilation and uniform computability**: formula compilation
   `Computability.compileFormula` over `Computability.canonicalDomainDFA`, sentence decision
   `Computability.decideCountingFOSentence`, correctness on arbitrary automatic presentations, and
   uniform computability `Computability.computable_decideCountingFOSentence`.
4. **Eulerian degree sentences**: `Computability.twoWayEulerianDegreeSentence` and
   `Computability.oneWayEulerianDegreeSentence`, their characterizations in terms of
   `(Graph.ofSimpleGraph G).eDegree` and `(Graph.ofSimpleGraph G).degree`, and verification on
   `Computability.natRayGraph`.

## Main declarations

* `Computability.CountingFOFormula`, `Computability.CountingFOSentence`,
  `Computability.CountingFOFormula.Realize`, `Computability.CountingFOSentence.Realize`.
* `Computability.tailCount`, `Computability.projInfDFA`, `Computability.projParityStep`,
  `Computability.projOddDFA`, `Computability.projEvenDFA`,
  `Computability.evalBool_projInfDFA_padTuple`, `Computability.evalBool_projOddDFA_padTuple`,
  `Computability.evalBool_projEvenDFA_padTuple`.
* `Computability.compileFormula`, `Computability.evalBool_compileFormula_padTuple`,
  `Computability.decideCountingFOSentence`, `Computability.decideCountingFOSentence_eq_true_iff`,
  `Computability.primrec_decideCountingFOSentence`,
  `Computability.computable_decideCountingFOSentence`.
* `Computability.twoWayEulerianDegreeSentence`, `Computability.oneWayEulerianDegreeSentence`,
  `Computability.realize_twoWayEulerianDegreeSentence_iff`,
  `Computability.realize_oneWayEulerianDegreeSentence_iff`,
  `Computability.decideCountingFOSentence_natRay_oneWay`,
  `Computability.decideCountingFOSentence_natRay_twoWay`.
-/

public section

universe u

section SyntaxAndSemantics

namespace Computability

/-- Formulas of first-order graph logic $\mathrm{FO}(\exists^{\mathrm{even}},
\exists^{\mathrm{odd}}, \exists^\infty)$ in `n` free variables `Fin n`. -/
inductive CountingFOFormula : ℕ → Type
  /-- Falsity $\bot$. -/
  | falsum {n : ℕ} : CountingFOFormula n
  /-- Atomic vertex equality $x_i = x_j$. -/
  | eq {n : ℕ} (i j : Fin n) : CountingFOFormula n
  /-- Atomic graph adjacency $x_i \sim x_j$. -/
  | adj {n : ℕ} (i j : Fin n) : CountingFOFormula n
  /-- Material implication $\varphi \to \psi$. -/
  | imp {n : ℕ} (φ ψ : CountingFOFormula n) : CountingFOFormula n
  /-- Existential quantification $\exists x_n\,\varphi$. -/
  | ex {n : ℕ} (φ : CountingFOFormula (n + 1)) : CountingFOFormula n
  /-- Infinity quantification $\exists^\infty x_n\,\varphi$. -/
  | exInf {n : ℕ} (φ : CountingFOFormula (n + 1)) : CountingFOFormula n
  /-- Finite even-cardinality quantification $\exists^{\mathrm{even}} x_n\,\varphi$. -/
  | exEven {n : ℕ} (φ : CountingFOFormula (n + 1)) : CountingFOFormula n
  /-- Finite odd-cardinality quantification $\exists^{\mathrm{odd}} x_n\,\varphi$. -/
  | exOdd {n : ℕ} (φ : CountingFOFormula (n + 1)) : CountingFOFormula n
  deriving DecidableEq

/-- Closed $\mathrm{FO}(\exists^{\mathrm{even}}, \exists^{\mathrm{odd}}, \exists^\infty)$
sentences over graphs. -/
abbrev CountingFOSentence : Type := CountingFOFormula 0

namespace CountingFOFormula

/-- Renames free variables of a `CountingFOFormula` along `ρ : Fin m → Fin n`. -/
def rename : {m n : ℕ} → (Fin m → Fin n) → CountingFOFormula m → CountingFOFormula n
  | _, _, _, .falsum => .falsum
  | _, _, ρ, .eq i j => .eq (ρ i) (ρ j)
  | _, _, ρ, .adj i j => .adj (ρ i) (ρ j)
  | _, _, ρ, .imp φ ψ => .imp (φ.rename ρ) (ψ.rename ρ)
  | _, n, ρ, .ex φ => .ex (φ.rename (Fin.snoc (fun i ↦ (ρ i).castSucc) (Fin.last n)))
  | _, n, ρ, .exInf φ => .exInf (φ.rename (Fin.snoc (fun i ↦ (ρ i).castSucc) (Fin.last n)))
  | _, n, ρ, .exEven φ => .exEven (φ.rename (Fin.snoc (fun i ↦ (ρ i).castSucc) (Fin.last n)))
  | _, n, ρ, .exOdd φ => .exOdd (φ.rename (Fin.snoc (fun i ↦ (ρ i).castSucc) (Fin.last n)))

/-- Logical negation $\neg \varphi \coloneqq \varphi \to \bot$. -/
def neg {n : ℕ} (φ : CountingFOFormula n) : CountingFOFormula n := φ.imp .falsum

/-- Truth $\top \coloneqq \neg \bot$. -/
def verum {n : ℕ} : CountingFOFormula n := (.falsum : CountingFOFormula n).neg

/-- Disjunction $\varphi \lor \psi \coloneqq \neg \varphi \to \psi$. -/
def disj {n : ℕ} (φ ψ : CountingFOFormula n) : CountingFOFormula n := φ.neg.imp ψ

/-- Conjunction $\varphi \land \psi \coloneqq \neg(\varphi \to \neg \psi)$. -/
def conj {n : ℕ} (φ ψ : CountingFOFormula n) : CountingFOFormula n := (φ.imp ψ.neg).neg

/-- Bi-implication $\varphi \leftrightarrow \psi$. -/
def iff {n : ℕ} (φ ψ : CountingFOFormula n) : CountingFOFormula n :=
  (φ.imp ψ).conj (ψ.imp φ)

/-- Universal quantification $\forall x_n\,\varphi \coloneqq \neg \exists x_n\,\neg\varphi$. -/
def all {n : ℕ} (φ : CountingFOFormula (n + 1)) : CountingFOFormula n := φ.neg.ex.neg

/-- Unique existential quantification $\exists! x_n\,\varphi$. -/
def exUnique {n : ℕ} (φ : CountingFOFormula (n + 1)) : CountingFOFormula n :=
  .ex (φ.conj (.all ((φ.rename
    (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc) (Fin.last (n + 1)))).imp
    (.eq (Fin.last n).castSucc (Fin.last (n + 1))))))

/-- Serializes a `CountingFOFormula` in postfix order as four-tuples `(tag, arity, i, j)`. -/
def toPostfix : {n : ℕ} → CountingFOFormula n → List (ℕ × ℕ × ℕ × ℕ)
  | n, .falsum => [(0, n, 0, 0)]
  | n, .eq i j => [(1, n, i.val, j.val)]
  | n, .adj i j => [(2, n, i.val, j.val)]
  | n, .imp φ ψ => φ.toPostfix ++ ψ.toPostfix ++ [(3, n, 0, 0)]
  | n, .ex φ => φ.toPostfix ++ [(4, n, 0, 0)]
  | n, .exInf φ => φ.toPostfix ++ [(5, n, 0, 0)]
  | n, .exEven φ => φ.toPostfix ++ [(6, n, 0, 0)]
  | n, .exOdd φ => φ.toPostfix ++ [(7, n, 0, 0)]

/-- Exact graph satisfaction semantics $G, \eta \models \varphi$ for `CountingFOFormula`. -/
def Realize {V : Type u} (G : SimpleGraph V) :
    {n : ℕ} → CountingFOFormula n → (Fin n → V) → Prop
  | _, .falsum, _ => False
  | _, .eq i j, env => env i = env j
  | _, .adj i j, env => G.Adj (env i) (env j)
  | _, .imp φ ψ, env => φ.Realize G env → ψ.Realize G env
  | _, .ex φ, env => ∃ x : V, φ.Realize G (Fin.snoc env x)
  | _, .exInf φ, env => {x : V | φ.Realize G (Fin.snoc env x)}.Infinite
  | _, .exEven φ, env =>
    {x : V | φ.Realize G (Fin.snoc env x)}.Finite ∧
      Even {x : V | φ.Realize G (Fin.snoc env x)}.ncard
  | _, .exOdd φ, env =>
    {x : V | φ.Realize G (Fin.snoc env x)}.Finite ∧
      Odd {x : V | φ.Realize G (Fin.snoc env x)}.ncard

@[simp, grind =] theorem realize_falsum {V : Type u} (G : SimpleGraph V) {n : ℕ} (env : Fin n → V) :
    (falsum : CountingFOFormula n).Realize G env ↔ False := Iff.rfl

@[simp, grind =] theorem realize_eq {V : Type u} (G : SimpleGraph V) {n : ℕ} (i j : Fin n)
    (env : Fin n → V) : (eq i j).Realize G env ↔ env i = env j := Iff.rfl

@[simp, grind =] theorem realize_adj {V : Type u} (G : SimpleGraph V) {n : ℕ} (i j : Fin n)
    (env : Fin n → V) : (adj i j).Realize G env ↔ G.Adj (env i) (env j) := Iff.rfl

@[simp, grind =] theorem realize_imp {V : Type u} (G : SimpleGraph V) {n : ℕ}
    (φ ψ : CountingFOFormula n) (env : Fin n → V) :
    (φ.imp ψ).Realize G env ↔ (φ.Realize G env → ψ.Realize G env) := Iff.rfl

@[simp, grind =] theorem realize_ex {V : Type u} (G : SimpleGraph V) {n : ℕ}
    (φ : CountingFOFormula (n + 1)) (env : Fin n → V) :
    φ.ex.Realize G env ↔ ∃ x : V, φ.Realize G (Fin.snoc env x) := Iff.rfl

@[simp, grind =] theorem realize_exInf {V : Type u} (G : SimpleGraph V) {n : ℕ}
    (φ : CountingFOFormula (n + 1)) (env : Fin n → V) :
    φ.exInf.Realize G env ↔ {x : V | φ.Realize G (Fin.snoc env x)}.Infinite := Iff.rfl

@[simp, grind =] theorem realize_exEven {V : Type u} (G : SimpleGraph V) {n : ℕ}
    (φ : CountingFOFormula (n + 1)) (env : Fin n → V) :
    φ.exEven.Realize G env ↔ {x : V | φ.Realize G (Fin.snoc env x)}.Finite ∧
      Even {x : V | φ.Realize G (Fin.snoc env x)}.ncard := Iff.rfl

@[simp, grind =] theorem realize_exOdd {V : Type u} (G : SimpleGraph V) {n : ℕ}
    (φ : CountingFOFormula (n + 1)) (env : Fin n → V) :
    φ.exOdd.Realize G env ↔ {x : V | φ.Realize G (Fin.snoc env x)}.Finite ∧
      Odd {x : V | φ.Realize G (Fin.snoc env x)}.ncard := Iff.rfl

@[simp, grind =] theorem realize_neg {V : Type u} (G : SimpleGraph V) {n : ℕ}
    (φ : CountingFOFormula n) (env : Fin n → V) :
    φ.neg.Realize G env ↔ ¬ φ.Realize G env := Iff.rfl

@[simp, grind =] theorem realize_verum {V : Type u} (G : SimpleGraph V) {n : ℕ} (env : Fin n → V) :
    (verum : CountingFOFormula n).Realize G env ↔ True := by simp [verum]

@[simp, grind =] theorem realize_disj {V : Type u} (G : SimpleGraph V) {n : ℕ}
    (φ ψ : CountingFOFormula n) (env : Fin n → V) :
    (φ.disj ψ).Realize G env ↔ φ.Realize G env ∨ ψ.Realize G env := by simp [disj]; tauto

@[simp, grind =] theorem realize_conj {V : Type u} (G : SimpleGraph V) {n : ℕ}
    (φ ψ : CountingFOFormula n) (env : Fin n → V) :
    (φ.conj ψ).Realize G env ↔ φ.Realize G env ∧ ψ.Realize G env := by simp [conj]

@[simp, grind =] theorem realize_iff {V : Type u} (G : SimpleGraph V) {n : ℕ}
    (φ ψ : CountingFOFormula n) (env : Fin n → V) :
    (φ.iff ψ).Realize G env ↔ (φ.Realize G env ↔ ψ.Realize G env) := by simp [iff]; tauto

@[simp, grind =] theorem realize_all {V : Type u} (G : SimpleGraph V) {n : ℕ}
    (φ : CountingFOFormula (n + 1)) (env : Fin n → V) :
    φ.all.Realize G env ↔ ∀ x : V, φ.Realize G (Fin.snoc env x) := by simp [all]

@[simp, grind =]
theorem realize_rename {V : Type u} (G : SimpleGraph V) {m n : ℕ}
    (ρ : Fin m → Fin n) (φ : CountingFOFormula m) (env : Fin n → V) :
    (φ.rename ρ).Realize G env ↔ φ.Realize G (env ∘ ρ) := by
  induction φ generalizing n with
  | falsum | eq _ _ | adj _ _ => rfl
  | imp φ ψ ihφ ihψ => simp [rename, ihφ, ihψ]
  | ex φ ih | exInf φ ih | exEven φ ih | exOdd φ ih =>
    have hcomp : ∀ x : V,
        (Fin.snoc env x) ∘ Fin.snoc (fun i ↦ (ρ i).castSucc) (Fin.last n) =
          Fin.snoc (env ∘ ρ) x := fun x ↦
      funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
    simp [rename, ih, hcomp]

@[simp, grind =]
theorem realize_exUnique {V : Type u} (G : SimpleGraph V) {n : ℕ}
    (φ : CountingFOFormula (n + 1)) (env : Fin n → V) :
    φ.exUnique.Realize G env ↔ ∃! x : V, φ.Realize G (Fin.snoc env x) := by
  simp only [exUnique, realize_ex, realize_conj, realize_all, realize_imp, realize_rename,
    realize_eq, ExistsUnique]
  refine exists_congr fun x ↦ and_congr_right' (forall_congr' fun y ↦ ?_)
  have hcomp : (Fin.snoc (Fin.snoc env x) y) ∘
      Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc) (Fin.last (n + 1)) = Fin.snoc env y :=
    funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
  rw [hcomp]; simp only [Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun h hy ↦ (h hy).symm, fun h hy ↦ (h hy).symm⟩

/-- Trichotomy link: $\exists^{\mathrm{even}} x_n\,\varphi$ holds iff neither
$\exists^\infty x_n\,\varphi$ nor $\exists^{\mathrm{odd}} x_n\,\varphi$ holds. -/
theorem realize_exEven_iff_not_exInf_and_not_exOdd {V : Type u} (G : SimpleGraph V) {n : ℕ}
    (φ : CountingFOFormula (n + 1)) (env : Fin n → V) :
    φ.exEven.Realize G env ↔ ¬ φ.exInf.Realize G env ∧ ¬ φ.exOdd.Realize G env := by
  simp only [realize_exEven, realize_exInf, realize_exOdd, Set.not_infinite, not_and,
    Nat.not_odd_iff_even]
  exact ⟨fun ⟨hf, he⟩ ↦ ⟨hf, fun _ ↦ he⟩, fun ⟨hf, h⟩ ↦ ⟨hf, h hf⟩⟩

end CountingFOFormula

namespace CountingFOSentence

/-- Graph satisfaction $G \models \sigma$ for closed sentences $\sigma$. -/
def Realize {V : Type u} (G : SimpleGraph V) (σ : CountingFOSentence) : Prop :=
  CountingFOFormula.Realize G σ Fin.elim0

/-- Definitional unfolding of `CountingFOSentence.Realize`. -/
theorem realize_def {V : Type u} (G : SimpleGraph V) (σ : CountingFOSentence) :
    CountingFOSentence.Realize G σ = CountingFOFormula.Realize G σ Fin.elim0 := (rfl)

end CountingFOSentence

/-- Single-step arity-stack transition validating postfix token streams. -/
def arityStackStep : Option (List ℕ) → (ℕ × ℕ × ℕ × ℕ) → Option (List ℕ)
  | none, _ => none
  | some stk, (t, m, a, b) =>
    if t = 0 then if a = 0 ∧ b = 0 then some (m :: stk) else none
    else if t = 1 ∨ t = 2 then if a < m ∧ b < m then some (m :: stk) else none
    else if t = 3 then
      if 2 ≤ stk.length ∧ (a = 0 ∧ b = 0) ∧ stk.getD 1 0 = m ∧ stk.getD 0 0 = m then
        some (m :: stk.tail.tail) else none
    else if (t = 4 ∨ t = 5) ∨ (t = 6 ∨ t = 7) then
      if 1 ≤ stk.length ∧ (a = 0 ∧ b = 0) ∧ stk.getD 0 0 = m + 1 then some (m :: stk.tail)
      else none
    else none

/-- Well-formedness predicate for postfix codes of `CountingFOFormula n`. -/
def IsFormulaCode (n : ℕ) (toks : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  toks.foldl arityStackStep (some []) = some [n]

/-- Definitional unfolding of `Computability.IsFormulaCode`. -/
theorem isFormulaCode_def (n : ℕ) (toks : List (ℕ × ℕ × ℕ × ℕ)) :
    IsFormulaCode n toks = (toks.foldl arityStackStep (some []) = some [n]) := (rfl)

/-- Decidability of `IsFormulaCode n`. -/
instance instDecidablePredIsFormulaCode (n : ℕ) : DecidablePred (IsFormulaCode n) :=
  fun toks ↦ inferInstanceAs (Decidable (toks.foldl arityStackStep (some []) = some [n]))

private theorem primrec₂_arityStackStep : Primrec₂ arityStackStep := by
  let X := (Option (List ℕ) × (ℕ × ℕ × ℕ × ℕ)) × List ℕ
  have ht : Primrec fun x : X ↦ x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hm : Primrec fun x : X ↦ x.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have ha : Primrec fun x : X ↦ x.1.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hb : Primrec fun x : X ↦ x.1.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hlen : Primrec fun x : X ↦ x.2.length := Primrec.list_length.comp Primrec.snd
  have hg0 : Primrec fun x : X ↦ x.2.getD 0 0 :=
    (Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0)
  have hg1 : Primrec fun x : X ↦ x.2.getD 1 0 :=
    (Primrec.list_getD 0).comp Primrec.snd (Primrec.const 1)
  have htl1 : Primrec fun x : X ↦ x.2.tail := Primrec.list_tail.comp Primrec.snd
  have htl2 : Primrec fun x : X ↦ x.2.tail.tail := Primrec.list_tail.comp htl1
  have haz : PrimrecPred fun x : X ↦ x.1.2.2.2.1 = 0 ∧ x.1.2.2.2.2 = 0 :=
    (Primrec.eq.comp ha (Primrec.const 0)).and (Primrec.eq.comp hb (Primrec.const 0))
  have hablt : PrimrecPred fun x : X ↦ x.1.2.2.2.1 < x.1.2.2.1 ∧ x.1.2.2.2.2 < x.1.2.2.1 :=
    (Primrec.nat_lt.comp ha hm).and (Primrec.nat_lt.comp hb hm)
  have hpush : Primrec fun x : X ↦ some (x.1.2.2.1 :: x.2) :=
    Primrec.option_some.comp (Primrec.list_cons.comp hm Primrec.snd)
  have hbin := Primrec.ite ((Primrec.nat_le.comp (Primrec.const 2) hlen).and
    (haz.and ((Primrec.eq.comp hg1 hm).and (Primrec.eq.comp hg0 hm))))
    (Primrec.option_some.comp (Primrec.list_cons.comp hm htl2)) (Primrec.const none)
  have hunary := Primrec.ite ((Primrec.nat_le.comp (Primrec.const 1) hlen).and
    (haz.and (Primrec.eq.comp hg0 (Primrec.succ.comp hm))))
    (Primrec.option_some.comp (Primrec.list_cons.comp hm htl1)) (Primrec.const none)
  have hsome : Primrec fun x : X ↦ arityStackStep (some x.2) x.1.2 :=
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (Primrec.ite haz hpush (Primrec.const none))
      (Primrec.ite ((Primrec.eq.comp ht (Primrec.const 1)).or
          (Primrec.eq.comp ht (Primrec.const 2))) (Primrec.ite hablt hpush (Primrec.const none))
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) hbin
          (Primrec.ite (((Primrec.eq.comp ht (Primrec.const 4)).or
              (Primrec.eq.comp ht (Primrec.const 5))).or
            ((Primrec.eq.comp ht (Primrec.const 6)).or
              (Primrec.eq.comp ht (Primrec.const 7)))) hunary (Primrec.const none))))).of_eq
      fun ⟨⟨_, _, _, _, _⟩, _⟩ ↦ rfl
  have hall : Primrec fun p : Option (List ℕ) × (ℕ × ℕ × ℕ × ℕ) ↦ arityStackStep p.1 p.2 :=
    (Primrec.option_casesOn Primrec.fst (Primrec.const none) (Primrec.to₂ hsome)).of_eq
      fun p ↦ by rcases p with ⟨_ | _, _⟩ <;> rfl
  exact Primrec.to₂ hall

/-- `IsFormulaCode n` is primitive recursive. -/
theorem primrecPred_isFormulaCode (n : ℕ) : PrimrecPred (IsFormulaCode n) :=
  Primrec.eq.comp
    (Primrec.list_foldl Primrec.id (Primrec.const (some []))
      (Primrec.to₂ (primrec₂_arityStackStep.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))))
    (Primrec.const (some [n]))

private def parseFormulaStep :
    Option (List (Σ m : ℕ, CountingFOFormula m)) → (ℕ × ℕ × ℕ × ℕ) →
      Option (List (Σ m : ℕ, CountingFOFormula m))
  | none, _ => none
  | some stk, (t, m, a, b) =>
    if t = 0 then if a = 0 ∧ b = 0 then some (⟨m, .falsum⟩ :: stk) else none
    else if t = 1 then if h : a < m ∧ b < m then some (⟨m, .eq ⟨a, h.1⟩ ⟨b, h.2⟩⟩ :: stk) else none
    else if t = 2 then if h : a < m ∧ b < m then some (⟨m, .adj ⟨a, h.1⟩ ⟨b, h.2⟩⟩ :: stk) else none
    else if t = 3 then
      match stk with
      | ⟨m₂, ψ⟩ :: ⟨m₁, φ⟩ :: rest =>
        if h : a = 0 ∧ b = 0 ∧ m₁ = m ∧ m₂ = m then
          some (⟨m, (h.2.2.1 ▸ φ).imp (h.2.2.2 ▸ ψ)⟩ :: rest)
        else none
      | _ => none
    else if t = 4 then
      match stk with
      | ⟨m₁, φ⟩ :: rest =>
        if h : a = 0 ∧ b = 0 ∧ m₁ = m + 1 then some (⟨m, (h.2.2 ▸ φ).ex⟩ :: rest) else none
      | _ => none
    else if t = 5 then
      match stk with
      | ⟨m₁, φ⟩ :: rest =>
        if h : a = 0 ∧ b = 0 ∧ m₁ = m + 1 then some (⟨m, (h.2.2 ▸ φ).exInf⟩ :: rest) else none
      | _ => none
    else if t = 6 then
      match stk with
      | ⟨m₁, φ⟩ :: rest =>
        if h : a = 0 ∧ b = 0 ∧ m₁ = m + 1 then some (⟨m, (h.2.2 ▸ φ).exEven⟩ :: rest) else none
      | _ => none
    else if t = 7 then
      match stk with
      | ⟨m₁, φ⟩ :: rest =>
        if h : a = 0 ∧ b = 0 ∧ m₁ = m + 1 then some (⟨m, (h.2.2 ▸ φ).exOdd⟩ :: rest) else none
      | _ => none
    else none

private theorem foldl_parseFormulaStep_toPostfix {n : ℕ} (φ : CountingFOFormula n)
    (stk : List (Σ m : ℕ, CountingFOFormula m)) :
    φ.toPostfix.foldl parseFormulaStep (some stk) = some (⟨n, φ⟩ :: stk) := by
  induction φ generalizing stk with
  | falsum => rfl
  | eq i j | adj i j => simp [CountingFOFormula.toPostfix, parseFormulaStep, i.isLt, j.isLt]
  | imp φ ψ ihφ ihψ =>
    simp [CountingFOFormula.toPostfix, List.foldl_append, ihφ, ihψ, parseFormulaStep]
  | ex φ ih | exInf φ ih | exEven φ ih | exOdd φ ih =>
    simp [CountingFOFormula.toPostfix, List.foldl_append, ih, parseFormulaStep]

private theorem parseFormulaStep_one (init : List (Σ m : ℕ, CountingFOFormula m))
    (tok : ℕ × ℕ × ℕ × ℕ) :
    (parseFormulaStep (some init) tok).map (List.map Sigma.fst) =
      arityStackStep (some (init.map Sigma.fst)) tok ∧
    (∀ stk, parseFormulaStep (some init) tok = some stk →
      (stk.reverse.flatMap fun x ↦ x.2.toPostfix) =
        (init.reverse.flatMap fun x ↦ x.2.toPostfix) ++ [tok]) := by
  rcases tok with ⟨t, m, a, b⟩; dsimp only [parseFormulaStep, arityStackStep]
  by_cases h0 : t = 0
  · subst h0
    by_cases hz : a = 0 ∧ b = 0
    · rcases hz with ⟨rfl, rfl⟩; simp [CountingFOFormula.toPostfix]
    · simp [hz]
  · by_cases h12 : t = 1 ∨ t = 2
    · rcases h12 with rfl | rfl <;>
        (by_cases hl : a < m ∧ b < m <;> simp [hl, CountingFOFormula.toPostfix])
    · by_cases h3 : t = 3
      · subst h3; rcases init with _ | ⟨⟨m₂, ψ⟩, _ | ⟨⟨m₁, φ⟩, rest⟩⟩
        · simp
        · simp
        · by_cases hc : a = 0 ∧ b = 0 ∧ m₁ = m ∧ m₂ = m
          · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
            simp [CountingFOFormula.toPostfix, List.append_assoc]
          · have hc' : ¬ ((a = 0 ∧ b = 0) ∧ m₁ = m ∧ m₂ = m) := by tauto
            simp [hc, hc']
      · by_cases h47 : (t = 4 ∨ t = 5) ∨ (t = 6 ∨ t = 7)
        · rcases h47 with (rfl | rfl) | (rfl | rfl) <;>
            (rcases init with _ | ⟨⟨m₁, φ⟩, rest⟩
             · simp
             · by_cases hc : a = 0 ∧ b = 0 ∧ m₁ = m + 1
               · rcases hc with ⟨rfl, rfl, rfl⟩
                 simp [CountingFOFormula.toPostfix, List.append_assoc]
               · have hc' : ¬ ((a = 0 ∧ b = 0) ∧ m₁ = m + 1) := by tauto
                 simp [hc, hc'])
        · have hb : t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 4 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 7 := by tauto
          rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩; simp [b0, b1, b2, b3, b4, b5, b6, b7]

private theorem foldl_parseFormulaStep_none :
    ∀ l : List (ℕ × ℕ × ℕ × ℕ), l.foldl parseFormulaStep none = none
  | [] => rfl | _ :: l => foldl_parseFormulaStep_none l

private theorem foldl_arityStackStep_none :
    ∀ l : List (ℕ × ℕ × ℕ × ℕ), l.foldl arityStackStep none = none
  | [] => rfl | _ :: l => foldl_arityStackStep_none l

private theorem parseFormulaStep_foldl :
    ∀ (toks : List (ℕ × ℕ × ℕ × ℕ)) (init : List (Σ m : ℕ, CountingFOFormula m)),
      (toks.foldl parseFormulaStep (some init)).map (List.map Sigma.fst) =
        toks.foldl arityStackStep (some (init.map Sigma.fst)) ∧
      (∀ stk, toks.foldl parseFormulaStep (some init) = some stk →
        (stk.reverse.flatMap fun x ↦ x.2.toPostfix) =
          (init.reverse.flatMap fun x ↦ x.2.toPostfix) ++ toks)
  | [], init => ⟨rfl, fun stk h ↦ by cases h; simp⟩
  | tok :: toks, init => by
    obtain ⟨h1, h2⟩ := parseFormulaStep_one init tok
    rw [List.foldl_cons, List.foldl_cons, ← h1]
    cases hp : parseFormulaStep (some init) tok with
    | none => simp [foldl_parseFormulaStep_none, foldl_arityStackStep_none]
    | some mid =>
      obtain ⟨ih1, ih2⟩ := parseFormulaStep_foldl toks mid
      exact ⟨ih1, fun stk hfin ↦ by rw [ih2 stk hfin, h2 mid hp, List.append_assoc]; rfl⟩

private def decodeFormulaAux {n : ℕ} :
    (res : Option (List (Σ m : ℕ, CountingFOFormula m))) →
      res.map (List.map Sigma.fst) = some [n] → CountingFOFormula n
  | some [⟨_, φ⟩], hm => (List.head_eq_of_cons_eq (Option.some.inj hm)) ▸ φ
  | none, hm | some [], hm | some (_ :: _ :: _), hm => nomatch hm

/-- Computable bijection between `CountingFOFormula n` and validated postfix token streams. -/
def equivFormulaCode (n : ℕ) :
    CountingFOFormula n ≃ { toks : List (ℕ × ℕ × ℕ × ℕ) // IsFormulaCode n toks } where
  toFun φ := ⟨φ.toPostfix, by
    have h := (parseFormulaStep_foldl φ.toPostfix []).1
    rw [foldl_parseFormulaStep_toPostfix] at h; exact h.symm⟩
  invFun c := decodeFormulaAux (c.1.foldl parseFormulaStep (some [])) (by
    have h := (parseFormulaStep_foldl c.1 []).1; simp only [List.map_nil] at h; exact h.trans c.2)
  left_inv φ := by
    dsimp only; generalize_proofs hm; revert hm
    rw [foldl_parseFormulaStep_toPostfix]; intro _; rfl
  right_inv := by
    rintro ⟨toks, hcode⟩; apply Subtype.ext; dsimp only; generalize_proofs hm; revert hm
    have hinv := (parseFormulaStep_foldl toks []).2
    rcases hp : toks.foldl parseFormulaStep (some []) with _ | ⟨_ | ⟨⟨m, φ⟩, _ | _⟩⟩
    · intro hm; nomatch hm
    · intro hm; nomatch hm
    · intro hm; have hmn : m = n := List.head_eq_of_cons_eq (Option.some.inj hm); subst hmn
      dsimp only [decodeFormulaAux]; simpa using hinv [⟨m, φ⟩] hp
    · intro hm; nomatch hm

@[simp]
theorem equivFormulaCode_val {n : ℕ} (φ : CountingFOFormula n) :
    (equivFormulaCode n φ).1 = φ.toPostfix := (rfl)

/-- `Primcodable` instance on `CountingFOFormula n` (including `CountingFOSentence` at `n = 0`). -/
instance instPrimcodableCountingFOFormula (n : ℕ) : Primcodable (CountingFOFormula n) :=
  @Primcodable.ofEquiv { toks // IsFormulaCode n toks } (CountingFOFormula n)
    (Primcodable.subtype (primrecPred_isFormulaCode n)) (equivFormulaCode n)

end Computability

end SyntaxAndSemantics

section CountingProjections

namespace Computability

variable {α : Type*}

/-- Number of length-`ℓ` unary-tail runs of `M` starting at `q` that land in `M.accept`. -/
def tailCount [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α)) :
    ℕ → Fin M.stateCount → ℕ
  | 0, q => if M.accept q then 1 else 0
  | ℓ + 1, q => ∑ c : α, tailCount M ℓ (M.step q (Fin.snoc (fun _ ↦ none) (some c)))

@[simp, grind =]
theorem tailCount_zero [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (q : Fin M.stateCount) : tailCount M 0 q = if M.accept q then 1 else 0 := (rfl)

@[simp, grind =]
theorem tailCount_succ [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (ℓ : ℕ) (q : Fin M.stateCount) :
    tailCount M (ℓ + 1) q =
      ∑ c : α, tailCount M ℓ (M.step q (Fin.snoc (fun _ ↦ none) (some c))) := (rfl)

private theorem finite_list_length_eq [Finite α] (ℓ : ℕ) :
    {z : List α | z.length = ℓ}.Finite :=
  Set.Finite.of_injOn (Set.mapsTo_univ (fun z : List α ↦ fun t : Fin ℓ ↦ z[t.val]?) _)
    (fun z₁ hz₁ z₂ hz₂ hfn ↦ List.ext_getElem (hz₁.trans hz₂.symm) fun t ht1 ht2 ↦ by
      simpa [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2] using
        congrFun hfn ⟨t, hz₁ ▸ ht1⟩) Set.finite_univ

/-- `tailCount M ℓ q` equals the exact cardinality of length-`ℓ` accepted unary tail words. -/
theorem ncard_tailWords_length_eq_tailCount [Fintype α] {n : ℕ}
    (M : FinDFA (Fin (n + 1) → Option α)) :
    ∀ (ℓ : ℕ) (q : Fin M.stateCount),
      {z : List α | z.length = ℓ ∧
        M.accept (M.evalFrom q (z.map fun c ↦ Fin.snoc (fun _ ↦ none) (some c))) = true}.ncard =
        tailCount M ℓ q
  | 0, q => by
    let f (c : α) : Fin (n + 1) → Option α := Fin.snoc (fun _ ↦ none) (some c)
    by_cases hq : M.accept q = true
    · have hset :
          {z : List α | z.length = 0 ∧ M.accept (M.evalFrom q (z.map f)) = true} = {[]} := by
        ext z; simp only [Set.mem_ofPred, Set.mem_singleton_iff, List.length_eq_zero_iff]
        exact ⟨And.left, fun hz ↦ ⟨hz, by subst hz; exact hq⟩⟩
      rw [hset, Set.ncard_singleton, tailCount_zero, hq]; rfl
    · have hset : {z : List α | z.length = 0 ∧ M.accept (M.evalFrom q (z.map f)) = true} = ∅ := by
        ext z; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and,
          List.length_eq_zero_iff]; rintro rfl; exact hq
      rw [hset, Set.ncard_empty, tailCount_zero]; simp [hq]
  | ℓ + 1, q => by
    let f (c : α) : Fin (n + 1) → Option α := Fin.snoc (fun _ ↦ none) (some c)
    let S (c : α) : Set (List α) := (List.cons c) '' {z : List α | z.length = ℓ ∧
      M.accept (M.evalFrom (M.step q (f c)) (z.map f)) = true}
    have hS_fin : ∀ c : α, (S c).Finite := fun c ↦
      ((finite_list_length_eq ℓ).subset fun _ h ↦ And.left h).image _
    have hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (S c₁) (S c₂) := fun c₁ c₂ hne ↦
      Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
        obtain ⟨z₁, _, rfl⟩ := Set.mem_image _ _ _ |>.mp hw₁
        obtain ⟨z₂, _, heq⟩ := Set.mem_image _ _ _ |>.mp hw₂
        exact hne (List.cons.inj heq).1.symm
    have hunion : {z : List α | z.length = ℓ + 1 ∧
        M.accept (M.evalFrom q (z.map f)) = true} = ⋃ c : α, S c := by
      ext w; simp only [Set.mem_ofPred, Set.mem_iUnion, S, Set.mem_image]
      exact ⟨fun ⟨hw, ha⟩ ↦ match w with
          | [] => by simp at hw | c :: z => ⟨c, z, ⟨Nat.succ.inj hw, ha⟩, rfl⟩,
        fun ⟨c, z, ⟨hz, ha⟩, hw⟩ ↦ hw ▸ ⟨congrArg Nat.succ hz, ha⟩⟩
    rw [hunion, Set.ncard_iUnion_of_finite hS_fin hdisj, finsum_eq_sum_of_fintype, tailCount_succ]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Set.ncard_image_of_injective _ (List.cons_injective (a := c))]
    exact ncard_tailWords_length_eq_tailCount M ℓ _

private theorem infinite_tailWords_of_length_ge {n : ℕ}
    (M : FinDFA (Fin (n + 1) → Option α)) (q : Fin M.stateCount) {z : List α}
    (hlen : M.stateCount ≤ z.length)
    (hacc : M.accept (M.evalFrom q (z.map fun c ↦ Fin.snoc (fun _ ↦ none) (some c))) = true) :
    {w : List α | M.accept
      (M.evalFrom q (w.map fun c ↦ Fin.snoc (fun _ ↦ none) (some c))) = true}.Infinite := by
  let f (c : α) : Fin (n + 1) → Option α := Fin.snoc (fun _ ↦ none) (some c)
  let pref : Fin (M.stateCount + 1) → Fin M.stateCount := fun i ↦ M.evalFrom q ((z.take i).map f)
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref (by simp)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm heq.symm
      (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hij.symm))
  have hjle : j.val ≤ z.length := le_trans (Nat.le_of_lt_succ j.isLt) hlen
  let x := z.take i.val; let y := (z.take j.val).drop i.val; let r := z.drop j.val
  have hxy : x ++ y = z.take j.val := by
    have htake : (z.take j.val).take i.val = z.take i.val := by
      rw [List.take_take, min_eq_left (Nat.le_of_lt hlt)]
    simpa [x, y, htake] using List.take_append_drop i.val (z.take j.val)
  have hxyr : x ++ y ++ r = z := by rw [hxy]; exact List.take_append_drop j.val z
  have hylen : 0 < y.length := by
    simp only [y, List.length_drop, List.length_take, min_eq_left hjle]; omega
  have hloop : M.evalFrom (M.evalFrom q (x.map f)) (y.map f) = M.evalFrom q (x.map f) := by
    rw [← FinDFA.evalFrom_append, ← List.map_append, hxy]; exact heq.symm
  have hiter : ∀ m : ℕ, M.evalFrom (M.evalFrom q (x.map f))
      ((List.replicate m y).flatten.map f) = M.evalFrom q (x.map f) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append, FinDFA.evalFrom_append, hloop]
      exact ih
  let pump (m : ℕ) : List α := x ++ (List.replicate m y).flatten ++ r
  have hpump_mem : ∀ m : ℕ, pump m ∈ {w | M.accept (M.evalFrom q (w.map f)) = true} := fun m ↦ by
    change M.accept (M.evalFrom q ((x ++ (List.replicate m y).flatten ++ r).map f)) = true
    rw [List.map_append, List.map_append, FinDFA.evalFrom_append, FinDFA.evalFrom_append,
      hiter m, ← hloop, ← FinDFA.evalFrom_append, ← FinDFA.evalFrom_append,
      ← List.map_append, ← List.map_append, ← List.append_assoc, hxyr]; exact hacc
  have hpump_inj : Function.Injective pump := fun m₁ m₂ hm ↦ by
    have hlen_eq := congrArg List.length hm
    simp only [pump, List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul] at hlen_eq
    exact Nat.eq_of_mul_eq_mul_right hylen (by omega)
  exact Set.infinite_of_injective_forall_mem hpump_inj hpump_mem

/-- Pumping characterization: the set of accepted unary tail words from `q` is infinite iff
`tailCount M ℓ q > 0` for some `ℓ ∈ [M.stateCount, 2 * M.stateCount)`. -/
theorem infinite_tailWords_iff_exists_Ico [Fintype α] {n : ℕ}
    (M : FinDFA (Fin (n + 1) → Option α)) (q : Fin M.stateCount) :
    {z : List α |
      M.accept (M.evalFrom q (z.map fun c ↦ Fin.snoc (fun _ ↦ none) (some c))) = true}.Infinite ↔
      ∃ ℓ ∈ Finset.Ico M.stateCount (2 * M.stateCount), 0 < tailCount M ℓ q := by
  let f (c : α) : Fin (n + 1) → Option α := Fin.snoc (fun _ ↦ none) (some c)
  constructor
  · intro hinf; classical
    have hshort_fin : {z : List α | z.length < M.stateCount}.Finite :=
      ((Finset.finite_toSet (Finset.range M.stateCount)).biUnion
        fun ℓ _ ↦ finite_list_length_eq ℓ).subset
        fun z hz ↦ Set.mem_biUnion (Finset.mem_range.mpr hz) rfl
    have hex_ge : ∃ m : ℕ, M.stateCount ≤ m ∧
        ∃ z : List α, z.length = m ∧ M.accept (M.evalFrom q (z.map f)) = true :=
      let ⟨z, hz, hnotlt⟩ := hinf.exists_notMem_finite hshort_fin
      ⟨z.length, Nat.le_of_not_lt hnotlt, z, rfl, hz⟩
    let m₀ := Nat.find hex_ge
    obtain ⟨hm₀_ge, z₀, hz₀_len, hz₀_acc⟩ := Nat.find_spec hex_ge
    have hm₀_lt : m₀ < 2 * M.stateCount := by
      by_contra! hge2
      let pref : Fin (M.stateCount + 1) → Fin M.stateCount :=
        fun i ↦ M.evalFrom q ((z₀.take i).map f)
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref (by simp)
      have hne_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
      obtain ⟨i', j', hi'lt, hj'le, heq'⟩ :
          ∃ i' j' : ℕ, i' < j' ∧ j' ≤ M.stateCount ∧
            M.evalFrom q ((z₀.take i').map f) = M.evalFrom q ((z₀.take j').map f) :=
        if h : i.val < j.val then ⟨i.val, j.val, h, Nat.le_of_lt_succ j.isLt, heq⟩
        else ⟨j.val, i.val, Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) hne_val.symm,
          Nat.le_of_lt_succ i.isLt, heq.symm⟩
      let z' := z₀.take i' ++ z₀.drop j'
      have hev : M.evalFrom q (z'.map f) = M.evalFrom q (z₀.map f) := by
        dsimp only [z']
        rw [List.map_append, FinDFA.evalFrom_append, heq', ← FinDFA.evalFrom_append,
          ← List.map_append, List.take_append_drop]
      have hz'_len : M.stateCount ≤ z'.length ∧ z'.length < m₀ := by
        simp only [z', List.length_append, List.length_take, List.length_drop]; omega
      exact Nat.find_min hex_ge hz'_len.2 ⟨hz'_len.1, z', rfl, hev.symm ▸ hz₀_acc⟩
    refine ⟨m₀, Finset.mem_Ico.mpr ⟨hm₀_ge, hm₀_lt⟩, ?_⟩
    rw [← ncard_tailWords_length_eq_tailCount]
    exact (Set.ncard_pos ((finite_list_length_eq m₀).subset fun _ h ↦ And.left h)).mpr
      ⟨z₀, hz₀_len, hz₀_acc⟩
  · rintro ⟨ℓ, hℓ, hpos⟩; rw [← ncard_tailWords_length_eq_tailCount] at hpos
    obtain ⟨z, hz_len, hz_acc⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
    exact infinite_tailWords_of_length_ge M q (hz_len ▸ (Finset.mem_Ico.mp hℓ).1) hz_acc

/-- Whenever the set of accepted unary tail words from `q` is finite, its cardinality equals
`∑ ℓ ∈ Finset.range M.stateCount, tailCount M ℓ q`. -/
theorem ncard_tailWords_eq_sum_tailCount [Fintype α] {n : ℕ}
    (M : FinDFA (Fin (n + 1) → Option α)) (q : Fin M.stateCount)
    (hfin : {z : List α |
      M.accept (M.evalFrom q (z.map fun c ↦ Fin.snoc (fun _ ↦ none) (some c))) = true}.Finite) :
    {z : List α |
      M.accept (M.evalFrom q (z.map fun c ↦ Fin.snoc (fun _ ↦ none) (some c))) = true}.ncard =
      ∑ ℓ ∈ Finset.range M.stateCount, tailCount M ℓ q := by
  let f (c : α) : Fin (n + 1) → Option α := Fin.snoc (fun _ ↦ none) (some c)
  let F (ℓ : ℕ) : Set (List α) :=
    {z : List α | z.length = ℓ ∧ M.accept (M.evalFrom q (z.map f)) = true}
  have hunion : {z : List α | M.accept (M.evalFrom q (z.map f)) = true} =
      ⋃ ℓ ∈ (Finset.range M.stateCount : Set ℕ), F ℓ := by
    ext z; simp only [Set.mem_ofPred, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, F]
    refine ⟨fun hz ↦ ⟨z.length, ?_, rfl, hz⟩, fun ⟨_, _, _, hz⟩ ↦ hz⟩
    by_contra! hge; exact hfin.not_infinite (infinite_tailWords_of_length_ge M q hge hz)
  have hF_fin : ∀ ℓ ∈ (Finset.range M.stateCount : Set ℕ), (F ℓ).Finite := fun ℓ _ ↦
    (finite_list_length_eq ℓ).subset fun _ h ↦ And.left h
  have hdisj : (Finset.range M.stateCount : Set ℕ).PairwiseDisjoint F := fun ℓ₁ _ ℓ₂ _ hne ↦
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne (hz₁.1.symm.trans hz₂.1)
  rw [hunion, Set.Finite.ncard_biUnion (Finset.finite_toSet _) hF_fin hdisj, finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun ℓ _ ↦ ncard_tailWords_length_eq_tailCount M ℓ q

/-- Decidable check whether `q` admits infinitely many accepted unary tail words. -/
def projHasInfTail [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (q : Fin M.stateCount) : Bool :=
  (List.range M.stateCount).any fun d ↦ decide (0 < tailCount M (M.stateCount + d) q)

/-- Definitional unfolding of `Computability.projHasInfTail`. -/
theorem projHasInfTail_def [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (q : Fin M.stateCount) :
    projHasInfTail M q =
      ((List.range M.stateCount).any fun d ↦ decide (0 < tailCount M (M.stateCount + d) q)) := (rfl)

private theorem projHasInfTail_eq_true_iff [Fintype α] {n : ℕ}
    (M : FinDFA (Fin (n + 1) → Option α)) (q : Fin M.stateCount) :
    projHasInfTail M q = true ↔ {z : List α | M.accept
      (M.evalFrom q (z.map fun c ↦ Fin.snoc (fun _ ↦ none) (some c))) = true}.Infinite := by
  rw [projHasInfTail, List.any_eq_true, infinite_tailWords_iff_exists_Ico]
  simp only [List.mem_range, decide_eq_true_eq, Finset.mem_Ico]
  exact ⟨fun ⟨d, hd, hpos⟩ ↦ ⟨M.stateCount + d, ⟨by omega, by omega⟩, hpos⟩,
    fun ⟨ℓ, ⟨hge, hlt⟩, hpos⟩ ↦
      ⟨ℓ - M.stateCount, by omega, by rw [Nat.add_sub_of_le hge]; exact hpos⟩⟩

/-- Effective `FinDFA` recognizing the infinity projection $\exists^\infty w$ of `M`. -/
def projInfDFA [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α)) :
    FinDFA (Fin n → Option α) :=
  let M' := (convWordDFA α (n + 1)).prodInter M
  (convWordDFA α n).prodInter
    (FinDFA.ofEquiv (FinDFA.boolFunEquivFin M'.stateCount)
      (projSubsetStep M') (fun q ↦ q == M'.start)
      (fun S ↦ decide (∃ q : Fin M'.stateCount, S q = true ∧ projHasInfTail M' q = true)))

/-- Definitional unfolding of `Computability.projInfDFA`. -/
theorem projInfDFA_def [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α)) :
    projInfDFA M =
      let M' := (convWordDFA α (n + 1)).prodInter M
      (convWordDFA α n).prodInter
        (FinDFA.ofEquiv (FinDFA.boolFunEquivFin M'.stateCount)
          (projSubsetStep M') (fun q ↦ q == M'.start)
          (fun S ↦ decide (∃ q : Fin M'.stateCount,
            S q = true ∧ projHasInfTail M' q = true))) := (rfl)

private def snocSigmaEquiv {n : ℕ} (u : Fin n → List α) (M : FinDFA (Fin (n + 1) → Option α)) :
    {w : List α // M.evalBool (padTuple (Fin.snoc u w)) = true} ≃
      Σ b : Fin (padTuple u).length → Option α,
        {z : List α //
          ((convWordDFA α (n + 1)).prodInter M).accept
            (((convWordDFA α (n + 1)).prodInter M).evalFrom
              (((convWordDFA α (n + 1)).prodInter M).eval
                (List.ofFn fun t : Fin (padTuple u).length ↦ Fin.snoc (padTuple u)[t.val] (b t)))
              (z.map fun c ↦ Fin.snoc (fun _ ↦ none) (some c))) = true} := by
  let M' := (convWordDFA α (n + 1)).prodInter M
  have hM'valid : ∀ W, M'.evalBool W = true → IsConvWord W := fun W hW ↦ by
    rw [FinDFA.evalBool_prodInter, Bool.and_eq_true, evalBool_convWordDFA] at hW; exact hW.1
  have hM'_snoc : ∀ w : List α,
      M.evalBool (padTuple (Fin.snoc u w)) = true ↔ M'.evalBool (padTuple (Fin.snoc u w)) = true :=
    fun w ↦ by
      rw [FinDFA.evalBool_prodInter, (evalBool_convWordDFA (n + 1) _).mpr (isConvWord_padTuple _),
        Bool.true_and]
  have hconv : ∀ (b : Fin (padTuple u).length → Option α) (z : List α),
      M'.evalBool (convSnocWord u b z) = M'.accept (M'.evalFrom
        (M'.eval (List.ofFn fun t : Fin (padTuple u).length ↦ Fin.snoc (padTuple u)[t.val] (b t)))
        (z.map fun c ↦ Fin.snoc (fun _ ↦ none) (some c))) := fun b z ↦ by
    rw [FinDFA.evalBool_def, convSnocWord_def, FinDFA.eval_append]
  exact (Equiv.subtypeEquivRight hM'_snoc).trans
    ((convSnocEquiv u hM'valid).trans
      ⟨fun bz ↦ ⟨bz.1.1, bz.1.2, hconv bz.1.1 bz.1.2 ▸ bz.2⟩,
       fun s ↦ ⟨(s.1, s.2.1), (hconv s.1 s.2.1).symm ▸ s.2.2⟩,
       fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩)

/-- Exact specification of `projInfDFA`: on any `n`-tuple `u`, `projInfDFA M` accepts
`padTuple u` iff infinitely many `w : List α` satisfy `M.evalBool (padTuple (Fin.snoc u w))`. -/
@[simp, grind =]
theorem evalBool_projInfDFA_padTuple [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (u : Fin n → List α) :
    (projInfDFA M).evalBool (padTuple u) = true ↔
      {w : List α | M.evalBool (padTuple (Fin.snoc u w)) = true}.Infinite := by
  let M' := (convWordDFA α (n + 1)).prodInter M
  have hv : (convWordDFA α n).evalBool (padTuple u) = true :=
    (evalBool_convWordDFA n (padTuple u)).mpr (isConvWord_padTuple u)
  change ((convWordDFA α n).prodInter _).evalBool (padTuple u) = true ↔ _
  rw [FinDFA.evalBool_prodInter, hv, Bool.true_and, FinDFA.evalBool_ofEquiv, decide_eq_true_eq]
  simp only [foldl_projSubsetStep_iff, beq_iff_eq, projHasInfTail_eq_true_iff]
  rw [← Set.infinite_coe_iff]
  change _ ↔ Infinite {w : List α // M.evalBool (padTuple (Fin.snoc u w)) = true}
  rw [(snocSigmaEquiv u M).infinite_iff]
  constructor
  · rintro ⟨q, ⟨_, b, rfl, rfl⟩, hinf⟩
    exact @Infinite.of_injective _ _ (Set.infinite_coe_iff.mpr hinf) (fun z ↦ ⟨b, z⟩)
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  · intro hinf; by_contra! hall
    have hfin := fun b : Fin (padTuple u).length → Option α ↦
      Set.finite_coe_iff.mpr (hall _ ⟨M'.start, b, rfl, rfl⟩)
    exact (@Set.finite_univ _ (@Finite.instSigma _ _ inferInstance hfin)).not_infinite
      (@Set.infinite_univ _ hinf)

/-- Modulo-2 parity powerset transition counting predecessor pairs `(q, b)` mod 2. -/
def projParityStep [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (S : Fin M.stateCount → Bool) (a : Fin n → Option α) (q' : Fin M.stateCount) : Bool :=
  decide (Odd (Finset.univ.filter fun qb : Fin M.stateCount × Option α ↦
    S qb.1 = true ∧ M.step qb.1 (Fin.snoc a qb.2) = q').card)

/-- Definitional unfolding of `Computability.projParityStep`. -/
theorem projParityStep_def [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (S : Fin M.stateCount → Bool) (a : Fin n → Option α) (q' : Fin M.stateCount) :
    projParityStep M S a q' =
      decide (Odd (Finset.univ.filter fun qb : Fin M.stateCount × Option α ↦
        S qb.1 = true ∧ M.step qb.1 (Fin.snoc a qb.2) = q').card) := (rfl)

/-- Sum of short (`< M.stateCount`) unary-tail counts from `q`. -/
def projShortTailSum [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (q : Fin M.stateCount) : ℕ :=
  ∑ ℓ ∈ Finset.range M.stateCount, tailCount M ℓ q

/-- Definitional unfolding of `Computability.projShortTailSum`. -/
theorem projShortTailSum_def [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (q : Fin M.stateCount) :
    projShortTailSum M q = ∑ ℓ ∈ Finset.range M.stateCount, tailCount M ℓ q := (rfl)

private theorem odd_sum_iff_odd_card_filter {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) : Odd (∑ x ∈ s, f x) ↔ Odd (s.filter fun x ↦ Odd (f x)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert, Nat.odd_add, ← Nat.not_odd_iff_even, ih]
    split_ifs with hfa
    · rw [Finset.card_insert_of_notMem (by simp [ha]), Nat.odd_add_one]; simp [hfa]
    · simp [hfa]

private theorem foldl_projParityStep_eq [Fintype α] {n : ℕ}
    (M : FinDFA (Fin (n + 1) → Option α)) (W : List (Fin n → Option α)) :
    ∀ q' : Fin M.stateCount,
      (W.foldl (projParityStep M) (fun q ↦ q == M.start)) q' =
        (@decide
          (Odd (Finset.univ.filter fun b : Fin W.length → Option α ↦
            M.eval (List.ofFn fun t : Fin W.length ↦ Fin.snoc W[t.val] (b t)) = q').card)
          (Classical.propDecidable _)) := by
  classical
  induction W using List.reverseRecOn with
  | nil =>
    intro q'; simp only [List.foldl_nil, List.length_nil, beq_eq_decide]; apply decide_eq_decide.mpr
    by_cases hq : q' = M.start
    · subst hq
      have hf : (Finset.univ.filter fun b : Fin 0 → Option α ↦
          M.eval (List.ofFn fun t : Fin 0 ↦ Fin.snoc ([][t.val]) (b t)) = M.start) =
          Finset.univ := Finset.filter_true_of_mem fun _ _ ↦ rfl
      rw [hf]; simp
    · have hf : (Finset.univ.filter fun b : Fin 0 → Option α ↦
          M.eval (List.ofFn fun t : Fin 0 ↦ Fin.snoc ([][t.val]) (b t)) = q') = ∅ :=
        Finset.filter_false_of_mem fun _ _ ↦ Ne.symm hq
      rw [hf]; simp [hq]
  | append_singleton W a ih =>
    intro q'; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, projParityStep_def]
    apply decide_eq_decide.mpr
    have hlen : (W ++ [a]).length = W.length + 1 := by simp
    let e : (Fin W.length → Option α) × Option α ≃ (Fin (W ++ [a]).length → Option α) :=
      { toFun := fun bb₀ t ↦ @Fin.snoc W.length (fun _ ↦ Option α) bb₀.1 bb₀.2 (Fin.cast hlen t)
        invFun := fun f ↦ (fun t ↦ f (Fin.cast hlen.symm t.castSucc),
          f (Fin.cast hlen.symm (Fin.last W.length)))
        left_inv := fun ⟨b, b₀⟩ ↦ Prod.ext (funext fun t ↦ by simp) (by simp)
        right_inv := fun f ↦ funext fun t ↦ by
          let t' := Fin.cast hlen t
          have ht : t = Fin.cast hlen.symm t' := rfl
          rw [ht]; exact Fin.lastCases (by simp) (fun _ ↦ by simp) t' }
    have heval : ∀ bb₀ : (Fin W.length → Option α) × Option α,
        M.eval (List.ofFn fun t : Fin (W ++ [a]).length ↦
          @Fin.snoc n (fun _ ↦ Option α) ((W ++ [a])[t.val]) (e bb₀ t)) =
          M.step (M.eval (List.ofFn fun t : Fin W.length ↦ Fin.snoc W[t.val] (bb₀.1 t)))
            (Fin.snoc a bb₀.2) := fun ⟨b, b₀⟩ ↦ by
      have hlist : (List.ofFn fun t : Fin (W ++ [a]).length ↦
          @Fin.snoc n (fun _ ↦ Option α) ((W ++ [a])[t.val]) (e (b, b₀) t)) =
          (List.ofFn fun t : Fin W.length ↦ Fin.snoc W[t.val] (b t)) ++ [Fin.snoc a b₀] := by
        refine List.ext_getElem (by simp) fun t ht1 _ ↦ ?_
        have ht1' : t < (W ++ [a]).length := by simpa using ht1
        simp only [List.getElem_ofFn]
        by_cases hlt : t < W.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left (by simpa using hlt),
            List.getElem_ofFn]
          have hcast : Fin.cast hlen ⟨t, ht1'⟩ = (⟨t, hlt⟩ : Fin W.length).castSucc := rfl
          simp only [e, Equiv.coe_fn_mk, hcast, Fin.snoc_castSucc]
        · have heq_t : t = W.length := by rw [hlen] at ht1'; omega
          subst heq_t
          rw [List.getElem_append_right (le_refl _), List.getElem_append_right (by simp)]
          have hcast : Fin.cast hlen ⟨W.length, ht1'⟩ = Fin.last W.length := rfl
          simp [e, hcast]
      rw [hlist, FinDFA.eval_append]; rfl
    have hcard_eq : (Finset.univ.filter fun f : Fin (W ++ [a]).length → Option α ↦
        M.eval (List.ofFn fun t ↦ Fin.snoc (W ++ [a])[t.val] (f t)) = q').card =
        (Finset.univ.filter fun bb₀ : (Fin W.length → Option α) × Option α ↦
          M.step (M.eval (List.ofFn fun t ↦ Fin.snoc W[t.val] (bb₀.1 t)))
            (Fin.snoc a bb₀.2) = q').card := by
      symm; refine Finset.card_bij (fun bb₀ _ ↦ e bb₀)
        (fun bb₀ h ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (heval bb₀).trans (Finset.mem_filter.mp h).2⟩)
        (fun _ _ _ _ h ↦ e.injective h) fun f hf ↦ ⟨e.symm f, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            rw [← heval (e.symm f), e.apply_symm_apply]; exact (Finset.mem_filter.mp hf).2⟩,
          e.apply_symm_apply f⟩
    rw [hcard_eq]
    let g (bb₀ : (Fin W.length → Option α) × Option α) : Fin M.stateCount × Option α :=
      (M.eval (List.ofFn fun t ↦ Fin.snoc W[t.val] (bb₀.1 t)), bb₀.2)
    have hpart : (Finset.univ.filter fun bb₀ : (Fin W.length → Option α) × Option α ↦
        M.step (g bb₀).1 (Fin.snoc a (g bb₀).2) = q').card =
        ∑ qb ∈ Finset.univ.filter (fun qb : Fin M.stateCount × Option α ↦
          M.step qb.1 (Fin.snoc a qb.2) = q'),
          (Finset.univ.filter fun b : Fin W.length → Option α ↦
            M.eval (List.ofFn fun t ↦ Fin.snoc W[t.val] (b t)) = qb.1).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (t := Finset.univ.filter fun qb : Fin M.stateCount × Option α ↦
          M.step qb.1 (Fin.snoc a qb.2) = q') (f := g)
        fun bb₀ h ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at h ⊢; exact ⟨Finset.mem_univ _, h.2⟩]
      refine Finset.sum_congr rfl fun ⟨q, b₀⟩ hqb ↦ ?_
      rw [Finset.mem_filter] at hqb
      refine Finset.card_bij (fun bb₀ _ ↦ bb₀.1)
        (fun bb₀ h ↦ by
          rw [Finset.mem_filter, Finset.mem_filter] at h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj h.2).1⟩)
        (fun x₁ hx₁ x₂ hx₂ hfst ↦ by
          rw [Finset.mem_filter] at hx₁ hx₂
          exact Prod.ext hfst ((Prod.mk.inj hx₁.2).2.trans (Prod.mk.inj hx₂.2).2.symm))
        fun b hb ↦ ⟨(b, b₀), by
          rw [Finset.mem_filter] at hb ⊢
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [g]; rw [hb.2]; exact hqb.2⟩,
            Prod.ext hb.2 rfl⟩, rfl⟩
    change _ ↔ Odd (Finset.univ.filter fun bb₀ : (Fin W.length → Option α) × Option α ↦
      M.step (g bb₀).1 (Fin.snoc a (g bb₀).2) = q').card
    rw [hpart, odd_sum_iff_odd_card_filter, Finset.filter_filter]
    exact iff_of_eq (congrArg Odd (congrArg Finset.card (Finset.ext fun qb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ih qb.1, decide_eq_true_eq,
        and_comm])))

/-- Effective `FinDFA` recognizing the finite odd-cardinality projection
$\exists^{\mathrm{odd}} w$ of `M`. -/
def projOddDFA [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α)) :
    FinDFA (Fin n → Option α) :=
  let M' := (convWordDFA α (n + 1)).prodInter M
  interRelDFA (complRelDFA (projInfDFA M))
    (FinDFA.ofEquiv (FinDFA.boolFunEquivFin M'.stateCount)
      (projParityStep M') (fun q ↦ q == M'.start)
      (fun S ↦ decide (Odd (Finset.univ.filter fun q : Fin M'.stateCount ↦
        S q = true ∧ Odd (projShortTailSum M' q)).card)))

/-- Definitional unfolding of `Computability.projOddDFA`. -/
theorem projOddDFA_def [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α)) :
    projOddDFA M =
      let M' := (convWordDFA α (n + 1)).prodInter M
      interRelDFA (complRelDFA (projInfDFA M))
        (FinDFA.ofEquiv (FinDFA.boolFunEquivFin M'.stateCount)
          (projParityStep M') (fun q ↦ q == M'.start)
          (fun S ↦ decide (Odd (Finset.univ.filter fun q : Fin M'.stateCount ↦
            S q = true ∧ Odd (projShortTailSum M' q)).card))) := (rfl)

/-- Effective `FinDFA` recognizing the finite even-cardinality projection
$\exists^{\mathrm{even}} w$ of `M`. -/
def projEvenDFA [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α)) :
    FinDFA (Fin n → Option α) :=
  interRelDFA (complRelDFA (projInfDFA M)) (complRelDFA (projOddDFA M))

/-- Definitional unfolding of `Computability.projEvenDFA`. -/
theorem projEvenDFA_def [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α)) :
    projEvenDFA M = interRelDFA (complRelDFA (projInfDFA M)) (complRelDFA (projOddDFA M)) := (rfl)

/-- Exact specification of `projOddDFA` on `padTuple u`. -/
@[simp, grind =]
theorem evalBool_projOddDFA_padTuple [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (u : Fin n → List α) :
    (projOddDFA M).evalBool (padTuple u) = true ↔
      {w : List α | M.evalBool (padTuple (Fin.snoc u w)) = true}.Finite ∧
        Odd {w : List α | M.evalBool (padTuple (Fin.snoc u w)) = true}.ncard := by
  classical
  let M' := (convWordDFA α (n + 1)).prodInter M
  rw [projOddDFA_def, evalBool_interRelDFA_padTuple, evalBool_complRelDFA_padTuple,
    Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, evalBool_projInfDFA_padTuple,
    Set.not_infinite, FinDFA.evalBool_ofEquiv, decide_eq_true_eq]
  refine and_congr_right fun hfin ↦ ?_
  let prefEv (b : Fin (padTuple u).length → Option α) : Fin M'.stateCount :=
    M'.eval (List.ofFn fun t : Fin (padTuple u).length ↦ Fin.snoc (padTuple u)[t.val] (b t))
  have hpar_eq : ∀ q : Fin M'.stateCount,
      ((padTuple u).foldl (projParityStep M') (fun q ↦ q == M'.start)) q =
        decide (Odd (Finset.univ.filter fun b : Fin (padTuple u).length → Option α ↦
          prefEv b = q).card) := fun q ↦ by
    simpa [prefEv] using foldl_projParityStep_eq M' (padTuple u) q
  let T (q : Fin M'.stateCount) : Set (List α) :=
    {z : List α | M'.accept (M'.evalFrom q (z.map fun c ↦ Fin.snoc (fun _ ↦ none) (some c))) = true}
  have hT_fin : ∀ b : Fin (padTuple u).length → Option α, (T (prefEv b)).Finite := fun b ↦
    have hsig : Finite
        (Σ b' : Fin (padTuple u).length → Option α, {z : List α // z ∈ T (prefEv b')}) :=
      @Finite.of_equiv _ _ (Set.finite_coe_iff.mpr hfin) (snocSigmaEquiv u M)
    Set.finite_coe_iff.mp (@Finite.of_injective _ _ hsig
      (fun z : {z : List α // z ∈ T (prefEv b)} ↦
        (⟨b, z⟩ : Σ b' : Fin (padTuple u).length → Option α, {z : List α // z ∈ T (prefEv b')}))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
  have hncard : {w : List α | M.evalBool (padTuple (Fin.snoc u w)) = true}.ncard =
      ∑ q : Fin M'.stateCount,
        (Finset.univ.filter fun b : Fin (padTuple u).length → Option α ↦ prefEv b = q).card *
          projShortTailSum M' q := by
    let U : Set ((Fin (padTuple u).length → Option α) × List α) := {bz | bz.2 ∈ T (prefEv bz.1)}
    rw [Set.ncard_congr' ((snocSigmaEquiv u M).trans
      ⟨fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩, fun bz ↦ ⟨bz.1.1, bz.1.2, bz.2⟩,
       fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩ : _ ≃ U)]
    have hUunion : U = ⋃ b : Fin (padTuple u).length → Option α, (Prod.mk b) '' T (prefEv b) := by
      ext ⟨b, z⟩; simp [U]
    have hdisj : Pairwise fun b₁ b₂ : Fin (padTuple u).length → Option α ↦
        Disjoint ((Prod.mk b₁) '' T (prefEv b₁)) ((Prod.mk b₂) '' T (prefEv b₂)) :=
      fun b₁ b₂ hne ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ by
        obtain ⟨_, _, h₁⟩ := Set.mem_image _ _ _ |>.mp hw₁
        obtain ⟨_, _, h₂⟩ := Set.mem_image _ _ _ |>.mp hw₂
        exact hne (Prod.mk.inj (h₁.trans h₂.symm)).1
    rw [hUunion, Set.ncard_iUnion_of_finite (fun b ↦ (hT_fin b).image _) hdisj,
      finsum_eq_sum_of_fintype]
    have hsum_b : (∑ b : Fin (padTuple u).length → Option α, ((Prod.mk b) '' T (prefEv b)).ncard) =
        ∑ b : Fin (padTuple u).length → Option α, projShortTailSum M' (prefEv b) :=
      Finset.sum_congr rfl fun b _ ↦ by
        rw [Set.ncard_image_of_injective _ (Prod.mk_right_injective b),
          ncard_tailWords_eq_sum_tailCount M' (prefEv b) (hT_fin b), projShortTailSum_def]
    rw [hsum_b, ← Finset.sum_fiberwise_of_maps_to (g := prefEv) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_congr rfl (g := fun _ ↦ projShortTailSum M' q)
      fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2], Finset.sum_const, smul_eq_mul]
  rw [hncard, odd_sum_iff_odd_card_filter]
  change Odd (Finset.univ.filter fun q : Fin M'.stateCount ↦
    ((padTuple u).foldl (projParityStep M') (fun q ↦ q == M'.start)) q = true ∧
      Odd (projShortTailSum M' q)).card ↔ _
  exact iff_of_eq (congrArg Odd (congrArg Finset.card (Finset.ext fun q ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpar_eq q, decide_eq_true_eq,
      Nat.odd_mul])))

/-- Exact specification of `projEvenDFA` on `padTuple u`. -/
@[simp, grind =]
theorem evalBool_projEvenDFA_padTuple [Fintype α] {n : ℕ} (M : FinDFA (Fin (n + 1) → Option α))
    (u : Fin n → List α) :
    (projEvenDFA M).evalBool (padTuple u) = true ↔
      {w : List α | M.evalBool (padTuple (Fin.snoc u w)) = true}.Finite ∧
        Even {w : List α | M.evalBool (padTuple (Fin.snoc u w)) = true}.ncard := by
  rw [projEvenDFA_def, evalBool_interRelDFA_padTuple, evalBool_complRelDFA_padTuple,
    evalBool_complRelDFA_padTuple, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    ← Bool.not_eq_true, ← Bool.not_eq_true, evalBool_projInfDFA_padTuple,
    evalBool_projOddDFA_padTuple, Set.not_infinite, not_and, Nat.not_odd_iff_even]
  exact ⟨fun ⟨hf, h⟩ ↦ ⟨hf, h hf⟩, fun ⟨hf, he⟩ ↦ ⟨hf, fun _ ↦ he⟩⟩

end Computability

end CountingProjections

section KuskeLohrey

namespace Computability

/-- Compiles a `CountingFOFormula n` over an `AutomaticPresentationCode k` into an effective
`FinDFA` over synchronous `n`-tuple convolutions, restricting every quantified coordinate to
`canonicalDomainDFA P` so witnesses biject with graph vertices. -/
def compileFormula {k : ℕ} (P : AutomaticPresentationCode k) :
    {n : ℕ} → CountingFOFormula n → FinDFA (Fin n → Option (Fin k))
  | _, .falsum => ⟨1, fun q _ ↦ q, 0, fun _ ↦ false⟩
  | _, .eq i j => reindexCoords ![i, j] (P.eqDFA.comap fun f ↦ (f 0, f 1))
  | _, .adj i j => reindexCoords ![i, j] (P.adjDFA.comap fun f ↦ (f 0, f 1))
  | _, .imp φ ψ =>
    (compileFormula P φ).prod (compileFormula P ψ)
      fun q₁ q₂ ↦ !(compileFormula P φ).accept q₁ || (compileFormula P ψ).accept q₂
  | n, .ex φ =>
    projLastDFA (((canonicalDomainDFA P).liftOption.comap fun a ↦ a (Fin.last n)).prodInter
      (compileFormula P φ))
  | n, .exInf φ =>
    projInfDFA (((canonicalDomainDFA P).liftOption.comap fun a ↦ a (Fin.last n)).prodInter
      (compileFormula P φ))
  | n, .exEven φ =>
    projEvenDFA (((canonicalDomainDFA P).liftOption.comap fun a ↦ a (Fin.last n)).prodInter
      (compileFormula P φ))
  | n, .exOdd φ =>
    projOddDFA (((canonicalDomainDFA P).liftOption.comap fun a ↦ a (Fin.last n)).prodInter
      (compileFormula P φ))

private noncomputable def compileFiberEquiv {V : Type u} {G : SimpleGraph V} {k n : ℕ}
    {P : AutomaticPresentationCode k}
    {h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V}
    (hP : IsAutomaticPresentation G P h) (φ : CountingFOFormula (n + 1))
    (u : Fin n → {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true})
    (ih : ∀ u' : Fin (n + 1) → {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true},
      (compileFormula P φ).evalBool (padTuple fun i ↦ (u' i).1) = true ↔
        φ.Realize G (canonicalEquiv hP ∘ u')) :
    ({w : List (Fin k) |
      (((canonicalDomainDFA P).liftOption.comap fun a ↦ a (Fin.last n)).prodInter
        (compileFormula P φ)).evalBool (padTuple (Fin.snoc (fun i ↦ (u i).1) w)) = true} : Set _) ≃
      ({x : V | φ.Realize G (Fin.snoc (canonicalEquiv hP ∘ u) x)} : Set V) := by
  let C := {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true}
  have hiff : ∀ w : List (Fin k),
      (((canonicalDomainDFA P).liftOption.comap fun a ↦ a (Fin.last n)).prodInter
        (compileFormula P φ)).evalBool (padTuple (Fin.snoc (fun i ↦ (u i).1) w)) = true ↔
      ∃ hw : (canonicalDomainDFA P).evalBool w = true,
        φ.Realize G (Fin.snoc (canonicalEquiv hP ∘ u) (canonicalEquiv hP ⟨w, hw⟩)) := fun w ↦ by
    rw [FinDFA.evalBool_prodInter, Bool.and_eq_true, FinDFA.evalBool_comap,
      FinDFA.evalBool_liftOption, List.filterMap_map]
    change (canonicalDomainDFA P).evalBool
        ((padTuple (Fin.snoc (fun i ↦ (u i).1) w)).filterMap fun a ↦ a (Fin.last n)) = true ∧ _ ↔ _
    rw [filterMap_padTuple, Fin.snoc_last]
    have hbody : ∀ hw : (canonicalDomainDFA P).evalBool w = true,
        (compileFormula P φ).evalBool (padTuple (Fin.snoc (fun i ↦ (u i).1) w)) = true ↔
          φ.Realize G (Fin.snoc (canonicalEquiv hP ∘ u) (canonicalEquiv hP ⟨w, hw⟩)) := fun hw ↦ by
      let w' : C := ⟨w, hw⟩
      have hsnoc : Fin.snoc (fun i ↦ (u i).1) w =
          fun i ↦ (@Fin.snoc n (fun _ ↦ C) u w' i).1 :=
        funext fun i ↦ Fin.lastCases (by simp [w']) (fun _ ↦ by simp) i
      have henv : canonicalEquiv hP ∘ @Fin.snoc n (fun _ ↦ C) u w' =
          Fin.snoc (canonicalEquiv hP ∘ u) (canonicalEquiv hP w') :=
        funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
      rw [hsnoc, ih, henv]
    exact ⟨fun ⟨hw, hc⟩ ↦ ⟨hw, (hbody hw).mp hc⟩, fun ⟨hw, hr⟩ ↦ ⟨hw, (hbody hw).mpr hr⟩⟩
  exact (Equiv.subtypeEquivRight hiff).trans
    { toFun := fun w ↦ ⟨canonicalEquiv hP ⟨w.1, w.2.1⟩, w.2.2⟩
      invFun := fun x ↦
        let w := (canonicalEquiv hP).symm x.1
        ⟨w.1, w.2, by
          have hw : canonicalEquiv hP ⟨w.1, w.2⟩ = x.1 := (canonicalEquiv hP).apply_symm_apply x.1
          rw [hw]; exact x.2⟩
      left_inv := fun ⟨w, hw, _⟩ ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val ((canonicalEquiv hP).symm_apply_apply ⟨w, hw⟩)
      right_inv := fun ⟨x, _⟩ ↦ by
        apply Subtype.ext; dsimp only; exact (canonicalEquiv hP).apply_symm_apply x }

/-- Correctness of `compileFormula`: for any automatic presentation `(P, h)` of `G` and any tuple
`u` of canonical word representatives, `compileFormula P φ` accepts `padTuple u` iff `G` realizes
`φ` under `canonicalEquiv hP ∘ u`. -/
theorem evalBool_compileFormula_padTuple {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {P : AutomaticPresentationCode k}
    {h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V}
    (hP : IsAutomaticPresentation G P h) {n : ℕ} (φ : CountingFOFormula n)
    (u : Fin n → {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true}) :
    (compileFormula P φ).evalBool (padTuple fun i ↦ (u i).1) = true ↔
      φ.Realize G (canonicalEquiv hP ∘ u) := by
  induction φ with
  | falsum => simp [compileFormula, FinDFA.evalBool_def]
  | @eq m i j =>
    have hcomp : ((fun r : Fin m ↦ (u r).1) ∘ ![i, j]) = ![(u i).1, (u j).1] :=
      funext fun r ↦ Fin.cases rfl (fun s ↦ Fin.cases rfl (fun t ↦ nomatch t) s) r
    simp only [compileFormula, evalBool_reindexCoords_padTuple, FinDFA.evalBool_comap, hcomp,
      ← padPair_eq_map_padTuple, eqDFA_evalBool_padPair_canonical_iff hP,
      CountingFOFormula.realize_eq, Function.comp_apply, (canonicalEquiv hP).injective.eq_iff]
  | @adj m i j =>
    have hcomp : ((fun r : Fin m ↦ (u r).1) ∘ ![i, j]) = ![(u i).1, (u j).1] :=
      funext fun r ↦ Fin.cases rfl (fun s ↦ Fin.cases rfl (fun t ↦ nomatch t) s) r
    simp only [compileFormula, evalBool_reindexCoords_padTuple, FinDFA.evalBool_comap, hcomp,
      ← padPair_eq_map_padTuple, ← adj_canonicalEquiv_iff hP, CountingFOFormula.realize_adj,
      Function.comp_apply]
  | imp φ ψ ihφ ihψ =>
    simp only [compileFormula, FinDFA.evalBool_prod, ← FinDFA.evalBool_def,
      CountingFOFormula.realize_imp, ← ihφ u, ← ihψ u]
    cases (compileFormula P φ).evalBool (padTuple fun i ↦ (u i).1) <;>
      cases (compileFormula P ψ).evalBool (padTuple fun i ↦ (u i).1) <;> simp
  | ex φ ih =>
    simp only [compileFormula, evalBool_projLastDFA_padTuple, CountingFOFormula.realize_ex]
    exact ((nonempty_subtype).symm.trans (compileFiberEquiv hP φ u ih).nonempty_congr).trans
      nonempty_subtype
  | exInf φ ih =>
    simp only [compileFormula, evalBool_projInfDFA_padTuple, CountingFOFormula.realize_exInf,
      ← Set.infinite_coe_iff]
    exact (compileFiberEquiv hP φ u ih).infinite_iff
  | exEven φ ih =>
    let e := compileFiberEquiv hP φ u ih
    simp only [compileFormula, evalBool_projEvenDFA_padTuple, CountingFOFormula.realize_exEven,
      ← Set.finite_coe_iff]
    rw [Set.ncard_congr' e]; exact and_congr_left' e.finite_iff
  | exOdd φ ih =>
    let e := compileFiberEquiv hP φ u ih
    simp only [compileFormula, evalBool_projOddDFA_padTuple, CountingFOFormula.realize_exOdd,
      ← Set.finite_coe_iff]
    rw [Set.ncard_congr' e]; exact and_congr_left' e.finite_iff

/-- Effective decision procedure for closed $\mathrm{FO}(\exists^{\mathrm{even}},
\exists^{\mathrm{odd}}, \exists^\infty)$ sentences on an `AutomaticPresentationCode`. -/
def decideCountingFOSentence {k : ℕ} (P : AutomaticPresentationCode k)
    (σ : CountingFOSentence) : Bool :=
  (compileFormula P σ).evalBool []

/-- Definitional unfolding of `Computability.decideCountingFOSentence`. -/
theorem decideCountingFOSentence_def {k : ℕ} (P : AutomaticPresentationCode k)
    (σ : CountingFOSentence) :
    decideCountingFOSentence P σ = (compileFormula P σ).evalBool [] := (rfl)

/-- Kuske–Lohrey soundness and completeness: for any automatic presentation `(P, h)` of `G`,
`decideCountingFOSentence P σ = true` iff `G` satisfies `σ`. -/
theorem decideCountingFOSentence_eq_true_iff {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {P : AutomaticPresentationCode k}
    {h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V}
    (hP : IsAutomaticPresentation G P h) (σ : CountingFOSentence) :
    decideCountingFOSentence P σ = true ↔ CountingFOSentence.Realize G σ := by
  let u₀ : Fin 0 → {w : List (Fin k) // (canonicalDomainDFA P).evalBool w = true} := Fin.elim0
  have hu : ([] : List (Fin 0 → Option (Fin k))) = padTuple (fun i : Fin 0 ↦ (u₀ i).1) :=
    (padTuple_zero _).symm
  have henv : (canonicalEquiv hP ∘ u₀ : Fin 0 → V) = Fin.elim0 := funext fun i ↦ i.elim0
  rw [decideCountingFOSentence_def, hu, evalBool_compileFormula_padTuple hP σ u₀, henv,
    CountingFOSentence.realize_def]

end Computability

end KuskeLohrey

section UniformComputability

namespace Computability

open RawDFATable

private theorem getD_rawTailCountVec {k n : ℕ}
    {M' : FinDFA (Fin (n + 1) → Option (Fin k))} {T' : RawTable}
    (hT' : TableMatches (tupleOptionEquiv k (n + 1)) M' T') :
    ∀ (ℓ : ℕ) (q : Fin M'.stateCount), (rawTailCountVec k T' ℓ).getD q.val 0 = tailCount M' ℓ q
  | 0, q => by
    have hlen : q.val < T'.2.2.2.length := hT'.2.2.2.2.1.symm ▸ q.isLt
    have hacc := hT'.2.2.2.2.2 q
    simp only [rawTailCountVec, Function.iterate_zero, id_eq, List.getD_eq_getElem?_getD,
      List.getElem?_map, tailCount_zero, rawAcc, List.getElem?_eq_getElem hlen,
      Option.getD_some] at hacc ⊢
    rw [hacc, Option.map_some, Option.getD_some]
  | ℓ + 1, q => by
    rw [rawTailCountVec, Function.iterate_succ_apply', rawTailCountStep,
      getD_map_range _ _ _ (hT'.1.symm ▸ q.isLt), sum_map_range_eq_fin_sum, tailCount_succ]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← tupleOptionEquiv_snoc_none_some k n c, hT'.step_eq q (Fin.snoc (fun _ ↦ none) (some c))]
    exact getD_rawTailCountVec hT' ℓ _

private theorem getD_rawHasInfTail {k n : ℕ}
    {M' : FinDFA (Fin (n + 1) → Option (Fin k))} {T' : RawTable}
    (hT' : TableMatches (tupleOptionEquiv k (n + 1)) M' T') (q : Fin M'.stateCount) :
    (rawHasInfTail k T').getD q.val false = projHasInfTail M' q := by
  rw [rawHasInfTail, getD_map_range _ _ _ (hT'.1.symm ▸ q.isLt), projHasInfTail_def, hT'.1]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact exists_congr fun d ↦ and_congr_right fun _ ↦ by rw [getD_rawTailCountVec hT']

private theorem getD_rawShortTailSumOdd {k n : ℕ}
    {M' : FinDFA (Fin (n + 1) → Option (Fin k))} {T' : RawTable}
    (hT' : TableMatches (tupleOptionEquiv k (n + 1)) M' T') (q : Fin M'.stateCount) :
    (rawShortTailSumOdd k T').getD q.val false = decide (Odd (projShortTailSum M' q)) := by
  rw [rawShortTailSumOdd, getD_map_range _ _ _ (hT'.1.symm ▸ q.isLt), hT'.1,
    sum_map_range_eq_finset_sum, projShortTailSum_def,
    Finset.sum_congr rfl fun ℓ _ ↦ getD_rawTailCountVec hT' ℓ q]
  exact decide_eq_decide.mpr Nat.odd_iff.symm

private theorem tableMatches_rawProjInfDFA {k n : ℕ}
    {M : FinDFA (Fin (n + 1) → Option (Fin k))} {T : RawTable}
    (hT : TableMatches (tupleOptionEquiv k (n + 1)) M T) :
    TableMatches (tupleOptionEquiv k n) (projInfDFA M) (rawProjInfDFA k n T) := by
  rw [projInfDFA_def]
  exact tableMatches_rawSubsetProj
    (tableMatches_rawProd (· && ·) (tableMatches_rawConvWordDFA k (n + 1)) hT) _ _
    (getD_rawHasInfTail (tableMatches_rawProd (· && ·) (tableMatches_rawConvWordDFA k (n + 1)) hT))

private theorem tableMatches_rawParityDFA {k n : ℕ}
    {M' : FinDFA (Fin (n + 1) → Option (Fin k))} {T' : RawTable}
    (hT' : TableMatches (tupleOptionEquiv k (n + 1)) M' T') (oddPred : List Bool)
    (hpred : ∀ q : Fin M'.stateCount,
      oddPred.getD q.val false = decide (Odd (projShortTailSum M' q))) :
    TableMatches (tupleOptionEquiv k n)
      (FinDFA.ofEquiv (FinDFA.boolFunEquivFin M'.stateCount)
        (projParityStep M') (fun q ↦ q == M'.start)
        (fun S ↦ decide (Odd (Finset.univ.filter fun q : Fin M'.stateCount ↦
          S q = true ∧ Odd (projShortTailSum M' q)).card)))
      (rawParityDFA k n T' oddPred) := by
  rw [FinDFA.ofEquiv_def]; have hN := hT'.1
  refine ⟨by simp [rawParityDFA, hN], by simp [rawParityDFA, hN], fun mask ↦ ?_, ?_,
    by simp [rawParityDFA, hN], fun mask ↦ ?_⟩
  · have hmask : mask.val < 2 ^ T'.1 := hN.symm ▸ mask.isLt
    refine ⟨by dsimp only [rawParityDFA]; rw [getD_map_range _ _ _ hmask]; simp, fun a ↦ ?_⟩
    dsimp only [rawParityDFA, rawStep]
    rw [getD_map_range _ _ _ hmask, getD_map_range _ _ _ a.isLt, hN]
    refine packBits_map_range M'.stateCount _ _ fun q' ↦ ?_
    rw [rawParityBit, hN, projParityStep_def, sum_map_range_eq_fin_sum]
    have hinner : ∀ q : Fin M'.stateCount,
        ((List.range (k + 1)).map fun b ↦
          if mask.val.testBit q.val && decide (rawStep T' q.val (a.val * (k + 1) + b) = q'.val)
          then 1 else 0).sum =
        ∑ b : Option (Fin k),
          if (FinDFA.boolFunEquivFin M'.stateCount).symm mask q = true ∧
              M'.step q (Fin.snoc ((tupleOptionEquiv k n).symm a) b) = q'
          then 1 else 0 := fun q ↦ by
      rw [sum_map_range_eq_fin_sum]
      refine Fintype.sum_equiv (optionFinSuccEquiv k).symm _ _ fun b ↦ ?_
      have hsnoc : a.val * (k + 1) + b.val = (tupleOptionEquiv k (n + 1)
          (Fin.snoc ((tupleOptionEquiv k n).symm a) ((optionFinSuccEquiv k).symm b))).val := by
        rw [tupleOptionEquiv_snoc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hsnoc, hT'.step_eq, FinDFA.boolFunEquivFin_symm_apply]
      simp only [Fin.val_inj]
      by_cases h1 : mask.val.testBit q.val = true <;>
        by_cases h2 : M'.step q (Fin.snoc ((tupleOptionEquiv k n).symm a)
          ((optionFinSuccEquiv k).symm b)) = q' <;>
        simp [h1, h2]
    simp_rw [hinner]; rw [← Fintype.sum_prod_type', ← Finset.card_filter]
    exact decide_eq_decide.mpr Nat.odd_iff.symm
  · dsimp only [rawParityDFA]; rw [hN, hT'.2.2.2.1]
    exact packBits_map_range M'.stateCount _ _ fun q ↦ by simp [beq_eq_decide, Fin.ext_iff]
  · have hmask : mask.val < 2 ^ T'.1 := hN.symm ▸ mask.isLt
    dsimp only [rawParityDFA, rawAcc]
    rw [getD_map_range _ _ _ hmask, hN, sum_map_range_eq_fin_sum, decide_eq_decide,
      ← Nat.odd_iff, Finset.card_filter]
    refine iff_of_eq (congrArg Odd (Finset.sum_congr rfl fun q _ ↦ ?_))
    rw [hpred q, FinDFA.boolFunEquivFin_symm_apply]
    by_cases h1 : mask.val.testBit q.val = true <;>
      by_cases h2 : Odd (projShortTailSum M' q) <;> simp [h1, h2]

private theorem tableMatches_rawProjOddDFA {k n : ℕ}
    {M : FinDFA (Fin (n + 1) → Option (Fin k))} {T : RawTable}
    (hT : TableMatches (tupleOptionEquiv k (n + 1)) M T) :
    TableMatches (tupleOptionEquiv k n) (projOddDFA M) (rawProjOddDFA k n T) := by
  rw [projOddDFA_def]
  have hT' := tableMatches_rawProd (· && ·) (tableMatches_rawConvWordDFA k (n + 1)) hT
  exact tableMatches_rawInterRelDFA (tableMatches_rawComplRelDFA (tableMatches_rawProjInfDFA hT))
    (tableMatches_rawParityDFA hT' _ (getD_rawShortTailSumOdd hT'))

private theorem tableMatches_rawProjEvenDFA {k n : ℕ}
    {M : FinDFA (Fin (n + 1) → Option (Fin k))} {T : RawTable}
    (hT : TableMatches (tupleOptionEquiv k (n + 1)) M T) :
    TableMatches (tupleOptionEquiv k n) (projEvenDFA M) (rawProjEvenDFA k n T) := by
  rw [projEvenDFA_def]
  exact tableMatches_rawInterRelDFA (tableMatches_rawComplRelDFA (tableMatches_rawProjInfDFA hT))
    (tableMatches_rawComplRelDFA (tableMatches_rawProjOddDFA hT))

private theorem foldl_rawCompileStep_toPostfix {k : ℕ} (P : AutomaticPresentationCode k)
    {Tcan Teq Tadj : RawTable}
    (hc : TableMatches (Equiv.refl (Fin k)) (canonicalDomainDFA P) Tcan)
    (he : TableMatches (pairOptionFinEquiv k) P.eqDFA Teq)
    (ha : TableMatches (pairOptionFinEquiv k) P.adjDFA Tadj) :
    ∀ {n : ℕ} (φ : CountingFOFormula n) (stk : List RawTable),
      ∃ T : RawTable, φ.toPostfix.foldl (rawCompileStep k Tcan Teq Tadj) stk = T :: stk ∧
        TableMatches (tupleOptionEquiv k n) (compileFormula P φ) T
  | n, .falsum, _ => ⟨rawFalsum ((k + 1) ^ n), rfl, tableMatches_rawFalsum k n⟩
  | n, .eq i j, _ => ⟨rawReindexPair k n i.val j.val Teq, rfl, tableMatches_rawReindexPair i j he⟩
  | n, .adj i j, _ => ⟨rawReindexPair k n i.val j.val Tadj, rfl, tableMatches_rawReindexPair i j ha⟩
  | n, .imp φ ψ, stk => by
    obtain ⟨Tφ, hφ, hmφ⟩ := foldl_rawCompileStep_toPostfix P hc he ha φ stk
    obtain ⟨Tψ, hψ, hmψ⟩ := foldl_rawCompileStep_toPostfix P hc he ha ψ (Tφ :: stk)
    exact ⟨_, by simp [CountingFOFormula.toPostfix, hφ, hψ, rawCompileStep],
      tableMatches_rawProd (fun a b ↦ !a || b) hmφ hmψ⟩
  | n, .ex φ, stk => by
    obtain ⟨_, h, m⟩ := foldl_rawCompileStep_toPostfix P hc he ha φ stk
    exact ⟨_, by simp [CountingFOFormula.toPostfix, h, rawCompileStep],
      tableMatches_rawProjLastDFA (tableMatches_rawProd (· && ·) (tableMatches_rawLiftLast hc) m)⟩
  | n, .exInf φ, stk => by
    obtain ⟨_, h, m⟩ := foldl_rawCompileStep_toPostfix P hc he ha φ stk
    exact ⟨_, by simp [CountingFOFormula.toPostfix, h, rawCompileStep],
      tableMatches_rawProjInfDFA (tableMatches_rawProd (· && ·) (tableMatches_rawLiftLast hc) m)⟩
  | n, .exEven φ, stk => by
    obtain ⟨_, h, m⟩ := foldl_rawCompileStep_toPostfix P hc he ha φ stk
    exact ⟨_, by simp [CountingFOFormula.toPostfix, h, rawCompileStep],
      tableMatches_rawProjEvenDFA (tableMatches_rawProd (· && ·) (tableMatches_rawLiftLast hc) m)⟩
  | n, .exOdd φ, stk => by
    obtain ⟨_, h, m⟩ := foldl_rawCompileStep_toPostfix P hc he ha φ stk
    exact ⟨_, by simp [CountingFOFormula.toPostfix, h, rawCompileStep],
      tableMatches_rawProjOddDFA (tableMatches_rawProd (· && ·) (tableMatches_rawLiftLast hc) m)⟩

/-- Uniform primitive recursiveness of `decideCountingFOSentence` on bundled automatic
presentation codes and closed counting sentences. -/
theorem primrec_decideCountingFOSentence :
    Primrec fun x : (Σ k : ℕ, AutomaticPresentationCode k) × CountingFOSentence ↦
      decideCountingFOSentence x.1.2 x.2 := by
  let : Primcodable { toks // IsFormulaCode 0 toks } :=
    Primcodable.subtype (primrecPred_isFormulaCode 0)
  have hf : Primrec fun σ : CountingFOSentence ↦ (equivFormulaCode 0 σ).1 :=
    Primrec.subtype_val.comp (Primrec.of_equiv (e := equivFormulaCode 0))
  refine (primrec₂_rawDecide.comp
    (primrec_equivSigmaPresentationTable_val.comp Primrec.fst) (hf.comp Primrec.snd)).of_eq ?_
  rintro ⟨⟨k, P⟩, σ⟩
  simp only [rawDecide, equivSigmaPresentationTable_val, equivFormulaCode_val]
  have hcan := tableMatches_rawCanonicalDomainDFA P
    (tableMatches_equivTableCodeOfEquiv (Equiv.refl (Fin k)) P.domainDFA)
    (tableMatches_equivTableCodeOfEquiv (pairOptionFinEquiv k) P.eqDFA)
  obtain ⟨T, hfold, hmatch⟩ := foldl_rawCompileStep_toPostfix P hcan
    (tableMatches_equivTableCodeOfEquiv (pairOptionFinEquiv k) P.eqDFA)
    (tableMatches_equivTableCodeOfEquiv (pairOptionFinEquiv k) P.adjDFA) σ []
  rw [hfold]; exact hmatch.evalBool_nil

/-- Uniform computability of `decideCountingFOSentence` on bundled automatic presentation codes
and closed counting sentences. -/
theorem computable_decideCountingFOSentence :
    Computable fun x : (Σ k : ℕ, AutomaticPresentationCode k) × CountingFOSentence ↦
      decideCountingFOSentence x.1.2 x.2 :=
  primrec_decideCountingFOSentence.to_comp

end Computability

end UniformComputability

section EulerianSentences

namespace Computability

/-- Closed $\mathrm{FO}(\exists^{\mathrm{even}}, \exists^{\mathrm{odd}}, \exists^\infty)$ sentence
expressing the Erdős–Grünwald–Weiszfeld degree condition for two-way infinite Eulerian trails:
every vertex has either even finite degree or infinite degree. -/
def twoWayEulerianDegreeSentence : CountingFOSentence :=
  CountingFOFormula.all ((CountingFOFormula.exEven (.adj 0 1)).disj (.exInf (.adj 0 1)))

/-- Definitional unfolding of `Computability.twoWayEulerianDegreeSentence`. -/
theorem twoWayEulerianDegreeSentence_def :
    twoWayEulerianDegreeSentence =
      CountingFOFormula.all ((CountingFOFormula.exEven (.adj 0 1)).disj (.exInf (.adj 0 1))) :=
  (rfl)

/-- Closed $\mathrm{FO}(\exists^{\mathrm{even}}, \exists^{\mathrm{odd}}, \exists^\infty)$ sentence
expressing the Erdős–Grünwald–Weiszfeld degree condition for one-way infinite Eulerian trails:
either there is a unique vertex of odd finite degree, or at least one vertex has infinite degree
and every vertex has either even finite degree or infinite degree. -/
def oneWayEulerianDegreeSentence : CountingFOSentence :=
  (CountingFOFormula.exUnique (.exOdd (.adj 0 1))).disj
    ((CountingFOFormula.ex (.exInf (.adj 0 1))).conj twoWayEulerianDegreeSentence)

/-- Definitional unfolding of `Computability.oneWayEulerianDegreeSentence`. -/
theorem oneWayEulerianDegreeSentence_def :
    oneWayEulerianDegreeSentence =
      (CountingFOFormula.exUnique (.exOdd (.adj 0 1))).disj
        ((CountingFOFormula.ex (.exInf (.adj 0 1))).conj twoWayEulerianDegreeSentence) := (rfl)

private theorem adj01_set_eq_neighborSet {V : Type u} (G : SimpleGraph V) (v : V) :
    {x : V | G.Adj
      (@Fin.snoc 1 (fun _ ↦ V) (@Fin.snoc 0 (fun _ ↦ V) Fin.elim0 v) x 0)
      (@Fin.snoc 1 (fun _ ↦ V) (@Fin.snoc 0 (fun _ ↦ V) Fin.elim0 v) x 1)} = G.neighborSet v := by
  ext x
  change G.Adj (@Fin.snoc 1 (fun _ ↦ V) (@Fin.snoc 0 (fun _ ↦ V) Fin.elim0 v) x 0)
    (@Fin.snoc 1 (fun _ ↦ V) (@Fin.snoc 0 (fun _ ↦ V) Fin.elim0 v) x 1) ↔ G.Adj v x
  have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  have h00 : (0 : Fin 1) = Fin.last 0 := rfl
  rw [h0, h1, Fin.snoc_castSucc, Fin.snoc_last, h00, Fin.snoc_last]

private theorem neighborSet_infinite_iff_eDegree_eq_top {V : Type u} (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).Infinite ↔ (Graph.ofSimpleGraph G).eDegree v = ⊤ := by
  classical
  have hfin : (G.neighborSet v).Finite ↔ (Graph.ofSimpleGraph G).eDegree v ≠ ⊤ := by
    rw [← Set.finite_coe_iff, ← (G.incidenceSetEquivNeighborSet v).finite_iff, Set.finite_coe_iff,
      ← Graph.incidenceSet_ofSimpleGraph, Graph.finite_incidenceSet_iff_eDegree_ne_top]
  rw [Set.Infinite, hfin, not_ne_iff]

private theorem neighborSet_ncard_eq_degree {V : Type u} (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).ncard = (Graph.ofSimpleGraph G).degree v := by
  classical
  rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def, Graph.incidenceSet_ofSimpleGraph]
  exact Set.ncard_congr' (G.incidenceSetEquivNeighborSet v).symm

/-- Exact multigraph-valency characterization of `twoWayEulerianDegreeSentence`. -/
@[simp, grind =]
theorem realize_twoWayEulerianDegreeSentence_iff {V : Type u} (G : SimpleGraph V) :
    CountingFOSentence.Realize G twoWayEulerianDegreeSentence ↔
      ∀ v : V, (Graph.ofSimpleGraph G).eDegree v = ⊤ ∨ Even ((Graph.ofSimpleGraph G).degree v) := by
  rw [CountingFOSentence.realize_def, twoWayEulerianDegreeSentence_def]
  simp only [CountingFOFormula.realize_all, CountingFOFormula.realize_disj,
    CountingFOFormula.realize_exEven, CountingFOFormula.realize_exInf,
    CountingFOFormula.realize_adj, adj01_set_eq_neighborSet]
  refine forall_congr' fun v ↦ ?_
  have hfin : (G.neighborSet v).Finite ↔ (Graph.ofSimpleGraph G).eDegree v ≠ ⊤ := by
    rw [← not_iff_not, ← Set.Infinite, neighborSet_infinite_iff_eDegree_eq_top, not_ne_iff]
  rw [neighborSet_ncard_eq_degree, neighborSet_infinite_iff_eDegree_eq_top, hfin]
  by_cases htop : (Graph.ofSimpleGraph G).eDegree v = ⊤
  · exact ⟨fun _ ↦ Or.inl htop, fun _ ↦ Or.inr htop⟩
  · exact ⟨fun h ↦ h.elim (fun ⟨_, he⟩ ↦ Or.inr he) Or.inl,
      fun h ↦ h.elim Or.inr fun he ↦ Or.inl ⟨htop, he⟩⟩

/-- Exact multigraph-valency characterization of `oneWayEulerianDegreeSentence`. -/
@[simp, grind =]
theorem realize_oneWayEulerianDegreeSentence_iff {V : Type u} (G : SimpleGraph V) :
    CountingFOSentence.Realize G oneWayEulerianDegreeSentence ↔
      (∃! v : V, Odd ((Graph.ofSimpleGraph G).degree v)) ∨
        ((∃ v : V, (Graph.ofSimpleGraph G).eDegree v = ⊤) ∧
          ∀ v : V,
            (Graph.ofSimpleGraph G).eDegree v = ⊤ ∨ Even ((Graph.ofSimpleGraph G).degree v)) := by
  have hodd : ∀ v : V,
      ((G.neighborSet v).Finite ∧ Odd (G.neighborSet v).ncard) ↔
        Odd ((Graph.ofSimpleGraph G).degree v) := fun v ↦ by
    rw [← neighborSet_ncard_eq_degree]
    refine ⟨And.right, fun ho ↦ ⟨?_, ho⟩⟩
    by_contra hinf
    rw [Set.Infinite.ncard hinf] at ho; exact Nat.not_odd_zero ho
  have htwo := realize_twoWayEulerianDegreeSentence_iff G
  rw [CountingFOSentence.realize_def] at htwo ⊢
  simp only [oneWayEulerianDegreeSentence_def, CountingFOFormula.realize_disj,
    CountingFOFormula.realize_exUnique, CountingFOFormula.realize_exOdd,
    CountingFOFormula.realize_conj, CountingFOFormula.realize_ex,
    CountingFOFormula.realize_exInf, CountingFOFormula.realize_adj, adj01_set_eq_neighborSet,
    hodd, neighborSet_infinite_iff_eDegree_eq_top, htwo]

private theorem natRay_neighborSet_zero : natRayGraph.neighborSet 0 = {1} := by
  ext x; simp [SimpleGraph.mem_neighborSet]; omega

private theorem natRay_neighborSet_succ (m : ℕ) :
    natRayGraph.neighborSet (m + 1) = {m, m + 2} := by
  ext x; simp only [SimpleGraph.mem_neighborSet, natRayGraph_adj_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; omega

/-- `decideCountingFOSentence` accepts `oneWayEulerianDegreeSentence` on `natRayGraph`. -/
theorem decideCountingFOSentence_natRay_oneWay :
    decideCountingFOSentence natRayPresentationCode oneWayEulerianDegreeSentence = true := by
  rw [decideCountingFOSentence_eq_true_iff isAutomaticPresentation_natRayGraph,
    realize_oneWayEulerianDegreeSentence_iff]
  refine Or.inl ⟨0, ?_, fun v hv ↦ ?_⟩
  · dsimp only
    rw [← neighborSet_ncard_eq_degree, natRay_neighborSet_zero, Set.ncard_singleton]
    exact ⟨0, rfl⟩
  · dsimp only at hv
    rcases v with _ | m
    · rfl
    · rw [← neighborSet_ncard_eq_degree, natRay_neighborSet_succ, Set.ncard_pair (by omega)] at hv
      rcases hv with ⟨k, hk⟩; omega

/-- `decideCountingFOSentence` rejects `twoWayEulerianDegreeSentence` on `natRayGraph`. -/
theorem decideCountingFOSentence_natRay_twoWay :
    decideCountingFOSentence natRayPresentationCode twoWayEulerianDegreeSentence = false := by
  rw [Bool.eq_false_iff, ne_eq,
    decideCountingFOSentence_eq_true_iff isAutomaticPresentation_natRayGraph,
    realize_twoWayEulerianDegreeSentence_iff]
  intro hall
  rcases hall 0 with htop | hev
  · exact ((neighborSet_infinite_iff_eDegree_eq_top natRayGraph 0).mpr htop)
      (by rw [natRay_neighborSet_zero]; exact Set.finite_singleton 1)
  · rw [← neighborSet_ncard_eq_degree, natRay_neighborSet_zero, Set.ncard_singleton] at hev
    rcases hev with ⟨k, hk⟩; omega

end Computability

end EulerianSentences
