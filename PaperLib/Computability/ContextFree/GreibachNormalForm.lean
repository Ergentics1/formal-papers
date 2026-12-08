/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.ContextFree.Basic
public import PaperLib.Computability.ContextFree.NormalForm

import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Sum

/-!
# Greibach Normal Form and Strict Chomsky Normal Form

Definitions and existence theorems for Greibach normal form (`IsGreibachNormalForm`),
Greibach 2-normal form (`IsGreibachTwoNormalForm`), and strict Chomsky normal form
(`IsCNF`) for empty-word-free context-free languages. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ContextFreeGrammar.IsGreibachNormalForm`: predicate characterizing grammars whose productions
  have shape `A → a B₁ … Bₖ` (`k ≥ 0`).
* `ContextFreeGrammar.IsGreibachTwoNormalForm`: predicate characterizing grammars whose productions
  have shape `A → a`, `A → a B`, or `A → a B C`.
* `ContextFreeGrammar.sampleGNFGrammar`: concrete 2-nonterminal Greibach 2-normal form grammar
  generating `{ falseⁿ trueⁿ | n ≥ 1 }`.

## Main results

* `ContextFreeGrammar.IsGreibachTwoNormalForm.isGreibachNormalForm`,
  `ContextFreeGrammar.IsGreibachNormalForm.nil_notMem_languageAt`,
  `ContextFreeGrammar.IsGreibachNormalForm.nil_notMem_language`,
  `ContextFreeGrammar.shrinkNT_isGreibachNormalForm`: structural properties of Greibach normal form
  and Greibach 2-normal form grammars.
* `ContextFreeGrammar.exists_isCNF_of_isWeakCNF`, `Language.IsContextFree.exists_CNF_fintype`,
  `Language.IsContextFree.exists_CNF`: elimination of empty productions from weak Chomsky normal
  form grammars when `[] ∉ L`.
* `ContextFreeGrammar.exists_isGreibachTwoNormalForm_of_isCNF`,
  `Language.IsContextFree.exists_greibachTwoNormalForm_fintype`,
  `Language.IsContextFree.exists_greibachNormalForm_fintype`,
  `Language.IsContextFree.exists_greibachNormalForm`: left-corner transformation (Rosenkrantz /
  Blum–Koch) converting any strict CNF grammar into an equivalent Greibach 2-normal form grammar
  with finite nonterminals, yielding Greibach 2-normal form and Greibach normal form for all
  empty-word-free context-free languages.
* `Language.not_exists_greibachNormalForm_of_nil_mem`,
  `Language.exists_isContextFree_not_greibachNormalForm`,
  `ContextFreeGrammar.sampleGNFGrammar_isGreibachTwoNormalForm`,
  `ContextFreeGrammar.sampleGNFGrammar_mem`, `ContextFreeGrammar.sampleGNFGrammar_nil_notMem`:
  sharpness and non-vacuity witnesses.

## References

* S. A. Greibach, *A new normal-form theorem for context-free phrase structure grammars*,
  J. Assoc. Comput. Mach. **12** (1965), no. 1, 42–52, `doi:10.1145/321250.321254`.
* N. Blum and R. Koch, *Greibach normal form transformation revisited*, Inform. and Comput.
  **150** (1999), no. 1, 112–118, `doi:10.1006/inco.1998.2772`.
* N. Chomsky, *On certain formal properties of grammars*, Information and Control **2** (1959),
  no. 2, 137–167, `doi:10.1016/s0019-9958(59)90362-6`.
* J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*,
  Addison-Wesley, Reading, MA, 1979, `ISBN:0-201-02988-X`.

## Tags

context-free grammar, Chomsky normal form, Greibach normal form, Greibach 2-normal form,
left-corner transformation
-/

public section

namespace ContextFreeGrammar

section Definitions

/-- A context-free grammar `g` is in Greibach normal form if every production has the form
`A → a B₁ … Bₖ` consisting of a single terminal symbol followed by zero or more nonterminals. -/
def IsGreibachNormalForm {T : Type*} (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, ∃ (a : T) (Bs : List g.NT), r.output = .terminal a :: Bs.map .nonterminal

/-- Unfolded definition of `ContextFreeGrammar.IsGreibachNormalForm`. -/
theorem isGreibachNormalForm_def {T : Type*} (g : ContextFreeGrammar T) :
    g.IsGreibachNormalForm =
      ∀ r ∈ g.rules, ∃ (a : T) (Bs : List g.NT),
        r.output = .terminal a :: Bs.map .nonterminal := by rfl

/-- Characterization of `ContextFreeGrammar.IsGreibachNormalForm`. -/
@[simp] theorem isGreibachNormalForm_iff {T : Type*} (g : ContextFreeGrammar T) :
    g.IsGreibachNormalForm ↔
      ∀ r ∈ g.rules, ∃ (a : T) (Bs : List g.NT),
        r.output = .terminal a :: Bs.map .nonterminal := Iff.rfl

/-- A grammar in Greibach normal form cannot derive the empty word from any nonterminal. -/
theorem IsGreibachNormalForm.nil_notMem_languageAt {T : Type*} {g : ContextFreeGrammar T}
    (hg : g.IsGreibachNormalForm) (A : g.NT) : [] ∉ g.languageAt A := by
  intro hmem
  rw [mem_languageAt_iff, List.map_nil] at hmem
  rcases hmem.eq_or_tail with heq | ⟨_, _, r, hr, hrew⟩
  · exact List.cons_ne_nil _ _ heq.symm
  · obtain ⟨p, q, _, hpq⟩ := hrew.exists_parts
    have hlen := congrArg List.length hpq
    simp only [List.length_nil, List.length_append] at hlen
    have hnil : r.output = [] := List.length_eq_zero_iff.mp (by omega)
    obtain ⟨a, Bs, hout⟩ := hg r hr
    rw [hnil] at hout
    exact List.cons_ne_nil _ _ hout.symm

/-- A grammar in Greibach normal form does not generate the empty word. -/
theorem IsGreibachNormalForm.nil_notMem_language {T : Type*} {g : ContextFreeGrammar T}
    (hg : g.IsGreibachNormalForm) : [] ∉ g.language := by
  rw [language_eq_languageAt_initial]
  exact hg.nil_notMem_languageAt g.initial

/-- `shrinkNT` preserves Greibach normal form. -/
theorem shrinkNT_isGreibachNormalForm {T : Type*} {g : ContextFreeGrammar T}
    (hg : g.IsGreibachNormalForm) : g.shrinkNT.IsGreibachNormalForm := by
  classical
  intro r' hr'
  let r'' : ContextFreeRule T (UsedNT g) := r'
  have hr'' : r'' ∈ (g.shrinkNT.rules : Finset (ContextFreeRule T (UsedNT g))) := hr'
  rcases Finset.mem_image.mp hr'' with ⟨⟨r, hr⟩, _, heq⟩
  obtain ⟨a, Bs, hout⟩ := hg r hr
  let φ : g.NT → UsedNT g := fun B ↦
    if hB : B = g.initial ∨ ∃ r₀ ∈ g.rules, B = r₀.input ∨ .nonterminal B ∈ r₀.output then
      ⟨B, hB⟩
    else ⟨g.initial, Or.inl rfl⟩
  refine ⟨a, Bs.map φ, ?_⟩
  change r''.output = Symbol.terminal a :: (Bs.map φ).map Symbol.nonterminal
  have hr'_out := congrArg ContextFreeRule.output heq
  rw [← hr'_out]
  dsimp only
  rw [hout, List.map_cons, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun B _ ↦ ?_
  dsimp only [Function.comp_apply, φ]
  split_ifs <;> rfl

/-- A context-free grammar `g` is in Greibach 2-normal form if every production has one of the
three shapes `A → a`, `A → a B`, or `A → a B C`. -/
def IsGreibachTwoNormalForm {T : Type*} (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, ∃ a : T,
    r.output = [.terminal a] ∨
    (∃ B : g.NT, r.output = [.terminal a, .nonterminal B]) ∨
    (∃ B C : g.NT, r.output = [.terminal a, .nonterminal B, .nonterminal C])

/-- Unfolded definition of `ContextFreeGrammar.IsGreibachTwoNormalForm`. -/
theorem isGreibachTwoNormalForm_def {T : Type*} (g : ContextFreeGrammar T) :
    g.IsGreibachTwoNormalForm =
      ∀ r ∈ g.rules, ∃ a : T,
        r.output = [.terminal a] ∨
        (∃ B : g.NT, r.output = [.terminal a, .nonterminal B]) ∨
        (∃ B C : g.NT, r.output = [.terminal a, .nonterminal B, .nonterminal C]) := by rfl

/-- Characterization of `ContextFreeGrammar.IsGreibachTwoNormalForm`. -/
@[simp] theorem isGreibachTwoNormalForm_iff {T : Type*} (g : ContextFreeGrammar T) :
    g.IsGreibachTwoNormalForm ↔
      ∀ r ∈ g.rules, ∃ a : T,
        r.output = [.terminal a] ∨
        (∃ B : g.NT, r.output = [.terminal a, .nonterminal B]) ∨
        (∃ B C : g.NT, r.output = [.terminal a, .nonterminal B, .nonterminal C]) := Iff.rfl

/-- Every grammar in Greibach 2-normal form is in Greibach normal form. -/
theorem IsGreibachTwoNormalForm.isGreibachNormalForm {T : Type*} {g : ContextFreeGrammar T}
    (hg : g.IsGreibachTwoNormalForm) : g.IsGreibachNormalForm := by
  intro r hr
  obtain ⟨a, h1 | ⟨B, h2⟩ | ⟨B, C, h3⟩⟩ := hg r hr
  · exact ⟨a, [], h1⟩
  · exact ⟨a, [B], h2⟩
  · exact ⟨a, [B, C], h3⟩

end Definitions

section PrivateHelpers

private lemma derives_of_rule {T : Type*} {g : ContextFreeGrammar T} {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) : g.Derives [.nonterminal r.input] r.output :=
  Produces.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

private lemma rule_mem_of_output_eq {T : Type*} {g : ContextFreeGrammar T}
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {α : List (Symbol T g.NT)}
    (hout : r.output = α) : ⟨r.input, α⟩ ∈ g.rules := by
  cases r; simp only at hout; subst hout; exact hr

private lemma yield_eq_singleton_of_forest_terminal {T : Type*} {g : ContextFreeGrammar T}
    {α : List (Symbol T g.NT)} {w : List T} (f : g.Forest α w) {a : T}
    (hout : α = [.terminal a]) : w = [a] := by
  subst hout
  cases f with
  | cons t₁ f₁ => cases t₁; cases f₁; rfl

private lemma forest_binary_elim {T : Type*} {g : ContextFreeGrammar T}
    {α : List (Symbol T g.NT)} {w : List T} (f : g.Forest α w) {B C : g.NT}
    (hout : α = [.nonterminal B, .nonterminal C]) {n : ℕ} (hfsz : f.size ≤ n) :
    ∃ (u v : List T) (t₁ : g.ParseTree (.nonterminal B) u) (t₂ : g.ParseTree (.nonterminal C) v),
      w = u ++ v ∧ t₁.size ≤ n ∧ t₂.size ≤ n := by
  subst hout
  cases f with
  | cons t₁ f₁ =>
    cases f₁ with
    | cons t₂ f₂ =>
      cases f₂ with
      | nil =>
        refine ⟨_, _, t₁, t₂, by simp, ?_, ?_⟩
        · simp only [Forest.size_cons, Forest.size_nil] at hfsz; omega
        · simp only [Forest.size_cons, Forest.size_nil] at hfsz; omega

private lemma forest_unit_elim {T : Type*} {g : ContextFreeGrammar T}
    {α : List (Symbol T g.NT)} {w : List T} (f : g.Forest α w) {C : g.NT}
    (hout : α = [.nonterminal C]) {n : ℕ} (hfsz : f.size ≤ n) :
    ∃ (t₁ : g.ParseTree (.nonterminal C) w), t₁.size ≤ n := by
  subst hout
  cases f with
  | cons t₁ f₁ =>
    cases f₁ with
    | nil =>
      rw [List.append_nil]
      exact ⟨t₁, by simp only [Forest.size_cons, Forest.size_nil] at hfsz; omega⟩

private lemma derives_append {T : Type*} {g : ContextFreeGrammar T}
    {u₁ v₁ u₂ v₂ : List (Symbol T g.NT)}
    (h₁ : g.Derives u₁ v₁) (h₂ : g.Derives u₂ v₂) : g.Derives (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h₁.append_right u₂).trans (h₂.append_left v₁)

private lemma derives_of_rule_derives {T : Type*} {N : Type}
    {i₁ i₂ : N} {r₁ r₂ : Finset (ContextFreeRule T N)}
    (hsim : ∀ r ∈ r₁,
      (ContextFreeGrammar.mk N i₂ r₂).Derives [.nonterminal r.input] r.output)
    {u v : List (Symbol T N)}
    (h : (ContextFreeGrammar.mk N i₁ r₁).Derives u v) :
    (ContextFreeGrammar.mk N i₂ r₂).Derives u v := by
  induction h with
  | refl => exact Derives.refl _
  | tail _ hstep ih =>
    rcases hstep with ⟨r, hr, hrew⟩
    obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    exact ih.trans (((hsim r hr).append_left p).append_right q)

private lemma mem_languageAt_of_gnf2 {T : Type*} {g : ContextFreeGrammar T}
    {A B : g.NT} {a : T} {w : List T}
    (hr : ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules)
    (hw : w ∈ g.languageAt B) : a :: w ∈ g.languageAt A := by
  rw [mem_languageAt_iff] at hw ⊢
  simpa using (derives_of_rule hr).trans (hw.append_left [.terminal a])

private lemma mem_languageAt_of_gnf3 {T : Type*} {g : ContextFreeGrammar T}
    {A B C : g.NT} {a : T} {u v : List T}
    (hr : ⟨A, [.terminal a, .nonterminal B, .nonterminal C]⟩ ∈ g.rules)
    (hu : u ∈ g.languageAt B) (hv : v ∈ g.languageAt C) : a :: (u ++ v) ∈ g.languageAt A := by
  rw [mem_languageAt_iff] at hu hv ⊢
  have h1 : g.Derives [.nonterminal A] ([.terminal a] ++ ([.nonterminal B] ++ [.nonterminal C])) :=
    derives_of_rule hr
  simpa [List.map_append] using h1.trans ((derives_append hu hv).append_left [.terminal a])

private lemma map_terminal_eq_append {T N : Type*} {w : List T} {t₁ t₂ : List (Symbol T N)}
    (h : w.map .terminal = t₁ ++ t₂) :
    ∃ u v : List T, w = u ++ v ∧ t₁ = u.map .terminal ∧ t₂ = v.map .terminal := by
  refine ⟨w.take t₁.length, w.drop t₁.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · simpa [List.map_take, List.take_left] using (congrArg (List.take t₁.length) h).symm
  · simpa [List.map_drop, List.drop_left] using (congrArg (List.drop t₁.length) h).symm

private lemma derives_gnf2_inv {T : Type*} {g : ContextFreeGrammar T}
    (hg : g.IsGreibachTwoNormalForm) {A : g.NT} {w : List T}
    (hw : w ∈ g.languageAt A) :
    (∃ a : T, ⟨A, [.terminal a]⟩ ∈ g.rules ∧ w = [a]) ∨
    (∃ (a : T) (B : g.NT) (w' : List T),
      ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules ∧ w = a :: w' ∧ w' ∈ g.languageAt B) ∨
    (∃ (a : T) (B C : g.NT) (u v : List T),
      ⟨A, [.terminal a, .nonterminal B, .nonterminal C]⟩ ∈ g.rules ∧
        w = a :: (u ++ v) ∧ u ∈ g.languageAt B ∧ v ∈ g.languageAt C) := by
  rw [mem_languageAt_iff] at hw
  -- Step 1: Isolate the first production step from `[.nonterminal A]`.
  rcases hw.eq_or_head with heq | ⟨s, ⟨r, hr, hrew⟩, hder⟩
  · cases w <;> simp at heq
  · obtain ⟨p, q, hpq, rfl⟩ := hrew.exists_parts
    cases p with
    | cons x xs => cases xs <;> simp at hpq
    | nil =>
      simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hpq
      obtain ⟨hA, hq⟩ := hpq
      have hrin : r.input = A := Symbol.nonterminal.inj hA.symm
      subst hq
      simp only [List.nil_append, List.append_nil] at hder
      -- Step 2: Case-split on the three Greibach 2-normal form production shapes.
      obtain ⟨a, h1 | ⟨B, h2⟩ | ⟨B, C, h3⟩⟩ := hg r hr
      · have hr' : ⟨A, [.terminal a]⟩ ∈ g.rules := by
          cases r; simp only at hrin h1; subst hrin; subst h1; exact hr
        rw [h1, derives_terminal_iff] at hder
        cases w with
        | nil => simp at hder
        | cons b ws =>
          simp only [List.map_cons, List.cons.injEq] at hder
          have hab : a = b := Symbol.terminal.inj hder.1.symm
          have hws : ws = [] := List.map_eq_nil_iff.mp hder.2
          subst hab; subst hws
          exact Or.inl ⟨a, hr', rfl⟩
      · have hr' : ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules := by
          cases r; simp only at hrin h2; subst hrin; subst h2; exact hr
        rw [h2] at hder
        change g.Derives ([.terminal a] ++ [.nonterminal B]) (w.map .terminal) at hder
        rw [derives_append_iff] at hder
        obtain ⟨t₁, t₂, ht₁, ht₂, heq⟩ := hder
        rw [derives_terminal_iff] at ht₁
        subst ht₁
        cases w with
        | nil => simp at heq
        | cons b ws =>
          simp only [List.map_cons, List.singleton_append, List.cons.injEq] at heq
          have hab : a = b := Symbol.terminal.inj heq.1.symm
          subst hab
          rw [← heq.2] at ht₂
          exact Or.inr (Or.inl ⟨a, B, ws, hr', rfl, (mem_languageAt_iff g B ws).mpr ht₂⟩)
      · have hr' : ⟨A, [.terminal a, .nonterminal B, .nonterminal C]⟩ ∈ g.rules := by
          cases r; simp only at hrin h3; subst hrin; subst h3; exact hr
        rw [h3] at hder
        change g.Derives ([.terminal a] ++ ([.nonterminal B] ++ [.nonterminal C]))
          (w.map .terminal) at hder
        rw [derives_append_iff] at hder
        obtain ⟨t₁, t₂₃, ht₁, ht₂₃, heq⟩ := hder
        rw [derives_terminal_iff] at ht₁
        subst ht₁
        cases w with
        | nil => simp at heq
        | cons b ws =>
          simp only [List.map_cons, List.singleton_append, List.cons.injEq] at heq
          have hab : a = b := Symbol.terminal.inj heq.1.symm
          subst hab
          rw [← heq.2, derives_append_iff] at ht₂₃
          obtain ⟨t₂, t₃, ht₂, ht₃, heq'⟩ := ht₂₃
          obtain ⟨u, v, rfl, rfl, rfl⟩ := map_terminal_eq_append heq'
          exact Or.inr (Or.inr ⟨a, B, C, u, v, hr', rfl,
            (mem_languageAt_iff g B u).mpr ht₂, (mem_languageAt_iff g C v).mpr ht₃⟩)

private noncomputable def termPairs {T : Type*} (g : ContextFreeGrammar T) :
    Finset (g.NT × T) := by
  classical
  exact g.rules.biUnion fun r ↦
    match r.output with
    | [.terminal a] => {(r.input, a)}
    | _ => ∅

private lemma mem_termPairs_iff {T : Type*} (g : ContextFreeGrammar T) (A : g.NT) (a : T) :
    (A, a) ∈ termPairs g ↔ ⟨A, [.terminal a]⟩ ∈ g.rules := by
  classical
  unfold termPairs
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨inp, out⟩, hr, hmem⟩
    rcases out with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> try (simp at hmem; done)
    cases x with
    | nonterminal _ => simp at hmem
    | terminal b =>
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact hr
  · exact fun hr ↦ ⟨⟨A, [.terminal a]⟩, hr, by simp⟩

private noncomputable def binTriples {T : Type*} (g : ContextFreeGrammar T) :
    Finset (g.NT × g.NT × g.NT) := by
  classical
  exact g.rules.biUnion fun r ↦
    match r.output with
    | [.nonterminal B, .nonterminal C] => {(r.input, B, C)}
    | _ => ∅

private lemma mem_binTriples_iff {T : Type*} (g : ContextFreeGrammar T) (A B C : g.NT) :
    (A, B, C) ∈ binTriples g ↔ ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules := by
  classical
  unfold binTriples
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨inp, out⟩, hr, hmem⟩
    rcases out with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> try (simp at hmem; done)
    cases x with
    | terminal _ => simp at hmem
    | nonterminal B' =>
      cases y with
      | terminal _ => simp at hmem
      | nonterminal C' =>
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl, rfl⟩ := hmem
        exact hr
  · exact fun hr ↦ ⟨⟨A, [.nonterminal B, .nonterminal C]⟩, hr, by simp⟩

end PrivateHelpers

section WeakCNFToCNF

private noncomputable def elimEpsRules {T : Type*} (g : ContextFreeGrammar T) :
    Finset (ContextFreeRule T g.NT) := by
  classical
  exact
    (termPairs g).image (fun p ↦ ⟨p.1, [.terminal p.2]⟩) ∪
    (binTriples g).image (fun t ↦ ⟨t.1, [.nonterminal t.2.1, .nonterminal t.2.2]⟩) ∪
    ((binTriples g).filter fun t ↦ [] ∈ g.languageAt t.2.2).image
      (fun t ↦ ⟨t.1, [.nonterminal t.2.1]⟩) ∪
    ((binTriples g).filter fun t ↦ [] ∈ g.languageAt t.2.1).image
      (fun t ↦ ⟨t.1, [.nonterminal t.2.2]⟩)

@[reducible] private noncomputable def elimEpsGrammar {T : Type*} (g : ContextFreeGrammar T) :
    ContextFreeGrammar T where
  NT := g.NT
  initial := g.initial
  rules := elimEpsRules g

private lemma elimEpsGrammar_rule_shape {T : Type*} {g : ContextFreeGrammar T}
    {r : ContextFreeRule T (elimEpsGrammar g).NT} (hr : r ∈ (elimEpsGrammar g).rules) :
    (∃ a : T, r.output = [.terminal a]) ∨
    (∃ B : g.NT, r.output = [.nonterminal B]) ∨
    (∃ B C : g.NT, r.output = [.nonterminal B, .nonterminal C]) := by
  classical
  change r ∈ elimEpsRules g at hr
  unfold elimEpsRules at hr
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hr
  rcases hr with ((⟨p, _, rfl⟩ | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩
  · exact Or.inl ⟨p.2, rfl⟩
  · exact Or.inr (Or.inr ⟨t.2.1, t.2.2, rfl⟩)
  · exact Or.inr (Or.inl ⟨t.2.1, rfl⟩)
  · exact Or.inr (Or.inl ⟨t.2.2, rfl⟩)

private lemma mem_elimEpsRules_terminal {T : Type*} {g : ContextFreeGrammar T} {A : g.NT} {a : T}
    (hr : ⟨A, [.terminal a]⟩ ∈ g.rules) :
    ⟨A, [.terminal a]⟩ ∈ (elimEpsGrammar g).rules := by
  classical
  change _ ∈ elimEpsRules g
  unfold elimEpsRules
  simp only [Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inl (Or.inl ⟨(A, a), (mem_termPairs_iff g A a).mpr hr, rfl⟩))

private lemma mem_elimEpsRules_binary {T : Type*} {g : ContextFreeGrammar T} {A B C : g.NT}
    (hr : ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules) :
    ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ (elimEpsGrammar g).rules := by
  classical
  change _ ∈ elimEpsRules g
  unfold elimEpsRules
  simp only [Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inl (Or.inr ⟨(A, B, C), (mem_binTriples_iff g A B C).mpr hr, rfl⟩))

private lemma mem_elimEpsRules_unitLeft {T : Type*} {g : ContextFreeGrammar T} {A B C : g.NT}
    (hr : ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules) (hnilC : [] ∈ g.languageAt C) :
    ⟨A, [.nonterminal B]⟩ ∈ (elimEpsGrammar g).rules := by
  classical
  change _ ∈ elimEpsRules g
  unfold elimEpsRules
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  exact Or.inl (Or.inr ⟨(A, B, C), ⟨(mem_binTriples_iff g A B C).mpr hr, hnilC⟩, rfl⟩)

private lemma mem_elimEpsRules_unitRight {T : Type*} {g : ContextFreeGrammar T} {A B C : g.NT}
    (hr : ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules) (hnilB : [] ∈ g.languageAt B) :
    ⟨A, [.nonterminal C]⟩ ∈ (elimEpsGrammar g).rules := by
  classical
  change _ ∈ elimEpsRules g
  unfold elimEpsRules
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  exact Or.inr ⟨(A, B, C), ⟨(mem_binTriples_iff g A B C).mpr hr, hnilB⟩, rfl⟩

private lemma elimEpsGrammar_sound {T : Type*} (g : ContextFreeGrammar T) {A : g.NT} {w : List T}
    (hw : w ∈ (elimEpsGrammar g).languageAt A) : w ∈ g.languageAt A := by
  classical
  rw [mem_languageAt_iff] at hw ⊢
  refine derives_of_rule_derives (i₁ := g.initial) (i₂ := g.initial)
    (r₁ := elimEpsRules g) (r₂ := g.rules) (fun r hr ↦ ?_) hw
  unfold elimEpsRules at hr
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hr
  rcases hr with ((⟨⟨B, a⟩, hp, rfl⟩ | ⟨⟨B, C, D⟩, ht, rfl⟩) |
      ⟨⟨B, C, D⟩, ⟨ht, hnil⟩, rfl⟩) | ⟨⟨B, C, D⟩, ⟨ht, hnil⟩, rfl⟩
  · exact derives_of_rule ((mem_termPairs_iff g B a).mp hp)
  · exact derives_of_rule ((mem_binTriples_iff g B C D).mp ht)
  · have hrule : g.Derives [.nonterminal B] ([.nonterminal C] ++ [.nonterminal D]) :=
      derives_of_rule ((mem_binTriples_iff g B C D).mp ht)
    rw [mem_languageAt_iff, List.map_nil] at hnil
    simpa using hrule.trans (hnil.append_left [.nonterminal C])
  · have hrule : g.Derives [.nonterminal B] ([.nonterminal C] ++ [.nonterminal D]) :=
      derives_of_rule ((mem_binTriples_iff g B C D).mp ht)
    rw [mem_languageAt_iff, List.map_nil] at hnil
    simpa using hrule.trans (hnil.append_right [.nonterminal D])

private lemma elimEpsGrammar_complete {T : Type*} {g : ContextFreeGrammar T} (hg : g.IsWeakCNF) :
    ∀ (n : ℕ) {A : g.NT} {w : List T} (t : g.ParseTree (.nonterminal A) w),
      t.size ≤ n → w ≠ [] → w ∈ (elimEpsGrammar g).languageAt A := by
  classical
  intro n
  induction n with
  | zero =>
    intro A w t hsz
    have := t.size_pos
    omega
  | succ n ih =>
    intro A w t hsz hne
    cases t with
    | node r hr f =>
      have hfsz : f.size ≤ n := by simp only [ParseTree.size_node] at hsz; omega
      rcases hg r hr with hout | ⟨a, hout⟩ | ⟨B, C, hout⟩
      · rw [hout] at f
        cases f
        exact (hne rfl).elim
      · have hr_term : ⟨r.input, [.terminal a]⟩ ∈ g.rules := rule_mem_of_output_eq hr hout
        have hw : w = [a] := yield_eq_singleton_of_forest_terminal f hout
        subst hw
        exact mem_languageAt_of_terminal_rule (mem_elimEpsRules_terminal hr_term)
      · have hr_bin : ⟨r.input, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules :=
          rule_mem_of_output_eq hr hout
        obtain ⟨u, v, t₁, t₂, rfl, ht₁_sz, ht₂_sz⟩ := forest_binary_elim f hout hfsz
        by_cases hu : u = []
        · subst hu
          have hv_ne : v ≠ [] := by simpa using hne
          have hnilB : [] ∈ g.languageAt B :=
            (mem_languageAt_iff g B []).mpr (by simpa using t₁.derives)
          simpa using mem_languageAt_of_unit_rule
            (mem_elimEpsRules_unitRight hr_bin hnilB) (ih t₂ ht₂_sz hv_ne)
        · by_cases hv : v = []
          · subst hv
            have hnilC : [] ∈ g.languageAt C :=
              (mem_languageAt_iff g C []).mpr (by simpa using t₂.derives)
            simpa using mem_languageAt_of_unit_rule
              (mem_elimEpsRules_unitLeft hr_bin hnilC) (ih t₁ ht₁_sz hu)
          · exact mem_languageAt_of_binary_rule (mem_elimEpsRules_binary hr_bin)
              (ih t₁ ht₁_sz hu) (ih t₂ ht₂_sz hv)

private def UnitStep {T : Type*} (g : ContextFreeGrammar T) (A B : g.NT) : Prop :=
  ⟨A, [.nonterminal B]⟩ ∈ g.rules

private def UnitReach {T : Type*} (g : ContextFreeGrammar T) : g.NT → g.NT → Prop :=
  Relation.ReflTransGen (UnitStep g)

private lemma derives_of_unitReach {T : Type*} {g : ContextFreeGrammar T} {A B : g.NT}
    (h : UnitReach g A B) : g.Derives [.nonterminal A] [.nonterminal B] := by
  induction h with
  | refl => exact Derives.refl _
  | tail _ hstep ih => exact ih.trans (derives_of_rule hstep)

private noncomputable def elimUnitRules {T : Type*} (g : ContextFreeGrammar T) [Fintype g.NT] :
    Finset (ContextFreeRule T g.NT) := by
  classical
  exact
    ((Finset.univ ×ˢ termPairs g).filter fun p ↦ UnitReach g p.1 p.2.1).image
      (fun p ↦ ⟨p.1, [.terminal p.2.2]⟩) ∪
    ((Finset.univ ×ˢ binTriples g).filter fun p ↦ UnitReach g p.1 p.2.1).image
      (fun p ↦ ⟨p.1, [.nonterminal p.2.2.1, .nonterminal p.2.2.2]⟩)

@[reducible] private noncomputable def elimUnitGrammar {T : Type*} (g : ContextFreeGrammar T)
    [Fintype g.NT] : ContextFreeGrammar T where
  NT := g.NT
  initial := g.initial
  rules := elimUnitRules g

private lemma elimUnitGrammar_isCNF {T : Type*} (g : ContextFreeGrammar T) [Fintype g.NT] :
    (elimUnitGrammar g).IsCNF := by
  classical
  intro r hr
  change r ∈ elimUnitRules g at hr
  unfold elimUnitRules at hr
  simp only [Finset.mem_union, Finset.mem_image] at hr
  rcases hr with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
  · exact Or.inl ⟨p.2.2, rfl⟩
  · exact Or.inr ⟨p.2.2.1, p.2.2.2, rfl⟩

private lemma mem_elimUnitRules_terminal {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    {A B : g.NT} {a : T} (hreach : UnitReach g A B) (hr : ⟨B, [.terminal a]⟩ ∈ g.rules) :
    ⟨A, [.terminal a]⟩ ∈ (elimUnitGrammar g).rules := by
  classical
  change _ ∈ elimUnitRules g
  unfold elimUnitRules
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and]
  exact Or.inl ⟨(A, B, a), ⟨(mem_termPairs_iff g B a).mpr hr, hreach⟩, rfl⟩

private lemma mem_elimUnitRules_binary {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    {A B C D : g.NT} (hreach : UnitReach g A B)
    (hr : ⟨B, [.nonterminal C, .nonterminal D]⟩ ∈ g.rules) :
    ⟨A, [.nonterminal C, .nonterminal D]⟩ ∈ (elimUnitGrammar g).rules := by
  classical
  change _ ∈ elimUnitRules g
  unfold elimUnitRules
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and]
  exact Or.inr ⟨(A, B, C, D), ⟨(mem_binTriples_iff g B C D).mpr hr, hreach⟩, rfl⟩

private lemma elimUnitGrammar_sound {T : Type*} (g : ContextFreeGrammar T) [Fintype g.NT]
    {A : g.NT} {w : List T} (hw : w ∈ (elimUnitGrammar g).languageAt A) : w ∈ g.languageAt A := by
  classical
  rw [mem_languageAt_iff] at hw ⊢
  refine derives_of_rule_derives (i₁ := g.initial) (i₂ := g.initial)
    (r₁ := elimUnitRules g) (r₂ := g.rules) (fun r hr ↦ ?_) hw
  unfold elimUnitRules at hr
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hr
  rcases hr with ⟨⟨X, B, a⟩, ⟨⟨_, hp⟩, hreach⟩, rfl⟩ |
      ⟨⟨X, B, C, D⟩, ⟨⟨_, ht⟩, hreach⟩, rfl⟩
  · exact (derives_of_unitReach hreach).trans (derives_of_rule ((mem_termPairs_iff g B a).mp hp))
  · exact (derives_of_unitReach hreach).trans
      (derives_of_rule ((mem_binTriples_iff g B C D).mp ht))

private lemma elimUnitGrammar_complete {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    (hshape : ∀ r ∈ g.rules,
      (∃ a : T, r.output = [.terminal a]) ∨
      (∃ B : g.NT, r.output = [.nonterminal B]) ∨
      (∃ B C : g.NT, r.output = [.nonterminal B, .nonterminal C])) :
    ∀ (n : ℕ) {A B : g.NT} {w : List T} (t : g.ParseTree (.nonterminal B) w),
      t.size ≤ n → UnitReach g A B → w ∈ (elimUnitGrammar g).languageAt A := by
  classical
  intro n
  induction n with
  | zero =>
    intro A B w t hsz
    have := t.size_pos
    omega
  | succ n ih =>
    intro A B w t hsz hreach
    cases t with
    | node r hr f =>
      have hfsz : f.size ≤ n := by simp only [ParseTree.size_node] at hsz; omega
      rcases hshape r hr with ⟨a, hout⟩ | ⟨C, hout⟩ | ⟨C, D, hout⟩
      · have hr_term : ⟨r.input, [.terminal a]⟩ ∈ g.rules := rule_mem_of_output_eq hr hout
        have hw : w = [a] := yield_eq_singleton_of_forest_terminal f hout
        subst hw
        exact mem_languageAt_of_terminal_rule (mem_elimUnitRules_terminal hreach hr_term)
      · have hr_unit : UnitStep g r.input C := rule_mem_of_output_eq hr hout
        obtain ⟨t₁, ht₁_sz⟩ := forest_unit_elim f hout hfsz
        exact ih t₁ ht₁_sz (Relation.ReflTransGen.tail hreach hr_unit)
      · have hr_bin : ⟨r.input, [.nonterminal C, .nonterminal D]⟩ ∈ g.rules :=
          rule_mem_of_output_eq hr hout
        obtain ⟨u, v, t₁, t₂, rfl, ht₁_sz, ht₂_sz⟩ := forest_binary_elim f hout hfsz
        exact mem_languageAt_of_binary_rule (mem_elimUnitRules_binary hreach hr_bin)
          (ih t₁ ht₁_sz Relation.ReflTransGen.refl) (ih t₂ ht₂_sz Relation.ReflTransGen.refl)

/-- Any grammar in weak Chomsky normal form whose language does not contain the empty word can be
converted into an equivalent grammar in strict Chomsky normal form with finitely many
nonterminals. -/
theorem exists_isCNF_of_isWeakCNF {T : Type*} {g : ContextFreeGrammar T}
    (hg : g.IsWeakCNF) (hne : [] ∉ g.language) :
    ∃ g' : ContextFreeGrammar T,
      Nonempty (Fintype g'.NT) ∧ g'.IsCNF ∧ g'.language = g.language := by
  -- Step 1: Restrict nonterminals to `UsedNT g`, then eliminate ε- and unit-rules.
  let g₀ := g.shrinkNT
  have hg₀ : g₀.IsWeakCNF := shrinkNT_isWeakCNF hg
  have hlang₀ : g₀.language = g.language := shrinkNT_language g
  let _ : Fintype g₀.NT := (inferInstance : Fintype (UsedNT g))
  have hne₀ : [] ∉ g₀.language := by rwa [hlang₀]
  let g₁ := elimEpsGrammar g₀
  let g₂ := elimUnitGrammar g₁
  refine ⟨g₂, ⟨(inferInstance : Fintype (UsedNT g))⟩, elimUnitGrammar_isCNF g₁, ?_⟩
  rw [← hlang₀]
  ext w
  rw [language_eq_languageAt_initial, language_eq_languageAt_initial]
  -- Step 2: Establish soundness and completeness of `g₂` against `g₀`.
  constructor
  · exact fun hw ↦ elimEpsGrammar_sound g₀ (elimUnitGrammar_sound g₁ hw)
  · intro hw
    have hw_ne : w ≠ [] := by
      intro rfl
      rw [← language_eq_languageAt_initial] at hw
      exact hne₀ hw
    obtain ⟨t⟩ := derives_singleton_iff_nonempty_parseTree.mp ((mem_languageAt_iff g₀ _ w).mp hw)
    have hw₁ : w ∈ g₁.languageAt g₀.initial := elimEpsGrammar_complete hg₀ t.size t le_rfl hw_ne
    obtain ⟨t₁⟩ :=
      derives_singleton_iff_nonempty_parseTree.mp ((mem_languageAt_iff g₁ _ w).mp hw₁)
    exact elimUnitGrammar_complete (fun _ hr ↦ elimEpsGrammar_rule_shape hr)
      t₁.size t₁ le_rfl Relation.ReflTransGen.refl

end WeakCNFToCNF

section LeftCornerTransform

private abbrev LeftCornerNT (N : Type) : Type := N ⊕ (N × N)

private noncomputable def leftCornerR1 {T : Type*} (g : ContextFreeGrammar T) :
    Finset (ContextFreeRule T (LeftCornerNT g.NT)) := by
  classical
  exact (termPairs g).image fun p ↦ ⟨.inl p.1, [.terminal p.2]⟩

private noncomputable def leftCornerR2 {T : Type*} (g : ContextFreeGrammar T) [Fintype g.NT] :
    Finset (ContextFreeRule T (LeftCornerNT g.NT)) := by
  classical
  exact (Finset.univ ×ˢ termPairs g).image fun p ↦
    ⟨.inl p.1, [.terminal p.2.2, .nonterminal (.inr (p.1, p.2.1))]⟩

private noncomputable def leftCornerR3 {T : Type*} (g : ContextFreeGrammar T) :
    Finset (ContextFreeRule T (LeftCornerNT g.NT)) := by
  classical
  exact ((binTriples g ×ˢ termPairs g).filter fun p ↦ p.1.2.2 = p.2.1).image fun p ↦
    ⟨.inr (p.1.1, p.1.2.1), [.terminal p.2.2]⟩

private noncomputable def leftCornerR4 {T : Type*} (g : ContextFreeGrammar T) :
    Finset (ContextFreeRule T (LeftCornerNT g.NT)) := by
  classical
  exact (binTriples g ×ˢ termPairs g).image fun p ↦
    ⟨.inr (p.1.1, p.1.2.1), [.terminal p.2.2, .nonterminal (.inr (p.1.2.2, p.2.1))]⟩

private noncomputable def leftCornerR5 {T : Type*} (g : ContextFreeGrammar T) [Fintype g.NT] :
    Finset (ContextFreeRule T (LeftCornerNT g.NT)) := by
  classical
  exact ((Finset.univ ×ˢ (binTriples g ×ˢ termPairs g)).filter fun p ↦
      p.2.1.2.2 = p.2.2.1).image fun p ↦
    ⟨.inr (p.1, p.2.1.2.1), [.terminal p.2.2.2, .nonterminal (.inr (p.1, p.2.1.1))]⟩

private noncomputable def leftCornerR6 {T : Type*} (g : ContextFreeGrammar T) [Fintype g.NT] :
    Finset (ContextFreeRule T (LeftCornerNT g.NT)) := by
  classical
  exact (Finset.univ ×ˢ (binTriples g ×ˢ termPairs g)).image fun p ↦
    ⟨.inr (p.1, p.2.1.2.1),
      [.terminal p.2.2.2, .nonterminal (.inr (p.2.1.2.2, p.2.2.1)),
        .nonterminal (.inr (p.1, p.2.1.1))]⟩

@[reducible] private noncomputable def leftCornerGrammar {T : Type*} (g : ContextFreeGrammar T)
    [Fintype g.NT] : ContextFreeGrammar T where
  NT := LeftCornerNT g.NT
  initial := .inl g.initial
  rules := by
    classical
    exact leftCornerR1 g ∪ leftCornerR2 g ∪ leftCornerR3 g ∪
      leftCornerR4 g ∪ leftCornerR5 g ∪ leftCornerR6 g

private lemma leftCornerGrammar_isGreibachTwoNormalForm {T : Type*} (g : ContextFreeGrammar T)
    [Fintype g.NT] : (leftCornerGrammar g).IsGreibachTwoNormalForm := by
  classical
  intro r hr
  change r ∈ leftCornerR1 g ∪ leftCornerR2 g ∪ leftCornerR3 g ∪
    leftCornerR4 g ∪ leftCornerR5 g ∪ leftCornerR6 g at hr
  unfold leftCornerR1 leftCornerR2 leftCornerR3 leftCornerR4 leftCornerR5 leftCornerR6 at hr
  simp only [Finset.mem_union, Finset.mem_image] at hr
  rcases hr with (((((⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) |
      ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩)
  · exact ⟨p.2, Or.inl rfl⟩
  · exact ⟨p.2.2, Or.inr (Or.inl ⟨.inr (p.1, p.2.1), rfl⟩)⟩
  · exact ⟨p.2.2, Or.inl rfl⟩
  · exact ⟨p.2.2, Or.inr (Or.inl ⟨.inr (p.1.2.2, p.2.1), rfl⟩)⟩
  · exact ⟨p.2.2.2, Or.inr (Or.inl ⟨.inr (p.1, p.2.1.1), rfl⟩)⟩
  · exact ⟨p.2.2.2, Or.inr (Or.inr ⟨.inr (p.2.1.2.2, p.2.2.1), .inr (p.1, p.2.1.1), rfl⟩)⟩

private lemma mem_leftCorner_r1 {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    {A : g.NT} {a : T} (h : ⟨A, [.terminal a]⟩ ∈ g.rules) :
    (⟨.inl A, [.terminal a]⟩ : ContextFreeRule T (leftCornerGrammar g).NT) ∈
      (leftCornerGrammar g).rules := by
  classical
  change _ ∈ leftCornerR1 g ∪ _ ∪ _ ∪ _ ∪ _ ∪ _
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))))
  unfold leftCornerR1
  exact Finset.mem_image.mpr ⟨(A, a), (mem_termPairs_iff g A a).mpr h, rfl⟩

private lemma mem_leftCorner_r2 {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    (A : g.NT) {X : g.NT} {a : T} (h : ⟨X, [.terminal a]⟩ ∈ g.rules) :
    (⟨.inl A, [.terminal a, .nonterminal (.inr (A, X))]⟩ :
      ContextFreeRule T (leftCornerGrammar g).NT) ∈ (leftCornerGrammar g).rules := by
  classical
  change _ ∈ leftCornerR1 g ∪ leftCornerR2 g ∪ _ ∪ _ ∪ _ ∪ _
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))
  unfold leftCornerR2
  exact Finset.mem_image.mpr ⟨(A, X, a),
    Finset.mem_product.mpr ⟨Finset.mem_univ A, (mem_termPairs_iff g X a).mpr h⟩, rfl⟩

private lemma mem_leftCorner_r3 {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    {A X Y : g.NT} {a : T}
    (hbin : ⟨A, [.nonterminal X, .nonterminal Y]⟩ ∈ g.rules)
    (hterm : ⟨Y, [.terminal a]⟩ ∈ g.rules) :
    (⟨.inr (A, X), [.terminal a]⟩ : ContextFreeRule T (leftCornerGrammar g).NT) ∈
      (leftCornerGrammar g).rules := by
  classical
  change _ ∈ leftCornerR1 g ∪ leftCornerR2 g ∪ leftCornerR3 g ∪ _ ∪ _ ∪ _
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ ?_)))
  unfold leftCornerR3
  exact Finset.mem_image.mpr ⟨((A, X, Y), (Y, a)),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(mem_binTriples_iff g A X Y).mpr hbin, (mem_termPairs_iff g Y a).mpr hterm⟩, rfl⟩, rfl⟩

private lemma mem_leftCorner_r4 {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    {A X Y Z : g.NT} {a : T}
    (hbin : ⟨A, [.nonterminal X, .nonterminal Y]⟩ ∈ g.rules)
    (hterm : ⟨Z, [.terminal a]⟩ ∈ g.rules) :
    (⟨.inr (A, X), [.terminal a, .nonterminal (.inr (Y, Z))]⟩ :
      ContextFreeRule T (leftCornerGrammar g).NT) ∈ (leftCornerGrammar g).rules := by
  classical
  change _ ∈ leftCornerR1 g ∪ leftCornerR2 g ∪ leftCornerR3 g ∪ leftCornerR4 g ∪ _ ∪ _
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
  unfold leftCornerR4
  exact Finset.mem_image.mpr ⟨((A, X, Y), (Z, a)),
    Finset.mem_product.mpr
      ⟨(mem_binTriples_iff g A X Y).mpr hbin, (mem_termPairs_iff g Z a).mpr hterm⟩, rfl⟩

private lemma mem_leftCorner_r5 {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    (A : g.NT) {B X Y : g.NT} {a : T}
    (hbin : ⟨B, [.nonterminal X, .nonterminal Y]⟩ ∈ g.rules)
    (hterm : ⟨Y, [.terminal a]⟩ ∈ g.rules) :
    (⟨.inr (A, X), [.terminal a, .nonterminal (.inr (A, B))]⟩ :
      ContextFreeRule T (leftCornerGrammar g).NT) ∈ (leftCornerGrammar g).rules := by
  classical
  change _ ∈ leftCornerR1 g ∪ leftCornerR2 g ∪ leftCornerR3 g ∪ leftCornerR4 g ∪
    leftCornerR5 g ∪ _
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  unfold leftCornerR5
  exact Finset.mem_image.mpr ⟨(A, (B, X, Y), (Y, a)),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ A,
      Finset.mem_product.mpr ⟨(mem_binTriples_iff g B X Y).mpr hbin,
        (mem_termPairs_iff g Y a).mpr hterm⟩⟩, rfl⟩, rfl⟩

private lemma mem_leftCorner_r6 {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    (A : g.NT) {B X Y Z : g.NT} {a : T}
    (hbin : ⟨B, [.nonterminal X, .nonterminal Y]⟩ ∈ g.rules)
    (hterm : ⟨Z, [.terminal a]⟩ ∈ g.rules) :
    (⟨.inr (A, X), [.terminal a, .nonterminal (.inr (Y, Z)), .nonterminal (.inr (A, B))]⟩ :
      ContextFreeRule T (leftCornerGrammar g).NT) ∈ (leftCornerGrammar g).rules := by
  classical
  change _ ∈ leftCornerR1 g ∪ leftCornerR2 g ∪ leftCornerR3 g ∪ leftCornerR4 g ∪
    leftCornerR5 g ∪ leftCornerR6 g
  refine Finset.mem_union_right _ ?_
  unfold leftCornerR6
  exact Finset.mem_image.mpr ⟨(A, (B, X, Y), (Z, a)),
    Finset.mem_product.mpr ⟨Finset.mem_univ A,
      Finset.mem_product.mpr ⟨(mem_binTriples_iff g B X Y).mpr hbin,
        (mem_termPairs_iff g Z a).mpr hterm⟩⟩, rfl⟩

private lemma leftCorner_inl_inv {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    {A : g.NT} {w : List T} (hw : w ∈ (leftCornerGrammar g).languageAt (.inl A)) :
    (∃ a : T, ⟨A, [.terminal a]⟩ ∈ g.rules ∧ w = [a]) ∨
    (∃ (a : T) (X : g.NT) (w' : List T),
      ⟨X, [.terminal a]⟩ ∈ g.rules ∧ w = a :: w' ∧
        w' ∈ (leftCornerGrammar g).languageAt (.inr (A, X))) := by
  classical
  rcases derives_gnf2_inv (leftCornerGrammar_isGreibachTwoNormalForm g) hw with
    ⟨a, hr, rfl⟩ | ⟨a, P, w', hr, rfl, hw'⟩ | ⟨a, P, Q, u, v, hr, rfl, _, _⟩
  · change _ ∈ leftCornerR1 g ∪ leftCornerR2 g ∪ leftCornerR3 g ∪
      leftCornerR4 g ∪ leftCornerR5 g ∪ leftCornerR6 g at hr
    unfold leftCornerR1 leftCornerR2 leftCornerR3 leftCornerR4 leftCornerR5 leftCornerR6 at hr
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      ContextFreeRule.mk.injEq, Sum.inl.injEq, List.cons.injEq, Symbol.terminal.injEq,
      and_true, reduceCtorEq, false_and, and_false, exists_false, or_false] at hr
    obtain ⟨⟨A', a'⟩, hp, rfl, rfl⟩ := hr
    exact Or.inl ⟨a', (mem_termPairs_iff g A' a').mp hp, rfl⟩
  · change _ ∈ leftCornerR1 g ∪ leftCornerR2 g ∪ leftCornerR3 g ∪
      leftCornerR4 g ∪ leftCornerR5 g ∪ leftCornerR6 g at hr
    unfold leftCornerR1 leftCornerR2 leftCornerR3 leftCornerR4 leftCornerR5 leftCornerR6 at hr
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      ContextFreeRule.mk.injEq, Sum.inl.injEq, List.cons.injEq, Symbol.terminal.injEq,
      Symbol.nonterminal.injEq, and_true, reduceCtorEq, false_and, and_false, exists_false,
      or_false, false_or] at hr
    obtain ⟨⟨A', X, a'⟩, ⟨_, hp⟩, rfl, rfl, rfl⟩ := hr
    exact Or.inr ⟨a', X, w', (mem_termPairs_iff g X a').mp hp, rfl, hw'⟩
  · exfalso
    change _ ∈ leftCornerR1 g ∪ leftCornerR2 g ∪ leftCornerR3 g ∪
      leftCornerR4 g ∪ leftCornerR5 g ∪ leftCornerR6 g at hr
    unfold leftCornerR1 leftCornerR2 leftCornerR3 leftCornerR4 leftCornerR5 leftCornerR6 at hr
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      ContextFreeRule.mk.injEq, List.cons.injEq, reduceCtorEq, false_and, and_false,
      exists_false, or_false] at hr

private lemma leftCorner_inr_inv {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    {A X : g.NT} {w : List T} (hw : w ∈ (leftCornerGrammar g).languageAt (.inr (A, X))) :
    (∃ (a : T) (Y : g.NT),
      ⟨A, [.nonterminal X, .nonterminal Y]⟩ ∈ g.rules ∧ ⟨Y, [.terminal a]⟩ ∈ g.rules ∧ w = [a]) ∨
    (∃ (a : T) (Y Z : g.NT) (w' : List T),
      ⟨A, [.nonterminal X, .nonterminal Y]⟩ ∈ g.rules ∧ ⟨Z, [.terminal a]⟩ ∈ g.rules ∧
        w = a :: w' ∧ w' ∈ (leftCornerGrammar g).languageAt (.inr (Y, Z))) ∨
    (∃ (a : T) (B Y : g.NT) (w' : List T),
      ⟨B, [.nonterminal X, .nonterminal Y]⟩ ∈ g.rules ∧ ⟨Y, [.terminal a]⟩ ∈ g.rules ∧
        w = a :: w' ∧ w' ∈ (leftCornerGrammar g).languageAt (.inr (A, B))) ∨
    (∃ (a : T) (B Y Z : g.NT) (u v : List T),
      ⟨B, [.nonterminal X, .nonterminal Y]⟩ ∈ g.rules ∧ ⟨Z, [.terminal a]⟩ ∈ g.rules ∧
        w = a :: (u ++ v) ∧ u ∈ (leftCornerGrammar g).languageAt (.inr (Y, Z)) ∧
        v ∈ (leftCornerGrammar g).languageAt (.inr (A, B))) := by
  classical
  rcases derives_gnf2_inv (leftCornerGrammar_isGreibachTwoNormalForm g) hw with
    ⟨a, hr, rfl⟩ | ⟨a, P, w', hr, rfl, hw'⟩ | ⟨a, P, Q, u, v, hr, rfl, hu, hv⟩
  · change _ ∈ leftCornerR1 g ∪ leftCornerR2 g ∪ leftCornerR3 g ∪
      leftCornerR4 g ∪ leftCornerR5 g ∪ leftCornerR6 g at hr
    unfold leftCornerR1 leftCornerR2 leftCornerR3 leftCornerR4 leftCornerR5 leftCornerR6 at hr
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      ContextFreeRule.mk.injEq, Sum.inr.injEq, Prod.mk.injEq, List.cons.injEq,
      Symbol.terminal.injEq, and_true, reduceCtorEq, false_and, and_false, exists_false,
      or_false, false_or] at hr
    obtain ⟨⟨⟨A', X', Y⟩, ⟨Y', a'⟩⟩, ⟨⟨hbin, hterm⟩, hYY⟩, ⟨rfl, rfl⟩, rfl⟩ := hr
    dsimp only at hYY
    subst hYY
    exact Or.inl ⟨a', Y, (mem_binTriples_iff g A' X' Y).mp hbin,
      (mem_termPairs_iff g Y a').mp hterm, rfl⟩
  · change _ ∈ leftCornerR1 g ∪ leftCornerR2 g ∪ leftCornerR3 g ∪
      leftCornerR4 g ∪ leftCornerR5 g ∪ leftCornerR6 g at hr
    unfold leftCornerR1 leftCornerR2 leftCornerR3 leftCornerR4 leftCornerR5 leftCornerR6 at hr
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      ContextFreeRule.mk.injEq, Sum.inr.injEq, Prod.mk.injEq, List.cons.injEq,
      Symbol.terminal.injEq, Symbol.nonterminal.injEq, and_true, reduceCtorEq, false_and,
      and_false, exists_false, or_false, false_or] at hr
    rcases hr with ⟨⟨⟨A', X', Y⟩, ⟨Z, a'⟩⟩, ⟨hbin, hterm⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ |
        ⟨⟨A', ⟨B, X', Y⟩, ⟨Y', a'⟩⟩, ⟨⟨_, hbin, hterm⟩, hYY⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨a', Y, Z, w', (mem_binTriples_iff g A' X' Y).mp hbin,
        (mem_termPairs_iff g Z a').mp hterm, rfl, hw'⟩)
    · dsimp only at hYY
      subst hYY
      exact Or.inr (Or.inr (Or.inl ⟨a', B, Y, w', (mem_binTriples_iff g B X' Y).mp hbin,
        (mem_termPairs_iff g Y a').mp hterm, rfl, hw'⟩))
  · change _ ∈ leftCornerR1 g ∪ leftCornerR2 g ∪ leftCornerR3 g ∪
      leftCornerR4 g ∪ leftCornerR5 g ∪ leftCornerR6 g at hr
    unfold leftCornerR1 leftCornerR2 leftCornerR3 leftCornerR4 leftCornerR5 leftCornerR6 at hr
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      ContextFreeRule.mk.injEq, Sum.inr.injEq, Prod.mk.injEq, List.cons.injEq,
      Symbol.terminal.injEq, Symbol.nonterminal.injEq, and_true, reduceCtorEq,
      and_false, exists_false, or_false, false_or] at hr
    obtain ⟨⟨A', ⟨B, X', Y⟩, ⟨Z, a'⟩⟩, ⟨_, hbin, hterm⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := hr
    exact Or.inr (Or.inr (Or.inr ⟨a', B, Y, Z, u, v, (mem_binTriples_iff g B X' Y).mp hbin,
      (mem_termPairs_iff g Z a').mp hterm, rfl, hu, hv⟩))

private lemma leftCorner_sound_inr {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT] :
    ∀ (n : ℕ) {w : List T} {A X : g.NT},
      w.length ≤ n → w ∈ (leftCornerGrammar g).languageAt (.inr (A, X)) →
        g.Derives [.nonterminal A] (.nonterminal X :: w.map .terminal) := by
  intro n
  induction n with
  | zero =>
    intro w A X hlen hw
    have hnil : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst hnil
    exact ((leftCornerGrammar_isGreibachTwoNormalForm g).isGreibachNormalForm.nil_notMem_languageAt
      (.inr (A, X)) hw).elim
  | succ n ih =>
    intro w A X hlen hw
    rcases leftCorner_inr_inv hw with
      ⟨a, Y, hbin, hterm, rfl⟩ |
      ⟨a, Y, Z, w', hbin, hterm, rfl, hw'⟩ |
      ⟨a, B, Y, w', hbin, hterm, rfl, hw'⟩ |
      ⟨a, B, Y, Z, u, v, hbin, hterm, rfl, hu, hv⟩
    · exact (derives_of_rule hbin).trans ((derives_of_rule hterm).append_left [.nonterminal X])
    · have hlen' : w'.length ≤ n := by simp only [List.length_cons] at hlen; omega
      have hY : g.Derives [.nonterminal Y] (.nonterminal Z :: w'.map .terminal) := ih hlen' hw'
      have hZ : g.Derives ([.nonterminal Z] ++ w'.map .terminal)
          ([.terminal a] ++ w'.map .terminal) := (derives_of_rule hterm).append_right _
      simpa using (derives_of_rule hbin).trans ((hY.trans hZ).append_left [.nonterminal X])
    · have hlen' : w'.length ≤ n := by simp only [List.length_cons] at hlen; omega
      have hA : g.Derives [.nonterminal A] ([.nonterminal B] ++ w'.map .terminal) := ih hlen' hw'
      have hB : g.Derives [.nonterminal B] [.nonterminal X, .terminal a] :=
        (derives_of_rule hbin).trans ((derives_of_rule hterm).append_left [.nonterminal X])
      simpa using hA.trans (hB.append_right (w'.map .terminal))
    · have hlen_u : u.length ≤ n := by
        simp only [List.length_cons, List.length_append] at hlen; omega
      have hlen_v : v.length ≤ n := by
        simp only [List.length_cons, List.length_append] at hlen; omega
      have hY : g.Derives [.nonterminal Y] (.nonterminal Z :: u.map .terminal) := ih hlen_u hu
      have hZ : g.Derives ([.nonterminal Z] ++ u.map .terminal)
          ([.terminal a] ++ u.map .terminal) := (derives_of_rule hterm).append_right _
      have hB : g.Derives [.nonterminal B] ([.nonterminal X] ++ (a :: u).map .terminal) :=
        (derives_of_rule hbin).trans ((hY.trans hZ).append_left [.nonterminal X])
      have hA : g.Derives [.nonterminal A] ([.nonterminal B] ++ v.map .terminal) := ih hlen_v hv
      simpa [List.map_append] using hA.trans (hB.append_right (v.map .terminal))

private lemma leftCorner_sound_inl {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    {A : g.NT} {w : List T} (hw : w ∈ (leftCornerGrammar g).languageAt (.inl A)) :
    w ∈ g.languageAt A := by
  rw [mem_languageAt_iff]
  rcases leftCorner_inl_inv hw with ⟨a, hterm, rfl⟩ | ⟨a, X, w', hterm, rfl, hw'⟩
  · simpa using derives_of_rule hterm
  · have hA := leftCorner_sound_inr w'.length le_rfl hw'
    have hX : g.Derives ([.nonterminal X] ++ w'.map .terminal)
        ([.terminal a] ++ w'.map .terminal) := (derives_of_rule hterm).append_right _
    simpa using hA.trans hX

private lemma leftCorner_inr_trans {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT] :
    ∀ (n : ℕ) {v u : List T} {A B Z : g.NT},
      v.length ≤ n →
      v ∈ (leftCornerGrammar g).languageAt (.inr (B, Z)) →
      u ∈ (leftCornerGrammar g).languageAt (.inr (A, B)) →
      v ++ u ∈ (leftCornerGrammar g).languageAt (.inr (A, Z)) := by
  intro n
  induction n with
  | zero =>
    intro v u A B Z hlen hv
    have hnil : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst hnil
    exact ((leftCornerGrammar_isGreibachTwoNormalForm g).isGreibachNormalForm.nil_notMem_languageAt
      (.inr (B, Z)) hv).elim
  | succ n ih =>
    intro v u A B Z hlen hv hu
    rcases leftCorner_inr_inv hv with
      ⟨a, Y, hbin, hterm, rfl⟩ |
      ⟨a, Y, W, v₁, hbin, hterm, rfl, hv₁⟩ |
      ⟨a, B', Y, v₁, hbin, hterm, rfl, hv₁⟩ |
      ⟨a, B', Y, W, v₁, v₂, hbin, hterm, rfl, hv₁, hv₂⟩
    · simpa using mem_languageAt_of_gnf2 (mem_leftCorner_r5 A hbin hterm) hu
    · simpa using mem_languageAt_of_gnf3 (mem_leftCorner_r6 A hbin hterm) hv₁ hu
    · have hlen₁ : v₁.length ≤ n := by simp only [List.length_cons] at hlen; omega
      simpa using mem_languageAt_of_gnf2 (mem_leftCorner_r5 A hbin hterm) (ih hlen₁ hv₁ hu)
    · have hlen₂ : v₂.length ≤ n := by
        simp only [List.length_cons, List.length_append] at hlen; omega
      simpa [List.append_assoc] using mem_languageAt_of_gnf3 (mem_leftCorner_r6 A hbin hterm)
        hv₁ (ih hlen₂ hv₂ hu)

private lemma leftCorner_complete_aux {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    (hg : g.IsCNF) :
    ∀ (n : ℕ) {A : g.NT} {w : List T} (t : g.ParseTree (.nonterminal A) w),
      t.size ≤ n →
      ∃ (a : T) (w' : List T), w = a :: w' ∧
        ((w' = [] ∧ ⟨A, [.terminal a]⟩ ∈ g.rules) ∨
         ∃ Z : g.NT, ⟨Z, [.terminal a]⟩ ∈ g.rules ∧
           w' ∈ (leftCornerGrammar g).languageAt (.inr (A, Z))) := by
  intro n
  induction n with
  | zero =>
    intro A w t hsz
    have := t.size_pos
    omega
  | succ n ih =>
    intro A w t hsz
    cases t with
    | node r hr f =>
      have hfsz : f.size ≤ n := by simp only [ParseTree.size_node] at hsz; omega
      rcases hg r hr with ⟨a, hout⟩ | ⟨B, C, hout⟩
      · have hr_term : ⟨r.input, [.terminal a]⟩ ∈ g.rules := rule_mem_of_output_eq hr hout
        exact ⟨a, [], yield_eq_singleton_of_forest_terminal f hout, Or.inl ⟨rfl, hr_term⟩⟩
      · have hr_bin : ⟨r.input, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules :=
          rule_mem_of_output_eq hr hout
        obtain ⟨u, v, t₁, t₂, rfl, ht₁_sz, ht₂_sz⟩ := forest_binary_elim f hout hfsz
        obtain ⟨a, u', hu_eq, hu_case⟩ := ih t₁ ht₁_sz
        obtain ⟨b, v', hv_eq, hv_case⟩ := ih t₂ ht₂_sz
        -- Step 1: Express the right child's yield `v` under `.inr (r.input, B)`.
        have hv_inr : v ∈ (leftCornerGrammar g).languageAt (.inr (r.input, B)) := by
          rw [hv_eq]
          rcases hv_case with ⟨rfl, hC⟩ | ⟨Z₂, hZ₂, hv'⟩
          · exact mem_languageAt_of_terminal_rule (mem_leftCorner_r3 hr_bin hC)
          · exact mem_languageAt_of_gnf2 (mem_leftCorner_r4 hr_bin hZ₂) hv'
        -- Step 2: Combine with the left child's yield `u = a :: u'` via pair transitivity.
        rcases hu_case with ⟨rfl, hB⟩ | ⟨Z₁, hZ₁, hu'⟩
        · exact ⟨a, v, by simp [hu_eq], Or.inr ⟨B, hB, hv_inr⟩⟩
        · exact ⟨a, u' ++ v, by simp [hu_eq], Or.inr ⟨Z₁, hZ₁,
            leftCorner_inr_trans u'.length le_rfl hu' hv_inr⟩⟩

private lemma leftCorner_complete {T : Type*} {g : ContextFreeGrammar T} [Fintype g.NT]
    (hg : g.IsCNF) {A : g.NT} {w : List T} (hw : w ∈ g.languageAt A) :
    w ∈ (leftCornerGrammar g).languageAt (.inl A) := by
  obtain ⟨t⟩ := derives_singleton_iff_nonempty_parseTree.mp ((mem_languageAt_iff g A w).mp hw)
  obtain ⟨a, w', rfl, ⟨rfl, hA⟩ | ⟨Z, hZ, hw'⟩⟩ := leftCorner_complete_aux hg t.size t le_rfl
  · exact mem_languageAt_of_terminal_rule (mem_leftCorner_r1 hA)
  · exact mem_languageAt_of_gnf2 (mem_leftCorner_r2 A hZ) hw'

/-- Every context-free grammar in strict Chomsky normal form admits an equivalent grammar in
Greibach 2-normal form with finitely many nonterminals (via the Rosenkrantz / Blum--Koch
left-corner transformation). -/
theorem exists_isGreibachTwoNormalForm_of_isCNF {T : Type*} {g : ContextFreeGrammar T}
    (hg : g.IsCNF) :
    ∃ g' : ContextFreeGrammar T,
      Nonempty (Fintype g'.NT) ∧ g'.IsGreibachTwoNormalForm ∧ g'.language = g.language := by
  let g₀ := g.shrinkNT
  have hg₀ : g₀.IsCNF := shrinkNT_isCNF hg
  have hlang₀ : g₀.language = g.language := shrinkNT_language g
  let _ : Fintype g₀.NT := (inferInstance : Fintype (UsedNT g))
  let g' := leftCornerGrammar g₀
  refine ⟨g', ⟨(inferInstance : Fintype (LeftCornerNT g₀.NT))⟩,
    leftCornerGrammar_isGreibachTwoNormalForm g₀, ?_⟩
  rw [← hlang₀]
  ext w
  rw [language_eq_languageAt_initial, language_eq_languageAt_initial]
  exact ⟨leftCorner_sound_inl, leftCorner_complete hg₀⟩

end LeftCornerTransform

section Witnesses

/-- Concrete 2-nonterminal Greibach 2-normal form grammar over `Bool` generating
`{ falseⁿ trueⁿ | n ≥ 1 }`: `0 → false 1 | false 0 1`, `1 → true`. -/
@[expose, reducible] def sampleGNFGrammar : ContextFreeGrammar Bool where
  NT := Fin 2
  initial := 0
  rules :=
    { ⟨0, [.terminal false, .nonterminal 1]⟩,
      ⟨0, [.terminal false, .nonterminal 0, .nonterminal 1]⟩,
      ⟨1, [.terminal true]⟩ }

/-- `sampleGNFGrammar` is in Greibach 2-normal form. -/
theorem sampleGNFGrammar_isGreibachTwoNormalForm : sampleGNFGrammar.IsGreibachTwoNormalForm := by
  intro r hr
  dsimp only [sampleGNFGrammar] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨false, Or.inr (Or.inl ⟨1, rfl⟩)⟩
  · exact ⟨false, Or.inr (Or.inr ⟨0, 1, rfl⟩)⟩
  · exact ⟨true, Or.inl rfl⟩

/-- `sampleGNFGrammar` is in Greibach normal form. -/
theorem sampleGNFGrammar_isGreibachNormalForm : sampleGNFGrammar.IsGreibachNormalForm :=
  sampleGNFGrammar_isGreibachTwoNormalForm.isGreibachNormalForm

/-- Non-vacuity witness: `[false, false, true, true]` is generated by `sampleGNFGrammar`,
exercising all three Greibach 2-normal form production shapes. -/
theorem sampleGNFGrammar_mem : [false, false, true, true] ∈ sampleGNFGrammar.language := by
  rw [language_eq_languageAt_initial]
  have hr1 : (⟨1, [.terminal true]⟩ : ContextFreeRule Bool (Fin 2)) ∈
      sampleGNFGrammar.rules := by simp [sampleGNFGrammar]
  have hr2 : (⟨0, [.terminal false, .nonterminal 1]⟩ :
      ContextFreeRule Bool (Fin 2)) ∈ sampleGNFGrammar.rules := by simp [sampleGNFGrammar]
  have hr3 : (⟨0, [.terminal false, .nonterminal 0, .nonterminal 1]⟩ :
      ContextFreeRule Bool (Fin 2)) ∈ sampleGNFGrammar.rules := by simp [sampleGNFGrammar]
  have h1 : [true] ∈ sampleGNFGrammar.languageAt (1 : Fin 2) :=
    mem_languageAt_of_terminal_rule hr1
  have h2 : [false, true] ∈ sampleGNFGrammar.languageAt (0 : Fin 2) :=
    mem_languageAt_of_gnf2 hr2 h1
  exact mem_languageAt_of_gnf3 hr3 h2 h1

/-- `sampleGNFGrammar` does not generate the empty word. -/
theorem sampleGNFGrammar_nil_notMem : [] ∉ sampleGNFGrammar.language :=
  sampleGNFGrammar_isGreibachNormalForm.nil_notMem_language

end Witnesses

end ContextFreeGrammar

namespace Language

open ContextFreeGrammar

section NormalFormTheorems

/-- Every context-free language not containing the empty word is generated by a grammar in strict
Chomsky normal form with finitely many nonterminals. -/
theorem IsContextFree.exists_CNF_fintype {T : Type*} {L : Language T}
    (hL : L.IsContextFree) (hne : [] ∉ L) :
    ∃ g : ContextFreeGrammar T, Nonempty (Fintype g.NT) ∧ g.IsCNF ∧ g.language = L := by
  obtain ⟨g₀, hweak, rfl⟩ := hL.exists_weakCNF
  exact exists_isCNF_of_isWeakCNF hweak hne

/-- Every context-free language not containing the empty word is generated by a grammar in strict
Chomsky normal form. -/
theorem IsContextFree.exists_CNF {T : Type*} {L : Language T}
    (hL : L.IsContextFree) (hne : [] ∉ L) :
    ∃ g : ContextFreeGrammar T, g.IsCNF ∧ g.language = L := by
  obtain ⟨g, _, hcnf, hlang⟩ := hL.exists_CNF_fintype hne
  exact ⟨g, hcnf, hlang⟩

/-- Every context-free language not containing the empty word is generated by a grammar in
Greibach 2-normal form with finitely many nonterminals. -/
theorem IsContextFree.exists_greibachTwoNormalForm_fintype {T : Type*} {L : Language T}
    (hL : L.IsContextFree) (hne : [] ∉ L) :
    ∃ g : ContextFreeGrammar T,
      Nonempty (Fintype g.NT) ∧ g.IsGreibachTwoNormalForm ∧ g.language = L := by
  obtain ⟨g₀, _, hcnf, rfl⟩ := hL.exists_CNF_fintype hne
  exact exists_isGreibachTwoNormalForm_of_isCNF hcnf

/-- Every context-free language not containing the empty word is generated by a grammar in
Greibach normal form with finitely many nonterminals. -/
theorem IsContextFree.exists_greibachNormalForm_fintype {T : Type*} {L : Language T}
    (hL : L.IsContextFree) (hne : [] ∉ L) :
    ∃ g : ContextFreeGrammar T,
      Nonempty (Fintype g.NT) ∧ g.IsGreibachNormalForm ∧ g.language = L := by
  obtain ⟨g, hfin, h2gnf, hlang⟩ := hL.exists_greibachTwoNormalForm_fintype hne
  exact ⟨g, hfin, h2gnf.isGreibachNormalForm, hlang⟩

/-- Every context-free language not containing the empty word is generated by a grammar in
Greibach normal form. -/
theorem IsContextFree.exists_greibachNormalForm {T : Type*} {L : Language T}
    (hL : L.IsContextFree) (hne : [] ∉ L) :
    ∃ g : ContextFreeGrammar T, g.IsGreibachNormalForm ∧ g.language = L := by
  obtain ⟨g, _, hgnf, hlang⟩ := hL.exists_greibachNormalForm_fintype hne
  exact ⟨g, hgnf, hlang⟩

/-- Sharpness of the empty-word exclusion: no language containing the empty word can be generated
by a grammar in Greibach normal form. -/
theorem not_exists_greibachNormalForm_of_nil_mem {T : Type*} {L : Language T} (h : [] ∈ L) :
    ¬ ∃ g : ContextFreeGrammar T, g.IsGreibachNormalForm ∧ g.language = L := by
  rintro ⟨g, hg, rfl⟩
  exact hg.nil_notMem_language h

/-- Concrete sharpness witness: the singleton empty-word language `{[]}` over `Bool` is
context-free but admits no grammar in Greibach normal form. -/
theorem exists_isContextFree_not_greibachNormalForm :
    ∃ L : Language Bool, L.IsContextFree ∧
      ¬ ∃ g : ContextFreeGrammar Bool, g.IsGreibachNormalForm ∧ g.language = L := by
  let g₀ : ContextFreeGrammar Bool :=
    { NT := Unit
      initial := ()
      rules := {⟨(), []⟩} }
  refine ⟨g₀.language, ⟨g₀, rfl⟩, not_exists_greibachNormalForm_of_nil_mem ?_⟩
  rw [language_eq_languageAt_initial]
  exact nil_mem_languageAt_of_rule (g := g₀) (Finset.mem_singleton_self _)

end NormalFormTheorems

end Language
