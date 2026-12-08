module

public import PaperLib.Computability.AutomaticSequence.SparseDichotomy
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Nat.Find

/-!
# Regular Languages of Polynomial Growth (Szilard–Yu–Zhuang–Salomaa Theorem)

Develops the structural characterization of regular languages of polynomial growth due to
Szilard, Yu, Zhuang, and Salomaa (1992, Theorem 3) on top of Mathlib's `RegularExpression`,
`Language`, and `DFA` and `DFA.HasCycleBranching` / `DFA.trimmedStates` / `DFA.CanReach` from
`PaperLib.Computability.AutomaticSequence.SparseDichotomy`:

1. **Word expressions and star-chains (`RegularExpression.word`, `RegularExpression.starChain`,
   `Language.starChain`)**: explicit regular expressions representing single words and finite
   alternating products `v₀ (w₁)∗ v₁ ⋯ (wₘ)∗ vₘ`, together with `@[simp, grind =]` unfolding rules
   and exact word-membership characterizations (`Language.mem_starChain_nil_iff`,
   `Language.mem_starChain_cons_iff`).
2. **Polynomial-growth languages (`Language.HasPolyGrowth`)**: languages whose length-`n` slices
   `{w : List α | w.length = n ∧ w ∈ L}` are finite with cardinality bounded by `C * (n + 1) ^ c`,
   with closure under inclusion (over any alphabet), language union (`+`, `⊔`), finite
   `Finset.sup`, and finite unions, together with the asymptotic equivalences
   `Language.hasPolyGrowth_iff_finite_and_isBigO` and (over finite alphabets)
   `Language.hasPolyGrowth_iff_isBigO` to `=O[Filter.atTop]` on `fun n : ℕ ↦ ((n : ℝ) + 1) ^ c`,
   and `Language.not_hasPolyGrowth_top` over infinite alphabets.
3. **Star-chain decomposition without cycle branching
   (`DFA.accepts_eq_iUnion_starChain_of_not_hasCycleBranching`)**: when a finite-state `DFA` over a
   finite alphabet has no cycle branching, length-uniqueness of paths returning to each trimmed
   state forces return paths to cycle along a single shortest loop word, and induction on the
   number of reachable trimmed states expresses `D.accepts` as a finite union of
   `Language.starChain` languages.
4. **Polynomial growth of star-chains and the Szilard–Yu–Zhuang–Salomaa characterization**:
   combinatorial slice bound `Language.ncard_starChain_length_eq_le` (`≤ (n + 1) ^ segs.length`),
   `Language.hasPolyGrowth_starChain`, the DFA dichotomy
   `DFA.hasPolyGrowth_accepts_iff_not_hasCycleBranching`, the main equivalence
   `Language.IsRegular.hasPolyGrowth_iff_exists_finset_starChain`, and concrete positive and
   negative witnesses.

## Main declarations

- `RegularExpression.word`, `RegularExpression.word_def`, `RegularExpression.word_nil`,
  `RegularExpression.word_cons`, `RegularExpression.matches'_word`,
  `RegularExpression.matches'_word_star`.
- `RegularExpression.starChain`, `RegularExpression.starChain_def`,
  `RegularExpression.starChain_nil`, `RegularExpression.starChain_cons`.
- `Language.starChain`, `Language.starChain_def`, `Language.starChain_nil`,
  `Language.starChain_cons`, `Language.mem_starChain_nil_iff`,
  `Language.mem_starChain_cons_iff`, `Language.singleton_mul_starChain`.
- `Language.HasPolyGrowth`, `Language.hasPolyGrowth_def`, `Language.hasPolyGrowth_iff`,
  `Language.hasPolyGrowth_iff_of_finite`, `Language.HasPolyGrowth.finite_slice`,
  `Language.hasPolyGrowth_zero`, `Language.hasPolyGrowth_bot`, `Language.hasPolyGrowth_one`,
  `Language.hasPolyGrowth_singleton`, `Language.HasPolyGrowth.of_finite`,
  `Language.HasPolyGrowth.mono`, `Language.HasPolyGrowth.add`, `Language.HasPolyGrowth.sup`,
  `Language.HasPolyGrowth.finset_sup`, `Language.HasPolyGrowth.biUnion`,
  `Language.hasPolyGrowth_iff_finite_and_isBigO`, `Language.hasPolyGrowth_iff_isBigO`,
  `Language.not_hasPolyGrowth_top`.
- `DFA.accepts_eq_iUnion_starChain_of_not_hasCycleBranching`,
  `DFA.hasPolyGrowth_accepts_iff_not_hasCycleBranching`.
- `Language.ncard_starChain_length_eq_le`, `Language.hasPolyGrowth_starChain`,
  `Language.IsRegular.hasPolyGrowth_iff_exists_finset_starChain`.
- `Language.hasPolyGrowth_starChain_example`, `Language.mem_starChain_example_replicate`,
  `DFA.twoPairsStarDFA`, `Language.isRegular_kstar_two_pairs`,
  `Language.not_hasPolyGrowth_kstar_two_pairs`,
  `Language.not_exists_finset_starChain_kstar_two_pairs`.
-/

@[expose] public section

open scoped Computability

private lemma ncard_finset_biUnion_le {β γ : Type*} (s : Finset β) (F : β → Set γ) :
    (⋃ x ∈ s, F x).ncard ≤ ∑ x ∈ s, (F x).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hx]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma finite_list_length_eq {α : Type*} [Finite α] (n : ℕ) :
    {w : List α | w.length = n}.Finite := by
  classical
  have hfin := Fintype.ofFinite α
  refine (Finset.univ.image (List.ofFn : (Fin n → α) → List α)).finite_toSet.subset ?_
  intro w hw
  rw [Set.mem_ofPred_eq] at hw
  subst hw
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨fun i ↦ w[i], Finset.mem_univ _, List.ofFn_get w⟩)

private lemma sq_lt_two_pow_of_five_le : ∀ m : ℕ, 5 ≤ m → m ^ 2 < 2 ^ m
  | 0, hm | 1, hm | 2, hm | 3, hm | 4, hm => by omega
  | 5, _ => by decide
  | m + 6, _ => by
    have ih := sq_lt_two_pow_of_five_le (m + 5) (by omega)
    have h2m : 2 * (m + 5) + 1 ≤ (m + 5) * (m + 5) :=
      (by omega : 2 * (m + 5) + 1 ≤ 3 * (m + 5)).trans (Nat.mul_le_mul_right _ (by omega))
    calc
      (m + 6) ^ 2 = (m + 5) * (m + 5) + (2 * (m + 5) + 1) := by
          rw [sq, show m + 6 = (m + 5) + 1 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      _ ≤ (m + 5) * (m + 5) + (m + 5) * (m + 5) := Nat.add_le_add_left h2m _
      _ = 2 * (m + 5) ^ 2 := by rw [sq, Nat.two_mul]
      _ < 2 * 2 ^ (m + 5) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (m + 6) := by conv_rhs => rw [Nat.pow_succ, Nat.mul_comm]

private lemma exists_mul_succ_pow_lt_two_pow (A c : ℕ) :
    ∃ r : ℕ, A * (r + 1) ^ c < 2 ^ r := by
  let B := A * 2 ^ c
  let m := max 5 (B + c + 1)
  have hsq : m ^ 2 < 2 ^ m := sq_lt_two_pow_of_five_le m (le_max_left 5 _)
  have hBm : B < 2 ^ m := by
    have hm1 : B < m := by omega
    have hm2 : m ≤ m ^ 2 := by rw [sq]; exact Nat.le_mul_self m
    omega
  have hmc : m * (c + 1) < 2 ^ m := by
    have hmle : m * (c + 1) ≤ m * m := Nat.mul_le_mul_left m (by omega)
    rw [← sq m] at hmle
    omega
  have hrpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  refine ⟨2 ^ m, ?_⟩
  calc
    A * (2 ^ m + 1) ^ c ≤ A * (2 * 2 ^ m) ^ c :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) c)
    _ = B * (2 ^ m) ^ c := by rw [Nat.mul_pow]; ring
    _ < 2 ^ m * (2 ^ m) ^ c :=
      Nat.mul_lt_mul_of_pos_right hBm (Nat.pow_pos (Nat.pow_pos (by decide)))
    _ = 2 ^ (m * (c + 1)) := by
      rw [← pow_mul, ← pow_add, Nat.add_comm m (m * c),
        show m * c + m = m * (c + 1) by rw [Nat.mul_add, Nat.mul_one]]
    _ < 2 ^ (2 ^ m) := Nat.pow_lt_pow_right (by decide) hmc

section WordAndStarChain

namespace RegularExpression

/-- Regular expression matching a single literal word `u : List α`. -/
def word {α : Type*} : List α → RegularExpression α
  | [] => 1
  | a :: u => .char a * word u

/-- Definitional unfolding of `RegularExpression.word`. -/
theorem word_def {α : Type*} (u : List α) :
    word u = match u with | [] => 1 | a :: t => .char a * word t := by
  cases u <;> rfl

/-- `RegularExpression.word []` evaluates to `1`. -/
@[simp, grind =]
theorem word_nil {α : Type*} : word ([] : List α) = 1 :=
  rfl

/-- Cons step for `RegularExpression.word`. -/
@[simp, grind =]
theorem word_cons {α : Type*} (a : α) (u : List α) : word (a :: u) = .char a * word u :=
  rfl

/-- The language matched by `RegularExpression.word u` is the singleton `{u}`. -/
@[simp, grind =]
theorem matches'_word {α : Type*} (u : List α) : (word u).matches' = {u} := by
  induction u with
  | nil =>
    rw [word_nil, matches'_epsilon, Language.one_def]
    rfl
  | cons a u ih =>
    rw [word_cons, matches'_mul, matches'_char, ih]
    ext w
    rw [Language.mem_mul]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      have hx' : x = [a] := hx
      have hy' : y = u := hy
      subst hx' hy'
      rfl
    · intro hw
      have hw' : w = a :: u := hw
      subst hw'
      exact ⟨[a], Set.mem_singleton _, u, Set.mem_singleton _, rfl⟩

/-- The language matched by `(RegularExpression.word u).star` is `({u} : Language α)∗`. -/
theorem matches'_word_star {α : Type*} (u : List α) :
    ((word u).star).matches' = ({u} : Language α)∗ := by
  simp

/-- Regular expression for a star-chain `v₀ (w₁)∗ v₁ ⋯ (wₘ)∗ vₘ`. -/
def starChain {α : Type*} (v₀ : List α) : List (List α × List α) → RegularExpression α
  | [] => word v₀
  | (w, v) :: segs => word v₀ * (word w).star * starChain v segs

/-- Definitional unfolding of `RegularExpression.starChain`. -/
theorem starChain_def {α : Type*} (v₀ : List α) (segs : List (List α × List α)) :
    starChain v₀ segs =
      match segs with
      | [] => word v₀
      | (w, v) :: rest => word v₀ * (word w).star * starChain v rest := by
  cases segs <;> rfl

/-- Base case of `RegularExpression.starChain` on `[]`. -/
@[simp, grind =]
theorem starChain_nil {α : Type*} (v₀ : List α) : starChain v₀ [] = word v₀ :=
  rfl

/-- Cons step of `RegularExpression.starChain`. -/
@[simp, grind =]
theorem starChain_cons {α : Type*} (v₀ w v : List α) (segs : List (List α × List α)) :
    starChain v₀ ((w, v) :: segs) = word v₀ * (word w).star * starChain v segs :=
  rfl

end RegularExpression

namespace Language

private lemma mem_singleton_language {α : Type*} (a b : List α) :
    a ∈ ({b} : Language α) ↔ a = b :=
  Set.mem_singleton_iff

private lemma mem_pair_language_iff {α : Type*} (a b x : List α) :
    x ∈ ({a, b} : Language α) ↔ x = a ∨ x = b := by
  change x ∈ ({a, b} : Set (List α)) ↔ x = a ∨ x = b
  simp

/-- The star-chain language `(RegularExpression.starChain v₀ segs).matches'`. -/
def starChain {α : Type*} (v₀ : List α) (segs : List (List α × List α)) : Language α :=
  (RegularExpression.starChain v₀ segs).matches'

/-- Definitional unfolding of `Language.starChain`. -/
theorem starChain_def {α : Type*} (v₀ : List α) (segs : List (List α × List α)) :
    Language.starChain v₀ segs = (RegularExpression.starChain v₀ segs).matches' :=
  rfl

/-- Base case of `Language.starChain` on `[]`. -/
@[simp, grind =]
theorem starChain_nil {α : Type*} (v₀ : List α) : Language.starChain v₀ [] = {v₀} := by
  simp [starChain_def]

/-- Cons step of `Language.starChain`. -/
@[simp, grind =]
theorem starChain_cons {α : Type*} (v₀ w v : List α) (segs : List (List α × List α)) :
    Language.starChain v₀ ((w, v) :: segs) =
      {v₀} * ({w} : Language α)∗ * Language.starChain v segs := by
  simp [starChain_def]

/-- Membership characterization for `Language.starChain v₀ []`. -/
theorem mem_starChain_nil_iff {α : Type*} (v₀ w : List α) :
    w ∈ Language.starChain v₀ [] ↔ w = v₀ := by
  rw [starChain_nil]
  exact mem_singleton_language w v₀

private lemma mem_kstar_singleton_iff {α : Type*} (w₁ x : List α) :
    x ∈ ({w₁} : Language α)∗ ↔ ∃ n : ℕ, x = (List.replicate n w₁).flatten := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, ?_⟩
    congr 1
    exact List.eq_replicate_iff.mpr ⟨rfl, fun y hy ↦ (mem_singleton_language y w₁).mp (hL y hy)⟩
  · rintro ⟨n, rfl⟩
    refine ⟨List.replicate n w₁, rfl, fun y hy ↦ ?_⟩
    exact (mem_singleton_language y w₁).mpr (List.mem_replicate.mp hy).2

/-- Membership characterization for `Language.starChain v₀ ((w₁, v₁) :: segs)`. -/
theorem mem_starChain_cons_iff {α : Type*} (v₀ w₁ v₁ : List α)
    (segs : List (List α × List α)) (w : List α) :
    w ∈ Language.starChain v₀ ((w₁, v₁) :: segs) ↔
      ∃ n : ℕ, ∃ u ∈ Language.starChain v₁ segs,
        w = v₀ ++ (List.replicate n w₁).flatten ++ u := by
  rw [starChain_cons, Language.mem_mul]
  constructor
  · rintro ⟨p, hp, u, hu, rfl⟩
    rw [Language.mem_mul] at hp
    rcases hp with ⟨a, ha, b, hb, rfl⟩
    rw [mem_singleton_language] at ha
    subst ha
    obtain ⟨n, rfl⟩ := (mem_kstar_singleton_iff w₁ b).mp hb
    exact ⟨n, u, hu, rfl⟩
  · rintro ⟨n, u, hu, rfl⟩
    refine ⟨v₀ ++ (List.replicate n w₁).flatten, ?_, u, hu, rfl⟩
    exact Language.append_mem_mul ((mem_singleton_language v₀ v₀).mpr rfl)
      ((mem_kstar_singleton_iff w₁ _).mpr ⟨n, rfl⟩)

/-- Left-concatenating a singleton word `{x}` into a `Language.starChain`. -/
theorem singleton_mul_starChain {α : Type*} (x v₀ : List α)
    (segs : List (List α × List α)) :
    ({x} : Language α) * Language.starChain v₀ segs = Language.starChain (x ++ v₀) segs := by
  have hsing : ∀ a b : List α, ({a} : Language α) * {b} = {a ++ b} := fun a b ↦ by
    ext z
    simp [Language.mem_mul, mem_singleton_language, eq_comm]
  cases segs with
  | nil => simp [hsing]
  | cons p rest =>
    rcases p with ⟨w, v⟩
    rw [starChain_cons, starChain_cons, ← mul_assoc, ← mul_assoc, hsing]

private lemma starChain_nil_singleton {α : Type*} (w v : List α) :
    Language.starChain [] [(w, v)] = ({w} : Language α)∗ * {v} := by
  have h1 : ({([] : List α)} : Language α) = 1 := rfl
  rw [starChain_cons, starChain_nil, h1, one_mul]

end Language

end WordAndStarChain

section PolyGrowth

namespace Language

/-- A language `L : Language α` has polynomial growth (`Language.HasPolyGrowth`) if there exist
`C, c : ℕ` such that for every `n : ℕ`, the length-`n` slice `{w : List α | w.length = n ∧ w ∈ L}`
is finite and has cardinality at most `C * (n + 1) ^ c`. -/
def HasPolyGrowth {α : Type*} (L : Language α) : Prop :=
  ∃ C c : ℕ, ∀ n : ℕ,
    {w : List α | w.length = n ∧ w ∈ L}.Finite ∧
      {w : List α | w.length = n ∧ w ∈ L}.ncard ≤ C * (n + 1) ^ c

/-- Definitional unfolding of `Language.HasPolyGrowth`. -/
theorem hasPolyGrowth_def {α : Type*} (L : Language α) :
    L.HasPolyGrowth =
      (∃ C c : ℕ, ∀ n : ℕ,
        {w : List α | w.length = n ∧ w ∈ L}.Finite ∧
          {w : List α | w.length = n ∧ w ∈ L}.ncard ≤ C * (n + 1) ^ c) :=
  rfl

/-- Characterization of `Language.HasPolyGrowth`. -/
theorem hasPolyGrowth_iff {α : Type*} (L : Language α) :
    L.HasPolyGrowth ↔
      ∃ C c : ℕ, ∀ n : ℕ,
        {w : List α | w.length = n ∧ w ∈ L}.Finite ∧
          {w : List α | w.length = n ∧ w ∈ L}.ncard ≤ C * (n + 1) ^ c :=
  Iff.rfl

/-- Over a finite alphabet, length-`n` slice finiteness is automatic, so `Language.HasPolyGrowth`
reduces to a polynomial `Set.ncard` bound. -/
theorem hasPolyGrowth_iff_of_finite {α : Type*} [Finite α] (L : Language α) :
    L.HasPolyGrowth ↔
      ∃ C c : ℕ, ∀ n : ℕ, {w : List α | w.length = n ∧ w ∈ L}.ncard ≤ C * (n + 1) ^ c :=
  ⟨fun ⟨C, c, hC⟩ ↦ ⟨C, c, fun n ↦ (hC n).2⟩,
    fun ⟨C, c, hC⟩ ↦
      ⟨C, c, fun n ↦ ⟨(finite_list_length_eq n).subset fun _ hw ↦ hw.1, hC n⟩⟩⟩

/-- Every length-`n` slice of a polynomial-growth language is finite. -/
theorem HasPolyGrowth.finite_slice {α : Type*} {L : Language α}
    (h : L.HasPolyGrowth) (n : ℕ) :
    {w : List α | w.length = n ∧ w ∈ L}.Finite := by
  obtain ⟨_, _, hC⟩ := h
  exact (hC n).1

/-- The empty language `0 : Language α` has polynomial growth. -/
theorem hasPolyGrowth_zero {α : Type*} : (0 : Language α).HasPolyGrowth :=
  ⟨0, 0, fun n ↦ ⟨by simp, by simp⟩⟩

/-- The bottom language `⊥ : Language α` has polynomial growth. -/
theorem hasPolyGrowth_bot {α : Type*} : (⊥ : Language α).HasPolyGrowth :=
  hasPolyGrowth_zero

/-- The unit language `1 : Language α` has polynomial growth. -/
theorem hasPolyGrowth_one {α : Type*} : (1 : Language α).HasPolyGrowth := by
  refine ⟨1, 0, fun n ↦ ?_⟩
  have hsub : {w : List α | w.length = n ∧ w ∈ (1 : Language α)} ⊆ {[]} := fun w hw ↦
    (Language.mem_one w).mp hw.2
  exact ⟨(Set.finite_singleton []).subset hsub,
    (Set.ncard_le_ncard hsub (Set.finite_singleton [])).trans (by simp)⟩

/-- Every singleton language `{w} : Language α` has polynomial growth. -/
theorem hasPolyGrowth_singleton {α : Type*} (w : List α) : ({w} : Language α).HasPolyGrowth := by
  refine ⟨1, 0, fun n ↦ ?_⟩
  have hsub : {u : List α | u.length = n ∧ u ∈ ({w} : Language α)} ⊆ {w} := fun _ hu ↦ hu.2
  exact ⟨(Set.finite_singleton w).subset hsub,
    (Set.ncard_le_ncard hsub (Set.finite_singleton w)).trans (by simp)⟩

/-- Every finite language has polynomial growth. -/
theorem HasPolyGrowth.of_finite {α : Type*} {L : Language α}
    (hL : (L : Set (List α)).Finite) : L.HasPolyGrowth := by
  refine ⟨(L : Set (List α)).ncard, 0, fun n ↦ ?_⟩
  have hsub : {w : List α | w.length = n ∧ w ∈ L} ⊆ (L : Set (List α)) := fun _ hw ↦ hw.2
  exact ⟨hL.subset hsub, (Set.ncard_le_ncard hsub hL).trans (by simp)⟩

/-- `Language.HasPolyGrowth` is downward closed under inclusion. -/
theorem HasPolyGrowth.mono {α : Type*} {L₁ L₂ : Language α}
    (hsub : L₁ ≤ L₂) (h₂ : L₂.HasPolyGrowth) : L₁.HasPolyGrowth := by
  obtain ⟨C, c, hC⟩ := h₂
  refine ⟨C, c, fun n ↦ ?_⟩
  have hsubn : {w : List α | w.length = n ∧ w ∈ L₁} ⊆ {w : List α | w.length = n ∧ w ∈ L₂} :=
    fun _ hw ↦ ⟨hw.1, hsub hw.2⟩
  exact ⟨(hC n).1.subset hsubn, (Set.ncard_le_ncard hsubn (hC n).1).trans (hC n).2⟩

/-- Closure of `Language.HasPolyGrowth` under `+` (language union). -/
theorem HasPolyGrowth.add {α : Type*} {L₁ L₂ : Language α}
    (h₁ : L₁.HasPolyGrowth) (h₂ : L₂.HasPolyGrowth) : (L₁ + L₂).HasPolyGrowth := by
  obtain ⟨C₁, c₁, hC₁⟩ := h₁
  obtain ⟨C₂, c₂, hC₂⟩ := h₂
  refine ⟨C₁ + C₂, max c₁ c₂, fun n ↦ ?_⟩
  have heq : {w : List α | w.length = n ∧ w ∈ L₁ + L₂} =
      {w : List α | w.length = n ∧ w ∈ L₁} ∪ {w : List α | w.length = n ∧ w ∈ L₂} := by
    ext w
    simp only [Set.mem_ofPred_eq, Language.mem_add, Set.mem_union]
    tauto
  have h1 : (n + 1) ^ c₁ ≤ (n + 1) ^ max c₁ c₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left c₁ c₂)
  have h2 : (n + 1) ^ c₂ ≤ (n + 1) ^ max c₁ c₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right c₁ c₂)
  rw [heq]
  refine ⟨(hC₁ n).1.union (hC₂ n).1, ?_⟩
  calc
    ({w : List α | w.length = n ∧ w ∈ L₁} ∪ {w : List α | w.length = n ∧ w ∈ L₂}).ncard
        ≤ {w : List α | w.length = n ∧ w ∈ L₁}.ncard +
            {w : List α | w.length = n ∧ w ∈ L₂}.ncard := Set.ncard_union_le _ _
    _ ≤ C₁ * (n + 1) ^ c₁ + C₂ * (n + 1) ^ c₂ := Nat.add_le_add (hC₁ n).2 (hC₂ n).2
    _ ≤ C₁ * (n + 1) ^ max c₁ c₂ + C₂ * (n + 1) ^ max c₁ c₂ :=
      Nat.add_le_add (Nat.mul_le_mul_left C₁ h1) (Nat.mul_le_mul_left C₂ h2)
    _ = (C₁ + C₂) * (n + 1) ^ max c₁ c₂ := (Nat.add_mul _ _ _).symm

/-- Closure of `Language.HasPolyGrowth` under `⊔` (binary supremum). -/
theorem HasPolyGrowth.sup {α : Type*} {L₁ L₂ : Language α}
    (h₁ : L₁.HasPolyGrowth) (h₂ : L₂.HasPolyGrowth) : (L₁ ⊔ L₂).HasPolyGrowth :=
  h₁.add h₂

/-- Closure of `Language.HasPolyGrowth` under `Finset.sup`. -/
theorem HasPolyGrowth.finset_sup {α ι : Type*} (s : Finset ι) (f : ι → Language α)
    (hf : ∀ i ∈ s, (f i).HasPolyGrowth) : (s.sup f).HasPolyGrowth := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sup_empty]
    exact hasPolyGrowth_bot
  | @insert i s hi ih =>
    rw [Finset.sup_insert]
    exact (hf i (Finset.mem_insert_self i s)).sup
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Closure of `Language.HasPolyGrowth` under indexed unions over a `Finset`. -/
theorem HasPolyGrowth.biUnion {α ι : Type*} (s : Finset ι) (f : ι → Language α)
    (hf : ∀ i ∈ s, (f i).HasPolyGrowth) :
    Language.HasPolyGrowth (⋃ i ∈ s, f i) := by
  classical
  have hmem_sup : ∀ (t : Finset ι) (w : List α), w ∈ t.sup f ↔ ∃ i ∈ t, w ∈ f i := by
    intro t w
    induction t using Finset.induction with
    | empty =>
      rw [Finset.sup_empty]
      change w ∈ (∅ : Set (List α)) ↔ _
      simp
    | @insert i t hi ih =>
      rw [Finset.sup_insert]
      have hsup : ∀ A B : Language α, w ∈ A ⊔ B ↔ w ∈ A ∨ w ∈ B := fun A B ↦
        Language.mem_add A B w
      simp [hsup, ih]
  have hmem_union : ∀ w : List α,
      w ∈ (⋃ i ∈ s, (f i : Set (List α))) ↔ ∃ i ∈ s, w ∈ f i := fun w ↦
    Set.mem_iUnion₂.trans (exists_congr fun _ ↦ exists_prop)
  have heq : (⋃ i ∈ s, f i : Language α) = s.sup f :=
    Set.ext fun w ↦ (hmem_union w).trans (hmem_sup s w).symm
  exact heq ▸ HasPolyGrowth.finset_sup s f hf

/-- `L.HasPolyGrowth` holds if and only if every length-`n` slice is finite and the slice counts
are `O(((n : ℝ) + 1) ^ c)` along `Filter.atTop` for some `c : ℕ`. -/
theorem hasPolyGrowth_iff_finite_and_isBigO {α : Type*} (L : Language α) :
    L.HasPolyGrowth ↔
      (∀ n : ℕ, {w : List α | w.length = n ∧ w ∈ L}.Finite) ∧
        ∃ c : ℕ, (fun n : ℕ ↦ ({w : List α | w.length = n ∧ w ∈ L}.ncard : ℝ)) =O[Filter.atTop]
          fun n : ℕ ↦ ((n : ℝ) + 1) ^ c := by
  constructor
  · rintro ⟨C, c, hC⟩
    refine ⟨fun n ↦ (hC n).1, c,
      Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun n ↦ ?_)⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast (hC n).2
  · rintro ⟨hfin, c, hO⟩
    rw [Asymptotics.isBigO_iff] at hO
    obtain ⟨K, hK⟩ := hO
    rw [Filter.eventually_atTop] at hK
    obtain ⟨N, hN⟩ := hK
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge K
    let M : ℕ := (Finset.range N).sup fun n ↦ {w : List α | w.length = n ∧ w ∈ L}.ncard
    refine ⟨max M K₀, c, fun n ↦ ⟨hfin n, ?_⟩⟩
    by_cases hn : n < N
    · have hleM : {w : List α | w.length = n ∧ w ∈ L}.ncard ≤ M :=
        Finset.le_sup (f := fun k ↦ {w : List α | w.length = k ∧ w ∈ L}.ncard)
          (Finset.mem_range.mpr hn)
      have hpow : 1 ≤ (n + 1) ^ c := Nat.one_le_pow c (n + 1) (Nat.succ_pos n)
      calc
        {w : List α | w.length = n ∧ w ∈ L}.ncard ≤ M := hleM
        _ ≤ max M K₀ := le_max_left M K₀
        _ = max M K₀ * 1 := (Nat.mul_one _).symm
        _ ≤ max M K₀ * (n + 1) ^ c := Nat.mul_le_mul_left _ hpow
    · have hge : N ≤ n := Nat.not_lt.mp hn
      have hbd := hN n hge
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hbd
      have hreal : ({w : List α | w.length = n ∧ w ∈ L}.ncard : ℝ) ≤
          ((max M K₀ : ℕ) : ℝ) * ((n : ℝ) + 1) ^ c := by
        have hK_le : K ≤ ((max M K₀ : ℕ) : ℝ) := hK₀.trans (by exact_mod_cast le_max_right M K₀)
        calc
          ({w : List α | w.length = n ∧ w ∈ L}.ncard : ℝ) ≤ K * ((n : ℝ) + 1) ^ c := hbd
          _ ≤ ((max M K₀ : ℕ) : ℝ) * ((n : ℝ) + 1) ^ c := by gcongr
      exact_mod_cast hreal

/-- Over a finite alphabet, `L.HasPolyGrowth` holds if and only if the slice counts are
`O(((n : ℝ) + 1) ^ c)` along `Filter.atTop` for some `c : ℕ`. -/
theorem hasPolyGrowth_iff_isBigO {α : Type*} [Finite α] (L : Language α) :
    L.HasPolyGrowth ↔
      ∃ c : ℕ, (fun n : ℕ ↦ ({w : List α | w.length = n ∧ w ∈ L}.ncard : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ ((n : ℝ) + 1) ^ c := by
  rw [hasPolyGrowth_iff_finite_and_isBigO]
  exact and_iff_right fun n ↦ (finite_list_length_eq n).subset fun _ hw ↦ hw.1

/-- Over an infinite alphabet, the full language `⊤ : Language α` does not have polynomial growth
because its length-`1` slice is infinite. -/
theorem not_hasPolyGrowth_top {α : Type*} [Infinite α] : ¬ (⊤ : Language α).HasPolyGrowth := by
  intro h
  have hfin : {w : List α | w.length = 1 ∧ w ∈ (⊤ : Language α)}.Finite := h.finite_slice 1
  have hsub : (fun a : α ↦ [a]) '' (Set.univ : Set α) ⊆
      {w : List α | w.length = 1 ∧ w ∈ (⊤ : Language α)} := by
    rintro _ ⟨a, _, rfl⟩
    exact ⟨rfl, trivial⟩
  have hinj : Function.Injective (fun a : α ↦ [a]) := fun _ _ hab ↦ (List.cons.inj hab).1
  exact (Set.infinite_univ.image hinj.injOn) (hfin.subset hsub)

end Language

end PolyGrowth

section StarChainDecomposition

namespace DFA

private lemma eq_biUnion_starChain_iff {α : Type*} (L : Language α)
    (R : Finset (List α × List (List α × List α))) :
    L = ⋃ p ∈ R, Language.starChain p.1 p.2 ↔
      ∀ v : List α, v ∈ L ↔ ∃ p ∈ R, v ∈ Language.starChain p.1 p.2 := by
  have hmem : ∀ v : List α,
      v ∈ (⋃ p ∈ R, (Language.starChain p.1 p.2 : Set (List α))) ↔
        ∃ p ∈ R, v ∈ Language.starChain p.1 p.2 := fun v ↦
    Set.mem_iUnion₂.trans (exists_congr fun _ ↦ exists_prop)
  constructor
  · intro h v
    subst h
    exact hmem v
  · intro h
    exact Set.ext fun v ↦ (h v).trans (hmem v).symm

private lemma eq_of_length_eq_of_canReach_self {α σ : Type*} [Fintype σ] {D : DFA α σ}
    (hnb : ¬ D.HasCycleBranching) :
    ∀ ⦃q : σ⦄, q ∈ D.trimmedStates → ∀ ⦃u₁ u₂ : List α⦄, u₁.length = u₂.length →
      D.CanReach (D.evalFrom q u₁) q → D.CanReach (D.evalFrom q u₂) q → u₁ = u₂ := by
  intro q hq u₁
  induction u₁ generalizing q with
  | nil =>
    intro u₂ hlen _ _
    cases u₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a₁ t₁ ih =>
    intro u₂ hlen h₁ h₂
    cases u₂ with
    | nil => simp at hlen
    | cons a₂ t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hreach₁ : D.CanReach (D.step q a₁) q :=
        DFA.CanReach.trans ((D.canReach_iff).mpr ⟨t₁, rfl⟩) h₁
      have hreach₂ : D.CanReach (D.step q a₂) q :=
        DFA.CanReach.trans ((D.canReach_iff).mpr ⟨t₂, rfl⟩) h₂
      have ha : a₁ = a₂ := by
        by_contra hne
        exact hnb ((D.hasCycleBranching_iff_unbounded).mpr ⟨q, hq, a₁, a₂, hne, hreach₁, hreach₂⟩)
      subst ha
      let q' := D.step q a₁
      have hq' : q' ∈ D.trimmedStates :=
        D.mem_trimmedStates_of_canReach hq (DFA.CanReach.of_step a₁ (DFA.CanReach.refl D q'))
          hreach₁
      have hback : D.CanReach q q' := (D.canReach_iff).mpr ⟨[a₁], rfl⟩
      have ht₁ : D.CanReach (D.evalFrom q' t₁) q' := DFA.CanReach.trans h₁ hback
      have ht₂ : D.CanReach (D.evalFrom q' t₂) q' := DFA.CanReach.trans h₂ hback
      congr 1
      exact ih hq' hlen ht₁ ht₂

private lemma exists_shortest_nonempty_return {α σ : Type*} {D : DFA α σ} {q : σ}
    (h : ∃ u : List α, u ≠ [] ∧ D.evalFrom q u = q) :
    ∃ w : List α, 0 < w.length ∧ D.evalFrom q w = q ∧
      ∀ u : List α, u ≠ [] → D.evalFrom q u = q → w.length ≤ u.length := by
  classical
  have hP : ∃ n : ℕ, 0 < n ∧ ∃ w : List α, w.length = n ∧ D.evalFrom q w = q := by
    obtain ⟨u, hne, hu⟩ := h
    exact ⟨u.length, List.length_pos_of_ne_nil hne, u, rfl, hu⟩
  let m := Nat.find hP
  obtain ⟨hmpos, w, hwlen, hweq⟩ := Nat.find_spec hP
  refine ⟨w, hwlen ▸ hmpos, hweq, fun u hne hu ↦ ?_⟩
  rw [hwlen]
  exact Nat.find_min' hP ⟨List.length_pos_of_ne_nil hne, u, rfl, hu⟩

private lemma evalFrom_eq_self_eq_kstar_of_shortest {α σ : Type*} [Fintype σ] {D : DFA α σ}
    (hnb : ¬ D.HasCycleBranching) {q : σ} (hq : q ∈ D.trimmedStates) {w : List α}
    (hwlen : 0 < w.length) (hw : D.evalFrom q w = q)
    (hmin : ∀ u : List α, u ≠ [] → D.evalFrom q u = q → w.length ≤ u.length) :
    {u : List α | D.evalFrom q u = q} = ({w} : Language α)∗ := by
  ext u
  rw [Set.mem_ofPred_eq]
  constructor
  · intro hu
    have hstrong : ∀ n : ℕ, ∀ x : List α, x.length = n → D.evalFrom q x = q →
        x ∈ ({w} : Language α)∗ := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro x hxn hx
        cases x with
        | nil => exact Language.nil_mem_kstar _
        | cons a t =>
          have hne : a :: t ≠ [] := List.cons_ne_nil _ _
          have hle : w.length ≤ (a :: t).length := hmin (a :: t) hne hx
          let x₁ := (a :: t).take w.length
          let x₂ := (a :: t).drop w.length
          have hx_split : x₁ ++ x₂ = a :: t := List.take_append_drop w.length (a :: t)
          have hx₁_len : x₁.length = w.length := by
            simp only [x₁, List.length_take]
            exact Nat.min_eq_left hle
          have hcr₁ : D.CanReach (D.evalFrom q x₁) q :=
            (D.canReach_iff).mpr ⟨x₂, by rw [← D.evalFrom_of_append, hx_split, hx]⟩
          have hcrw : D.CanReach (D.evalFrom q w) q := by
            rw [hw]
            exact DFA.CanReach.refl D q
          have hx₁_eq : x₁ = w := eq_of_length_eq_of_canReach_self hnb hq hx₁_len hcr₁ hcrw
          have hx_eq : a :: t = w ++ x₂ := by rw [← hx_split, hx₁_eq]
          have hx₂_eval : D.evalFrom q x₂ = q := by
            have hx' := hx
            rw [hx_eq, D.evalFrom_of_append, hw] at hx'
            exact hx'
          have hx₂_lt : x₂.length < n := by
            have hx_len := congrArg List.length hx_eq
            simp only [List.length_append] at hx_len
            omega
          have hx₂_mem : x₂ ∈ ({w} : Language α)∗ := ih x₂.length hx₂_lt x₂ rfl hx₂_eval
          rw [hx_eq, ← Language.one_add_self_mul_kstar_eq_kstar ({w} : Language α),
            Language.mem_add]
          exact Or.inr (Language.append_mem_mul ((Language.mem_singleton_language w w).mpr rfl)
            hx₂_mem)
    exact hstrong u.length u rfl hu
  · intro hu
    exact D.evalFrom_of_pow hw hu

private lemma canReach_self_eq_biUnion_range {α σ : Type*} [Fintype σ] {D : DFA α σ}
    (hnb : ¬ D.HasCycleBranching) {q : σ} (hq : q ∈ D.trimmedStates) {w : List α}
    (hwlen : 0 < w.length) (hw : D.evalFrom q w = q) :
    {u : List α | D.CanReach (D.evalFrom q u) q} =
      ⋃ j ∈ Finset.range w.length, ({w} : Language α)∗ * {w.take j} := by
  have hsub_right : ∀ j ∈ Finset.range w.length, ∀ u ∈ ({w} : Language α)∗ * {w.take j},
      D.CanReach (D.evalFrom q u) q := by
    intro j hj u hu
    rw [Language.mem_mul] at hu
    rcases hu with ⟨p, hp, s, hs, rfl⟩
    rw [Language.mem_singleton_language] at hs
    subst hs
    rw [D.evalFrom_of_append, D.evalFrom_of_pow hw hp]
    refine (D.canReach_iff).mpr ⟨w.drop j, ?_⟩
    rw [← D.evalFrom_of_append, List.take_append_drop, hw]
  ext u
  rw [Set.mem_ofPred_eq, Set.mem_iUnion₂]
  constructor
  · intro hcr
    let n := u.length / w.length
    let j := u.length % w.length
    have hj : j ∈ Finset.range w.length := Finset.mem_range.mpr (Nat.mod_lt _ hwlen)
    let v := (List.replicate n w).flatten ++ w.take j
    have hv_mem : v ∈ ({w} : Language α)∗ * {w.take j} :=
      Language.append_mem_mul
        (Language.join_mem_kstar fun y hy ↦
          (Language.mem_singleton_language y w).mpr (List.mem_replicate.mp hy).2)
        ((Language.mem_singleton_language (w.take j) (w.take j)).mpr rfl)
    have hv_len : v.length = u.length := by
      have hjlt : j ≤ w.length := (Nat.mod_lt _ hwlen).le
      have hdiv : n * w.length + j = u.length := by
        simpa [n, j, Nat.mul_comm] using Nat.div_add_mod u.length w.length
      simp [v, List.length_flatten, List.map_replicate, hjlt, hdiv]
    have hv_cr : D.CanReach (D.evalFrom q v) q := hsub_right j hj v hv_mem
    have huv : u = v := eq_of_length_eq_of_canReach_self hnb hq hv_len.symm hcr hv_cr
    exact ⟨j, hj, huv ▸ hv_mem⟩
  · rintro ⟨j, hj, hu⟩
    exact hsub_right j hj u hu

private lemma split_accepting_last_return_unbounded {α σ : Type*} {D : DFA α σ} {q : σ}
    (hq : q ∈ D.trimmedStates) {v : List α} (hv : v ∈ D.acceptsFrom q)
    (hv_not : ¬ D.CanReach (D.evalFrom q v) q) :
    ∃ (u : List α) (a : α) (v' : List α),
      D.CanReach (D.evalFrom q u) q ∧
      D.step (D.evalFrom q u) a ∈ D.trimmedStates ∧
      ¬ D.CanReach (D.step (D.evalFrom q u) a) q ∧
      v' ∈ D.acceptsFrom (D.step (D.evalFrom q u) a) ∧
      v = u ++ [a] ++ v' := by
  classical
  let I : Finset ℕ :=
    (Finset.range (v.length + 1)).filter fun i ↦ D.CanReach (D.evalFrom q (v.take i)) q
  have h0I : 0 ∈ I :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), DFA.CanReach.refl D q⟩
  let i := I.max' ⟨0, h0I⟩
  have hiI : i ∈ I := Finset.max'_mem I ⟨0, h0I⟩
  have hi_le : i ≤ v.length := by
    have hi_rng := (Finset.mem_filter.mp hiI).1
    rw [Finset.mem_range] at hi_rng
    omega
  have hi_reach : D.CanReach (D.evalFrom q (v.take i)) q := (Finset.mem_filter.mp hiI).2
  have hi_lt : i < v.length := by
    by_contra hge
    have heq : i = v.length := by omega
    have hv_take : v.take i = v := by simp [heq]
    exact hv_not (hv_take ▸ hi_reach)
  let u := v.take i
  let a := v[i]'hi_lt
  let v' := v.drop (i + 1)
  have hv_split : v = u ++ [a] ++ v' := by
    have htake : v.take (i + 1) = u ++ [a] := List.take_succ_eq_append_getElem hi_lt
    have hfull := List.take_append_drop (i + 1) v
    rw [htake] at hfull
    exact hfull.symm
  let q₂ := D.step (D.evalFrom q u) a
  have hq₂_eq : q₂ = D.evalFrom q (v.take (i + 1)) := by
    rw [List.take_succ_eq_append_getElem hi_lt, D.evalFrom_of_append]
    simp [q₂, u, a]
  have hq₂_not_reach : ¬ D.CanReach q₂ q := by
    intro hcr
    have hmem : i + 1 ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq₂_eq ▸ hcr⟩
    have hmax := Finset.le_max' I (i + 1) hmem
    omega
  have hv'_acc : v' ∈ D.acceptsFrom q₂ := by
    rw [D.mem_acceptsFrom] at hv ⊢
    rw [hv_split, D.evalFrom_of_append, D.evalFrom_of_append] at hv
    simpa [q₂] using hv
  have hq₂_trim : q₂ ∈ D.trimmedStates := by
    obtain ⟨⟨u₀, hu₀⟩, _⟩ := (D.mem_trimmedStates_iff).mp hq
    refine (D.mem_trimmedStates_iff).mpr ⟨⟨u₀ ++ (u ++ [a]), ?_⟩, ⟨v', hv'_acc⟩⟩
    rw [D.eval_append, hu₀, D.evalFrom_of_append, D.evalFrom_singleton]
  exact ⟨u, a, v', hi_reach, hq₂_trim, hq₂_not_reach, hv'_acc, hv_split⟩

private lemma ncard_canReach_step_le {α σ : Type*} [Finite σ] {D : DFA α σ}
    {q : σ} (hq : q ∈ D.trimmedStates) (k : ℕ)
    (hcard : {r ∈ D.trimmedStates | D.CanReach q r}.ncard ≤ k + 1)
    {u : List α} {a : α}
    (hnot : ¬ D.CanReach (D.step (D.evalFrom q u) a) q) :
    {r ∈ D.trimmedStates | D.CanReach (D.step (D.evalFrom q u) a) r}.ncard ≤ k := by
  have hsub : {r ∈ D.trimmedStates | D.CanReach (D.step (D.evalFrom q u) a) r} ⊆
      {r ∈ D.trimmedStates | D.CanReach q r} \ {q} := by
    intro r hr
    refine ⟨⟨hr.1, DFA.CanReach.trans
      ((D.canReach_iff).mpr ⟨u ++ [a], by simp [D.evalFrom_of_append]⟩) hr.2⟩, ?_⟩
    rintro rfl
    exact hnot hr.2
  have hfin : ({r ∈ D.trimmedStates | D.CanReach q r}).Finite :=
    Set.finite_univ.subset (Set.subset_univ _)
  have hle := Set.ncard_le_ncard hsub hfin.sdiff
  have hmemq : q ∈ {r ∈ D.trimmedStates | D.CanReach q r} := ⟨hq, DFA.CanReach.refl D q⟩
  rw [Set.ncard_sdiff_singleton_of_mem hmemq] at hle
  omega

private lemma acceptsFrom_eq_iUnion_starChain_of_not_hasCycleBranching {α σ : Type*}
    [Fintype σ] [Finite α] {D : DFA α σ} (hnb : ¬ D.HasCycleBranching) :
    ∀ (k : ℕ) (q : σ), q ∈ D.trimmedStates →
      {r ∈ D.trimmedStates | D.CanReach q r}.ncard ≤ k →
      ∃ R : Finset (List α × List (List α × List α)),
        D.acceptsFrom q = ⋃ p ∈ R, Language.starChain p.1 p.2 := by
  classical
  have hfinα := Fintype.ofFinite α
  intro k
  induction k with
  | zero =>
    intro q hq hcard
    have hpos : 0 < {r ∈ D.trimmedStates | D.CanReach q r}.ncard :=
      (Set.ncard_pos (Set.finite_univ.subset (Set.subset_univ _))).mpr
        ⟨q, hq, DFA.CanReach.refl D q⟩
    omega
  | succ k ih =>
    intro q hq hcard
    by_cases hret : ∃ u : List α, u ≠ [] ∧ D.evalFrom q u = q
    · obtain ⟨w, hwlen, hw, hmin⟩ := exists_shortest_nonempty_return hret
      have hret_kstar := evalFrom_eq_self_eq_kstar_of_shortest hnb hq hwlen hw hmin
      have hkstar_eval : ∀ x ∈ ({w} : Language α)∗, D.evalFrom q x = q := fun x hx ↦
        (Set.mem_ofPred_eq (p := fun u ↦ D.evalFrom q u = q)).mp
          ((Set.ext_iff.mp hret_kstar x).mpr hx)
      have hcan := canReach_self_eq_biUnion_range hnb hq hwlen hw
      let staySet : Finset (List α × List (List α × List α)) :=
        ((Finset.range w.length).filter (fun j ↦ D.evalFrom q (w.take j) ∈ D.accept)).image
          fun j ↦ ([], [(w, w.take j)])
      let stepSet (j : ℕ) (a : α) : Finset (List α × List (List α × List α)) :=
        if hcond : D.step (D.evalFrom q (w.take j)) a ∈ D.trimmedStates ∧
            ¬ D.CanReach (D.step (D.evalFrom q (w.take j)) a) q then
          (ih (D.step (D.evalFrom q (w.take j)) a) hcond.1
            (ncard_canReach_step_le hq k hcard hcond.2)).choose.image
              fun r ↦ ([], (w, w.take j ++ [a] ++ r.1) :: r.2)
        else ∅
      let R := staySet ∪ (Finset.range w.length).biUnion fun j ↦ Finset.univ.biUnion (stepSet j)
      refine ⟨R, (eq_biUnion_starChain_iff (D.acceptsFrom q) R).mpr fun v ↦ ?_⟩
      constructor
      · intro hv
        by_cases hcr : D.CanReach (D.evalFrom q v) q
        · have hv' : v ∈ ⋃ j ∈ Finset.range w.length, ({w} : Language α)∗ * {w.take j} := by
            rw [← hcan]
            exact hcr
          rw [Set.mem_iUnion₂] at hv'
          rcases hv' with ⟨j, hj, x, hx, s, hs, rfl⟩
          have hs' : s = w.take j := hs
          subst hs'
          have haccj : D.evalFrom q (w.take j) ∈ D.accept := by
            rw [D.mem_acceptsFrom, D.evalFrom_of_append, hkstar_eval x hx] at hv
            exact hv
          refine ⟨([], [(w, w.take j)]), Finset.mem_union_left _ ?_, ?_⟩
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, haccj⟩, rfl⟩
          · rw [Language.starChain_nil_singleton]
            exact Language.append_mem_mul hx ((Language.mem_singleton_language _ _).mpr rfl)
        · obtain ⟨u, a, v', hu_cr, hq₂_trim, hq₂_not, hv'_acc, rfl⟩ :=
            split_accepting_last_return_unbounded hq hv hcr
          have hu' : u ∈ ⋃ j ∈ Finset.range w.length, ({w} : Language α)∗ * {w.take j} := by
            rw [← hcan]
            exact hu_cr
          rw [Set.mem_iUnion₂] at hu'
          rcases hu' with ⟨j, hj, x, hx, s, hs, rfl⟩
          have hs' : s = w.take j := hs
          subst hs'
          have heval_u : D.evalFrom q (x ++ w.take j) = D.evalFrom q (w.take j) := by
            rw [D.evalFrom_of_append, hkstar_eval x hx]
          rw [heval_u] at hq₂_trim hq₂_not hv'_acc
          have hcond : D.step (D.evalFrom q (w.take j)) a ∈ D.trimmedStates ∧
              ¬ D.CanReach (D.step (D.evalFrom q (w.take j)) a) q := ⟨hq₂_trim, hq₂_not⟩
          have hle : {r ∈ D.trimmedStates |
              D.CanReach (D.step (D.evalFrom q (w.take j)) a) r}.ncard ≤ k :=
            ncard_canReach_step_le hq k hcard hcond.2
          have hspec := (ih (D.step (D.evalFrom q (w.take j)) a) hcond.1 hle).choose_spec
          have hv'_mem : ∃ r ∈ (ih _ hcond.1 hle).choose, v' ∈ Language.starChain r.1 r.2 :=
            ((eq_biUnion_starChain_iff _ _).mp hspec v').mp hv'_acc
          rcases hv'_mem with ⟨r, hrR, hv'_r⟩
          refine ⟨([], (w, w.take j ++ [a] ++ r.1) :: r.2), Finset.mem_union_right _ ?_, ?_⟩
          · refine Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩⟩
            dsimp only [stepSet]
            split_ifs
            exact Finset.mem_image.mpr ⟨r, hrR, rfl⟩
          · rw [Language.starChain_cons, ← Language.singleton_mul_starChain, ← mul_assoc]
            have h1 : ({([] : List α)} : Language α) = 1 := rfl
            rw [h1, one_mul, List.append_assoc x (w.take j) [a]]
            exact Language.append_mem_mul
              (Language.append_mem_mul hx ((Language.mem_singleton_language _ _).mpr rfl)) hv'_r
      · rintro ⟨p, hpR, hv⟩
        rcases Finset.mem_union.mp hpR with hpStay | hpStep
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hpStay
          have haccj : D.evalFrom q (w.take j) ∈ D.accept := (Finset.mem_filter.mp hj).2
          rw [Language.starChain_nil_singleton, Language.mem_mul] at hv
          rcases hv with ⟨x, hx, s, hs, rfl⟩
          rw [Language.mem_singleton_language] at hs
          subst hs
          rw [D.mem_acceptsFrom, D.evalFrom_of_append, hkstar_eval x hx]
          exact haccj
        · obtain ⟨j, _, hpA⟩ := Finset.mem_biUnion.mp hpStep
          obtain ⟨a, _, hpStepA⟩ := Finset.mem_biUnion.mp hpA
          by_cases hcond : D.step (D.evalFrom q (w.take j)) a ∈ D.trimmedStates ∧
              ¬ D.CanReach (D.step (D.evalFrom q (w.take j)) a) q
          · dsimp only [stepSet] at hpStepA
            split_ifs at hpStepA
            obtain ⟨r, hrR, rfl⟩ := Finset.mem_image.mp hpStepA
            rw [Language.starChain_cons, ← Language.singleton_mul_starChain] at hv
            have h1 : ({([] : List α)} : Language α) = 1 := rfl
            rw [← mul_assoc, h1, one_mul, Language.mem_mul] at hv
            rcases hv with ⟨y, hy, v', hv', rfl⟩
            rw [Language.mem_mul] at hy
            rcases hy with ⟨x, hx, s, hs, rfl⟩
            rw [Language.mem_singleton_language] at hs
            subst hs
            have hle : {r ∈ D.trimmedStates |
                D.CanReach (D.step (D.evalFrom q (w.take j)) a) r}.ncard ≤ k :=
              ncard_canReach_step_le hq k hcard hcond.2
            have hv'_acc : v' ∈ D.acceptsFrom (D.step (D.evalFrom q (w.take j)) a) :=
              ((eq_biUnion_starChain_iff _ _).mp
                (ih _ hcond.1 hle).choose_spec v').mpr ⟨r, hrR, hv'⟩
            rw [D.mem_acceptsFrom, List.append_assoc, D.evalFrom_of_append,
              hkstar_eval x hx, D.evalFrom_of_append, D.evalFrom_of_append,
              D.evalFrom_singleton]
            exact hv'_acc
          · dsimp only [stepSet] at hpStepA
            split_ifs at hpStepA
            simp at hpStepA
    · have hnot_step : ∀ a : α, ¬ D.CanReach (D.step q a) q := fun a hcr ↦ by
        obtain ⟨s, hs⟩ := (D.canReach_iff).mp hcr
        exact hret ⟨a :: s, List.cons_ne_nil a s, by simpa [D.evalFrom_cons] using hs⟩
      let hle (a : α) : {r ∈ D.trimmedStates | D.CanReach (D.step q a) r}.ncard ≤ k :=
        ncard_canReach_step_le hq k hcard (u := []) (a := a) (hnot_step a)
      let staySet : Finset (List α × List (List α × List α)) :=
        if q ∈ D.accept then {([], [])} else ∅
      let stepSet (a : α) : Finset (List α × List (List α × List α)) :=
        if hq₂ : D.step q a ∈ D.trimmedStates then
          (ih (D.step q a) hq₂ (hle a)).choose.image fun r ↦ (a :: r.1, r.2)
        else ∅
      let R := staySet ∪ Finset.univ.biUnion stepSet
      refine ⟨R, (eq_biUnion_starChain_iff (D.acceptsFrom q) R).mpr fun v ↦ ?_⟩
      constructor
      · intro hv
        cases v with
        | nil =>
          have hqacc : q ∈ D.accept := by simpa [D.mem_acceptsFrom] using hv
          refine ⟨([], []), Finset.mem_union_left _ ?_, ?_⟩
          · dsimp only [staySet]
            split_ifs
            exact Finset.mem_singleton_self _
          · rw [Language.mem_starChain_nil_iff]
        | cons a v' =>
          have hv'_acc : v' ∈ D.acceptsFrom (D.step q a) := by
            simpa [D.mem_acceptsFrom, D.evalFrom_cons] using hv
          have hq₂ : D.step q a ∈ D.trimmedStates := by
            obtain ⟨⟨u₀, hu₀⟩, _⟩ := (D.mem_trimmedStates_iff).mp hq
            refine (D.mem_trimmedStates_iff).mpr ⟨⟨u₀ ++ [a], ?_⟩, ⟨v', hv'_acc⟩⟩
            rw [D.eval_append, hu₀, D.evalFrom_singleton]
          have hspec := (ih (D.step q a) hq₂ (hle a)).choose_spec
          have hv'_mem : ∃ r ∈ (ih (D.step q a) hq₂ (hle a)).choose,
              v' ∈ Language.starChain r.1 r.2 :=
            ((eq_biUnion_starChain_iff _ _).mp hspec v').mp hv'_acc
          rcases hv'_mem with ⟨r, hrR, hv'_r⟩
          refine ⟨(a :: r.1, r.2), Finset.mem_union_right _ ?_, ?_⟩
          · refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩
            dsimp only [stepSet]
            split_ifs
            exact Finset.mem_image.mpr ⟨r, hrR, rfl⟩
          · rw [show a :: r.1 = [a] ++ r.1 from rfl, ← Language.singleton_mul_starChain]
            exact Language.append_mem_mul ((Language.mem_singleton_language [a] [a]).mpr rfl) hv'_r
      · rintro ⟨p, hpR, hv⟩
        rcases Finset.mem_union.mp hpR with hpStay | hpStep
        · by_cases hqacc : q ∈ D.accept
          · dsimp only [staySet] at hpStay
            split_ifs at hpStay
            rw [Finset.mem_singleton] at hpStay
            subst hpStay
            rw [Language.mem_starChain_nil_iff] at hv
            subst hv
            simpa [D.mem_acceptsFrom] using hqacc
          · dsimp only [staySet] at hpStay
            split_ifs at hpStay
            simp at hpStay
        · obtain ⟨a, _, hpStepA⟩ := Finset.mem_biUnion.mp hpStep
          by_cases hq₂ : D.step q a ∈ D.trimmedStates
          · dsimp only [stepSet] at hpStepA
            split_ifs at hpStepA
            obtain ⟨r, hrR, rfl⟩ := Finset.mem_image.mp hpStepA
            rw [show a :: r.1 = [a] ++ r.1 from rfl, ← Language.singleton_mul_starChain,
              Language.mem_mul] at hv
            rcases hv with ⟨x, hx, v', hv', rfl⟩
            rw [Language.mem_singleton_language] at hx
            subst hx
            have hv'_acc : v' ∈ D.acceptsFrom (D.step q a) :=
              ((eq_biUnion_starChain_iff _ _).mp (ih (D.step q a) hq₂ (hle a)).choose_spec v').mpr
                ⟨r, hrR, hv'⟩
            simpa [D.mem_acceptsFrom, D.evalFrom_cons] using hv'_acc
          · dsimp only [stepSet] at hpStepA
            split_ifs at hpStepA
            simp at hpStepA

/-- **No-cycle-branching star-chain decomposition.** If a finite-state `DFA` over a finite
alphabet has no cycle branching (`¬ D.HasCycleBranching`), then `D.accepts` is a finite union of
`Language.starChain` languages. -/
theorem accepts_eq_iUnion_starChain_of_not_hasCycleBranching {α σ : Type*} [Fintype σ] [Finite α]
    {D : DFA α σ} (hnb : ¬ D.HasCycleBranching) :
    ∃ R : Finset (List α × List (List α × List α)),
      D.accepts = ⋃ p ∈ R, Language.starChain p.1 p.2 := by
  by_cases hstart : D.start ∈ D.trimmedStates
  · have hcard : {r ∈ D.trimmedStates | D.CanReach D.start r}.ncard ≤ Fintype.card σ := by
      simpa using Set.ncard_le_ncard
        (Set.subset_univ {r ∈ D.trimmedStates | D.CanReach D.start r}) Set.finite_univ
    exact acceptsFrom_eq_iUnion_starChain_of_not_hasCycleBranching hnb (Fintype.card σ)
      D.start hstart hcard
  · refine ⟨∅, (eq_biUnion_starChain_iff D.accepts ∅).mpr fun w ↦ ?_⟩
    simp only [Finset.notMem_empty, false_and, exists_false, iff_false]
    intro hw
    exact hstart ((D.mem_trimmedStates_iff).mpr ⟨⟨[], rfl⟩, ⟨w, hw⟩⟩)

end DFA

end StarChainDecomposition

section SzilardYuZhuangSalomaa

namespace Language

private lemma finite_and_ncard_starChain_length_eq_le {α : Type*} :
    ∀ (segs : List (List α × List α)) (v₀ : List α) (n : ℕ),
      {w : List α | w.length = n ∧ w ∈ Language.starChain v₀ segs}.Finite ∧
      {w : List α | w.length = n ∧ w ∈ Language.starChain v₀ segs}.ncard ≤ (n + 1) ^ segs.length
  | [], v₀, n => by
    have hsub : {w : List α | w.length = n ∧ w ∈ Language.starChain v₀ []} ⊆ {v₀} :=
      fun w hw ↦ (Language.mem_starChain_nil_iff v₀ w).mp hw.2
    have hfin : {w : List α | w.length = n ∧ w ∈ Language.starChain v₀ []}.Finite :=
      (Set.finite_singleton v₀).subset hsub
    exact ⟨hfin, (Set.ncard_le_ncard hsub (Set.finite_singleton v₀)).trans (by simp)⟩
  | (w₁, v₁) :: rest, v₀, n => by
    by_cases hw₁ : w₁ = []
    · subst hw₁
      let T : Set (List α) :=
        {u : List α | u.length = n - v₀.length ∧ u ∈ Language.starChain v₁ rest}
      have ih := finite_and_ncard_starChain_length_eq_le rest v₁ (n - v₀.length)
      have hsub : {w : List α | w.length = n ∧ w ∈ Language.starChain v₀ (([], v₁) :: rest)} ⊆
          (fun u ↦ v₀ ++ u) '' T := by
        intro w hw
        obtain ⟨k, u, hu, rfl⟩ := (Language.mem_starChain_cons_iff v₀ [] v₁ rest w).mp hw.2
        have hlen : u.length = n - v₀.length := by
          have hwlen := hw.1
          simp only [List.length_append, List.length_flatten, List.map_replicate,
            List.length_nil, List.sum_replicate, smul_eq_mul, mul_zero, add_zero] at hwlen
          omega
        refine ⟨u, ⟨hlen, hu⟩, ?_⟩
        simp
      have himg_fin : ((fun u ↦ v₀ ++ u) '' T).Finite := ih.1.image _
      refine ⟨himg_fin.subset hsub, ?_⟩
      calc
        {w : List α | w.length = n ∧ w ∈ Language.starChain v₀ (([], v₁) :: rest)}.ncard
            ≤ ((fun u ↦ v₀ ++ u) '' T).ncard := Set.ncard_le_ncard hsub himg_fin
        _ ≤ T.ncard := Set.ncard_image_le ih.1
        _ ≤ (n - v₀.length + 1) ^ rest.length := ih.2
        _ ≤ (n + 1) ^ rest.length := Nat.pow_le_pow_left (by omega) _
        _ ≤ (n + 1) ^ ((([], v₁) :: rest).length) :=
          Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ _)
    · have hw₁_pos : 0 < w₁.length := List.length_pos_of_ne_nil hw₁
      let T (k : ℕ) : Set (List α) :=
        {u : List α | u.length = n - (v₀.length + k * w₁.length) ∧ u ∈ Language.starChain v₁ rest}
      let img (k : ℕ) : Set (List α) :=
        (fun u ↦ v₀ ++ (List.replicate k w₁).flatten ++ u) '' T k
      have ih : ∀ k : ℕ, (T k).Finite ∧
          (T k).ncard ≤ (n - (v₀.length + k * w₁.length) + 1) ^ rest.length :=
        fun k ↦ finite_and_ncard_starChain_length_eq_le rest v₁ (n - (v₀.length + k * w₁.length))
      have hsub : {w : List α | w.length = n ∧ w ∈ Language.starChain v₀ ((w₁, v₁) :: rest)} ⊆
          ⋃ k ∈ Finset.range (n + 1), img k := by
        intro w hw
        obtain ⟨k, u, hu, rfl⟩ := (Language.mem_starChain_cons_iff v₀ w₁ v₁ rest w).mp hw.2
        have hwlen := hw.1
        simp only [List.length_append, List.length_flatten, List.map_replicate,
          List.sum_replicate, smul_eq_mul] at hwlen
        have hk_lt : k < n + 1 := by
          have hk1 : k ≤ k * w₁.length := Nat.le_mul_of_pos_right k hw₁_pos
          omega
        refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, u, ⟨?_, hu⟩, rfl⟩
        omega
      have hU_fin : (⋃ k ∈ Finset.range (n + 1), img k).Finite :=
        (Finset.finite_toSet (Finset.range (n + 1))).biUnion fun k _ ↦ (ih k).1.image _
      refine ⟨hU_fin.subset hsub, ?_⟩
      have hterm : ∀ k ∈ Finset.range (n + 1), (img k).ncard ≤ (n + 1) ^ rest.length := fun k _ ↦ by
        calc
          (img k).ncard ≤ (T k).ncard := Set.ncard_image_le (ih k).1
          _ ≤ (n - (v₀.length + k * w₁.length) + 1) ^ rest.length := (ih k).2
          _ ≤ (n + 1) ^ rest.length := Nat.pow_le_pow_left (by omega) _
      calc
        {w : List α | w.length = n ∧ w ∈ Language.starChain v₀ ((w₁, v₁) :: rest)}.ncard
            ≤ (⋃ k ∈ Finset.range (n + 1), img k).ncard := Set.ncard_le_ncard hsub hU_fin
        _ ≤ ∑ k ∈ Finset.range (n + 1), (img k).ncard := ncard_finset_biUnion_le _ _
        _ ≤ ∑ _k ∈ Finset.range (n + 1), (n + 1) ^ rest.length := Finset.sum_le_sum hterm
        _ = (n + 1) * (n + 1) ^ rest.length := by simp
        _ = (n + 1) ^ (((w₁, v₁) :: rest).length) := by
          simp only [List.length_cons, pow_succ']

/-- Length-slice cardinality bound for `Language.starChain`. -/
theorem ncard_starChain_length_eq_le {α : Type*} (v₀ : List α)
    (segs : List (List α × List α)) (n : ℕ) :
    {w : List α | w.length = n ∧ w ∈ Language.starChain v₀ segs}.ncard ≤ (n + 1) ^ segs.length :=
  (finite_and_ncard_starChain_length_eq_le segs v₀ n).2

/-- Every `Language.starChain v₀ segs` has polynomial growth. -/
theorem hasPolyGrowth_starChain {α : Type*} (v₀ : List α)
    (segs : List (List α × List α)) : (Language.starChain v₀ segs).HasPolyGrowth :=
  ⟨1, segs.length, fun n ↦ by simpa using finite_and_ncard_starChain_length_eq_le segs v₀ n⟩

end Language

namespace DFA

/-- Over a finite alphabet, a finite-state `DFA` accepts a language of polynomial growth if and
only if it has no cycle branching. -/
theorem hasPolyGrowth_accepts_iff_not_hasCycleBranching {α σ : Type*} [Fintype σ] [Finite α]
    (D : DFA α σ) : D.accepts.HasPolyGrowth ↔ ¬ D.HasCycleBranching := by
  constructor
  · intro ⟨C, c, hC⟩ hcb
    obtain ⟨pIn, pOut, M, hM, hpow⟩ := DFA.exists_pow_le_card_accepts_length_eq hcb
    let K := pIn.length + pOut.length + 1
    obtain ⟨r, hr⟩ := exists_mul_succ_pow_lt_two_pow (C * (M + K) ^ c) c
    let n := pIn.length + r * M + pOut.length
    have h2r : 2 ^ r ≤ C * (n + 1) ^ c := (hpow r).trans (hC n).2
    have hn_le : n + 1 ≤ (M + K) * (r + 1) := by
      have h1 : r * M ≤ (M + K) * r := by
        rw [mul_comm r M]
        exact Nat.mul_le_mul_right r (Nat.le_add_right M K)
      have h2 : pIn.length + pOut.length + 1 ≤ M + K := by omega
      calc
        n + 1 = r * M + (pIn.length + pOut.length + 1) := by dsimp [n]; omega
        _ ≤ (M + K) * r + (M + K) := Nat.add_le_add h1 h2
        _ = (M + K) * (r + 1) := by rw [Nat.mul_add, Nat.mul_one]
    have hbound : C * (n + 1) ^ c ≤ C * (M + K) ^ c * (r + 1) ^ c := by
      calc
        C * (n + 1) ^ c ≤ C * ((M + K) * (r + 1)) ^ c :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn_le c)
        _ = C * (M + K) ^ c * (r + 1) ^ c := by rw [Nat.mul_pow, mul_assoc]
    omega
  · intro hnb
    obtain ⟨R, hR⟩ := DFA.accepts_eq_iUnion_starChain_of_not_hasCycleBranching hnb
    rw [hR]
    exact Language.HasPolyGrowth.biUnion R (fun p ↦ Language.starChain p.1 p.2)
      fun p _ ↦ Language.hasPolyGrowth_starChain p.1 p.2

end DFA

namespace Language

/-- **Szilard–Yu–Zhuang–Salomaa theorem (1992, Theorem 3).** Over a finite alphabet, a regular
language has polynomial growth if and only if it is a finite union of `Language.starChain`
languages. -/
theorem IsRegular.hasPolyGrowth_iff_exists_finset_starChain {α : Type*} [Finite α]
    {L : Language α} (hreg : L.IsRegular) :
    L.HasPolyGrowth ↔
      ∃ R : Finset (List α × List (List α × List α)), L = ⋃ p ∈ R, Language.starChain p.1 p.2 := by
  constructor
  · intro hpoly
    obtain ⟨σ, _, D, hD⟩ := hreg
    subst hD
    have hnb : ¬ D.HasCycleBranching :=
      (DFA.hasPolyGrowth_accepts_iff_not_hasCycleBranching D).mp hpoly
    exact DFA.accepts_eq_iUnion_starChain_of_not_hasCycleBranching hnb
  · rintro ⟨R, rfl⟩
    exact Language.HasPolyGrowth.biUnion R (fun p ↦ Language.starChain p.1 p.2)
      fun p _ ↦ Language.hasPolyGrowth_starChain p.1 p.2

end Language

end SzilardYuZhuangSalomaa

section Witnesses

namespace Language

/-- Concrete positive witness: `Language.starChain [0] [([0, 1], [1])]` has polynomial growth. -/
theorem hasPolyGrowth_starChain_example :
    (Language.starChain ([0] : List ℕ) [([0, 1], [1])]).HasPolyGrowth :=
  Language.hasPolyGrowth_starChain [0] [([0, 1], [1])]

/-- The star-chain witness contains `[0] ++ (replicate n [0, 1]).flatten ++ [1]` for every `n`. -/
theorem mem_starChain_example_replicate (n : ℕ) :
    [0] ++ (List.replicate n [0, 1]).flatten ++ [1] ∈
      Language.starChain ([0] : List ℕ) [([0, 1], [1])] := by
  rw [Language.mem_starChain_cons_iff]
  refine ⟨n, [1], ?_, rfl⟩
  rw [Language.starChain_nil]
  exact Set.mem_singleton [1]

end Language

namespace DFA

/-- Four-state `DFA` over `Bool` recognizing `({[false, true], [true, false]} : Language Bool)∗`. -/
def twoPairsStarDFA : DFA Bool (Fin 4) where
  step q b :=
    if q = 0 then (if b then 2 else 1)
    else if q = 1 then (if b then 0 else 3)
    else if q = 2 then (if b then 3 else 0)
    else 3
  start := 0
  accept := {0}

/-- Definitional unfolding of `DFA.twoPairsStarDFA`. -/
theorem twoPairsStarDFA_def :
    twoPairsStarDFA =
      { step := fun q b ↦
          if q = 0 then (if b then 2 else 1)
          else if q = 1 then (if b then 0 else 3)
          else if q = 2 then (if b then 3 else 0)
          else 3
        start := 0
        accept := {0} } :=
  rfl

/-- Initial state of `DFA.twoPairsStarDFA`. -/
@[simp, grind =]
theorem twoPairsStarDFA_start : twoPairsStarDFA.start = 0 :=
  rfl

/-- Transition function of `DFA.twoPairsStarDFA`. -/
@[simp, grind =]
theorem twoPairsStarDFA_step (q : Fin 4) (b : Bool) :
    twoPairsStarDFA.step q b =
      if q = 0 then (if b then 2 else 1)
      else if q = 1 then (if b then 0 else 3)
      else if q = 2 then (if b then 3 else 0)
      else 3 :=
  rfl

/-- Accepting set of `DFA.twoPairsStarDFA`. -/
@[simp, grind =]
theorem twoPairsStarDFA_accept : twoPairsStarDFA.accept = {0} :=
  rfl

private lemma twoPairsStarDFA_evalFrom_three (w : List Bool) :
    twoPairsStarDFA.evalFrom 3 w = 3 := by
  induction w with
  | nil => rfl
  | cons b t ih => simpa using ih

private lemma twoPairsStarDFA_evalFrom_zero_iff (w : List Bool) :
    twoPairsStarDFA.evalFrom 0 w = 0 ↔
      w ∈ ({[false, true], [true, false]} : Language Bool)∗ := by
  have hstep_pairs : ∀ {L : List (List Bool)},
      (∀ y ∈ L, y = [false, true] ∨ y = [true, false]) →
      twoPairsStarDFA.evalFrom 0 L.flatten = 0 := by
    intro L hL
    induction L with
    | nil => rfl
    | cons y L ih =>
      rw [List.flatten_cons, DFA.evalFrom_of_append]
      have hy : y = [false, true] ∨ y = [true, false] := hL y List.mem_cons_self
      have hy0 : twoPairsStarDFA.evalFrom 0 y = 0 := by
        rcases hy with rfl | rfl <;> decide
      rw [hy0]
      exact ih fun z hz ↦ hL z (List.mem_cons_of_mem y hz)
  constructor
  · intro hw
    have hstrong : ∀ n : ℕ, ∀ u : List Bool, u.length = n → twoPairsStarDFA.evalFrom 0 u = 0 →
        u ∈ ({[false, true], [true, false]} : Language Bool)∗ := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro u hun hu
        rcases u with _ | ⟨a, _ | ⟨b, t⟩⟩
        · exact Language.nil_mem_kstar _
        · cases a <;> simp at hu
        · have hu' : twoPairsStarDFA.evalFrom (twoPairsStarDFA.evalFrom 0 [a, b]) t = 0 := hu
          have ht_len : t.length < n := by simp only [List.length_cons] at hun; omega
          cases a <;> cases b
          · have h0 : twoPairsStarDFA.evalFrom 0 [false, false] = 3 := rfl
            rw [h0, twoPairsStarDFA_evalFrom_three] at hu'
            simp at hu'
          · have h0 : twoPairsStarDFA.evalFrom 0 [false, true] = 0 := rfl
            rw [h0] at hu'
            have ht_mem : t ∈ ({[false, true], [true, false]} : Language Bool)∗ :=
              ih t.length ht_len t rfl hu'
            rw [show false :: true :: t = [false, true] ++ t from rfl,
              ← Language.one_add_self_mul_kstar_eq_kstar
                ({[false, true], [true, false]} : Language Bool), Language.mem_add]
            right
            exact Language.append_mem_mul ((Language.mem_pair_language_iff _ _ _).mpr (Or.inl rfl))
              ht_mem
          · have h0 : twoPairsStarDFA.evalFrom 0 [true, false] = 0 := rfl
            rw [h0] at hu'
            have ht_mem : t ∈ ({[false, true], [true, false]} : Language Bool)∗ :=
              ih t.length ht_len t rfl hu'
            rw [show true :: false :: t = [true, false] ++ t from rfl,
              ← Language.one_add_self_mul_kstar_eq_kstar
                ({[false, true], [true, false]} : Language Bool), Language.mem_add]
            right
            exact Language.append_mem_mul ((Language.mem_pair_language_iff _ _ _).mpr (Or.inr rfl))
              ht_mem
          · have h0 : twoPairsStarDFA.evalFrom 0 [true, true] = 3 := rfl
            rw [h0, twoPairsStarDFA_evalFrom_three] at hu'
            simp at hu'
    exact hstrong w.length w rfl hw
  · intro hw
    rw [Language.mem_kstar] at hw
    rcases hw with ⟨L, rfl, hL⟩
    exact hstep_pairs fun y hy ↦ (Language.mem_pair_language_iff _ _ y).mp (hL y hy)

/-- `DFA.twoPairsStarDFA` recognizes `({[false, true], [true, false]} : Language Bool)∗`. -/
theorem accepts_twoPairsStarDFA :
    twoPairsStarDFA.accepts = ({[false, true], [true, false]} : Language Bool)∗ := by
  ext w
  rw [DFA.mem_accepts, DFA.eval, twoPairsStarDFA_start, twoPairsStarDFA_accept,
    Set.mem_singleton_iff]
  exact twoPairsStarDFA_evalFrom_zero_iff w

end DFA

namespace Language

private lemma flatMap_twoPairs_inj :
    ∀ {x₁ x₂ : List Bool}, x₁.length = x₂.length →
      x₁.flatMap (fun b ↦ if b then [false, true] else [true, false]) =
        x₂.flatMap (fun b ↦ if b then [false, true] else [true, false]) →
      x₁ = x₂
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | b₁ :: t₁, b₂ :: t₂, hlen, heq => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.flatMap_cons] at heq
    have hb_len : (if b₁ then [false, true] else [true, false]).length =
        (if b₂ then [false, true] else [true, false]).length := by
      cases b₁ <;> cases b₂ <;> rfl
    obtain ⟨hb_eq, ht_eq⟩ := List.append_inj heq hb_len
    have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
    subst hb
    congr 1
    exact flatMap_twoPairs_inj hlen ht_eq

private lemma length_flatMap_twoPairs (x : List Bool) :
    (x.flatMap fun b ↦ if b then [false, true] else [true, false]).length = 2 * x.length := by
  induction x with
  | nil => simp
  | cons b t ih =>
    cases b <;> simp [List.flatMap_cons, ih, Nat.mul_add]

/-- The regular language `({[false, true], [true, false]} : Language Bool)∗` is regular. -/
theorem isRegular_kstar_two_pairs :
    (({[false, true], [true, false]} : Language Bool)∗).IsRegular :=
  ⟨Fin 4, inferInstance, DFA.twoPairsStarDFA, DFA.accepts_twoPairsStarDFA⟩

/-- Negative witness: `({[false, true], [true, false]} : Language Bool)∗` does not have
polynomial growth. -/
theorem not_hasPolyGrowth_kstar_two_pairs :
    ¬ Language.HasPolyGrowth (({[false, true], [true, false]} : Language Bool)∗) := by
  intro ⟨C, c, hC⟩
  obtain ⟨r, hr⟩ := exists_mul_succ_pow_lt_two_pow (C * 3 ^ c) c
  let enc : (Fin r → Bool) → List Bool := fun f ↦
    ((List.finRange r).map f).flatMap fun b ↦ if b then [false, true] else [true, false]
  have henc_mem : ∀ f : Fin r → Bool,
      enc f ∈ {w : List Bool | w.length = 2 * r ∧
        w ∈ ({[false, true], [true, false]} : Language Bool)∗} := by
    intro f
    refine ⟨?_, ?_⟩
    · dsimp only [enc]
      rw [length_flatMap_twoPairs, List.length_map, List.length_finRange]
    · rw [show enc f = (((List.finRange r).map f).map
          fun b ↦ if b then [false, true] else [true, false]).flatten from List.flatMap_def]
      refine Language.join_mem_kstar fun y hy ↦ ?_
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      cases b <;> exact (mem_pair_language_iff _ _ _).mpr (by simp)
  have henc_inj : Function.Injective enc := fun f₁ f₂ h ↦ by
    have hlist := flatMap_twoPairs_inj (by simp) h
    funext i
    have hi := congrArg (fun l ↦ l[i.1]?) hlist
    simpa using hi
  have hfin : {w : List Bool | w.length = 2 * r ∧
      w ∈ ({[false, true], [true, false]} : Language Bool)∗}.Finite :=
    (finite_list_length_eq (2 * r)).subset fun _ hw ↦ hw.1
  have hcard : 2 ^ r ≤ {w : List Bool | w.length = 2 * r ∧
      w ∈ ({[false, true], [true, false]} : Language Bool)∗}.ncard := by
    have hle := Set.ncard_le_ncard_of_injOn (s := Set.univ) enc (fun f _ ↦ henc_mem f)
      (fun f₁ _ f₂ _ h ↦ henc_inj h) hfin
    simpa using hle
  have hbound : C * (2 * r + 1) ^ c ≤ C * 3 ^ c * (r + 1) ^ c := by
    calc
      C * (2 * r + 1) ^ c ≤ C * (3 * (r + 1)) ^ c :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) c)
      _ = C * 3 ^ c * (r + 1) ^ c := by rw [Nat.mul_pow, mul_assoc]
  have h2r := hcard.trans (hC (2 * r)).2
  omega

/-- Negative representation witness: `({[false, true], [true, false]} : Language Bool)∗` is
regular yet cannot be written as a finite union of `Language.starChain` languages. -/
theorem not_exists_finset_starChain_kstar_two_pairs :
    ¬ ∃ R : Finset (List Bool × List (List Bool × List Bool)),
      ({[false, true], [true, false]} : Language Bool)∗ =
        ⋃ p ∈ R, Language.starChain p.1 p.2 := by
  rw [← isRegular_kstar_two_pairs.hasPolyGrowth_iff_exists_finset_starChain]
  exact not_hasPolyGrowth_kstar_two_pairs

end Language

end Witnesses
