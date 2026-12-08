/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.CommunicationComplexity.InteractiveProtocol

/-!
# Set Disjointness and Yao's Deterministic Communication Lower Bound

This module develops the two-party Boolean set-intersection indicator (`setIntersectIndicator`
over finite index types `ι` and `setDisjointness` over `Fin n`), constructs the canonical
complement-pair fooling set `{(a, ¬a) | a : ι → Bool}` of cardinality `2 ^ Fintype.card ι`,
and proves Yao's sharp deterministic interactive communication lower bounds `Fintype.card ι ≤ c`
(including when Alice's input is restricted to nonempty subsets) and `Fintype.card ι + 1 ≤ c` in
the public-blackboard model, together with matching `(Fintype.card ι + 1)`-bit upper bounds. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `CommunicationComplexity.setIntersectIndicator`: two-party Boolean indicator detecting whether
  two subsets of `ι` share a common element.
* `CommunicationComplexity.setDisjointness`: canonical `Fin n` specialization `DIS_n` of
  `setIntersectIndicator`.
* `CommunicationComplexity.complementPairFinset`: finite set of all `2 ^ Fintype.card ι`
  complement pairs `(a, fun i ↦ !a i)` in `(ι → Bool) × (ι → Bool)`.

## Main results

* `CommunicationComplexity.isFoolingSetForVal_setIntersectIndicator_false`,
  `CommunicationComplexity.isFoolingSet_setIntersectIndicator`,
  `CommunicationComplexity.isFoolingSet_setDisjointness`: fooling-set certificates at output
  `false` for the complement-pair family.
* `CommunicationComplexity.InteractiveProtocol.card_le_of_computes_setIntersectIndicator`,
  `CommunicationComplexity.InteractiveProtocol.le_of_computes_setDisjointness`: Yao's
  deterministic interactive communication lower bounds `Fintype.card ι ≤ c` and `n ≤ c`.
* `CommunicationComplexity.InteractiveProtocol.card_add_one_le_of_computes_setIntersectIndicator`,
  `CommunicationComplexity.InteractiveProtocol.add_one_le_of_computes_setDisjointness`: sharp
  `Fintype.card ι + 1 ≤ c` and `n + 1 ≤ c` blackboard lower bounds for nonempty index sets.
* `CommunicationComplexity.InteractiveProtocol.card_le_of_computes_nonemptySetIntersectIndicator`,
  `CommunicationComplexity.InteractiveProtocol.le_of_computes_nonemptySetDisjointness`: sharp
  `Fintype.card ι ≤ c` and `n ≤ c` lower bounds when Alice's input is restricted to nonempty
  subsets `{a : ι → Bool // ∃ i, a i = true}`.
* `CommunicationComplexity.exists_interactiveProtocol_computes_setDisjointness`,
  `CommunicationComplexity.exists_interactiveProtocol_computes_setIntersectIndicator`: matching
  explicit `(n + 1)`-bit and `(Fintype.card ι + 1)`-bit upper-bound protocols.

## References

* A. C.-C. Yao, *Some complexity questions related to distributive computing*, Proceedings of the
  11th Annual ACM Symposium on Theory of Computing (STOC 1979), pp. 209–213,
  doi:10.1145/800135.804414.
* E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997,
  Example 1.23, ISBN 0-521-56067-5.
* A. Rao and A. Yehudayoff, *Communication Complexity: and Applications*, Cambridge University
  Press, 2020, ISBN 978-1-108-49798-5.

## Tags

communication complexity, set disjointness, fooling set, interactive protocol, lower bound
-/

public section

namespace CommunicationComplexity

section SetDisjointness

variable {ι : Type*} [Fintype ι]

/-- Two-party Boolean set-intersection indicator on `(ι → Bool) × (ι → Bool)`, returning `true`
precisely when there exists `i : ι` with `p.1 i = true` and `p.2 i = true`. -/
@[expose] def setIntersectIndicator (p : (ι → Bool) × (ι → Bool)) : Bool :=
  decide (∃ i : ι, p.1 i = true ∧ p.2 i = true)

/-- Definitional unfolding of `setIntersectIndicator`. -/
lemma setIntersectIndicator_def (p : (ι → Bool) × (ι → Bool)) :
    setIntersectIndicator p = decide (∃ i : ι, p.1 i = true ∧ p.2 i = true) := by
  rfl

@[simp, grind =]
lemma setIntersectIndicator_eq_true_iff {p : (ι → Bool) × (ι → Bool)} :
    setIntersectIndicator p = true ↔ ∃ i : ι, p.1 i = true ∧ p.2 i = true := by
  exact decide_eq_true_iff

@[simp, grind =]
lemma setIntersectIndicator_eq_false_iff {p : (ι → Bool) × (ι → Bool)} :
    setIntersectIndicator p = false ↔ ∀ i : ι, p.1 i = true → p.2 i = false := by
  rw [setIntersectIndicator_def, decide_eq_false_iff_not]
  push Not
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  exact Bool.eq_false_iff.symm

/-- Symmetry of `setIntersectIndicator` under swapping Alice's and Bob's inputs. -/
theorem setIntersectIndicator_symm (a b : ι → Bool) :
    setIntersectIndicator (a, b) = setIntersectIndicator (b, a) := by
  apply Bool.eq_iff_iff.mpr
  simp [and_comm]

/-- Canonical `n`-bit set-intersection indicator `DIS_n : (Fin n → Bool) × (Fin n → Bool) → Bool`.
-/
@[expose] def setDisjointness (n : ℕ) : (Fin n → Bool) × (Fin n → Bool) → Bool :=
  setIntersectIndicator

/-- Definitional unfolding of `setDisjointness`. -/
lemma setDisjointness_def (n : ℕ) :
    setDisjointness n = setIntersectIndicator (ι := Fin n) := by
  rfl

@[simp, grind =]
lemma setDisjointness_eq_true_iff {n : ℕ} {p : (Fin n → Bool) × (Fin n → Bool)} :
    setDisjointness n p = true ↔ ∃ i : Fin n, p.1 i = true ∧ p.2 i = true := by
  exact setIntersectIndicator_eq_true_iff

@[simp, grind =]
lemma setDisjointness_eq_false_iff {n : ℕ} {p : (Fin n → Bool) × (Fin n → Bool)} :
    setDisjointness n p = false ↔ ∀ i : Fin n, p.1 i = true → p.2 i = false := by
  exact setIntersectIndicator_eq_false_iff

/-- Finite set of all `2 ^ |α|` complement pairs `(a, fun i ↦ !a i)` in
`(α → Bool) × (α → Bool)`. -/
@[expose] def complementPairFinset (α : Type*) [Fintype α] [DecidableEq α] :
    Finset ((α → Bool) × (α → Bool)) :=
  Finset.univ.map ⟨fun a : α → Bool ↦ (a, fun i ↦ !a i), fun _ _ h ↦ (Prod.mk.inj h).1⟩

@[simp, grind =]
lemma mem_complementPairFinset [DecidableEq ι] {p : (ι → Bool) × (ι → Bool)} :
    p ∈ complementPairFinset ι ↔ p.2 = fun i ↦ !p.1 i := by
  simp only [complementPairFinset, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro hp
    exact ⟨p.1, Prod.ext rfl hp.symm⟩

/-- The complement-pair family `complementPairFinset ι` has cardinality `2 ^ Fintype.card ι`. -/
@[simp]
theorem card_complementPairFinset [DecidableEq ι] :
    (complementPairFinset ι).card = 2 ^ Fintype.card ι := by
  simp [complementPairFinset]

private lemma setIntersectIndicator_complement_eq_false (a : ι → Bool) :
    setIntersectIndicator (a, fun i ↦ !a i) = false := by
  rw [setIntersectIndicator_eq_false_iff]
  intro i hai
  change a i = true at hai
  simp [hai]

private lemma setIntersectIndicator_cross_complement_ne_false {a₁ a₂ : ι → Bool}
    (ha : a₁ ≠ a₂) :
    setIntersectIndicator (a₁, fun j ↦ !a₂ j) ≠ false ∨
      setIntersectIndicator (a₂, fun j ↦ !a₁ j) ≠ false := by
  rcases Function.ne_iff.mp ha with ⟨i, hi⟩
  cases h₁ : a₁ i <;> cases h₂ : a₂ i
  · exact False.elim (hi (h₁.trans h₂.symm))
  · right
    suffices setIntersectIndicator (a₂, fun j ↦ !a₁ j) = true by simp [this]
    rw [setIntersectIndicator_eq_true_iff]
    exact ⟨i, h₂, by simp [h₁]⟩
  · left
    suffices setIntersectIndicator (a₁, fun j ↦ !a₂ j) = true by simp [this]
    rw [setIntersectIndicator_eq_true_iff]
    exact ⟨i, h₁, by simp [h₂]⟩
  · exact False.elim (hi (h₁.trans h₂.symm))

/-- The complement-pair family `{(a, ¬a)}` is a fooling set for `setIntersectIndicator` at witness
value `false`. -/
theorem isFoolingSetForVal_setIntersectIndicator_false :
    IsFoolingSetForVal (setIntersectIndicator (ι := ι)) false
      {p : (ι → Bool) × (ι → Bool) | p.2 = fun i ↦ !p.1 i} := by
  rw [isFoolingSetForVal_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩ (rfl : b = fun i ↦ !a i)
    exact setIntersectIndicator_complement_eq_false a
  · rintro ⟨a₁, b₁⟩ (rfl : b₁ = fun i ↦ !a₁ i) ⟨a₂, b₂⟩ (rfl : b₂ = fun i ↦ !a₂ i) hne
    exact setIntersectIndicator_cross_complement_ne_false fun h ↦ hne (by subst h; rfl)

/-- `complementPairFinset ι` is a fooling set for `setIntersectIndicator`. -/
theorem isFoolingSet_setIntersectIndicator [DecidableEq ι] :
    IsFoolingSet (setIntersectIndicator (ι := ι))
      (complementPairFinset ι : Set ((ι → Bool) × (ι → Bool))) := by
  refine isFoolingSetForVal_setIntersectIndicator_false.isFoolingSet.mono ?_
  intro p hp
  exact mem_complementPairFinset.mp hp

/-- `complementPairFinset (Fin n)` is a fooling set for `setDisjointness n`. -/
theorem isFoolingSet_setDisjointness (n : ℕ) :
    IsFoolingSet (setDisjointness n)
      (complementPairFinset (Fin n) : Set ((Fin n → Bool) × (Fin n → Bool))) := by
  exact isFoolingSet_setIntersectIndicator

/-- **Yao's Deterministic Set-Disjointness Lower Bound** (index-polymorphic form): any `c`-bit
deterministic interactive protocol computing `setIntersectIndicator` over `ι` requires at least
`Fintype.card ι` bits of communication. -/
theorem InteractiveProtocol.card_le_of_computes_setIntersectIndicator {c : ℕ}
    {P : InteractiveProtocol (ι → Bool) (ι → Bool) Bool c}
    (hP : P.Computes (setIntersectIndicator (ι := ι))) :
    Fintype.card ι ≤ c := by
  classical
  have hpow : 2 ^ Fintype.card ι ≤ 2 ^ c := by
    rw [← card_complementPairFinset (ι := ι)]
    exact P.card_foolingSet_le_two_pow hP isFoolingSet_setIntersectIndicator
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

/-- **Sharp Blackboard Set-Disjointness Lower Bound** (index-polymorphic form): on any nonempty
finite index type `ι`, any `c`-bit deterministic interactive protocol whose output is determined
by the public transcript alone requires `Fintype.card ι + 1 ≤ c` bits to compute
`setIntersectIndicator`. -/
theorem InteractiveProtocol.card_add_one_le_of_computes_setIntersectIndicator [Nonempty ι] {c : ℕ}
    {P : InteractiveProtocol (ι → Bool) (ι → Bool) Bool c}
    (hP : P.Computes (setIntersectIndicator (ι := ι))) :
    Fintype.card ι + 1 ≤ c := by
  classical
  rcases ‹Nonempty ι› with ⟨i₀⟩
  let F := complementPairFinset ι
  let pTrue : (ι → Bool) × (ι → Bool) := (fun _ ↦ true, fun _ ↦ true)
  -- Step 1: Transcripts distinguish all `2 ^ |ι|` pairs of `complementPairFinset ι`.
  have hinj : Set.InjOn (fun p : (ι → Bool) × (ι → Bool) ↦ P.transcript p.1 p.2)
      (F : Set ((ι → Bool) × (ι → Bool))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    exact subsingleton_inter_of_isCombRectangle_of_isFoolingSet
      (P.isCombRectangle_transcriptFiber (P.transcript p₁.1 p₁.2))
      (P.isMonochromatic_transcriptFiber hP (P.transcript p₁.1 p₁.2))
      isFoolingSet_setIntersectIndicator ⟨rfl, hp₁⟩ ⟨heq.symm, hp₂⟩
  -- Step 2: The all-ones input `(fun _ ↦ true, fun _ ↦ true)` maps to a fresh transcript.
  let imgF := F.image (fun p : (ι → Bool) × (ι → Bool) ↦ P.transcript p.1 p.2)
  have hnotMem : P.transcript pTrue.1 pTrue.2 ∉ imgF := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨q, hq, htr⟩
    have hq_val : setIntersectIndicator q = false := by
      rw [← setIntersectIndicator_complement_eq_false q.1, ← mem_complementPairFinset.mp hq]
    have hp_val : setIntersectIndicator pTrue = true := by
      rw [setIntersectIndicator_eq_true_iff]
      exact ⟨i₀, rfl, rfl⟩
    have hmono : setIntersectIndicator q = setIntersectIndicator pTrue :=
      P.isMonochromatic_transcriptFiber hP (P.transcript q.1 q.2)
        (P.mem_transcriptFiber.mpr rfl) (P.mem_transcriptFiber.mpr htr.symm)
    rw [hq_val, hp_val] at hmono
    exact Bool.false_ne_true hmono
  -- Step 3: Compare transcript image cardinality `2 ^ |ι| + 1` against `2 ^ c`.
  have hcard : 2 ^ Fintype.card ι + 1 ≤ 2 ^ c := by
    calc
      2 ^ Fintype.card ι + 1 = imgF.card + 1 := by
        rw [Finset.card_image_of_injOn hinj, card_complementPairFinset]
      _ = (insert (P.transcript pTrue.1 pTrue.2) imgF).card :=
        (Finset.card_insert_of_notMem hnotMem).symm
      _ ≤ Fintype.card (Fin c → Bool) := Finset.card_le_univ _
      _ = 2 ^ c := by simp
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ c ≤ 2 ^ Fintype.card ι :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ hlt)
  omega

/-- **Yao's Deterministic Set-Disjointness Lower Bound** (`Fin n` form): any `c`-bit deterministic
interactive protocol computing `setDisjointness n` requires `n ≤ c` bits of communication. -/
theorem InteractiveProtocol.le_of_computes_setDisjointness {n c : ℕ}
    {P : InteractiveProtocol (Fin n → Bool) (Fin n → Bool) Bool c}
    (hP : P.Computes (setDisjointness n)) :
    n ≤ c := by
  simpa [setDisjointness_def] using P.card_le_of_computes_setIntersectIndicator hP

/-- **Sharp Blackboard Set-Disjointness Lower Bound** (`Fin n` form): for `0 < n`, any `c`-bit
deterministic interactive protocol computing `setDisjointness n` satisfies `n + 1 ≤ c`. -/
theorem InteractiveProtocol.add_one_le_of_computes_setDisjointness {n c : ℕ} (hn : 0 < n)
    {P : InteractiveProtocol (Fin n → Bool) (Fin n → Bool) Bool c}
    (hP : P.Computes (setDisjointness n)) :
    n + 1 ≤ c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [setDisjointness_def] using P.card_add_one_le_of_computes_setIntersectIndicator hP

private lemma le_of_two_pow_sub_one_le_two_pow {m c : ℕ} (hm : 2 ≤ m)
    (h : 2 ^ m - 1 ≤ 2 ^ c) : m ≤ c := by
  by_contra hlt
  push Not at hlt
  have hle : c ≤ m - 1 := Nat.le_sub_one_of_lt hlt
  have hpow : 2 ^ c ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) hle
  have h1 : 2 ≤ 2 ^ (m - 1) := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  omega

/-- **Nonempty-Left-Set Disjointness Lower Bound** (index-polymorphic form): even when Alice's
input is restricted to nonempty subsets `{a : ι → Bool // ∃ i, a i = true}`, any `c`-bit
deterministic interactive protocol computing set intersection still requires `Fintype.card ι ≤ c`
rounds. -/
theorem InteractiveProtocol.card_le_of_computes_nonemptySetIntersectIndicator {c : ℕ}
    {P : InteractiveProtocol {a : ι → Bool // ∃ i, a i = true} (ι → Bool) Bool c}
    (hP : P.Computes (fun p ↦ setIntersectIndicator (p.1.1, p.2))) :
    Fintype.card ι ≤ c := by
  classical
  rcases lt_trichotomy (Fintype.card ι) 1 with h0 | h1 | h2
  · have : Fintype.card ι = 0 := Nat.lt_one_iff.mp h0
    omega
  · -- Step 1: When `|ι| = 1`, a 0-bit protocol has constant output and cannot separate inputs.
    rw [h1]
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    rcases hne with ⟨i₀⟩
    let aTrue : {a : ι → Bool // ∃ i, a i = true} := ⟨fun _ ↦ true, ⟨i₀, rfl⟩⟩
    by_contra hc0
    push Not at hc0
    have hcz : c = 0 := Nat.lt_one_iff.mp hc0
    subst hcz
    have ht : P.transcript aTrue (fun _ ↦ true) = P.transcript aTrue (fun _ ↦ false) := by
      ext x
      exact Fin.elim0 x
    have hrun : P.run aTrue (fun _ ↦ true) = P.run aTrue (fun _ ↦ false) := by
      simp [InteractiveProtocol.run_eq, ht]
    have hrun' : setIntersectIndicator (aTrue.1, fun _ : ι ↦ true) =
        setIntersectIndicator (aTrue.1, fun _ : ι ↦ false) :=
      (hP aTrue (fun _ ↦ true)).symm.trans (hrun.trans (hP aTrue (fun _ ↦ false)))
    have htrue : setIntersectIndicator (aTrue.1, fun _ : ι ↦ true) = true := by
      rw [setIntersectIndicator_eq_true_iff]
      exact ⟨i₀, rfl, rfl⟩
    have hfalse : setIntersectIndicator (aTrue.1, fun _ : ι ↦ false) = false := by
      rw [setIntersectIndicator_eq_false_iff]
      intro _ _
      rfl
    rw [htrue, hfalse] at hrun'
    exact Bool.false_ne_true hrun'.symm
  · -- Step 2: When `|ι| ≥ 2`, the nonempty complement-pair family forms a fooling set of size
    -- `2 ^ |ι| - 1`.
    have hm : 2 ≤ Fintype.card ι := h2
    let fSub : {a : ι → Bool // ∃ i, a i = true} × (ι → Bool) → Bool :=
      fun p ↦ setIntersectIndicator (p.1.1, p.2)
    let emb : {a : ι → Bool // ∃ i, a i = true} ↪
        {a : ι → Bool // ∃ i, a i = true} × (ι → Bool) :=
      ⟨fun a ↦ (a, fun i ↦ !a.1 i), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    let F : Finset ({a : ι → Bool // ∃ i, a i = true} × (ι → Bool)) := Finset.univ.map emb
    have hF_fool : IsFoolingSetForVal fSub false
        (F : Set ({a : ι → Bool // ∃ i, a i = true} × (ι → Bool))) := by
      rw [isFoolingSetForVal_iff]
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases Finset.mem_map.mp hp with ⟨a, _, rfl⟩
        exact setIntersectIndicator_complement_eq_false a.1
      · intro p₁ hp₁ p₂ hp₂ hne
        rcases Finset.mem_map.mp hp₁ with ⟨a₁, _, rfl⟩
        rcases Finset.mem_map.mp hp₂ with ⟨a₂, _, rfl⟩
        exact setIntersectIndicator_cross_complement_ne_false
          fun h ↦ hne (by congr 1; exact Subtype.ext h)
    -- Step 3: Deduce `Fintype.card ι ≤ c` from `2 ^ |ι| - 1 ≤ 2 ^ c`.
    have hF_card : F.card = 2 ^ Fintype.card ι - 1 := by
      rw [Finset.card_map, Finset.card_univ]
      have hcompl : Fintype.card {a : ι → Bool // ¬ ∃ i, a i = true} =
          Fintype.card (ι → Bool) - Fintype.card {a : ι → Bool // ∃ i, a i = true} :=
        Fintype.card_subtype_compl (fun a : ι → Bool ↦ ∃ i, a i = true)
      have hle : Fintype.card {a : ι → Bool // ∃ i, a i = true} ≤ Fintype.card (ι → Bool) :=
        Fintype.card_subtype_le _
      have huniq : Fintype.card {a : ι → Bool // ¬ ∃ i, a i = true} = 1 := by
        refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ false, by simp⟩, ?_⟩
        rintro ⟨a, ha⟩
        ext i
        push Not at ha
        exact Bool.eq_false_iff.mpr (ha i)
      have htot : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by simp
      omega
    have hbound : 2 ^ Fintype.card ι - 1 ≤ 2 ^ c := by
      rw [← hF_card]
      exact P.card_foolingSet_le_two_pow hP hF_fool.isFoolingSet
    exact le_of_two_pow_sub_one_le_two_pow hm hbound

/-- **Nonempty-Left-Set Disjointness Lower Bound** (`Fin n` form): any `c`-bit deterministic
interactive protocol computing `setDisjointness n` when Alice's input is restricted to
`{a : Fin n → Bool // ∃ i, a i = true}` satisfies `n ≤ c`. -/
theorem InteractiveProtocol.le_of_computes_nonemptySetDisjointness {n c : ℕ}
    {P : InteractiveProtocol {a : Fin n → Bool // ∃ i, a i = true} (Fin n → Bool) Bool c}
    (hP : P.Computes (fun p ↦ setDisjointness n (p.1.1, p.2))) :
    n ≤ c := by
  simpa [setDisjointness_def] using P.card_le_of_computes_nonemptySetIntersectIndicator hP

/-- Tight upper bound on `Fin n`: `setDisjointness n` is computed by an explicit `(n + 1)`-bit
deterministic interactive protocol in which Alice transmits all `n` bits of her input and Bob
writes the resulting intersection bit onto the blackboard. -/
theorem exists_interactiveProtocol_computes_setDisjointness (n : ℕ) :
    ∃ P : InteractiveProtocol (Fin n → Bool) (Fin n → Bool) Bool (n + 1),
      P.Computes (setDisjointness n) := by
  let P : InteractiveProtocol (Fin n → Bool) (Fin n → Bool) Bool (n + 1) :=
    { aliceSpeaks := fun t _ ↦ decide (t.val < n)
      aliceBit := fun t a _ ↦ if ht : t.val < n then a ⟨t.val, ht⟩ else false
      bobBit := fun t b hist ↦
        if ht : t.val = n then
          decide (∃ i : Fin n, hist ⟨i.val, by omega⟩ = true ∧ b i = true)
        else false
      out := fun τ ↦ τ ⟨n, Nat.lt_succ_self n⟩ }
  refine ⟨P, fun a b ↦ ?_⟩
  -- Step 1: During the first `n` rounds, Alice records `a 0, ..., a (n - 1)` on the blackboard.
  have hpre : ∀ (r : ℕ) (hr : r ≤ n) (j : Fin r),
      P.partialTranscript a b r (Nat.le_succ_of_le hr) j = a ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ := by
    intro r
    induction r with
    | zero =>
      intro _ j
      exact Fin.elim0 j
    | succ m ih =>
      intro hm j
      by_cases hj : j.val < m
      · rw [P.partialTranscript_succ_lt a b m (Nat.le_succ_of_le hm) hj]
        exact ih (Nat.le_of_succ_le hm) ⟨j.val, hj⟩
      · have hjm : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.isLt hj)
        subst hjm
        rw [P.partialTranscript_succ_self a b m (Nat.le_succ_of_le hm)]
        have hlt : m < n := hm
        simp [P, hlt]
  -- Step 2: In round `n`, Bob outputs `setDisjointness n (a, b)` using Alice's prefix.
  change P.partialTranscript a b (n + 1) le_rfl ⟨n, Nat.lt_succ_self n⟩ = setDisjointness n (a, b)
  rw [P.partialTranscript_succ_self a b n le_rfl, InteractiveProtocol.stepBit_eq]
  have hnot :
      P.aliceSpeaks ⟨n, Nat.lt_succ_self n⟩
        (P.partialTranscript a b n (Nat.le_succ n)) = false := by
    simp [P]
  rw [hnot]
  dsimp only [P]
  simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff, setDisjointness_eq_true_iff]
  refine exists_congr fun i ↦ ?_
  rw [hpre n le_rfl i]

/-- Tight upper bound over any finite index type `ι`: `setIntersectIndicator` is computed by an
explicit `(Fintype.card ι + 1)`-bit deterministic interactive protocol. -/
theorem exists_interactiveProtocol_computes_setIntersectIndicator :
    ∃ P : InteractiveProtocol (ι → Bool) (ι → Bool) Bool (Fintype.card ι + 1),
      P.Computes (setIntersectIndicator (ι := ι)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rcases exists_interactiveProtocol_computes_setDisjointness (Fintype.card ι) with ⟨P₀, hP₀⟩
  let P₁ : InteractiveProtocol (ι → Bool) (ι → Bool) Bool (Fintype.card ι + 1) :=
    { aliceSpeaks := P₀.aliceSpeaks
      aliceBit := fun t a hist ↦ P₀.aliceBit t (a ∘ e.symm) hist
      bobBit := fun t b hist ↦ P₀.bobBit t (b ∘ e.symm) hist
      out := P₀.out }
  refine ⟨P₁, fun a b ↦ ?_⟩
  have htr : ∀ (m : ℕ) (hm : m ≤ Fintype.card ι + 1),
      P₁.partialTranscript a b m hm = P₀.partialTranscript (a ∘ e.symm) (b ∘ e.symm) m hm := by
    intro m
    induction m with
    | zero =>
      intro _
      ext x
      exact Fin.elim0 x
    | succ r ih =>
      intro hr
      ext j
      by_cases hj : j.val < r
      · rw [P₁.partialTranscript_succ_lt a b r hr hj,
          P₀.partialTranscript_succ_lt _ _ r hr hj, ih (Nat.le_of_succ_le hr)]
      · have hjr : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.isLt hj)
        subst hjr
        rw [P₁.partialTranscript_succ_self a b r hr,
          P₀.partialTranscript_succ_self _ _ r hr, ih (Nat.le_of_succ_le hr)]
        cases hsp :
          P₀.aliceSpeaks ⟨r, hr⟩
            (P₀.partialTranscript (a ∘ e.symm) (b ∘ e.symm) r (Nat.le_of_succ_le hr)) <;>
          simp [P₁, InteractiveProtocol.stepBit_eq, hsp]
  change P₁.run a b = setIntersectIndicator (a, b)
  rw [InteractiveProtocol.run_eq, InteractiveProtocol.transcript_eq, htr _ le_rfl,
    ← InteractiveProtocol.transcript_eq, ← InteractiveProtocol.run_eq,
    hP₀ (a ∘ e.symm) (b ∘ e.symm)]
  apply Bool.eq_iff_iff.mpr
  simp only [setDisjointness_eq_true_iff, setIntersectIndicator_eq_true_iff, Function.comp_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨e i, by simpa using hi⟩⟩

end SetDisjointness

end CommunicationComplexity
