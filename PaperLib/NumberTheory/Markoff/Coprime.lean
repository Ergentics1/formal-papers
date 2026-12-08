/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Coprime.Basic
public import TauCeti.NumberTheory.Markoff.Coprime
public import TauCeti.NumberTheory.Markoff.Tree

import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Int.Basic

/-!
# Markoff Numbers, Pairwise Coprimality, Quadratic Obstructions, and Frobenius's Conjecture

This module builds directly on `TauCeti.NumberTheory.Markoff.{Basic,Coprime,Descent,Tree}` to
develop the fundamental divisibility and congruence theory of positive Markoff triples and Markoff
numbers, together with the canonical (under standard Lean axioms) formulation of Frobenius's
Markoff uniqueness conjecture.

Every declaration in this module uses only standard Lean axioms (zero `megatheorem`, zero
`@[megatheorem_corollary]`, zero `sorry`, zero custom axioms).

## Main declarations

- **Markoff numbers**: `TauCeti.IsMarkoffNumber`, `TauCeti.isMarkoffNumber_def`,
  `TauCeti.isMarkoffNumber_iff`, `TauCeti.IsMarkoffNumber.pos`, `TauCeti.IsMarkoffNumber.one_le`,
  `TauCeti.isMarkoffNumber_of_mem_positiveMarkoffTriples`,
  `TauCeti.IsMarkoffNumber.exists_mem_positiveMarkoffTriples_max`,
  `TauCeti.IsMarkoffNumber.exists_ordered_triple`, concrete positive witnesses (`1`, `2`, `5`,
  `13`, `29`), and negative witnesses (`0`, `3`, `4`, `6`, `7`, `11`).
- **Pairwise coprimality**: `TauCeti.isCoprime_of_mem_positiveMarkoffTriples`,
  `TauCeti.not_three_dvd_of_mem_positiveMarkoffTriples`,
  `TauCeti.not_three_dvd_of_isMarkoffNumber`, and `TauCeti.isCoprime_markoffVieta_self`.
- **Singular vs. non-singular triples**: `TauCeti.IsSingularMarkoffTriple`,
  `TauCeti.isSingularMarkoffTriple_def`, `TauCeti.isSingularMarkoffTriple_iff`,
  `TauCeti.forall_le_two_iff_exists_eq_of_mem_positiveMarkoffTriples`,
  `TauCeti.forall_le_two_iff_exists_ne_eq_of_mem_positiveMarkoffTriples`,
  `TauCeti.isSingularMarkoffTriple_tfae`,
  `TauCeti.injective_of_mem_positiveMarkoffTriples_of_not_isSingular`, and
  `TauCeti.existsUnique_max_gt_two_of_not_isSingular`.
- **Quadratic residue obstruction**: `TauCeti.exists_modEq_and_dvd_sq_add_one`,
  `TauCeti.IsMarkoffNumber.exists_dvd_sq_add_one`,
  `TauCeti.IsMarkoffNumber.isSquare_neg_one_zmod`,
  `TauCeti.IsMarkoffNumber.mod_four_eq_one_of_prime_dvd`,
  `TauCeti.IsMarkoffNumber.not_four_dvd`, `TauCeti.IsMarkoffNumber.mod_four_ne_three`,
  `TauCeti.IsMarkoffNumber.mod_four_eq_one_or_two`, and
  `TauCeti.IsMarkoffNumber.exists_eq_sq_add_sq`.
- **Frobenius's Markoff uniqueness conjecture**: `TauCeti.MarkoffUniquenessAt`,
  `TauCeti.markoffUniquenessAt_def`, `TauCeti.markoffUniquenessAt_iff`,
  `TauCeti.MarkoffUniquenessConjecture`, `TauCeti.markoffUniquenessConjecture_def`,
  `TauCeti.markoffUniquenessConjecture_iff`, `TauCeti.markoffUniquenessAt_iff_ordered`,
  `TauCeti.markoffUniquenessConjecture_iff_ordered`, and unconditional base cases
  `TauCeti.markoffUniquenessAt_one`, `TauCeti.markoffUniquenessAt_two`,
  `TauCeti.markoffUniquenessAt_five`, `TauCeti.markoffUniquenessAt_thirteen`,
  `TauCeti.markoffUniquenessAt_twenty_nine`.
-/

@[expose] public section

namespace TauCeti

open Finset

/-! ### 1. Markoff numbers -/

/-- An integer `q` is a *Markoff number* if it appears as a coordinate of some positive Markoff
triple `x ∈ positiveMarkoffTriples`. -/
def IsMarkoffNumber (q : ℤ) : Prop :=
  ∃ x ∈ positiveMarkoffTriples, ∃ i : Fin 3, x i = q

/-- Definitional equality for `TauCeti.IsMarkoffNumber`. -/
lemma isMarkoffNumber_def (q : ℤ) :
    IsMarkoffNumber q = (∃ x ∈ positiveMarkoffTriples, ∃ i : Fin 3, x i = q) :=
  rfl

/-- Unfolding characterization of `TauCeti.IsMarkoffNumber`. -/
@[simp, grind =]
theorem isMarkoffNumber_iff {q : ℤ} :
    IsMarkoffNumber q ↔ ∃ x ∈ positiveMarkoffTriples, ∃ i : Fin 3, x i = q :=
  Iff.rfl

/-- Every coordinate of a positive Markoff triple is a Markoff number. -/
theorem isMarkoffNumber_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (i : Fin 3) : IsMarkoffNumber (x i) :=
  ⟨x, hx, i, rfl⟩

/-- Every Markoff number is strictly positive. -/
theorem IsMarkoffNumber.pos {q : ℤ} (hq : IsMarkoffNumber q) : 0 < q := by
  obtain ⟨x, hx, i, rfl⟩ := hq
  exact (mem_positiveMarkoffTriples.mp hx).2 i

/-- Every Markoff number is at least `1`. -/
theorem IsMarkoffNumber.one_le {q : ℤ} (hq : IsMarkoffNumber q) : 1 ≤ q :=
  hq.pos

/-- Every Markoff number is nonzero. -/
theorem IsMarkoffNumber.ne_zero {q : ℤ} (hq : IsMarkoffNumber q) : q ≠ 0 :=
  hq.pos.ne'

/-- No nonpositive integer is a Markoff number. -/
theorem not_isMarkoffNumber_of_nonpos {q : ℤ} (hq : q ≤ 0) : ¬ IsMarkoffNumber q :=
  fun h ↦ hq.not_gt h.pos

/-- `0` is not a Markoff number. -/
theorem not_isMarkoffNumber_zero : ¬ IsMarkoffNumber 0 :=
  not_isMarkoffNumber_of_nonpos le_rfl

/-- By `S₃`-symmetry of `positiveMarkoffTriples`, any Markoff number `q` can be placed at any
chosen coordinate index `i : Fin 3`. -/
theorem IsMarkoffNumber.exists_mem_positiveMarkoffTriples_at {q : ℤ} (hq : IsMarkoffNumber q)
    (i : Fin 3) : ∃ x ∈ positiveMarkoffTriples, x i = q := by
  obtain ⟨y, hy, j, rfl⟩ := hq
  refine ⟨y ∘ Equiv.swap i j, comp_perm_mem_positiveMarkoffTriples_iff.mpr hy, ?_⟩
  simp

/-- Every Markoff number `q` occurs as the middle coordinate (and largest coordinate) of some
positive Markoff triple. -/
theorem IsMarkoffNumber.exists_mem_positiveMarkoffTriples_max {q : ℤ} (hq : IsMarkoffNumber q) :
    ∃ x ∈ positiveMarkoffTriples, x 1 = q ∧ ∀ i, x i ≤ q := by
  obtain ⟨y, hy, hy1⟩ := hq.exists_mem_positiveMarkoffTriples_at 1
  have hdesc : ∀ (n : ℕ) (z : Fin 3 → ℤ), z ∈ positiveMarkoffTriples → z 1 = q →
      (∑ k, z k).toNat = n → ∃ x ∈ positiveMarkoffTriples, x 1 = q ∧ ∀ i, x i ≤ q := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z hz hz1 hn
      by_cases hmax : ∀ i, z i ≤ q
      · exact ⟨z, hz, hz1, hmax⟩
      · obtain ⟨j, hjmax⟩ := Finite.exists_max z
        have hj_gt : q < z j := by
          push Not at hmax
          obtain ⟨i, hi⟩ := hmax
          exact hi.trans_le (hjmax i)
        have hj_ne1 : j ≠ 1 := fun h ↦ hj_gt.ne' (by simpa [h] using hz1)
        have hzne1 : z ≠ 1 := fun h ↦ by
          have hzj := congrFun h j
          have hz1' := congrFun h 1
          simp only [Pi.one_apply] at hzj hz1'
          omega
        have hlt := markoffVieta_apply_self_lt hz hjmax hzne1
        have hz' := markoffVieta_mem_positiveMarkoffTriples hz j
        have hz'1 : markoffVieta j z 1 = q := by
          rw [markoffVieta_apply_of_ne hj_ne1.symm, hz1]
        have hsum_z_pos : 0 < ∑ k, z k :=
          Finset.sum_pos (fun k _ ↦ (mem_positiveMarkoffTriples.mp hz).2 k) ⟨0, by simp⟩
        have hsum_pos : 0 < ∑ k, markoffVieta j z k :=
          Finset.sum_pos (fun k _ ↦ (mem_positiveMarkoffTriples.mp hz').2 k) ⟨0, by simp⟩
        have hsum_lt : (∑ k, markoffVieta j z k).toNat < n := by
          rw [← hn, sum_markoffVieta]
          omega
        exact ih _ hsum_lt _ hz' hz'1 rfl
  exact hdesc _ y hy hy1 rfl

/-- Every Markoff number `q` belongs to an ordered positive Markoff triple `0 < a ≤ b ≤ q` with
`a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q`. -/
theorem IsMarkoffNumber.exists_ordered_triple {q : ℤ} (hq : IsMarkoffNumber q) :
    ∃ a b : ℤ, 0 < a ∧ a ≤ b ∧ b ≤ q ∧ a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q := by
  obtain ⟨x, hx, hx1, hmax⟩ := hq.exists_mem_positiveMarkoffTriples_max
  obtain ⟨hxset, hpos⟩ := mem_positiveMarkoffTriples.mp hx
  rw [mem_markoffSet] at hxset
  refine ⟨min (x 0) (x 2), max (x 0) (x 2), lt_min (hpos 0) (hpos 2), min_le_max,
    max_le (hmax 0) (hmax 2), ?_⟩
  rcases le_total (x 0) (x 2) with h02 | h20
  · rw [min_eq_left h02, max_eq_right h02, ← hx1]
    linear_combination hxset
  · rw [min_eq_right h20, max_eq_left h20, ← hx1]
    linear_combination hxset

/-- Helper proving membership of an explicit triple obtained from `(1, 1, 1)` by Vieta moves. -/
private lemma foldr_eq_mem_positiveMarkoffTriples {l : List (Fin 3)} {x : Fin 3 → ℤ}
    (h : l.foldr markoffVieta (1 : Fin 3 → ℤ) = x) : x ∈ positiveMarkoffTriples :=
  h ▸ foldr_markoffVieta_mem_positiveMarkoffTriples l

/-- The triple `![1, 1, 2]` is a positive Markoff triple. -/
theorem mem_positiveMarkoffTriples_one_one_two :
    (![1, 1, 2] : Fin 3 → ℤ) ∈ positiveMarkoffTriples :=
  foldr_eq_mem_positiveMarkoffTriples (l := [2]) (by
    ext j
    fin_cases j <;> simp [markoffVieta_apply_of_ne])

/-- The triple `![1, 5, 2]` is a positive Markoff triple. -/
theorem mem_positiveMarkoffTriples_one_five_two :
    (![1, 5, 2] : Fin 3 → ℤ) ∈ positiveMarkoffTriples :=
  foldr_eq_mem_positiveMarkoffTriples (l := [1, 2]) (by
    ext j
    fin_cases j <;> simp [markoffVieta_apply_of_ne])

/-- The triple `![1, 5, 13]` is a positive Markoff triple. -/
theorem mem_positiveMarkoffTriples_one_five_thirteen :
    (![1, 5, 13] : Fin 3 → ℤ) ∈ positiveMarkoffTriples :=
  foldr_eq_mem_positiveMarkoffTriples (l := [2, 1, 2]) (by
    ext j
    fin_cases j <;> simp [markoffVieta_apply_of_ne])

/-- The triple `![2, 5, 29]` is a positive Markoff triple. -/
theorem mem_positiveMarkoffTriples_two_five_twenty_nine :
    (![2, 5, 29] : Fin 3 → ℤ) ∈ positiveMarkoffTriples :=
  foldr_eq_mem_positiveMarkoffTriples (l := [2, 1, 0]) (by
    ext j
    fin_cases j <;> simp [markoffVieta_apply_of_ne])

/-- `1` is a Markoff number. -/
theorem isMarkoffNumber_one : IsMarkoffNumber 1 :=
  isMarkoffNumber_of_mem_positiveMarkoffTriples one_mem_positiveMarkoffTriples 0

/-- `2` is a Markoff number. -/
theorem isMarkoffNumber_two : IsMarkoffNumber 2 :=
  isMarkoffNumber_of_mem_positiveMarkoffTriples mem_positiveMarkoffTriples_one_one_two 2

/-- `5` is a Markoff number. -/
theorem isMarkoffNumber_five : IsMarkoffNumber 5 :=
  isMarkoffNumber_of_mem_positiveMarkoffTriples mem_positiveMarkoffTriples_one_five_two 1

/-- `13` is a Markoff number. -/
theorem isMarkoffNumber_thirteen : IsMarkoffNumber 13 :=
  isMarkoffNumber_of_mem_positiveMarkoffTriples mem_positiveMarkoffTriples_one_five_thirteen 2

/-- `29` is a Markoff number. -/
theorem isMarkoffNumber_twenty_nine : IsMarkoffNumber 29 :=
  isMarkoffNumber_of_mem_positiveMarkoffTriples mem_positiveMarkoffTriples_two_five_twenty_nine 2

/-! ### 2. Pairwise coprimality of positive Markoff triples -/

/-- Any two distinct coordinates of a positive Markoff triple are coprime in `ℤ`. -/
theorem isCoprime_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) {i j : Fin 3} (hij : i ≠ j) :
    IsCoprime (x i) (x j) :=
  pairwise_isCoprime_of_mem_positiveMarkoffTriples hx hij

/-- No coordinate of a positive Markoff triple is divisible by `3`. -/
theorem not_three_dvd_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (i : Fin 3) : ¬ (3 : ℤ) ∣ x i := by
  intro h3
  have hmul : (3 : ℤ) ∣ x (i + 1) ^ 2 + x (i + 2) ^ 2 := by
    rw [← markoffVieta_apply_self_mul_self (mem_positiveMarkoffTriples.mp hx).1 i]
    exact dvd_mul_of_dvd_right h3 _
  have hcast : ((x (i + 1) ^ 2 + x (i + 2) ^ 2 : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hmul
  push_cast at hcast
  have hz3 : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 := by decide
  have hdiv1 : (3 : ℤ) ∣ x (i + 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x (i + 1)) 3).mp (hz3 _ _ hcast)
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  have hunit : IsUnit (3 : ℤ) :=
    (isCoprime_of_mem_positiveMarkoffTriples hx hne).isUnit_of_dvd' h3 hdiv1
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

/-- No Markoff number is divisible by `3`. -/
theorem not_three_dvd_of_isMarkoffNumber {q : ℤ} (hq : IsMarkoffNumber q) : ¬ (3 : ℤ) ∣ q := by
  obtain ⟨x, hx, i, rfl⟩ := hq
  exact not_three_dvd_of_mem_positiveMarkoffTriples hx i

/-- Every coordinate of a positive Markoff triple is coprime to `3`. -/
theorem isCoprime_three_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (i : Fin 3) : IsCoprime (3 : ℤ) (x i) :=
  (Int.prime_iff_natAbs_prime (k := (3 : ℤ)).mpr Nat.prime_three).coprime_iff_not_dvd.mpr
    (not_three_dvd_of_mem_positiveMarkoffTriples hx i)

/-- Under a Vieta move on a positive Markoff triple, the new `i`-th coordinate
`markoffVieta i x i` is coprime to the old `i`-th coordinate `x i`. -/
theorem isCoprime_markoffVieta_self {x : Fin 3 → ℤ} (hx : x ∈ positiveMarkoffTriples)
    (i : Fin 3) : IsCoprime (markoffVieta i x i) (x i) := by
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  have hc3 : IsCoprime (3 : ℤ) (x i) := isCoprime_three_of_mem_positiveMarkoffTriples hx i
  have hc1 : IsCoprime (x (i + 1)) (x i) := isCoprime_of_mem_positiveMarkoffTriples hx h1
  have hc2 : IsCoprime (x (i + 2)) (x i) := isCoprime_of_mem_positiveMarkoffTriples hx h2
  have hprod : IsCoprime (3 * x (i + 1) * x (i + 2)) (x i) := (hc3.mul_left hc1).mul_left hc2
  have hsub : markoffVieta i x i = 3 * x (i + 1) * x (i + 2) + x i * (-1) := by
    rw [markoffVieta_apply_self]
    ring
  rw [hsub]
  exact hprod.add_mul_left_left (-1)

/-! ### 3. Singular vs. non-singular positive Markoff triples -/

/-- A triple `x : Fin 3 → ℤ` is a *singular Markoff triple* if it is a positive Markoff triple all
of whose coordinates are at most `2`. -/
def IsSingularMarkoffTriple (x : Fin 3 → ℤ) : Prop :=
  x ∈ positiveMarkoffTriples ∧ ∀ i, x i ≤ 2

/-- Definitional equality for `TauCeti.IsSingularMarkoffTriple`. -/
lemma isSingularMarkoffTriple_def (x : Fin 3 → ℤ) :
    IsSingularMarkoffTriple x = (x ∈ positiveMarkoffTriples ∧ ∀ i, x i ≤ 2) :=
  rfl

/-- Unfolding characterization of `TauCeti.IsSingularMarkoffTriple`. -/
@[simp, grind =]
theorem isSingularMarkoffTriple_iff {x : Fin 3 → ℤ} :
    IsSingularMarkoffTriple x ↔ x ∈ positiveMarkoffTriples ∧ ∀ i, x i ≤ 2 :=
  Iff.rfl

/-- `TauCeti.IsSingularMarkoffTriple` is invariant under coordinate permutations. -/
theorem comp_perm_isSingularMarkoffTriple_iff {x : Fin 3 → ℤ} {σ : Equiv.Perm (Fin 3)} :
    IsSingularMarkoffTriple (x ∘ σ) ↔ IsSingularMarkoffTriple x := by
  simp only [isSingularMarkoffTriple_iff, comp_perm_mem_positiveMarkoffTriples_iff,
    Function.comp_apply]
  exact and_congr_right fun _ ↦ σ.forall_congr_right (q := fun i ↦ x i ≤ 2)

/-- For a positive Markoff triple `x`, all coordinates are at most `2` if and only if `x` is
`(1, 1, 1)` or one of the three permutations of `(2, 1, 1)`. -/
theorem forall_le_two_iff_exists_eq_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) :
    (∀ i, x i ≤ 2) ↔ x = 1 ∨ x = ![2, 1, 1] ∨ x = ![1, 2, 1] ∨ x = ![1, 1, 2] := by
  constructor
  · intro hle
    obtain ⟨hxset, hpos⟩ := mem_positiveMarkoffTriples.mp hx
    rw [mem_markoffSet] at hxset
    have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
    have h0' := hle 0; have h1' := hle 1; have h2' := hle 2
    interval_cases hx0 : x 0 <;> interval_cases hx1 : x 1 <;> interval_cases hx2 : x 2 <;>
      norm_num at hxset
    · left; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
    · right; right; right; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
    · right; right; left; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
    · right; left; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
  · rintro (rfl | rfl | rfl | rfl) i <;> fin_cases i <;> decide

/-- Unconditional classification of singular Markoff triples. -/
theorem isSingularMarkoffTriple_iff_eq {x : Fin 3 → ℤ} :
    IsSingularMarkoffTriple x ↔
      x = 1 ∨ x = ![2, 1, 1] ∨ x = ![1, 2, 1] ∨ x = ![1, 1, 2] := by
  constructor
  · rintro ⟨hx, hle⟩
    exact (forall_le_two_iff_exists_eq_of_mem_positiveMarkoffTriples hx).mp hle
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨one_mem_positiveMarkoffTriples, fun i ↦ by simp⟩
    · refine ⟨(comp_perm_mem_positiveMarkoffTriples_iff (σ := Equiv.swap 0 2)).mp ?_,
        fun i ↦ by fin_cases i <;> decide⟩
      convert mem_positiveMarkoffTriples_one_one_two using 1
      ext i; fin_cases i <;> rfl
    · refine ⟨(comp_perm_mem_positiveMarkoffTriples_iff (σ := Equiv.swap 1 2)).mp ?_,
        fun i ↦ by fin_cases i <;> decide⟩
      convert mem_positiveMarkoffTriples_one_one_two using 1
      ext i; fin_cases i <;> rfl
    · exact ⟨mem_positiveMarkoffTriples_one_one_two, fun i ↦ by fin_cases i <;> decide⟩

/-- For a positive Markoff triple `x`, all coordinates are at most `2` if and only if `x` has
two equal coordinates. -/
theorem forall_le_two_iff_exists_ne_eq_of_mem_positiveMarkoffTriples {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) :
    (∀ i, x i ≤ 2) ↔ ∃ i j : Fin 3, i ≠ j ∧ x i = x j := by
  constructor
  · intro hle
    rcases (forall_le_two_iff_exists_eq_of_mem_positiveMarkoffTriples hx).mp hle with
      rfl | rfl | rfl | rfl
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨1, 2, by decide, rfl⟩
    · exact ⟨0, 2, by decide, rfl⟩
    · exact ⟨0, 1, by decide, rfl⟩
  · rintro ⟨i, j, hij, heq⟩
    have hcop := isCoprime_of_mem_positiveMarkoffTriples hx hij
    rw [heq] at hcop
    have hunit : IsUnit (x j) := hcop.isUnit_of_dvd' dvd_rfl dvd_rfl
    have hpos := (mem_positiveMarkoffTriples.mp hx).2
    have hxj : x j = 1 := by
      rcases Int.isUnit_iff.mp hunit with h | h
      · exact h
      · linarith [hpos j]
    have hxi : x i = 1 := heq.trans hxj
    obtain ⟨hxset, -⟩ := mem_positiveMarkoffTriples.mp hx
    rw [mem_markoffSet] at hxset
    have hk_bound : ∀ k : Fin 3, k ≠ i → k ≠ j → x k ≤ 2 := by
      intro k hki hkj
      have hquad : x k ^ 2 - 3 * x k + 2 = 0 := by
        fin_cases i <;> fin_cases j <;> fin_cases k
        all_goals
          first
          | exact absurd rfl hij
          | exact absurd rfl hki
          | exact absurd rfl hkj
          | (simp only [Fin.reduceFinMk, Fin.mk_one, Fin.zero_eta, Fin.isValue] at hxi hxj ⊢
             rw [hxi, hxj] at hxset
             linear_combination hxset)
      have hfac : (x k - 1) * (x k - 2) = 0 := by linear_combination hquad
      rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
    intro m
    rcases eq_or_ne m i with rfl | hmi
    · linarith
    · rcases eq_or_ne m j with rfl | hmj
      · linarith
      · exact hk_bound m hmi hmj

/-- Three-way equivalence characterizing when a positive Markoff triple `x` is singular. -/
theorem isSingularMarkoffTriple_tfae {x : Fin 3 → ℤ} (hx : x ∈ positiveMarkoffTriples) :
    List.TFAE
      [ IsSingularMarkoffTriple x,
        x = 1 ∨ x = ![2, 1, 1] ∨ x = ![1, 2, 1] ∨ x = ![1, 1, 2],
        ∃ i j : Fin 3, i ≠ j ∧ x i = x j ] := by
  tfae_have 1 ↔ 2 := isSingularMarkoffTriple_iff_eq
  tfae_have 1 ↔ 3 := by
    rw [isSingularMarkoffTriple_iff, and_iff_right hx]
    exact forall_le_two_iff_exists_ne_eq_of_mem_positiveMarkoffTriples hx
  tfae_finish

/-- `(1, 1, 1)` is a singular Markoff triple. -/
theorem isSingularMarkoffTriple_one : IsSingularMarkoffTriple (1 : Fin 3 → ℤ) :=
  isSingularMarkoffTriple_iff_eq.mpr (Or.inl rfl)

/-- `![1, 1, 2]` is a singular Markoff triple. -/
theorem isSingularMarkoffTriple_one_one_two : IsSingularMarkoffTriple ![1, 1, 2] :=
  isSingularMarkoffTriple_iff_eq.mpr (Or.inr (Or.inr (Or.inr rfl)))

/-- `![1, 5, 2]` is a non-singular positive Markoff triple. -/
theorem not_isSingularMarkoffTriple_one_five_two : ¬ IsSingularMarkoffTriple ![1, 5, 2] := by
  intro h
  have hle := h.2 1
  norm_num at hle

/-- Every non-singular positive Markoff triple has pairwise distinct coordinates. -/
theorem injective_of_mem_positiveMarkoffTriples_of_not_isSingular {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (hns : ¬ IsSingularMarkoffTriple x) :
    Function.Injective x := by
  intro i j heq
  by_contra hij
  exact hns ⟨hx, (forall_le_two_iff_exists_ne_eq_of_mem_positiveMarkoffTriples hx).mpr
    ⟨i, j, hij, heq⟩⟩

/-- Every non-singular positive Markoff triple has a unique maximum coordinate, and that maximum
coordinate is strictly greater than `2`. -/
theorem existsUnique_max_gt_two_of_not_isSingular {x : Fin 3 → ℤ}
    (hx : x ∈ positiveMarkoffTriples) (hns : ¬ IsSingularMarkoffTriple x) :
    ∃! i : Fin 3, (∀ j, x j ≤ x i) ∧ 2 < x i := by
  obtain ⟨i, himax⟩ := Finite.exists_max x
  have hgt : 2 < x i := by
    by_contra hle
    push Not at hle
    exact hns ⟨hx, fun j ↦ (himax j).trans hle⟩
  refine ⟨i, ⟨himax, hgt⟩, fun k ⟨hkmax, _⟩ ↦ ?_⟩
  exact injective_of_mem_positiveMarkoffTriples_of_not_isSingular hx hns
    (le_antisymm (himax k) (hkmax i))

/-! ### 4. Quadratic residue obstruction (`-1` is a quadratic residue mod `q`) -/

/-- For every positive Markoff triple `x` and coordinate `i : Fin 3`, there exists `p : ℤ` such
that `x (i + 1) * p ≡ x (i + 2) [ZMOD x i]` and `x i ∣ p ^ 2 + 1`. -/
theorem exists_modEq_and_dvd_sq_add_one {x : Fin 3 → ℤ} (hx : x ∈ positiveMarkoffTriples)
    (i : Fin 3) : ∃ p : ℤ, x (i + 1) * p ≡ x (i + 2) [ZMOD x i] ∧ x i ∣ p ^ 2 + 1 := by
  have hne : i + 1 ≠ i := by fin_cases i <;> decide
  have hcop : IsCoprime (x (i + 1)) (x i) := isCoprime_of_mem_positiveMarkoffTriples hx hne
  have ⟨u, v, huv⟩ := hcop
  refine ⟨u * x (i + 2), ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨v * x (i + 2), ?_⟩
    linear_combination -x (i + 2) * huv
  · have hmul : x i ∣ x (i + 1) ^ 2 + x (i + 2) ^ 2 := by
      rw [← markoffVieta_apply_self_mul_self (mem_positiveMarkoffTriples.mp hx).1 i]
      exact dvd_mul_left _ _
    have hdiv : x i ∣ x (i + 1) * (u * x (i + 2)) - x (i + 2) :=
      ⟨-v * x (i + 2), by linear_combination x (i + 2) * huv⟩
    have hid : x (i + 1) ^ 2 * ((u * x (i + 2)) ^ 2 + 1) =
        (x (i + 1) * (u * x (i + 2)) - x (i + 2)) * (x (i + 1) * (u * x (i + 2)) + x (i + 2)) +
          (x (i + 1) ^ 2 + x (i + 2) ^ 2) := by ring
    have hdvd_prod : x i ∣ x (i + 1) ^ 2 * ((u * x (i + 2)) ^ 2 + 1) := by
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left hdiv _) hmul
    rw [sq, mul_assoc] at hdvd_prod
    exact IsCoprime.dvd_of_dvd_mul_left hcop.symm
      (IsCoprime.dvd_of_dvd_mul_left hcop.symm hdvd_prod)

/-- For every Markoff number `q`, there exists `p : ℤ` such that `q ∣ p ^ 2 + 1` and
`IsCoprime p q`. -/
theorem IsMarkoffNumber.exists_dvd_sq_add_one {q : ℤ} (hq : IsMarkoffNumber q) :
    ∃ p : ℤ, q ∣ p ^ 2 + 1 ∧ IsCoprime p q := by
  obtain ⟨x, hx, i, rfl⟩ := hq
  obtain ⟨p, -, hdvd⟩ := exists_modEq_and_dvd_sq_add_one hx i
  have ⟨k, hk⟩ := hdvd
  refine ⟨p, hdvd, ⟨-p, k, ?_⟩⟩
  linear_combination -hk

/-- **Quadratic residue obstruction.** For every Markoff number `q`, `-1` is a square modulo `q`
(in `ZMod q.natAbs`). -/
theorem IsMarkoffNumber.isSquare_neg_one_zmod {q : ℤ} (hq : IsMarkoffNumber q) :
    IsSquare (-1 : ZMod q.natAbs) := by
  obtain ⟨p, hdvd, -⟩ := hq.exists_dvd_sq_add_one
  refine ⟨(p : ZMod q.natAbs), ?_⟩
  have hcast : ((p ^ 2 + 1 : ℤ) : ZMod q.natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd.mpr hdvd)
  push_cast at hcast
  linear_combination -hcast

/-- Every odd prime `p` dividing a Markoff number `q` satisfies `p % 4 = 1`. -/
theorem IsMarkoffNumber.mod_four_eq_one_of_prime_dvd {q : ℤ} (hq : IsMarkoffNumber q)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : (p : ℤ) ∣ q) : p % 4 = 1 := by
  have hp_nat : p ∣ q.natAbs := Int.natCast_dvd.mp hpd
  have hsq : IsSquare (-1 : ZMod p) :=
    ZMod.isSquare_neg_one_of_dvd hp_nat hq.isSquare_neg_one_zmod
  have : Fact p.Prime := ⟨hp⟩
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  omega

/-- Every Markoff number is a sum of two natural-number squares. -/
theorem IsMarkoffNumber.exists_eq_sq_add_sq {q : ℤ} (hq : IsMarkoffNumber q) :
    ∃ a b : ℕ, q.natAbs = a ^ 2 + b ^ 2 :=
  Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hq.isSquare_neg_one_zmod

/-- No Markoff number is divisible by `4`. -/
theorem IsMarkoffNumber.not_four_dvd {q : ℤ} (hq : IsMarkoffNumber q) : ¬ (4 : ℤ) ∣ q := by
  intro h4
  obtain ⟨p, hdvd, -⟩ := hq.exists_dvd_sq_add_one
  have h4p : (4 : ℤ) ∣ p ^ 2 + 1 := h4.trans hdvd
  have hcast : ((p ^ 2 + 1 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4p
  push_cast at hcast
  have hno : ∀ a : ZMod 4, a ^ 2 + 1 ≠ 0 := by decide
  exact hno (p : ZMod 4) hcast

/-- No Markoff number is congruent to `3` modulo `4`. -/
theorem IsMarkoffNumber.mod_four_ne_three {q : ℤ} (hq : IsMarkoffNumber q) : q % 4 ≠ 3 := by
  obtain ⟨a, b, hab⟩ := hq.exists_eq_sq_add_sq
  have hqnat : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hq.pos.le
  have hsum : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
    have ha : a % 4 < 4 := Nat.mod_lt a (by norm_num)
    have hb : b % 4 < 4 := Nat.mod_lt b (by norm_num)
    have hsqa : (a ^ 2) % 4 = ((a % 4) ^ 2) % 4 := by simp [Nat.pow_mod]
    have hsqb : (b ^ 2) % 4 = ((b % 4) ^ 2) % 4 := by simp [Nat.pow_mod]
    have hadd : (a ^ 2 + b ^ 2) % 4 = ((a % 4) ^ 2 + (b % 4) ^ 2) % 4 := by
      rw [Nat.add_mod, hsqa, hsqb, ← Nat.add_mod]
    rw [hadd]
    interval_cases ha0 : a % 4 <;> interval_cases hb0 : b % 4 <;> norm_num
  intro h3
  apply hsum
  rw [← hab]
  omega

/-- Every Markoff number satisfies `q % 4 = 1` or `q % 4 = 2`. -/
theorem IsMarkoffNumber.mod_four_eq_one_or_two {q : ℤ} (hq : IsMarkoffNumber q) :
    q % 4 = 1 ∨ q % 4 = 2 := by
  have h0 : q % 4 ≠ 0 := fun h ↦ hq.not_four_dvd (Int.dvd_of_emod_eq_zero h)
  have h3 : q % 4 ≠ 3 := hq.mod_four_ne_three
  omega

/-- No integer congruent to `3` modulo `4` is a Markoff number. -/
theorem not_isMarkoffNumber_of_mod_four_eq_three {q : ℤ} (hq : q % 4 = 3) :
    ¬ IsMarkoffNumber q :=
  fun h ↦ h.mod_four_ne_three hq

/-- `3` is not a Markoff number. -/
theorem not_isMarkoffNumber_three : ¬ IsMarkoffNumber 3 :=
  not_isMarkoffNumber_of_mod_four_eq_three (by norm_num)

/-- `4` is not a Markoff number. -/
theorem not_isMarkoffNumber_four : ¬ IsMarkoffNumber 4 :=
  fun h ↦ h.not_four_dvd dvd_rfl

/-- `6` is not a Markoff number. -/
theorem not_isMarkoffNumber_six : ¬ IsMarkoffNumber 6 :=
  fun h ↦ not_three_dvd_of_isMarkoffNumber h ⟨2, by norm_num⟩

/-- `7` is not a Markoff number. -/
theorem not_isMarkoffNumber_seven : ¬ IsMarkoffNumber 7 :=
  not_isMarkoffNumber_of_mod_four_eq_three (by norm_num)

/-- `11` is not a Markoff number. -/
theorem not_isMarkoffNumber_eleven : ¬ IsMarkoffNumber 11 :=
  not_isMarkoffNumber_of_mod_four_eq_three (by norm_num)

/-! ### 5. Frobenius's Markoff Uniqueness Conjecture -/

/-- Object-wise Frobenius uniqueness predicate at `q : ℤ`: up to swapping the first and third
coordinates, there is at most one positive Markoff triple having `q` as its middle (and largest)
coordinate. -/
def MarkoffUniquenessAt (q : ℤ) : Prop :=
  ∀ ⦃x y : Fin 3 → ℤ⦄, x ∈ positiveMarkoffTriples → y ∈ positiveMarkoffTriples →
    (∀ i, x i ≤ x 1) → (∀ i, y i ≤ y 1) → x 1 = q → y 1 = q →
    (x 0 = y 0 ∧ x 2 = y 2) ∨ (x 0 = y 2 ∧ x 2 = y 0)

/-- Definitional equality for `TauCeti.MarkoffUniquenessAt`. -/
lemma markoffUniquenessAt_def (q : ℤ) :
    MarkoffUniquenessAt q =
      (∀ ⦃x y : Fin 3 → ℤ⦄, x ∈ positiveMarkoffTriples → y ∈ positiveMarkoffTriples →
        (∀ i, x i ≤ x 1) → (∀ i, y i ≤ y 1) → x 1 = q → y 1 = q →
        (x 0 = y 0 ∧ x 2 = y 2) ∨ (x 0 = y 2 ∧ x 2 = y 0)) :=
  rfl

/-- Unfolding characterization of `TauCeti.MarkoffUniquenessAt`. -/
@[simp, grind =]
theorem markoffUniquenessAt_iff {q : ℤ} :
    MarkoffUniquenessAt q ↔
      ∀ ⦃x y : Fin 3 → ℤ⦄, x ∈ positiveMarkoffTriples → y ∈ positiveMarkoffTriples →
        (∀ i, x i ≤ x 1) → (∀ i, y i ≤ y 1) → x 1 = q → y 1 = q →
        (x 0 = y 0 ∧ x 2 = y 2) ∨ (x 0 = y 2 ∧ x 2 = y 0) :=
  Iff.rfl

/-- **Frobenius's Markoff Uniqueness Conjecture (1913)**, stated as a canonical (Lean with standard
axioms) `Prop`
hypothesis following `PaperLib/CONJECTURES.md`: every Markoff number `q` occurs as the largest
coordinate of a unique unordered positive Markoff triple. -/
def MarkoffUniquenessConjecture : Prop :=
  ∀ q : ℤ, MarkoffUniquenessAt q

/-- Definitional equality for `TauCeti.MarkoffUniquenessConjecture`. -/
lemma markoffUniquenessConjecture_def :
    MarkoffUniquenessConjecture = (∀ q : ℤ, MarkoffUniquenessAt q) :=
  rfl

/-- Unfolding characterization of `TauCeti.MarkoffUniquenessConjecture`. -/
@[simp, grind =]
theorem markoffUniquenessConjecture_iff :
    MarkoffUniquenessConjecture ↔ ∀ q : ℤ, MarkoffUniquenessAt q :=
  Iff.rfl

/-- Helper converting an ordered solution `(a, b, q)` into a positive Markoff triple `![a, q, b]`
with largest coordinate `q` at index `1`. -/
private lemma ordered_triple_mem_positiveMarkoffTriples {a b q : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hbq : b ≤ q) (heq : a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q) :
    (![a, q, b] : Fin 3 → ℤ) ∈ positiveMarkoffTriples ∧ ∀ i : Fin 3, ![a, q, b] i ≤ q := by
  refine ⟨mem_positiveMarkoffTriples.mpr ⟨mem_markoffSet.mpr ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination heq
  · fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp <;> linarith

/-- Equivalence between `TauCeti.MarkoffUniquenessAt q` and uniqueness among ordered positive
solutions `0 < a ≤ b ≤ q` of `a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q`. -/
theorem markoffUniquenessAt_iff_ordered {q : ℤ} :
    MarkoffUniquenessAt q ↔
      ∀ a₁ b₁ a₂ b₂ : ℤ, 0 < a₁ → a₁ ≤ b₁ → b₁ ≤ q → 0 < a₂ → a₂ ≤ b₂ → b₂ ≤ q →
        a₁ ^ 2 + b₁ ^ 2 + q ^ 2 = 3 * a₁ * b₁ * q →
        a₂ ^ 2 + b₂ ^ 2 + q ^ 2 = 3 * a₂ * b₂ * q →
        a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro hq a₁ b₁ a₂ b₂ ha₁ hab₁ hbq₁ ha₂ hab₂ hbq₂ heq₁ heq₂
    obtain ⟨hx, hxmax⟩ := ordered_triple_mem_positiveMarkoffTriples ha₁ hab₁ hbq₁ heq₁
    obtain ⟨hy, hymax⟩ := ordered_triple_mem_positiveMarkoffTriples ha₂ hab₂ hbq₂ heq₂
    have hres := hq hx hy hxmax hymax rfl rfl
    rcases hres with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · exact ⟨h0, h2⟩
    · change a₁ = b₂ at h0
      change b₁ = a₂ at h2
      exact ⟨by linarith, by linarith⟩
  · intro hord x y hx hy hxmax hymax hx1 hy1
    obtain ⟨hxset, hxpos⟩ := mem_positiveMarkoffTriples.mp hx
    obtain ⟨hyset, hypos⟩ := mem_positiveMarkoffTriples.mp hy
    rw [mem_markoffSet] at hxset hyset
    have hxeq : min (x 0) (x 2) ^ 2 + max (x 0) (x 2) ^ 2 + q ^ 2 =
        3 * min (x 0) (x 2) * max (x 0) (x 2) * q := by
      rcases le_total (x 0) (x 2) with h | h
      · rw [min_eq_left h, max_eq_right h, ← hx1]; linear_combination hxset
      · rw [min_eq_right h, max_eq_left h, ← hx1]; linear_combination hxset
    have hyeq : min (y 0) (y 2) ^ 2 + max (y 0) (y 2) ^ 2 + q ^ 2 =
        3 * min (y 0) (y 2) * max (y 0) (y 2) * q := by
      rcases le_total (y 0) (y 2) with h | h
      · rw [min_eq_left h, max_eq_right h, ← hy1]; linear_combination hyset
      · rw [min_eq_right h, max_eq_left h, ← hy1]; linear_combination hyset
    obtain ⟨hmin, hmax⟩ := hord (min (x 0) (x 2)) (max (x 0) (x 2))
      (min (y 0) (y 2)) (max (y 0) (y 2))
      (lt_min (hxpos 0) (hxpos 2)) min_le_max (max_le (hx1 ▸ hxmax 0) (hx1 ▸ hxmax 2))
      (lt_min (hypos 0) (hypos 2)) min_le_max (max_le (hy1 ▸ hymax 0) (hy1 ▸ hymax 2))
      hxeq hyeq
    rcases le_total (x 0) (x 2) with hx02 | hx20 <;>
      rcases le_total (y 0) (y 2) with hy02 | hy20
    · left; rw [min_eq_left hx02, min_eq_left hy02] at hmin
      rw [max_eq_right hx02, max_eq_right hy02] at hmax
      exact ⟨hmin, hmax⟩
    · right; rw [min_eq_left hx02, min_eq_right hy20] at hmin
      rw [max_eq_right hx02, max_eq_left hy20] at hmax
      exact ⟨hmin, hmax⟩
    · right; rw [min_eq_right hx20, min_eq_left hy02] at hmin
      rw [max_eq_left hx20, max_eq_right hy02] at hmax
      exact ⟨hmax, hmin⟩
    · left; rw [min_eq_right hx20, min_eq_right hy20] at hmin
      rw [max_eq_left hx20, max_eq_left hy20] at hmax
      exact ⟨hmax, hmin⟩

/-- Equivalence between `TauCeti.MarkoffUniquenessConjecture` and uniqueness among all ordered
positive solutions `0 < a ≤ b ≤ q` of `a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q`. -/
theorem markoffUniquenessConjecture_iff_ordered :
    MarkoffUniquenessConjecture ↔
      ∀ a₁ b₁ a₂ b₂ q : ℤ, 0 < a₁ → a₁ ≤ b₁ → b₁ ≤ q → 0 < a₂ → a₂ ≤ b₂ → b₂ ≤ q →
        a₁ ^ 2 + b₁ ^ 2 + q ^ 2 = 3 * a₁ * b₁ * q →
        a₂ ^ 2 + b₂ ^ 2 + q ^ 2 = 3 * a₂ * b₂ * q →
        a₁ = a₂ ∧ b₁ = b₂ := by
  simp only [markoffUniquenessConjecture_iff, markoffUniquenessAt_iff_ordered]
  exact ⟨fun h a₁ b₁ a₂ b₂ q ↦ h q a₁ b₁ a₂ b₂, fun h q a₁ b₁ a₂ b₂ ↦ h a₁ b₁ a₂ b₂ q⟩

/-- Any integer that is not a Markoff number satisfies `MarkoffUniquenessAt` vacuously. -/
theorem markoffUniquenessAt_of_not_isMarkoffNumber {q : ℤ} (hq : ¬ IsMarkoffNumber q) :
    MarkoffUniquenessAt q := by
  intro x _ hx _ _ _ hx1 _
  exact absurd ⟨x, hx, 1, hx1⟩ hq

/-- Conditional consequence of Frobenius's conjecture: assuming `MarkoffUniquenessConjecture`, any
two ordered positive Markoff triples with the same largest coordinate are equal. -/
theorem MarkoffUniquenessConjecture.unique_of_ordered (hconj : MarkoffUniquenessConjecture)
    {a₁ b₁ a₂ b₂ q : ℤ} (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁) (hbq₁ : b₁ ≤ q)
    (ha₂ : 0 < a₂) (hab₂ : a₂ ≤ b₂) (hbq₂ : b₂ ≤ q)
    (heq₁ : a₁ ^ 2 + b₁ ^ 2 + q ^ 2 = 3 * a₁ * b₁ * q)
    (heq₂ : a₂ ^ 2 + b₂ ^ 2 + q ^ 2 = 3 * a₂ * b₂ * q) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  (markoffUniquenessConjecture_iff_ordered.mp hconj) a₁ b₁ a₂ b₂ q
    ha₁ hab₁ hbq₁ ha₂ hab₂ hbq₂ heq₁ heq₂

/-- In any ordered positive Markoff triple `0 < a, b ≤ q`, the product `a * b` is at most `q`. -/
private lemma mul_le_of_markoff {a b q : ℤ} (h : a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q)
    (ha : 0 < a) (hb : 0 < b) (haq : a ≤ q) (hbq : b ≤ q) : a * b ≤ q := by
  have hq : 0 < q := ha.trans_le haq
  have ha2 : a ^ 2 ≤ q ^ 2 := by nlinarith
  have hb2 : b ^ 2 ≤ q ^ 2 := by nlinarith
  nlinarith

/-- Helper reducing `MarkoffUniquenessAt q` to showing that `(a, b)` is uniquely determined. -/
private lemma markoffUniquenessAt_of_ordered_eq {q a₀ b₀ : ℤ}
    (huniq : ∀ a b : ℤ, 0 < a → a ≤ b → b ≤ q → a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q →
      a = a₀ ∧ b = b₀) : MarkoffUniquenessAt q := by
  rw [markoffUniquenessAt_iff_ordered]
  intro a₁ b₁ a₂ b₂ ha₁ hab₁ hbq₁ ha₂ hab₂ hbq₂ heq₁ heq₂
  obtain ⟨rfl, rfl⟩ := huniq a₁ b₁ ha₁ hab₁ hbq₁ heq₁
  obtain ⟨rfl, rfl⟩ := huniq a₂ b₂ ha₂ hab₂ hbq₂ heq₂
  exact ⟨rfl, rfl⟩

/-- Unconditional base case: `1` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_one : MarkoffUniquenessAt 1 :=
  markoffUniquenessAt_of_ordered_eq (a₀ := 1) (b₀ := 1) fun a b ha hab hbq _ ↦ by
    omega

/-- Unconditional base case: `2` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_two : MarkoffUniquenessAt 2 :=
  markoffUniquenessAt_of_ordered_eq (a₀ := 1) (b₀ := 1) fun a b ha hab hbq heq ↦ by
    have hmul := mul_le_of_markoff heq ha (ha.trans_le hab) (hab.trans hbq) hbq
    have ha1 : a = 1 := by nlinarith
    subst ha1
    have hb1 : b = 1 := by nlinarith
    exact ⟨rfl, hb1⟩

/-- Unconditional base case: `5` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_five : MarkoffUniquenessAt 5 :=
  markoffUniquenessAt_of_ordered_eq (a₀ := 1) (b₀ := 2) fun a b ha hab hbq heq ↦ by
    have hmul := mul_le_of_markoff heq ha (ha.trans_le hab) (hab.trans hbq) hbq
    have ha_le : a ≤ 2 := by nlinarith
    interval_cases a
    · have hb2 : b = 2 := by nlinarith
      exact ⟨rfl, hb2⟩
    · exfalso
      nlinarith

/-- Unconditional base case: `13` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_thirteen : MarkoffUniquenessAt 13 :=
  markoffUniquenessAt_of_ordered_eq (a₀ := 1) (b₀ := 5) fun a b ha hab hbq heq ↦ by
    have hmul := mul_le_of_markoff heq ha (ha.trans_le hab) (hab.trans hbq) hbq
    have ha_le : a ≤ 3 := by nlinarith
    interval_cases a
    · have hb5 : b = 5 := by nlinarith
      exact ⟨rfl, hb5⟩
    · exfalso
      have hb_le : b ≤ 6 := by linarith
      interval_cases b <;> norm_num at heq
    · exfalso
      have hb_le : b ≤ 4 := by linarith
      interval_cases b <;> norm_num at heq

/-- Unconditional base case: `29` satisfies Frobenius's Markoff uniqueness predicate. -/
theorem markoffUniquenessAt_twenty_nine : MarkoffUniquenessAt 29 :=
  markoffUniquenessAt_of_ordered_eq (a₀ := 2) (b₀ := 5) fun a b ha hab hbq heq ↦ by
    have hmul := mul_le_of_markoff heq ha (ha.trans_le hab) (hab.trans hbq) hbq
    have ha_le : a ≤ 5 := by nlinarith
    interval_cases a
    · exfalso
      rcases le_or_gt b 11 with hb11 | hb12
      · nlinarith
      · nlinarith
    · refine ⟨rfl, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    · exfalso
      rcases eq_or_lt_of_le hab with rfl | hgt
      · norm_num at heq
      · nlinarith
    · exfalso
      nlinarith
    · exfalso
      nlinarith

end TauCeti
