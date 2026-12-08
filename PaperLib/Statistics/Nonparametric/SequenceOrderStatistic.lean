/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Fintype.OrderStatistic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Tuple Sorting and One-Based Sequence Prefix Order Statistics

Canonical finite-tuple sorting `PaperLib.ProbabilityTheory.sortTuple` and one-based sequence
prefix order statistics `PaperLib.ProbabilityTheory.seqOrderStatistic`, bridged directly to
`TauCeti.orderStatistic` (`TauCeti.Data.Fin.Tuple.OrderStatistic`) and
`PaperLib.Fintype.orderStatistic` (`PaperLib.Data.Fintype.OrderStatistic`), all proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.sortTuple`: coordinatewise nondecreasing rearrangement of a real tuple
  `x : Fin n → ℝ`.
- `PaperLib.ProbabilityTheory.seqOrderStatistic`: one-based `k`-th order statistic (`1 ≤ k ≤ n`)
  of the prefix `(s 0, ..., s (n - 1))` of a sequence `s : ℕ → ℝ`, totalized to `0` when
  `k = 0` or `k > n`.

## Main results

- `PaperLib.ProbabilityTheory.sortTuple_def`, `PaperLib.ProbabilityTheory.sortTuple_apply`,
  `PaperLib.ProbabilityTheory.sortTuple_eq_comp_sort`,
  `PaperLib.ProbabilityTheory.sortTuple_eq_fintype_orderStatistic`: definitional,
  sorting-permutation, and finite-type order-statistic identifications for `sortTuple`.
- `PaperLib.ProbabilityTheory.monotone_sortTuple`,
  `PaperLib.ProbabilityTheory.measurable_sortTuple`,
  `PaperLib.ProbabilityTheory.sortTuple_comp_equiv`: monotonicity, Borel measurability on
  `Fin n → ℝ`, and invariance under permutations `Equiv.Perm (Fin n)`.
- `PaperLib.ProbabilityTheory.seqOrderStatistic_def`,
  `PaperLib.ProbabilityTheory.seqOrderStatistic_zero_right`,
  `PaperLib.ProbabilityTheory.seqOrderStatistic_of_mem`,
  `PaperLib.ProbabilityTheory.seqOrderStatistic_of_not_mem`,
  `PaperLib.ProbabilityTheory.seqOrderStatistic_eq_fintype_orderStatistic`: evaluation regimes and
  finite-type order-statistic bridge for `seqOrderStatistic`.
- `PaperLib.ProbabilityTheory.seqOrderStatistic_le_iff`,
  `PaperLib.ProbabilityTheory.seqOrderStatistic_lt_iff`: one-based counting characterizations on
  `1 ≤ k ≤ n`.
- `PaperLib.ProbabilityTheory.measurable_seqOrderStatistic`,
  `PaperLib.ProbabilityTheory.seqOrderStatistic_mono_rank`,
  `PaperLib.ProbabilityTheory.seqOrderStatistic_mono_seq`,
  `PaperLib.ProbabilityTheory.seqOrderStatistic_nonneg_of_nonneg`: Borel measurability on `ℕ → ℝ`,
  rank monotonicity on `1 ≤ k₁ ≤ k₂ ≤ n`, prefix monotonicity, and prefix nonnegativity.

## References

- H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed., John Wiley & Sons, 2003,
  `doi:10.1002/0471722162`.
- G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*, SIAM,
  Philadelphia, 2009, `doi:10.1137/1.9780898719017`.

## Tags

order statistics, sorting, sequence prefix, Borel measurability, monotonicity
-/

public section

namespace PaperLib.ProbabilityTheory

section SortTuple

/-- Coordinatewise nondecreasing rearrangement of a finite real tuple `x : Fin n → ℝ`, mapping
`i : Fin n` to `TauCeti.orderStatistic i x`. -/
noncomputable def sortTuple (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ TauCeti.orderStatistic i x

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.sortTuple`. -/
theorem sortTuple_def (n : ℕ) (x : Fin n → ℝ) :
    sortTuple n x = fun i ↦ TauCeti.orderStatistic i x := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.sortTuple` via `TauCeti.orderStatistic`. -/
@[grind =]
theorem sortTuple_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    sortTuple n x i = TauCeti.orderStatistic i x := by
  rfl

/-- Identification of `PaperLib.ProbabilityTheory.sortTuple n x` with `x ∘ Tuple.sort x`. -/
theorem sortTuple_eq_comp_sort (n : ℕ) (x : Fin n → ℝ) :
    sortTuple n x = x ∘ Tuple.sort x :=
  funext fun i ↦ TauCeti.orderStatistic_def i x

/-- Identification of `PaperLib.ProbabilityTheory.sortTuple` with
`PaperLib.Fintype.orderStatistic` on `Fin n`. -/
theorem sortTuple_eq_fintype_orderStatistic (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    sortTuple n x i = PaperLib.Fintype.orderStatistic (i.cast (Fintype.card_fin n).symm) x := by
  rw [sortTuple_apply, PaperLib.Fintype.orderStatistic_fin]

/-- Every sorted tuple `sortTuple n x` is monotone nondecreasing on `Fin n`. -/
theorem monotone_sortTuple (n : ℕ) (x : Fin n → ℝ) : Monotone (sortTuple n x) := by
  rw [sortTuple_eq_comp_sort]
  exact Tuple.monotone_sort x

/-- The tuple-sorting map `sortTuple n : (Fin n → ℝ) → (Fin n → ℝ)` is Borel measurable. -/
@[fun_prop]
theorem measurable_sortTuple (n : ℕ) : Measurable (sortTuple n) :=
  measurable_pi_iff.mpr fun i ↦ TauCeti.measurable_orderStatistic i

/-- `PaperLib.ProbabilityTheory.sortTuple` is invariant under coordinate permutations
`σ : Equiv.Perm (Fin n)`. -/
@[simp, grind =]
theorem sortTuple_comp_equiv (n : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sortTuple n (x ∘ σ) = sortTuple n x := by
  funext i
  simp only [sortTuple_apply, TauCeti.orderStatistic_comp_perm]

end SortTuple

section SeqOrderStatistic

/-- The `k`-th one-based order statistic (`1 ≤ k ≤ n`) of the first `n` entries `(s 0, ...,
s (n - 1))` of a real sequence `s : ℕ → ℝ`, returning `0` when `k = 0` or `k > n`. -/
noncomputable def seqOrderStatistic (s : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if h : 0 < k ∧ k ≤ n then
    TauCeti.orderStatistic ⟨k - 1, by omega⟩ (fun i : Fin n ↦ s i)
  else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.seqOrderStatistic`. -/
theorem seqOrderStatistic_def (s : ℕ → ℝ) (n k : ℕ) :
    seqOrderStatistic s n k =
      if h : 0 < k ∧ k ≤ n then
        TauCeti.orderStatistic ⟨k - 1, by omega⟩ (fun i : Fin n ↦ s i)
      else 0 := by
  rfl

/-- At rank `k = 0`, `PaperLib.ProbabilityTheory.seqOrderStatistic s n 0` vanishes. -/
@[simp, grind =]
theorem seqOrderStatistic_zero_right (s : ℕ → ℝ) (n : ℕ) : seqOrderStatistic s n 0 = 0 := by
  rw [seqOrderStatistic_def]
  exact dite_eq_right (by omega)

/-- For valid one-based ranks `0 < k ∧ k ≤ n`, `seqOrderStatistic s n k` evaluates to the
`(k - 1)`-th `TauCeti.orderStatistic` of `fun i : Fin n ↦ s i`. -/
theorem seqOrderStatistic_of_mem (s : ℕ → ℝ) {n k : ℕ} (h : 0 < k ∧ k ≤ n) :
    seqOrderStatistic s n k = TauCeti.orderStatistic ⟨k - 1, by omega⟩ (fun i : Fin n ↦ s i) := by
  rw [seqOrderStatistic_def]
  exact dite_eq_left h

/-- Outside the rank range `1 ≤ k ≤ n`, `seqOrderStatistic s n k` vanishes. -/
theorem seqOrderStatistic_of_not_mem (s : ℕ → ℝ) {n k : ℕ} (h : ¬ (0 < k ∧ k ≤ n)) :
    seqOrderStatistic s n k = 0 := by
  rw [seqOrderStatistic_def]
  exact dite_eq_right h

/-- For valid one-based ranks `0 < k ∧ k ≤ n`, `seqOrderStatistic s n k` agrees with
`PaperLib.Fintype.orderStatistic` on `Fin n`. -/
theorem seqOrderStatistic_eq_fintype_orderStatistic (s : ℕ → ℝ) {n k : ℕ} (h : 0 < k ∧ k ≤ n) :
    seqOrderStatistic s n k =
      PaperLib.Fintype.orderStatistic ((⟨k - 1, by omega⟩ : Fin n).cast (Fintype.card_fin n).symm)
        (fun i : Fin n ↦ s i) := by
  rw [seqOrderStatistic_of_mem s h, PaperLib.Fintype.orderStatistic_fin]

/-- Counting characterization of `seqOrderStatistic s n k ≤ t` for `0 < k ∧ k ≤ n`. -/
theorem seqOrderStatistic_le_iff (s : ℕ → ℝ) {n k : ℕ} (h : 0 < k ∧ k ≤ n) (t : ℝ) :
    seqOrderStatistic s n k ≤ t ↔
      k ≤ (Finset.univ.filter fun i : Fin n ↦ s i ≤ t).card := by
  rw [seqOrderStatistic_of_mem s h, TauCeti.orderStatistic_le_iff]
  dsimp only
  omega

/-- Strict counting characterization of `seqOrderStatistic s n k < t` for `0 < k ∧ k ≤ n`. -/
theorem seqOrderStatistic_lt_iff (s : ℕ → ℝ) {n k : ℕ} (h : 0 < k ∧ k ≤ n) (t : ℝ) :
    seqOrderStatistic s n k < t ↔
      k ≤ (Finset.univ.filter fun i : Fin n ↦ s i < t).card := by
  rw [seqOrderStatistic_of_mem s h, TauCeti.orderStatistic_lt_iff]
  dsimp only
  omega

/-- For every sample size `n` and rank `k`, `s ↦ seqOrderStatistic s n k` is Borel measurable on
`ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_seqOrderStatistic (n k : ℕ) :
    Measurable (fun s : ℕ → ℝ ↦ seqOrderStatistic s n k) := by
  by_cases h : 0 < k ∧ k ≤ n
  · simp only [seqOrderStatistic_of_mem _ h]
    exact (TauCeti.measurable_orderStatistic _).comp
      (measurable_pi_iff.mpr fun i : Fin n ↦ measurable_pi_apply (i : ℕ))
  · simp only [seqOrderStatistic_of_not_mem _ h]
    exact measurable_const

/-- Monotonicity of `seqOrderStatistic` in the rank `k` over the valid range `1 ≤ k₁ ≤ k₂ ≤ n`. -/
theorem seqOrderStatistic_mono_rank (s : ℕ → ℝ) {n k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (h₁₂ : k₁ ≤ k₂)
    (hk₂ : k₂ ≤ n) : seqOrderStatistic s n k₁ ≤ seqOrderStatistic s n k₂ := by
  rw [seqOrderStatistic_of_mem s ⟨hk₁, h₁₂.trans hk₂⟩,
    seqOrderStatistic_of_mem s ⟨lt_of_lt_of_le hk₁ h₁₂, hk₂⟩,
    ← sortTuple_apply n (fun i : Fin n ↦ s i), ← sortTuple_apply n (fun i : Fin n ↦ s i)]
  exact monotone_sortTuple n (fun i : Fin n ↦ s i)
    (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right h₁₂ 1))

/-- Monotonicity of `seqOrderStatistic` in the input sequence prefix `i < n`. -/
theorem seqOrderStatistic_mono_seq {s t : ℕ → ℝ} {n : ℕ} (k : ℕ) (hst : ∀ i < n, s i ≤ t i) :
    seqOrderStatistic s n k ≤ seqOrderStatistic t n k := by
  by_cases h : 0 < k ∧ k ≤ n
  · rw [seqOrderStatistic_le_iff s h]
    have ht : k ≤ (Finset.univ.filter fun i : Fin n ↦ t i ≤ seqOrderStatistic t n k).card :=
      (seqOrderStatistic_le_iff t h (seqOrderStatistic t n k)).mp le_rfl
    refine ht.trans (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (hst i.val i.isLt).trans hi
  · rw [seqOrderStatistic_of_not_mem s h, seqOrderStatistic_of_not_mem t h]

/-- Nonnegativity preservation: if `0 ≤ s i` for all `i < n`, then `0 ≤ seqOrderStatistic s n k`
for every `k`. -/
theorem seqOrderStatistic_nonneg_of_nonneg {s : ℕ → ℝ} {n : ℕ} (k : ℕ)
    (hs : ∀ i < n, 0 ≤ s i) : 0 ≤ seqOrderStatistic s n k := by
  by_cases h : 0 < k ∧ k ≤ n
  · rw [seqOrderStatistic_eq_fintype_orderStatistic s h]
    exact PaperLib.Fintype.le_orderStatistic_of_forall_le _ fun i ↦ hs i.val i.isLt
  · rw [seqOrderStatistic_of_not_mem s h]

end SeqOrderStatistic

section Witnesses

private lemma seqOrderStatistic_fin3_eq {s : ℕ → ℝ} {k : ℕ} (hk : 0 < k ∧ k ≤ 3) {v : ℝ}
    {S : Finset (Fin 3)} (hScard : k ≤ S.card) (hle : ∀ i ∈ S, s i ≤ v)
    {T : Finset (Fin 3)} (hTcard : T.card < k) (hlt : ∀ i : Fin 3, s i < v → i ∈ T) :
    seqOrderStatistic s 3 k = v := by
  refine le_antisymm ?_ ?_
  · rw [seqOrderStatistic_le_iff s hk v]
    refine hScard.trans (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hle i hi
  · refine not_lt.mp fun hltv ↦ ?_
    rw [seqOrderStatistic_lt_iff s hk v] at hltv
    have hcard : (Finset.univ.filter fun i : Fin 3 ↦ s i < v).card ≤ T.card := by
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hlt i hi
    omega

example :
    let x : Fin 3 → ℝ := ![2, 1, 2]
    sortTuple 3 x = ![1, 2, 2] ∧
      sortTuple 3 (x ∘ Equiv.swap 0 1) = ![1, 2, 2] := by
  let x : Fin 3 → ℝ := ![2, 1, 2]
  have hx : sortTuple 3 x = ![1, 2, 2] := by
    ext i
    rw [sortTuple_apply]
    fin_cases i
    · have h0 : TauCeti.orderStatistic (0 : Fin 3) x = 1 := by
        rw [TauCeti.orderStatistic_zero]
        refine le_antisymm (Finset.inf'_le x (Finset.mem_univ (1 : Fin 3))) ?_
        refine (Finset.le_inf'_iff Finset.univ_nonempty x).mpr fun j _ ↦ ?_
        fin_cases j <;> norm_num [x]
      simpa using h0
    · have h1 : TauCeti.orderStatistic (1 : Fin 3) x = 2 := by
        refine le_antisymm ?_ ?_
        · rw [TauCeti.orderStatistic_le_iff]
          have hsub : ({0, 1} : Finset (Fin 3)) ⊆
              Finset.univ.filter fun j : Fin 3 ↦ x j ≤ 2 := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
              Finset.mem_univ, true_and] at hj ⊢
            rcases hj with rfl | rfl <;> norm_num [x]
          have hcard : 2 ≤ (Finset.univ.filter fun j : Fin 3 ↦ x j ≤ 2).card := by
            simpa using Finset.card_le_card hsub
          exact lt_of_lt_of_le (by decide : 1 < 2) hcard
        · refine not_lt.mp fun hlt ↦ ?_
          rw [TauCeti.orderStatistic_lt_iff] at hlt
          have hsub : (Finset.univ.filter fun j : Fin 3 ↦ x j < 2) ⊆ {1} := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton] at hj ⊢
            fin_cases j
            · norm_num [x] at hj
            · rfl
            · norm_num [x] at hj
          have hcard : (Finset.univ.filter fun j : Fin 3 ↦ x j < 2).card ≤ 1 := by
            simpa using Finset.card_le_card hsub
          exact not_lt_of_ge hcard hlt
      simpa using h1
    · have h2 : TauCeti.orderStatistic (Fin.last 2) x = 2 := by
        rw [TauCeti.orderStatistic_last]
        refine le_antisymm ?_ (Finset.le_sup' x (Finset.mem_univ (0 : Fin 3)))
        refine (Finset.sup'_le_iff Finset.univ_nonempty x).mpr fun j _ ↦ ?_
        fin_cases j <;> norm_num [x]
      simpa using h2
  exact ⟨hx, by rw [sortTuple_comp_equiv, hx]⟩

example :
    let s : ℕ → ℝ := fun i ↦ match i with | 0 => 2 | 1 => 1 | 2 => 2 | _ => -10
    seqOrderStatistic s 3 0 = 0 ∧
      seqOrderStatistic s 3 1 = 1 ∧
      seqOrderStatistic s 3 2 = 2 ∧
      seqOrderStatistic s 3 3 = 2 ∧
      seqOrderStatistic s 3 4 = 0 ∧
      0 ≤ seqOrderStatistic s 3 2 := by
  let s : ℕ → ℝ := fun i ↦ match i with | 0 => 2 | 1 => 1 | 2 => 2 | _ => -10
  have h0 : seqOrderStatistic s 3 0 = 0 := seqOrderStatistic_zero_right s 3
  have h1 : seqOrderStatistic s 3 1 = 1 :=
    seqOrderStatistic_fin3_eq (s := s) (k := 1) (v := 1) (by decide)
      (S := {1}) (by decide)
      (fun j hj ↦ by simp only [Finset.mem_singleton] at hj; subst hj; norm_num [s])
      (T := ∅) (by decide)
      (fun j hj ↦ by fin_cases j <;> norm_num [s] at hj)
  have h2 : seqOrderStatistic s 3 2 = 2 :=
    seqOrderStatistic_fin3_eq (s := s) (k := 2) (v := 2) (by decide)
      (S := {0, 1}) (by decide)
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> norm_num [s])
      (T := {1}) (by decide)
      (fun j hj ↦ by
        fin_cases j
        · norm_num [s] at hj
        · exact Finset.mem_singleton_self 1
        · norm_num [s] at hj)
  have h3 : seqOrderStatistic s 3 3 = 2 :=
    seqOrderStatistic_fin3_eq (s := s) (k := 3) (v := 2) (by decide)
      (S := Finset.univ) (by decide) (fun j _ ↦ by fin_cases j <;> norm_num [s])
      (T := {1}) (by decide)
      (fun j hj ↦ by
        fin_cases j
        · norm_num [s] at hj
        · exact Finset.mem_singleton_self 1
        · norm_num [s] at hj)
  have h4 : seqOrderStatistic s 3 4 = 0 := seqOrderStatistic_of_not_mem s (by decide)
  have hnn : 0 ≤ seqOrderStatistic s 3 2 :=
    seqOrderStatistic_nonneg_of_nonneg 2 fun i hi ↦ by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num [s]
  exact ⟨h0, h1, h2, h3, h4, hnn⟩

example :
    seqOrderStatistic (fun _ ↦ (-1 : ℝ)) 1 1 <
      seqOrderStatistic (fun _ ↦ (-1 : ℝ)) 1 0 ∧
      seqOrderStatistic (fun _ ↦ (1 : ℝ)) 3 4 <
        seqOrderStatistic (fun _ ↦ (1 : ℝ)) 3 3 := by
  have ha1 : seqOrderStatistic (fun _ ↦ (-1 : ℝ)) 1 1 = -1 := by
    rw [seqOrderStatistic_eq_fintype_orderStatistic _ (by decide),
      PaperLib.Fintype.orderStatistic_const]
  have ha0 : seqOrderStatistic (fun _ ↦ (-1 : ℝ)) 1 0 = 0 :=
    seqOrderStatistic_zero_right _ 1
  have hb4 : seqOrderStatistic (fun _ ↦ (1 : ℝ)) 3 4 = 0 :=
    seqOrderStatistic_of_not_mem _ (by decide)
  have hb3 : seqOrderStatistic (fun _ ↦ (1 : ℝ)) 3 3 = 1 := by
    rw [seqOrderStatistic_eq_fintype_orderStatistic _ (by decide),
      PaperLib.Fintype.orderStatistic_const]
  rw [ha1, ha0, hb4, hb3]
  norm_num

end Witnesses

end PaperLib.ProbabilityTheory
