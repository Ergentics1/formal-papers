module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Digits.Lemmas

import CslibFrontier.Computability.Complexity.Problems.SubsetSum.Digits
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Data.Fintype.Card

/-!
# Glaisher's Explicit Partition Bijection

This module constructs Glaisher's explicit bijection for integer partitions `Nat.Partition n`
between partitions into parts not divisible by $m$ (`Nat.Partition.restricted n (¬ m ∣ ·)`) and
partitions in which every part appears strictly fewer than $m$ times
(`Nat.Partition.countRestricted n m`), for every integer base $m \ge 2$. Specializing to $m = 2$
yields the classical Euler--Glaisher bijection between odd partitions (`Nat.Partition.odds n`) and
distinct partitions (`Nat.Partition.distincts n`).

## Main declarations

- `Nat.splitBase`, `Nat.splitBase_pow_mul`, `Nat.not_dvd_splitBase_snd`, `Nat.splitBase_snd_pos`,
  `Nat.splitBase_eq_of_pow_mul`: unique factorization of a positive integer as $m^k \cdot r$ with
  $m \nmid r$.
- `Nat.Partition.glaisherExpandParts`, `Nat.Partition.glaisherContractParts`: the underlying
  multiset expansion (splitting $m^k \cdot r$ into $m^k$ copies of $r$) and base-$m$ contraction
  (merging multiplicity $c$ of $r$ via `Nat.digits m c` into parts $m^k \cdot r$).
- `Nat.Partition.glaisherBaseEquiv`: the explicit equivalence
  between `Nat.Partition.restricted n (¬ m ∣ ·)` and `Nat.Partition.countRestricted n m`
  for all `m ≥ 2` and `n : ℕ`.
- `Nat.Partition.glaisherOddDistinctEquiv`, `Nat.Partition.glaisherDistinctOddEquiv`: the
  Euler--Glaisher specialization `odds n ≃ distincts n` and its inverse `distincts n ≃ odds n` at
  $m = 2$.
- `Nat.Partition.card_restricted_eq_card_countRestricted_bijective`,
  `Nat.Partition.card_odds_eq_card_distincts_bijective`: direct bijective proofs of Glaisher's and
  Euler's partition identities, together with `Nat.Partition.glaisher_bijection_witnesses`.
-/

@[expose] public section

open scoped Finset

namespace Nat

/-- Decomposes a natural number `x` with respect to a base `m ≥ 2` as `(k, r)` such that
`m ^ k * r = x` and (when `0 < x`) `¬ m ∣ r`. For `m < 2`, `x = 0`, or `¬ m ∣ x`, returns `(0, x)`.
-/
def splitBase (m x : ℕ) : ℕ × ℕ :=
  if h : 2 ≤ m ∧ 0 < x ∧ m ∣ x then
    let p := splitBase m (x / m)
    (p.1 + 1, p.2)
  else
    (0, x)
termination_by x
decreasing_by exact Nat.div_lt_self h.2.1 h.1

/-- Unfolding equation for `Nat.splitBase`. -/
theorem splitBase_def (m x : ℕ) :
    splitBase m x =
      if 2 ≤ m ∧ 0 < x ∧ m ∣ x then
        let p := splitBase m (x / m)
        (p.1 + 1, p.2)
      else
        (0, x) := by
  conv_lhs => rw [splitBase]
  rfl

private theorem splitBase_of_not {m x : ℕ} (h : ¬ (2 ≤ m ∧ 0 < x ∧ m ∣ x)) :
    splitBase m x = (0, x) := by
  rw [splitBase_def]
  simp [h]

private theorem splitBase_of_dvd {m x : ℕ} (hm : 2 ≤ m) (hx : 0 < x) (hd : m ∣ x) :
    splitBase m x = ((splitBase m (x / m)).1 + 1, (splitBase m (x / m)).2) := by
  rw [splitBase_def]
  simp [hm, hx, hd]

/-- Reconstruction identity for `Nat.splitBase`: `m ^ (splitBase m x).1 * (splitBase m x).2 = x`
whenever `2 ≤ m`. -/
@[simp]
theorem splitBase_pow_mul {m x : ℕ} (hm : 2 ≤ m) :
    m ^ (splitBase m x).1 * (splitBase m x).2 = x := by
  induction x using Nat.strongRecOn with | ind x ih =>
  by_cases h : 2 ≤ m ∧ 0 < x ∧ m ∣ x
  · have hxlt : x / m < x := Nat.div_lt_self h.2.1 hm
    rw [splitBase_of_dvd hm h.2.1 h.2.2, pow_succ', mul_assoc, ih (x / m) hxlt]
    exact Nat.mul_div_cancel' h.2.2
  · rw [splitBase_of_not h, pow_zero, one_mul]

/-- The cofactor `(splitBase m x).2` is not divisible by `m` when `2 ≤ m` and `0 < x`. -/
theorem not_dvd_splitBase_snd {m x : ℕ} (hm : 2 ≤ m) (hx : 0 < x) :
    ¬ m ∣ (splitBase m x).2 := by
  induction x using Nat.strongRecOn with | ind x ih =>
  by_cases hd : m ∣ x
  · have hxdiv : 0 < x / m := Nat.div_pos (Nat.le_of_dvd hx hd) (by omega)
    have hxlt : x / m < x := Nat.div_lt_self hx hm
    rw [splitBase_of_dvd hm hx hd]
    exact ih (x / m) hxlt hxdiv
  · rw [splitBase_of_not (fun h ↦ hd h.2.2)]
    exact hd

/-- The cofactor `(splitBase m x).2` is positive whenever `2 ≤ m` and `0 < x`. -/
theorem splitBase_snd_pos {m x : ℕ} (hm : 2 ≤ m) (hx : 0 < x) :
    0 < (splitBase m x).2 := by
  have hmul := splitBase_pow_mul hm (x := x)
  rcases Nat.eq_zero_or_pos (splitBase m x).2 with h0 | hpos
  · rw [h0, mul_zero] at hmul
    omega
  · exact hpos

/-- Uniqueness of the `Nat.splitBase` decomposition: if `m ^ k * r = x` with `2 ≤ m`, `0 < x`,
and `¬ m ∣ r`, then `splitBase m x = (k, r)`. -/
theorem splitBase_eq_of_pow_mul {m k r x : ℕ} (hm : 2 ≤ m) (hx : 0 < x)
    (hkr : m ^ k * r = x) (hr : ¬ m ∣ r) : splitBase m x = (k, r) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_mul] at hkr
    subst hkr
    exact splitBase_of_not (fun h ↦ hr h.2.2)
  | succ k ih =>
    have hd : m ∣ x := ⟨m ^ k * r, by rw [← hkr, pow_succ']; ring⟩
    have hxdiv : m ^ k * r = x / m := by
      rw [← hkr, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    have hxdiv_pos : 0 < x / m := by
      rw [← hxdiv]
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exfalso; exact hr (dvd_zero m)
      · exact Nat.mul_pos (pow_pos (by omega) k) hrpos
    rw [splitBase_of_dvd hm hx hd, ih hxdiv_pos hxdiv]

namespace Partition

private theorem getD_eq_getElem {L : List ℕ} {k : ℕ} (hk : k < L.length) :
    L.getD k 0 = L[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

private theorem getD_eq_zero_of_le {L : List ℕ} {k : ℕ} (hk : L.length ≤ k) :
    L.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk, Option.getD_none]

private theorem count_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) (x : ℕ) :
    (∑ i ∈ s, f i).count x = ∑ i ∈ s, (f i).count x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]

private theorem count_mul_le_sum (s : Multiset ℕ) (r : ℕ) : s.count r * r ≤ s.sum := by
  by_cases hr : r ∈ s
  · conv_rhs => rw [Finset.sum_multiset_count s]
    simpa only [smul_eq_mul] using
      Finset.single_le_sum (f := fun x ↦ s.count x • x) (fun _ _ ↦ Nat.zero_le _)
        (Multiset.mem_toFinset.mpr hr)
  · simp [Multiset.count_eq_zero.mpr hr]

private theorem sum_range_getD_digits_mul_pow (m c : ℕ) :
    ∑ k ∈ Finset.range (Nat.digits m c).length,
      (Nat.digits m c).getD k 0 * m ^ k = c := by
  have h1 : ∀ L : List ℕ,
      ∑ k ∈ Finset.range L.length, L.getD k 0 * m ^ k = Nat.ofDigits m L := by
    intro L
    induction L with
    | nil => simp
    | cons d L ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, pow_zero, mul_one,
        Nat.ofDigits_cons, add_comm, ← ih, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [List.getD_cons_succ, pow_succ']
      ring
  rw [h1 (Nat.digits m c), Nat.ofDigits_digits]

private theorem sum_range_getD_digits_mul_pow_of_le {m c N : ℕ}
    (hN : (Nat.digits m c).length ≤ N) :
    ∑ k ∈ Finset.range N, (Nat.digits m c).getD k 0 * m ^ k = c := by
  rw [← Finset.sum_subset (Finset.range_mono hN), sum_range_getD_digits_mul_pow]
  intro k _ hknot
  rw [Finset.mem_range, not_lt] at hknot
  rw [getD_eq_zero_of_le hknot, zero_mul]

/-- Expands each part `x` of a multiset `s` into `m ^ k` copies of `r`, where
`(k, r) = splitBase m x`. -/
def glaisherExpandParts (m : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  s.bind fun x ↦
    let kr := splitBase m x
    Multiset.replicate (m ^ kr.1) kr.2

/-- Unfolding equation for `Nat.Partition.glaisherExpandParts`. -/
theorem glaisherExpandParts_def (m : ℕ) (s : Multiset ℕ) :
    glaisherExpandParts m s = s.bind fun x ↦
      let kr := splitBase m x
      Multiset.replicate (m ^ kr.1) kr.2 :=
  rfl

@[simp]
theorem glaisherExpandParts_zero (m : ℕ) : glaisherExpandParts m 0 = 0 := by
  simp [glaisherExpandParts_def]

@[simp]
theorem glaisherExpandParts_cons (m x : ℕ) (s : Multiset ℕ) :
    glaisherExpandParts m (x ::ₘ s) =
      Multiset.replicate (m ^ (splitBase m x).1) (splitBase m x).2 + glaisherExpandParts m s := by
  simp [glaisherExpandParts_def]

/-- `glaisherExpandParts` preserves the multiset sum when `2 ≤ m`. -/
@[simp]
theorem sum_glaisherExpandParts {m : ℕ} (hm : 2 ≤ m) (s : Multiset ℕ) :
    (glaisherExpandParts m s).sum = s.sum := by
  rw [glaisherExpandParts_def, Multiset.sum_bind]
  calc (s.map fun x ↦ (Multiset.replicate (m ^ (splitBase m x).1) (splitBase m x).2).sum).sum
      = (s.map id).sum := by
        congr 1
        exact Multiset.map_congr rfl fun x _ ↦ by
          simp only [Multiset.sum_replicate, smul_eq_mul, splitBase_pow_mul hm, id]
    _ = s.sum := by simp

/-- Membership characterization for `glaisherExpandParts` when `2 ≤ m`. -/
theorem mem_glaisherExpandParts {m r : ℕ} (hm : 2 ≤ m) {s : Multiset ℕ} :
    r ∈ glaisherExpandParts m s ↔ ∃ x ∈ s, (splitBase m x).2 = r := by
  simp only [glaisherExpandParts_def, Multiset.mem_bind, Multiset.mem_replicate, ne_eq]
  constructor
  · rintro ⟨x, hx, -, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, pow_ne_zero _ (by omega), rfl⟩

/-- Count of an `m`-free positive integer `r` in `glaisherExpandParts m s`. -/
theorem count_glaisherExpandParts {m n r : ℕ} (hm : 2 ≤ m) (hrpos : 0 < r) (hr : ¬ m ∣ r)
    {s : Multiset ℕ} (hsum : s.sum = n) :
    (glaisherExpandParts m s).count r =
      ∑ k ∈ Finset.range (n + 1), s.count (m ^ k * r) * m ^ k := by
  rw [glaisherExpandParts_def, Multiset.count_bind]
  simp only [Multiset.count_replicate]
  have hmap :
      (s.map fun x ↦ if (splitBase m x).2 = r then m ^ (splitBase m x).1 else 0).sum =
        ∑ x ∈ s.toFinset,
          s.count x * (if (splitBase m x).2 = r then m ^ (splitBase m x).1 else 0) := by
    rw [Finset.sum_multiset_map_count]
    simp only [smul_eq_mul]
  rw [hmap]
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ ↦ m ^ k * r) ?_ ?_ ?_ ?_
  · intro k hk hne
    have hc : s.count (m ^ k * r) ≠ 0 := fun h0 ↦ by simp [h0] at hne
    rw [Multiset.mem_toFinset]
    exact Multiset.count_pos.mp (Nat.pos_of_ne_zero hc)
  · intro k₁ _ _ k₂ _ _ h
    have heq := congrArg (fun z ↦ (splitBase m z).1) h
    have hk₁pos : 0 < m ^ k₁ * r := Nat.mul_pos (pow_pos (by omega) k₁) hrpos
    have hk₂pos : 0 < m ^ k₂ * r := Nat.mul_pos (pow_pos (by omega) k₂) hrpos
    rw [splitBase_eq_of_pow_mul hm hk₁pos rfl hr,
      splitBase_eq_of_pow_mul hm hk₂pos rfl hr] at heq
    exact heq
  · intro x hx hne
    rw [Multiset.mem_toFinset] at hx
    have hnot : (splitBase m x).2 = r := by
      by_contra hcon
      simp [hcon] at hne
    set k := (splitBase m x).1
    have hkr : m ^ k * r = x := by
      rw [← hnot]
      exact splitBase_pow_mul hm
    have hklt : k < n + 1 := by
      have hk_pow : k < m ^ k :=
        lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 2)) (Nat.pow_le_pow_left hm k)
      have hpow_le : m ^ k ≤ x := by
        rw [← hkr]
        exact Nat.le_mul_of_pos_right _ hrpos
      have hx_le : x ≤ n := by
        rw [← hsum]
        exact Multiset.le_sum_of_mem hx
      omega
    refine ⟨k, Finset.mem_range.mpr hklt, ?_, hkr⟩
    have hcpos : 0 < s.count (m ^ k * r) := by
      rw [hkr]
      exact Multiset.count_pos.mpr hx
    exact Nat.mul_ne_zero hcpos.ne' (pow_ne_zero _ (by omega))
  · intro k _ _
    have hkpos : 0 < m ^ k * r := Nat.mul_pos (pow_pos (by omega) k) hrpos
    rw [splitBase_eq_of_pow_mul hm hkpos rfl hr]
    simp

/-- Contracts multiplicity `c` of a single base part `r` into parts `m ^ k * r` with multiplicities
given by the base-`m` digits of `c`. -/
def glaisherContractAt (m r c : ℕ) : Multiset ℕ :=
  ∑ k ∈ Finset.range (Nat.digits m c).length,
    Multiset.replicate ((Nat.digits m c).getD k 0) (m ^ k * r)

/-- Unfolding equation for `Nat.Partition.glaisherContractAt`. -/
theorem glaisherContractAt_def (m r c : ℕ) :
    glaisherContractAt m r c =
      ∑ k ∈ Finset.range (Nat.digits m c).length,
        Multiset.replicate ((Nat.digits m c).getD k 0) (m ^ k * r) :=
  rfl

/-- Contracts a multiset `t` by applying `glaisherContractAt` to each distinct part `r ∈ t`. -/
def glaisherContractParts (m : ℕ) (t : Multiset ℕ) : Multiset ℕ :=
  ∑ r ∈ t.toFinset, glaisherContractAt m r (t.count r)

/-- Unfolding equation for `Nat.Partition.glaisherContractParts`. -/
theorem glaisherContractParts_def (m : ℕ) (t : Multiset ℕ) :
    glaisherContractParts m t = ∑ r ∈ t.toFinset, glaisherContractAt m r (t.count r) :=
  rfl

@[simp]
theorem sum_glaisherContractAt (m r c : ℕ) :
    (glaisherContractAt m r c).sum = c * r := by
  rw [glaisherContractAt_def, Multiset.sum_sum]
  simp only [Multiset.sum_replicate, smul_eq_mul, ← mul_assoc]
  rw [← Finset.sum_mul, sum_range_getD_digits_mul_pow]

/-- `glaisherContractParts` preserves the multiset sum. -/
@[simp]
theorem sum_glaisherContractParts (m : ℕ) (t : Multiset ℕ) :
    (glaisherContractParts m t).sum = t.sum := by
  rw [glaisherContractParts_def, Multiset.sum_sum]
  simp_rw [sum_glaisherContractAt]
  exact (Finset.sum_multiset_count t).symm

/-- Every part produced by `glaisherContractAt` is positive when `2 ≤ m` and `0 < r`. -/
theorem pos_of_mem_glaisherContractAt {m r c x : ℕ} (hm : 2 ≤ m) (hr : 0 < r)
    (hx : x ∈ glaisherContractAt m r c) : 0 < x := by
  rw [glaisherContractAt_def, Multiset.mem_sum] at hx
  rcases hx with ⟨k, _, hkx⟩
  rw [Multiset.mem_replicate] at hkx
  rw [hkx.2]
  exact Nat.mul_pos (pow_pos (by omega) k) hr

/-- Every part produced by `glaisherContractParts` is positive when all parts of `t` are positive.
-/
theorem pos_of_mem_glaisherContractParts {m : ℕ} (hm : 2 ≤ m) {t : Multiset ℕ}
    (ht : ∀ r ∈ t, 0 < r) {x : ℕ} (hx : x ∈ glaisherContractParts m t) : 0 < x := by
  rw [glaisherContractParts_def, Multiset.mem_sum] at hx
  rcases hx with ⟨r, hr, hrx⟩
  rw [Multiset.mem_toFinset] at hr
  exact pos_of_mem_glaisherContractAt hm (ht r hr) hrx

private theorem count_glaisherContractAt {m r c x : ℕ} (hm : 2 ≤ m)
    (hr : ¬ m ∣ r) (hx : 0 < x) :
    (glaisherContractAt m r c).count x =
      if (splitBase m x).2 = r then (Nat.digits m c).getD (splitBase m x).1 0 else 0 := by
  rw [glaisherContractAt_def, count_finset_sum]
  simp only [Multiset.count_replicate]
  split_ifs with hmatch
  · set k₀ := (splitBase m x).1
    have hkr : m ^ k₀ * r = x := by
      rw [← hmatch]
      exact splitBase_pow_mul hm
    by_cases hk₀ : k₀ ∈ Finset.range (Nat.digits m c).length
    · rw [Finset.sum_eq_single k₀]
      · simp [hkr]
      · intro k _ hk
        have hne : m ^ k * r ≠ x := by
          intro heq
          have heq' := splitBase_eq_of_pow_mul hm hx heq hr
          rw [splitBase_eq_of_pow_mul hm hx hkr hr] at heq'
          exact hk (Prod.mk.inj heq').1.symm
        simp [hne]
      · intro hk
        exact absurd hk₀ hk
    · rw [Finset.mem_range, not_lt] at hk₀
      rw [getD_eq_zero_of_le hk₀, Finset.sum_eq_zero]
      intro k hk
      have hne : m ^ k * r ≠ x := by
        intro heq
        have heq' := splitBase_eq_of_pow_mul hm hx heq hr
        rw [splitBase_eq_of_pow_mul hm hx hkr hr] at heq'
        have hkeq : k = k₀ := (Prod.mk.inj heq').1.symm
        rw [Finset.mem_range] at hk
        omega
      simp [hne]
  · rw [Finset.sum_eq_zero]
    intro k _
    have hne : m ^ k * r ≠ x := by
      intro heq
      have heq' := splitBase_eq_of_pow_mul hm hx heq hr
      exact hmatch (congrArg Prod.snd heq')
    simp [hne]

/-- Exact multiplicity of `x > 0` in `glaisherContractParts m t` when parts of `t` are positive and
not divisible by `m`. -/
theorem count_glaisherContractParts {m : ℕ} (hm : 2 ≤ m) {t : Multiset ℕ}
    (ht : ∀ r ∈ t, 0 < r ∧ ¬ m ∣ r) {x : ℕ} (hx : 0 < x) :
    (glaisherContractParts m t).count x =
      (Nat.digits m (t.count (splitBase m x).2)).getD (splitBase m x).1 0 := by
  rw [glaisherContractParts_def, count_finset_sum]
  let r₀ := (splitBase m x).2
  change (∑ r ∈ t.toFinset, (glaisherContractAt m r (t.count r)).count x) =
    (Nat.digits m (t.count r₀)).getD (splitBase m x).1 0
  by_cases hr₀ : r₀ ∈ t.toFinset
  · rw [Finset.sum_eq_single r₀]
    · have hrt := ht r₀ (Multiset.mem_toFinset.mp hr₀)
      rw [count_glaisherContractAt hm hrt.2 hx]
      simp [r₀]
    · intro r hr hne
      have hrt := ht r (Multiset.mem_toFinset.mp hr)
      rw [count_glaisherContractAt hm hrt.2 hx]
      simp [r₀, Ne.symm hne]
    · intro hnot
      exact absurd hr₀ hnot
  · have hcount0 : t.count r₀ = 0 := Multiset.count_eq_zero.mpr (by simpa using hr₀)
    rw [hcount0, Nat.digits_zero, List.getD_nil, Finset.sum_eq_zero]
    intro r hr
    have hrt := ht r (Multiset.mem_toFinset.mp hr)
    have hne : r₀ ≠ r := fun heq ↦ hr₀ (by simpa [heq] using hr)
    rw [count_glaisherContractAt hm hrt.2 hx]
    simp [r₀, hne]

/-- Every part multiplicity in `glaisherContractParts m t` is strictly less than `m`. -/
theorem count_glaisherContractParts_lt {m : ℕ} (hm : 2 ≤ m) {t : Multiset ℕ}
    (ht : ∀ r ∈ t, 0 < r ∧ ¬ m ∣ r) (x : ℕ) :
    (glaisherContractParts m t).count x < m := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [Multiset.count_eq_zero.mpr (fun h0 ↦
      (pos_of_mem_glaisherContractParts hm (fun r hr ↦ (ht r hr).1) h0).false)]
    omega
  · rw [count_glaisherContractParts hm ht hx]
    set d := Nat.digits m (t.count (splitBase m x).2)
    by_cases hk : (splitBase m x).1 < d.length
    · rw [getD_eq_getElem hk]
      exact Nat.digits_lt_base (by omega) (List.getElem_mem hk)
    · rw [getD_eq_zero_of_le (not_lt.mp hk)]
      omega

/-- Round-trip identity: `glaisherContractParts m (glaisherExpandParts m s) = s` when every part
of `s` is positive and has multiplicity `< m`. -/
theorem glaisherContractParts_glaisherExpandParts {m n : ℕ} (hm : 2 ≤ m) {s : Multiset ℕ}
    (hs_pos : ∀ x ∈ s, 0 < x) (hs_cnt : ∀ x ∈ s, s.count x < m) (hsum : s.sum = n) :
    glaisherContractParts m (glaisherExpandParts m s) = s := by
  ext x
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hnotL : 0 ∉ glaisherContractParts m (glaisherExpandParts m s) := by
      intro h0
      have hpos := pos_of_mem_glaisherContractParts hm
        (fun r hr ↦ by
          rcases (mem_glaisherExpandParts hm).mp hr with ⟨y, hy, rfl⟩
          exact splitBase_snd_pos hm (hs_pos y hy)) h0
      exact Nat.lt_irrefl 0 hpos
    have hnotR : 0 ∉ s := fun h0 ↦ Nat.lt_irrefl 0 (hs_pos 0 h0)
    rw [Multiset.count_eq_zero.mpr hnotL, Multiset.count_eq_zero.mpr hnotR]
  · have hexp_prop : ∀ r ∈ glaisherExpandParts m s, 0 < r ∧ ¬ m ∣ r := by
      intro r hr
      rcases (mem_glaisherExpandParts hm).mp hr with ⟨y, hy, rfl⟩
      exact ⟨splitBase_snd_pos hm (hs_pos y hy), not_dvd_splitBase_snd hm (hs_pos y hy)⟩
    rw [count_glaisherContractParts hm hexp_prop hx]
    set k₀ := (splitBase m x).1
    set r₀ := (splitBase m x).2
    have hr₀pos : 0 < r₀ := splitBase_snd_pos hm hx
    have hr₀dvd : ¬ m ∣ r₀ := not_dvd_splitBase_snd hm hx
    set c := (glaisherExpandParts m s).count r₀
    have hc_eq : c = ∑ k ∈ Finset.range (n + 1), s.count (m ^ k * r₀) * m ^ k :=
      count_glaisherExpandParts hm hr₀pos hr₀dvd hsum
    have hc_le : c ≤ n := by
      have h1 : c ≤ c * r₀ := Nat.le_mul_of_pos_right c hr₀pos
      have h2 : c * r₀ ≤ (glaisherExpandParts m s).sum :=
        count_mul_le_sum (glaisherExpandParts m s) r₀
      rw [sum_glaisherExpandParts hm] at h2
      omega
    have hlen : (Nat.digits m c).length ≤ n + 1 := by
      rw [Nat.digits_length_le_iff (by omega : 1 < m)]
      have hlt : n < m ^ (n + 1) := by
        calc n < 2 ^ n := Nat.lt_pow_self (by omega)
          _ ≤ m ^ n := Nat.pow_le_pow_left hm n
          _ < m ^ (n + 1) := by
            rw [pow_succ']
            exact lt_mul_of_one_lt_left (pow_pos (by omega) n) (by omega)
      omega
    have hsum_eq :
        ∑ k ∈ Finset.range (n + 1), (Nat.digits m c).getD k 0 * m ^ k =
          ∑ k ∈ Finset.range (n + 1), s.count (m ^ k * r₀) * m ^ k := by
      rw [sum_range_getD_digits_mul_pow_of_le hlen, hc_eq]
    have hf_lt : ∀ k < n + 1, (Nat.digits m c).getD k 0 < m := by
      intro k _
      by_cases hk : k < (Nat.digits m c).length
      · rw [getD_eq_getElem hk]
        exact Nat.digits_lt_base (by omega) (List.getElem_mem hk)
      · rw [getD_eq_zero_of_le (not_lt.mp hk)]
        omega
    have hg_lt : ∀ k < n + 1, s.count (m ^ k * r₀) < m := by
      intro k _
      by_cases hmem : m ^ k * r₀ ∈ s
      · exact hs_cnt _ hmem
      · rw [Multiset.count_eq_zero.mpr hmem]
        omega
    have hinj := (Nat.sum_range_mul_pow_inj hf_lt hg_lt).mp hsum_eq
    have hx_eq : m ^ k₀ * r₀ = x := splitBase_pow_mul hm
    by_cases hk₀ : k₀ < n + 1
    · rw [hinj k₀ hk₀, hx_eq]
    · have hnotmem : x ∉ s := by
        intro hmem
        have hx_le : x ≤ n := by
          rw [← hsum]
          exact Multiset.le_sum_of_mem hmem
        have hk_lt : k₀ < m ^ k₀ :=
          lt_of_lt_of_le (Nat.lt_pow_self (by omega)) (Nat.pow_le_pow_left hm k₀)
        have hm_le : m ^ k₀ ≤ x := by
          rw [← hx_eq]
          exact Nat.le_mul_of_pos_right _ hr₀pos
        omega
      have hk₀len : (Nat.digits m c).length ≤ k₀ := by omega
      rw [getD_eq_zero_of_le hk₀len, Multiset.count_eq_zero.mpr hnotmem]

/-- Round-trip identity: `glaisherExpandParts m (glaisherContractParts m t) = t` when every part
of `t` is positive and not divisible by `m`. -/
theorem glaisherExpandParts_glaisherContractParts {m n : ℕ} (hm : 2 ≤ m) {t : Multiset ℕ}
    (ht : ∀ r ∈ t, 0 < r ∧ ¬ m ∣ r) (hsum : t.sum = n) :
    glaisherExpandParts m (glaisherContractParts m t) = t := by
  ext r
  by_cases hr : 0 < r ∧ ¬ m ∣ r
  · have hsum' : (glaisherContractParts m t).sum = n := by
      rw [sum_glaisherContractParts, hsum]
    rw [count_glaisherExpandParts hm hr.1 hr.2 hsum']
    have hcount_eq : ∀ k, (glaisherContractParts m t).count (m ^ k * r) =
        (Nat.digits m (t.count r)).getD k 0 := by
      intro k
      have hpos_k : 0 < m ^ k * r := Nat.mul_pos (pow_pos (by omega) k) hr.1
      rw [count_glaisherContractParts hm ht hpos_k,
        splitBase_eq_of_pow_mul hm hpos_k rfl hr.2]
    simp_rw [hcount_eq]
    have hcnt_le : t.count r ≤ n := by
      have h1 : t.count r ≤ t.count r * r := Nat.le_mul_of_pos_right _ hr.1
      have h2 : t.count r * r ≤ t.sum := count_mul_le_sum t r
      omega
    have hlen : (Nat.digits m (t.count r)).length ≤ n + 1 := by
      rw [Nat.digits_length_le_iff (by omega : 1 < m)]
      have hlt : n < m ^ (n + 1) := by
        calc n < 2 ^ n := Nat.lt_pow_self (by omega)
          _ ≤ m ^ n := Nat.pow_le_pow_left hm n
          _ < m ^ (n + 1) := by
            rw [pow_succ']
            exact lt_mul_of_one_lt_left (pow_pos (by omega) n) (by omega)
      omega
    exact sum_range_getD_digits_mul_pow_of_le hlen
  · have hnotL : r ∉ glaisherExpandParts m (glaisherContractParts m t) := by
      intro hmem
      rcases (mem_glaisherExpandParts hm).mp hmem with ⟨x, hx, rfl⟩
      have hxpos := pos_of_mem_glaisherContractParts hm (fun y hy ↦ (ht y hy).1) hx
      exact hr ⟨splitBase_snd_pos hm hxpos, not_dvd_splitBase_snd hm hxpos⟩
    have hnotR : r ∉ t := fun hmem ↦ hr (ht r hmem)
    rw [Multiset.count_eq_zero.mpr hnotL, Multiset.count_eq_zero.mpr hnotR]

/-- Glaisher's explicit bijection between partitions of `n` into parts not divisible by `m`
(`Nat.Partition.restricted n (¬ m ∣ ·)`) and partitions of `n` where each part occurs strictly fewer
than `m` times (`Nat.Partition.countRestricted n m`), for any integer base `m ≥ 2`. -/
def glaisherBaseEquiv {n m : ℕ} (hm : 2 ≤ m) :
    {p : n.Partition // p ∈ restricted n (¬ m ∣ ·)} ≃
      {p : n.Partition // p ∈ countRestricted n m} where
  toFun p :=
    ⟨{ parts := glaisherContractParts m p.1.parts
       parts_pos := fun {x} hx ↦
         pos_of_mem_glaisherContractParts hm (fun r hr ↦ p.1.parts_pos hr) hx
       parts_sum := by rw [sum_glaisherContractParts, p.1.parts_sum] },
     by
       simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and]
       intro x _
       have hprop : ∀ r ∈ p.1.parts, 0 < r ∧ ¬ m ∣ r := by
         intro r hr
         have hp' := p.2
         simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
         exact ⟨p.1.parts_pos hr, hp' r hr⟩
       exact count_glaisherContractParts_lt hm hprop x⟩
  invFun q :=
    ⟨{ parts := glaisherExpandParts m q.1.parts
       parts_pos := fun {r} hr ↦ by
         rcases (mem_glaisherExpandParts hm).mp hr with ⟨x, hx, rfl⟩
         exact splitBase_snd_pos hm (q.1.parts_pos hx)
       parts_sum := by rw [sum_glaisherExpandParts hm, q.1.parts_sum] },
     by
       simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
       intro r hr
       rcases (mem_glaisherExpandParts hm).mp hr with ⟨x, hx, rfl⟩
       exact not_dvd_splitBase_snd hm (q.1.parts_pos hx)⟩
  left_inv p := by
    ext1
    apply Partition.ext
    have hprop : ∀ r ∈ p.1.parts, 0 < r ∧ ¬ m ∣ r := by
      intro r hr
      have hp' := p.2
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      exact ⟨p.1.parts_pos hr, hp' r hr⟩
    exact glaisherExpandParts_glaisherContractParts hm hprop p.1.parts_sum
  right_inv q := by
    ext1
    apply Partition.ext
    have hcnt : ∀ x ∈ q.1.parts, q.1.parts.count x < m := by
      intro x hx
      have hq' := q.2
      simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
      exact hq' x hx
    exact glaisherContractParts_glaisherExpandParts hm
      (fun x hx ↦ q.1.parts_pos hx) hcnt q.1.parts_sum

/-- Characterization of the parts of `(glaisherBaseEquiv hm p).1`. -/
@[simp]
theorem glaisherBaseEquiv_parts {n m : ℕ} (hm : 2 ≤ m)
    (p : {p : n.Partition // p ∈ restricted n (¬ m ∣ ·)}) :
    (glaisherBaseEquiv hm p).1.parts = glaisherContractParts m p.1.parts :=
  rfl

/-- Characterization of the parts of `((glaisherBaseEquiv hm).symm q).1`. -/
@[simp]
theorem glaisherBaseEquiv_symm_parts {n m : ℕ} (hm : 2 ≤ m)
    (q : {p : n.Partition // p ∈ countRestricted n m}) :
    ((glaisherBaseEquiv hm).symm q).1.parts = glaisherExpandParts m q.1.parts :=
  rfl

/-- Glaisher's explicit bijection from odd partitions (`Nat.Partition.odds n`) to distinct
partitions (`Nat.Partition.distincts n`), obtained by specializing `glaisherBaseEquiv` to `m = 2`.
-/
def glaisherOddDistinctEquiv (n : ℕ) :
    {p : n.Partition // p ∈ odds n} ≃ {p : n.Partition // p ∈ distincts n} :=
  let e1 : {p : n.Partition // p ∈ odds n} ≃ {p : n.Partition // p ∈ restricted n (¬ 2 ∣ ·)} :=
    { toFun := fun p ↦ ⟨p.1, by simpa [odds, even_iff_two_dvd] using p.2⟩
      invFun := fun p ↦ ⟨p.1, by simpa [odds, even_iff_two_dvd] using p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 : {p : n.Partition // p ∈ countRestricted n 2} ≃ {p : n.Partition // p ∈ distincts n} :=
    { toFun := fun q ↦ ⟨q.1, by simpa [countRestricted_two] using q.2⟩
      invFun := fun q ↦ ⟨q.1, by simp [countRestricted_two]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (e1.trans (glaisherBaseEquiv (by omega : 2 ≤ 2))).trans e2

/-- Glaisher's explicit bijection from distinct partitions (`Nat.Partition.distincts n`) to odd
partitions (`Nat.Partition.odds n`), expanding each part $2^k (2s - 1)$ into $2^k$ copies of
$2s - 1$. -/
def glaisherDistinctOddEquiv (n : ℕ) :
    {p : n.Partition // p ∈ distincts n} ≃ {p : n.Partition // p ∈ odds n} :=
  (glaisherOddDistinctEquiv n).symm

/-- Characterization of the parts of `(glaisherOddDistinctEquiv n p).1`. -/
@[simp]
theorem glaisherOddDistinctEquiv_parts (n : ℕ) (p : {p : n.Partition // p ∈ odds n}) :
    (glaisherOddDistinctEquiv n p).1.parts = glaisherContractParts 2 p.1.parts := by
  simp [glaisherOddDistinctEquiv]

/-- Characterization of the parts of `(glaisherDistinctOddEquiv n q).1`. -/
@[simp]
theorem glaisherDistinctOddEquiv_parts (n : ℕ) (q : {p : n.Partition // p ∈ distincts n}) :
    (glaisherDistinctOddEquiv n q).1.parts = glaisherExpandParts 2 q.1.parts := by
  simp [glaisherDistinctOddEquiv, glaisherOddDistinctEquiv]

/-- Bijective proof of Glaisher's theorem: for `m ≥ 2`, the number of partitions of `n` into parts
not divisible by `m` equals the number of partitions of `n` with each part occurring `< m` times.
-/
theorem card_restricted_eq_card_countRestricted_bijective (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    #(restricted n (¬ m ∣ ·)) = #(countRestricted n m) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (glaisherBaseEquiv (n := n) hm)

/-- Bijective proof of Euler's partition theorem: the number of odd partitions of `n` equals the
number of distinct partitions of `n`. -/
theorem card_odds_eq_card_distincts_bijective (n : ℕ) :
    #(odds n) = #(distincts n) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (glaisherOddDistinctEquiv n)

/-- Non-degenerate base witnesses verifying `glaisherOddDistinctEquiv` and
`glaisherDistinctOddEquiv` on concrete partitions, together with sharpness at `m = 0`. -/
theorem glaisher_bijection_witnesses :
    (∃ q : {q : (6 : ℕ).Partition // q ∈ distincts 6},
      q.1.parts = {6} ∧
      (glaisherDistinctOddEquiv 6 q).1.parts = {3, 3}) ∧
    (∃ p : {p : (6 : ℕ).Partition // p ∈ odds 6},
      p.1.parts = {5, 1} ∧
      (glaisherOddDistinctEquiv 6 p).1.parts = {5, 1}) ∧
    (#(restricted 1 (¬ 0 ∣ ·)) ≠ #(countRestricted 1 0)) := by
  refine ⟨⟨⟨ofSums 6 {6} rfl, ?_⟩, ?_, ?_⟩,
      ⟨⟨ofSums 6 {5, 1} rfl, ?_⟩, ?_, ?_⟩, ?_⟩
  · simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  · decide
  · rw [glaisherDistinctOddEquiv_parts, glaisherExpandParts_def]
    have hof : (ofSums 6 {6} rfl).parts = {6} := by decide
    have h6 : splitBase 2 6 = (1, 3) :=
      splitBase_eq_of_pow_mul (by omega) (by omega) (by norm_num) (by decide)
    rw [hof]
    simp [h6]
  · simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  · decide
  · rw [glaisherOddDistinctEquiv_parts, glaisherContractParts_def]
    have hs : (ofSums 6 {5, 1} rfl).parts = {5, 1} := by decide
    rw [hs]
    have hf : ({5, 1} : Multiset ℕ).toFinset = {5, 1} := by decide
    rw [hf, Finset.sum_pair (by decide)]
    simp only [glaisherContractAt_def]
    decide
  · have h1 : indiscrete 1 ∈ restricted 1 (¬ 0 ∣ ·) := by
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      simp_all
    have h2 : countRestricted 1 0 = ∅ := by
      ext p
      simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_forall, not_lt]
      exact ⟨1, by simp, Nat.zero_le _⟩
    rw [h2, Finset.card_empty]
    exact (Finset.card_pos.mpr ⟨indiscrete 1, h1⟩).ne'

end Partition

end Nat
