module

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Order.Lattice.Nat

import CslibFrontier.Foundations.Data.Nat.Choose.Factorization
import Mathlib.Algebra.BigOperators.Fin

/-!
# Dyadic Valuations and Binary-Weight Congruences for Catalan Numbers

This module develops base-`b` digit occurrence counts `Nat.digitCount`, the exact binomial count of
integers below `2 ^ t` of fixed binary Hamming weight, the supremum characterization of
`padicValNat`, the dyadic odd-part parameter
`Nat.dyadicOddHalfPred n = (ordCompl[2] (n + 1) - 1) / 2`, and the classical dyadic valuation and
`2`-power congruence formulas for the Catalan numbers `catalan n` (Kummer, Alter–Kubota, and
Liu–Yeh).

## Main declarations

* `Nat.digitCount`, `Nat.digitCount_def`, `Nat.digitCount_zero`, `Nat.digitCount_mul_add`,
  `Nat.digitCount_mul_of_ne_zero`, `Nat.digitCount_two_one_eq_popcount`,
  `Nat.digitCount_two_one_eq_sum_digits`, `Nat.digitCount_eq_card_filter_fin`: base-`b` digit
  occurrence count and its identification at `(b, d) = (2, 1)` with `Nat.popcount` and binary digit
  sums.
* `Nat.card_filter_popcount_eq`: the number of integers `n < 2 ^ t` with `n.popcount = k` equals
  `t.choose k`.
* `Nat.padicValNat_eq_sSup`: supremum characterization `padicValNat p n = sSup {a | p ^ a ∣ n}`
  for prime `p` and `0 < n`.
* `Nat.dyadicOddHalfPred`, `Nat.dyadicOddHalfPred_def`,
  `Nat.dyadicOddHalfPred_eq_div_pow_padicValNat`, `Nat.dyadicOddHalfPred_zero`,
  `Nat.dyadicOddHalfPred_two_mul`, `Nat.dyadicOddHalfPred_two_mul_add_one`,
  `Nat.dyadicOddHalfPred_of_eq_two_pow_mul`,
  `Nat.two_pow_padicValNat_mul_two_mul_dyadicOddHalfPred_add_one`,
  `Nat.popcount_eq_popcount_dyadicOddHalfPred_add_padicValNat`,
  `Nat.popcount_dyadicOddHalfPred_eq_zero_iff`: the dyadic odd-part parameter `α(n)` with
  `n + 1 = 2 ^ v_2(n + 1) * (2 * α(n) + 1)` and binary Hamming-weight decomposition
  `n.popcount = (α(n)).popcount + v_2(n + 1)`.
* `Nat.padicValNat_two_catalan_add`, `Nat.padicValNat_two_catalan`,
  `Nat.padicValNat_two_catalan_eq_popcount_dyadicOddHalfPred`:
  dyadic valuation formulas for Catalan numbers.
* `Nat.odd_catalan_iff`, `Nat.catalan_modEq_zero_two_pow_iff`,
  `Nat.catalan_modEq_two_pow_succ_iff`, `Nat.catalan_modEq_two_pow_pred_iff`: parity
  characterization (`catalan n` is odd iff `n = 2 ^ s - 1`) and exact modulo-`2 ^ k` congruence
  characterizations for Catalan numbers.
* `Nat.dyadicOddHalfPred_six`, `Nat.exists_odd_catalan_ne_zero`, `Nat.exists_even_catalan`:
  concrete evaluation and nontrivial parity witnesses.
-/

@[expose] public section

namespace Nat

/-! ### Base-`b` digit occurrence counts -/

/-- The number of occurrences of digit `d` in the base-`b` expansion `Nat.digits b n`. -/
def digitCount (b d n : ℕ) : ℕ :=
  (Nat.digits b n).count d

/-- Definitional expansion of `Nat.digitCount`. -/
theorem digitCount_def (b d n : ℕ) : digitCount b d n = (Nat.digits b n).count d :=
  rfl

/-- Zero has empty base-`b` digit list, so every digit occurs `0` times in `0`. -/
@[simp, grind =]
theorem digitCount_zero (b d : ℕ) : digitCount b d 0 = 0 := by
  simp [digitCount_def]

/-- Splitting off the least-significant base-`b` digit `r < b` shifts `Nat.digitCount` by `1`
exactly when `r = d`, provided `r ≠ 0 ∨ n ≠ 0`. -/
theorem digitCount_mul_add {b d r n : ℕ} (hb : 1 < b) (hr : r < b) (h : r ≠ 0 ∨ n ≠ 0) :
    digitCount b d (r + b * n) = (if r = d then 1 else 0) + digitCount b d n := by
  rw [digitCount_def, digitCount_def, Nat.digits_add b hb r n hr h, List.count_cons]
  by_cases hrd : r = d
  · simp [hrd, add_comm]
  · simp [hrd]

/-- Multiplying by the base `b > 1` preserves the occurrence count of every nonzero digit `d`. -/
theorem digitCount_mul_of_ne_zero {b d : ℕ} (hb : 1 < b) (hd : d ≠ 0) (n : ℕ) :
    digitCount b d (b * n) = digitCount b d n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h := digitCount_mul_add (b := b) (d := d) (r := 0) (n := n) hb (by omega) (Or.inr hn)
    simpa [hd.symm] using h

private theorem list_count_one_eq_sum :
    ∀ {L : List ℕ}, (∀ x ∈ L, x < 2) → L.count 1 = L.sum
  | [], _ => by simp
  | a :: l, h => by
    have ha : a < 2 := h a List.mem_cons_self
    have hl : ∀ x ∈ l, x < 2 := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    rw [List.count_cons, List.sum_cons, list_count_one_eq_sum hl]
    interval_cases a <;> simp [add_comm]

/-- The number of `1`-digits in the binary expansion of `n` equals the sum of its base-`2`
digits. -/
theorem digitCount_two_one_eq_sum_digits (n : ℕ) :
    digitCount 2 1 n = (Nat.digits 2 n).sum := by
  rw [digitCount_def]
  exact list_count_one_eq_sum fun x hx ↦ Nat.digits_lt_base (by omega) hx

/-- The number of `1`-digits in the binary expansion of `n` equals its binary Hamming weight
`n.popcount`. -/
@[simp, grind =]
theorem digitCount_two_one_eq_popcount (n : ℕ) : digitCount 2 1 n = n.popcount :=
  (digitCount_two_one_eq_sum_digits n).trans (popcount_eq_sum_digits_two n).symm

private theorem list_count_eq_card_filter_fin (L : List ℕ) (d : ℕ) :
    L.count d =
      ((Finset.univ : Finset (Fin L.length)).filter fun i ↦ L[i] = d).card := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [Finset.card_filter]
    change (a :: l).count d = ∑ i : Fin (l.length + 1), if (a :: l)[i] = d then 1 else 0
    rw [Fin.sum_univ_succ, List.count_cons]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, ← Finset.card_filter] at ih ⊢
    rw [← ih]
    by_cases had : a = d
    · simp [had, add_comm]
    · simp [had]

/-- The occurrence count of digit `d` in `Nat.digits b n` equals the cardinality of the set of
positions `i : Fin (Nat.digits b n).length` at which the `i`-th digit equals `d`. -/
theorem digitCount_eq_card_filter_fin (b d n : ℕ) :
    digitCount b d n =
      ((Finset.univ : Finset (Fin (Nat.digits b n).length)).filter
        fun i ↦ (Nat.digits b n)[i] = d).card :=
  list_count_eq_card_filter_fin (Nat.digits b n) d

/-! ### Exact binary Hamming-weight count below `2 ^ t` -/

private theorem equivBitIndices_subset_range_of_lt_two_pow {t n : ℕ} (hn : n < 2 ^ t) :
    Finset.equivBitIndices n ⊆ Finset.range t := by
  intro i hi
  rw [Finset.mem_range]
  simp only [Finset.equivBitIndices_apply, List.mem_toFinset, mem_bitIndices] at hi
  exact (Nat.pow_lt_pow_iff_right one_lt_two).mp ((ge_two_pow_of_testBit hi).trans_lt hn)

private theorem equivBitIndices_symm_lt_two_pow_of_subset_range {t : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range t) : Finset.equivBitIndices.symm s < 2 ^ t := by
  have hsum : Finset.equivBitIndices.symm s ≤ Finset.equivBitIndices.symm (Finset.range t) :=
    Finset.sum_le_sum_of_subset hs
  have htop : Finset.equivBitIndices.symm (Finset.range t) = 2 ^ t - 1 := by
    rw [← Finset.equivBitIndices_two_pow_sub_one, Equiv.symm_apply_apply]
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  omega

/-- The number of natural numbers `n < 2 ^ t` with binary Hamming weight `k` equals `t.choose k`. -/
theorem card_filter_popcount_eq (t k : ℕ) :
    ((Finset.range (2 ^ t)).filter fun n ↦ n.popcount = k).card = t.choose k := by
  have hbij :
      ((Finset.range (2 ^ t)).filter fun n ↦ n.popcount = k).card =
        ((Finset.range t).powersetCard k).card := by
    refine Finset.card_nbij' (fun n ↦ Finset.equivBitIndices n)
      (fun s ↦ Finset.equivBitIndices.symm s) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
        Finset.mem_powersetCard] at hn ⊢
      exact ⟨equivBitIndices_subset_range_of_lt_two_pow hn.1, by rw [← popcount_def]; exact hn.2⟩
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.mem_range] at hs ⊢
      refine ⟨equivBitIndices_symm_lt_two_pow_of_subset_range hs.1, ?_⟩
      rw [popcount_def, Equiv.apply_symm_apply, hs.2]
    · intro n _
      exact Equiv.symm_apply_apply Finset.equivBitIndices n
    · intro s _
      exact Equiv.apply_symm_apply Finset.equivBitIndices s
  rw [hbij, Finset.card_powersetCard, Finset.card_range]

/-! ### `p`-adic valuation supremum and the dyadic odd-part parameter -/

/-- For a prime `p` and positive `n`, `padicValNat p n` is the supremum of all exponents `a`
such that `p ^ a ∣ n`. -/
theorem padicValNat_eq_sSup {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    padicValNat p n = sSup {a : ℕ | p ^ a ∣ n} := by
  have hgreatest : IsGreatest {a : ℕ | p ^ a ∣ n} (padicValNat p n) := by
    refine ⟨?_, ?_⟩
    · rw [Set.mem_ofPred_eq, padicValNat_def]
      exact pow_multiplicity_dvd p n
    · intro a ha
      rw [Set.mem_ofPred_eq] at ha
      rw [padicValNat_def]
      exact (pow_dvd_iff_le_multiplicity (Fact.out : p.Prime).ne_one hn.ne').mp ha
  exact hgreatest.csSup_eq.symm

/-- The dyadic odd-part parameter `α(n) = (ordCompl[2] (n + 1) - 1) / 2`, uniquely characterized by
`n + 1 = 2 ^ padicValNat 2 (n + 1) * (2 * α(n) + 1)`. -/
def dyadicOddHalfPred (n : ℕ) : ℕ :=
  (ordCompl[2] (n + 1) - 1) / 2

/-- Definitional expansion of `Nat.dyadicOddHalfPred`. -/
theorem dyadicOddHalfPred_def (n : ℕ) :
    dyadicOddHalfPred n = (ordCompl[2] (n + 1) - 1) / 2 :=
  rfl

private theorem padicValNat_two_eq_factorization (n : ℕ) :
    padicValNat 2 n = n.factorization 2 := by
  rw [padicValNat_def, multiplicity_eq_factorization prime_two]

/-- Formula expressing `dyadicOddHalfPred n` directly in terms of `padicValNat 2 (n + 1)`. -/
theorem dyadicOddHalfPred_eq_div_pow_padicValNat (n : ℕ) :
    dyadicOddHalfPred n = ((n + 1) / 2 ^ padicValNat 2 (n + 1) - 1) / 2 := by
  rw [dyadicOddHalfPred_def, padicValNat_two_eq_factorization]

/-- The dyadic odd-part parameter of `0` is `0`. -/
@[simp, grind =]
theorem dyadicOddHalfPred_zero : dyadicOddHalfPred 0 = 0 := by
  rw [dyadicOddHalfPred_def]
  simp

/-- For every even argument `2 * n`, the odd part of `2 * n + 1` is itself, so
`dyadicOddHalfPred (2 * n) = n`. -/
@[simp, grind =]
theorem dyadicOddHalfPred_two_mul (n : ℕ) : dyadicOddHalfPred (2 * n) = n := by
  rw [dyadicOddHalfPred_def]
  have hodd : ordCompl[2] (2 * n + 1) = 2 * n + 1 :=
    (ordCompl_eq_self_iff_zero_or_not_dvd (2 * n + 1) prime_two).mpr (Or.inr (by omega))
  rw [hodd]
  omega

/-- For every odd argument `2 * n + 1`, dividing `2 * n + 2` by `2` preserves the odd part, so
`dyadicOddHalfPred (2 * n + 1) = dyadicOddHalfPred n`. -/
@[simp, grind =]
theorem dyadicOddHalfPred_two_mul_add_one (n : ℕ) :
    dyadicOddHalfPred (2 * n + 1) = dyadicOddHalfPred n := by
  rw [dyadicOddHalfPred_def, dyadicOddHalfPred_def,
    show 2 * n + 1 + 1 = 2 ^ 1 * (n + 1) by omega, ordCompl_self_pow_mul (n + 1) 1 prime_two]

/-- If `n + 1 = 2 ^ s * (2 * a + 1)`, then `dyadicOddHalfPred n = a`. -/
theorem dyadicOddHalfPred_of_eq_two_pow_mul {n s a : ℕ} (h : n + 1 = 2 ^ s * (2 * a + 1)) :
    dyadicOddHalfPred n = a := by
  rw [dyadicOddHalfPred_def, h, ordCompl_pow_mul_of_not_dvd s prime_two (by omega)]
  omega

/-- Canonical `2`-adic factorization of `n + 1` in terms of `dyadicOddHalfPred n`:
`2 ^ padicValNat 2 (n + 1) * (2 * dyadicOddHalfPred n + 1) = n + 1`. -/
theorem two_pow_padicValNat_mul_two_mul_dyadicOddHalfPred_add_one (n : ℕ) :
    2 ^ padicValNat 2 (n + 1) * (2 * dyadicOddHalfPred n + 1) = n + 1 := by
  have hndvd : ¬ 2 ∣ ordCompl[2] (n + 1) := not_dvd_ordCompl prime_two n.succ_ne_zero
  obtain ⟨k, hk⟩ : Odd (ordCompl[2] (n + 1)) :=
    Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hndvd)
  have hodd : 2 * dyadicOddHalfPred n + 1 = ordCompl[2] (n + 1) := by
    rw [dyadicOddHalfPred_def, hk]
    omega
  rw [hodd, padicValNat_two_eq_factorization]
  exact ordProj_mul_ordCompl_eq_self (n + 1) 2

/-- Binary Hamming-weight decomposition via the dyadic odd-part parameter:
`n.popcount = (dyadicOddHalfPred n).popcount + padicValNat 2 (n + 1)`. -/
theorem popcount_eq_popcount_dyadicOddHalfPred_add_padicValNat (n : ℕ) :
    n.popcount = (dyadicOddHalfPred n).popcount + padicValNat 2 (n + 1) := by
  induction n using Nat.binaryRec with
  | zero =>
    simp [padicValNat_def]
  | bit b m ih =>
    cases b
    · have hndvd : ¬ 2 ∣ 2 * m + 1 := by omega
      rw [bit_false, popcount_two_mul, dyadicOddHalfPred_two_mul, padicValNat_def,
        multiplicity_eq_zero_of_not_dvd hndvd, add_zero]
    · have hval : padicValNat 2 (2 * m + 1 + 1) = padicValNat 2 (m + 1) + 1 := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, padicValNat_def,
          multiplicity_base_mul one_lt_two (Nat.succ_ne_zero m), ← padicValNat_def]
      rw [bit_true, popcount_two_mul_add_one, dyadicOddHalfPred_two_mul_add_one, hval, ih]
      omega

/-- The dyadic odd-part parameter of `n` has zero binary Hamming weight if and only if
`n = 2 ^ s - 1` for some `s : ℕ`. -/
theorem popcount_dyadicOddHalfPred_eq_zero_iff {n : ℕ} :
    (dyadicOddHalfPred n).popcount = 0 ↔ ∃ s : ℕ, n = 2 ^ s - 1 := by
  rw [popcount_eq_zero_iff]
  constructor
  · intro h
    refine ⟨padicValNat 2 (n + 1), ?_⟩
    have hfac := two_pow_padicValNat_mul_two_mul_dyadicOddHalfPred_add_one n
    rw [h] at hfac
    omega
  · rintro ⟨s, rfl⟩
    have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    exact dyadicOddHalfPred_of_eq_two_pow_mul (s := s) (a := 0) (by omega)

/-! ### Catalan dyadic valuation and modulo-`2 ^ k` congruences -/

private theorem catalan_ne_zero (n : ℕ) : catalan n ≠ 0 := by
  intro h0
  have hcb := succ_mul_catalan_eq_centralBinom n
  rw [h0, mul_zero] at hcb
  exact (centralBinom_pos n).ne hcb

/-- Additive dyadic valuation identity for Catalan numbers:
`padicValNat 2 (catalan n) + padicValNat 2 (n + 1) = n.popcount`. -/
theorem padicValNat_two_catalan_add (n : ℕ) :
    padicValNat 2 (catalan n) + padicValNat 2 (n + 1) = n.popcount := by
  rw [padicValNat_two_eq_factorization, padicValNat_two_eq_factorization, add_comm,
    ← Finsupp.add_apply, ← factorization_mul n.succ_ne_zero (catalan_ne_zero n),
    succ_mul_catalan_eq_centralBinom, factorization_centralBinom_two,
    popcount_eq_sum_digits_two]

/-- **Alter–Kubota formula**: the `2`-adic valuation of the `n`-th Catalan number is
`n.popcount - padicValNat 2 (n + 1)`. -/
theorem padicValNat_two_catalan (n : ℕ) :
    padicValNat 2 (catalan n) = n.popcount - padicValNat 2 (n + 1) := by
  have h := padicValNat_two_catalan_add n
  omega

/-- The `2`-adic valuation of `catalan n` equals the binary Hamming weight of
`dyadicOddHalfPred n`. -/
theorem padicValNat_two_catalan_eq_popcount_dyadicOddHalfPred (n : ℕ) :
    padicValNat 2 (catalan n) = (dyadicOddHalfPred n).popcount := by
  have h1 := padicValNat_two_catalan_add n
  have h2 := popcount_eq_popcount_dyadicOddHalfPred_add_padicValNat n
  omega

/-- The `n`-th Catalan number is odd if and only if `n = 2 ^ s - 1` for some `s : ℕ`. -/
theorem odd_catalan_iff (n : ℕ) : Odd (catalan n) ↔ ∃ s : ℕ, n = 2 ^ s - 1 := by
  rw [← popcount_dyadicOddHalfPred_eq_zero_iff,
    ← padicValNat_two_catalan_eq_popcount_dyadicOddHalfPred, padicValNat_def,
    multiplicity_eq_zero_iff, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  have hne : catalan n ≠ 0 := catalan_ne_zero n
  simp [hne]

/-- The `n`-th Catalan number is divisible by `2 ^ k` if and only if
`k ≤ (dyadicOddHalfPred n).popcount`. -/
theorem catalan_modEq_zero_two_pow_iff (n k : ℕ) :
    catalan n ≡ 0 [MOD 2 ^ k] ↔ k ≤ (dyadicOddHalfPred n).popcount := by
  rw [modEq_zero_iff_dvd, ← padicValNat_two_catalan_eq_popcount_dyadicOddHalfPred,
    padicValNat_def, pow_dvd_iff_le_multiplicity (by decide) (catalan_ne_zero n)]

private theorem modEq_two_pow_succ_iff_dvd_and_not_dvd (m k : ℕ) :
    m ≡ 2 ^ k [MOD 2 ^ (k + 1)] ↔ 2 ^ k ∣ m ∧ ¬ 2 ^ (k + 1) ∣ m := by
  have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k)
  constructor
  · intro h
    have hmod : m % 2 ^ (k + 1) = 2 ^ k := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using h
    have hdecomp : m = 2 ^ k * (2 * (m / 2 ^ (k + 1)) + 1) := by
      calc
        m = 2 ^ (k + 1) * (m / 2 ^ (k + 1)) + m % 2 ^ (k + 1) :=
          (Nat.div_add_mod m (2 ^ (k + 1))).symm
        _ = 2 ^ (k + 1) * (m / 2 ^ (k + 1)) + 2 ^ k := by rw [hmod]
        _ = 2 ^ k * (2 * (m / 2 ^ (k + 1)) + 1) := by rw [pow_succ]; ring
    refine ⟨⟨2 * (m / 2 ^ (k + 1)) + 1, hdecomp⟩, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero, hmod]
    exact (Nat.two_pow_pos k).ne'
  · rintro ⟨⟨q, rfl⟩, hndvd⟩
    have hq_not_dvd : ¬ 2 ∣ q := by
      intro h2
      obtain ⟨r, rfl⟩ := h2
      apply hndvd
      exact ⟨r, by rw [pow_succ]; ring⟩
    have hq_mod : q % 2 = 1 := by omega
    have hdecomp : 2 ^ k * q = 2 ^ (k + 1) * (q / 2) + 2 ^ k := by
      have hq : q = 2 * (q / 2) + 1 := by omega
      calc
        2 ^ k * q = 2 ^ k * (2 * (q / 2) + 1) := congrArg (2 ^ k * ·) hq
        _ = 2 ^ (k + 1) * (q / 2) + 2 ^ k := by rw [pow_succ]; ring
    rw [Nat.ModEq, hdecomp, Nat.mul_add_mod]

/-- Exact congruence criterion modulo `2 ^ (k + 1)`: `catalan n ≡ 2 ^ k [MOD 2 ^ (k + 1)]` if and
only if `(dyadicOddHalfPred n).popcount = k`. -/
theorem catalan_modEq_two_pow_succ_iff (n k : ℕ) :
    catalan n ≡ 2 ^ k [MOD 2 ^ (k + 1)] ↔ (dyadicOddHalfPred n).popcount = k := by
  rw [modEq_two_pow_succ_iff_dvd_and_not_dvd,
    pow_dvd_iff_le_multiplicity (by decide) (catalan_ne_zero n),
    pow_dvd_iff_le_multiplicity (by decide) (catalan_ne_zero n),
    ← padicValNat_def, padicValNat_two_catalan_eq_popcount_dyadicOddHalfPred]
  omega

/-- For `1 ≤ k`, `catalan n ≡ 2 ^ (k - 1) [MOD 2 ^ k]` if and only if
`(dyadicOddHalfPred n).popcount = k - 1`. -/
theorem catalan_modEq_two_pow_pred_iff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    catalan n ≡ 2 ^ (k - 1) [MOD 2 ^ k] ↔ (dyadicOddHalfPred n).popcount = k - 1 := by
  cases k with
  | zero => omega
  | succ m => exact catalan_modEq_two_pow_succ_iff n m

/-! ### Concrete evaluations and parity witnesses -/

/-- Concrete evaluation of `dyadicOddHalfPred` at `6`: `6 + 1 = 7 = 2 ^ 0 * (2 * 3 + 1)`. -/
theorem dyadicOddHalfPred_six : dyadicOddHalfPred 6 = 3 :=
  dyadicOddHalfPred_two_mul 3

/-- Non-vacuity witness: there exists a nonzero index (`n = 3`) whose Catalan number is odd. -/
theorem exists_odd_catalan_ne_zero : ∃ n : ℕ, n ≠ 0 ∧ Odd (catalan n) :=
  ⟨3, by decide, by rw [catalan_three]; exact ⟨2, rfl⟩⟩

/-- Non-tautology witness: there exists an index (`n = 2`) whose Catalan number is even. -/
theorem exists_even_catalan : ∃ n : ℕ, Even (catalan n) :=
  ⟨2, by rw [catalan_two]; exact ⟨1, rfl⟩⟩

end Nat
