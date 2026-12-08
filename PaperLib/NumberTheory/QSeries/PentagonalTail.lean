module

public import PaperLib.NumberTheory.QSeries.Partitions145
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Truncated Pentagonal Tail Series and `(1, 4, 5)` Quotients

Formalization of the negative- and positive-index branches of generalized pentagonal numbers,
the truncated pentagonal tail series `T_k(X)`, and the `(1, 4, 5)`-quotient series
`B_k(X) = T_k(X) / ((1 - X)(1 - X^4)(1 - X^5))` over any commutative ring `R`:

- **Branches of generalized pentagonal numbers (`PowerSeries.genPentagonal`,
  `PowerSeries.vPentagonal`)**: the negative-index branch `g_k = pentagonal (-k) = k(3k + 1)/2`
  and positive-index branch `v_m = pentagonal (m + 1) = (m + 1)(3m + 2)/2`, their interlacing
  `m ≤ g_m < v_m < g_{m+1}`, and strict monotonicity.
- **Pentagonal tail series (`PowerSeries.pentagonalTail`)**: tail extraction from
  `pentagonalSeries`, two-term recurrence `T_k + T_{k+1} = X^{g_k} - X^{g_k + 2k + 1}`, exact
  coefficients at `pentagonal r` and outside `Set.range pentagonal`, and initial support
  (`g_k`, `g_k + 2k + 1`, `g_k + 3k + 2`, then `≥ g_k + 5k + 5`).
- **`(1, 4, 5)` pentagonal tail quotient (`PowerSeries.pentagonalTailQuot145`)**:
  product-clearing identity `B_k * poly145 = T_k`, vanishing below `g_k`, initial values
  `b_k(g_k + t) = countParts145 t` for `0 ≤ t < 2k + 1`, and `b_1(8) = 1`.

## Main declarations

- `PowerSeries.genPentagonal`, `PowerSeries.genPentagonal_def`,
  `PowerSeries.pentagonal_neg_natCast`, `PowerSeries.two_mul_genPentagonal`,
  `PowerSeries.strictMono_genPentagonal`, `PowerSeries.self_le_genPentagonal`,
  `PowerSeries.vPentagonal`, `PowerSeries.vPentagonal_def`,
  `PowerSeries.pentagonal_natCast_succ`, `PowerSeries.two_mul_vPentagonal`,
  `PowerSeries.vPentagonal_eq`, `PowerSeries.genPentagonal_succ_eq`,
  `PowerSeries.genPentagonal_lt_vPentagonal`, `PowerSeries.vPentagonal_lt_genPentagonal_succ`,
  `PowerSeries.strictMono_vPentagonal`, `PowerSeries.succ_le_vPentagonal`,
  `PowerSeries.genPentagonal_add_two_eq`, `PowerSeries.vPentagonal_succ_eq`.
- `PowerSeries.pentagonalTail`, `PowerSeries.pentagonalTail_def`,
  `PowerSeries.pentagonalTail_add_succ`, `PowerSeries.coeff_pentagonalTail_pentagonal`,
  `PowerSeries.coeff_pentagonalTail_eq_zero_of_not_mem`,
  `PowerSeries.coeff_pentagonalTail_genPentagonal_ge`,
  `PowerSeries.coeff_pentagonalTail_vPentagonal_ge`,
  `PowerSeries.coeff_pentagonalTail_pentagonal_succ_ge`,
  `PowerSeries.coeff_pentagonalTail_eq_zero_of_lt`,
  `PowerSeries.coeff_pentagonalTail_genPentagonal`,
  `PowerSeries.coeff_pentagonalTail_add_two_mul_add_one`,
  `PowerSeries.coeff_pentagonalTail_add_three_mul_add_two`,
  `PowerSeries.coeff_pentagonalTail_eq_zero_of_lt_five_mul_add_five`.
- `PowerSeries.pentagonalTailQuot145`, `PowerSeries.pentagonalTailQuot145_def`,
  `PowerSeries.pentagonalTailQuot145_mul_poly145`,
  `PowerSeries.coeff_pentagonalTailQuot145_eq_zero_of_lt`,
  `PowerSeries.coeff_pentagonalTailQuot145_add_of_lt`,
  `PowerSeries.coeff_pentagonalTailQuot145_one_eight`.
-/

public section

open scoped Finset

namespace PowerSeries

open Nat.Partition

/-! ### Branches of Generalized Pentagonal Numbers -/

/-- The negative-index branch of generalized pentagonal numbers,
`g_k = pentagonal (-k) = k * (3 * k + 1) / 2`. -/
@[expose]
def genPentagonal (k : ℕ) : ℕ :=
  k * (3 * k + 1) / 2

/-- Definitional unfolding of `PowerSeries.genPentagonal`. -/
lemma genPentagonal_def (k : ℕ) : genPentagonal k = k * (3 * k + 1) / 2 := rfl

@[simp, grind =]
lemma genPentagonal_zero : genPentagonal 0 = 0 := rfl

@[simp, grind =]
lemma genPentagonal_one : genPentagonal 1 = 2 := rfl

/-- Connection with Mathlib's `pentagonal (-k)`. -/
lemma pentagonal_neg_natCast (k : ℕ) : pentagonal (-(k : ℤ)) = genPentagonal k := by
  rw [pentagonal_neg, genPentagonal_def]
  exact Int.toNat_natCast _

/-- Twice `genPentagonal m` equals `m * (3 * m + 1)`. -/
lemma two_mul_genPentagonal (m : ℕ) : 2 * genPentagonal m = m * (3 * m + 1) := by
  have h := two_mul_natCast_pentagonal (-(m : ℤ))
  rw [pentagonal_neg_natCast] at h
  zify
  rw [h]
  ring

/-- Lower bound `m ≤ genPentagonal m` for all `m : ℕ`. -/
lemma self_le_genPentagonal (m : ℕ) : m ≤ genPentagonal m := by
  have := two_mul_genPentagonal m
  nlinarith

/-- The positive-index branch of generalized pentagonal numbers,
`v_m = pentagonal (m + 1) = (m + 1) * (3 * m + 2) / 2`. -/
@[expose]
def vPentagonal (m : ℕ) : ℕ :=
  (m + 1) * (3 * m + 2) / 2

/-- Definitional unfolding of `PowerSeries.vPentagonal`. -/
lemma vPentagonal_def (m : ℕ) : vPentagonal m = (m + 1) * (3 * m + 2) / 2 := rfl

@[simp, grind =]
lemma vPentagonal_zero : vPentagonal 0 = 1 := rfl

/-- Connection with Mathlib's `pentagonal ((m : ℤ) + 1)`. -/
lemma pentagonal_natCast_succ (m : ℕ) : pentagonal ((m : ℤ) + 1) = vPentagonal m := by
  rw [pentagonal_def, vPentagonal_def]
  have h : ((m : ℤ) + 1) * (3 * ((m : ℤ) + 1) - 1) / 2 =
      (((m + 1) * (3 * m + 2) / 2 : ℕ) : ℤ) := by
    have hmul : ((m : ℤ) + 1) * (3 * ((m : ℤ) + 1) - 1) =
        (((m + 1) * (3 * m + 2) : ℕ) : ℤ) := by push_cast; ring
    rw [hmul]
    norm_cast
  rw [h]
  exact Int.toNat_natCast _

/-- Twice `vPentagonal m` equals `(m + 1) * (3 * m + 2)`. -/
lemma two_mul_vPentagonal (m : ℕ) :
    2 * vPentagonal m = (m + 1) * (3 * m + 2) := by
  have h := two_mul_natCast_pentagonal ((m : ℤ) + 1)
  rw [pentagonal_natCast_succ] at h
  zify
  rw [h]
  ring

/-- Expression of `vPentagonal m` in terms of `genPentagonal m`. -/
lemma vPentagonal_eq (m : ℕ) : vPentagonal m = genPentagonal m + 2 * m + 1 := by
  have h1 := two_mul_genPentagonal m
  have h2 := two_mul_vPentagonal m
  nlinarith

/-- Step relation `genPentagonal (m + 1) = vPentagonal m + m + 1`. -/
lemma genPentagonal_succ_eq (m : ℕ) :
    genPentagonal (m + 1) = vPentagonal m + m + 1 := by
  have h1 := two_mul_genPentagonal (m + 1)
  have h2 := two_mul_vPentagonal m
  nlinarith

/-- Strict inequality `genPentagonal m < vPentagonal m` for all `m : ℕ`. -/
lemma genPentagonal_lt_vPentagonal (m : ℕ) : genPentagonal m < vPentagonal m := by
  rw [vPentagonal_eq]; omega

/-- Strict inequality `vPentagonal m < genPentagonal (m + 1)` for all `m : ℕ`. -/
lemma vPentagonal_lt_genPentagonal_succ (m : ℕ) :
    vPentagonal m < genPentagonal (m + 1) := by
  rw [genPentagonal_succ_eq]; omega

/-- Strict monotonicity of `genPentagonal : ℕ → ℕ`. -/
lemma strictMono_genPentagonal : StrictMono genPentagonal :=
  strictMono_nat_of_lt_succ fun m ↦ (genPentagonal_lt_vPentagonal m).trans
    (vPentagonal_lt_genPentagonal_succ m)

/-- Strict monotonicity of `vPentagonal : ℕ → ℕ`. -/
lemma strictMono_vPentagonal : StrictMono vPentagonal :=
  strictMono_nat_of_lt_succ fun m ↦ (vPentagonal_lt_genPentagonal_succ m).trans
    (genPentagonal_lt_vPentagonal (m + 1))

/-- Lower bound `m + 1 ≤ vPentagonal m` for all `m : ℕ`. -/
lemma succ_le_vPentagonal (m : ℕ) : m + 1 ≤ vPentagonal m := by
  have := two_mul_vPentagonal m
  nlinarith

/-- Two-step relation `genPentagonal (m + 2) = genPentagonal m + 6 * m + 7`. -/
lemma genPentagonal_add_two_eq (m : ℕ) :
    genPentagonal (m + 2) = genPentagonal m + 6 * m + 7 := by
  have h1 := two_mul_genPentagonal m
  have h2 := two_mul_genPentagonal (m + 2)
  nlinarith

/-- Step relation `vPentagonal (m + 1) = genPentagonal m + 5 * m + 5`. -/
lemma vPentagonal_succ_eq (m : ℕ) :
    vPentagonal (m + 1) = genPentagonal m + 5 * m + 5 := by
  have h1 := two_mul_genPentagonal m
  have h2 := two_mul_vPentagonal (m + 1)
  nlinarith

/-! ### Pentagonal Tail Series -/

/-- The `k`-th pentagonal tail series
`T_k(X) = (-1)^k * (pentagonalSeries R - ∑ r ∈ [1 - k, k], (-1)^r X^{pentagonal r})`. -/
noncomputable def pentagonalTail (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  (-1) ^ k * (pentagonalSeries R -
    ∑ r ∈ Finset.Icc (1 - (k : ℤ)) k, ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r)

/-- Definitional unfolding of `PowerSeries.pentagonalTail`. -/
lemma pentagonalTail_def (R : Type*) [CommRing R] (k : ℕ) :
    pentagonalTail R k = (-1) ^ k * (pentagonalSeries R -
      ∑ r ∈ Finset.Icc (1 - (k : ℤ)) k,
        ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) := by rfl

@[simp, grind =]
lemma pentagonalTail_zero (R : Type*) [CommRing R] :
    pentagonalTail R 0 = pentagonalSeries R := by
  simp [pentagonalTail_def]

@[simp, grind =]
lemma map_pentagonalTail {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (pentagonalTail R k) = pentagonalTail S k := by
  have hmap_pent : PowerSeries.map φ (pentagonalSeries R) = pentagonalSeries S := by
    ext n
    rw [coeff_map]
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨r, rfl⟩ := hn
      simp [Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero, hn]
  rw [pentagonalTail_def, pentagonalTail_def, map_mul, map_pow, map_neg, map_one, map_sub,
    hmap_pent, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Int.coe_negOnePow]

/-- Two-term tail recurrence: `T_k + T_{k+1} = X^{g_k} - X^{g_k + 2k + 1}`. -/
theorem pentagonalTail_add_succ (R : Type*) [CommRing R] (k : ℕ) :
    pentagonalTail R k + pentagonalTail R (k + 1) =
      (X : R⟦X⟧) ^ genPentagonal k - (X : R⟦X⟧) ^ (genPentagonal k + 2 * k + 1) := by
  rw [pentagonalTail_def, pentagonalTail_def]
  have hIcc : Finset.Icc (1 - ((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ) =
      insert (-(k : ℤ)) (insert ((k : ℤ) + 1) (Finset.Icc (1 - (k : ℤ)) k)) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hk_not : -(k : ℤ) ∉ insert ((k : ℤ) + 1) (Finset.Icc (1 - (k : ℤ)) k) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hk1_not : (k : ℤ) + 1 ∉ Finset.Icc (1 - (k : ℤ)) k := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hk_not, Finset.sum_insert hk1_not]
  have hpow : (-1 : R⟦X⟧) ^ (k + 1) = -((-1 : R⟦X⟧) ^ k) := by ring
  rw [hpow]
  have hclean :
      (-1 : R⟦X⟧) ^ k * (pentagonalSeries R -
        ∑ r ∈ Finset.Icc (1 - (k : ℤ)) k,
          ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) +
      -((-1 : R⟦X⟧) ^ k) * (pentagonalSeries R -
        ((((-(k : ℤ)).negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-(k : ℤ)) +
          ((((((k : ℤ) + 1).negOnePow : ℤ) : R⟦X⟧) *
            (X : R⟦X⟧) ^ pentagonal ((k : ℤ) + 1)) +
          ∑ r ∈ Finset.Icc (1 - (k : ℤ)) k,
            ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r))) =
      (-1 : R⟦X⟧) ^ k * ((((-(k : ℤ)).negOnePow : ℤ) : R⟦X⟧) *
        (X : R⟦X⟧) ^ pentagonal (-(k : ℤ))) +
      (-1 : R⟦X⟧) ^ k * (((((k : ℤ) + 1).negOnePow : ℤ) : R⟦X⟧) *
        (X : R⟦X⟧) ^ pentagonal ((k : ℤ) + 1)) := by ring
  rw [hclean]
  have hsgn1 : (-1 : R⟦X⟧) ^ k * ((((-(k : ℤ)).negOnePow : ℤ) : R⟦X⟧)) = 1 := by
    rw [Int.coe_negOnePow, Int.natAbs_neg, Int.natAbs_natCast, ← mul_pow]
    simp
  have hsgn2 : (-1 : R⟦X⟧) ^ k * (((((k : ℤ) + 1).negOnePow : ℤ) : R⟦X⟧)) = -1 := by
    rw [Int.coe_negOnePow]
    have hnat : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hnat, pow_succ, ← mul_assoc, ← mul_pow]
    simp
  rw [← mul_assoc, hsgn1, one_mul, ← mul_assoc, hsgn2, neg_one_mul, pentagonal_neg_natCast,
    pentagonal_natCast_succ, vPentagonal_eq, ← sub_eq_add_neg, add_assoc]

private lemma coeff_negOnePow_mul_X_pow (R : Type*) [CommRing R] (n : ℕ) (r : ℤ) :
    (coeff n) (((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) =
      if n = pentagonal r then ((r.negOnePow : ℤ) : R) else 0 := by
  rw [← map_intCast (PowerSeries.C : R →+* R⟦X⟧), coeff_C_mul_X_pow]

private lemma coeff_neg_one_pow_mul (R : Type*) [CommRing R] (n k : ℕ) (f : R⟦X⟧) :
    (coeff n) ((-1 : R⟦X⟧) ^ k * f) = (-1 : R) ^ k * f.coeff n := by
  have h1 : (-1 : R⟦X⟧) ^ k = PowerSeries.C ((-1 : R) ^ k) := by
    rw [map_pow, map_neg, map_one]
  rw [h1, coeff_C_mul]

/-- Exact coefficient of `pentagonalTail R k` at any pentagonal number `pentagonal r`. -/
theorem coeff_pentagonalTail_pentagonal (R : Type*) [CommRing R] (k : ℕ) (r : ℤ) :
    (pentagonalTail R k).coeff (pentagonal r) =
      if r ∈ Finset.Icc (1 - (k : ℤ)) k then 0
      else (-1 : R) ^ k * ((r.negOnePow : ℤ) : R) := by
  rw [pentagonalTail_def, coeff_neg_one_pow_mul, map_sub, coeff_pentagonalSeries_pentagonal,
    map_sum]
  have hsum :
      (∑ r' ∈ Finset.Icc (1 - (k : ℤ)) k,
        (coeff (pentagonal r))
          (((r'.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r')) =
      if r ∈ Finset.Icc (1 - (k : ℤ)) k then ((r.negOnePow : ℤ) : R) else 0 := by
    have hterm : ∀ r' ∈ Finset.Icc (1 - (k : ℤ)) k,
        (coeff (pentagonal r))
          (((r'.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r') =
        if r' = r then ((r.negOnePow : ℤ) : R) else 0 := by
      intro r' _
      rw [coeff_negOnePow_mul_X_pow]
      by_cases hrr : r' = r
      · subst hrr
        simp
      · have hne : pentagonal r ≠ pentagonal r' := fun h ↦ hrr (pentagonal_injective h).symm
        simp [hrr, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  rw [hsum]
  split_ifs <;> simp

/-- Every non-pentagonal coefficient of `pentagonalTail R k` vanishes. -/
theorem coeff_pentagonalTail_eq_zero_of_not_mem (R : Type*) [CommRing R] (k : ℕ) {n : ℕ}
    (hn : n ∉ Set.range pentagonal) :
    (pentagonalTail R k).coeff n = 0 := by
  rw [pentagonalTail_def, coeff_neg_one_pow_mul, map_sub, coeff_pentagonalSeries_eq_zero R hn,
    map_sum]
  have hsum :
      ∑ r ∈ Finset.Icc (1 - (k : ℤ)) k,
        (coeff n) (((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [coeff_negOnePow_mul_X_pow]
    have hne : n ≠ pentagonal r := fun h ↦ hn ⟨r, h.symm⟩
    simp [hne]
  rw [hsum, sub_self, mul_zero]

/-- Tail coefficient at `genPentagonal m` for `m ≥ k`: `(-1)^(m - k)`. -/
theorem coeff_pentagonalTail_genPentagonal_ge (R : Type*) [CommRing R] {k m : ℕ}
    (hkm : k ≤ m) :
    (pentagonalTail R k).coeff (genPentagonal m) = (-1 : R) ^ (m - k) := by
  rw [← pentagonal_neg_natCast, coeff_pentagonalTail_pentagonal]
  have hnot : -(m : ℤ) ∉ Finset.Icc (1 - (k : ℤ)) k := by
    simp only [Finset.mem_Icc]
    omega
  rw [ite_eq_right hnot, Int.coe_negOnePow, Int.natAbs_neg, Int.natAbs_natCast]
  calc (-1 : R) ^ k * (-1 : R) ^ m
      = (-1 : R) ^ k * (-1 : R) ^ (k + (m - k)) := by rw [Nat.add_sub_cancel' hkm]
    _ = ((-1 : R) * (-1 : R)) ^ k * (-1 : R) ^ (m - k) := by
        rw [pow_add, ← mul_assoc, ← mul_pow]
    _ = (-1 : R) ^ (m - k) := by simp

/-- Tail coefficient at `vPentagonal m` for `m ≥ k`: `-(-1)^(m - k)`. -/
lemma coeff_pentagonalTail_vPentagonal_ge (R : Type*) [CommRing R] {k m : ℕ}
    (hkm : k ≤ m) :
    (pentagonalTail R k).coeff (vPentagonal m) = -((-1 : R) ^ (m - k)) := by
  rw [← pentagonal_natCast_succ, coeff_pentagonalTail_pentagonal]
  have hnot : (m : ℤ) + 1 ∉ Finset.Icc (1 - (k : ℤ)) k := by
    simp only [Finset.mem_Icc]
    omega
  rw [ite_eq_right hnot, Int.coe_negOnePow]
  have hnat : ((m : ℤ) + 1).natAbs = m + 1 := by omega
  rw [hnat]
  calc (-1 : R) ^ k * (-1 : R) ^ (m + 1)
      = (-1 : R) ^ k * ((-1 : R) ^ (k + (m - k)) * (-1 : R)) := by
        rw [Nat.add_sub_cancel' hkm, pow_succ]
    _ = -(((-1 : R) * (-1 : R)) ^ k * (-1 : R) ^ (m - k)) := by
        rw [pow_add, mul_pow]
        ring
    _ = -((-1 : R) ^ (m - k)) := by simp

/-- Tail coefficient at `pentagonal ((m : ℤ) + 1)` for `m ≥ k`: `-(-1)^(m - k)`. -/
theorem coeff_pentagonalTail_pentagonal_succ_ge (R : Type*) [CommRing R] {k m : ℕ}
    (hkm : k ≤ m) :
    (pentagonalTail R k).coeff (pentagonal ((m : ℤ) + 1)) = -((-1 : R) ^ (m - k)) := by
  rw [pentagonal_natCast_succ]
  exact coeff_pentagonalTail_vPentagonal_ge R hkm

private lemma coeff_pentagonalTail_mem_tail_cases {k : ℕ} {r : ℤ}
    (hr : r ∉ Finset.Icc (1 - (k : ℤ)) k) :
    (∃ m : ℕ, k ≤ m ∧ r = -(m : ℤ)) ∨ (∃ m : ℕ, k ≤ m ∧ r = (m : ℤ) + 1) := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hr
  rcases hr with hlt | hgt
  · refine Or.inl ⟨(-r).toNat, ?_, ?_⟩ <;> omega
  · refine Or.inr ⟨(r - 1).toNat, ?_, ?_⟩ <;> omega

/-- Every coefficient of `pentagonalTail R k` of degree `< genPentagonal k` vanishes. -/
theorem coeff_pentagonalTail_eq_zero_of_lt (R : Type*) [CommRing R] (k : ℕ) {n : ℕ}
    (hn : n < genPentagonal k) :
    (pentagonalTail R k).coeff n = 0 := by
  by_cases hmem : n ∈ Set.range pentagonal
  · obtain ⟨r, rfl⟩ := hmem
    rw [coeff_pentagonalTail_pentagonal]
    by_cases hr : r ∈ Finset.Icc (1 - (k : ℤ)) k
    · exact ite_eq_left hr
    · exfalso
      rcases coeff_pentagonalTail_mem_tail_cases hr with ⟨m, hkm, rfl⟩ | ⟨m, hkm, rfl⟩
      · rw [pentagonal_neg_natCast] at hn
        have hle : genPentagonal k ≤ genPentagonal m := strictMono_genPentagonal.monotone hkm
        omega
      · rw [pentagonal_natCast_succ] at hn
        have hle : genPentagonal k ≤ vPentagonal m :=
          (strictMono_genPentagonal.monotone hkm).trans (genPentagonal_lt_vPentagonal m).le
        omega
  · exact coeff_pentagonalTail_eq_zero_of_not_mem R k hmem

/-- Leading coefficient of `pentagonalTail R k` at degree `genPentagonal k` is `1`. -/
@[simp, grind =]
theorem coeff_pentagonalTail_genPentagonal (R : Type*) [CommRing R] (k : ℕ) :
    (pentagonalTail R k).coeff (genPentagonal k) = 1 := by
  rw [coeff_pentagonalTail_genPentagonal_ge R le_rfl, Nat.sub_self, pow_zero]

/-- Coefficient of `pentagonalTail R k` at degree `genPentagonal k + 2 * k + 1` is `-1`. -/
@[simp, grind =]
theorem coeff_pentagonalTail_add_two_mul_add_one (R : Type*) [CommRing R] (k : ℕ) :
    (pentagonalTail R k).coeff (genPentagonal k + 2 * k + 1) = -1 := by
  rw [← vPentagonal_eq, coeff_pentagonalTail_vPentagonal_ge R le_rfl, Nat.sub_self, pow_zero]

/-- Coefficient of `pentagonalTail R k` at degree `genPentagonal k + 3 * k + 2` is `-1`. -/
@[simp, grind =]
theorem coeff_pentagonalTail_add_three_mul_add_two (R : Type*) [CommRing R] (k : ℕ) :
    (pentagonalTail R k).coeff (genPentagonal k + 3 * k + 2) = -1 := by
  have heq : genPentagonal (k + 1) = genPentagonal k + 3 * k + 2 := by
    rw [genPentagonal_succ_eq, vPentagonal_eq]; omega
  rw [← heq, coeff_pentagonalTail_genPentagonal_ge R (Nat.le_succ k),
    show k + 1 - k = 1 by omega, pow_one]

/-- Every coefficient of `pentagonalTail R k` below `genPentagonal k + 5 * k + 5` vanishes
outside the three exponents `genPentagonal k`, `genPentagonal k + 2 * k + 1`, and
`genPentagonal k + 3 * k + 2`. -/
theorem coeff_pentagonalTail_eq_zero_of_lt_five_mul_add_five (R : Type*) [CommRing R] (k : ℕ)
    {n : ℕ} (hn : n < genPentagonal k + 5 * k + 5) (h0 : n ≠ genPentagonal k)
    (h1 : n ≠ genPentagonal k + 2 * k + 1) (h2 : n ≠ genPentagonal k + 3 * k + 2) :
    (pentagonalTail R k).coeff n = 0 := by
  by_cases hmem : n ∈ Set.range pentagonal
  · obtain ⟨r, rfl⟩ := hmem
    rw [coeff_pentagonalTail_pentagonal]
    by_cases hr : r ∈ Finset.Icc (1 - (k : ℤ)) k
    · exact ite_eq_left hr
    · exfalso
      rcases coeff_pentagonalTail_mem_tail_cases hr with ⟨m, hkm, rfl⟩ | ⟨m, hkm, rfl⟩
      · rw [pentagonal_neg_natCast] at hn h0 h1 h2
        rcases eq_or_lt_of_le hkm with heq | hlt
        · subst heq; exact h0 rfl
        · have hkm1 : k + 1 ≤ m := hlt
          rcases eq_or_lt_of_le hkm1 with heq1 | hlt2
          · subst heq1
            apply h2
            rw [genPentagonal_succ_eq, vPentagonal_eq]; omega
          · have hge : genPentagonal (k + 2) ≤ genPentagonal m :=
              strictMono_genPentagonal.monotone hlt2
            rw [genPentagonal_add_two_eq] at hge
            omega
      · rw [pentagonal_natCast_succ] at hn h0 h1 h2
        rcases eq_or_lt_of_le hkm with heq | hlt
        · subst heq
          apply h1
          exact vPentagonal_eq k
        · have hge : vPentagonal (k + 1) ≤ vPentagonal m :=
            strictMono_vPentagonal.monotone hlt
          rw [vPentagonal_succ_eq] at hge
          omega
  · exact coeff_pentagonalTail_eq_zero_of_not_mem R k hmem

/-! ### `(1, 4, 5)` Pentagonal Tail Quotient -/

/-- The `(1, 4, 5)` pentagonal tail quotient `B_k(X) = T_k(X) / ((1 - X)(1 - X^4)(1 - X^5))`. -/
noncomputable def pentagonalTailQuot145 (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  pentagonalTail R k * inv145Series R

/-- Definitional unfolding of `PowerSeries.pentagonalTailQuot145`. -/
lemma pentagonalTailQuot145_def (R : Type*) [CommRing R] (k : ℕ) :
    pentagonalTailQuot145 R k = pentagonalTail R k * inv145Series R := by rfl

@[simp, grind =]
lemma map_pentagonalTailQuot145 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (pentagonalTailQuot145 R k) = pentagonalTailQuot145 S k := by
  simp [pentagonalTailQuot145_def]

/-- Product clearing identity: `pentagonalTailQuot145 R k * poly145 R = pentagonalTail R k`. -/
theorem pentagonalTailQuot145_mul_poly145 (R : Type*) [CommRing R] (k : ℕ) :
    pentagonalTailQuot145 R k * poly145 R = pentagonalTail R k := by
  rw [pentagonalTailQuot145_def, mul_assoc, inv145Series_mul_poly145, mul_one]

/-- Every coefficient of `pentagonalTailQuot145 R k` of degree `< genPentagonal k` vanishes. -/
theorem coeff_pentagonalTailQuot145_eq_zero_of_lt (R : Type*) [CommRing R] (k : ℕ) {n : ℕ}
    (hn : n < genPentagonal k) :
    (pentagonalTailQuot145 R k).coeff n = 0 := by
  rw [pentagonalTailQuot145_def, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun xy hxy ↦ ?_
  have hxy1 : xy.1 ≤ n := Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_right xy.1 xy.2
  rw [coeff_pentagonalTail_eq_zero_of_lt R k (lt_of_le_of_lt hxy1 hn), zero_mul]

/-- Initial expansion of `B_k`: `(pentagonalTailQuot145 R k).coeff (genPentagonal k + t) = α(t)`
for `0 ≤ t < 2 * k + 1`. -/
theorem coeff_pentagonalTailQuot145_add_of_lt (R : Type*) [CommRing R] (k : ℕ) {t : ℕ}
    (ht : t < 2 * k + 1) :
    (pentagonalTailQuot145 R k).coeff (genPentagonal k + t) = (countParts145 t : R) := by
  rw [pentagonalTailQuot145_def, PowerSeries.coeff_mul]
  have hmem : (genPentagonal k, t) ∈ Finset.antidiagonal (genPentagonal k + t) :=
    Finset.mem_antidiagonal.mpr rfl
  rw [Finset.sum_eq_single (genPentagonal k, t)]
  · rw [coeff_pentagonalTail_genPentagonal, one_mul, coeff_inv145Series]
  · intro xy hxy hne
    have hsum : xy.1 + xy.2 = genPentagonal k + t := Finset.mem_antidiagonal.mp hxy
    rcases lt_trichotomy xy.1 (genPentagonal k) with hlt | heq | hgt
    · rw [coeff_pentagonalTail_eq_zero_of_lt R k hlt, zero_mul]
    · exfalso
      apply hne
      ext <;> dsimp only <;> omega
    · have hlt_next : xy.1 < genPentagonal k + 5 * k + 5 := by omega
      have hne1 : xy.1 ≠ genPentagonal k + 2 * k + 1 := by omega
      have hne2 : xy.1 ≠ genPentagonal k + 3 * k + 2 := by omega
      rw [coeff_pentagonalTail_eq_zero_of_lt_five_mul_add_five R k hlt_next hgt.ne' hne1 hne2,
        zero_mul]
  · intro hnot
    exact absurd hmem hnot

/-- Exact value `(pentagonalTailQuot145 R 1).coeff 8 = 1`. -/
@[simp, grind =]
theorem coeff_pentagonalTailQuot145_one_eight (R : Type*) [CommRing R] :
    (pentagonalTailQuot145 R 1).coeff 8 = 1 := by
  rw [pentagonalTailQuot145_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hzero : ∀ {i : ℕ}, i < 12 → i ≠ 2 → i ≠ 5 → i ≠ 7 →
      (pentagonalTail R 1).coeff i = 0 := fun hi h2 h5 h7 ↦
    coeff_pentagonalTail_eq_zero_of_lt_five_mul_add_five R 1 (by simpa using hi) h2 h5 h7
  have hc0 : (pentagonalTail R 1).coeff 0 = 0 :=
    hzero (by decide) (by decide) (by decide) (by decide)
  have hc1 : (pentagonalTail R 1).coeff 1 = 0 :=
    hzero (by decide) (by decide) (by decide) (by decide)
  have hc3 : (pentagonalTail R 1).coeff 3 = 0 :=
    hzero (by decide) (by decide) (by decide) (by decide)
  have hc4 : (pentagonalTail R 1).coeff 4 = 0 :=
    hzero (by decide) (by decide) (by decide) (by decide)
  have hc6 : (pentagonalTail R 1).coeff 6 = 0 :=
    hzero (by decide) (by decide) (by decide) (by decide)
  have hc8 : (pentagonalTail R 1).coeff 8 = 0 :=
    hzero (by decide) (by decide) (by decide) (by decide)
  have hc2 : (pentagonalTail R 1).coeff 2 = 1 := by
    simpa using coeff_pentagonalTail_genPentagonal R 1
  have hc5 : (pentagonalTail R 1).coeff 5 = -1 := by
    simpa using coeff_pentagonalTail_add_two_mul_add_one R 1
  have hc7 : (pentagonalTail R 1).coeff 7 = -1 := by
    simpa using coeff_pentagonalTail_add_three_mul_add_two R 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
  simp [coeff_inv145Series]
  norm_num

end PowerSeries
