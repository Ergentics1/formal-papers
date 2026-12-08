module

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jacobsthal and Fibonacci Recurrence Identities

This module establishes positivity, monotonicity, Binet-type, addition, splitting,
weighted finite-sum, and linear recurrence identities for the Jacobsthal sequence
`Nat.jacobsthalSeq` (`J_0 = 0`, `J_1 = 1`, `J_{n + 2} = J_{n + 1} + 2 * J_n`) and the
Fibonacci sequence `Nat.fib` over arbitrary commutative rings and characteristic-zero
fields.

## Main results

- `Nat.zero_lt_jacobsthal`, `Nat.jacobsthal_mono_succ`, `Nat.jacobsthal_le_of_le`:
  positivity for `1 ≤ n` and monotonicity of `Nat.jacobsthalSeq`.
- `Nat.jacobsthal_eq_binet`: Binet formula `J_n = (2 ^ n - (-1) ^ n) / 3` over any
  characteristic-zero field.
- `Nat.jacobsthal_add_one_add`, `Nat.jacobsthal_add_one_add_ring`,
  `Nat.jacobsthal_add_one_sub_two_mul`: first-order linear relations `J_{n + 1} + J_n = 2 ^ n`
  and `J_{n + 1} - 2 * J_n = (-1) ^ n`.
- `Nat.jacobsthal_add_identity`, `Nat.jacobsthal_split`, `Nat.jacobsthal_split_ring`:
  index-addition and index-splitting convolution formulas derived from Lucas sequences
  `LinearRecurrence.lucasU 1 (-2)`.
- `Nat.three_mul_sum_two_pow_mul_jacobsthal`, `Nat.sum_two_pow_mul_jacobsthal`,
  `Nat.three_mul_sum_neg_one_pow_mul_jacobsthal`, `Nat.sum_neg_one_pow_mul_jacobsthal`:
  closed-form evaluations of `∑_{j=1}^n 2^j J_{n - j}` and `∑_{j=1}^n (-1)^{n + j} J_j`.
- `Nat.fib_four_neighbor_identity`, `Nat.fib_boundary_identity`: four-neighbor bilinear
  and three-step linear recurrence identities for `Nat.fib`.

All proofs use standard Lean axioms.
-/

public section

namespace Nat

/-! ### Positivity, monotonicity, and Binet formula -/

/-- The Jacobsthal number `Nat.jacobsthalSeq n` is strictly positive for every `n ≥ 1`. -/
theorem zero_lt_jacobsthal {n : ℕ} (hn : 1 ≤ n) : 0 < jacobsthalSeq n := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => simp
  | more k _ ih1 =>
    cases k with
    | zero => decide
    | succ m =>
      rw [jacobsthalSeq_add_two]
      have h1 : 0 < jacobsthalSeq (m + 2) := ih1 (by omega)
      omega

/-- Consecutive Jacobsthal numbers satisfy `jacobsthalSeq n ≤ jacobsthalSeq (n + 1)`. -/
theorem jacobsthal_mono_succ (n : ℕ) : jacobsthalSeq n ≤ jacobsthalSeq (n + 1) := by
  rcases n with _ | _ | m
  · decide
  · decide
  · rw [jacobsthalSeq_add_two (m + 1)]
    omega

/-- The Jacobsthal sequence `Nat.jacobsthalSeq` is monotone increasing on `ℕ`. -/
theorem jacobsthal_le_of_le {m n : ℕ} (h : m ≤ n) : jacobsthalSeq m ≤ jacobsthalSeq n :=
  monotone_nat_of_le_succ jacobsthal_mono_succ h

/-- Binet formula `J_n = (2 ^ n - (-1) ^ n) / 3` over any field `K` of characteristic zero. -/
theorem jacobsthal_eq_binet {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (jacobsthalSeq n : K) = ((2 : K) ^ n - (-1 : K) ^ n) / 3 := by
  have h := Nat.three_mul_cast_jacobsthalSeq_eq K n
  rw [eq_div_iff (by norm_num : (3 : K) ≠ 0), mul_comm]
  exact h

/-! ### First-order linear relations -/

/-- Sum of consecutive Jacobsthal numbers: `J_{n + 1} + J_n = 2 ^ n` in `ℕ`. -/
theorem jacobsthal_add_one_add (n : ℕ) : jacobsthalSeq (n + 1) + jacobsthalSeq n = 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [jacobsthalSeq_add_two, pow_succ']
    omega

/-- Sum of consecutive Jacobsthal numbers over any commutative ring `R`:
`J_{n + 1} + J_n = 2 ^ n`. -/
theorem jacobsthal_add_one_add_ring (R : Type*) [CommRing R] (n : ℕ) :
    (jacobsthalSeq (n + 1) : R) + (jacobsthalSeq n : R) = (2 : R) ^ n := by
  have h := congrArg (Nat.cast : ℕ → R) (jacobsthal_add_one_add n)
  push_cast at h
  exact h

/-- Alternating difference of consecutive Jacobsthal numbers over any commutative ring `R`:
`J_{n + 1} - 2 * J_n = (-1) ^ n`. -/
theorem jacobsthal_add_one_sub_two_mul (R : Type*) [CommRing R] (n : ℕ) :
    (jacobsthalSeq (n + 1) : R) - 2 * (jacobsthalSeq n : R) = (-1 : R) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [jacobsthalSeq_add_two]
    push_cast
    rw [pow_succ]
    linear_combination -ih

/-! ### Index addition and splitting identities -/

/-- Symmetric addition formula for Jacobsthal numbers over any commutative ring `R`:
for `1 ≤ m` and `1 ≤ n`,
`J_m * (J_{n + 1} + 2 * J_{n - 1}) + J_n * (J_{m + 1} + 2 * J_{m - 1}) = 2 * J_{m + n}`. -/
theorem jacobsthal_add_identity (R : Type*) [CommRing R] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (jacobsthalSeq m : R) * ((jacobsthalSeq (n + 1) : R) + 2 * (jacobsthalSeq (n - 1) : R)) +
      (jacobsthalSeq n : R) * ((jacobsthalSeq (m + 1) : R) + 2 * (jacobsthalSeq (m - 1) : R)) =
      2 * (jacobsthalSeq (m + n) : R) := by
  have h1 := LinearRecurrence.lucasU_add_one (1 : R) (-2 : R) (m - 1) n
  have h2 := LinearRecurrence.lucasU_add_one (1 : R) (-2 : R) m (n - 1)
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hmn1 : m - 1 + n + 1 = m + n := by omega
  have hmn2 : m + (n - 1) + 1 = m + n := by omega
  rw [hm1, hmn1] at h1
  rw [hn1, hmn2] at h2
  simp only [← cast_jacobsthalSeq_eq_lucasU] at h1 h2
  linear_combination -(h1 + h2)

/-- Index-splitting convolution identity for Jacobsthal numbers over any commutative ring `R`:
for `1 ≤ j` and `j < n`, `J_{n - 1} = J_j * J_{n - j} + 2 * J_{j - 1} * J_{n - j - 1}`. -/
theorem jacobsthal_split_ring (R : Type*) [CommRing R] {j n : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    (jacobsthalSeq (n - 1) : R) =
      (jacobsthalSeq j : R) * (jacobsthalSeq (n - j) : R) +
        2 * (jacobsthalSeq (j - 1) : R) * (jacobsthalSeq (n - j - 1) : R) := by
  have h := LinearRecurrence.lucasU_add_one (1 : R) (-2 : R) (j - 1) (n - j - 1)
  have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hnj1 : n - j - 1 + 1 = n - j := by omega
  have hsum : j - 1 + (n - j - 1) + 1 = n - 1 := by omega
  rw [hj1, hnj1, hsum] at h
  simp only [← cast_jacobsthalSeq_eq_lucasU] at h
  linear_combination h

/-- Index-splitting convolution identity for Jacobsthal numbers in `ℕ`:
for `1 ≤ j` and `j < n`, `J_{n - 1} = J_j * J_{n - j} + 2 * J_{j - 1} * J_{n - j - 1}`. -/
theorem jacobsthal_split {j n : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    jacobsthalSeq (n - 1) =
      jacobsthalSeq j * jacobsthalSeq (n - j) +
        2 * jacobsthalSeq (j - 1) * jacobsthalSeq (n - j - 1) := by
  exact_mod_cast jacobsthal_split_ring ℤ hj hjn

/-! ### Weighted finite sums of Jacobsthal numbers -/

private theorem sum_two_pow_mul_jacobsthal_succ (R : Type*) [CommRing R] (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 (n + 1), (2 : R) ^ j * (jacobsthalSeq (n + 1 - j) : R)) =
      2 * (jacobsthalSeq n : R) +
        2 * ∑ j ∈ Finset.Icc 1 n, (2 : R) ^ j * (jacobsthalSeq (n - j) : R) := by
  have hsplit : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 (n + 1) := by simp
  rw [hsplit, Finset.sum_insert hnotmem]
  have himg : Finset.Icc 2 (n + 1) = (Finset.Icc 1 n).image (· + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨y, hy, rfl⟩
      omega
  rw [himg, Finset.sum_image (fun a _ b _ hab => by omega)]
  simp only [Nat.add_sub_add_right, Nat.add_sub_cancel, pow_one]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ]
  ring

/-- Ring-level weighted power sum
`3 * ∑_{j=1}^n 2^j * J_{n - j} = 2 * (n * J_{n - 1} + (n - 1) * J_n)` over any commutative
ring `R` (using truncated `ℕ` subtraction `0 - 1 = 0` when `n = 0`). -/
theorem three_mul_sum_two_pow_mul_jacobsthal (R : Type*) [CommRing R] (n : ℕ) :
    3 * (∑ j ∈ Finset.Icc 1 n, (2 : R) ^ j * (jacobsthalSeq (n - j) : R)) =
      2 * ((n : R) * (jacobsthalSeq (n - 1) : R) + ((n : R) - 1) * (jacobsthalSeq n : R)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_two_pow_mul_jacobsthal_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hlin :
        3 * (2 * (jacobsthalSeq n : R) +
          2 * ∑ j ∈ Finset.Icc 1 n, (2 : R) ^ j * (jacobsthalSeq (n - j) : R)) =
        6 * (jacobsthalSeq n : R) +
          2 * (3 * ∑ j ∈ Finset.Icc 1 n, (2 : R) ^ j * (jacobsthalSeq (n - j) : R)) := by ring
    rw [hlin, ih]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [jacobsthalSeq_add_two]
      push_cast
      ring

/-- Closed form for `∑_{j=1}^n 2^j * J_{n - j}` over any field `K` of characteristic zero. -/
theorem sum_two_pow_mul_jacobsthal (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (2 : K) ^ j * (jacobsthalSeq (n - j) : K) =
      (2 / 3 : K) *
        ((n : K) * (jacobsthalSeq (n - 1) : K) + ((n : K) - 1) * (jacobsthalSeq n : K)) := by
  have h := three_mul_sum_two_pow_mul_jacobsthal K n
  have hdiv :
      (2 / 3 : K) *
        ((n : K) * (jacobsthalSeq (n - 1) : K) + ((n : K) - 1) * (jacobsthalSeq n : K)) =
      (2 *
        ((n : K) * (jacobsthalSeq (n - 1) : K) + ((n : K) - 1) * (jacobsthalSeq n : K))) / 3 := by
    ring
  rw [hdiv, eq_div_iff (by norm_num : (3 : K) ≠ 0), mul_comm]
  exact h

private theorem sum_neg_one_pow_mul_jacobsthal_succ (R : Type*) [CommRing R] (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 (n + 1), (-1 : R) ^ (n + 1 + j) * (jacobsthalSeq j : R)) =
      (jacobsthalSeq (n + 1) : R) -
        ∑ j ∈ Finset.Icc 1 n, (-1 : R) ^ (n + j) * (jacobsthalSeq j : R) := by
  have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hsplit, Finset.sum_insert hnotmem]
  have heven : (-1 : R) ^ (n + 1 + (n + 1)) = 1 := by
    rw [show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul]
    norm_num
  rw [heven, one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show n + 1 + j = (n + j) + 1 by omega, pow_succ]
  ring

/-- Ring-level alternating sum
`3 * ∑_{j=1}^n (-1)^{n + j} * J_j = (n + 2) * J_n - 2 * n * J_{n - 1}` over any commutative
ring `R` (using truncated `ℕ` subtraction `0 - 1 = 0` when `n = 0`). -/
theorem three_mul_sum_neg_one_pow_mul_jacobsthal (R : Type*) [CommRing R] (n : ℕ) :
    3 * (∑ j ∈ Finset.Icc 1 n, (-1 : R) ^ (n + j) * (jacobsthalSeq j : R)) =
      ((n : R) + 2) * (jacobsthalSeq n : R) - 2 * (n : R) * (jacobsthalSeq (n - 1) : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_neg_one_pow_mul_jacobsthal_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hlin :
        3 * ((jacobsthalSeq (n + 1) : R) -
          ∑ j ∈ Finset.Icc 1 n, (-1 : R) ^ (n + j) * (jacobsthalSeq j : R)) =
        3 * (jacobsthalSeq (n + 1) : R) -
          3 * ∑ j ∈ Finset.Icc 1 n, (-1 : R) ^ (n + j) * (jacobsthalSeq j : R) := by ring
    rw [hlin, ih]
    rcases n with _ | m
    · simp
      norm_num
    · simp only [Nat.add_sub_cancel]
      rw [jacobsthalSeq_add_two]
      push_cast
      ring

/-- Closed form for `∑_{j=1}^n (-1)^{n + j} * J_j` over any field `K` of characteristic zero. -/
theorem sum_neg_one_pow_mul_jacobsthal (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (-1 : K) ^ (n + j) * (jacobsthalSeq j : K) =
      (((n : K) + 2) * (jacobsthalSeq n : K) - 2 * (n : K) * (jacobsthalSeq (n - 1) : K)) / 3 := by
  have h := three_mul_sum_neg_one_pow_mul_jacobsthal K n
  rw [eq_div_iff (by norm_num : (3 : K) ≠ 0), mul_comm]
  exact h

/-! ### Fibonacci recurrence identities -/

/-- Four-neighbor bilinear identity for Fibonacci numbers over any commutative ring `R`:
for `a ≥ 2` and `b ≥ 2`,
`F_{a - 1} F_{b + 1} + F_{a + 1} F_{b - 1} + F_{a - 2} F_{b + 2} + F_{a + 2} F_{b - 2} =
  4 F_a F_b`. -/
theorem fib_four_neighbor_identity (R : Type*) [CommRing R] {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (Nat.fib (a - 1) : R) * (Nat.fib (b + 1) : R) +
      (Nat.fib (a + 1) : R) * (Nat.fib (b - 1) : R) +
      (Nat.fib (a - 2) : R) * (Nat.fib (b + 2) : R) +
      (Nat.fib (a + 2) : R) * (Nat.fib (b - 2) : R) =
      4 * (Nat.fib a : R) * (Nat.fib b : R) := by
  obtain ⟨u, rfl⟩ : ∃ u, a = u + 2 := ⟨a - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = v + 2 := ⟨b - 2, by omega⟩
  have h1 : u + 2 - 1 = u + 1 := by omega
  have h2 : u + 2 - 2 = u := by omega
  have h3 : v + 2 - 1 = v + 1 := by omega
  have h4 : v + 2 - 2 = v := by omega
  rw [h1, h2, h3, h4]
  have fu2 : Nat.fib (u + 2) = Nat.fib u + Nat.fib (u + 1) := Nat.fib_add_two
  have fu3 : Nat.fib (u + 3) = Nat.fib (u + 1) + Nat.fib (u + 2) := Nat.fib_add_two
  have fu4 : Nat.fib (u + 4) = Nat.fib (u + 2) + Nat.fib (u + 3) := Nat.fib_add_two
  have fv2 : Nat.fib (v + 2) = Nat.fib v + Nat.fib (v + 1) := Nat.fib_add_two
  have fv3 : Nat.fib (v + 3) = Nat.fib (v + 1) + Nat.fib (v + 2) := Nat.fib_add_two
  have fv4 : Nat.fib (v + 4) = Nat.fib (v + 2) + Nat.fib (v + 3) := Nat.fib_add_two
  rw [fu4, fu3, fu2, fv4, fv3, fv2]
  push_cast
  ring

/-- Three-step linear recurrence identity for Fibonacci numbers over any commutative ring `R`:
for `N ≥ 3`, `3 * F_{N - 1} - F_{N - 2} - 2 * F_{N - 3} = F_N`. -/
theorem fib_boundary_identity (R : Type*) [CommRing R] {N : ℕ} (hN : 3 ≤ N) :
    3 * (Nat.fib (N - 1) : R) - (Nat.fib (N - 2) : R) - 2 * (Nat.fib (N - 3) : R) =
      (Nat.fib N : R) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have h1 : k + 3 - 1 = k + 2 := by omega
  have h2 : k + 3 - 2 = k + 1 := by omega
  have h3 : k + 3 - 3 = k := by omega
  rw [h1, h2, h3]
  have fk2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have fk3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  rw [fk3, fk2]
  push_cast
  ring

end Nat

end
