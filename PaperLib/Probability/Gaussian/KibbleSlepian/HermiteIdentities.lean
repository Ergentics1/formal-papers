module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Analysis.SpecialFunctions.Mehler
import PaperLib.Probability.BrownianMotion.HermiteMartingale
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Univariate Hermite Identities, Umbral Calculus, and Carlitz Bilinear Kernel

Algebraic, umbral, complex, and bilinear series identities for `Polynomial.hermite`:
1. Monomial-to-Hermite inversion in `ℤ[X]`, arbitrary-ring `aeval`, and characteristic-zero
   fields.
2. Feldheim linearization for `hermite n * hermite m` in `ℤ[X]` and under `aeval`.
3. Hermite multiplication theorem (`He_n(σ X)`) and Taylor shift (`He_n(a + X)`).
4. Umbral addition via `ProbabilityTheory.scaledHermite` and reciprocal-root correlation identity.
5. Complex imaginary convolution
   $\sum_{s=0}^n \binom{n}{s}\mathrm{He}_s(z)\, i^{n-s}\mathrm{He}_{n-s}(iz) = \delta_{n,0}$.
6. Carlitz bilinear shift kernel `PaperLib.Real.carlitzHermiteQ` on $|\rho| < 1$, shifted Mehler
   series `PaperLib.Real.hasSum_hermite_bilinear_shift`, symmetry
   `PaperLib.Real.carlitzHermiteQ_comm`, rational representation
   `PaperLib.Real.carlitzHermiteQ_eq_sum_coeff`, and degree/sharpness witnesses.

All declarations are proved using only standard Lean axioms.

## Main definitions

* `PaperLib.Real.carlitzHermiteQ`: Carlitz bilinear Hermite shift kernel
  $Q_{m, k}(x, y; \rho)$ on $|\rho| < 1$.

## Main results

* `PaperLib.Polynomial.X_pow_eq_sum_hermite`, `PaperLib.Polynomial.pow_eq_sum_aeval_hermite`,
  `PaperLib.Polynomial.pow_eq_sum_aeval_hermite_div`,
  `PaperLib.Polynomial.pow_eq_sum_aeval_hermite_div_mul`,
  `PaperLib.Polynomial.hermite_mul_hermite`, `PaperLib.Polynomial.aeval_hermite_mul_hermite`,
  `PaperLib.Polynomial.hermite_comp_C_mul_X`, `PaperLib.Polynomial.aeval_mul_hermite`,
  `PaperLib.Polynomial.aeval_mul_hermite_div`, `PaperLib.Polynomial.hermite_comp_C_add_X`,
  `PaperLib.Polynomial.aeval_add_hermite`.
* `PaperLib.Real.umbral_hermite`, `PaperLib.Real.hermite_div_sqrt_one_sub_sq_eq_sum`,
  `PaperLib.Complex.sum_choose_hermite_mul_I_pow`.
* `PaperLib.Real.carlitzHermiteQ_def`, `PaperLib.Real.carlitzHermiteQ_apply`,
  `PaperLib.Real.carlitzHermiteQ_zero_right`,
  `PaperLib.Real.hasSum_hermite_bilinear_shift`, `PaperLib.Real.carlitzHermiteQ_comm`,
  `PaperLib.Real.carlitzHermiteQ_eq_sum_coeff`.
* `PaperLib.Polynomial.X_pow_four_eq_sum_hermite`,
  `PaperLib.Polynomial.hermite_two_mul_hermite_two`,
  `PaperLib.Real.carlitzHermiteQ_one_one`, `PaperLib.Real.carlitzHermiteQ_one_one_eval`,
  `PaperLib.Real.not_summable_hermite_bilinear_shift_of_one_le_abs`.

## References

* W. F. Kibble, *An extension of a theorem of Mehler's on Hermite polynomials*,
  Math. Proc. Cambridge Philos. Soc. 41 (1945), 12–15, DOI: 10.1017/S0305004100022313.
* D. Slepian, *On the Symmetrized Kronecker Power of a Matrix and Extensions of Mehler's Formula
  for Hermite Polynomials*, SIAM J. Math. Anal. 3 (1972), 606–616, DOI: 10.1137/0503060.
* V. I. Bogachev, *Measure Theory*, Springer (2007), DOI: 10.1007/978-3-540-34514-5.
-/

public section

noncomputable section

open scoped Nat

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Private combinatorial and Hermite-polynomial helpers -/

private lemma choose_mul_sub_eq (n k : ℕ) :
    (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k :=
  ((Nat.add_one_mul_choose_eq n k).trans (Nat.choose_succ_right_eq (n + 1) k)).symm

private lemma two_mul_factorial_eq (k : ℕ) : (2 * k)! = (2 * k - 1)‼ * (2 ^ k * k !) := by
  cases k with
  | zero => simp
  | succ r =>
    have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h1, Nat.factorial_eq_mul_doubleFactorial (2 * r + 1), ← h1,
      show 2 * (r + 1) - 1 = 2 * r + 1 by omega, Nat.doubleFactorial_two_mul (r + 1), mul_comm]

private lemma X_mul_hermite (m : ℕ) :
    X * hermite m = hermite (m + 1) + C (m : ℤ) * hermite (m - 1) := by
  cases m with
  | zero => simp
  | succ r => rw [hermite_add_two r, nsmul_eq_mul, ← C_eq_natCast]; push_cast; ring

private lemma aeval_hermite_succ_eq {R : Type*} [Ring R] (n : ℕ) (x : R) :
    aeval x (hermite (n + 1)) =
      x * aeval x (hermite n) - (n : R) * aeval x (hermite (n - 1)) := by
  cases n with | zero => simp | succ m =>
    rw [hermite_add_two m, map_sub, map_mul, aeval_X, map_nsmul, nsmul_eq_mul]; simp

private lemma aeval_zero_hermite {R : Type*} [Ring R] (k : ℕ) :
    aeval (0 : R) (hermite k) = if Even k then (-1 : R) ^ (k / 2) * ((k - 1)‼ : R) else 0 := by
  rw [← eval_map_algebraMap, ← coeff_zero_eq_eval_zero, coeff_map, algebraMap_int_eq, coeff_hermite]
  simp [Int.cast_ite]

private lemma double_sum_choose_doubleFactorial (j m : ℕ) (hm : m ≤ j) :
    (2 * j).choose (2 * m) * (2 * m - 1)‼ * (2 * (j - m) - 1)‼ = (2 * j - 1)‼ * j.choose m := by
  refine Nat.mul_right_cancel (by positivity : 0 < (2 ^ m * m !) * (2 ^ (j - m) * (j - m)!)) ?_
  calc (2 * j).choose (2 * m) * (2 * m - 1)‼ * (2 * (j - m) - 1)‼ *
        ((2 ^ m * m !) * (2 ^ (j - m) * (j - m)!))
    _ = (2 * j).choose (2 * m) * ((2 * m - 1)‼ * (2 ^ m * m !)) *
          ((2 * (j - m) - 1)‼ * (2 ^ (j - m) * (j - m)!)) := by ring
    _ = (2 * j).choose (2 * m) * (2 * m)! * (2 * j - 2 * m)! := by
          rw [← two_mul_factorial_eq m, ← two_mul_factorial_eq (j - m),
            show 2 * (j - m) = 2 * j - 2 * m by omega]
    _ = (2 * j - 1)‼ * (2 ^ (m + (j - m)) * (j.choose m * m ! * (j - m)!)) := by
          rw [Nat.choose_mul_factorial_mul_factorial (by omega), two_mul_factorial_eq j,
            show m + (j - m) = j by omega, Nat.choose_mul_factorial_mul_factorial hm]
    _ = (2 * j - 1)‼ * j.choose m * ((2 ^ m * m !) * (2 ^ (j - m) * (j - m)!)) := by
          rw [pow_add]; ring

private lemma hermite_eq_sum_range (n : ℕ) :
    hermite n = ∑ m ∈ Finset.range (n / 2 + 1),
      C ((-1 : ℤ) ^ m * (2 * m - 1)‼ * n.choose (2 * m)) * X ^ (n - 2 * m) := by
  ext k; rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  by_cases hkn : k ≤ n
  · rcases Nat.even_or_odd (n + k) with hev | hodd
    · have hmk : (n - k) / 2 ∈ Finset.range (n / 2 + 1) := by rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single ((n - k) / 2)
        (fun m hm hne ↦ by rw [Finset.mem_range] at hm; exact ite_eq_right fun hk ↦ hne (by omega))
        (fun h ↦ absurd hmk h)]
      obtain ⟨t, ht⟩ := (Nat.even_sub hkn).mpr (Nat.even_add.mp hev)
      rw [ite_eq_left (by omega), coeff_hermite_of_even_add hev,
        show 2 * ((n - k) / 2) = n - k by omega, ← Nat.choose_symm hkn]
    · rw [coeff_hermite_of_odd_add hodd, Finset.sum_eq_zero]
      exact fun m hm ↦ by
        rw [Finset.mem_range] at hm
        exact ite_eq_right fun hk ↦ Nat.not_even_iff_odd.mpr hodd ⟨n - m, by omega⟩
  · rw [coeff_hermite_of_lt (Nat.lt_of_not_ge hkn), Finset.sum_eq_zero]
    exact fun m _ ↦ ite_eq_right fun hk ↦ by omega

/-! ### 1. Monomial-to-Hermite expansion -/

section MonomialExpansion

/-- **Monomial-to-Hermite expansion in `ℤ[X]`**:
$X^n = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (2k - 1)!!\, \mathrm{He}_{n - 2k}(X)$. -/
theorem X_pow_eq_sum_hermite (n : ℕ) :
    X ^ n = ∑ k ∈ Finset.range (n / 2 + 1),
      C ((n.choose (2 * k) * (2 * k - 1)‼ : ℤ)) * hermite (n - 2 * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a : ℕ → ℕ → ℤ := fun m k ↦ (m.choose (2 * k) * (2 * k - 1)‼ : ℤ)
    have hstep : X ^ (n + 1) =
        (∑ k ∈ Finset.range (n / 2 + 1), C (a n k) * hermite (n + 1 - 2 * k)) +
          ∑ k ∈ Finset.range (n / 2 + 1),
            C (a n k * ((n - 2 * k : ℕ) : ℤ)) * hermite (n - 1 - 2 * k) := by
      rw [pow_succ', ih, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, mul_comm X (C (a n k)), mul_assoc, X_mul_hermite (n - 2 * k)]
      by_cases h2k : 2 * k ≤ n
      · rw [show n - 2 * k + 1 = n + 1 - 2 * k by omega,
          show n - 2 * k - 1 = n - 1 - 2 * k by omega, mul_add, ← mul_assoc, ← map_mul]
      · simp [a, Nat.choose_eq_zero_of_lt (lt_of_not_ge h2k)]
    have hsum1 : ∑ k ∈ Finset.range (n / 2 + 1), C (a n k) * hermite (n + 1 - 2 * k) =
        ∑ k ∈ Finset.range ((n + 1) / 2 + 1), C (a n k) * hermite (n + 1 - 2 * k) :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ by
        rw [Finset.mem_range] at hk hnot
        simp [a, Nat.choose_eq_zero_of_lt (show n < 2 * k by omega)]
    have hsum2 : ∑ k ∈ Finset.range (n / 2 + 1),
          C (a n k * ((n - 2 * k : ℕ) : ℤ)) * hermite (n - 1 - 2 * k) =
        ∑ k ∈ Finset.range ((n + 1) / 2),
          C (a n k * ((n - 2 * k : ℕ) : ℤ)) * hermite (n + 1 - 2 * (k + 1)) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : (n + 1) / 2 ≤ n / 2 + 1))]
      · exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show n - 1 - 2 * k = n + 1 - 2 * (k + 1) by omega]
      · intro k hk hnot; rw [Finset.mem_range] at hk hnot; simp [show n - 2 * k = 0 by omega]
    rw [hstep, hsum1, hsum2, Finset.sum_range_succ' _ ((n + 1) / 2),
      Finset.sum_range_succ' _ ((n + 1) / 2)]
    simp only [mul_zero, Nat.sub_zero]
    rw [show a n 0 = 1 by simp [a], show ((n + 1).choose 0 * (0 - 1)‼ : ℤ) = 1 by simp,
      add_right_comm, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; rw [← add_mul, ← map_add]; congr 2
    have hdf : (2 * k + 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
      simpa [Nat.mul_add] using Nat.doubleFactorial_add_one (2 * k)
    have hnat : n.choose (2 * k + 2) * (2 * k + 1)‼ +
        n.choose (2 * k) * (2 * k - 1)‼ * (n - 2 * k) =
        (n + 1).choose (2 * k + 2) * (2 * k + 1)‼ := by
      calc n.choose (2 * k + 2) * (2 * k + 1)‼ + n.choose (2 * k) * (2 * k - 1)‼ * (n - 2 * k)
        _ = n.choose (2 * k + 2) * (2 * k + 1)‼ +
              n.choose (2 * k + 1) * ((2 * k + 1) * (2 * k - 1)‼) := by
              rw [mul_right_comm _ _ (n - 2 * k), ← Nat.choose_succ_right_eq n (2 * k)]; ring
        _ = (n + 1).choose (2 * k + 2) * (2 * k + 1)‼ := by
              rw [← hdf, ← add_mul, add_comm, ← Nat.choose_succ_succ n (2 * k + 1)]
    have hcast := congrArg (Nat.cast (R := ℤ)) hnat; push_cast at hcast
    simpa only [a, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 - 1 = 2 * k + 1 by omega, Nat.cast_sub (by omega : 2 * k ≤ n)] using hcast

/-- **Monomial-to-Hermite expansion in any ring `R`**:
$x^n = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (2k - 1)!!\, \mathrm{He}_{n - 2k}(x)$. -/
theorem pow_eq_sum_aeval_hermite {R : Type*} [Ring R] (n : ℕ) (x : R) :
    x ^ n = ∑ k ∈ Finset.range (n / 2 + 1),
      (n.choose (2 * k) * (2 * k - 1)‼ : R) * aeval x (hermite (n - 2 * k)) := by
  have h := congrArg (aeval x) (X_pow_eq_sum_hermite n); rw [map_pow, aeval_X, map_sum] at h
  exact h.trans (Finset.sum_congr rfl fun k _ ↦ by
    rw [map_mul, aeval_C]; simp only [eq_intCast, Int.cast_mul, Int.cast_natCast])

/-- **Factorial monomial-to-Hermite expansion over a characteristic-zero field**:
$x^n = \sum_{k=0}^{\lfloor n/2 \rfloor}
\frac{n!}{2^k\, k!\, (n - 2k)!}\, \mathrm{He}_{n - 2k}(x)$. -/
theorem pow_eq_sum_aeval_hermite_div {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    x ^ n = ∑ k ∈ Finset.range (n / 2 + 1),
      (n ! : K) / (2 ^ k * (k ! : K) * ((n - 2 * k)! : K)) * aeval x (hermite (n - 2 * k)) := by
  rw [pow_eq_sum_aeval_hermite]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hden : (2 : K) ^ k * (k ! : K) * ((n - 2 * k)! : K) ≠ 0 := by simp [Nat.factorial_ne_zero]
  have hnat : n.choose (2 * k) * (2 * k - 1)‼ * (2 ^ k * k ! * (n - 2 * k)!) = n.factorial := by
    calc n.choose (2 * k) * (2 * k - 1)‼ * (2 ^ k * k ! * (n - 2 * k)!)
      _ = n.choose (2 * k) * ((2 * k - 1)‼ * (2 ^ k * k !)) * (n - 2 * k)! := by ring
      _ = n.choose (2 * k) * (2 * k)! * (n - 2 * k)! := by rw [two_mul_factorial_eq]
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [show (n.choose (2 * k) * (2 * k - 1)‼ : K) =
      (n ! : K) / (2 ^ k * (k ! : K) * ((n - 2 * k)! : K)) from
    (eq_div_iff hden).mpr (by exact_mod_cast hnat)]

/-- **Rescaled factorial monomial-to-Hermite expansion over a characteristic-zero field**:
for $a \ne 0$, $x^n = \sum_{k=0}^{\lfloor n/2 \rfloor}
\frac{n!\, a^{2k}}{2^k\, k!\, (n - 2k)!}\, a^{n - 2k}\, \mathrm{He}_{n - 2k}(x / a)$. -/
theorem pow_eq_sum_aeval_hermite_div_mul {K : Type*} [Field K] [CharZero K]
    (n : ℕ) {a : K} (ha : a ≠ 0) (x : K) :
    x ^ n = ∑ k ∈ Finset.range (n / 2 + 1), (n ! : K) * a ^ (2 * k) /
      (2 ^ k * (k ! : K) * ((n - 2 * k)! : K)) * a ^ (n - 2 * k) *
        aeval (x / a) (hermite (n - 2 * k)) := by
  rw [show x ^ n = a ^ n * (x / a) ^ n by rw [← mul_pow, mul_div_cancel₀ x ha],
    pow_eq_sum_aeval_hermite_div n (x / a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  rw [show a ^ n = a ^ (2 * k) * a ^ (n - 2 * k) from by rw [← pow_add]; congr 1; omega]; ring

end MonomialExpansion

/-! ### 2. Feldheim linearization -/

section Feldheim

private lemma feldheim_sum_pad (a b N : ℕ) (hN : min a b + 1 ≤ N) :
    ∑ j ∈ Finset.range (min a b + 1),
        C ((a.choose j * b.choose j * j ! : ℤ)) * hermite (a + b - 2 * j) =
      ∑ j ∈ Finset.range N,
        C ((a.choose j * b.choose j * j ! : ℤ)) * hermite (a + b - 2 * j) := by
  refine Finset.sum_subset (Finset.range_mono hN) fun j _ hmem ↦ ?_
  rw [Finset.mem_range, not_lt] at hmem
  rcases min_lt_iff.mp (by omega : min a b < j) with ha | hb
  · simp [Nat.choose_eq_zero_of_lt ha]
  · simp [Nat.choose_eq_zero_of_lt hb]

private lemma feldheim_coeff_step (n m r : ℕ) (hr : r < min (n + 2) m) :
    ((n + 1).choose (r + 1) * m.choose (r + 1) * (r + 1)! : ℤ) +
        (((n + 1).choose r * m.choose r * r ! : ℤ) * ((n + 1 + m - 2 * r : ℕ) : ℤ) -
          ((n + 1 : ℕ) : ℤ) * (n.choose r * m.choose r * r ! : ℤ)) =
      ((n + 2).choose (r + 1) * m.choose (r + 1) * (r + 1)! : ℤ) := by
  have hcn : ((n + 1 : ℕ) : ℤ) * (n.choose r : ℤ) =
      ((n + 1).choose r : ℤ) * ((n + 1 : ℤ) - (r : ℤ)) := by
    have h := congrArg (Nat.cast (R := ℤ)) (choose_mul_sub_eq n r).symm
    push_cast [Nat.cast_sub (by omega : r ≤ n + 1)] at h; exact h
  have hcm : (m.choose r : ℤ) * ((m : ℤ) - (r : ℤ)) = (m.choose (r + 1) : ℤ) * ((r : ℤ) + 1) := by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.choose_succ_right_eq m r).symm
    push_cast [Nat.cast_sub (by omega : r ≤ m)] at h; exact h
  have hp : ((n + 1).choose (r + 1) : ℤ) + ((n + 1).choose r : ℤ) =
      ((n + 2).choose (r + 1) : ℤ) := by
    exact_mod_cast (by rw [add_comm]; exact (Nat.choose_succ_succ (n + 1) r).symm)
  rw [Nat.cast_sub (by omega : 2 * r ≤ n + 1 + m), Nat.factorial_succ r]
  push_cast at hcn hcm hp ⊢
  rw [show ((n + 1).choose (r + 1) : ℤ) * (m.choose (r + 1) : ℤ) * (((r : ℤ) + 1) * (r ! : ℤ)) +
      (((n + 1).choose r : ℤ) * (m.choose r : ℤ) * (r ! : ℤ) *
          ((n : ℤ) + 1 + (m : ℤ) - 2 * (r : ℤ)) -
        ((n : ℤ) + 1) * ((n.choose r : ℤ) * (m.choose r : ℤ) * (r ! : ℤ))) =
      ((n + 1).choose (r + 1) : ℤ) * (m.choose (r + 1) : ℤ) * (((r : ℤ) + 1) * (r ! : ℤ)) +
        (((n + 1).choose r : ℤ) * ((n : ℤ) + 1 + (m : ℤ) - 2 * (r : ℤ)) -
          ((n : ℤ) + 1) * (n.choose r : ℤ)) * ((m.choose r : ℤ) * (r ! : ℤ)) by ring, hcn,
    show ((n + 1).choose (r + 1) : ℤ) * (m.choose (r + 1) : ℤ) * (((r : ℤ) + 1) * (r ! : ℤ)) +
        (((n + 1).choose r : ℤ) * ((n : ℤ) + 1 + (m : ℤ) - 2 * (r : ℤ)) -
          ((n + 1).choose r : ℤ) * ((n : ℤ) + 1 - (r : ℤ))) * ((m.choose r : ℤ) * (r ! : ℤ)) =
      ((n + 1).choose (r + 1) : ℤ) * (m.choose (r + 1) : ℤ) * (((r : ℤ) + 1) * (r ! : ℤ)) +
        ((n + 1).choose r : ℤ) * ((m.choose r : ℤ) * ((m : ℤ) - (r : ℤ))) * (r ! : ℤ) by ring,
    hcm, ← hp]; ring

private lemma feldheim_top_cancel (n m : ℕ) :
    ((n + 1).choose (min (n + 2) m) * m.choose (min (n + 2) m) * (min (n + 2) m)! : ℤ) *
        ((n + 1 + m - 2 * min (n + 2) m : ℕ) : ℤ) -
      ((n + 1 : ℕ) : ℤ) *
        (n.choose (min (n + 2) m) * m.choose (min (n + 2) m) * (min (n + 2) m)! : ℤ) = 0 := by
  by_cases hm : m ≤ n + 1
  · rw [min_eq_right (by omega), show n + 1 + m - 2 * m = n + 1 - m by omega]
    have hcast := congrArg (Nat.cast (R := ℤ)) (choose_mul_sub_eq n m)
    push_cast [Nat.cast_sub (by omega : m ≤ n + 1)] at hcast ⊢
    rw [show ((n + 1).choose m : ℤ) * (m.choose m : ℤ) * (m ! : ℤ) * ((n : ℤ) + 1 - (m : ℤ)) -
          ((n : ℤ) + 1) * ((n.choose m : ℤ) * (m.choose m : ℤ) * (m ! : ℤ)) =
        (((n + 1).choose m : ℤ) * ((n : ℤ) + 1 - (m : ℤ)) -
          ((n : ℤ) + 1) * (n.choose m : ℤ)) * ((m.choose m : ℤ) * (m ! : ℤ)) by ring, hcast]
    simp
  · rw [min_eq_left (by omega)]; simp [Nat.choose_eq_zero_of_lt (show n < n + 2 by omega)]

/-- **Feldheim linearization identity in `ℤ[X]`**:
$\mathrm{He}_n(X)\,\mathrm{He}_m(X) =
\sum_{j=0}^{\min(n, m)} \binom{n}{j}\binom{m}{j} j!\, \mathrm{He}_{n + m - 2j}(X)$. -/
theorem hermite_mul_hermite (n m : ℕ) :
    hermite n * hermite m =
      ∑ j ∈ Finset.range (min n m + 1),
        C ((n.choose j * m.choose j * j ! : ℤ)) * hermite (n + m - 2 * j) := by
  induction n using Nat.twoStepInduction generalizing m with
  | zero => simp
  | one =>
    rw [hermite_one, X_mul_hermite]
    rcases m with _ | k
    · simp
    · rw [show min 1 (k + 1) + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.factorial_zero,
        Nat.factorial_one, mul_one, show 1 + (k + 1) - 2 * 1 = k by omega, Nat.add_sub_cancel]
      push_cast; simp only [Nat.sub_zero, map_one, one_mul, mul_one]
      rw [show k + 1 + 1 = 1 + (k + 1) by omega, add_comm]
  | more n ih1 ih2 =>
    rw [hermite_add_two, sub_mul, mul_assoc, ih2 m, nsmul_eq_mul, ← C_eq_natCast, mul_assoc,
      ih1 m]
    let c : ℕ → ℕ → ℕ → ℤ := fun a b j ↦ (a.choose j * b.choose j * j ! : ℤ)
    let N : ℕ := min (n + 2) m + 1
    rw [feldheim_sum_pad (n + 1) m N (by omega), feldheim_sum_pad n m N (by omega),
      Finset.mul_sum, Finset.mul_sum]
    have hX : ∑ j ∈ Finset.range N, X * (C (c (n + 1) m j) * hermite (n + 1 + m - 2 * j)) =
        (∑ j ∈ Finset.range N, C (c (n + 1) m j) * hermite (n + 2 + m - 2 * j)) +
          ∑ j ∈ Finset.range N,
            C (c (n + 1) m j * ((n + 1 + m - 2 * j : ℕ) : ℤ)) * hermite (n + m - 2 * j) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_comm X (C (c (n + 1) m j)), mul_assoc, X_mul_hermite]
      by_cases hj : j ≤ min (n + 1) m
      · rw [show n + 1 + m - 2 * j + 1 = n + 2 + m - 2 * j by omega,
          show n + 1 + m - 2 * j - 1 = n + m - 2 * j by omega, mul_add, ← mul_assoc, ← map_mul]
      · rcases min_lt_iff.mp (lt_of_not_ge (show ¬ j ≤ min (n + 1) m from hj)) with ha | hb
        · simp [c, Nat.choose_eq_zero_of_lt ha]
        · simp [c, Nat.choose_eq_zero_of_lt hb]
    have hsub : ∑ r ∈ Finset.range N,
          (C (c (n + 1) m r * ((n + 1 + m - 2 * r : ℕ) : ℤ)) * hermite (n + m - 2 * r) -
            C ((n + 1 : ℕ) : ℤ) * (C (c n m r) * hermite (n + m - 2 * r))) =
        ∑ r ∈ Finset.range (min (n + 2) m),
          C (c (n + 1) m r * ((n + 1 + m - 2 * r : ℕ) : ℤ) -
            ((n + 1 : ℕ) : ℤ) * c n m r) * hermite (n + m - 2 * r) := by
      dsimp only [N]; rw [Finset.sum_range_succ, show C (c (n + 1) m (min (n + 2) m) *
          ((n + 1 + m - 2 * min (n + 2) m : ℕ) : ℤ)) * hermite (n + m - 2 * min (n + 2) m) -
          C ((n + 1 : ℕ) : ℤ) * (C (c n m (min (n + 2) m)) *
            hermite (n + m - 2 * min (n + 2) m)) = 0 from by
          rw [← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
          dsimp only [c]; rw [feldheim_top_cancel n m, map_zero, zero_mul], add_zero]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
    rw [hX, add_sub_assoc, ← Finset.sum_sub_distrib, hsub]
    dsimp only [N]
    rw [Finset.sum_range_succ' _ (min (n + 2) m), Finset.sum_range_succ' _ (min (n + 2) m)]
    simp only [mul_zero, Nat.sub_zero, show c (n + 1) m 0 = 1 by simp [c],
      Nat.choose_zero_right, Nat.factorial_zero, mul_one, Nat.cast_one]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    rw [show n + 2 + m - 2 * (r + 1) = n + m - 2 * r by omega, ← add_mul, ← map_add]
    congr 2; dsimp only [c]; exact feldheim_coeff_step n m r hr

/-- **Feldheim linearization identity under `aeval` in any ring `R`**:
$\mathrm{He}_n(x)\,\mathrm{He}_m(x) =
\sum_{j=0}^{\min(n, m)} \binom{n}{j}\binom{m}{j} j!\, \mathrm{He}_{n + m - 2j}(x)$. -/
theorem aeval_hermite_mul_hermite {R : Type*} [Ring R] (n m : ℕ) (x : R) :
    aeval x (hermite n) * aeval x (hermite m) =
      ∑ j ∈ Finset.range (min n m + 1),
        (n.choose j * m.choose j * j ! : R) * aeval x (hermite (n + m - 2 * j)) := by
  have h := congrArg (aeval x) (hermite_mul_hermite n m)
  rw [map_mul, map_sum] at h
  exact h.trans (Finset.sum_congr rfl fun j _ ↦ by
    rw [map_mul, aeval_C]; simp only [eq_intCast, Int.cast_mul, Int.cast_natCast])

end Feldheim

/-! ### 3. Hermite multiplication theorem and Taylor shift -/

section MultiplicationAndShift

/-- **Hermite multiplication theorem in `R[X]`**: over any commutative ring `R`,
$\mathrm{He}_n(\sigma X) = \sum_{j=0}^{\lfloor n/2 \rfloor}
\binom{n}{2j}(2j-1)!!\,\sigma^{n-2j}(\sigma^2 - 1)^j\,\mathrm{He}_{n-2j}(X)$. -/
theorem hermite_comp_C_mul_X {R : Type*} [CommRing R] (n : ℕ) (σ : R) :
    ((hermite n).map (Int.castRingHom R)).comp (C σ * X) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        C ((n.choose (2 * j) * (2 * j - 1)‼ : R) * σ ^ (n - 2 * j) * (σ ^ 2 - 1) ^ j) *
          (hermite (n - 2 * j)).map (Int.castRingHom R) := by
  let F : ℕ → ℕ → R[X] := fun m k ↦
    C ((-1 : R) ^ m * ((2 * m - 1)‼ : R) * (n.choose (2 * m) : R) *
        ((n - 2 * m).choose (2 * k) : R) * ((2 * k - 1)‼ : R) * σ ^ (n - 2 * m)) *
      (hermite (n - 2 * m - 2 * k)).map (Int.castRingHom R)
  have hexp : ((hermite n).map (Int.castRingHom R)).comp (C σ * X) =
      ∑ m ∈ Finset.range (n / 2 + 1), ∑ k ∈ Finset.range ((n - 2 * m) / 2 + 1), F m k := by
    conv_lhs => rw [hermite_eq_sum_range n]
    rw [Polynomial.map_sum, sum_comp]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X, mul_comp, C_comp,
      pow_comp, X_comp, mul_pow, ← C_pow]
    have hx := congrArg (Polynomial.map (Int.castRingHom R)) (X_pow_eq_sum_hermite (n - 2 * m))
    rw [Polynomial.map_pow, map_X, Polynomial.map_sum] at hx
    rw [hx, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [F, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, ← mul_assoc, ← C_mul]
    congr 2; ring
  have hreindex : (∑ m ∈ Finset.range (n / 2 + 1),
        ∑ k ∈ Finset.range ((n - 2 * m) / 2 + 1), F m k) =
      ∑ j ∈ Finset.range (n / 2 + 1), ∑ m ∈ Finset.range (j + 1), F m (j - m) := by
    rw [Finset.sum_sigma' (Finset.range (n / 2 + 1)) (fun m ↦ Finset.range ((n - 2 * m) / 2 + 1)) F,
      Finset.sum_sigma' (Finset.range (n / 2 + 1)) (fun j ↦ Finset.range (j + 1))
        (fun j m ↦ F m (j - m))]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
      (fun p hp ↦ by
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp ⊢; dsimp; omega)
      (fun p₁ _ p₂ _ heq ↦ by
        have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst heq
        have h2 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd heq
        exact Sigma.ext h2 (heq_of_eq (by omega)))
      (fun q hq ↦ by
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
        exact ⟨⟨q.2, q.1 - q.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
          Finset.mem_range.mpr (by dsimp; omega)⟩, Sigma.ext (by dsimp; omega) HEq.rfl⟩)
      (fun p _ ↦ by dsimp; rw [add_tsub_cancel_left])
  rw [hexp, hreindex]; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
  have hnorm : (∑ m ∈ Finset.range (j + 1), F m (j - m)) =
      (∑ m ∈ Finset.range (j + 1),
        C ((-1 : R) ^ m * ((2 * m - 1)‼ : R) * (n.choose (2 * m) : R) *
          ((n - 2 * m).choose (2 * (j - m)) : R) * ((2 * (j - m) - 1)‼ : R) * σ ^ (n - 2 * m))) *
        (hermite (n - 2 * j)).map (Int.castRingHom R) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm; dsimp only [F]
    rw [show n - 2 * m - 2 * (j - m) = n - 2 * j by omega]
  rw [hnorm, ← map_sum]; congr 1
  have hterm : ∀ m ∈ Finset.range (j + 1),
      (-1 : R) ^ m * ((2 * m - 1)‼ : R) * (n.choose (2 * m) : R) *
          ((n - 2 * m).choose (2 * (j - m)) : R) * ((2 * (j - m) - 1)‼ : R) * σ ^ (n - 2 * m) =
        ((n.choose (2 * j) * (2 * j - 1)‼ : R) * σ ^ (n - 2 * j)) *
          ((j.choose m : R) * (-1 : R) ^ m * (σ ^ 2) ^ (j - m)) := by
    intro m hm; rw [Finset.mem_range] at hm
    have hch1 : n.choose (2 * m) * (n - 2 * m).choose (2 * (j - m)) =
        n.choose (2 * j) * (2 * j).choose (2 * m) := by
      have hc := Nat.choose_mul (n := n) (k := 2 * j) (s := 2 * m) (by omega)
      rw [show 2 * j - 2 * m = 2 * (j - m) by omega] at hc; exact hc.symm
    have hnat_id : n.choose (2 * m) * (n - 2 * m).choose (2 * (j - m)) *
        ((2 * m - 1)‼ * (2 * (j - m) - 1)‼) = n.choose (2 * j) * (2 * j - 1)‼ * j.choose m := by
      rw [hch1, show n.choose (2 * j) * (2 * j).choose (2 * m) *
          ((2 * m - 1)‼ * (2 * (j - m) - 1)‼) = n.choose (2 * j) *
          ((2 * j).choose (2 * m) * (2 * m - 1)‼ * (2 * (j - m) - 1)‼) by ring,
        double_sum_choose_doubleFactorial j m (by omega)]; ring
    have hcast := congrArg (Nat.cast (R := R)) hnat_id; push_cast at hcast
    rw [show σ ^ (n - 2 * m) = σ ^ (n - 2 * j) * (σ ^ 2) ^ (j - m) by
      rw [← pow_mul, ← pow_add]; congr 1; omega]
    rw [show (-1 : R) ^ m * ((2 * m - 1)‼ : R) * (n.choose (2 * m) : R) *
        ((n - 2 * m).choose (2 * (j - m)) : R) * ((2 * (j - m) - 1)‼ : R) *
        (σ ^ (n - 2 * j) * (σ ^ 2) ^ (j - m)) =
      (((n.choose (2 * m) : R) * ((n - 2 * m).choose (2 * (j - m)) : R)) *
        (((2 * m - 1)‼ : R) * ((2 * (j - m) - 1)‼ : R))) *
        ((-1 : R) ^ m * σ ^ (n - 2 * j) * (σ ^ 2) ^ (j - m)) by ring, hcast]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    show ∑ m ∈ Finset.range (j + 1), (j.choose m : R) * (-1 : R) ^ m * (σ ^ 2) ^ (j - m) =
        (σ ^ 2 - 1) ^ j by
      rw [sub_eq_add_neg, add_comm (σ ^ 2) (-1), add_pow]
      exact Finset.sum_congr rfl fun m _ ↦ by ring]

/-- **Hermite multiplication theorem under `aeval` over any commutative ring `R`**:
$\mathrm{He}_n(\sigma x) = \sum_{j=0}^{\lfloor n/2 \rfloor}
\binom{n}{2j}(2j-1)!!\,\sigma^{n-2j}(\sigma^2 - 1)^j\,\mathrm{He}_{n-2j}(x)$. -/
theorem aeval_mul_hermite {R : Type*} [CommRing R] (n : ℕ) (σ x : R) :
    aeval (σ * x) (hermite n) = ∑ j ∈ Finset.range (n / 2 + 1),
      (n.choose (2 * j) * (2 * j - 1)‼ : R) * σ ^ (n - 2 * j) * (σ ^ 2 - 1) ^ j *
        aeval x (hermite (n - 2 * j)) := by
  have h := congrArg (eval x) (hermite_comp_C_mul_X n σ)
  rw [eval_comp, eval_mul, eval_C, eval_X, ← algebraMap_int_eq, eval_map_algebraMap,
    eval_finsetSum] at h
  exact h.trans (Finset.sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C, eval_map_algebraMap])

/-- **Factorial Hermite multiplication theorem over a characteristic-zero field**:
$\mathrm{He}_n(\sigma x) = \sum_{j=0}^{\lfloor n/2 \rfloor}
\binom{n}{2j}\frac{(2j)!}{2^j\, j!}\,\sigma^{n-2j}(\sigma^2 - 1)^j\,\mathrm{He}_{n-2j}(x)$. -/
theorem aeval_mul_hermite_div {K : Type*} [Field K] [CharZero K] (n : ℕ) (σ x : K) :
    aeval (σ * x) (hermite n) = ∑ j ∈ Finset.range (n / 2 + 1),
      (n.choose (2 * j) : K) * ((2 * j)! : K) / (2 ^ j * (j ! : K)) *
        σ ^ (n - 2 * j) * (σ ^ 2 - 1) ^ j * aeval x (hermite (n - 2 * j)) := by
  rw [aeval_mul_hermite]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hden : (2 : K) ^ j * (j ! : K) ≠ 0 := by simp [Nat.factorial_ne_zero]
  rw [show ((2 * j - 1)‼ : K) = ((2 * j)! : K) / (2 ^ j * (j ! : K)) from
    (eq_div_iff hden).mpr (by exact_mod_cast (two_mul_factorial_eq j).symm)]; ring

/-- **Taylor shift identity for Hermite polynomials in `R[X]`**:
$\mathrm{He}_n(a + X) = \sum_{j=0}^n \binom{n}{j} a^j\, \mathrm{He}_{n - j}(X)$. -/
theorem hermite_comp_C_add_X {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    ((hermite n).map (Int.castRingHom R)).comp (C a + X) =
      ∑ j ∈ Finset.range (n + 1),
        C ((n.choose j : R) * a ^ j) * (hermite (n - j)).map (Int.castRingHom R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : (hermite (n + 1)).map (Int.castRingHom R) =
        X * (hermite n).map (Int.castRingHom R) -
          derivative ((hermite n).map (Int.castRingHom R)) := by
      have h := congrArg (Polynomial.map (Int.castRingHom R)) (hermite_succ n)
      rwa [Polynomial.map_sub, Polynomial.map_mul, map_X, ← derivative_map] at h
    have hderiv_comp : derivative (((hermite n).map (Int.castRingHom R)).comp (C a + X)) =
        (derivative ((hermite n).map (Int.castRingHom R))).comp (C a + X) := by
      rw [derivative_comp, derivative_add, derivative_C, zero_add, derivative_X, one_mul]
    rw [hrec, sub_comp, mul_comp, X_comp, ← hderiv_comp, ih, Finset.mul_sum, derivative_sum,
      ← Finset.sum_sub_distrib]
    have hsplit : ∑ j ∈ Finset.range (n + 1),
          ((C a + X) * (C ((n.choose j : R) * a ^ j) *
              (hermite (n - j)).map (Int.castRingHom R)) -
            derivative (C ((n.choose j : R) * a ^ j) *
              (hermite (n - j)).map (Int.castRingHom R))) =
        (∑ j ∈ Finset.range (n + 1),
            C ((n.choose j : R) * a ^ (j + 1)) * (hermite (n - j)).map (Int.castRingHom R)) +
          ∑ j ∈ Finset.range (n + 1),
            C ((n.choose j : R) * a ^ j) * (hermite (n + 1 - j)).map (Int.castRingHom R) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; rw [derivative_C_mul]
      have hsucc : X * (hermite (n - j)).map (Int.castRingHom R) -
          derivative ((hermite (n - j)).map (Int.castRingHom R)) =
          (hermite (n + 1 - j)).map (Int.castRingHom R) := by
        have h := congrArg (Polynomial.map (Int.castRingHom R)) (hermite_succ (n - j))
        rw [Polynomial.map_sub, Polynomial.map_mul, map_X, ← derivative_map,
          show n - j + 1 = n + 1 - j by omega] at h; exact h.symm
      rw [show (C a + X) * (C ((n.choose j : R) * a ^ j) *
            (hermite (n - j)).map (Int.castRingHom R)) -
          C ((n.choose j : R) * a ^ j) * derivative ((hermite (n - j)).map (Int.castRingHom R)) =
        C ((n.choose j : R) * a ^ j) * C a * (hermite (n - j)).map (Int.castRingHom R) +
          C ((n.choose j : R) * a ^ j) * (X * (hermite (n - j)).map (Int.castRingHom R) -
            derivative ((hermite (n - j)).map (Int.castRingHom R))) by ring, hsucc, ← C_mul,
        pow_succ']; ring_nf
    have hpad : ∑ j ∈ Finset.range (n + 1),
          C ((n.choose j : R) * a ^ j) * (hermite (n + 1 - j)).map (Int.castRingHom R) =
        ∑ j ∈ Finset.range (n + 2),
          C ((n.choose j : R) * a ^ j) * (hermite (n + 1 - j)).map (Int.castRingHom R) := by
      rw [Finset.sum_range_succ _ (n + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.cast_zero, zero_mul, map_zero, zero_mul, add_zero]
    rw [hsplit, hpad, Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch : (n.choose k : R) + (n.choose (k + 1) : R) = ((n + 1).choose (k + 1) : R) := by
      have h := congrArg (Nat.cast (R := R)) (Nat.choose_succ_succ n k).symm
      push_cast at h; exact h
    rw [show n + 1 - (k + 1) = n - k by omega, ← add_mul, ← map_add, ← add_mul, hch]

/-- **Taylor shift identity for Hermite polynomials under `aeval` over any commutative ring `R`**:
$\mathrm{He}_n(x + y) = \sum_{j=0}^n \binom{n}{j} x^j\, \mathrm{He}_{n - j}(y)$. -/
theorem aeval_add_hermite {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    aeval (x + y) (hermite n) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * x ^ j * aeval y (hermite (n - j)) := by
  have h := congrArg (eval y) (hermite_comp_C_add_X n x)
  rw [eval_comp, eval_add, eval_C, eval_X, ← algebraMap_int_eq, eval_map_algebraMap,
    eval_finsetSum] at h
  exact h.trans (Finset.sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C, eval_map_algebraMap])

end MultiplicationAndShift

end PaperLib.Polynomial

namespace PaperLib.Real

open _root_.Polynomial PaperLib.Polynomial

/-! ### 4. Umbral identity and reciprocal-root correlation identity -/

section UmbralAndReciprocalRoot

/-- **Real umbral addition identity for probabilists' Hermite polynomials**:
$(a^2 + b^2)^{n/2}\,\mathrm{He}_n\!\left(\frac{a y + b z}{\sqrt{a^2 + b^2}}\right) =
\sum_{k=0}^n \binom{n}{k}\,a^k\,\mathrm{He}_k(y)\,b^{n-k}\,\mathrm{He}_{n-k}(z)$. -/
theorem umbral_hermite (n : ℕ) (a b y z : ℝ) :
    (a ^ 2 + b ^ 2) ^ ((n : ℝ) / 2) *
        aeval ((a * y + b * z) / Real.sqrt (a ^ 2 + b ^ 2)) (hermite n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * a ^ k * aeval y (hermite k) *
          b ^ (n - k) * aeval z (hermite (n - k)) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    cases n with
    | zero => simp
    | succ m =>
      rw [show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 0 by norm_num, Real.zero_rpow (by positivity), zero_mul]
      symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; rcases eq_or_ne k 0 with rfl | hk0 <;> simp [*]
  · have hpos : 0 < a ^ 2 + b ^ 2 := by rcases not_and_or.mp hab with ha | hb <;> positivity
    have hadd := ProbabilityTheory.scaledHermite_add n (a ^ 2) (b ^ 2) (a * y) (b * z)
    rw [ProbabilityTheory.scaledHermite_of_pos n hpos (a * y + b * z)] at hadd
    refine hadd.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hL : ProbabilityTheory.scaledHermite k (a ^ 2) (a * y) = a ^ k * aeval y (hermite k) := by
      simpa using ProbabilityTheory.scaledHermite_scale k a 1 y
    have hR : ProbabilityTheory.scaledHermite (n - k) (b ^ 2) (b * z) =
        b ^ (n - k) * aeval z (hermite (n - k)) := by
      simpa using ProbabilityTheory.scaledHermite_scale (n - k) b 1 z
    rw [hL, hR]; ring

/-- **Reciprocal-root correlation identity**: for $|\rho| < 1$,
$\frac{\mathrm{He}_n((x - \rho y)/\sqrt{1 - \rho^2})}{(1 - \rho^2)^{n/2}} =
\sum_{s=0}^n \binom{n}{s} (-\rho)^s\,\mathrm{He}_{n-s}(x)\,
\frac{\mathrm{He}_s((y - \rho x)/\sqrt{1 - \rho^2})}{(1 - \rho^2)^{s/2}}$. -/
theorem hermite_div_sqrt_one_sub_sq_eq_sum {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) (n : ℕ) :
    aeval ((x - ρ * y) / Real.sqrt (1 - ρ ^ 2)) (hermite n) / (1 - ρ ^ 2) ^ ((n : ℝ) / 2) =
      ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * (-ρ) ^ s * aeval x (hermite (n - s)) *
        (aeval ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) (hermite s) /
          (1 - ρ ^ 2) ^ ((s : ℝ) / 2)) := by
  have hd : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero
    linarith
  set r : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hd
  have hr_sq : r ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hd.le
  have hu := umbral_hermite n (-ρ / r) 1 ((y - ρ * x) / r) x
  have hsum_sq : (-ρ / r) ^ 2 + (1 : ℝ) ^ 2 = (1 - ρ ^ 2)⁻¹ := by
    rw [div_pow, hr_sq, one_pow]; field_simp [hd.ne']; ring
  have harg : ((-ρ / r) * ((y - ρ * x) / r) + 1 * x) /
      Real.sqrt ((-ρ / r) ^ 2 + (1 : ℝ) ^ 2) = (x - ρ * y) / r := by
    rw [hsum_sq, Real.sqrt_inv, div_inv_eq_mul]; field_simp [hr_pos.ne', hd.ne']; rw [hr_sq]; ring
  rw [harg, hsum_sq, Real.inv_rpow hd.le, inv_mul_eq_div] at hu
  refine hu.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
  have hrpow : r ^ s = (1 - ρ ^ 2) ^ ((s : ℝ) / 2) := by
    dsimp only [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    congr 1; ring
  rw [div_pow, hrpow, one_pow, mul_one]; ring

end UmbralAndReciprocalRoot

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Polynomial PaperLib.Polynomial

/-! ### 5. Complex imaginary Hermite convolution -/

section ImaginaryConvolution

/-- **Complex imaginary Hermite convolution identity**:
$\sum_{s=0}^n \binom{n}{s}\,\mathrm{He}_s(z)\, i^{n-s}\, \mathrm{He}_{n-s}(i z) = \delta_{n, 0}$
for all $n : \mathbb{N}$ and $z : \mathbb{C}$. -/
theorem sum_choose_hermite_mul_I_pow (n : ℕ) (z : ℂ) :
    ∑ s ∈ Finset.range (n + 1),
        (n.choose s : ℂ) * aeval z (hermite s) * Complex.I ^ (n - s) *
          aeval (Complex.I * z) (hermite (n - s)) =
      if n = 0 then 1 else 0 := by
  let P : ℂ[X] := ∑ s ∈ Finset.range (n + 1),
    C ((n.choose s : ℂ) * Complex.I ^ (n - s)) * (hermite s).map (Int.castRingHom ℂ) *
      ((hermite (n - s)).map (Int.castRingHom ℂ)).comp (C Complex.I * X)
  have hP_eval : ∀ w : ℂ, P.eval w = ∑ s ∈ Finset.range (n + 1),
      (n.choose s : ℂ) * aeval w (hermite s) * Complex.I ^ (n - s) *
        aeval (Complex.I * w) (hermite (n - s)) := fun w ↦ by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_X, ← algebraMap_int_eq,
      eval_map_algebraMap]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hP_deriv : derivative P = 0 := by
    cases n with
    | zero => simp [P]
    | succ m =>
      have hterm : derivative P =
          (∑ s ∈ Finset.range (m + 2),
              C (((m + 1).choose s : ℂ) * (s : ℂ) * Complex.I ^ (m + 1 - s)) *
                (hermite (s - 1)).map (Int.castRingHom ℂ) *
                ((hermite (m + 1 - s)).map (Int.castRingHom ℂ)).comp (C Complex.I * X)) +
            ∑ s ∈ Finset.range (m + 2),
              C (((m + 1).choose s : ℂ) * ((m + 1 - s : ℕ) : ℂ) *
                  Complex.I ^ (m + 1 - s) * Complex.I) *
                (hermite s).map (Int.castRingHom ℂ) *
                ((hermite (m - s)).map (Int.castRingHom ℂ)).comp (C Complex.I * X) := by
        simp only [P]; rw [derivative_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_range] at hs
        rw [mul_assoc, derivative_C_mul, derivative_mul, derivative_map, derivative_hermite,
          derivative_comp, derivative_map, derivative_hermite, derivative_C_mul, derivative_X,
          mul_one, nsmul_eq_mul, nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_mul,
          Polynomial.map_natCast, Polynomial.map_natCast, mul_comp, natCast_comp,
          ← C_eq_natCast, mul_add, show m + 1 - s - 1 = m - s by omega]
        simp only [← C_eq_natCast, map_mul]; congr 1 <;> ring
      rw [hterm, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ (m + 1)]
      simp only [Nat.cast_zero, mul_zero, zero_mul, map_zero, add_zero, Nat.sub_self]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hc1 : (((m + 1).choose (s + 1) : ℂ) * ((s + 1 : ℕ) : ℂ)) =
          ((m + 1 : ℕ) : ℂ) * (m.choose s : ℂ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m s).symm
      have hc2 : (((m + 1).choose s : ℂ) * ((m + 1 - s : ℕ) : ℂ)) =
          ((m + 1 : ℕ) : ℂ) * (m.choose s : ℂ) := by
        exact_mod_cast choose_mul_sub_eq m s
      have hpowI : Complex.I ^ (m + 1 - s) * Complex.I = -Complex.I ^ (m - s) := by
        rw [show m + 1 - s = (m - s) + 1 by omega, pow_succ, mul_assoc, Complex.I_mul_I]; ring
      rw [show m + 1 - (s + 1) = m - s by omega, Nat.add_sub_cancel, hc1, hc2,
        mul_assoc _ (Complex.I ^ (m + 1 - s)), hpowI, ← add_mul, ← add_mul, ← map_add,
        show ((m + 1 : ℕ) : ℂ) * (m.choose s : ℂ) * Complex.I ^ (m - s) +
          ((m + 1 : ℕ) : ℂ) * (m.choose s : ℂ) * (-Complex.I ^ (m - s)) = 0 by ring,
        map_zero, zero_mul, zero_mul]
  have hP_const : P = C (P.eval 0) := by
    have hC := eq_C_of_derivative_eq_zero hP_deriv; rwa [coeff_zero_eq_eval_zero] at hC
  rw [← hP_eval z, show P.eval z = P.eval 0 from by conv_lhs => rw [hP_const, eval_C], hP_eval 0]
  simp only [mul_zero]
  cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hr_pos : 0 < r := by omega
      rw [hr, ← two_mul r]
      have heven_sum : ∑ s ∈ Finset.range (2 * r + 1),
            ((2 * r).choose s : ℂ) * aeval (0 : ℂ) (hermite s) * Complex.I ^ (2 * r - s) *
              aeval (0 : ℂ) (hermite (2 * r - s)) =
          ∑ k ∈ Finset.range (r + 1),
            ((2 * r - 1)‼ : ℂ) * ((-1 : ℂ) ^ k * (1 : ℂ) ^ (r - k) * (r.choose k : ℂ)) := by
        rw [← Finset.sum_filter_of_ne (p := fun s ↦ Even s)]
        · symm; refine Finset.sum_bij (fun k _ ↦ 2 * k)
            (fun k hk ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega), even_two_mul k⟩)
            (fun _ _ _ _ _ ↦ by omega)
            (fun s hs ↦ by
              rcases Finset.mem_filter.mp hs with ⟨hs_lt, ⟨t, rfl⟩⟩
              rw [Finset.mem_range] at hs_lt; exact ⟨t, Finset.mem_range.mpr (by omega), by ring⟩)
            (fun k hk ↦ by
              rw [Finset.mem_range] at hk
              have hnat := congrArg (Nat.cast (R := ℂ))
                (double_sum_choose_doubleFactorial r k (by omega))
              push_cast at hnat
              rw [show 2 * r - 2 * k = 2 * (r - k) by omega, aeval_zero_hermite,
                aeval_zero_hermite, ite_eq_left (even_two_mul k),
                ite_eq_left (even_two_mul (r - k)), Nat.mul_div_cancel_left _ two_pos,
                Nat.mul_div_cancel_left _ two_pos, pow_mul, Complex.I_sq, one_pow, mul_one]
              rw [show ((2 * r).choose (2 * k) : ℂ) * ((-1 : ℂ) ^ k * ((2 * k - 1)‼ : ℂ)) *
                    (-1 : ℂ) ^ (r - k) * ((-1 : ℂ) ^ (r - k) * ((2 * (r - k) - 1)‼ : ℂ)) =
                  (((2 * r).choose (2 * k) : ℂ) * ((2 * k - 1)‼ : ℂ) * ((2 * (r - k) - 1)‼ : ℂ)) *
                    ((-1 : ℂ) ^ k * (((-1 : ℂ) * (-1 : ℂ)) ^ (r - k))) by rw [mul_pow]; ring,
                hnat]
              ring)
        · intro s _ hne; by_contra hnot
          exact hne (by
            rw [aeval_zero_hermite s, ite_eq_right (Nat.not_even_iff_odd.mpr
              (Nat.not_even_iff_odd.mp hnot))]; ring)
      rw [heven_sum, ← Finset.mul_sum, ← add_pow, neg_add_cancel, zero_pow hr_pos.ne', mul_zero]
    · refine Finset.sum_eq_zero fun s hs ↦ ?_; rw [Finset.mem_range] at hs
      rcases Nat.even_or_odd s with ⟨a, rfl⟩ | hos
      · have hos' : Odd (m + 1 - (a + a)) := ⟨r - a, by omega⟩
        rw [aeval_zero_hermite (m + 1 - (a + a)),
          ite_eq_right (Nat.not_even_iff_odd.mpr hos'), mul_zero]
      · rw [aeval_zero_hermite s, ite_eq_right (Nat.not_even_iff_odd.mpr hos)]; ring

end ImaginaryConvolution

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Polynomial PaperLib.Polynomial

/-! ### 6. Carlitz bilinear Hermite shift kernel and series -/

section CarlitzKernel

/-- The **Carlitz bilinear Hermite shift kernel** $Q_{m, k}(x, y; \rho)$ on $|\rho| < 1$, defined by
$Q_{m,k}(x, y; \rho) = \sum_{s=0}^k \binom{k}{s} (-\rho)^s\, \mathrm{He}_{k-s}(y)\,
\frac{\mathrm{He}_{m+s}((x - \rho y)/\sqrt{1 - \rho^2})}{(1 - \rho^2)^{(m+s)/2}}$.
On $|\rho| < 1$, all square roots cancel (`PaperLib.Real.carlitzHermiteQ_eq_sum_coeff`), so it
coincides with a rational function of $(x, y, \rho)$ regular for all $\rho \ne \pm 1$. -/
def carlitzHermiteQ (m k : ℕ) (x y ρ : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (k + 1),
    (k.choose s : ℝ) * (-ρ) ^ s * aeval y (hermite (k - s)) *
      (aeval ((x - ρ * y) / Real.sqrt (1 - ρ ^ 2)) (hermite (m + s)) /
        (1 - ρ ^ 2) ^ (((m + s : ℕ) : ℝ) / 2))

/-- Definitional unfolding of `PaperLib.Real.carlitzHermiteQ`. -/
theorem carlitzHermiteQ_def (m k : ℕ) (x y ρ : ℝ) :
    carlitzHermiteQ m k x y ρ =
      ∑ s ∈ Finset.range (k + 1),
        (k.choose s : ℝ) * (-ρ) ^ s * aeval y (hermite (k - s)) *
          (aeval ((x - ρ * y) / Real.sqrt (1 - ρ ^ 2)) (hermite (m + s)) /
            (1 - ρ ^ 2) ^ (((m + s : ℕ) : ℝ) / 2)) := by
  rw [carlitzHermiteQ]

/-- Evaluation formula for `PaperLib.Real.carlitzHermiteQ`. -/
theorem carlitzHermiteQ_apply (m k : ℕ) (x y ρ : ℝ) :
    carlitzHermiteQ m k x y ρ =
      ∑ s ∈ Finset.range (k + 1),
        (k.choose s : ℝ) * (-ρ) ^ s * aeval y (hermite (k - s)) *
          (aeval ((x - ρ * y) / Real.sqrt (1 - ρ ^ 2)) (hermite (m + s)) /
            (1 - ρ ^ 2) ^ (((m + s : ℕ) : ℝ) / 2)) := by
  rw [carlitzHermiteQ_def]

/-- Right degree-`0` specialization of `PaperLib.Real.carlitzHermiteQ`:
$Q_{m, 0}(x, y; \rho) =
\mathrm{He}_m((x - \rho y)/\sqrt{1 - \rho^2}) / (1 - \rho^2)^{m/2}$. -/
theorem carlitzHermiteQ_zero_right (m : ℕ) (x y ρ : ℝ) :
    carlitzHermiteQ m 0 x y ρ =
      aeval ((x - ρ * y) / Real.sqrt (1 - ρ ^ 2)) (hermite m) /
        (1 - ρ ^ 2) ^ ((m : ℝ) / 2) := by
  rw [carlitzHermiteQ_apply]
  simp

private lemma factorial_add_le_pow (j m : ℕ) : (j + m)! ≤ (j + m) ^ m * j ! := by
  induction m with
  | zero => simp
  | succ r ihr =>
    rw [← add_assoc, Nat.factorial_succ, pow_succ]
    have h1 : (j + r)! ≤ (j + r + 1) ^ r * j ! :=
      ihr.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r))
    calc
      (j + r + 1) * (j + r)! ≤ (j + r + 1) * ((j + r + 1) ^ r * j !) := Nat.mul_le_mul_left _ h1
      _ = (j + r + 1) ^ r * (j + r + 1) * j ! := by ring

private lemma eventually_aeval_hermite_sq_le {w : ℝ} (hw : |w| < 1) (hw0 : 0 < w)
    (x : ℝ) (m : ℕ) :
    ∀ᶠ j in Filter.atTop, aeval x (hermite (j + m)) ^ 2 ≤ ((j + m)! : ℝ) / w ^ (j + m) := by
  have hs := (Real.hasSum_hermite_bilinear hw x x).summable.tendsto_atTop_zero
  have h1 : ∀ᶠ n in Filter.atTop,
      ‖w ^ n / (n ! : ℝ) * aeval x (hermite n) * aeval x (hermite n)‖ ≤ 1 :=
    (hs.eventually (Metric.ball_mem_nhds 0 one_pos)).mono fun n hn ↦ (mem_ball_zero_iff.mp hn).le
  have hm : Filter.Tendsto (fun j : ℕ ↦ j + m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ le_trans ha (Nat.le_add_right a m)⟩
  refine (hm.eventually h1).mono fun j hj ↦ ?_
  have h0 : w ^ (j + m) / ((j + m)! : ℝ) * aeval x (hermite (j + m)) ^ 2 ≤ 1 := by
    rw [sq, ← mul_assoc]; exact le_trans (le_abs_self _) (Real.norm_eq_abs _ ▸ hj)
  have hfac : (0 : ℝ) < ((j + m)! : ℝ) := Nat.cast_pos.mpr (j + m).factorial_pos
  rw [le_div_iff₀ (pow_pos hw0 _)]
  nlinarith [div_mul_cancel₀ (w ^ (j + m)) hfac.ne', mul_le_mul_of_nonneg_right h0 hfac.le]

private lemma summable_hermite_bilinear_shift (m k : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    Summable fun j : ℕ ↦
      ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + m)) * aeval y (hermite (j + k)) := by
  obtain ⟨w, hw_pos, hw_lt, hw_abs, hrw⟩ :
      ∃ w : ℝ, 0 < w ∧ w < 1 ∧ |w| < 1 ∧ |ρ| < w :=
    ⟨(|ρ| + 1) / 2, by positivity, by linarith,
      abs_lt.mpr ⟨by linarith [abs_nonneg ρ], by linarith⟩, by linarith⟩
  have hr_norm : ‖|ρ| / w‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg ρ) hw_pos.le), div_lt_one hw_pos]; exact hrw
  have hgeom :
      Summable fun j : ℕ ↦ w⁻¹ ^ (m + k) * ((j + (m + k) : ℝ) ^ (m + k) * (|ρ| / w) ^ j) := by
    have hsum_pow : Summable fun j : ℕ ↦ ∑ i ∈ Finset.range (m + k + 1),
        ((m + k).choose i : ℝ) * ((m + k : ℕ) : ℝ) ^ (m + k - i) *
          ((j : ℝ) ^ i * (|ρ| / w) ^ j) :=
      summable_sum fun i _ ↦ (summable_pow_mul_geometric_of_norm_lt_one i hr_norm).mul_left _
    refine (hsum_pow.mul_left (w⁻¹ ^ (m + k))).congr fun j ↦ ?_
    congr 1; rw [add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  refine Summable.of_norm_bounded_eventually hgeom ?_; rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_aeval_hermite_sq_le hw_abs hw_pos x m,
    eventually_aeval_hermite_sq_le hw_abs hw_pos y k] with j hbx hby
  have hj_pos : (0 : ℝ) < (j ! : ℝ) := Nat.cast_pos.mpr j.factorial_pos
  have hdesc_m : ((j + m)! : ℝ) / (j ! : ℝ) ≤ (j + m : ℝ) ^ m := by
    rw [div_le_iff₀ hj_pos]; exact_mod_cast factorial_add_le_pow j m
  have hdesc_k : ((j + k)! : ℝ) / (j ! : ℝ) ≤ (j + k : ℝ) ^ k := by
    rw [div_le_iff₀ hj_pos]; exact_mod_cast factorial_add_le_pow j k
  have hpow_eq : (ρ ^ j) ^ 2 = |ρ| ^ (2 * j) := by
    rw [← pow_mul, mul_comm j 2, pow_mul, ← sq_abs, ← pow_mul]
  have h2 : (|ρ| ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ))) * (((j + m)! : ℝ) / w ^ (j + m)) *
        (((j + k)! : ℝ) / w ^ (j + k)) = (|ρ| / w) ^ (2 * j) * w⁻¹ ^ (m + k) *
        ((((j + m)! : ℝ) / (j ! : ℝ)) * (((j + k)! : ℝ) / (j ! : ℝ))) := by
    rw [div_pow, pow_add w j m, pow_add w j k, inv_pow, pow_add w m k,
      show 2 * j = j + j by omega, pow_add w j j]; field_simp [hj_pos.ne', hw_pos.ne']
  have h3 : (((j + m)! : ℝ) / (j ! : ℝ)) * (((j + k)! : ℝ) / (j ! : ℝ)) ≤
      ((j + (m + k) : ℝ) ^ (m + k)) ^ 2 := by
    have hm_le : (j + m : ℝ) ^ m ≤ (j + (m + k) : ℝ) ^ m := by gcongr; linarith
    have hk_le : (j + k : ℝ) ^ k ≤ (j + (m + k) : ℝ) ^ k := by gcongr; linarith
    have hmk_ge1 : (1 : ℝ) ≤ (j + (m + k) : ℝ) ^ (m + k) := by
      rcases eq_or_ne (m + k) 0 with h0 | _
      · simp [h0]
      · exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ j + (m + k)))
    exact (mul_le_mul (hdesc_m.trans hm_le) (hdesc_k.trans hk_le) (by positivity)
      (by positivity)).trans
        (by rw [← pow_add, sq]; exact le_mul_of_one_le_left (by positivity) hmk_ge1)
  have hwinv : w⁻¹ ^ (m + k) ≤ (w⁻¹ ^ (m + k)) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ ((one_le_inv₀ hw_pos).mpr hw_lt.le))
  have hsq_bound : ‖ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + m)) *
        aeval y (hermite (j + k))‖ ^ 2 ≤
      (w⁻¹ ^ (m + k) * ((j + (m + k) : ℝ) ^ (m + k) * (|ρ| / w) ^ j)) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, div_pow, hpow_eq, sq (j ! : ℝ)]
    refine (by gcongr : (|ρ| ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ))) *
        aeval x (hermite (j + m)) ^ 2 * aeval y (hermite (j + k)) ^ 2 ≤
      (|ρ| ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ))) * (((j + m)! : ℝ) / w ^ (j + m)) *
        (((j + k)! : ℝ) / w ^ (j + k))).trans ?_
    rw [h2, mul_pow, mul_pow, show ((|ρ| / w) ^ j) ^ 2 = (|ρ| / w) ^ (2 * j) by
      rw [← pow_mul, mul_comm j 2]]
    calc (|ρ| / w) ^ (2 * j) * w⁻¹ ^ (m + k) *
          ((((j + m)! : ℝ) / (j ! : ℝ)) * (((j + k)! : ℝ) / (j ! : ℝ)))
      _ ≤ (|ρ| / w) ^ (2 * j) * (w⁻¹ ^ (m + k)) ^ 2 * ((j + (m + k) : ℝ) ^ (m + k)) ^ 2 := by
          gcongr
      _ = (w⁻¹ ^ (m + k)) ^ 2 *
          (((j + (m + k) : ℝ) ^ (m + k)) ^ 2 * (|ρ| / w) ^ (2 * j)) := by ring
  exact (abs_le_of_sq_le_sq' hsq_bound (by positivity)).2

private lemma tsum_hermite_bilinear_shift_succ_left (m k : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    (∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + (m + 1))) *
        aeval y (hermite (j + k))) =
      x * (∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + m)) *
          aeval y (hermite (j + k))) -
        (m : ℝ) * (∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + (m - 1))) *
          aeval y (hermite (j + k))) -
        ρ * (∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + m)) *
          aeval y (hermite (j + (k + 1)))) := by
  have hs_m := summable_hermite_bilinear_shift m k hρ x y
  have hs_m1 := summable_hermite_bilinear_shift (m - 1) k hρ x y
  have hs_k1 := summable_hermite_bilinear_shift m (k + 1) hρ x y
  have hsh : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * (ρ ^ (j + 1) / ((j + 1)! : ℝ)) *
      aeval x (hermite (j + 1 + m - 1)) * aeval y (hermite (j + 1 + k)) =
      ρ * (ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + m)) * aeval y (hermite (j + (k + 1)))) := by
    intro j; rw [show j + 1 + m - 1 = j + m by omega, show j + 1 + k = j + (k + 1) by omega,
      pow_succ', Nat.factorial_succ]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hj1]
  have hs_inner : Summable fun j : ℕ ↦
      (j : ℝ) * (ρ ^ j / (j ! : ℝ)) * aeval x (hermite (j + m - 1)) *
        aeval y (hermite (j + k)) := by
    rw [← summable_nat_add_iff 1]
    exact (hs_k1.mul_left ρ).congr fun j ↦ by simpa [Nat.cast_add] using (hsh j).symm
  have hs_shift : (∑' j : ℕ, (j : ℝ) * (ρ ^ j / (j ! : ℝ)) * aeval x (hermite (j + m - 1)) *
        aeval y (hermite (j + k))) =
      ρ * (∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + m)) *
        aeval y (hermite (j + (k + 1)))) := by
    rw [hs_inner.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_mul, zero_mul, zero_add,
      ← tsum_mul_left]
    exact tsum_congr fun j ↦ by simpa [Nat.cast_add] using hsh j
  have hterm : (fun j : ℕ ↦ ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + (m + 1))) *
        aeval y (hermite (j + k))) = fun j : ℕ ↦
        x * (ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + m)) * aeval y (hermite (j + k))) -
          (m : ℝ) * (ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + (m - 1))) *
            aeval y (hermite (j + k))) -
          (j : ℝ) * (ρ ^ j / (j ! : ℝ)) * aeval x (hermite (j + m - 1)) *
            aeval y (hermite (j + k)) := by
    ext j; rw [show j + (m + 1) = (j + m) + 1 by omega, aeval_hermite_succ_eq]
    by_cases hm0 : m = 0
    · subst hm0; simp only [Nat.cast_zero, zero_mul, sub_zero]
      cases j <;> [simp; (push_cast; ring)]
    · rw [show j + (m - 1) = j + m - 1 by omega]; push_cast; ring
  rw [hterm, ((hs_m.mul_left x).sub (hs_m1.mul_left (m : ℝ))).tsum_sub hs_inner,
    (hs_m.mul_left x).tsum_sub (hs_m1.mul_left (m : ℝ)), tsum_mul_left, tsum_mul_left, hs_shift]

private lemma tsum_hermite_bilinear_shift_succ_right (m k : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    (∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + m)) *
        aeval y (hermite (j + (k + 1)))) =
      y * (∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + m)) *
          aeval y (hermite (j + k))) -
        (k : ℝ) * (∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + m)) *
          aeval y (hermite (j + (k - 1)))) -
        ρ * (∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + (m + 1))) *
          aeval y (hermite (j + k))) := by
  have h := tsum_hermite_bilinear_shift_succ_left k m hρ y x
  have hswap (a b : ℕ) : (∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval y (hermite (j + a)) *
        aeval x (hermite (j + b))) =
      ∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + b)) * aeval y (hermite (j + a)) :=
    tsum_congr fun j ↦ by ring
  simpa only [hswap] using h

private lemma carlitzHermiteQ_succ_right (m k : ℕ) (x y ρ : ℝ) :
    carlitzHermiteQ m (k + 1) x y ρ =
      y * carlitzHermiteQ m k x y ρ - (k : ℝ) * carlitzHermiteQ m (k - 1) x y ρ -
        ρ * carlitzHermiteQ (m + 1) k x y ρ := by
  let u : ℝ := (x - ρ * y) / Real.sqrt (1 - ρ ^ 2)
  let T : ℕ → ℕ → ℝ := fun a s ↦ aeval u (hermite (a + s)) / (1 - ρ ^ 2) ^ (((a + s : ℕ) : ℝ) / 2)
  have hsum_split : carlitzHermiteQ m (k + 1) x y ρ =
      (∑ s ∈ Finset.range (k + 1), (k.choose s : ℝ) * (-ρ) ^ s * aeval y (hermite (k + 1 - s)) *
        T m s) - ρ * carlitzHermiteQ (m + 1) k x y ρ := by
    rw [carlitzHermiteQ_def, Finset.sum_range_succ' _ (k + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, add_zero]
    have hpasc : ∑ s ∈ Finset.range (k + 1), ((k + 1).choose (s + 1) : ℝ) * (-ρ) ^ (s + 1) *
          aeval y (hermite (k + 1 - (s + 1))) * T m (s + 1) =
        (∑ s ∈ Finset.range (k + 1), (k.choose (s + 1) : ℝ) * (-ρ) ^ (s + 1) *
          aeval y (hermite (k - s)) * T m (s + 1)) - ρ * carlitzHermiteQ (m + 1) k x y ρ := by
      rw [carlitzHermiteQ_def, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hch : (k + 1).choose (s + 1) = k.choose (s + 1) + k.choose s := by
        rw [Nat.choose_succ_succ, add_comm]
      rw [show k + 1 - (s + 1) = k - s by omega, show ((k + 1).choose (s + 1) : ℝ) =
        (k.choose (s + 1) : ℝ) + (k.choose s : ℝ) from by exact_mod_cast hch]
      dsimp only [T, u]; rw [show m + 1 + s = m + (s + 1) by omega, pow_succ']; ring
    simp only [Nat.sub_zero, one_mul] at hpasc ⊢
    rw [show aeval ((x - ρ * y) / Real.sqrt (1 - ρ ^ 2)) (hermite m) /
        (1 - ρ ^ 2) ^ ((m : ℝ) / 2) = T m 0 from by dsimp only [T, u]; simp,
      hpasc, sub_add_eq_add_sub, add_comm _ (aeval y (hermite (k + 1)) * T m 0)]
    congr 1; rw [Finset.sum_range_succ _ k, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
    conv_rhs => rw [Finset.sum_range_succ' _ k]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      mul_one, Nat.sub_zero]
    rw [one_mul, add_comm ((aeval y) (hermite (k + 1)) * T m 0)]
    exact congrArg (· + aeval y (hermite (k + 1)) * T m 0)
      (Finset.sum_congr rfl fun s _ ↦ by rw [show k + 1 - (s + 1) = k - s by omega])
  have hy_rec : ∑ s ∈ Finset.range (k + 1),
        (k.choose s : ℝ) * (-ρ) ^ s * aeval y (hermite (k + 1 - s)) * T m s =
      y * carlitzHermiteQ m k x y ρ - ∑ s ∈ Finset.range (k + 1),
        (k.choose s : ℝ) * ((k - s : ℕ) : ℝ) * (-ρ) ^ s * aeval y (hermite (k - s - 1)) *
          T m s := by
    rw [carlitzHermiteQ_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_range] at hs
    rw [show k + 1 - s = (k - s) + 1 by omega, aeval_hermite_succ_eq]; dsimp only [T, u]; ring
  rw [hsum_split, hy_rec]; congr 1; congr 1
  cases k with
  | zero => simp
  | succ k' =>
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_mul,
      zero_mul, add_zero, carlitzHermiteQ_def, Nat.add_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcast : ((k' + 1).choose s : ℝ) * ((k' + 1 - s : ℕ) : ℝ) =
        ((k' + 1 : ℕ) : ℝ) * (k'.choose s : ℝ) := by exact_mod_cast choose_mul_sub_eq k' s
    rw [show k' + 1 - s - 1 = k' - s by omega, hcast]; dsimp only [T, u]; ring

private lemma carlitzHermiteQ_succ_left (m k : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    (1 - ρ ^ 2) * carlitzHermiteQ (m + 1) k x y ρ =
      (x - ρ * y) * carlitzHermiteQ m k x y ρ - (m : ℝ) * carlitzHermiteQ (m - 1) k x y ρ +
        ρ * (k : ℝ) * carlitzHermiteQ m (k - 1) x y ρ := by
  have hd : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero
    linarith
  let u : ℝ := (x - ρ * y) / Real.sqrt (1 - ρ ^ 2)
  have hsqrt_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hd
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hd.le
  have hterm_pow : ∀ r : ℕ,
      (1 - ρ ^ 2) * (aeval u (hermite (r + 1)) / (1 - ρ ^ 2) ^ (((r + 1 : ℕ) : ℝ) / 2)) =
        (x - ρ * y) * (aeval u (hermite r) / (1 - ρ ^ 2) ^ ((r : ℝ) / 2)) -
          (r : ℝ) * (aeval u (hermite (r - 1)) / (1 - ρ ^ 2) ^ (((r - 1 : ℕ) : ℝ) / 2)) := by
    intro r
    have hden_succ : (1 - ρ ^ 2) ^ (((r + 1 : ℕ) : ℝ) / 2) =
        (1 - ρ ^ 2) ^ ((r : ℝ) / 2) * Real.sqrt (1 - ρ ^ 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd]; congr 1; push_cast; ring
    have hden_pos : ∀ a : ℕ, (0 : ℝ) < (1 - ρ ^ 2) ^ ((a : ℝ) / 2) := fun a ↦
      Real.rpow_pos_of_pos hd _
    rw [aeval_hermite_succ_eq]
    cases r with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_zero, zero_mul, sub_zero, zero_div]
      rw [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul] at hden_succ
      rw [hden_succ, Real.rpow_zero]; dsimp only [u]; field_simp [hsqrt_pos.ne', hd.ne']
      rw [hsq]; ring
    | succ r' =>
      have hden_step : (1 - ρ ^ 2) ^ (((r' + 1 + 1 : ℕ) : ℝ) / 2) =
          (1 - ρ ^ 2) * (1 - ρ ^ 2) ^ ((r' : ℝ) / 2) := by
        rw [show (1 - ρ ^ 2) * (1 - ρ ^ 2) ^ ((r' : ℝ) / 2) =
            (1 - ρ ^ 2) ^ (1 : ℝ) * (1 - ρ ^ 2) ^ ((r' : ℝ) / 2) by rw [Real.rpow_one],
          ← Real.rpow_add hd]; congr 1; push_cast; ring
      rw [sub_div, mul_sub]; congr 1
      · rw [hden_succ]; dsimp only [u]
        field_simp [(hden_pos (r' + 1)).ne', hsqrt_pos.ne', hd.ne']; rw [hsq]; ring
      · rw [Nat.add_sub_cancel, hden_step]; field_simp [hd.ne', (hden_pos r').ne']
  rw [carlitzHermiteQ_def, Finset.mul_sum]
  have hexpand : ∑ s ∈ Finset.range (k + 1), (1 - ρ ^ 2) *
        ((k.choose s : ℝ) * (-ρ) ^ s * aeval y (hermite (k - s)) *
          (aeval u (hermite (m + 1 + s)) / (1 - ρ ^ 2) ^ (((m + 1 + s : ℕ) : ℝ) / 2))) =
      (x - ρ * y) * carlitzHermiteQ m k x y ρ - (m : ℝ) * carlitzHermiteQ (m - 1) k x y ρ -
        ∑ s ∈ Finset.range (k + 1), (k.choose s : ℝ) * (s : ℝ) * (-ρ) ^ s *
          aeval y (hermite (k - s)) * (aeval u (hermite (m + s - 1)) /
            (1 - ρ ^ 2) ^ (((m + s - 1 : ℕ) : ℝ) / 2)) := by
    rw [carlitzHermiteQ_def, carlitzHermiteQ_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show m + 1 + s = (m + s) + 1 by omega, mul_left_comm (1 - ρ ^ 2), hterm_pow (m + s)]
    by_cases hm0 : m = 0
    · subst hm0; simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add]; dsimp only [u]; ring
    · rw [show m - 1 + s = m + s - 1 by omega]; push_cast; dsimp only [u]; ring
  rw [hexpand, sub_eq_add_neg]; congr 1
  cases k with
  | zero => simp
  | succ k' =>
    rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, zero_mul, zero_mul, add_zero,
      carlitzHermiteQ_def, Nat.add_sub_cancel, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcast : ((k' + 1).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
        ((k' + 1 : ℕ) : ℝ) * (k'.choose s : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq k' s).symm
    rw [show k' + 1 - (s + 1) = k' - s by omega, show m + (s + 1) - 1 = m + s by omega,
      hcast, pow_succ']; dsimp only [u]; ring

/-- **Carlitz shifted bilinear Mehler series**: for $m, k \in \mathbb{N}$, $|\rho| < 1$, and
$x, y \in \mathbb{R}$,
$\sum_{j=0}^\infty \frac{\rho^j}{j!}\,\mathrm{He}_{j+m}(x)\,\mathrm{He}_{j+k}(y) =
Q_{m,k}(x, y; \rho) \sum_{j=0}^\infty \frac{\rho^j}{j!}\,\mathrm{He}_j(x)\,\mathrm{He}_j(y)$. -/
theorem hasSum_hermite_bilinear_shift (m k : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    HasSum
      (fun j : ℕ ↦ ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + m)) * aeval y (hermite (j + k)))
      (carlitzHermiteQ m k x y ρ *
        ∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite j) * aeval y (hermite j)) := by
  refine (summable_hermite_bilinear_shift m k hρ x y).hasSum_iff.mpr ?_
  let S : ℕ → ℕ → ℝ := fun a b ↦
    ∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + a)) * aeval y (hermite (j + b))
  change S m k = carlitzHermiteQ m k x y ρ * S 0 0
  have hd_ne : 1 - ρ ^ 2 ≠ 0 := by
    have hsq : ρ ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero
    linarith
  have hmain : ∀ N a b : ℕ, a + b = N → S a b = carlitzHermiteQ a b x y ρ * S 0 0 := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro a b hab; cases a with
      | zero =>
        cases b with
        | zero => rw [carlitzHermiteQ_zero_right]; simp [S]
        | succ b' =>
          have hS_rec : (1 - ρ ^ 2) * S 0 (b' + 1) =
              (y - ρ * x) * S 0 b' - (b' : ℝ) * S 0 (b' - 1) := by
            dsimp only [S]
            linear_combination tsum_hermite_bilinear_shift_succ_right 0 b' hρ x y -
              ρ * tsum_hermite_bilinear_shift_succ_left 0 b' hρ x y
          have hQ_rec : (1 - ρ ^ 2) * carlitzHermiteQ 0 (b' + 1) x y ρ =
              (y - ρ * x) * carlitzHermiteQ 0 b' x y ρ -
                (b' : ℝ) * carlitzHermiteQ 0 (b' - 1) x y ρ := by
            linear_combination (1 - ρ ^ 2) * carlitzHermiteQ_succ_right 0 b' x y ρ -
              ρ * carlitzHermiteQ_succ_left 0 b' hρ x y
          apply mul_left_cancel₀ hd_ne
          rw [hS_rec, ih b' (by omega) 0 b' (Nat.zero_add b'),
            ih (b' - 1) (by omega) 0 (b' - 1) (Nat.zero_add (b' - 1)),
            ← mul_assoc (1 - ρ ^ 2), hQ_rec]; ring
      | succ a' =>
        have hS_rec : (1 - ρ ^ 2) * S (a' + 1) b =
            (x - ρ * y) * S a' b - (a' : ℝ) * S (a' - 1) b + ρ * (b : ℝ) * S a' (b - 1) := by
          dsimp only [S]
          linear_combination tsum_hermite_bilinear_shift_succ_left a' b hρ x y -
            ρ * tsum_hermite_bilinear_shift_succ_right a' b hρ x y
        apply mul_left_cancel₀ hd_ne
        rw [hS_rec, ih (a' + b) (by omega) a' b rfl, ih (a' - 1 + b) (by omega) (a' - 1) b rfl,
          ih (a' + (b - 1)) (by omega) a' (b - 1) rfl, ← mul_assoc (1 - ρ ^ 2),
          carlitzHermiteQ_succ_left a' b hρ x y]; ring
  exact hmain (m + k) m k rfl

/-- **Symmetry of the Carlitz bilinear shift kernel**: for $|\rho| < 1$,
$Q_{m, k}(x, y; \rho) = Q_{k, m}(y, x; \rho)$. -/
theorem carlitzHermiteQ_comm (m k : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    carlitzHermiteQ m k x y ρ = carlitzHermiteQ k m y x ρ := by
  have h1 := (hasSum_hermite_bilinear_shift m k hρ x y).tsum_eq
  have h2 := (hasSum_hermite_bilinear_shift k m hρ y x).tsum_eq
  have hser : (∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite (j + m)) *
        aeval y (hermite (j + k))) =
      ∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval y (hermite (j + k)) * aeval x (hermite (j + m)) :=
    tsum_congr fun j ↦ by ring
  have hbase_comm : (∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite j) * aeval y (hermite j)) =
      ∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval y (hermite j) * aeval x (hermite j) :=
    tsum_congr fun j ↦ by ring
  have hsq : ρ ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero
  have hM_pos : 0 < ∑' j : ℕ, ρ ^ j / (j ! : ℝ) * aeval x (hermite j) * aeval y (hermite j) := by
    rw [(Real.hasSum_hermite_bilinear hρ x y).tsum_eq]
    exact mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hsq))) (Real.exp_pos _)
  exact mul_right_cancel₀ hM_pos.ne' (by rw [← h1, hser, h2, hbase_comm])

/-- Rational coefficient representation of `PaperLib.Real.carlitzHermiteQ` on $|\rho| < 1$:
all square roots cancel, so $Q_{m, k}(x, y; \rho)$ agrees on $|\rho| < 1$ with a rational
function of $(x, y, \rho)$ regular for all $\rho \ne \pm 1$:
$Q_{m,k}(x, y; \rho) = \sum_{s=0}^k \binom{k}{s} (-\rho)^s\, \mathrm{He}_{k-s}(y)\,
\frac{\sum_{j=0}^{m+s} c_{m+s, j} (1 - \rho^2)^{\lfloor(m + s - j)/2\rfloor} (x - \rho y)^j}
{(1 - \rho^2)^{m+s}}$. -/
theorem carlitzHermiteQ_eq_sum_coeff (m k : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    carlitzHermiteQ m k x y ρ =
      ∑ s ∈ Finset.range (k + 1),
        (k.choose s : ℝ) * (-ρ) ^ s * aeval y (hermite (k - s)) *
          ((∑ j ∈ Finset.range (m + s + 1),
            ((hermite (m + s)).coeff j : ℝ) *
              (1 - ρ ^ 2) ^ ((m + s - j) / 2) * (x - ρ * y) ^ j) /
            (1 - ρ ^ 2) ^ (m + s)) := by
  have hd : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero
    linarith
  rw [carlitzHermiteQ_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have hsc := ProbabilityTheory.scaledHermite_of_pos (m + s) hd (x - ρ * y)
  rw [ProbabilityTheory.scaledHermite_def] at hsc
  rw [hsc]
  have hhalf : (1 - ρ ^ 2) ^ (((m + s : ℕ) : ℝ) / 2) * (1 - ρ ^ 2) ^ (((m + s : ℕ) : ℝ) / 2) =
      (1 - ρ ^ 2) ^ (m + s) := by
    rw [← Real.rpow_add hd, add_halves, Real.rpow_natCast]
  have hpos : 0 < (1 - ρ ^ 2) ^ (((m + s : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hd _
  rw [← hhalf]
  field_simp [hpos.ne']

end CarlitzKernel

end PaperLib.Real

/-! ### 7. Non-vacuity and sharpness witnesses -/

section Witnesses

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Degree-`4` witness for `PaperLib.Polynomial.X_pow_eq_sum_hermite`:
$X^4 = \mathrm{He}_4 + 6\,\mathrm{He}_2 + 3$. -/
theorem X_pow_four_eq_sum_hermite : X ^ 4 = hermite 4 + C 6 * hermite 2 + C 3 := by
  rw [X_pow_eq_sum_hermite 4]; simp [Finset.sum_range_succ, Nat.doubleFactorial, Nat.choose]

/-- Degree-`(2, 2)` witness for `PaperLib.Polynomial.hermite_mul_hermite`:
$\mathrm{He}_2^2 = \mathrm{He}_4 + 4\,\mathrm{He}_2 + 2$. -/
theorem hermite_two_mul_hermite_two :
    hermite 2 * hermite 2 = hermite 4 + C 4 * hermite 2 + C 2 := by
  rw [hermite_mul_hermite 2 2]
  simp only [min_self, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.reduceAdd, Nat.reduceMul, Nat.sub_zero, Nat.sub_self,
    hermite_zero, mul_one, one_mul, Nat.cast_one, Nat.cast_ofNat, map_one]
  norm_num [Nat.choose]

end PaperLib.Polynomial

namespace PaperLib.Real

open _root_.Polynomial PaperLib.Polynomial

private lemma aeval_hermite_two_eq (z : ℝ) : aeval z (hermite 2) = z ^ 2 - 1 := by
  rw [aeval_hermite_succ_eq 1, hermite_one, hermite_zero]; simp [sq]

/-- Degree-`(1, 1)` closed form of `PaperLib.Real.carlitzHermiteQ` for $|\rho| < 1$:
$Q_{1,1}(x, y; \rho) =
\frac{(x - \rho y)(y - \rho x) + \rho(1 - \rho^2)}{(1 - \rho^2)^2}$. -/
theorem carlitzHermiteQ_one_one {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    carlitzHermiteQ 1 1 x y ρ =
      ((x - ρ * y) * (y - ρ * x) + ρ * (1 - ρ ^ 2)) / (1 - ρ ^ 2) ^ 2 := by
  have hd : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero
    linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hd
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hd.le
  rw [carlitzHermiteQ_apply, Finset.sum_range_succ, Finset.sum_range_one]
  have h0y : aeval y (hermite 0) = 1 := by simp
  have h1y : aeval y (hermite 1) = y := by simp
  have h1u : aeval ((x - ρ * y) / Real.sqrt (1 - ρ ^ 2)) (hermite 1) =
      (x - ρ * y) / Real.sqrt (1 - ρ ^ 2) := by simp
  have hrpow1 : (1 - ρ ^ 2) ^ (1 / 2 : ℝ) = Real.sqrt (1 - ρ ^ 2) := (Real.sqrt_eq_rpow _).symm
  have hrpow2 : (1 - ρ ^ 2) ^ (((2 : ℕ) : ℝ) / 2) = 1 - ρ ^ 2 := by norm_num
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one,
    mul_one, one_mul, show 1 - 0 = 1 by rfl, show 1 - 1 = 0 by rfl, show 1 + 0 = 1 by rfl,
    show 1 + 1 = 2 by rfl]
  rw [h0y, h1y, h1u, aeval_hermite_two_eq, hrpow1, hrpow2]
  field_simp [hsqrt_pos.ne', hd.ne']; rw [hsq]; ring

/-- Explicit rational evaluation of `PaperLib.Real.carlitzHermiteQ 1 1` at
$(x, y, \rho) = (1, 2, 1/2)$: $Q_{1,1}(1, 2; 1/2) = 2 / 3$. -/
theorem carlitzHermiteQ_one_one_eval : carlitzHermiteQ 1 1 1 2 (1 / 2) = 2 / 3 := by
  rw [carlitzHermiteQ_one_one (by norm_num : |(1 / 2 : ℝ)| < 1)]; norm_num

private lemma two_pow_mul_factorial_le (r : ℕ) (hr : 1 ≤ r) :
    2 ^ r * r ! ≤ 2 * r * (2 * r - 1)‼ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 2 ^ (k + 1 + 1) * (k + 1 + 1)! =
        2 * (k + 1 + 1) * (2 ^ (k + 1) * (k + 1)!) := by
      rw [pow_succ, Nat.factorial_succ]; ring
    have hdf : (2 * (k + 1 + 1) - 1)‼ = (2 * (k + 1) + 1) * (2 * (k + 1) - 1)‼ := by
      rw [show 2 * (k + 1 + 1) - 1 = 2 * (k + 1) + 1 by omega]
      simp [Nat.mul_add]
    calc 2 ^ (k + 1 + 1) * (k + 1 + 1)!
      _ = 2 * (k + 1 + 1) * (2 ^ (k + 1) * (k + 1)!) := hstep
      _ ≤ 2 * (k + 1 + 1) * (2 * (k + 1) * (2 * (k + 1) - 1)‼) := Nat.mul_le_mul_left _ ih
      _ ≤ 2 * (k + 1 + 1) * ((2 * (k + 1) + 1) * (2 * (k + 1) - 1)‼) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 2 * (k + 1 + 1) * (2 * (k + 1 + 1) - 1)‼ := by rw [hdf]

/-- Sharpness witness showing that $|\rho| < 1$ is genuinely needed in
`PaperLib.Real.hasSum_hermite_bilinear_shift`: for every $m \in \mathbb{N}$ and every
$\rho \in \mathbb{R}$ with $|\rho| \ge 1$, the diagonal shifted Mehler series at $(0, 0)$
diverges. -/
theorem not_summable_hermite_bilinear_shift_of_one_le_abs (m : ℕ) {ρ : ℝ} (hρ : 1 ≤ |ρ|) :
    ¬ Summable fun j : ℕ ↦
      ρ ^ j / (j ! : ℝ) * aeval (0 : ℝ) (hermite (j + m)) *
        aeval (0 : ℝ) (hermite (j + m)) := by
  intro hs
  let ε : ℝ := if 0 ≤ ρ then 1 else (-1 : ℝ) ^ m
  have hsg : Summable fun j : ℕ ↦
      ε * (ρ ^ j / (j ! : ℝ) * aeval (0 : ℝ) (hermite (j + m)) *
        aeval (0 : ℝ) (hermite (j + m))) := hs.mul_left ε
  have hsub : Summable fun r : ℕ ↦
      ε * (ρ ^ (2 * r + m) / ((2 * r + m)! : ℝ) *
        aeval (0 : ℝ) (hermite (2 * r + m + m)) *
        aeval (0 : ℝ) (hermite (2 * r + m + m))) :=
    hsg.comp_injective (fun a b h ↦ by omega)
  have hshift : Summable fun r : ℕ ↦ (1 : ℝ) / (2 * ((r + (m + 1) : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun r ↦ by positivity) (fun r ↦ ?_)
      ((summable_nat_add_iff 1).mpr hsub)
    set n : ℕ := r + 1 + m
    have hn1 : 1 ≤ n := by omega
    have h2n : 2 * (r + 1) + m + m = 2 * n := by omega
    have heps : ε * ρ ^ (2 * (r + 1) + m) = |ρ| ^ (2 * (r + 1) + m) := by
      dsimp only [ε]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [abs_of_neg (not_le.mp h0)]
        have hpow : ρ ^ (2 * (r + 1) + m) =
            (-1 : ℝ) ^ (2 * (r + 1) + m) * (-ρ) ^ (2 * (r + 1) + m) := by
          rw [← mul_pow]; ring_nf
        rw [hpow, ← mul_assoc, ← pow_add,
          show m + (2 * (r + 1) + m) = 2 * (r + 1 + m) by omega,
          Even.neg_one_pow (even_two_mul _), one_mul]
    have hpow_ge : (1 : ℝ) ≤ |ρ| ^ (2 * (r + 1) + m) := one_le_pow₀ hρ
    have hH : aeval (0 : ℝ) (hermite (2 * n)) * aeval (0 : ℝ) (hermite (2 * n)) =
        ((2 * n - 1)‼ : ℝ) ^ 2 := by
      rw [aeval_zero_hermite, ite_eq_left (even_two_mul n), Nat.mul_div_cancel_left _ two_pos,
        ← sq, mul_pow, ← pow_mul, mul_comm n 2, Even.neg_one_pow (even_two_mul n), one_mul]
    have hfac_le : ((2 * (r + 1) + m)! : ℝ) ≤ ((2 * n)! : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : 2 * (r + 1) + m ≤ 2 * n)
    have hnat : (2 * n)! ≤ (2 * n - 1)‼ ^ 2 * (2 * n) := by
      calc (2 * n)!
        _ = (2 * n - 1)‼ * (2 ^ n * n !) := two_mul_factorial_eq n
        _ ≤ (2 * n - 1)‼ * (2 * n * (2 * n - 1)‼) :=
            Nat.mul_le_mul_left _ (two_pow_mul_factorial_le n hn1)
        _ = (2 * n - 1)‼ ^ 2 * (2 * n) := by ring
    have hfrac : (1 : ℝ) / (2 * (n : ℝ)) ≤ ((2 * n - 1)‼ : ℝ) ^ 2 / ((2 * n)! : ℝ) := by
      have hpos1 : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((2 * n)! : ℝ) := Nat.cast_pos.mpr (2 * n).factorial_pos
      rw [div_le_div_iff₀ hpos1 hpos2, one_mul]
      exact_mod_cast hnat
    have hfac_pos : (0 : ℝ) < ((2 * (r + 1) + m)! : ℝ) :=
      Nat.cast_pos.mpr (2 * (r + 1) + m).factorial_pos
    have hdiv_le : ((2 * n - 1)‼ : ℝ) ^ 2 / ((2 * n)! : ℝ) ≤
        ((2 * n - 1)‼ : ℝ) ^ 2 / ((2 * (r + 1) + m)! : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hfac_pos hfac_le
    have hrhs : ε * (ρ ^ (2 * (r + 1) + m) / ((2 * (r + 1) + m)! : ℝ) *
          aeval (0 : ℝ) (hermite (2 * (r + 1) + m + m)) *
          aeval (0 : ℝ) (hermite (2 * (r + 1) + m + m))) =
        |ρ| ^ (2 * (r + 1) + m) * (((2 * n - 1)‼ : ℝ) ^ 2 / ((2 * (r + 1) + m)! : ℝ)) := by
      rw [h2n, mul_assoc (ρ ^ _ / _), hH, ← mul_assoc ε, ← mul_div_assoc, heps]; ring
    rw [hrhs, show r + (m + 1) = n by omega]
    exact hfrac.trans (hdiv_le.trans (le_mul_of_one_le_left (by positivity) hpow_ge))
  have hharm : Summable fun r : ℕ ↦ (1 : ℝ) / ((r + (m + 1) : ℕ) : ℝ) := by
    refine (hshift.mul_left 2).congr fun r ↦ ?_
    have hr : (0 : ℝ) < ((r + (m + 1) : ℕ) : ℝ) := by positivity
    field_simp [hr.ne']
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (m + 1)).mp hharm)

end PaperLib.Real

end Witnesses
