module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import PaperLib.Analysis.Polynomial.Markov
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Exterior Chebyshev Representations, Growth Bounds, Convexity, and Smallest-Root Slopes

This module develops exterior analytic and convexity infrastructure for the Chebyshev polynomials of
the first kind `Polynomial.Chebyshev.T`:

1. **Product and Rivlin exterior representations**: exact square-linearization identities
   `two_mul_T_sq` (`2 * T_d^2 = T_{2d} + 1`) and `eval_two_mul_T_sq`, together with the closed-form
   Rivlin representation `eval_T_eq_half_rivlin` on `[1, ∞)` and its reflected exterior
   counterpart `eval_T_eq_half_rivlin_le_neg_one` on `(-∞, -1]`.
2. **Quantitative exterior growth bounds at `-1 - c / n`**: explicit lower and upper bounds on
   `T_d(-1 - c / n)^2` across the regimes `0 ≤ c` (`eval_T_neg_one_sub_div_sq_ge`),
   `0 ≤ c ≤ n` (`eval_T_neg_one_sub_div_sq_le`), `16 c^2 (2c + 1) ≤ n`
   (`eval_T_neg_one_sub_div_sq_le_tight`), and `n ≤ c` (`eval_T_neg_one_sub_div_sq_le_of_le`),
   together with an interior `(-1, 1)` sharpness witness where exterior growth fails.
3. **Exterior monotonicity, derivative sign, and convexity**: positive-side strict monotonicity
   (`strictMonoOn_eval_T_Ici_one`), convexity (`convexOn_eval_T_Ici_one`), and strict convexity
   (`strictConvexOn_eval_T_Ici_one` for `2 ≤ d`), negative-side parity-signed strict antitonicity
   and convexity on `(-∞, -1]`, and strict monotonicity/antitonicity, derivative sign, and strict
   convexity of `T_d^2` on both `[1, ∞)` and `(-∞, -1]`.
4. **Smallest root, Markov root slope bound, and quotient convexity**: the smallest real root
   `chebyshevSmallestRoot d` of `T_d` (`d ≥ 1`), its characterization `isLeast_roots_T_real`, the
   quadratic endpoint bound `chebyshevSmallestRoot_le`, the Markov root slope bounds
   `abs_eval_T_le_sq_mul_sub_smallestRoot` and `eval_T_pow_le_sq_mul_sub_smallestRoot` on
   `[chebyshevSmallestRoot d, 1]`, left-of-root strict antitonicity of `T_d^2`, and strict
   convexity and quotient strict monotonicity of `T_d(x)^m / (x - chebyshevSmallestRoot d)` on
   `(-∞, chebyshevSmallestRoot d)` for even `m ≥ 2`.

## Main declarations

* Product and Rivlin representations: `Polynomial.Chebyshev.two_mul_T_sq_int`,
  `Polynomial.Chebyshev.two_mul_T_sq`, `Polynomial.Chebyshev.eval_two_mul_T_sq`,
  `Polynomial.Chebyshev.eval_T_eq_half_rivlin_of_one_le_abs`,
  `Polynomial.Chebyshev.eval_T_eq_half_rivlin`,
  `Polynomial.Chebyshev.eval_T_eq_half_rivlin_le_neg_one`,
  `Polynomial.Chebyshev.eval_T_eq_neg_one_pow_mul_half_rivlin_le_neg_one`.
* Exterior growth bounds at `-1 - c / n`:
  `Polynomial.Chebyshev.eval_T_neg_one_sub_div_sq_ge`,
  `Polynomial.Chebyshev.eval_T_neg_one_sub_div_sq_le`,
  `Polynomial.Chebyshev.eval_T_neg_one_sub_div_sq_le_tight`,
  `Polynomial.Chebyshev.eval_T_neg_one_sub_div_sq_le_of_le`.
* Exterior monotonicity, derivative sign, and convexity:
  `Polynomial.Chebyshev.eval_U_ge_nat_succ_of_one_le`,
  `Polynomial.Chebyshev.derivative_eval_T_ge_sq_of_one_le`,
  `Polynomial.Chebyshev.derivative_eval_T_pos_of_one_le`,
  `Polynomial.Chebyshev.iterate_derivative_two_eval_T_nonneg_of_one_le`,
  `Polynomial.Chebyshev.iterate_derivative_two_eval_T_pos_of_one_le`,
  `Polynomial.Chebyshev.strictMonoOn_eval_T_Ici_one`,
  `Polynomial.Chebyshev.convexOn_eval_T_Ici_one`,
  `Polynomial.Chebyshev.strictConvexOn_eval_T_Ici_one`,
  `Polynomial.Chebyshev.strictMonoOn_eval_T_sq_Ici_one`,
  `Polynomial.Chebyshev.strictAntiOn_eval_T_sq_Iic_neg_one`,
  `Polynomial.Chebyshev.convexOn_eval_T_sq_Ici_one`,
  `Polynomial.Chebyshev.strictConvexOn_eval_T_sq_Ici_one`,
  `Polynomial.Chebyshev.convexOn_eval_T_sq_Iic_neg_one`,
  `Polynomial.Chebyshev.strictConvexOn_eval_T_sq_Iic_neg_one`,
  `Polynomial.Chebyshev.strictAntiOn_neg_one_pow_mul_eval_T_Iic_neg_one`,
  `Polynomial.Chebyshev.convexOn_neg_one_pow_mul_eval_T_Iic_neg_one`,
  `Polynomial.Chebyshev.strictConvexOn_neg_one_pow_mul_eval_T_Iic_neg_one`,
  `Polynomial.Chebyshev.deriv_eval_T_sq_pos_of_one_le`,
  `Polynomial.Chebyshev.deriv_eval_T_sq_neg_of_le_neg_one`,
  `Polynomial.Chebyshev.neg_one_pow_mul_derivative_eval_T_neg_of_le_neg_one`.
* Smallest root, Markov root slope, and quotient monotonicity:
  `Polynomial.Chebyshev.chebyshevSmallestRoot`,
  `Polynomial.Chebyshev.chebyshevSmallestRoot_def`,
  `Polynomial.Chebyshev.chebyshevSmallestRoot_zero`,
  `Polynomial.Chebyshev.chebyshevSmallestRoot_pos_deg`,
  `Polynomial.Chebyshev.chebyshevSmallestRoot_one`,
  `Polynomial.Chebyshev.chebyshevSmallestRoot_eq_neg_cos`,
  `Polynomial.Chebyshev.isRoot_chebyshevSmallestRoot`,
  `Polynomial.Chebyshev.neg_one_lt_chebyshevSmallestRoot`,
  `Polynomial.Chebyshev.chebyshevSmallestRoot_nonpos`,
  `Polynomial.Chebyshev.chebyshevSmallestRoot_lt_one`,
  `Polynomial.Chebyshev.isLeast_roots_T_real`,
  `Polynomial.Chebyshev.chebyshevSmallestRoot_le`,
  `Polynomial.Chebyshev.abs_eval_T_le_sq_mul_sub_smallestRoot`,
  `Polynomial.Chebyshev.eval_T_pow_le_sq_mul_sub_smallestRoot`,
  `Polynomial.Chebyshev.eval_T_sq_pos_of_lt_smallestRoot`,
  `Polynomial.Chebyshev.strictAntiOn_neg_one_pow_mul_eval_T_Iic_smallestRoot`,
  `Polynomial.Chebyshev.strictAntiOn_eval_T_sq_Iic_smallestRoot`,
  `Polynomial.Chebyshev.convexOn_neg_one_pow_mul_eval_T_Iic_smallestRoot`,
  `Polynomial.Chebyshev.strictConvexOn_neg_one_pow_mul_eval_T_Iic_smallestRoot`,
  `Polynomial.Chebyshev.strictConvexOn_eval_T_pow_Iic_smallestRoot`,
  `Polynomial.Chebyshev.eval_T_pow_div_sub_smallestRoot_neg`,
  `Polynomial.Chebyshev.strictMonoOn_eval_T_pow_div_sub_smallestRoot`.
* Witnesses: `Polynomial.Chebyshev.eval_T_interior_sharpness_witness`,
  `Polynomial.Chebyshev.chebyshevExterior_concrete_witness`,
  `Polynomial.Chebyshev.chebyshevExterior_sharpness_witness`.
-/

@[expose] public section

namespace Polynomial.Chebyshev

open Polynomial
open scoped Polynomial

/-! ### Section 1: Product & Rivlin Exterior Representations -/

section ProductAndRivlin

/-- General commutative-ring square linearization for Chebyshev polynomials of the first kind:
`2 * T R d ^ 2 = T R (2 * d) + 1`. -/
theorem two_mul_T_sq_int {R : Type*} [CommRing R] (d : ℤ) :
    2 * T R d ^ 2 = T R (2 * d) + 1 := by
  have h := T_mul_T R d d
  calc
    2 * T R d ^ 2 = 2 * T R d * T R d := by ring
    _ = T R (d + d) + T R (d - d) := h
    _ = T R (2 * d) + 1 := by rw [← two_mul, sub_self, T_zero]

/-- Real natural-index square linearization: `2 * T ℝ d ^ 2 = T ℝ (2 * d) + 1`. -/
theorem two_mul_T_sq (d : ℕ) : 2 * T ℝ d ^ 2 = T ℝ (2 * d) + 1 := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using two_mul_T_sq_int (R := ℝ) (d : ℤ)

/-- Pointwise evaluation form of `two_mul_T_sq`:
`2 * (T ℝ d).eval x ^ 2 = (T ℝ (2 * d)).eval x + 1`. -/
theorem eval_two_mul_T_sq (d : ℕ) (x : ℝ) :
    2 * (T ℝ d).eval x ^ 2 = (T ℝ (2 * d)).eval x + 1 := by
  have h := congr_arg (Polynomial.eval x) (two_mul_T_sq d)
  simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_ofNat] using h

private lemma rivlin_sq_sub_one_nonneg {x : ℝ} (hx : 1 ≤ |x|) : 0 ≤ x ^ 2 - 1 := by
  have hx2 : 1 ≤ x ^ 2 := by
    have hsq : (1 : ℝ) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ zero_le_one hx 2
    simpa [sq_abs] using hsq
  linarith

private lemma rivlin_prod_eq_one {x : ℝ} (hx : 1 ≤ |x|) :
    (x - √(x ^ 2 - 1)) * (x + √(x ^ 2 - 1)) = 1 := by
  have hsq : √(x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (rivlin_sq_sub_one_nonneg hx)
  nlinarith

/-- Closed-form Rivlin representation for `(T ℝ d).eval x` whenever `1 ≤ |x|`. -/
theorem eval_T_eq_half_rivlin_of_one_le_abs {d : ℕ} {x : ℝ} (hx : 1 ≤ |x|) :
    (T ℝ d).eval x = ((x - √(x ^ 2 - 1)) ^ d + (x + √(x ^ 2 - 1)) ^ d) / 2 := by
  set u : ℝ := x - √(x ^ 2 - 1)
  set w : ℝ := x + √(x ^ 2 - 1)
  have hprod : u * w = 1 := rivlin_prod_eq_one hx
  have hsum : u + w = 2 * x := by dsimp [u, w]; ring
  have hu2 : u ^ 2 = 2 * x * u - 1 := by linear_combination u * hsum - hprod
  have hw2 : w ^ 2 = 2 * x * w - 1 := by linear_combination w * hsum - hprod
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hsum]
  | more k ih1 ih2 =>
    have hrec : T ℝ (k + 2 : ℕ) = 2 * X * T ℝ (k + 1 : ℕ) - T ℝ (k : ℕ) := by
      have h := T_add_two ℝ (k : ℕ)
      norm_cast at h ⊢
    rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X, ih1, ih2]
    have hup : u ^ (k + 2) = 2 * x * u ^ (k + 1) - u ^ k := by
      calc
        u ^ (k + 2) = u ^ k * u ^ 2 := by ring
        _ = u ^ k * (2 * x * u - 1) := by rw [hu2]
        _ = 2 * x * u ^ (k + 1) - u ^ k := by ring
    have hwp : w ^ (k + 2) = 2 * x * w ^ (k + 1) - w ^ k := by
      calc
        w ^ (k + 2) = w ^ k * w ^ 2 := by ring
        _ = w ^ k * (2 * x * w - 1) := by rw [hw2]
        _ = 2 * x * w ^ (k + 1) - w ^ k := by ring
    rw [hup, hwp]
    ring

/-- Closed-form Rivlin exterior representation on `[1, ∞)`:
`(T ℝ d).eval x = ((x - √(x ^ 2 - 1)) ^ d + (x + √(x ^ 2 - 1)) ^ d) / 2` for `1 ≤ x`. -/
theorem eval_T_eq_half_rivlin {d : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    (T ℝ d).eval x = ((x - √(x ^ 2 - 1)) ^ d + (x + √(x ^ 2 - 1)) ^ d) / 2 :=
  eval_T_eq_half_rivlin_of_one_le_abs (hx.trans (le_abs_self x))

/-- Reflected closed-form Rivlin exterior representation on `(-∞, -1]`:
`(T ℝ d).eval x = ((x - √(x ^ 2 - 1)) ^ d + (x + √(x ^ 2 - 1)) ^ d) / 2` for `x ≤ -1`. -/
theorem eval_T_eq_half_rivlin_le_neg_one {d : ℕ} {x : ℝ} (hx : x ≤ -1) :
    (T ℝ d).eval x = ((x - √(x ^ 2 - 1)) ^ d + (x + √(x ^ 2 - 1)) ^ d) / 2 :=
  eval_T_eq_half_rivlin_of_one_le_abs (le_abs'.mpr (Or.inl hx))

/-- Sign-factored reflected Rivlin exterior representation on `(-∞, -1]`:
`(T ℝ d).eval x = (-1 : ℝ) ^ d * (((-x - √(x ^ 2 - 1)) ^ d + (-x + √(x ^ 2 - 1)) ^ d) / 2)`. -/
theorem eval_T_eq_neg_one_pow_mul_half_rivlin_le_neg_one {d : ℕ} {x : ℝ} (hx : x ≤ -1) :
    (T ℝ d).eval x =
      (-1 : ℝ) ^ d * (((-x - √(x ^ 2 - 1)) ^ d + (-x + √(x ^ 2 - 1)) ^ d) / 2) := by
  have hneg : (T ℝ d).eval x = (-1 : ℝ) ^ d * (T ℝ d).eval (-x) := by
    have h := T_eval_neg (R := ℝ) (d : ℤ) (-x)
    rw [neg_neg, Int.cast_negOnePow_natCast] at h
    exact h
  rw [hneg, eval_T_eq_half_rivlin (by linarith), neg_sq]

private lemma eval_T_sq_eq_rivlin_aux {d : ℕ} {x : ℝ} (hx : x ≤ -1) :
    (T ℝ d).eval x ^ 2 =
      ((x - √(x ^ 2 - 1)) ^ (2 * d) + 2 + (x + √(x ^ 2 - 1)) ^ (2 * d)) / 4 := by
  have hxabs : 1 ≤ |x| := le_abs'.mpr (Or.inl hx)
  have hprod : (x - √(x ^ 2 - 1)) * (x + √(x ^ 2 - 1)) = 1 := rivlin_prod_eq_one hxabs
  have hT := eval_T_eq_half_rivlin_le_neg_one (d := d) hx
  have huw : (x - √(x ^ 2 - 1)) ^ d * (x + √(x ^ 2 - 1)) ^ d = 1 := by
    rw [← mul_pow, hprod, one_pow]
  rw [hT]
  calc
    (((x - √(x ^ 2 - 1)) ^ d + (x + √(x ^ 2 - 1)) ^ d) / 2) ^ 2
        = ((x - √(x ^ 2 - 1)) ^ (2 * d) +
            2 * ((x - √(x ^ 2 - 1)) ^ d * (x + √(x ^ 2 - 1)) ^ d) +
            (x + √(x ^ 2 - 1)) ^ (2 * d)) / 4 := by ring
    _ = ((x - √(x ^ 2 - 1)) ^ (2 * d) + 2 + (x + √(x ^ 2 - 1)) ^ (2 * d)) / 4 := by
        rw [huw, mul_one]

private lemma eval_T_sq_ge_quarter_rivlin_le_neg_one {d : ℕ} {x : ℝ} (hx : x ≤ -1) :
    (1 / 4 : ℝ) * (x - √(x ^ 2 - 1)) ^ (2 * d) ≤ (T ℝ d).eval x ^ 2 := by
  rw [eval_T_sq_eq_rivlin_aux hx]
  have hw_nonneg : 0 ≤ (x + √(x ^ 2 - 1)) ^ (2 * d) := (even_two_mul d).pow_nonneg _
  linarith

private lemma eval_T_sq_le_rivlin_le_neg_one {d : ℕ} {x : ℝ} (hx : x ≤ -1) :
    (T ℝ d).eval x ^ 2 ≤ (x - √(x ^ 2 - 1)) ^ (2 * d) := by
  have hxabs : 1 ≤ |x| := le_abs'.mpr (Or.inl hx)
  have hprod : (x - √(x ^ 2 - 1)) * (x + √(x ^ 2 - 1)) = 1 := rivlin_prod_eq_one hxabs
  have hu_le : x - √(x ^ 2 - 1) ≤ -1 := by
    have hsqrt : 0 ≤ √(x ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  have hu2_ge : 1 ≤ (x - √(x ^ 2 - 1)) ^ 2 := by nlinarith
  have hu2d_ge : 1 ≤ (x - √(x ^ 2 - 1)) ^ (2 * d) := by
    rw [pow_mul]
    exact one_le_pow₀ hu2_ge
  have hw2d_le : (x + √(x ^ 2 - 1)) ^ (2 * d) ≤ 1 := by
    have hw_eq : x + √(x ^ 2 - 1) = (x - √(x ^ 2 - 1))⁻¹ := eq_inv_of_mul_eq_one_right hprod
    rw [hw_eq, inv_pow]
    exact inv_le_one_of_one_le₀ hu2d_ge
  rw [eval_T_sq_eq_rivlin_aux hx]
  linarith

end ProductAndRivlin

/-! ### Section 2: Quantitative Exterior Growth Bounds at `-1 - c / n` -/

section ExteriorGrowth

private lemma even_neg_one_sub_pow_le {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (-1 - a) ^ (2 * d) ≤ (-1 - b) ^ (2 * d) := by
  have hev : Even (2 * d) := even_two_mul d
  have ha' : (-1 - a) ^ (2 * d) = (1 + a) ^ (2 * d) := by
    rw [show -1 - a = -(1 + a) by ring, hev.neg_pow]
  have hb' : (-1 - b) ^ (2 * d) = (1 + b) ^ (2 * d) := by
    rw [show -1 - b = -(1 + b) by ring, hev.neg_pow]
  rw [ha', hb']
  exact pow_le_pow_left₀ (by linarith) (by linarith) (2 * d)

/-- Quantitative exterior lower bound at `-1 - c / n`: for `0 ≤ c` and `0 < n`,
`(1 / 4 : ℝ) * (-1 - √(2 * c / n)) ^ (2 * d) ≤ (T ℝ d).eval (-1 - c / n) ^ 2`. -/
theorem eval_T_neg_one_sub_div_sq_ge {d : ℕ} {c n : ℝ} (hc : 0 ≤ c) (hn : 0 < n) :
    (1 / 4 : ℝ) * (-1 - √(2 * c / n)) ^ (2 * d) ≤ (T ℝ d).eval (-1 - c / n) ^ 2 := by
  have hcn : 0 ≤ c / n := div_nonneg hc hn.le
  have hx : -1 - c / n ≤ -1 := by linarith
  have hge := eval_T_sq_ge_quarter_rivlin_le_neg_one (d := d) hx
  have hrad : 2 * c / n ≤ (-1 - c / n) ^ 2 - 1 := by
    have heq : (-1 - c / n) ^ 2 - 1 = 2 * c / n + (c / n) ^ 2 := by ring
    rw [heq]
    linarith [sq_nonneg (c / n)]
  have hsqrt : √(2 * c / n) ≤ c / n + √((-1 - c / n) ^ 2 - 1) := by
    linarith [Real.sqrt_le_sqrt hrad]
  have hpow := even_neg_one_sub_pow_le (d := d) (Real.sqrt_nonneg _) hsqrt
  have heq_sub : -1 - (c / n + √((-1 - c / n) ^ 2 - 1)) =
      -1 - c / n - √((-1 - c / n) ^ 2 - 1) := by ring
  rw [heq_sub] at hpow
  linarith

/-- Quantitative exterior upper bound in the small-offset regime `0 ≤ c ≤ n`:
`(T ℝ d).eval (-1 - c / n) ^ 2 ≤ (-1 - 2 * √(2 * c / n)) ^ (2 * d)`. -/
theorem eval_T_neg_one_sub_div_sq_le {d : ℕ} {c n : ℝ} (hc : 0 ≤ c) (hcn : c ≤ n) (hn : 0 < n) :
    (T ℝ d).eval (-1 - c / n) ^ 2 ≤ (-1 - 2 * √(2 * c / n)) ^ (2 * d) := by
  set t : ℝ := c / n
  have ht0 : 0 ≤ t := div_nonneg hc hn.le
  have ht1 : t ≤ 1 := (div_le_one hn).mpr hcn
  have hx : -1 - t ≤ -1 := by linarith
  have hle := eval_T_sq_le_rivlin_le_neg_one (d := d) hx
  have hrhs_bound : 2 * √(2 * t) ≤ 3 := by
    have hsq : (2 * √(2 * t)) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [Real.sqrt_nonneg (2 * t)]
  have ht_le_two_sqrt : t ≤ 2 * √(2 * t) := by
    have hsq : t ^ 2 ≤ (2 * √(2 * t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (2 * t)]
  have hrad_le : √((-1 - t) ^ 2 - 1) ≤ 2 * √(2 * t) - t := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have hexp : (-1 - t) ^ 2 - 1 = 2 * t + t ^ 2 := by ring
    have hdiff : (2 * √(2 * t) - t) ^ 2 - (2 * t + t ^ 2) = 2 * t * (3 - 2 * √(2 * t)) := by
      have hsq : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
      linear_combination (norm := ring) 4 * hsq
    have hnonneg : 0 ≤ 2 * t * (3 - 2 * √(2 * t)) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hinner : t + √((-1 - t) ^ 2 - 1) ≤ 2 * √(2 * t) := by linarith
  have hpow := even_neg_one_sub_pow_le (d := d)
    (add_nonneg ht0 (Real.sqrt_nonneg _)) hinner
  have heq_sub : -1 - (t + √((-1 - t) ^ 2 - 1)) = -1 - t - √((-1 - t) ^ 2 - 1) := by ring
  rw [heq_sub] at hpow
  dsimp [t] at hle hpow
  rw [← mul_div_assoc] at hpow
  exact hle.trans hpow

/-- Tight quantitative exterior upper bound in the large-`n` regime `16 * c ^ 2 * (2 * c + 1) ≤ n`:
`(T ℝ d).eval (-1 - c / n) ^ 2 ≤ (-1 - √((2 * c + 1) / n)) ^ (2 * d)`. -/
theorem eval_T_neg_one_sub_div_sq_le_tight {d : ℕ} {c n : ℝ} (hc : 0 ≤ c) (hn : 0 < n)
    (hlarge : 16 * c ^ 2 * (2 * c + 1) ≤ n) :
    (T ℝ d).eval (-1 - c / n) ^ 2 ≤ (-1 - √((2 * c + 1) / n)) ^ (2 * d) := by
  set t : ℝ := c / n
  have ht0 : 0 ≤ t := div_nonneg hc hn.le
  have hx : -1 - t ≤ -1 := by linarith
  have hle := eval_T_sq_le_rivlin_le_neg_one (d := d) hx
  have h16c2 : 16 * c ^ 2 ≤ n := by nlinarith [sq_nonneg c]
  have hc2_div : c ^ 2 / n ≤ 1 / 16 := (div_le_iff₀ hn).mpr (by linarith)
  have hrad_inner : 4 * c ^ 2 * (2 * c / n + (c / n) ^ 2) ≤ 1 / 4 := by
    have h1 : 4 * c ^ 2 * (2 * c / n + (c / n) ^ 2) =
        4 * c ^ 2 * (2 * c + c ^ 2 / n) / n := by ring
    have h2 : 4 * c ^ 2 * (2 * c + c ^ 2 / n) ≤ 4 * c ^ 2 * (2 * c + 1) := by
      gcongr
      linarith
    have h3 : 4 * c ^ 2 * (2 * c + 1) ≤ (1 / 4 : ℝ) * n := by linarith
    rw [h1, div_le_iff₀ hn]
    linarith
  have h2c_sqrt : 2 * c * √(2 * c / n + t ^ 2) ≤ 1 / 2 := by
    have hsq : (2 * c * √(2 * c / n + t ^ 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      dsimp [t]
      linarith
    nlinarith [Real.sqrt_nonneg (2 * c / n + t ^ 2)]
  have hsum_le : t + √((-1 - t) ^ 2 - 1) ≤ √((2 * c + 1) / n) := by
    have hexp : (-1 - t) ^ 2 - 1 = 2 * c / n + t ^ 2 := by dsimp [t]; ring
    rw [hexp]
    refine le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (by positivity)]
    have hsq_rad : √(2 * c / n + t ^ 2) ^ 2 = 2 * c / n + t ^ 2 := Real.sq_sqrt (by positivity)
    have hid : (t + √(2 * c / n + t ^ 2)) ^ 2 =
        2 * c / n + (2 * (c ^ 2 / n) + 2 * c * √(2 * c / n + t ^ 2)) / n := by
      dsimp [t] at hsq_rad ⊢
      have heq1 : (c / n + √(2 * c / n + (c / n) ^ 2)) ^ 2 =
          (c / n) ^ 2 + 2 * (c / n) * √(2 * c / n + (c / n) ^ 2) +
            √(2 * c / n + (c / n) ^ 2) ^ 2 := by ring
      rw [heq1, hsq_rad]
      field_simp [hn.ne']
      ring
    have hnum : 2 * (c ^ 2 / n) + 2 * c * √(2 * c / n + t ^ 2) ≤ 1 := by linarith
    have hdiv : (2 * (c ^ 2 / n) + 2 * c * √(2 * c / n + t ^ 2)) / n ≤ 1 / n :=
      div_le_div_of_nonneg_right hnum hn.le
    have hid2 : 2 * c / n + 1 / n = (2 * c + 1) / n := by ring
    linarith
  have hpow := even_neg_one_sub_pow_le (d := d)
    (add_nonneg ht0 (Real.sqrt_nonneg _)) hsum_le
  have heq_sub : -1 - (t + √((-1 - t) ^ 2 - 1)) = -1 - t - √((-1 - t) ^ 2 - 1) := by ring
  rw [heq_sub] at hpow
  dsimp [t] at hle hpow
  exact hle.trans hpow

/-- Quantitative exterior upper bound in the large-offset regime `n ≤ c` (`0 < n`):
`(T ℝ d).eval (-1 - c / n) ^ 2 ≤ (-1 - 3 * c / n) ^ (2 * d)`. -/
theorem eval_T_neg_one_sub_div_sq_le_of_le {d : ℕ} {c n : ℝ} (hn : 0 < n) (hnc : n ≤ c) :
    (T ℝ d).eval (-1 - c / n) ^ 2 ≤ (-1 - 3 * c / n) ^ (2 * d) := by
  set t : ℝ := c / n
  have ht1 : 1 ≤ t := (one_le_div hn).mpr hnc
  have hx : -1 - t ≤ -1 := by linarith
  have hle := eval_T_sq_le_rivlin_le_neg_one (d := d) hx
  have hrad_le : √((-1 - t) ^ 2 - 1) ≤ 2 * t := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have hexp : (-1 - t) ^ 2 - 1 = 2 * t + t ^ 2 := by ring
    rw [hexp]
    nlinarith
  have hinner : t + √((-1 - t) ^ 2 - 1) ≤ 3 * t := by linarith
  have hpow := even_neg_one_sub_pow_le (d := d)
    (add_nonneg (by linarith) (Real.sqrt_nonneg _)) hinner
  have heq_sub1 : -1 - (t + √((-1 - t) ^ 2 - 1)) = -1 - t - √((-1 - t) ^ 2 - 1) := by ring
  have heq_sub2 : -1 - 3 * t = -1 - 3 * c / n := by dsimp [t]; ring
  rw [heq_sub1, heq_sub2] at hpow
  exact hle.trans hpow

end ExteriorGrowth

/-! ### Section 3: Exterior Monotonicity, Derivative Sign, and Convexity -/

section ExteriorMonotonicityConvexity

private lemma deriv_iterate_two_eval_eq (p : ℝ[X]) (x : ℝ) :
    deriv^[2] (fun y : ℝ ↦ p.eval y) x = (derivative^[2] p).eval x := by
  have h1 : deriv (fun y : ℝ ↦ p.eval y) = fun y ↦ p.derivative.eval y :=
    _root_.funext fun y ↦ p.deriv
  rw [Function.iterate_succ_apply', Function.iterate_one, h1, p.derivative.deriv,
    Function.iterate_succ_apply', Function.iterate_one]

/-- On `[1, ∞)`, the `n`-th Chebyshev polynomial of the second kind satisfies
`(n + 1 : ℝ) ≤ (U ℝ n).eval x`. -/
theorem eval_U_ge_nat_succ_of_one_le (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (n + 1 : ℝ) ≤ (U ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hrec : U ℝ (m + 1 : ℕ) = X * U ℝ (m : ℕ) + T ℝ (m + 1 : ℕ) := by
      have h := U_eq_X_mul_U_add_T ℝ (m : ℤ)
      norm_cast at h ⊢
    rw [hrec, eval_add, eval_mul, eval_X]
    have hT : 1 ≤ (T ℝ ((m : ℤ) + 1)).eval x := one_le_eval_T_real ((m : ℤ) + 1) hx
    have hmul : (m + 1 : ℝ) ≤ x * (U ℝ m).eval x := by
      calc
        (m + 1 : ℝ) = 1 * (m + 1 : ℝ) := (one_mul _).symm
        _ ≤ x * (U ℝ m).eval x := mul_le_mul hx ih (by positivity) (by linarith)
    push_cast
    linarith

private lemma derivative_T_succ_eq (k : ℕ) :
    (T ℝ (k + 1 : ℕ)).derivative = ((k + 1 : ℕ) : ℝ[X]) * U ℝ (k : ℕ) := by
  have h := T_derivative_eq_U (R := ℝ) (k + 1 : ℕ)
  simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h

private lemma derivative_eval_U_nonneg_of_one_le (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ (U ℝ n).derivative.eval x := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hrec : U ℝ (m + 1 : ℕ) = X * U ℝ (m : ℕ) + T ℝ (m + 1 : ℕ) := by
      have h := U_eq_X_mul_U_add_T ℝ (m : ℤ)
      norm_cast at h ⊢
    have hderiv :
        (U ℝ (m + 1 : ℕ)).derivative =
          ((m + 2 : ℕ) : ℝ[X]) * U ℝ (m : ℕ) + X * (U ℝ (m : ℕ)).derivative := by
      rw [hrec, derivative_add, derivative_mul, derivative_X, one_mul, derivative_T_succ_eq]
      push_cast
      ring
    rw [hderiv, eval_add, eval_mul, eval_natCast, eval_mul, eval_X]
    have hU : 0 ≤ (U ℝ m).eval x := by
      have := eval_U_ge_nat_succ_of_one_le m hx
      linarith
    nlinarith

private lemma derivative_eval_U_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 1 ≤ x) :
    0 < (U ℝ n).derivative.eval x := by
  cases n with
  | zero => omega
  | succ m =>
    have hrec : U ℝ (m + 1 : ℕ) = X * U ℝ (m : ℕ) + T ℝ (m + 1 : ℕ) := by
      have h := U_eq_X_mul_U_add_T ℝ (m : ℤ)
      norm_cast at h ⊢
    have hderiv :
        (U ℝ (m + 1 : ℕ)).derivative =
          ((m + 2 : ℕ) : ℝ[X]) * U ℝ (m : ℕ) + X * (U ℝ (m : ℕ)).derivative := by
      rw [hrec, derivative_add, derivative_mul, derivative_X, one_mul, derivative_T_succ_eq]
      push_cast
      ring
    rw [hderiv, eval_add, eval_mul, eval_natCast, eval_mul, eval_X]
    have hU : 1 ≤ (U ℝ m).eval x := by
      have := eval_U_ge_nat_succ_of_one_le m hx
      linarith
    have hUd : 0 ≤ (U ℝ m).derivative.eval x := derivative_eval_U_nonneg_of_one_le m hx
    push_cast
    nlinarith

/-- On `[1, ∞)`, `(d : ℝ) ^ 2 ≤ (T ℝ d).derivative.eval x` for `1 ≤ d`. -/
theorem derivative_eval_T_ge_sq_of_one_le {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    (d : ℝ) ^ 2 ≤ (T ℝ d).derivative.eval x := by
  cases d with
  | zero => omega
  | succ k =>
    rw [derivative_T_succ_eq, eval_mul, eval_natCast]
    have hU := eval_U_ge_nat_succ_of_one_le k hx
    push_cast at hU ⊢
    nlinarith

/-- On `[1, ∞)`, `0 < (T ℝ d).derivative.eval x` for `1 ≤ d`. -/
theorem derivative_eval_T_pos_of_one_le {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    0 < (T ℝ d).derivative.eval x := by
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  exact hd2.trans_le (derivative_eval_T_ge_sq_of_one_le hd hx)

/-- On `[1, ∞)`, `0 ≤ (derivative^[2] (T ℝ d)).eval x` for all `d : ℕ`. -/
theorem iterate_derivative_two_eval_T_nonneg_of_one_le (d : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ (derivative^[2] (T ℝ d)).eval x := by
  cases d with
  | zero => simp [Function.iterate_succ_apply']
  | succ k =>
    rw [Function.iterate_succ_apply', Function.iterate_one, derivative_T_succ_eq,
      ← C_eq_natCast, derivative_C_mul, eval_mul, eval_C]
    exact mul_nonneg (Nat.cast_nonneg _) (derivative_eval_U_nonneg_of_one_le k hx)

/-- On `[1, ∞)`, `0 < (derivative^[2] (T ℝ d)).eval x` for `2 ≤ d`. -/
theorem iterate_derivative_two_eval_T_pos_of_one_le {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    0 < (derivative^[2] (T ℝ d)).eval x := by
  cases d with
  | zero => omega
  | succ k =>
    rw [Function.iterate_succ_apply', Function.iterate_one, derivative_T_succ_eq,
      ← C_eq_natCast, derivative_C_mul, eval_mul, eval_C]
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k))
      (derivative_eval_U_pos_of_one_le (by omega) hx)

/-- For `1 ≤ d`, `x ↦ (T ℝ d).eval x` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_eval_T_Ici_one {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (fun x : ℝ ↦ (T ℝ d).eval x) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (Polynomial.differentiable (T ℝ d)).continuous.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(T ℝ d).deriv]
  exact derivative_eval_T_pos_of_one_le hd hx.le

/-- For every `d : ℕ`, `x ↦ (T ℝ d).eval x` is convex on `[1, ∞)`. -/
theorem convexOn_eval_T_Ici_one (d : ℕ) :
    ConvexOn ℝ (Set.Ici 1) (fun x : ℝ ↦ (T ℝ d).eval x) := by
  refine convexOn_of_deriv2_nonneg (convex_Ici 1)
    (Polynomial.differentiable (T ℝ d)).continuous.continuousOn
    (Polynomial.differentiable (T ℝ d)).differentiableOn ?_ ?_
  · have h1 : deriv (fun y : ℝ ↦ (T ℝ d).eval y) = fun y ↦ (T ℝ d).derivative.eval y :=
      _root_.funext fun y ↦ (T ℝ d).deriv
    rw [h1]
    exact (Polynomial.differentiable (T ℝ d).derivative).differentiableOn
  · intro x hx
    rw [interior_Ici] at hx
    rw [deriv_iterate_two_eval_eq]
    exact iterate_derivative_two_eval_T_nonneg_of_one_le d hx.le

/-- For `2 ≤ d`, `x ↦ (T ℝ d).eval x` is strictly convex on `[1, ∞)`. -/
theorem strictConvexOn_eval_T_Ici_one {d : ℕ} (hd : 2 ≤ d) :
    StrictConvexOn ℝ (Set.Ici 1) (fun x : ℝ ↦ (T ℝ d).eval x) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 1)
    (Polynomial.differentiable (T ℝ d)).continuous.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [deriv_iterate_two_eval_eq]
  exact iterate_derivative_two_eval_T_pos_of_one_le hd hx.le

/-- For `1 ≤ d`, `x ↦ (T ℝ d).eval x ^ 2` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_eval_T_sq_Ici_one {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (fun x : ℝ ↦ (T ℝ d).eval x ^ 2) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hlt : (T ℝ d).eval x < (T ℝ d).eval y := strictMonoOn_eval_T_Ici_one hd hx hy hxy
  have hx0 : 0 ≤ (T ℝ d).eval x := zero_le_one.trans (one_le_eval_T_real d hx)
  nlinarith

/-- For every `d : ℕ`, `x ↦ (T ℝ d).eval x ^ 2` is convex on `[1, ∞)`. -/
theorem convexOn_eval_T_sq_Ici_one (d : ℕ) :
    ConvexOn ℝ (Set.Ici 1) (fun x : ℝ ↦ (T ℝ d).eval x ^ 2) := by
  have heq : (fun x : ℝ ↦ (T ℝ d).eval x ^ 2) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * (T ℝ (2 * d)).eval x + (1 / 2 : ℝ) := by
    ext x
    linarith [eval_two_mul_T_sq d x]
  rw [heq]
  exact ((convexOn_eval_T_Ici_one (2 * d)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add_const _

private lemma strictConvexOn_pos_mul_add_const {s : Set ℝ} {f : ℝ → ℝ} {c b : ℝ}
    (hc : 0 < c) (hf : StrictConvexOn ℝ s f) :
    StrictConvexOn ℝ s (fun x : ℝ ↦ c * f x + b) := by
  refine ⟨hf.1, fun x hx y hy hxy a₁ a₂ ha₁ ha₂ ha ↦ ?_⟩
  have hlt := hf.2 hx hy hxy ha₁ ha₂ ha
  simp only [smul_eq_mul] at hlt ⊢
  calc
    c * f (a₁ * x + a₂ * y) + b < c * (a₁ * f x + a₂ * f y) + b := by nlinarith
    _ = a₁ * (c * f x + b) + a₂ * (c * f y + b) := by linear_combination -b * ha

/-- For `1 ≤ d`, `x ↦ (T ℝ d).eval x ^ 2` is strictly convex on `[1, ∞)`. -/
theorem strictConvexOn_eval_T_sq_Ici_one {d : ℕ} (hd : 1 ≤ d) :
    StrictConvexOn ℝ (Set.Ici 1) (fun x : ℝ ↦ (T ℝ d).eval x ^ 2) := by
  have heq : (fun x : ℝ ↦ (T ℝ d).eval x ^ 2) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * (T ℝ (2 * d)).eval x + (1 / 2 : ℝ) := by
    ext x
    linarith [eval_two_mul_T_sq d x]
  rw [heq]
  exact strictConvexOn_pos_mul_add_const (by norm_num : (0 : ℝ) < 1 / 2)
    (strictConvexOn_eval_T_Ici_one (by omega : 2 ≤ 2 * d))

private lemma neg_one_pow_mul_eval_T_eq_eval_neg (d : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ d * (T ℝ d).eval x = (T ℝ d).eval (-x) := by
  simp

private lemma strictAntiOn_comp_neg_of_strictMonoOn {f : ℝ → ℝ} {a : ℝ}
    (hf : StrictMonoOn f (Set.Ici a)) :
    StrictAntiOn (fun x : ℝ ↦ f (-x)) (Set.Iic (-a)) := by
  intro x hx y hy hxy
  have hx' : a ≤ -x := by have : x ≤ -a := Set.mem_Iic.mp hx; linarith
  have hy' : a ≤ -y := by have : y ≤ -a := Set.mem_Iic.mp hy; linarith
  exact hf hy' hx' (neg_lt_neg hxy)

private lemma convexOn_comp_neg_Iic {f : ℝ → ℝ} {a : ℝ}
    (hf : ConvexOn ℝ (Set.Ici a) f) :
    ConvexOn ℝ (Set.Iic (-a)) (fun x : ℝ ↦ f (-x)) := by
  refine ⟨convex_Iic (-a), fun x hx y hy c₁ c₂ hc₁ hc₂ hc ↦ ?_⟩
  have hx' : a ≤ -x := by have : x ≤ -a := Set.mem_Iic.mp hx; linarith
  have hy' : a ≤ -y := by have : y ≤ -a := Set.mem_Iic.mp hy; linarith
  have key := hf.2 hx' hy' hc₁ hc₂ hc
  simp only [smul_eq_mul] at key ⊢
  rw [show -(c₁ * x + c₂ * y) = c₁ * -x + c₂ * -y by ring]
  exact key

private lemma strictConvexOn_comp_neg_Iic {f : ℝ → ℝ} {a : ℝ}
    (hf : StrictConvexOn ℝ (Set.Ici a) f) :
    StrictConvexOn ℝ (Set.Iic (-a)) (fun x : ℝ ↦ f (-x)) := by
  refine ⟨convex_Iic (-a), fun x hx y hy hxy c₁ c₂ hc₁ hc₂ hc ↦ ?_⟩
  have hx' : a ≤ -x := by have : x ≤ -a := Set.mem_Iic.mp hx; linarith
  have hy' : a ≤ -y := by have : y ≤ -a := Set.mem_Iic.mp hy; linarith
  have key := hf.2 hx' hy' (neg_injective.ne hxy) hc₁ hc₂ hc
  simp only [smul_eq_mul] at key ⊢
  rw [show -(c₁ * x + c₂ * y) = c₁ * -x + c₂ * -y by ring]
  exact key

/-- For `1 ≤ d`, `x ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x` is strictly antitone on `(-∞, -1]`. -/
theorem strictAntiOn_neg_one_pow_mul_eval_T_Iic_neg_one {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (fun x : ℝ ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x) (Set.Iic (-1)) := by
  have heq : (fun x : ℝ ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x) = fun x ↦ (T ℝ d).eval (-x) :=
    _root_.funext fun x ↦ neg_one_pow_mul_eval_T_eq_eval_neg d x
  rw [heq]
  exact strictAntiOn_comp_neg_of_strictMonoOn (strictMonoOn_eval_T_Ici_one hd)

/-- For every `d : ℕ`, `x ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x` is convex on `(-∞, -1]`. -/
theorem convexOn_neg_one_pow_mul_eval_T_Iic_neg_one (d : ℕ) :
    ConvexOn ℝ (Set.Iic (-1)) (fun x : ℝ ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x) := by
  have heq : (fun x : ℝ ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x) = fun x ↦ (T ℝ d).eval (-x) :=
    _root_.funext fun x ↦ neg_one_pow_mul_eval_T_eq_eval_neg d x
  rw [heq]
  exact convexOn_comp_neg_Iic (convexOn_eval_T_Ici_one d)

/-- For `2 ≤ d`, `x ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x` is strictly convex on `(-∞, -1]`. -/
theorem strictConvexOn_neg_one_pow_mul_eval_T_Iic_neg_one {d : ℕ} (hd : 2 ≤ d) :
    StrictConvexOn ℝ (Set.Iic (-1)) (fun x : ℝ ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x) := by
  have heq : (fun x : ℝ ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x) = fun x ↦ (T ℝ d).eval (-x) :=
    _root_.funext fun x ↦ neg_one_pow_mul_eval_T_eq_eval_neg d x
  rw [heq]
  exact strictConvexOn_comp_neg_Iic (strictConvexOn_eval_T_Ici_one hd)

private lemma eval_T_sq_eq_eval_neg_sq (d : ℕ) (x : ℝ) :
    (T ℝ d).eval x ^ 2 = (T ℝ d).eval (-x) ^ 2 := by
  rw [← neg_one_pow_mul_eval_T_eq_eval_neg d x, mul_pow, ← pow_mul, mul_comm d 2,
    (even_two_mul d).neg_one_pow, one_mul]

/-- For `1 ≤ d`, `x ↦ (T ℝ d).eval x ^ 2` is strictly antitone on `(-∞, -1]`. -/
theorem strictAntiOn_eval_T_sq_Iic_neg_one {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (fun x : ℝ ↦ (T ℝ d).eval x ^ 2) (Set.Iic (-1)) := by
  have heq : (fun x : ℝ ↦ (T ℝ d).eval x ^ 2) = fun x ↦ (T ℝ d).eval (-x) ^ 2 :=
    _root_.funext (eval_T_sq_eq_eval_neg_sq d)
  rw [heq]
  exact strictAntiOn_comp_neg_of_strictMonoOn (strictMonoOn_eval_T_sq_Ici_one hd)

/-- For every `d : ℕ`, `x ↦ (T ℝ d).eval x ^ 2` is convex on `(-∞, -1]`. -/
theorem convexOn_eval_T_sq_Iic_neg_one (d : ℕ) :
    ConvexOn ℝ (Set.Iic (-1)) (fun x : ℝ ↦ (T ℝ d).eval x ^ 2) := by
  have heq : (fun x : ℝ ↦ (T ℝ d).eval x ^ 2) = fun x ↦ (T ℝ d).eval (-x) ^ 2 :=
    _root_.funext (eval_T_sq_eq_eval_neg_sq d)
  rw [heq]
  exact convexOn_comp_neg_Iic (convexOn_eval_T_sq_Ici_one d)

/-- For `1 ≤ d`, `x ↦ (T ℝ d).eval x ^ 2` is strictly convex on `(-∞, -1]`. -/
theorem strictConvexOn_eval_T_sq_Iic_neg_one {d : ℕ} (hd : 1 ≤ d) :
    StrictConvexOn ℝ (Set.Iic (-1)) (fun x : ℝ ↦ (T ℝ d).eval x ^ 2) := by
  have heq : (fun x : ℝ ↦ (T ℝ d).eval x ^ 2) = fun x ↦ (T ℝ d).eval (-x) ^ 2 :=
    _root_.funext (eval_T_sq_eq_eval_neg_sq d)
  rw [heq]
  exact strictConvexOn_comp_neg_Iic (strictConvexOn_eval_T_sq_Ici_one hd)

/-- For `1 ≤ d` and `1 ≤ x`, `deriv (fun y ↦ (T ℝ d).eval y ^ 2) x > 0`. -/
theorem deriv_eval_T_sq_pos_of_one_le {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    0 < deriv (fun y : ℝ ↦ (T ℝ d).eval y ^ 2) x := by
  have hd_eq : deriv (fun y : ℝ ↦ (T ℝ d).eval y ^ 2) x =
      2 * (T ℝ d).eval x * (T ℝ d).derivative.eval x := by
    have hpow : (fun y : ℝ ↦ (T ℝ d).eval y ^ 2) = fun y ↦ (T ℝ d ^ 2).eval y := by
      ext y; simp
    rw [hpow, Polynomial.deriv, sq, derivative_mul, eval_add, eval_mul, eval_mul]
    ring
  rw [hd_eq]
  have hT : 1 ≤ (T ℝ d).eval x := one_le_eval_T_real d hx
  have hTd : 0 < (T ℝ d).derivative.eval x := derivative_eval_T_pos_of_one_le hd hx
  nlinarith

private lemma neg_one_pow_mul_derivative_eval_T_eq (d : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ d * (T ℝ d).derivative.eval x = -(T ℝ d).derivative.eval (-x) := by
  have hneg := iterate_derivative_T_eval_neg d 1 (-x)
  rw [Function.iterate_one, neg_neg] at hneg
  have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ (d + 1) = -1 := by
    rw [← pow_add, show d + (d + 1) = 2 * d + 1 by omega, pow_succ,
      (even_two_mul d).neg_one_pow, one_mul]
  calc
    (-1 : ℝ) ^ d * (T ℝ d).derivative.eval x
        = (-1 : ℝ) ^ d * ((-1 : ℝ) ^ (d + 1) * (T ℝ d).derivative.eval (-x)) := by
            rw [hneg]
    _ = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ (d + 1)) * (T ℝ d).derivative.eval (-x) := by ring
    _ = -(T ℝ d).derivative.eval (-x) := by rw [hsq, neg_one_mul]

private lemma neg_one_pow_mul_iterate_derivative_two_eval_T_eq (d : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ d * (derivative^[2] (T ℝ d)).eval x = (derivative^[2] (T ℝ d)).eval (-x) := by
  have hneg2 := iterate_derivative_T_eval_neg d 2 (-x)
  rw [neg_neg] at hneg2
  have hsq : (-1 : ℝ) ^ (d + 2) = (-1 : ℝ) ^ d := by
    rw [pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
  have hsq2 : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
    rw [← pow_add, ← two_mul, (even_two_mul d).neg_one_pow]
  rw [hsq] at hneg2
  calc
    (-1 : ℝ) ^ d * (derivative^[2] (T ℝ d)).eval x
        = (-1 : ℝ) ^ d * ((-1 : ℝ) ^ d * (derivative^[2] (T ℝ d)).eval (-x)) := by
            rw [hneg2]
    _ = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) * (derivative^[2] (T ℝ d)).eval (-x) := by ring
    _ = (derivative^[2] (T ℝ d)).eval (-x) := by rw [hsq2, one_mul]

/-- For `1 ≤ d` and `x ≤ -1`, `(-1 : ℝ) ^ d * (T ℝ d).derivative.eval x < 0`. -/
theorem neg_one_pow_mul_derivative_eval_T_neg_of_le_neg_one {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (hx : x ≤ -1) :
    (-1 : ℝ) ^ d * (T ℝ d).derivative.eval x < 0 := by
  rw [neg_one_pow_mul_derivative_eval_T_eq]
  linarith [derivative_eval_T_pos_of_one_le hd (by linarith : 1 ≤ -x)]

/-- For `1 ≤ d` and `x ≤ -1`, `deriv (fun y ↦ (T ℝ d).eval y ^ 2) x < 0`. -/
theorem deriv_eval_T_sq_neg_of_le_neg_one {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ≤ -1) :
    deriv (fun y : ℝ ↦ (T ℝ d).eval y ^ 2) x < 0 := by
  have hpow : (fun y : ℝ ↦ (T ℝ d).eval y ^ 2) = fun y ↦ (T ℝ d ^ 2).eval y := by
    ext y; simp
  have hd_eq : deriv (fun y : ℝ ↦ (T ℝ d).eval y ^ 2) x =
      2 * ((-1 : ℝ) ^ d * (T ℝ d).eval x) * ((-1 : ℝ) ^ d * (T ℝ d).derivative.eval x) := by
    rw [hpow, Polynomial.deriv, sq, derivative_mul, eval_add, eval_mul, eval_mul]
    have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
      rw [← pow_add, ← two_mul, (even_two_mul d).neg_one_pow]
    linear_combination -2 * (T ℝ d).eval x * (T ℝ d).derivative.eval x * hsq
  rw [hd_eq]
  have hTpos : 1 ≤ (-1 : ℝ) ^ d * (T ℝ d).eval x := by
    rw [neg_one_pow_mul_eval_T_eq_eval_neg]
    exact one_le_eval_T_real d (by linarith)
  have hTdneg := neg_one_pow_mul_derivative_eval_T_neg_of_le_neg_one hd hx
  nlinarith

end ExteriorMonotonicityConvexity

/-! ### Section 4: Smallest Root, Markov Root Slope, and Quotient Convexity -/

section SmallestRootAndQuotient

/-- The smallest real root of the `d`-th Chebyshev polynomial `T ℝ d` for `d ≥ 1`, given by
`cos ((2 * d - 1) * π / (2 * d))` (and guarded to `0` at `d = 0`). -/
noncomputable def chebyshevSmallestRoot (d : ℕ) : ℝ :=
  if d = 0 then 0 else Real.cos ((2 * (d : ℝ) - 1) * Real.pi / (2 * (d : ℝ)))

/-- Definitional expansion of `chebyshevSmallestRoot`. -/
theorem chebyshevSmallestRoot_def (d : ℕ) :
    chebyshevSmallestRoot d =
      if d = 0 then 0 else Real.cos ((2 * (d : ℝ) - 1) * Real.pi / (2 * (d : ℝ))) :=
  rfl

/-- At `d = 0`, `chebyshevSmallestRoot 0` is guarded to `0`. -/
@[simp, grind =]
theorem chebyshevSmallestRoot_zero : chebyshevSmallestRoot 0 = 0 := by
  simp [chebyshevSmallestRoot_def]

/-- For `1 ≤ d`, `chebyshevSmallestRoot d = cos ((2 * d - 1) * π / (2 * d))`. -/
theorem chebyshevSmallestRoot_pos_deg {d : ℕ} (hd : 1 ≤ d) :
    chebyshevSmallestRoot d = Real.cos ((2 * (d : ℝ) - 1) * Real.pi / (2 * (d : ℝ))) := by
  simp [chebyshevSmallestRoot_def, Nat.ne_of_gt hd]

/-- For `d = 1`, `chebyshevSmallestRoot 1 = 0`. -/
@[simp, grind =]
theorem chebyshevSmallestRoot_one : chebyshevSmallestRoot 1 = 0 := by
  rw [chebyshevSmallestRoot_pos_deg le_rfl]
  norm_num [Real.cos_pi_div_two]

/-- Reflected cosine expression `chebyshevSmallestRoot d = -cos (π / (2 * d))` for `1 ≤ d`. -/
theorem chebyshevSmallestRoot_eq_neg_cos {d : ℕ} (hd : 1 ≤ d) :
    chebyshevSmallestRoot d = -Real.cos (Real.pi / (2 * (d : ℝ))) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chebyshevSmallestRoot_pos_deg hd,
    show (2 * (d : ℝ) - 1) * Real.pi / (2 * (d : ℝ)) = Real.pi - Real.pi / (2 * (d : ℝ)) by
      field_simp [hd0],
    Real.cos_pi_sub]

/-- For `1 ≤ d`, `-1 < chebyshevSmallestRoot d`. -/
theorem neg_one_lt_chebyshevSmallestRoot {d : ℕ} (hd : 1 ≤ d) :
    -1 < chebyshevSmallestRoot d := by
  rw [chebyshevSmallestRoot_eq_neg_cos hd]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have harg_pos : 0 < Real.pi / (2 * (d : ℝ)) := by positivity
  have harg_le : Real.pi / (2 * (d : ℝ)) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd])
  have hcos_lt : Real.cos (Real.pi / (2 * (d : ℝ))) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨harg_pos.le, harg_le⟩ harg_pos
  linarith

/-- For `1 ≤ d`, `chebyshevSmallestRoot d ≤ 0` (in particular `< 1`). -/
theorem chebyshevSmallestRoot_nonpos {d : ℕ} (hd : 1 ≤ d) :
    chebyshevSmallestRoot d ≤ 0 := by
  rw [chebyshevSmallestRoot_eq_neg_cos hd]
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have harg_pos : 0 ≤ Real.pi / (2 * (d : ℝ)) := by positivity
  have harg_le : Real.pi / (2 * (d : ℝ)) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by linarith)
  have hcos_nn : 0 ≤ Real.cos (Real.pi / (2 * (d : ℝ))) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, harg_le⟩
  linarith

/-- For `1 ≤ d`, `chebyshevSmallestRoot d < 1`. -/
theorem chebyshevSmallestRoot_lt_one {d : ℕ} (hd : 1 ≤ d) :
    chebyshevSmallestRoot d < 1 :=
  (chebyshevSmallestRoot_nonpos hd).trans_lt zero_lt_one

/-- For `1 ≤ d`, `chebyshevSmallestRoot d` is a root of `T ℝ d`. -/
theorem isRoot_chebyshevSmallestRoot {d : ℕ} (hd : 1 ≤ d) :
    (T ℝ d).IsRoot (chebyshevSmallestRoot d) := by
  rw [Polynomial.IsRoot, chebyshevSmallestRoot_pos_deg hd, T_real_cos]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (d : ℤ) * ((2 * (d : ℝ) - 1) * Real.pi / (2 * (d : ℝ))) =
      (d : ℝ) * Real.pi - Real.pi / 2 := by
    push_cast
    field_simp [hd0]
  rw [harg, Real.cos_sub_pi_div_two, Real.sin_nat_mul_pi]

/-- For `1 ≤ d`, `chebyshevSmallestRoot d` is the least real root of `T ℝ d`. -/
theorem isLeast_roots_T_real {d : ℕ} (hd : 1 ≤ d) :
    IsLeast {x : ℝ | (T ℝ d).IsRoot x} (chebyshevSmallestRoot d) := by
  refine ⟨isRoot_chebyshevSmallestRoot hd, fun x hx ↦ ?_⟩
  rw [Set.mem_ofPred_eq, ← Polynomial.mem_roots (T_ne_zero ℝ d), roots_T_real, Finset.mem_val,
    Finset.mem_image] at hx
  rcases hx with ⟨k, hk, rfl⟩
  rw [Finset.mem_range] at hk
  rw [chebyshevSmallestRoot_pos_deg hd]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : (2 * (k : ℝ) + 1) * Real.pi / (2 * (d : ℝ)) ≤
      (2 * (d : ℝ) - 1) * Real.pi / (2 * (d : ℝ)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hkd : (k : ℝ) + 1 ≤ d := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have ha1 : (2 * (k : ℝ) + 1) * Real.pi / (2 * (d : ℝ)) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hkd : (k : ℝ) + 1 ≤ d := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have ha2 : (2 * (d : ℝ) - 1) * Real.pi / (2 * (d : ℝ)) ∈ Set.Icc 0 Real.pi := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    refine ⟨div_nonneg (mul_nonneg (by linarith) Real.pi_pos.le) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  exact Real.strictAntiOn_cos.antitoneOn ha1 ha2 h1

/-- Quadratic endpoint upper bound on `chebyshevSmallestRoot d` for `1 ≤ d`:
`chebyshevSmallestRoot d ≤ -1 + Real.pi ^ 2 / (4 * (d : ℝ) ^ 2)`. -/
theorem chebyshevSmallestRoot_le {d : ℕ} (hd : 1 ≤ d) :
    chebyshevSmallestRoot d ≤ -1 + Real.pi ^ 2 / (4 * (d : ℝ) ^ 2) := by
  rw [chebyshevSmallestRoot_eq_neg_cos hd]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.pi / (2 * (d : ℝ)))
  have hdiv : (Real.pi / (2 * (d : ℝ))) ^ 2 / 2 ≤ Real.pi ^ 2 / (4 * (d : ℝ) ^ 2) := by
    have h8 : (Real.pi / (2 * (d : ℝ))) ^ 2 / 2 = Real.pi ^ 2 / (8 * (d : ℝ) ^ 2) := by ring
    rw [h8]
    apply div_le_div_of_nonneg_left (sq_nonneg Real.pi) (by positivity)
    linarith [sq_nonneg (d : ℝ)]
  linarith

/-- **Markov root slope bound**: for `1 ≤ d` and `x ∈ [chebyshevSmallestRoot d, 1]`,
`|(T ℝ d).eval x| ≤ (d : ℝ) ^ 2 * (x - chebyshevSmallestRoot d)`. -/
theorem abs_eval_T_le_sq_mul_sub_smallestRoot {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (hx : x ∈ Set.Icc (chebyshevSmallestRoot d) 1) :
    |(T ℝ d).eval x| ≤ (d : ℝ) ^ 2 * (x - chebyshevSmallestRoot d) := by
  set r : ℝ := chebyshevSmallestRoot d
  rcases eq_or_lt_of_le hx.1 with rfl | hrx
  · rw [isRoot_chebyshevSmallestRoot hd, abs_zero, sub_self, mul_zero]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ (T ℝ d).eval y)
      (fun y : ℝ ↦ (T ℝ d).derivative.eval y) hrx
      (Polynomial.differentiable (T ℝ d)).continuous.continuousOn
      (fun y _ ↦ (T ℝ d).hasDerivAt y)
    have hc_Icc : c ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(neg_one_lt_chebyshevSmallestRoot hd).le.trans hc.1.le, hc.2.le.trans hx.2⟩
    have hdeg : (T ℝ d).natDegree ≤ d := by simp [natDegree_T]
    have hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |(T ℝ d).eval u| ≤ 1 := fun u hu ↦
      abs_eval_T_real_le_one (d : ℤ) (abs_le.mpr hu)
    have hmk : |(T ℝ d).derivative.eval c| ≤ (d : ℝ) ^ 2 * 1 :=
      Polynomial.abs_eval_derivative_le_sq_mul hdeg hbnd hc_Icc
    have heval : (T ℝ d).eval x = (T ℝ d).derivative.eval c * (x - r) := by
      have hroot : (T ℝ d).eval r = 0 := isRoot_chebyshevSmallestRoot hd
      rw [hroot, sub_zero] at hslope
      exact ((eq_div_iff (sub_ne_zero.mpr hrx.ne')).mp hslope).symm
    rw [heval, abs_mul, abs_of_pos (sub_pos.mpr hrx)]
    nlinarith [mul_le_mul_of_nonneg_right hmk (sub_nonneg.mpr hrx.le)]

/-- Power-weighted Markov root slope bound: for `1 ≤ d`, `1 ≤ m`, and
`x ∈ [chebyshevSmallestRoot d, 1]`,
`|(T ℝ d).eval x| ^ m ≤ (d : ℝ) ^ 2 * (x - chebyshevSmallestRoot d)`. -/
theorem eval_T_pow_le_sq_mul_sub_smallestRoot {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Set.Icc (chebyshevSmallestRoot d) 1) :
    |(T ℝ d).eval x| ^ m ≤ (d : ℝ) ^ 2 * (x - chebyshevSmallestRoot d) := by
  have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(neg_one_lt_chebyshevSmallestRoot hd).le.trans hx.1, hx.2⟩
  have hle1 : |(T ℝ d).eval x| ≤ 1 := abs_eval_T_real_le_one (d : ℤ) (abs_le.mpr hx_Icc)
  have hpow : |(T ℝ d).eval x| ^ m ≤ |(T ℝ d).eval x| := by
    calc
      |(T ℝ d).eval x| ^ m ≤ |(T ℝ d).eval x| ^ 1 :=
        pow_le_pow_of_le_one (abs_nonneg _) hle1 hm
      _ = |(T ℝ d).eval x| := pow_one _
  exact hpow.trans (abs_eval_T_le_sq_mul_sub_smallestRoot hd hx)

private lemma neg_one_pow_mul_eval_T_eq_cos_collar {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) (chebyshevSmallestRoot d)) :
    (-1 : ℝ) ^ d * (T ℝ d).eval x = Real.cos ((d : ℝ) * (Real.pi - Real.arccos x)) := by
  have hx1 : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx.1, hx.2.trans (chebyshevSmallestRoot_lt_one hd).le⟩
  nth_rw 1 [← Real.cos_arccos hx1.1 hx1.2]
  rw [T_real_cos]
  have heq : (d : ℝ) * Real.arccos x =
      (d : ℝ) * Real.pi - (d : ℝ) * (Real.pi - Real.arccos x) := by ring
  push_cast
  rw [heq, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
  have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
    rw [← pow_add, ← two_mul, (even_two_mul d).neg_one_pow]
  calc
    (-1 : ℝ) ^ d * ((-1 : ℝ) ^ d * Real.cos ((d : ℝ) * (Real.pi - Real.arccos x)))
        = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) * Real.cos ((d : ℝ) * (Real.pi - Real.arccos x)) := by
            ring
    _ = Real.cos ((d : ℝ) * (Real.pi - Real.arccos x)) := by rw [hsq, one_mul]

private lemma collar_eval_T_pos_deriv_and_second {d : ℕ} (hd : 1 ≤ d) {y : ℝ}
    (hy1 : Real.cos (Real.pi / (2 * (d : ℝ))) < y) (hy2 : y < 1) :
    0 < (T ℝ d).derivative.eval y ∧ (2 ≤ d → 0 < (derivative^[2] (T ℝ d)).eval y) := by
  set θ : ℝ := Real.arccos y
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hy_gt_neg : -1 < y := by
    have harg_pos : 0 ≤ Real.pi / (2 * (d : ℝ)) := by positivity
    have harg_le : Real.pi / (2 * (d : ℝ)) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two
        (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd])
    have hcos_nn : 0 ≤ Real.cos (Real.pi / (2 * (d : ℝ))) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, harg_le⟩
    linarith
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hy2
  have hθ_lt : θ < Real.pi / (2 * (d : ℝ)) := by
    have hcos_lt : Real.cos (Real.pi / (2 * (d : ℝ))) < Real.cos θ := by
      rwa [Real.cos_arccos hy_gt_neg.le hy2.le]
    have hmem1 : θ ∈ Set.Icc 0 Real.pi := ⟨hθ_pos.le, Real.arccos_le_pi y⟩
    have hmem2 : Real.pi / (2 * (d : ℝ)) ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, div_le_self Real.pi_pos.le
        (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd])⟩
    exact (Real.strictAntiOn_cos.lt_iff_gt hmem2 hmem1).mp hcos_lt
  have hθ_lt_pi : θ < Real.pi :=
    hθ_lt.trans_le (div_le_self Real.pi_pos.le
      (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]))
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hdθ_pos : 0 < (d : ℝ) * θ := mul_pos hd_pos hθ_pos
  have hdθ_lt : (d : ℝ) * θ < Real.pi / 2 := by
    calc
      (d : ℝ) * θ < (d : ℝ) * (Real.pi / (2 * (d : ℝ))) := mul_lt_mul_of_pos_left hθ_lt hd_pos
      _ = Real.pi / 2 := by field_simp [hd_pos.ne']
  have hsin_dθ_pos : 0 < Real.sin ((d : ℝ) * θ) :=
    Real.sin_pos_of_pos_of_lt_pi hdθ_pos (hdθ_lt.trans (by linarith [Real.pi_pos]))
  have hT_deriv : 0 < (T ℝ d).derivative.eval y := by
    cases d with
    | zero => omega
    | succ k =>
      have hy_cos : y = Real.cos θ := (Real.cos_arccos hy_gt_neg.le hy2.le).symm
      have hU := U_real_cos θ (k : ℤ)
      rw [← hy_cos] at hU
      have hprod : (T ℝ (k + 1 : ℕ)).derivative.eval y * Real.sin θ =
          ((k + 1 : ℝ) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)) := by
        rw [derivative_T_succ_eq, eval_mul, eval_natCast, mul_assoc, hU]
        push_cast
        ring
      have hrhs_pos : 0 < (k + 1 : ℝ) * Real.sin (((k + 1 : ℕ) : ℝ) * θ) :=
        mul_pos (by positivity) hsin_dθ_pos
      exact pos_of_mul_pos_left (hprod ▸ hrhs_pos) hsin_pos.le
  refine ⟨hT_deriv, fun hd2 ↦ ?_⟩
  let g : ℝ → ℝ := fun φ ↦ Real.cos φ * Real.sin ((d : ℝ) * φ) -
      (d : ℝ) * (Real.cos ((d : ℝ) * φ) * Real.sin φ)
  have hg_deriv : ∀ φ : ℝ, HasDerivAt g
      (((d : ℝ) ^ 2 - 1) * Real.sin ((d : ℝ) * φ) * Real.sin φ) φ := fun φ ↦ by
    have h1 := (Real.hasDerivAt_cos φ).mul
      ((Real.hasDerivAt_sin ((d : ℝ) * φ)).comp φ ((hasDerivAt_id φ).const_mul (d : ℝ)))
    have h2 := ((Real.hasDerivAt_cos ((d : ℝ) * φ)).comp φ
      ((hasDerivAt_id φ).const_mul (d : ℝ))).mul (Real.hasDerivAt_sin φ)
    have hsub := h1.sub (h2.const_mul (d : ℝ))
    have heq_g : (Real.cos * (Real.sin ∘ fun x : ℝ ↦ (d : ℝ) * x) -
        fun y : ℝ ↦ (d : ℝ) * ((Real.cos ∘ fun x : ℝ ↦ (d : ℝ) * x) * Real.sin) y) = g := by
      ext φ'; simp [g]
    rw [heq_g] at hsub
    convert hsub using 1
    simp only [Function.comp_apply, mul_one]
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 θ) := by
    have hc : Continuous g := by fun_prop
    exact hc.continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun φ : ℝ ↦ ((d : ℝ) ^ 2 - 1) * Real.sin ((d : ℝ) * φ) * Real.sin φ)
    hθ_pos hg_cont (fun φ _ ↦ hg_deriv φ)
  have hc_lt : c < Real.pi / 2 := hc.2.trans (hθ_lt.trans_le
    (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two
      (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd])))
  have hdc_lt : (d : ℝ) * c < Real.pi / 2 := by
    calc
      (d : ℝ) * c < (d : ℝ) * θ := mul_lt_mul_of_pos_left hc.2 hd_pos
      _ < Real.pi / 2 := hdθ_lt
  have hsin_c : 0 < Real.sin c :=
    Real.sin_pos_of_pos_of_lt_pi hc.1 (hc_lt.trans (by linarith [Real.pi_pos]))
  have hsin_dc : 0 < Real.sin ((d : ℝ) * c) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hd_pos hc.1) (hdc_lt.trans (by linarith [Real.pi_pos]))
  have hd2_sub : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by
    have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    nlinarith
  have hg_pos : 0 < g θ := by
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero] at hslope
    have hd_slope_pos : 0 < ((d : ℝ) ^ 2 - 1) * Real.sin ((d : ℝ) * c) * Real.sin c :=
      mul_pos (mul_pos hd2_sub hsin_dc) hsin_c
    have hdiv_pos : 0 < g θ / θ := hslope ▸ hd_slope_pos
    exact (div_pos_iff_of_pos_right hθ_pos).mp hdiv_pos
  have hy_cos : y = Real.cos θ := (Real.cos_arccos hy_gt_neg.le hy2.le).symm
  have hode := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) (d : ℤ) 0 y
  simp only [Function.iterate_zero_apply, Function.iterate_one, Nat.cast_zero, mul_zero,
    zero_add, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hode
  have hT_cos : (T ℝ d).eval y = Real.cos ((d : ℝ) * θ) := by
    rw [hy_cos, T_real_cos]; simp
  have hTd_sin : (T ℝ d).derivative.eval y * Real.sin θ = (d : ℝ) * Real.sin ((d : ℝ) * θ) := by
    cases d with
    | zero => omega
    | succ k =>
      have hU := U_real_cos θ (k : ℤ)
      rw [← hy_cos] at hU
      rw [derivative_T_succ_eq, eval_mul, eval_natCast, mul_assoc, hU]
      push_cast
      ring
  have hmul_ode : (derivative^[2] (T ℝ d)).eval y * ((1 - y ^ 2) * Real.sin θ) =
      (d : ℝ) * g θ := by
    have h1 : (derivative^[2] (T ℝ d)).eval y * ((1 - y ^ 2) * Real.sin θ) =
        (y * (T ℝ d).derivative.eval y - (d : ℝ) ^ 2 * (T ℝ d).eval y) * Real.sin θ := by
      have h2 : (1 - y ^ 2) * (derivative^[2] (T ℝ d)).eval y =
          y * (T ℝ d).derivative.eval y - (d : ℝ) ^ 2 * (T ℝ d).eval y := by
        simpa [Function.iterate_succ_apply', Function.iterate_one] using hode
      calc
        (derivative^[2] (T ℝ d)).eval y * ((1 - y ^ 2) * Real.sin θ)
            = ((1 - y ^ 2) * (derivative^[2] (T ℝ d)).eval y) * Real.sin θ := by ring
        _ = (y * (T ℝ d).derivative.eval y - (d : ℝ) ^ 2 * (T ℝ d).eval y) * Real.sin θ := by
            rw [h2]
    rw [h1, sub_mul, mul_assoc y, hTd_sin, hT_cos, hy_cos]
    dsimp [g]
    ring
  have h1y2 : 0 < 1 - y ^ 2 := by nlinarith
  have hrhs : 0 < (d : ℝ) * g θ := mul_pos hd_pos hg_pos
  exact pos_of_mul_pos_left (hmul_ode ▸ hrhs) (mul_nonneg h1y2.le hsin_pos.le)

private lemma neg_one_pow_mul_eval_T_pos_and_derivs_of_lt {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (hx : x < chebyshevSmallestRoot d) :
    0 < (-1 : ℝ) ^ d * (T ℝ d).eval x ∧
      (-1 : ℝ) ^ d * (T ℝ d).derivative.eval x < 0 ∧
      (2 ≤ d → 0 < (-1 : ℝ) ^ d * (derivative^[2] (T ℝ d)).eval x) := by
  have hy_gt : Real.cos (Real.pi / (2 * (d : ℝ))) < -x := by
    rw [← neg_neg (Real.cos _), ← chebyshevSmallestRoot_eq_neg_cos hd]
    linarith
  have hpos_T : 0 < (-1 : ℝ) ^ d * (T ℝ d).eval x := by
    rcases le_or_gt (-1 : ℝ) x with hx_ge | hx_lt
    · rw [neg_one_pow_mul_eval_T_eq_cos_collar hd ⟨hx_ge, hx.le⟩]
      have harc_gt : Real.arccos (chebyshevSmallestRoot d) < Real.arccos x :=
        Real.strictAntiOn_arccos ⟨hx_ge, (hx.trans (chebyshevSmallestRoot_lt_one hd)).le⟩
          ⟨(neg_one_lt_chebyshevSmallestRoot hd).le, (chebyshevSmallestRoot_lt_one hd).le⟩ hx
      have harc_sm : Real.arccos (chebyshevSmallestRoot d) =
          (2 * (d : ℝ) - 1) * Real.pi / (2 * (d : ℝ)) := by
        rw [chebyshevSmallestRoot_pos_deg hd, Real.arccos_cos]
        · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
          exact div_nonneg (mul_nonneg (by linarith) Real.pi_pos.le) (by positivity)
        · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Real.pi_pos]
      have harg_lt : (d : ℝ) * (Real.pi - Real.arccos x) < Real.pi / 2 := by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        have hsub : Real.pi - Real.arccos x < Real.pi / (2 * (d : ℝ)) := by
          rw [harc_sm] at harc_gt
          have heq : Real.pi - (2 * (d : ℝ) - 1) * Real.pi / (2 * (d : ℝ)) =
              Real.pi / (2 * (d : ℝ)) := by
            field_simp [hd_pos.ne']; ring
          linarith
        calc
          (d : ℝ) * (Real.pi - Real.arccos x) < (d : ℝ) * (Real.pi / (2 * (d : ℝ))) :=
            mul_lt_mul_of_pos_left hsub hd_pos
          _ = Real.pi / 2 := by field_simp [hd_pos.ne']
      have harg_pos : 0 ≤ (d : ℝ) * (Real.pi - Real.arccos x) := by
        have := Real.arccos_le_pi x
        positivity
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩
    · rw [neg_one_pow_mul_eval_T_eq_eval_neg]
      exact zero_lt_one.trans (one_lt_eval_T_real (by omega) (by linarith))
  rcases le_or_gt 1 (-x) with hy1 | hy1
  · refine ⟨hpos_T, neg_one_pow_mul_derivative_eval_T_neg_of_le_neg_one hd (by linarith), ?_⟩
    intro hd2
    rw [neg_one_pow_mul_iterate_derivative_two_eval_T_eq]
    exact iterate_derivative_two_eval_T_pos_of_one_le hd2 hy1
  · obtain ⟨hTd_pos, hTd2_pos⟩ := collar_eval_T_pos_deriv_and_second hd hy_gt hy1
    have hTd_neg : (-1 : ℝ) ^ d * (T ℝ d).derivative.eval x < 0 := by
      rw [neg_one_pow_mul_derivative_eval_T_eq]
      linarith
    refine ⟨hpos_T, hTd_neg, fun hd2 ↦ ?_⟩
    rw [neg_one_pow_mul_iterate_derivative_two_eval_T_eq]
    exact hTd2_pos hd2

/-- For `1 ≤ d` and `x < chebyshevSmallestRoot d`, `0 < (T ℝ d).eval x ^ 2`. -/
theorem eval_T_sq_pos_of_lt_smallestRoot {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (hx : x < chebyshevSmallestRoot d) :
    0 < (T ℝ d).eval x ^ 2 := by
  have hpos := (neg_one_pow_mul_eval_T_pos_and_derivs_of_lt hd hx).1
  have hsq : (T ℝ d).eval x ^ 2 = ((-1 : ℝ) ^ d * (T ℝ d).eval x) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm d 2, (even_two_mul d).neg_one_pow, one_mul]
  rw [hsq]
  positivity

/-- For `1 ≤ d`, `x ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x` is strictly antitone on
`(-∞, chebyshevSmallestRoot d]`. -/
theorem strictAntiOn_neg_one_pow_mul_eval_T_Iic_smallestRoot {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (fun x : ℝ ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x)
      (Set.Iic (chebyshevSmallestRoot d)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _)
    (continuousOn_const.mul (Polynomial.differentiable (T ℝ d)).continuous.continuousOn) ?_
  intro x hx
  rw [interior_Iic] at hx
  have hd_eq : deriv (fun y : ℝ ↦ (-1 : ℝ) ^ d * (T ℝ d).eval y) x =
      (-1 : ℝ) ^ d * (T ℝ d).derivative.eval x := by
    simp [Polynomial.deriv]
  rw [hd_eq]
  exact (neg_one_pow_mul_eval_T_pos_and_derivs_of_lt hd hx).2.1

/-- For `1 ≤ d`, `x ↦ (T ℝ d).eval x ^ 2` is strictly antitone on
`(-∞, chebyshevSmallestRoot d]`. -/
theorem strictAntiOn_eval_T_sq_Iic_smallestRoot {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (fun x : ℝ ↦ (T ℝ d).eval x ^ 2) (Set.Iic (chebyshevSmallestRoot d)) := by
  intro x hx y hy hxy
  have hanti := strictAntiOn_neg_one_pow_mul_eval_T_Iic_smallestRoot hd hx hy hxy
  have hy_nn : 0 ≤ (-1 : ℝ) ^ d * (T ℝ d).eval y := by
    rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with rfl | hlt
    · rw [isRoot_chebyshevSmallestRoot hd, mul_zero]
    · exact (neg_one_pow_mul_eval_T_pos_and_derivs_of_lt hd hlt).1.le
  have hsq_x : (T ℝ d).eval x ^ 2 = ((-1 : ℝ) ^ d * (T ℝ d).eval x) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm d 2, (even_two_mul d).neg_one_pow, one_mul]
  have hsq_y : (T ℝ d).eval y ^ 2 = ((-1 : ℝ) ^ d * (T ℝ d).eval y) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm d 2, (even_two_mul d).neg_one_pow, one_mul]
  dsimp only at hanti ⊢
  rw [hsq_x, hsq_y]
  nlinarith

private lemma deriv_neg_one_pow_mul_eval_T_eq (d : ℕ) :
    deriv (fun y : ℝ ↦ (-1 : ℝ) ^ d * (T ℝ d).eval y) =
      fun y ↦ (-1 : ℝ) ^ d * (T ℝ d).derivative.eval y :=
  _root_.funext fun y ↦ (((T ℝ d).hasDerivAt y).const_mul ((-1 : ℝ) ^ d)).deriv

private lemma deriv_iterate_two_neg_one_pow_mul_eval_T_eq (d : ℕ) (x : ℝ) :
    deriv^[2] (fun y : ℝ ↦ (-1 : ℝ) ^ d * (T ℝ d).eval y) x =
      (-1 : ℝ) ^ d * (derivative^[2] (T ℝ d)).eval x := by
  rw [Function.iterate_succ_apply', Function.iterate_one, deriv_neg_one_pow_mul_eval_T_eq]
  have hd_at := ((T ℝ d).derivative.hasDerivAt x).const_mul ((-1 : ℝ) ^ d)
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact hd_at.deriv

/-- For every `d : ℕ`, `x ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x` is convex on
`(-∞, chebyshevSmallestRoot d]`. -/
theorem convexOn_neg_one_pow_mul_eval_T_Iic_smallestRoot (d : ℕ) :
    ConvexOn ℝ (Set.Iic (chebyshevSmallestRoot d))
      (fun x : ℝ ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x) := by
  refine convexOn_of_deriv2_nonneg (convex_Iic _)
    (continuousOn_const.mul (Polynomial.differentiable (T ℝ d)).continuous.continuousOn)
    ((differentiable_const _).mul (Polynomial.differentiable (T ℝ d))).differentiableOn ?_ ?_
  · rw [deriv_neg_one_pow_mul_eval_T_eq]
    exact ((differentiable_const _).mul
      (Polynomial.differentiable (T ℝ d).derivative)).differentiableOn
  · intro x hx
    rw [interior_Iic] at hx
    rw [deriv_iterate_two_neg_one_pow_mul_eval_T_eq]
    rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
    · obtain rfl : d = 0 := by omega
      simp [Function.iterate_succ_apply']
    · simp [Function.iterate_succ_apply']
    · exact (neg_one_pow_mul_eval_T_pos_and_derivs_of_lt (by omega) hx).2.2 hd2 |>.le

/-- For `2 ≤ d`, `x ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x` is strictly convex on
`(-∞, chebyshevSmallestRoot d]`. -/
theorem strictConvexOn_neg_one_pow_mul_eval_T_Iic_smallestRoot {d : ℕ} (hd : 2 ≤ d) :
    StrictConvexOn ℝ (Set.Iic (chebyshevSmallestRoot d))
      (fun x : ℝ ↦ (-1 : ℝ) ^ d * (T ℝ d).eval x) := by
  refine strictConvexOn_of_deriv2_pos (convex_Iic _)
    (continuousOn_const.mul (Polynomial.differentiable (T ℝ d)).continuous.continuousOn) ?_
  intro x hx
  rw [interior_Iic] at hx
  rw [deriv_iterate_two_neg_one_pow_mul_eval_T_eq]
  exact (neg_one_pow_mul_eval_T_pos_and_derivs_of_lt (by omega) hx).2.2 hd

/-- For `1 ≤ d`, `2 ≤ m`, and `Even m`, `x ↦ (T ℝ d).eval x ^ m` is strictly convex on
`(-∞, chebyshevSmallestRoot d]`. -/
theorem strictConvexOn_eval_T_pow_Iic_smallestRoot {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hme : Even m) :
    StrictConvexOn ℝ (Set.Iic (chebyshevSmallestRoot d)) (fun x : ℝ ↦ (T ℝ d).eval x ^ m) := by
  let f : ℝ → ℝ := fun y ↦ (-1 : ℝ) ^ d * (T ℝ d).eval y
  have heq : (fun x : ℝ ↦ (T ℝ d).eval x ^ m) = fun x ↦ f x ^ m := by
    ext x
    dsimp [f]
    rw [mul_pow, ← pow_mul, mul_comm d m, pow_mul, hme.neg_one_pow, one_pow, one_mul]
  rw [heq]
  refine strictConvexOn_of_deriv2_pos (convex_Iic _)
    ((continuousOn_const.mul
      (Polynomial.differentiable (T ℝ d)).continuous.continuousOn).pow m) ?_
  intro x hx
  rw [interior_Iic] at hx
  have hf_deriv : ∀ y : ℝ, HasDerivAt f ((-1 : ℝ) ^ d * (T ℝ d).derivative.eval y) y := fun y ↦
    ((T ℝ d).hasDerivAt y).const_mul ((-1 : ℝ) ^ d)
  have hf'_deriv : ∀ y : ℝ, HasDerivAt (fun z ↦ (-1 : ℝ) ^ d * (T ℝ d).derivative.eval z)
      ((-1 : ℝ) ^ d * (derivative^[2] (T ℝ d)).eval y) y := fun y ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact ((T ℝ d).derivative.hasDerivAt y).const_mul ((-1 : ℝ) ^ d)
  have h1 : deriv (fun y : ℝ ↦ f y ^ m) =
      fun y ↦ (m : ℝ) * f y ^ (m - 1) * ((-1 : ℝ) ^ d * (T ℝ d).derivative.eval y) := by
    ext y
    have hpow := (hf_deriv y).fun_pow m
    simpa [mul_assoc] using hpow.deriv
  have h2_has : HasDerivAt
      (fun y : ℝ ↦ (m : ℝ) * f y ^ (m - 1) * ((-1 : ℝ) ^ d * (T ℝ d).derivative.eval y))
      ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * f x ^ (m - 2) *
          ((-1 : ℝ) ^ d * (T ℝ d).derivative.eval x) ^ 2 +
        (m : ℝ) * f x ^ (m - 1) * ((-1 : ℝ) ^ d * (derivative^[2] (T ℝ d)).eval x)) x := by
    have hpow := ((hf_deriv x).fun_pow (m - 1)).const_mul (m : ℝ)
    have hmul := hpow.fun_mul (hf'_deriv x)
    convert hmul using 1
    have hm2 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [show m - 1 - 1 = m - 2 by omega, hm2]
    ring
  rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2_has.deriv]
  obtain ⟨hf_pos, hf'_neg, hf''_pos⟩ := neg_one_pow_mul_eval_T_pos_and_derivs_of_lt hd hx
  have hf''_nn : 0 ≤ (-1 : ℝ) ^ d * (derivative^[2] (T ℝ d)).eval x := by
    rcases eq_or_lt_of_le hd with rfl | hd2
    · simp [Function.iterate_succ_apply']
    · exact (hf''_pos hd2).le
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hsq_pos : 0 < ((-1 : ℝ) ^ d * (T ℝ d).derivative.eval x) ^ 2 := sq_pos_of_ne_zero hf'_neg.ne
  have hpow2_pos : 0 < f x ^ (m - 2) := pow_pos hf_pos (m - 2)
  have hpow1_pos : 0 < f x ^ (m - 1) := pow_pos hf_pos (m - 1)
  have hterm1 : 0 < (m : ℝ) * ((m - 1 : ℕ) : ℝ) * f x ^ (m - 2) *
      ((-1 : ℝ) ^ d * (T ℝ d).derivative.eval x) ^ 2 :=
    mul_pos (mul_pos (mul_pos hm_pos hm1_pos) hpow2_pos) hsq_pos
  have hterm2 : 0 ≤ (m : ℝ) * f x ^ (m - 1) * ((-1 : ℝ) ^ d * (derivative^[2] (T ℝ d)).eval x) :=
    mul_nonneg (mul_nonneg hm_pos.le hpow1_pos.le) hf''_nn
  linarith

/-- For `1 ≤ d`, `Even m`, and `x < chebyshevSmallestRoot d`,
`(T ℝ d).eval x ^ m / (x - chebyshevSmallestRoot d) < 0`. -/
theorem eval_T_pow_div_sub_smallestRoot_neg {d m : ℕ} (hd : 1 ≤ d) (hme : Even m) {x : ℝ}
    (hx : x < chebyshevSmallestRoot d) :
    (T ℝ d).eval x ^ m / (x - chebyshevSmallestRoot d) < 0 := by
  have hpos_sq := eval_T_sq_pos_of_lt_smallestRoot hd hx
  rcases hme with ⟨k, rfl⟩
  have hnum_pos : 0 < (T ℝ d).eval x ^ (k + k) := by
    rw [← two_mul, pow_mul]
    exact pow_pos hpos_sq k
  exact div_neg_of_pos_of_neg hnum_pos (sub_neg.mpr hx)

/-- For `1 ≤ d`, `2 ≤ m`, and `Even m`, the root-quotient function
`x ↦ (T ℝ d).eval x ^ m / (x - chebyshevSmallestRoot d)` is strictly increasing on
`(-∞, chebyshevSmallestRoot d)`. -/
theorem strictMonoOn_eval_T_pow_div_sub_smallestRoot {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hme : Even m) :
    StrictMonoOn (fun x : ℝ ↦ (T ℝ d).eval x ^ m / (x - chebyshevSmallestRoot d))
      (Set.Iio (chebyshevSmallestRoot d)) := by
  intro x hx y hy hxy
  have hconv := strictConvexOn_eval_T_pow_Iic_smallestRoot hd hm hme
  have hsec := StrictConvexOn.secant_strict_mono hconv (Set.mem_Iic.mpr le_rfl)
    (Set.mem_Iic.mpr (Set.mem_Iio.mp hx).le) (Set.mem_Iic.mpr (Set.mem_Iio.mp hy).le)
    (Set.mem_Iio.mp hx).ne (Set.mem_Iio.mp hy).ne hxy
  have hroot : (T ℝ d).eval (chebyshevSmallestRoot d) ^ m = 0 := by
    rw [isRoot_chebyshevSmallestRoot hd, zero_pow (by omega)]
  simpa [hroot] using hsec

end SmallestRootAndQuotient

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Interior sharpness witness in `(-1, 1)`: exterior `T_d^2 ≥ 1` fails at `d = 1, x = 0`
(`(T ℝ 1).eval 0 ^ 2 = 0 < 1`), and the Rivlin square-root formula fails at `d = 2, x = 0` because
`Real.sqrt` clamps negative arguments to `0`. -/
theorem eval_T_interior_sharpness_witness :
    (T ℝ 1).eval 0 ^ 2 = 0 ∧ (T ℝ 1).eval 0 ^ 2 < 1 ∧
      (T ℝ 2).eval 0 = -1 ∧
      ((0 - √((0 : ℝ) ^ 2 - 1)) ^ 2 + (0 + √((0 : ℝ) ^ 2 - 1)) ^ 2) / 2 = 0 := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simp [T_two]
  · norm_num [Real.sqrt_eq_zero_of_nonpos]

/-- Concrete evaluation and smallest-root witness for `T_2` and `chebyshevSmallestRoot`. -/
theorem chebyshevExterior_concrete_witness :
    chebyshevSmallestRoot 1 = 0 ∧
      chebyshevSmallestRoot 2 = -√2 / 2 ∧
      (T ℝ 2).eval (chebyshevSmallestRoot 2) = 0 ∧
      (T ℝ 2).eval (-2) = 7 ∧
      2 * (T ℝ 2).eval 2 ^ 2 = (T ℝ 4).eval 2 + 1 := by
  have hsm2 : chebyshevSmallestRoot 2 = -√2 / 2 := by
    rw [chebyshevSmallestRoot_eq_neg_cos (by omega)]
    have h4 : Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by ring
    rw [h4, Real.cos_pi_div_four]
    ring
  refine ⟨chebyshevSmallestRoot_one, hsm2, isRoot_chebyshevSmallestRoot (by omega), ?_, ?_⟩
  · norm_num [T_two]
  · exact eval_two_mul_T_sq 2 2

/-- Hypothesis-sharpness witnesses showing:
1. `T_1` is not strictly convex on `[1, ∞)` (`2 ≤ d` is sharp in `strictConvexOn_eval_T_Ici_one`),
2. `T_0` is not strictly monotone on `[1, ∞)` (`1 ≤ d` is sharp in `strictMonoOn_eval_T_Ici_one`),
3. `eval_T_neg_one_sub_div_sq_le` fails without `c ≤ n` (`d = 1, c = 18, n = 1`),
4. `eval_T_neg_one_sub_div_sq_le_tight` fails without `16 * c ^ 2 * (2 * c + 1) ≤ n`
   (`d = 1, c = 4, n = 1`),
5. `strictMonoOn_eval_T_pow_div_sub_smallestRoot` fails for `m = 1` and for odd `m = 3`. -/
theorem chebyshevExterior_sharpness_witness :
    ¬ StrictConvexOn ℝ (Set.Ici 1) (fun x : ℝ ↦ (T ℝ 1).eval x) ∧
      ¬ StrictMonoOn (fun x : ℝ ↦ (T ℝ 0).eval x) (Set.Ici 1) ∧
      (-1 - 2 * √(2 * 18 / 1)) ^ (2 * 1) < (T ℝ 1).eval (-1 - 18 / 1) ^ 2 ∧
      (-1 - √((2 * 4 + 1) / 1)) ^ (2 * 1) < (T ℝ 1).eval (-1 - 4 / 1) ^ 2 ∧
      ¬ StrictMonoOn (fun x : ℝ ↦ (T ℝ 1).eval x ^ 1 / (x - chebyshevSmallestRoot 1))
        (Set.Iio (chebyshevSmallestRoot 1)) ∧
      ¬ StrictMonoOn (fun x : ℝ ↦ (T ℝ 1).eval x ^ 3 / (x - chebyshevSmallestRoot 1))
        (Set.Iio (chebyshevSmallestRoot 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hmid := h.2 (Set.mem_Ici.mpr le_rfl) (by norm_num : (3 : ℝ) ∈ Set.Ici 1)
      (by norm_num : (1 : ℝ) ≠ 3) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [T_one, eval_X, smul_eq_mul] at hmid
    linarith
  · intro h
    have hlt := h (Set.mem_Ici.mpr le_rfl) (by norm_num : (2 : ℝ) ∈ Set.Ici 1) (by norm_num)
    simp at hlt
  · have hs : √(2 * 18 / 1) = 6 := by
      rw [show (2 * 18 / 1 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    norm_num [T_one]
  · have hs : √((2 * 4 + 1) / 1) = 3 := by
      rw [show ((2 * 4 + 1) / 1 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    norm_num [T_one]
  · intro h
    have hlt := h (by simp : (-2 : ℝ) ∈ Set.Iio (chebyshevSmallestRoot 1))
      (by simp : (-1 : ℝ) ∈ Set.Iio (chebyshevSmallestRoot 1)) (by norm_num)
    simp only [chebyshevSmallestRoot_one, T_one, eval_X, pow_one, sub_zero] at hlt
    norm_num at hlt
  · intro h
    have hlt := h (by simp : (-2 : ℝ) ∈ Set.Iio (chebyshevSmallestRoot 1))
      (by simp : (-1 : ℝ) ∈ Set.Iio (chebyshevSmallestRoot 1)) (by norm_num)
    simp only [chebyshevSmallestRoot_one, T_one, eval_X, sub_zero] at hlt
    norm_num at hlt

end Witnesses

end Polynomial.Chebyshev
