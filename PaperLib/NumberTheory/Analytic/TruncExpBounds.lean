/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.HarperSplitting

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real-Argument Positivity and Quantitative Remainder Bounds for Truncated Exponentials

This module extends `AnalyticNumberTheory.truncExp` and
`AnalyticNumberTheory.div_exp_pow_le_factorial` from
`PaperLib.NumberTheory.Analytic.HarperSplitting` with real-argument evaluations, even-degree
positivity along the real axis, and quantitative complex Taylor-tail remainder bounds:

1. Real-argument specializations `truncExp_ofReal`, `re_truncExp_ofReal`, and
   `im_truncExp_ofReal`.
2. Even-degree product lower bound `1 ≤ (truncExp (2 * m) x).re * (truncExp (2 * m) (-x)).re`
   and strict positivity `0 < (truncExp (2 * m) x).re` for all `x : ℝ`.
3. Quantitative complex Taylor-tail remainder bounds `norm_truncExp_sub_exp_le_div_factorial`,
   `pow_div_factorial_le_mul_exp_pow`, and `norm_truncExp_sub_exp_le_of_norm_le`.

## Main results

- `AnalyticNumberTheory.truncExp_ofReal`, `AnalyticNumberTheory.re_truncExp_ofReal`,
  `AnalyticNumberTheory.im_truncExp_ofReal`: real-argument evaluation, real part, and vanishing
  imaginary part of `truncExp`.
- `AnalyticNumberTheory.one_le_truncExp_even_mul_neg`,
  `AnalyticNumberTheory.truncExp_even_pos`: reciprocal product lower bound and strict positivity
  for even-degree truncated exponentials on `ℝ`.
- `AnalyticNumberTheory.norm_truncExp_sub_exp_le_div_factorial`: complex Taylor-tail bound
  `‖truncExp K z - Complex.exp z‖ ≤ ‖z‖ ^ K / K!` whenever `2 * ‖z‖ ≤ K + 1`.
- `AnalyticNumberTheory.pow_div_factorial_le_mul_exp_pow`: Stirling-type upper bound
  `‖z‖ ^ K / K! ≤ (c * Real.exp 1) ^ K` whenever `0 ≤ c` and `‖z‖ ≤ c * K`.
- `AnalyticNumberTheory.norm_truncExp_sub_exp_le_of_norm_le`: combined Taylor-tail bound
  `‖truncExp K z - Complex.exp z‖ ≤ ‖z‖ ^ K / K! ≤ (a * Real.exp 1 / 10) ^ K` for `0 < a ≤ 1`.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Prologue (The
  Exponential Function), ISBN 0-07-100276-6.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), American Mathematical Society
  Colloquium Publications 53, Chapters 5 and 24, ISBN 978-0-8218-3633-0.
* [E. T. Whittaker and G. N. Watson, *A course of modern analysis*][WW21] (2021), Cambridge
  University Press, Ch. II and Appendix, doi:10.1017/9781009004091, ISBN 978-1-316-51893-9, Zbl
  1468.30001.
-/

public section

namespace AnalyticNumberTheory

/-! ### Real-Argument Evaluations -/

/-- Evaluation of `AnalyticNumberTheory.truncExp` at a real argument. -/
theorem truncExp_ofReal (r : ℕ) (x : ℝ) :
    truncExp r (x : ℂ) =
      ((∑ k ∈ Finset.range (r + 1), x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
  rw [truncExp_def]; push_cast; rfl

/-- Real part of `AnalyticNumberTheory.truncExp` at a real argument. -/
theorem re_truncExp_ofReal (r : ℕ) (x : ℝ) :
    (truncExp r (x : ℂ)).re = ∑ k ∈ Finset.range (r + 1), x ^ k / (k.factorial : ℝ) := by
  rw [truncExp_ofReal, Complex.ofReal_re]

/-- Imaginary part of `AnalyticNumberTheory.truncExp` at a real argument vanishes. -/
theorem im_truncExp_ofReal (r : ℕ) (x : ℝ) :
    (truncExp r (x : ℂ)).im = 0 := by
  rw [truncExp_ofReal, Complex.ofReal_im]

/-! ### Even-Degree Product Lower Bound and Strict Positivity -/

private lemma re_truncExp_succ_ofReal (r : ℕ) (x : ℝ) :
    (truncExp (r + 1) (x : ℂ)).re =
      (truncExp r (x : ℂ)).re + x ^ (r + 1) / ((r + 1).factorial : ℝ) := by
  rw [truncExp_succ, Complex.add_re]
  have hdiv : ((x : ℂ) ^ (r + 1) / (((r + 1).factorial : ℕ) : ℂ)) =
      ((x ^ (r + 1) / ((r + 1).factorial : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hdiv, Complex.ofReal_re]

private lemma hasDerivAt_sum_div_factorial (r : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∑ k ∈ Finset.range (r + 2), u ^ k / (k.factorial : ℝ))
      (∑ k ∈ Finset.range (r + 1), t ^ k / (k.factorial : ℝ)) t := by
  have hterm : ∀ k ∈ Finset.range (r + 2),
      HasDerivAt (fun u : ℝ ↦ u ^ k / (k.factorial : ℝ))
        (if k = 0 then 0 else t ^ (k - 1) / ((k - 1).factorial : ℝ)) t := fun k _ ↦ by
    cases k with
    | zero => simpa using hasDerivAt_const t (1 : ℝ)
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      convert (hasDerivAt_pow (j + 1) t).div_const (((j + 1).factorial : ℕ) : ℝ) using 1
      rw [Nat.factorial_succ]; push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
  convert HasDerivAt.fun_sum hterm using 1
  conv_rhs => rw [Finset.sum_range_succ']
  simp

private lemma hasDerivAt_re_truncExp_succ (r : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (truncExp (r + 1) (u : ℂ)).re) (truncExp r (t : ℂ)).re t := by
  simpa [re_truncExp_ofReal] using hasDerivAt_sum_div_factorial r t

private lemma re_truncExp_even_sub_neg (m : ℕ) (t : ℝ) :
    (truncExp (2 * m) (t : ℂ)).re - (truncExp (2 * m) ((-t : ℝ) : ℂ)).re =
      2 * ∑ j ∈ Finset.range m, t ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) := by
  simp only [re_truncExp_ofReal, ← Finset.sum_sub_distrib]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega]
    conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [mul_add, ih]
    have heven : (-t) ^ (2 * m + 2) = t ^ (2 * m + 2) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, neg_sq, ← pow_mul]
    have hodd : (-t) ^ (2 * m + 1) = -t ^ (2 * m + 1) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by rfl, heven, hodd]
    ring

private lemma one_le_truncExp_even_mul_neg_of_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ (truncExp (2 * m) (x : ℂ)).re * (truncExp (2 * m) ((-x : ℝ) : ℂ)).re := by
  cases m with
  | zero => simp [truncExp_zero_left]
  | succ m' =>
    let r : ℕ := 2 * m' + 1
    have hr : r + 1 = 2 * (m' + 1) := by omega
    let f : ℝ → ℝ := fun t ↦
      (truncExp (r + 1) (t : ℂ)).re * (truncExp (r + 1) ((-t : ℝ) : ℂ)).re
    let df : ℝ → ℝ := fun t ↦
      (t ^ (r + 1) / ((r + 1).factorial : ℝ)) *
        (2 * ∑ j ∈ Finset.range (m' + 1), t ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
    -- Step 1: Compute f'(u) and observe the cancellation of lower-degree terms.
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x, HasDerivAt f (df u) u := fun u _ ↦ by
      have h1 := hasDerivAt_re_truncExp_succ r u
      have h2 : HasDerivAt (fun v : ℝ ↦ (truncExp (r + 1) ((-v : ℝ) : ℂ)).re)
          ((truncExp r ((-u : ℝ) : ℂ)).re * (-1)) u :=
        (hasDerivAt_re_truncExp_succ r (-u)).comp u (hasDerivAt_id u).neg
      have hsucc1 := re_truncExp_succ_ofReal r u
      have hsucc2 : (truncExp (r + 1) ((-u : ℝ) : ℂ)).re =
          (truncExp r ((-u : ℝ) : ℂ)).re + u ^ (r + 1) / ((r + 1).factorial : ℝ) := by
        rw [re_truncExp_succ_ofReal, show (-u) ^ (r + 1) = u ^ (r + 1) by
          rw [hr, pow_mul, neg_sq, ← pow_mul]]
      have hsub : (truncExp (r + 1) (u : ℂ)).re - (truncExp (r + 1) ((-u : ℝ) : ℂ)).re =
          2 * ∑ j ∈ Finset.range (m' + 1), u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) := by
        rw [hr]; exact re_truncExp_even_sub_neg (m' + 1) u
      convert h1.mul h2 using 1
      dsimp [df]
      rw [← hsub, hsucc1, hsucc2]
      ring
    -- Step 2: Integrate f' ≥ 0 on [0, x] via the fundamental theorem of calculus.
    have hcont : Continuous df := by dsimp [df]; fun_prop
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
    have hf0 : f 0 = 1 := by
      dsimp [f]
      simp [truncExp_zero_right]
    have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..x, df u := by
      refine intervalIntegral.integral_nonneg hx fun u hu ↦ ?_
      have hu0 : 0 ≤ u := hu.1
      dsimp [df]
      exact mul_nonneg (div_nonneg (pow_nonneg hu0 _) (Nat.cast_nonneg _))
        (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun j _ ↦ div_nonneg (pow_nonneg hu0 _) (Nat.cast_nonneg _)))
    have hfx : 1 ≤ f x := by linarith
    simpa [f, hr] using hfx

/-- Lower bound for the product of even-degree truncated exponentials at opposite real arguments:
for every `m : ℕ` and `x : ℝ`, `1 ≤ (truncExp (2 * m) x).re * (truncExp (2 * m) (-x)).re`. -/
theorem one_le_truncExp_even_mul_neg (m : ℕ) (x : ℝ) :
    1 ≤ (truncExp (2 * m) (x : ℂ)).re * (truncExp (2 * m) ((-x : ℝ) : ℂ)).re := by
  by_cases hx : 0 ≤ x
  · exact one_le_truncExp_even_mul_neg_of_nonneg m hx
  · have h := one_le_truncExp_even_mul_neg_of_nonneg m (by linarith : 0 ≤ -x)
    simpa [mul_comm, neg_neg] using h

private lemma one_le_re_truncExp_ofReal_of_nonneg (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ (truncExp r (x : ℂ)).re := by
  rw [re_truncExp_ofReal, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _))

/-- Strict positivity of even-degree truncated exponentials on all of `ℝ`: for every `m : ℕ`
and `x : ℝ`, `0 < (truncExp (2 * m) x).re`. -/
theorem truncExp_even_pos (m : ℕ) (x : ℝ) :
    0 < (truncExp (2 * m) (x : ℂ)).re := by
  by_cases hx : 0 ≤ x
  · exact lt_of_lt_of_le zero_lt_one (one_le_re_truncExp_ofReal_of_nonneg (2 * m) hx)
  · have hpos_neg : 0 < (truncExp (2 * m) ((-x : ℝ) : ℂ)).re :=
      lt_of_lt_of_le zero_lt_one
        (one_le_re_truncExp_ofReal_of_nonneg (2 * m) (by linarith))
    have hmul : 0 < (truncExp (2 * m) (x : ℂ)).re * (truncExp (2 * m) ((-x : ℝ) : ℂ)).re :=
      lt_of_lt_of_le zero_lt_one (one_le_truncExp_even_mul_neg m x)
    exact pos_of_mul_pos_left hmul hpos_neg.le

/-! ### Quantitative Taylor-Tail Remainder Bounds -/

/-- Quantitative complex Taylor-tail remainder bound for `AnalyticNumberTheory.truncExp`:
whenever `2 * ‖z‖ ≤ K + 1`, we have `‖truncExp K z - Complex.exp z‖ ≤ ‖z‖ ^ K / K!`. -/
theorem norm_truncExp_sub_exp_le_div_factorial {K : ℕ} {z : ℂ}
    (hz : 2 * ‖z‖ ≤ (K : ℝ) + 1) :
    ‖truncExp K z - Complex.exp z‖ ≤ ‖z‖ ^ K / (K.factorial : ℝ) := by
  have hhalf : ‖z‖ / ((K + 1).succ : ℝ) ≤ 1 / 2 := by
    refine (div_le_iff₀ (by positivity : (0 : ℝ) < ((K + 1).succ : ℝ))).mpr ?_
    push_cast
    linarith
  have hbound := Complex.exp_bound' (x := z) (n := K + 1) hhalf
  have hratio : 2 * ‖z‖ / ((K + 1 : ℕ) : ℝ) ≤ 1 := by
    refine (div_le_iff₀ (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))).mpr ?_
    push_cast
    linarith
  have hfac_ne : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  have hsucc_ne : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
  calc ‖truncExp K z - Complex.exp z‖
      = ‖Complex.exp z - ∑ m ∈ Finset.range (K + 1), z ^ m / (m.factorial : ℂ)‖ := by
        rw [truncExp_def, norm_sub_rev]
    _ ≤ ‖z‖ ^ (K + 1) / ((K + 1).factorial : ℝ) * 2 := hbound
    _ = (‖z‖ ^ K / (K.factorial : ℝ)) * (2 * ‖z‖ / ((K + 1 : ℕ) : ℝ)) := by
        rw [pow_succ, Nat.factorial_succ]
        push_cast
        field_simp [hfac_ne, hsucc_ne]
    _ ≤ (‖z‖ ^ K / (K.factorial : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = ‖z‖ ^ K / (K.factorial : ℝ) := mul_one _

/-- Stirling-type upper bound on `‖z‖ ^ K / K!`: whenever `0 ≤ c` and `‖z‖ ≤ c * K`, we have
`‖z‖ ^ K / K! ≤ (c * Real.exp 1) ^ K`. -/
theorem pow_div_factorial_le_mul_exp_pow {K : ℕ} {c : ℝ} {z : ℂ}
    (hc : 0 ≤ c) (hz : ‖z‖ ≤ c * (K : ℝ)) :
    ‖z‖ ^ K / (K.factorial : ℝ) ≤ (c * Real.exp 1) ^ K := by
  by_cases hK : K = 0
  · subst hK; simp
  · have hnum : ‖z‖ ^ K ≤ (c * (K : ℝ)) ^ K :=
      pow_le_pow_left₀ (norm_nonneg z) hz K
    have hden : ((K : ℝ) / Real.exp 1) ^ K ≤ (K.factorial : ℝ) :=
      div_exp_pow_le_factorial K
    have hden_pos : 0 < ((K : ℝ) / Real.exp 1) ^ K :=
      pow_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)) (Real.exp_pos 1)) K
    have hnum_nn : 0 ≤ (c * (K : ℝ)) ^ K :=
      pow_nonneg (mul_nonneg hc (Nat.cast_nonneg K)) K
    calc ‖z‖ ^ K / (K.factorial : ℝ)
        ≤ (c * (K : ℝ)) ^ K / (K.factorial : ℝ) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (c * (K : ℝ)) ^ K / ((K : ℝ) / Real.exp 1) ^ K :=
          div_le_div_of_nonneg_left hnum_nn hden_pos hden
      _ = (c * Real.exp 1) ^ K := by
          rw [← div_pow]
          congr 1
          field_simp [Nat.cast_ne_zero.mpr hK]

/-- Quantitative Taylor-tail bound for `AnalyticNumberTheory.truncExp`: if `0 < a ≤ 1` and
`‖z‖ ≤ a * K / 10`, then `‖truncExp K z - Complex.exp z‖ ≤ ‖z‖ ^ K / K!` and
`‖z‖ ^ K / K! ≤ (a * Real.exp 1 / 10) ^ K`. -/
theorem norm_truncExp_sub_exp_le_of_norm_le {K : ℕ} {a : ℝ} {z : ℂ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hz : ‖z‖ ≤ a * (K : ℝ) / 10) :
    ‖truncExp K z - Complex.exp z‖ ≤ ‖z‖ ^ K / (K.factorial : ℝ) ∧
      ‖z‖ ^ K / (K.factorial : ℝ) ≤ (a * Real.exp 1 / 10) ^ K := by
  refine ⟨norm_truncExp_sub_exp_le_div_factorial ?_, ?_⟩
  · have hK : a * (K : ℝ) ≤ (K : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
    linarith
  · have hz' : ‖z‖ ≤ (a / 10) * (K : ℝ) := by linarith
    simpa [mul_div_right_comm] using
      pow_div_factorial_le_mul_exp_pow (by positivity : 0 ≤ a / 10) hz'

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: the degree-`2` truncated exponential is strictly positive at `-2`. -/
theorem truncExp_two_neg_two_pos : 0 < (truncExp 2 ((-2 : ℝ) : ℂ)).re := by
  rw [re_truncExp_ofReal, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Sharpness witness: positivity fails at odd truncation degree `1` and `x = -2`. -/
theorem not_truncExp_one_pos_at_neg_two : ¬ 0 < (truncExp 1 ((-2 : ℝ) : ℂ)).re := by
  rw [re_truncExp_ofReal, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Sharpness witness: the product lower bound `1 ≤ T_r(x) * T_r(-x)` fails at odd degree `r = 1`
and `x = 2`. -/
theorem not_one_le_truncExp_one_mul_neg :
    ¬ 1 ≤ (truncExp 1 ((2 : ℝ) : ℂ)).re * (truncExp 1 ((-2 : ℝ) : ℂ)).re := by
  simp only [re_truncExp_ofReal, Finset.sum_range_succ]
  norm_num

/-- Non-vacuity witness: concrete instantiation of `norm_truncExp_sub_exp_le_of_norm_le` at
`K = 10`, `a = 1`, and `z = 1`. -/
theorem norm_truncExp_sub_exp_witness :
    ‖truncExp 10 (1 : ℂ) - Complex.exp 1‖ ≤ 1 / ((10 : ℕ).factorial : ℝ) ∧
      1 / ((10 : ℕ).factorial : ℝ) ≤ (Real.exp 1 / 10) ^ 10 := by
  simpa using norm_truncExp_sub_exp_le_of_norm_le (K := 10) (a := 1) (z := 1) one_pos le_rfl
    (by norm_num)

end AnalyticNumberTheory
