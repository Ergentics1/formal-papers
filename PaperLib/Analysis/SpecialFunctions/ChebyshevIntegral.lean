/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Poisson.Series

/-!
# Chebyshev Polynomial Calculus, Circle Moments, Herglotz Integrals, and Orthogonality

This module develops calculus, complex unit-circle moment, interior Herglotz/Schwarz integral, and
orthogonal coefficient extraction identities for the Chebyshev polynomials of the first kind
`Polynomial.Chebyshev.T`:

1. **Derivative and antiderivative identities for `Chebyshev.T`**: exact low-degree derivatives, the
   division-free derivative recurrence
   `n * (T R (n + 2)).derivative - (n + 2) * (T R n).derivative = 2 * n * (n + 2) * T R (n + 1)`
   over any commutative ring `R`, the explicit polynomial antiderivative
   `Polynomial.Chebyshev.chebyshevTAntideriv` over `ℝ` with `HasDerivAt` and interval integral
   evaluations, and the Chebyshev derivative coefficient relation
   `γ (n - 1) - γ (n + 1) = 2 * n * β n` for finite Chebyshev expansions.
2. **Trigonometric and unit-circle moment integrals**: exact evaluation of
   `∫ θ in 0..2 * π, (Real.cos (k * θ) : ℂ) * Complex.exp (-Complex.I * n * θ)`, the unit-circle
   contour integral `∮ ζ' in C(0, 1), ((T ℝ k).eval ζ'.re : ℂ) / ζ' ^ (n + 1)`, and the interior
   unit-disc Herglotz/Schwarz moment identity
   `(1 / (2 * π)) * ∮ ζ' in C(0, 1), ((T ℝ k).eval ζ'.re : ℂ) * ((ζ' + ζ) / (ζ' - ζ)) / ζ'`
   equals `I * ζ ^ k` for `ζ ∈ Metric.ball 0 1`, together with its `k = 0` specialization and
   finite Chebyshev sum corollaries.
3. **Chebyshev orthogonality coefficient extraction**: explicit extraction of coefficients `c n`
   of a finite Chebyshev expansion on `(-1, 1)` via `Polynomial.Chebyshev.measureT` and the weighted
   interval integral `(2 / π) * ∫ x in (-1)..1, (T ℝ n).eval x / √(1 - x ^ 2) * f x`.

## Main declarations

* `Polynomial.Chebyshev.derivative_T_zero`, `Polynomial.Chebyshev.derivative_T_two`,
  `Polynomial.Chebyshev.natCast_mul_derivative_T_add_two_sub`: derivative formulas and
  division-free recurrence for `T R n` over any commutative ring `R`.
* `Polynomial.Chebyshev.chebyshevTAntideriv`, `Polynomial.Chebyshev.chebyshevTAntideriv_def`,
  `Polynomial.Chebyshev.chebyshevTAntideriv_zero`,
  `Polynomial.Chebyshev.chebyshevTAntideriv_one`,
  `Polynomial.Chebyshev.chebyshevTAntideriv_add_two`,
  `Polynomial.Chebyshev.derivative_chebyshevTAntideriv`,
  `Polynomial.Chebyshev.hasDerivAt_eval_chebyshevTAntideriv`,
  `Polynomial.Chebyshev.integral_eval_T`: explicit polynomial antiderivative of `T ℝ n` and
  exact interval integral evaluation.
* `Polynomial.Chebyshev.chebyshevSum_deriv_coeff_rel`,
  `Polynomial.Chebyshev.chebyshevSum_deriv_coeff_eq`: Chebyshev derivative coefficient relation
  `γ (n - 1) - γ (n + 1) = 2 * n * β n` for `1 ≤ n`.
* `Complex.integral_cos_mul_exp_neg_I`, `Complex.integral_cos_mul_exp_neg_I_of_pos`,
  `Complex.circleIntegral_eval_T_re_div_pow`: Fourier-cosine and unit-circle moments of
  `T ℝ k`.
* `Complex.circleIntegral_herglotz_eval_T_re`, `Complex.circleIntegral_herglotz_div`,
  `Complex.circleIntegral_herglotz_chebyshevSum`,
  `Complex.circleIntegral_herglotz_real_chebyshevSum`: unit-disc Herglotz/Schwarz moment
  identities for Chebyshev boundary data.
* `Polynomial.Chebyshev.integral_eval_T_mul_chebyshevSum_measureT`,
  `Polynomial.Chebyshev.integral_eval_T_div_sqrt_mul_chebyshevSum`,
  `Polynomial.Chebyshev.integral_div_sqrt_mul_chebyshevSum_zero`,
  `Polynomial.Chebyshev.integral_eval_T_div_sqrt_mul_chebyshevSum_of_le`: Chebyshev orthogonality
  coefficient extraction for finite expansions.
-/

@[expose] public section

noncomputable section

namespace Polynomial.Chebyshev

open Polynomial

/-! ### Part 1: Derivative and Antiderivative Identities for `Chebyshev.T` -/

section CommRing

variable (R : Type*) [CommRing R]

/-- The formal derivative of the zeroth Chebyshev polynomial `T R 0` is `0`. -/
theorem derivative_T_zero : (T R 0).derivative = 0 := by
  simp

/-- The formal derivative of the second Chebyshev polynomial `T R 2` is `4 * X`. -/
theorem derivative_T_two : (T R 2).derivative = 4 * X := by
  rw [T_two]
  simp only [derivative_sub, derivative_mul, derivative_ofNat, zero_mul, zero_add,
    derivative_X_pow, Nat.cast_ofNat, derivative_one, sub_zero, C_ofNat]
  ring

/-- Division-free derivative recurrence for Chebyshev polynomials of the first kind over any
commutative ring: `n * (T R (n + 2))' - (n + 2) * (T R n)' = 2 * n * (n + 2) * T R (n + 1)`. -/
theorem natCast_mul_derivative_T_add_two_sub (n : ℕ) :
    (n : R[X]) * (T R (n + 2)).derivative - (n + 2 : R[X]) * (T R n).derivative =
      2 * (n : R[X]) * (n + 2 : R[X]) * T R (n + 1) := by
  have h₁ := T_derivative_eq_U (R := R) (n + 2)
  have h₂ := T_derivative_eq_U (R := R) n
  have h₃ := two_mul_T_eq_U_sub_U R ((n : ℤ) - 1)
  push_cast at h₁
  rw [show (n : ℤ) + 2 - 1 = (n : ℤ) + 1 by ring] at h₁
  rw [show (n : ℤ) - 1 + 2 = (n : ℤ) + 1 by ring] at h₃
  rw [h₁, h₂]
  push_cast
  linear_combination (norm := ring_nf) -(n : R[X]) * (n + 2 : R[X]) * h₃

end CommRing

section Antiderivative

/-- Explicit polynomial antiderivative of the real Chebyshev polynomial `T ℝ n`. -/
def chebyshevTAntideriv (n : ℕ) : ℝ[X] :=
  if n = 0 then T ℝ 1
  else if n = 1 then Polynomial.C (1 / 4) * T ℝ 2
  else Polynomial.C (1 / 2) *
    (Polynomial.C ((n + 1 : ℝ)⁻¹) * T ℝ (n + 1) -
      Polynomial.C ((n - 1 : ℝ)⁻¹) * T ℝ ↑(n - 1))

/-- Definitional unfolding of `chebyshevTAntideriv`. -/
theorem chebyshevTAntideriv_def (n : ℕ) :
    chebyshevTAntideriv n =
      if n = 0 then T ℝ 1
      else if n = 1 then Polynomial.C (1 / 4) * T ℝ 2
      else Polynomial.C (1 / 2) *
        (Polynomial.C ((n + 1 : ℝ)⁻¹) * T ℝ (n + 1) -
          Polynomial.C ((n - 1 : ℝ)⁻¹) * T ℝ ↑(n - 1)) :=
  rfl

/-- At `n = 0`, `chebyshevTAntideriv 0 = X` (`= T ℝ 1`). -/
@[simp]
theorem chebyshevTAntideriv_zero : chebyshevTAntideriv 0 = X := by
  simp [chebyshevTAntideriv_def]

/-- At `n = 1`, `chebyshevTAntideriv 1 = C (4⁻¹) * T ℝ 2`. -/
@[simp]
theorem chebyshevTAntideriv_one : chebyshevTAntideriv 1 = Polynomial.C (4⁻¹ : ℝ) * T ℝ 2 := by
  simp [chebyshevTAntideriv_def]

/-- For `n + 2`, `chebyshevTAntideriv (n + 2)` equals
`C (1 / 2) * (C ((n + 3)⁻¹) * T ℝ (n + 3) - C ((n + 1)⁻¹) * T ℝ (n + 1))`. -/
theorem chebyshevTAntideriv_add_two (n : ℕ) :
    chebyshevTAntideriv (n + 2) =
      Polynomial.C (1 / 2) *
        (Polynomial.C (((n : ℝ) + 3)⁻¹) * T ℝ (n + 3) -
          Polynomial.C (((n : ℝ) + 1)⁻¹) * T ℝ (n + 1)) := by
  rw [chebyshevTAntideriv_def]
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
    Nat.reduceEqDiff]
  push_cast
  ring_nf

/-- The formal derivative of `chebyshevTAntideriv n` is `T ℝ n` for every `n : ℕ`. -/
@[simp]
theorem derivative_chebyshevTAntideriv (n : ℕ) : (chebyshevTAntideriv n).derivative = T ℝ n := by
  match n with
  | 0 => simp
  | 1 =>
    rw [chebyshevTAntideriv_one, derivative_C_mul, derivative_T_two, ← mul_assoc,
      ← Polynomial.C_ofNat, ← Polynomial.C_mul]
    norm_num
  | n + 2 =>
    rw [chebyshevTAntideriv_add_two, derivative_C_mul, derivative_sub, derivative_C_mul,
      derivative_C_mul]
    have hrec := natCast_mul_derivative_T_add_two_sub ℝ (n + 1)
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    have h_eq :
        Polynomial.C ((n : ℝ) + 3)⁻¹ * (T ℝ (n + 3)).derivative -
          Polynomial.C ((n : ℝ) + 1)⁻¹ * (T ℝ (n + 1)).derivative =
          2 * T ℝ (n + 2) := by
      have hC1 : Polynomial.C ((n : ℝ) + 1) ≠ 0 := Polynomial.C_ne_zero.mpr h1
      have hC3 : Polynomial.C ((n : ℝ) + 3) ≠ 0 := Polynomial.C_ne_zero.mpr h3
      apply mul_left_cancel₀ (mul_ne_zero hC1 hC3)
      have hc :
          Polynomial.C ((n : ℝ) + 1) * Polynomial.C ((n : ℝ) + 3) *
            (Polynomial.C ((n : ℝ) + 3)⁻¹ * (T ℝ (n + 3)).derivative -
              Polynomial.C ((n : ℝ) + 1)⁻¹ * (T ℝ (n + 1)).derivative) =
            Polynomial.C ((n : ℝ) + 1) * (T ℝ (n + 3)).derivative -
              Polynomial.C ((n : ℝ) + 3) * (T ℝ (n + 1)).derivative := by
        rw [mul_sub]
        congr 1
        · rw [mul_assoc, ← mul_assoc (Polynomial.C ((n : ℝ) + 3)), ← Polynomial.C_mul,
            mul_inv_cancel₀ h3, Polynomial.C_1, one_mul]
        · rw [mul_comm (Polynomial.C ((n : ℝ) + 1)), mul_assoc,
            ← mul_assoc (Polynomial.C ((n : ℝ) + 1)), ← Polynomial.C_mul, mul_inv_cancel₀ h1,
            Polynomial.C_1, one_mul]
      rw [hc]
      simp only [Polynomial.C_add, map_natCast, Polynomial.C_ofNat, Polynomial.C_1]
      push_cast at hrec ⊢
      rw [show (n : ℤ) + 3 = (n : ℤ) + 1 + 2 by ring,
        show (n : ℤ) + 2 = (n : ℤ) + 1 + 1 by ring]
      linear_combination hrec
    rw [h_eq, ← mul_assoc, ← Polynomial.C_ofNat, ← Polynomial.C_mul]
    norm_num

/-- Pointwise real derivative of `fun y ↦ (chebyshevTAntideriv n).eval y`. -/
theorem hasDerivAt_eval_chebyshevTAntideriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ (chebyshevTAntideriv n).eval y) ((T ℝ n).eval x) x := by
  simpa only [derivative_chebyshevTAntideriv] using (chebyshevTAntideriv n).hasDerivAt x

/-- Exact interval integral of the real Chebyshev polynomial `(T ℝ n).eval x`. -/
theorem integral_eval_T (n : ℕ) (a b : ℝ) :
    ∫ x in a..b, (T ℝ n).eval x =
      (chebyshevTAntideriv n).eval b - (chebyshevTAntideriv n).eval a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_eval_chebyshevTAntideriv n x)
    ((T ℝ n).continuous.intervalIntegrable a b)

end Antiderivative

section DerivCoeffRelation

private lemma linear_independent_U (K : ℕ) (a : ℕ → ℝ)
    (h : ∑ m ∈ Finset.range K, Polynomial.C (a m) * U ℝ m = 0) :
    ∀ m < K, a m = 0 := by
  induction K with
  | zero => intro m hm; omega
  | succ K ih =>
    have hK : a K = 0 := by
      by_contra haK
      have h_eq :
          Polynomial.C (a K) * U ℝ K = -∑ m ∈ Finset.range K, Polynomial.C (a m) * U ℝ m := by
        rw [Finset.sum_range_succ] at h
        exact eq_neg_of_add_eq_zero_right h
      have h_deg_lhs : (Polynomial.C (a K) * U ℝ K).degree = (K : WithBot ℕ) := by
        rw [Polynomial.degree_C_mul haK, degree_U_natCast]
      have h_deg_rhs :
          (-∑ m ∈ Finset.range K, Polynomial.C (a m) * U ℝ m).degree < (K : WithBot ℕ) := by
        rw [Polynomial.degree_neg]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe K)).mpr fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        by_cases ham : a m = 0
        · simp [ham]
        · rw [Polynomial.degree_C_mul ham, degree_U_natCast]
          exact WithBot.coe_lt_coe.mpr hm
      rw [h_eq] at h_deg_lhs
      exact h_deg_lhs.not_lt h_deg_rhs
    rw [Finset.sum_range_succ, hK, Polynomial.C_0, zero_mul, add_zero] at h
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
    · exact ih h m hm'
    · exact hK

private lemma two_mul_chebyshevPoly_eq_sum_U (γ : ℕ → ℝ) (M : ℕ) :
    2 * (Polynomial.C (γ 0 / 2) + ∑ k ∈ Finset.Icc 1 M, Polynomial.C (γ k) * T ℝ k) =
      ∑ m ∈ Finset.range (M + 1),
        Polynomial.C ((if m ≤ M then γ m else 0) - (if m + 2 ≤ M then γ (m + 2) else 0)) *
          U ℝ m := by
  induction M with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt, Nat.lt_one_iff, Finset.sum_empty, add_zero, zero_add,
      Finset.range_one, Finset.sum_singleton, le_refl, ↓reduceIte, show ¬(2 ≤ 0) by omega,
      sub_zero, Nat.cast_zero, U_zero, mul_one]
    rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]
    congr 1
    ring
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), add_left_comm, mul_add, ih]
    have h_step :
        2 * (Polynomial.C (γ (M + 1)) * T ℝ ↑(M + 1)) =
          Polynomial.C (γ (M + 1)) * (U ℝ ↑(M + 1) - U ℝ ((M : ℤ) - 1)) := by
      have hT := two_mul_T_eq_U_sub_U ℝ ((M : ℤ) - 1)
      rw [show (M : ℤ) - 1 + 2 = (M : ℤ) + 1 by ring] at hT
      rw [show ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 by push_cast; rfl, mul_left_comm, ← hT]
    rw [h_step, Finset.sum_range_succ _ (M + 1)]
    have h_diff :
        ∑ m ∈ Finset.range (M + 1),
          Polynomial.C
              ((if m ≤ M + 1 then γ m else 0) - (if m + 2 ≤ M + 1 then γ (m + 2) else 0)) *
            U ℝ m -
          ∑ m ∈ Finset.range (M + 1),
            Polynomial.C ((if m ≤ M then γ m else 0) - (if m + 2 ≤ M then γ (m + 2) else 0)) *
              U ℝ m =
          -(Polynomial.C (γ (M + 1)) * U ℝ ((M : ℤ) - 1)) := by
      rw [← Finset.sum_sub_distrib]
      cases M with
      | zero =>
        simp [U_neg_one]
      | succ M' =>
        have hmem : M' ∈ Finset.range (M' + 2) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single M']
        · simp only [show M' ≤ M' + 1 + 1 by omega, ↓reduceIte,
            show M' + 2 ≤ M' + 1 + 1 by omega, show M' ≤ M' + 1 by omega,
            show ¬(M' + 2 ≤ M' + 1) by omega, sub_zero]
          simp only [Polynomial.C_sub, sub_mul, show ((M' + 1 : ℕ) : ℤ) - 1 = (M' : ℤ) by
            push_cast; ring]
          ring
        · intro m hm hne
          rw [Finset.mem_range] at hm
          have h1 : m ≤ M' + 1 ↔ m ≤ M' + 2 := by omega
          have h2 : m + 2 ≤ M' + 1 ↔ m + 2 ≤ M' + 2 := by omega
          simp [h1, h2]
        · intro hnot; exact absurd hmem hnot
    have h_last :
        Polynomial.C
            ((if M + 1 ≤ M + 1 then γ (M + 1) else 0) -
              (if M + 1 + 2 ≤ M + 1 then γ (M + 1 + 2) else 0)) *
          U ℝ ↑(M + 1) = Polynomial.C (γ (M + 1)) * U ℝ ↑(M + 1) := by
      simp [show ¬(M + 1 + 2 ≤ M + 1) by omega]
    rw [h_last]
    linear_combination -h_diff

private lemma two_mul_derivative_chebyshevPoly_eq_sum_U (β : ℕ → ℝ) (N : ℕ) :
    2 * (Polynomial.C (β 0 / 2) + ∑ k ∈ Finset.Icc 1 N, Polynomial.C (β k) * T ℝ k).derivative =
      ∑ m ∈ Finset.range N,
        Polynomial.C (2 * ((m + 1 : ℕ) : ℝ) * (if m + 1 ≤ N then β (m + 1) else 0)) *
          U ℝ m := by
  have hIcc : Finset.Icc 1 N = Finset.image (· + 1) (Finset.range N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩; omega
  rw [derivative_add, derivative_C, zero_add, derivative_sum, Finset.mul_sum, hIcc,
    Finset.sum_image (fun a _ b _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [derivative_C_mul, T_derivative_eq_U]
  simp only [show m + 1 ≤ N from by omega, ↓reduceIte]
  push_cast
  simp only [add_sub_cancel_right, Polynomial.C_mul, Polynomial.C_ofNat, Polynomial.C_add,
    Polynomial.C_1, map_natCast]
  ring

/-- Chebyshev derivative coefficient relation for a finite expansion on `(-1, 1)`: if `h` agrees
with `β 0 / 2 + ∑ k ∈ Finset.Icc 1 N, β k * (T ℝ k).eval x` on `(-1, 1)` and has derivative
`γ 0 / 2 + ∑ k ∈ Finset.Icc 1 M, γ k * (T ℝ k).eval x` on `(-1, 1)`, then for every `1 ≤ n`,
the truncated coefficients satisfy `(ite (n - 1 ≤ M) (γ (n - 1)) 0) -
(ite (n + 1 ≤ M) (γ (n + 1)) 0) = 2 * n * (ite (n ≤ N) (β n) 0)`. -/
theorem chebyshevSum_deriv_coeff_rel {N M : ℕ} {β γ : ℕ → ℝ} {h : ℝ → ℝ}
    (hh : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      h x = β 0 / 2 + ∑ k ∈ Finset.Icc 1 N, β k * (T ℝ k).eval x)
    (hh' : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt h (γ 0 / 2 + ∑ k ∈ Finset.Icc 1 M, γ k * (T ℝ k).eval x) x)
    {n : ℕ} (hn : 1 ≤ n) :
    (if n - 1 ≤ M then γ (n - 1) else 0) - (if n + 1 ≤ M then γ (n + 1) else 0) =
      2 * (n : ℝ) * (if n ≤ N then β n else 0) := by
  let P : ℝ[X] := Polynomial.C (β 0 / 2) + ∑ k ∈ Finset.Icc 1 N, Polynomial.C (β k) * T ℝ k
  let Q : ℝ[X] := Polynomial.C (γ 0 / 2) + ∑ k ∈ Finset.Icc 1 M, Polynomial.C (γ k) * T ℝ k
  have h_eval_sum : ∀ (c : ℕ → ℝ) (L : ℕ) (y : ℝ),
      (Polynomial.C (c 0 / 2) + ∑ k ∈ Finset.Icc 1 L, Polynomial.C (c k) * T ℝ k).eval y =
        c 0 / 2 + ∑ k ∈ Finset.Icc 1 L, c k * (T ℝ k).eval y := by
    intro c L y
    rw [eval_add, eval_C, ← coe_evalRingHom, map_sum]
    simp
  have hPQ_eval : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, P.derivative.eval x = Q.eval x := by
    intro x hx
    have h_ev : h =ᶠ[nhds x] fun y ↦ P.eval y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [h_eval_sum β N y]
      exact hh y hy
    have hd1 : HasDerivAt (fun y ↦ P.eval y) (Q.eval x) x :=
      (hh' x hx).congr_of_eventuallyEq h_ev.symm |>.congr_deriv (h_eval_sum γ M x).symm
    exact (P.hasDerivAt x).unique hd1
  have hPQ : P.derivative = Q :=
    Polynomial.eq_of_infinite_eval_eq P.derivative Q
      ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ hPQ_eval x hx)
  let K : ℕ := max N (M + 1) + 1
  have hP_ext :
      2 * P.derivative =
        ∑ m ∈ Finset.range K,
          Polynomial.C (2 * ((m + 1 : ℕ) : ℝ) * (if m + 1 ≤ N then β (m + 1) else 0)) *
            U ℝ m := by
    rw [two_mul_derivative_chebyshevPoly_eq_sum_U]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    simp [show ¬(m + 1 ≤ N) by omega]
  have hQ_ext :
      2 * Q =
        ∑ m ∈ Finset.range K,
          Polynomial.C ((if m ≤ M then γ m else 0) - (if m + 2 ≤ M then γ (m + 2) else 0)) *
            U ℝ m := by
    rw [two_mul_chebyshevPoly_eq_sum_U]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    simp [show ¬(m ≤ M) by omega, show ¬(m + 2 ≤ M) by omega]
  have hdiff_zero :
      ∑ m ∈ Finset.range K,
        Polynomial.C
            (((if m ≤ M then γ m else 0) - (if m + 2 ≤ M then γ (m + 2) else 0)) -
              2 * ((m + 1 : ℕ) : ℝ) * (if m + 1 ≤ N then β (m + 1) else 0)) *
          U ℝ m = 0 := by
    have hsplit : ∀ m : ℕ,
        Polynomial.C
            (((if m ≤ M then γ m else 0) - (if m + 2 ≤ M then γ (m + 2) else 0)) -
              2 * ((m + 1 : ℕ) : ℝ) * (if m + 1 ≤ N then β (m + 1) else 0)) *
          U ℝ m =
        Polynomial.C ((if m ≤ M then γ m else 0) - (if m + 2 ≤ M then γ (m + 2) else 0)) *
          U ℝ m -
        Polynomial.C (2 * ((m + 1 : ℕ) : ℝ) * (if m + 1 ≤ N then β (m + 1) else 0)) *
          U ℝ m := fun m ↦ by rw [Polynomial.C_sub, sub_mul]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← hQ_ext, ← hP_ext, hPQ, sub_self]
  have h_coeff := linear_independent_U K _ hdiff_zero
  rcases le_or_gt (n - 1) K with h_le | h_gt
  · rcases eq_or_lt_of_le h_le with h_eq | h_lt
    · have hm1 : ¬(n - 1 ≤ M) := by omega
      have hm2 : ¬(n + 1 ≤ M) := by omega
      have hnN : ¬(n ≤ N) := by omega
      simp [hm1, hm2, hnN]
    · have h0 := sub_eq_zero.mp (h_coeff (n - 1) h_lt)
      rwa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h0
  · have hm1 : ¬(n - 1 ≤ M) := by omega
    have hm2 : ¬(n + 1 ≤ M) := by omega
    have hnN : ¬(n ≤ N) := by omega
    simp [hm1, hm2, hnN]

/-- Unconditional Chebyshev derivative coefficient relation when `β` and `γ` vanish above `N` and
`M` respectively. -/
theorem chebyshevSum_deriv_coeff_eq {N M : ℕ} {β γ : ℕ → ℝ} {h : ℝ → ℝ}
    (hh : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      h x = β 0 / 2 + ∑ k ∈ Finset.Icc 1 N, β k * (T ℝ k).eval x)
    (hh' : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt h (γ 0 / 2 + ∑ k ∈ Finset.Icc 1 M, γ k * (T ℝ k).eval x) x)
    (hβ : ∀ k, N < k → β k = 0) (hγ : ∀ k, M < k → γ k = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    γ (n - 1) - γ (n + 1) = 2 * (n : ℝ) * β n := by
  have hrel := chebyshevSum_deriv_coeff_rel hh hh' hn
  have h1 : (if n - 1 ≤ M then γ (n - 1) else 0) = γ (n - 1) := by
    split_ifs with h_le
    · rfl
    · exact (hγ (n - 1) (by omega)).symm
  have h2 : (if n + 1 ≤ M then γ (n + 1) else 0) = γ (n + 1) := by
    split_ifs with h_le
    · rfl
    · exact (hγ (n + 1) (by omega)).symm
  have h3 : (if n ≤ N then β n else 0) = β n := by
    split_ifs with h_le
    · rfl
    · exact (hβ n (by omega)).symm
  rwa [h1, h2, h3] at hrel

end DerivCoeffRelation

end Polynomial.Chebyshev

/-! ### Part 2: Trigonometric & Unit-Circle Moment Integrals and Herglotz Formula -/

namespace Complex

open scoped Real

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), exp ((m : ℂ) * I * θ) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hmI : (m : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) I_ne_zero
    have hderiv :
        ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ ↦ exp ((m : ℂ) * I * t) / ((m : ℂ) * I))
            (exp ((m : ℂ) * I * θ)) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℂ) * I * t) ((m : ℂ) * I) θ := by
        simpa using (ofRealCLM.hasDerivAt (x := θ)).const_mul ((m : ℂ) * I)
      have hexp := hlin.cexp.div_const ((m : ℂ) * I)
      simpa [mul_div_cancel_right₀ _ hmI] using hexp
    have hint : IntervalIntegrable (fun θ : ℝ ↦ exp ((m : ℂ) * I * θ)) MeasureTheory.volume 0
        (2 * Real.pi) :=
      (Continuous.cexp (by fun_prop)).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : exp ((m : ℂ) * I * (2 * Real.pi : ℝ)) = 1 := by
      rw [show (m : ℂ) * I * (2 * Real.pi : ℝ) = (m : ℤ) * (2 * Real.pi * I) by push_cast; ring]
      exact exp_int_mul_two_pi_mul_I m
    rw [h2pi]
    simp

/-- Exact Fourier-cosine moment integral on `[0, 2π]`:
`∫ θ in 0..2π, cos (k * θ) * exp (-I * n * θ)` equals `2π` if `k = n = 0`, `π` if `k = n ≥ 1`,
and `0` otherwise. -/
theorem integral_cos_mul_exp_neg_I (k n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (k * θ) : ℂ) * exp (-I * n * θ) =
      if k = 0 ∧ n = 0 then (2 * Real.pi : ℂ)
      else if k = n then (Real.pi : ℂ) else 0 := by
  have h_eq :
      (fun θ : ℝ ↦ (Real.cos (k * θ) : ℂ) * exp (-I * n * θ)) =
        fun θ : ℝ ↦
          (1 / 2 : ℂ) * (exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * I * θ) +
            exp (((-(k : ℤ) - (n : ℤ) : ℤ) : ℂ) * I * θ)) := by
    ext θ
    have hcos : (Real.cos (k * θ) : ℂ) = (exp ((k : ℂ) * θ * I) + exp (-(k : ℂ) * θ * I)) / 2 := by
      rw [ofReal_cos, ofReal_mul, ofReal_natCast, cos]
      ring_nf
    rw [hcos]
    calc
      ((exp ((k : ℂ) * θ * I) + exp (-(k : ℂ) * θ * I)) / 2) * exp (-I * n * θ)
        = (1 / 2 : ℂ) *
            (exp ((k : ℂ) * θ * I) * exp (-I * n * θ) +
              exp (-(k : ℂ) * θ * I) * exp (-I * n * θ)) := by ring
      _ = (1 / 2 : ℂ) *
            (exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * I * θ) +
              exp (((-(k : ℤ) - (n : ℤ) : ℤ) : ℂ) * I * θ)) := by
          simp only [← exp_add]
          congr 2 <;> push_cast <;> ring_nf
  have h_int1 :
      IntervalIntegrable (fun θ : ℝ ↦ exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * I * θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
    (Continuous.cexp (by fun_prop)).intervalIntegrable 0 (2 * Real.pi)
  have h_int2 :
      IntervalIntegrable (fun θ : ℝ ↦ exp (((-(k : ℤ) - (n : ℤ) : ℤ) : ℂ) * I * θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
    (Continuous.cexp (by fun_prop)).intervalIntegrable 0 (2 * Real.pi)
  rw [h_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add h_int1 h_int2,
    integral_exp_int_mul_I ((k : ℤ) - (n : ℤ)), integral_exp_int_mul_I (-(k : ℤ) - (n : ℤ))]
  by_cases hk : k = 0 <;> by_cases hn : n = 0
  · subst hk hn
    simp
    ring
  · subst hk
    simp [hn, Ne.symm hn]
  · subst hn
    simp [hk]
  · have hsum_ne : -(k : ℤ) - (n : ℤ) ≠ 0 := by omega
    by_cases hkn : k = n
    · subst hkn
      simp [hk, hsum_ne]
    · have hdiff_ne : (k : ℤ) - (n : ℤ) ≠ 0 := by omega
      simp [hk, hn, hkn, hdiff_ne, hsum_ne]

/-- Positive-frequency specialization of `integral_cos_mul_exp_neg_I` for `1 ≤ k`. -/
theorem integral_cos_mul_exp_neg_I_of_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (k * θ) : ℂ) * exp (-I * n * θ) =
      if k = n then (Real.pi : ℂ) else 0 := by
  rw [integral_cos_mul_exp_neg_I]
  simp [show ¬(k = 0 ∧ n = 0) by omega]

/-- Unit-circle contour moments of Chebyshev polynomials `(T ℝ k).eval ζ'.re` against
`ζ' ^ (n + 1)`: `∮ ζ' in C(0, 1), ((T ℝ k).eval ζ'.re : ℂ) / ζ' ^ (n + 1)` equals `2πi` if
`k = n = 0`, `πi` if `k = n ≥ 1`, and `0` otherwise. -/
theorem circleIntegral_eval_T_re_div_pow (k n : ℕ) :
    ∮ ζ' in C(0, 1), (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) / ζ' ^ (n + 1) =
      if k = 0 ∧ n = 0 then 2 * Real.pi * I
      else if k = n ∧ 1 ≤ k then Real.pi * I else 0 := by
  rw [circleIntegral]
  have h_integrand :
      (fun θ : ℝ ↦
        deriv (circleMap 0 1) θ •
          ((((Polynomial.Chebyshev.T ℝ k).eval (circleMap 0 1 θ).re : ℝ) : ℂ) /
            circleMap 0 1 θ ^ (n + 1))) =
        fun θ : ℝ ↦ I * ((Real.cos (k * θ) : ℂ) * exp (-I * n * θ)) := by
    ext θ
    have hre : (circleMap 0 1 θ).re = Real.cos θ := by
      simp [circleMap]
    have hT : (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) = Real.cos (k * θ) := by
      simp
    rw [deriv_circleMap, smul_eq_mul, hre, hT]
    simp only [circleMap, zero_add, ofReal_one, one_mul]
    rw [← exp_nat_mul]
    have hexp_mul :
        exp (θ * I) * ((Real.cos (k * θ) : ℂ) / exp ((n + 1 : ℕ) * (θ * I))) =
          (Real.cos (k * θ) : ℂ) * (exp (θ * I) * exp (-((n + 1 : ℕ) * (θ * I)))) := by
      rw [exp_neg]
      ring
    calc
      exp (θ * I) * I * ((Real.cos (k * θ) : ℂ) / exp ((n + 1 : ℕ) * (θ * I)))
        = I * (exp (θ * I) * ((Real.cos (k * θ) : ℂ) / exp ((n + 1 : ℕ) * (θ * I)))) := by ring
      _ = I * ((Real.cos (k * θ) : ℂ) * (exp (θ * I) * exp (-((n + 1 : ℕ) * (θ * I))))) := by
          rw [hexp_mul]
      _ = I * ((Real.cos (k * θ) : ℂ) * exp (-I * n * θ)) := by
          rw [← exp_add]
          congr 3
          push_cast
          ring
  rw [h_integrand, intervalIntegral.integral_const_mul, integral_cos_mul_exp_neg_I]
  by_cases hk : k = 0 <;> by_cases hn : n = 0
  · subst hk hn; simp; ring
  · subst hk; simp [hn, Ne.symm hn]
  · subst hn; simp [hk]
  · by_cases hkn : k = n
    · subst hkn; simp [hk, show 1 ≤ k by omega]; ring
    · simp [hk, hn, hkn]

/-- **Unit-disc Herglotz/Schwarz moment identity for Chebyshev boundary data**: for every
`ζ ∈ Metric.ball 0 1` and every `k : ℕ`,
`(1 / (2π)) * ∮ ζ' in C(0, 1), ((T ℝ k).eval ζ'.re : ℂ) * ((ζ' + ζ) / (ζ' - ζ)) / ζ'`
equals `I * ζ ^ k`. -/
theorem circleIntegral_herglotz_eval_T_re (k : ℕ) {ζ : ℂ} (hζ : ζ ∈ Metric.ball 0 1) :
    (1 / (2 * Real.pi : ℂ)) *
        ∮ ζ' in C(0, 1),
          (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) * ((ζ' + ζ) / (ζ' - ζ)) / ζ' =
      I * ζ ^ k := by
  have hζ_norm : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  let F : ℕ → ℝ → ℂ := fun n θ ↦
    deriv (circleMap 0 1) θ *
      ((((Polynomial.Chebyshev.T ℝ k).eval (circleMap 0 1 θ).re : ℝ) : ℂ) *
        (2 * (ζ / circleMap 0 1 θ) ^ (n + 1)) / circleMap 0 1 θ)
  have hF_meas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (F n)
      (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    intro n
    refine Continuous.aestronglyMeasurable ?_
    simp only [F, deriv_circleMap]
    refine (by fun_prop : Continuous fun θ : ℝ ↦ circleMap 0 1 θ * I).mul ?_
    refine Continuous.div ?_ (continuous_circleMap 0 1) (fun θ ↦ circleMap_ne_center one_ne_zero)
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp
        ((Polynomial.Chebyshev.T ℝ k).continuous.comp
          (Complex.continuous_re.comp (continuous_circleMap 0 1)))
    · refine Continuous.const_mul ?_ 2
      exact (Continuous.div continuous_const (continuous_circleMap 0 1)
        (fun θ ↦ circleMap_ne_center one_ne_zero)).pow (n + 1)
  have hF_bound : ∀ n : ℕ, ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc 0 (2 * Real.pi) →
      ‖F n θ‖ ≤ 2 * ‖ζ‖ ^ (n + 1) := by
    intro n
    refine Filter.Eventually.of_forall fun θ _ ↦ ?_
    have hre : (circleMap 0 1 θ).re = Real.cos θ := by
      simp [circleMap]
    have hT_le : ‖(((Polynomial.Chebyshev.T ℝ k).eval (circleMap 0 1 θ).re : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_real, Real.norm_eq_abs, hre, Polynomial.Chebyshev.T_real_cos]
      exact Real.abs_cos_le_one _
    have hcirc : ‖circleMap 0 1 θ‖ = 1 := by simp
    have hderiv : ‖deriv (circleMap 0 1) θ‖ = 1 := by simp
    simp only [F, norm_mul, norm_div, hderiv, one_mul, hcirc, div_one, norm_pow, norm_ofNat]
    calc
      ‖(((Polynomial.Chebyshev.T ℝ k).eval (circleMap 0 1 θ).re : ℝ) : ℂ)‖ * (2 * ‖ζ‖ ^ (n + 1))
        ≤ 1 * (2 * ‖ζ‖ ^ (n + 1)) := by gcongr
      _ = 2 * ‖ζ‖ ^ (n + 1) := one_mul _
  have h_sum_bound : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc 0 (2 * Real.pi) →
      Summable (fun n : ℕ ↦ 2 * ‖ζ‖ ^ (n + 1)) :=
    Filter.Eventually.of_forall fun _ _ ↦
      ((summable_geometric_of_lt_one (norm_nonneg ζ) hζ_norm).comp_injective
        Nat.succ_injective).mul_left 2
  have h_int_bound :
      IntervalIntegrable (fun _ : ℝ ↦ ∑' n : ℕ, 2 * ‖ζ‖ ^ (n + 1))
        MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hF_hasSum : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc 0 (2 * Real.pi) →
      HasSum (fun n : ℕ ↦ F n θ)
        (deriv (circleMap 0 1) θ *
          ((((Polynomial.Chebyshev.T ℝ k).eval (circleMap 0 1 θ).re : ℝ) : ℂ) *
            ((circleMap 0 1 θ + ζ) / (circleMap 0 1 θ - ζ) - 1) / circleMap 0 1 θ)) := by
    refine Filter.Eventually.of_forall fun θ _ ↦ ?_
    have hlt : ‖ζ - 0‖ < ‖circleMap 0 1 θ - 0‖ := by
      simpa [norm_circleMap_zero] using hζ_norm
    have hs := TauCeti.hasSum_herglotzRieszKernel hlt
    simp only [sub_zero, herglotzRieszKernel_def] at hs
    have hs' :=
      (hs.mul_left (((Polynomial.Chebyshev.T ℝ k).eval (circleMap 0 1 θ).re : ℝ) : ℂ)).div_const
        (circleMap 0 1 θ)
    have hs'' := hs'.mul_left (deriv (circleMap 0 1) θ)
    refine hs''.congr_fun fun n ↦ ?_
    simp only [F]
  have h_sum_int :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ 2 * ‖ζ‖ ^ (n + 1)) hF_meas hF_bound h_sum_bound h_int_bound hF_hasSum
  have h_term : ∀ n : ℕ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ) =
        2 * ζ ^ (n + 1) *
          ∮ ζ' in C(0, 1), (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) / ζ' ^ (n + 2) := by
    intro n
    have hFeq :
        (fun θ : ℝ ↦ F n θ) =
          fun θ : ℝ ↦
            (2 * ζ ^ (n + 1)) *
              (deriv (circleMap 0 1) θ •
                ((((Polynomial.Chebyshev.T ℝ k).eval (circleMap 0 1 θ).re : ℝ) : ℂ) /
                  circleMap 0 1 θ ^ (n + 2))) := by
      ext θ
      simp only [F, smul_eq_mul, div_pow, pow_succ]
      ring
    rw [hFeq, intervalIntegral.integral_const_mul, circleIntegral]
  have h_split :
      (∮ ζ' in C(0, 1),
        (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) * ((ζ' + ζ) / (ζ' - ζ)) / ζ') =
      (∮ ζ' in C(0, 1), (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) / ζ') +
        ∑' n : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ := by
    have h_diff_eq :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap 0 1) θ *
            ((((Polynomial.Chebyshev.T ℝ k).eval (circleMap 0 1 θ).re : ℝ) : ℂ) *
              ((circleMap 0 1 θ + ζ) / (circleMap 0 1 θ - ζ) - 1) / circleMap 0 1 θ)) =
        (∮ ζ' in C(0, 1),
          (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) * ((ζ' + ζ) / (ζ' - ζ)) / ζ') -
          ∮ ζ' in C(0, 1), (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) / ζ' := by
      have h_int_sub :
          (fun θ : ℝ ↦
            deriv (circleMap 0 1) θ *
              ((((Polynomial.Chebyshev.T ℝ k).eval (circleMap 0 1 θ).re : ℝ) : ℂ) *
                ((circleMap 0 1 θ + ζ) / (circleMap 0 1 θ - ζ) - 1) / circleMap 0 1 θ)) =
          fun θ : ℝ ↦
            deriv (circleMap 0 1) θ •
              ((((Polynomial.Chebyshev.T ℝ k).eval (circleMap 0 1 θ).re : ℝ) : ℂ) *
                ((circleMap 0 1 θ + ζ) / (circleMap 0 1 θ - ζ)) / circleMap 0 1 θ) -
              deriv (circleMap 0 1) θ •
                ((((Polynomial.Chebyshev.T ℝ k).eval (circleMap 0 1 θ).re : ℝ) : ℂ) /
                  circleMap 0 1 θ) := by
        ext θ
        simp only [smul_eq_mul]
        ring
      have hci1 :
          CircleIntegrable
            (fun ζ' ↦
              (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) * ((ζ' + ζ) / (ζ' - ζ)) / ζ')
            0 1 := by
        refine ContinuousOn.circleIntegrable (by norm_num) ?_
        refine ContinuousOn.div ?_ continuousOn_id (fun z hz ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hz
          exact norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero))
        refine ContinuousOn.mul ?_ ?_
        · exact (Complex.continuous_ofReal.comp
            ((Polynomial.Chebyshev.T ℝ k).continuous.comp Complex.continuous_re)).continuousOn
        · refine ContinuousOn.div (continuousOn_id.add continuousOn_const)
            (continuousOn_id.sub continuousOn_const) fun z hz ↦ ?_
          rw [Metric.mem_sphere, dist_zero_right] at hz
          intro hsub
          rw [sub_eq_zero] at hsub
          subst hsub
          linarith [hζ_norm]
      have hci2 :
          CircleIntegrable (fun ζ' ↦ (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) / ζ')
            0 1 := by
        refine ContinuousOn.circleIntegrable (by norm_num) ?_
        refine ContinuousOn.div ?_ continuousOn_id (fun z hz ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hz
          exact norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero))
        exact (Complex.continuous_ofReal.comp
          ((Polynomial.Chebyshev.T ℝ k).continuous.comp Complex.continuous_re)).continuousOn
      rw [h_int_sub, intervalIntegral.integral_sub hci1.out hci2.out,
        circleIntegral, circleIntegral]
    have h_tsum :
        ∑' n : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ =
          (∮ ζ' in C(0, 1),
            (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) * ((ζ' + ζ) / (ζ' - ζ)) / ζ') -
            ∮ ζ' in C(0, 1), (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) / ζ' :=
      h_sum_int.tsum_eq.trans h_diff_eq
    rw [h_tsum]
    ring
  rw [h_split]
  simp_rw [h_term]
  have h0 :
      (∮ ζ' in C(0, 1), (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) / ζ') =
        if k = 0 then 2 * Real.pi * I else 0 := by
    have h0_raw := circleIntegral_eval_T_re_div_pow k 0
    simp only [zero_add, pow_one, and_true] at h0_raw
    rw [h0_raw]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp [hk0]
  have hn : ∀ n : ℕ,
      (2 * ζ ^ (n + 1) *
        ∮ ζ' in C(0, 1), (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) / ζ' ^ (n + 2)) =
        if k = n + 1 then 2 * Real.pi * I * ζ ^ k else 0 := by
    intro n
    have hc := circleIntegral_eval_T_re_div_pow k (n + 1)
    rw [show (n + 1) + 1 = n + 2 by ring] at hc
    rw [hc]
    by_cases hkn : k = n + 1
    · simp [hkn]
      ring
    · simp [hkn]
  simp_rw [hn]
  cases k with
  | zero =>
    simp only [↓reduceIte, Nat.zero_ne_add_one, tsum_zero, add_zero, pow_zero, mul_one] at h0 ⊢
    rw [h0]
    field_simp
  | succ k' =>
    have h0' :
        (∮ ζ' in C(0, 1), (((Polynomial.Chebyshev.T ℝ ↑(k' + 1)).eval ζ'.re : ℝ) : ℂ) / ζ') =
          0 := by
      simpa using h0
    rw [h0', zero_add, tsum_eq_single k']
    · simp only [↓reduceIte]
      field_simp
    · intro n hne
      simp [hne.symm]

/-- Constant `k = 0` specialization of the unit-disc Herglotz/Schwarz moment identity. -/
theorem circleIntegral_herglotz_div {ζ : ℂ} (hζ : ζ ∈ Metric.ball 0 1) :
    (1 / (2 * Real.pi : ℂ)) * ∮ ζ' in C(0, 1), ((ζ' + ζ) / (ζ' - ζ)) / ζ' = I := by
  simpa using circleIntegral_herglotz_eval_T_re 0 hζ

private lemma circleIntegrable_herglotz_eval_T_re (k : ℕ) {ζ : ℂ} (hζ : ζ ∈ Metric.ball 0 1) :
    CircleIntegrable
      (fun ζ' ↦ (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) * ((ζ' + ζ) / (ζ' - ζ)) / ζ')
      0 1 := by
  have hζ_norm : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  refine ContinuousOn.circleIntegrable (by norm_num) ?_
  refine ContinuousOn.div ?_ continuousOn_id fun z hz ↦ ?_
  · refine ContinuousOn.mul ?_ ?_
    · exact (Complex.continuous_ofReal.comp
        ((Polynomial.Chebyshev.T ℝ k).continuous.comp Complex.continuous_re)).continuousOn
    · refine ContinuousOn.div (continuousOn_id.add continuousOn_const)
        (continuousOn_id.sub continuousOn_const) fun w hw ↦ ?_
      rw [Metric.mem_sphere, dist_zero_right] at hw
      intro hsub
      rw [sub_eq_zero] at hsub
      subst hsub
      linarith [hζ_norm]
  · rw [Metric.mem_sphere, dist_zero_right] at hz
    exact norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)

/-- Linear combination Herglotz/Schwarz identity for a finite complex-coefficient Chebyshev sum
`∑ k ∈ Finset.Icc 1 N, a k * ((T ℝ k).eval ζ'.re : ℂ)`. -/
theorem circleIntegral_herglotz_chebyshevSum (a : ℕ → ℂ) (N : ℕ) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball 0 1) :
    (1 / (2 * Real.pi : ℂ)) *
        ∮ ζ' in C(0, 1),
          (∑ k ∈ Finset.Icc 1 N, a k * (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ)) *
            ((ζ' + ζ) / (ζ' - ζ)) / ζ' =
      I * ∑ k ∈ Finset.Icc 1 N, a k * ζ ^ k := by
  have h_eq :
      (fun ζ' : ℂ ↦
        (∑ k ∈ Finset.Icc 1 N, a k * (((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ)) *
          ((ζ' + ζ) / (ζ' - ζ)) / ζ') =
        fun ζ' : ℂ ↦
          ∑ k ∈ Finset.Icc 1 N,
            a k *
              ((((Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) *
                ((ζ' + ζ) / (ζ' - ζ)) / ζ') := by
    ext ζ'
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h_eq, circleIntegral.integral_fun_sum]
  · simp only [circleIntegral.integral_const_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, mul_comm (1 / (2 * Real.pi : ℂ)) (a k), mul_assoc,
      circleIntegral_herglotz_eval_T_re k hζ]
    ring
  · intro k _
    exact (circleIntegrable_herglotz_eval_T_re k hζ).const_smul (a := a k)

/-- Linear combination Herglotz/Schwarz identity for a finite real-coefficient Chebyshev sum
`∑ k ∈ Finset.Icc 1 N, a k * (T ℝ k).eval ζ'.re`. -/
theorem circleIntegral_herglotz_real_chebyshevSum (a : ℕ → ℝ) (N : ℕ) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball 0 1) :
    (1 / (2 * Real.pi : ℂ)) *
        ∮ ζ' in C(0, 1),
          ((∑ k ∈ Finset.Icc 1 N, a k * (Polynomial.Chebyshev.T ℝ k).eval ζ'.re : ℝ) : ℂ) *
            ((ζ' + ζ) / (ζ' - ζ)) / ζ' =
      I * ∑ k ∈ Finset.Icc 1 N, (a k : ℂ) * ζ ^ k := by
  simpa only [ofReal_sum, ofReal_mul] using
    circleIntegral_herglotz_chebyshevSum (fun k ↦ (a k : ℂ)) N hζ

end Complex

/-! ### Part 3: Chebyshev Orthogonality Coefficient Extraction -/

namespace Polynomial.Chebyshev

open Real MeasureTheory intervalIntegral

/-- Orthogonality coefficient extraction against `measureT` for a finite Chebyshev series. -/
theorem integral_eval_T_mul_chebyshevSum_measureT (c : ℕ → ℝ) (N n : ℕ) :
    ∫ x, (T ℝ n).eval x * (c 0 / 2 + ∑ k ∈ Finset.Icc 1 N, c k * (T ℝ k).eval x) ∂measureT =
      if n ≤ N then c n * (Real.pi / 2) else 0 := by
  have h_eq :
      (fun x : ℝ ↦
        (T ℝ n).eval x * (c 0 / 2 + ∑ k ∈ Finset.Icc 1 N, c k * (T ℝ k).eval x)) =
      fun x : ℝ ↦
        (c 0 / 2) * ((T ℝ n).eval x * (T ℝ 0).eval x) +
          ∑ k ∈ Finset.Icc 1 N, c k * ((T ℝ n).eval x * (T ℝ k).eval x) := by
    ext x
    simp only [T_zero, eval_one, mul_one, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h_int_prod : ∀ k : ℕ,
      Integrable (fun x : ℝ ↦ c k * ((T ℝ n).eval x * (T ℝ k).eval x)) measureT := by
    intro k
    exact (integrable_measureT (((T ℝ n).continuous.mul (T ℝ k).continuous).continuousOn)).const_mul
      (c k)
  have h_int0 : Integrable (fun x : ℝ ↦ (c 0 / 2) * ((T ℝ n).eval x * (T ℝ 0).eval x)) measureT :=
    (integrable_measureT (((T ℝ n).continuous.mul (T ℝ 0).continuous).continuousOn)).const_mul
      (c 0 / 2)
  have h_int_sum :
      Integrable (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 N, c k * ((T ℝ n).eval x * (T ℝ k).eval x))
        measureT :=
    integrable_finsetSum _ fun k _ ↦ h_int_prod k
  rw [h_eq, integral_add h_int0 h_int_sum, integral_finsetSum _ (fun k _ ↦ h_int_prod k),
    MeasureTheory.integral_const_mul]
  simp_rw [MeasureTheory.integral_const_mul]
  cases n with
  | zero =>
    have h0 := integral_eval_T_real_mul_self_measureT_zero
    simp only [Nat.cast_zero]
    rw [h0]
    have h_sum_zero :
        (∑ k ∈ Finset.Icc 1 N, c k * ∫ x, (T ℝ 0).eval x * (T ℝ k).eval x ∂measureT) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hne := integral_eval_T_real_mul_eval_T_real_measureT_of_ne (n := 0) (m := k) (by omega)
      simp only [Nat.cast_zero] at hne
      rw [hne, mul_zero]
    rw [h_sum_zero, add_zero, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le N) h)]
    ring
  | succ n' =>
    have h_ne0 := integral_eval_T_real_mul_eval_T_real_measureT_of_ne (Nat.succ_ne_zero n')
    simp only [Nat.succ_eq_add_one, Nat.cast_zero] at h_ne0 ⊢
    rw [h_ne0, mul_zero, zero_add]
    have h_term : ∀ k ∈ Finset.Icc 1 N,
        c k * ∫ x, (T ℝ ↑(n' + 1)).eval x * (T ℝ k).eval x ∂measureT =
          if k = n' + 1 then c (n' + 1) * (Real.pi / 2) else 0 := by
      intro k _
      by_cases hkn : k = n' + 1
      · subst hkn
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          integral_T_real_mul_self_measureT_of_ne_zero (Nat.succ_ne_zero n')]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn),
          integral_eval_T_real_mul_eval_T_real_measureT_of_ne (Ne.symm hkn), mul_zero]
    rw [Finset.sum_congr rfl h_term, Finset.sum_ite_eq']
    simp only [Finset.mem_Icc, Nat.le_add_left, true_and]

/-- Weighted interval integral coefficient extraction for a finite Chebyshev expansion on
`(-1, 1)`. -/
theorem integral_eval_T_div_sqrt_mul_chebyshevSum {N : ℕ} {c : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      f x = c 0 / 2 + ∑ k ∈ Finset.Icc 1 N, c k * (T ℝ k).eval x)
    (n : ℕ) :
    (2 / Real.pi) *
        ∫ x in (-1 : ℝ)..1, (T ℝ n).eval x / Real.sqrt (1 - x ^ 2) * f x =
      if n ≤ N then c n else 0 := by
  let g : ℝ → ℝ := fun x ↦ c 0 / 2 + ∑ k ∈ Finset.Icc 1 N, c k * (T ℝ k).eval x
  have h_int_eq :
      (∫ x in (-1 : ℝ)..1, (T ℝ n).eval x / Real.sqrt (1 - x ^ 2) * f x) =
        ∫ x in (-1 : ℝ)..1, ((T ℝ n).eval x * g x) * Real.sqrt (1 - x ^ 2)⁻¹ := by
    rw [integral_of_le (by norm_num), integral_of_le (by norm_num),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [hf x hx, Real.sqrt_inv, div_eq_mul_inv]
    ring
  rw [h_int_eq, ← integral_measureT, integral_eval_T_mul_chebyshevSum_measureT]
  split_ifs
  · field_simp
  · rw [mul_zero]

/-- Zeroth-mode coefficient extraction for a finite Chebyshev expansion on `(-1, 1)`. -/
theorem integral_div_sqrt_mul_chebyshevSum_zero {N : ℕ} {c : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      f x = c 0 / 2 + ∑ k ∈ Finset.Icc 1 N, c k * (T ℝ k).eval x) :
    (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, f x / Real.sqrt (1 - x ^ 2) = c 0 := by
  have h := integral_eval_T_div_sqrt_mul_chebyshevSum hf 0
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Nat.zero_le N) hn)] at h
  simpa only [Nat.cast_zero, T_zero, eval_one, one_div, inv_mul_eq_div] using h

/-- Positive-index coefficient extraction for `n ≤ N` in a finite Chebyshev expansion on
`(-1, 1)`. -/
theorem integral_eval_T_div_sqrt_mul_chebyshevSum_of_le {N n : ℕ} {c : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      f x = c 0 / 2 + ∑ k ∈ Finset.Icc 1 N, c k * (T ℝ k).eval x)
    (hn : n ≤ N) :
    (2 / Real.pi) *
        ∫ x in (-1 : ℝ)..1, (T ℝ n).eval x / Real.sqrt (1 - x ^ 2) * f x =
      c n := by
  rw [integral_eval_T_div_sqrt_mul_chebyshevSum hf n, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]

end Polynomial.Chebyshev
