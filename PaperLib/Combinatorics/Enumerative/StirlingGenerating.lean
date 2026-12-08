module

public import PaperLib.Combinatorics.Enumerative.Stirling
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.BinomialSeries
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Log

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Exponential Generating Series for Stirling Numbers and Binomial Series

This module develops formal exponential generating series for signed Stirling numbers of the first
kind and Stirling numbers of the second kind over arbitrary commutative `ℚ`-algebras, establishes
their differential equations, power-series factorizations, and mutual compositional inversions with
`PowerSeries.log`, `PowerSeries.exp`, and `PowerSeries.binomialSeries`, and deduces the
corresponding convergent real and complex power series.

## Main declarations

- `PowerSeries.stirlingFirstPow`, `PowerSeries.stirlingFirstPow_zero`,
  `PowerSeries.stirlingFirstPow_one`: formal exponential generating series of signed Stirling
  numbers of the first kind.
- `PowerSeries.stirlingSecondPow`, `PowerSeries.stirlingSecondPow_zero`,
  `PowerSeries.stirlingSecondPow_one`: formal exponential generating series of Stirling numbers of
  the second kind.
- `PowerSeries.derivative_binomialSeries`, `PowerSeries.coeff_binomialSeries_eq_descPochhammer`,
  `PowerSeries.coeff_binomialSeries_eq_sum_signedStirlingFirst`,
  `PowerSeries.binomialSeries_neg_natCast`: differential equation and Pochhammer/Stirling
  coefficient formulas for `PowerSeries.binomialSeries`.
- `PowerSeries.subst_exp_C_mul_log`, `PowerSeries.subst_binomialSeries_exp_sub_one`,
  `PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow`,
  `PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow`,
  `PowerSeries.subst_stirlingFirstPow_exp_sub_one`, `PowerSeries.subst_stirlingSecondPow_log`,
  `PowerSeries.stirlingFirstPow_mul`, `PowerSeries.stirlingSecondPow_mul`: formal generating
  identities and compositional inversions.
- `Complex.hasSum_signedStirlingFirst_div_factorial`,
  `Complex.hasSum_stirlingSecond_div_factorial`, `Complex.hasSum_choose_mul_pow`,
  `Real.hasSum_signedStirlingFirst_div_factorial`, `Real.hasSum_stirlingSecond_div_factorial`:
  convergent complex and real Taylor expansions.
- `PowerSeries.exists_stirling_generating_witness`: non-vacuity witness on `ℚ`.
-/

@[expose] public section

open Finset

/-! ### Formal Stirling exponential generating series -/

namespace PowerSeries

section StirlingSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{s(n, k)}{n!} X^n \in R\llbracket X \rrbracket$ of the signed Stirling
numbers of the first kind over a commutative $\mathbb{Q}$-algebra $R$. -/
def stirlingFirstPow (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.signedStirlingFirst n k : ℚ) / (n.factorial : ℚ))

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{\genfrac{\{}{\}}{0pt}{}{n}{k}}{n!} X^n \in R\llbracket X \rrbracket$
of the Stirling numbers of the second kind over a commutative $\mathbb{Q}$-algebra $R$. -/
def stirlingSecondPow (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ))

variable {R}

/-- Definitional unfolding of `PowerSeries.stirlingFirstPow`. -/
theorem stirlingFirstPow_def (k : ℕ) :
    stirlingFirstPow R k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((Nat.signedStirlingFirst n k : ℚ) / (n.factorial : ℚ)) :=
  rfl

/-- Definitional unfolding of `PowerSeries.stirlingSecondPow`. -/
theorem stirlingSecondPow_def (k : ℕ) :
    stirlingSecondPow R k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ)) :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.stirlingFirstPow R k`. -/
@[simp, grind =]
theorem coeff_stirlingFirstPow (k n : ℕ) :
    coeff n (stirlingFirstPow R k) =
      algebraMap ℚ R ((Nat.signedStirlingFirst n k : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk _ _

/-- Coefficient of $X^n$ in `PowerSeries.stirlingSecondPow R k`. -/
@[simp, grind =]
theorem coeff_stirlingSecondPow (k n : ℕ) :
    coeff n (stirlingSecondPow R k) =
      algebraMap ℚ R ((Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.stirlingFirstPow R k`. -/
@[simp]
theorem constantCoeff_stirlingFirstPow (k : ℕ) :
    constantCoeff (stirlingFirstPow R k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_stirlingFirstPow]
  cases k <;> simp

/-- Constant term of `PowerSeries.stirlingSecondPow R k`. -/
@[simp]
theorem constantCoeff_stirlingSecondPow (k : ℕ) :
    constantCoeff (stirlingSecondPow R k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_stirlingSecondPow]
  cases k <;> simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `stirlingFirstPow`. -/
@[simp]
theorem map_stirlingFirstPow {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) :
    map f (stirlingFirstPow R k) = stirlingFirstPow S k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `stirlingSecondPow`. -/
@[simp]
theorem map_stirlingSecondPow {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) :
    map f (stirlingSecondPow R k) = stirlingSecondPow S k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Base identity `stirlingFirstPow R 0 = 1`. -/
@[simp]
theorem stirlingFirstPow_zero : stirlingFirstPow R 0 = 1 := by
  ext n
  cases n <;> simp

/-- First-power identity `stirlingFirstPow R 1 = PowerSeries.log R`. -/
@[simp]
theorem stirlingFirstPow_one : stirlingFirstPow R 1 = PowerSeries.log R := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_stirlingFirstPow, Nat.signedStirlingFirst_one_right, coeff_log,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1
    have hpow : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by
      rw [add_assoc, pow_add]
      norm_num
    rw [hpow, Nat.factorial_succ]
    push_cast
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp

/-- Base identity `stirlingSecondPow R 0 = 1`. -/
@[simp]
theorem stirlingSecondPow_zero : stirlingSecondPow R 0 = 1 := by
  ext n
  cases n <;> simp

/-- First-power identity `stirlingSecondPow R 1 = PowerSeries.exp R - 1`. -/
@[simp]
theorem stirlingSecondPow_one : stirlingSecondPow R 1 = PowerSeries.exp R - 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [Nat.stirlingSecond_one_right]

end StirlingSeries

/-! ### Binomial power series differential equation and Pochhammer coefficients -/

section BinomialSeries

private lemma smeval_descPochhammer_int {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (descPochhammer ℤ n).smeval x = (descPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]
    simp

/-- Differential equation $(1 + X)\, \frac{\mathrm{d}}{\mathrm{d}X} (1 + X)^x = x (1 + X)^x$ for
`PowerSeries.binomialSeries` over any commutative binomial ring $R$. -/
theorem derivative_binomialSeries {R : Type*} [CommRing R] [BinomialRing R] (x : R) :
    (1 + X) * d⁄dX (binomialSeries R x) = C x * binomialSeries R x := by
  have := BinomialRing.toHasUniqueDiv (R := R)
  ext n
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, coeff_derivative,
      coeff_C_mul, binomialSeries_coeff, binomialSeries_coeff]
    simp
  | succ n =>
    simp only [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_derivative,
      binomialSeries_coeff, smul_eq_mul, mul_one, coeff_C_mul]
    apply nsmul_right_injective (Nat.factorial_ne_zero (n + 1))
    simp only [smul_add, nsmul_eq_mul]
    have h1 : ((n + 1).factorial : R) * (Ring.choose x (n + 1 + 1) * (↑(n + 1) + 1)) =
        ((n + 2).factorial • Ring.choose x (n + 2)) := by
      rw [show n + 1 + 1 = n + 2 from rfl, Nat.factorial_succ (n + 1), nsmul_eq_mul]
      push_cast
      ring
    have h2 : ((n + 1).factorial : R) * (Ring.choose x (n + 1) * (n + 1)) =
        ((n + 1).factorial • Ring.choose x (n + 1)) * (n + 1) := by
      rw [nsmul_eq_mul]
      ring
    have h3 : ((n + 1).factorial : R) * (x * Ring.choose x (n + 1)) =
        ((n + 1).factorial • Ring.choose x (n + 1)) * x := by
      rw [nsmul_eq_mul]
      ring
    rw [h1, h2, h3, ← Ring.descPochhammer_eq_factorial_smul_choose,
      ← Ring.descPochhammer_eq_factorial_smul_choose, smeval_descPochhammer_int,
      smeval_descPochhammer_int, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
    push_cast
    ring

/-- Factorial-cleared coefficient formula
$n!\, [X^n] (1 + X)^x = x^{\underline{n}}$ for `PowerSeries.binomialSeries` over any commutative
binomial ring $R$. -/
theorem factorial_mul_coeff_binomialSeries {R : Type*} [CommRing R] [BinomialRing R]
    (x : R) (n : ℕ) :
    (n.factorial : R) * coeff n (binomialSeries R x) = (descPochhammer R n).eval x := by
  rw [binomialSeries_coeff, smul_eq_mul, mul_one, ← nsmul_eq_mul,
    ← Ring.descPochhammer_eq_factorial_smul_choose, smeval_descPochhammer_int]

/-- Coefficient formula $[X^n] (1 + X)^x = \frac{1}{n!} x^{\underline{n}}$ for
`PowerSeries.binomialSeries` over a commutative $\mathbb{Q}$-algebra binomial ring $R$. -/
theorem coeff_binomialSeries_eq_descPochhammer {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing R] (x : R) (n : ℕ) :
    coeff n (binomialSeries R x) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * (descPochhammer R n).eval x := by
  rw [← factorial_mul_coeff_binomialSeries x n, ← mul_assoc, ← map_natCast (algebraMap ℚ R),
    ← map_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one,
    one_mul]

/-- Stirling expansion
$[X^n] (1 + X)^x = \sum_{k=0}^{n} \frac{s(n, k)}{n!} x^k$ of the coefficients of
`PowerSeries.binomialSeries`. -/
theorem coeff_binomialSeries_eq_sum_signedStirlingFirst {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing R] (x : R) (n : ℕ) :
    coeff n (binomialSeries R x) =
      ∑ k ∈ Finset.range (n + 1), coeff n (stirlingFirstPow R k) * x ^ k := by
  rw [coeff_binomialSeries_eq_descPochhammer, descPochhammer_eq_sum_signedStirlingFirst R n,
    Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
    coeff_stirlingFirstPow, ← Int.cast_smul_eq_zsmul R, ← mul_assoc]
  congr 1
  rw [one_div, mul_comm, ← map_intCast (algebraMap ℚ R), ← map_mul, ← div_eq_mul_inv]

/-- Negative integer exponent specialization
$(1 + X)^{-d} = \sum_{n=0}^{\infty} (-1)^n \binom{d + n - 1}{n} X^n$ expressed via
`PowerSeries.invOneSubPow`. -/
theorem binomialSeries_neg_natCast {R : Type*} [CommRing R] [BinomialRing R] (d : ℕ) :
    binomialSeries R (-(d : R)) = rescale (-1 : R) (invOneSubPow R d) := by
  rw [rescale_neg_one_invOneSubPow]
  ext n
  simp only [binomialSeries_coeff, smul_eq_mul, mul_one]
  simpa using (Ring.map_choose (Int.castRingHom R) (-(d : ℤ)) n).symm

/-- Formal exponential-logarithmic representation $\exp(x \log(1 + X)) = (1 + X)^x$ over any
commutative $\mathbb{Q}$-algebra binomial ring $R$. -/
theorem subst_exp_C_mul_log {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R] (x : R) :
    (exp R).subst (C x * log R) = binomialSeries R x := by
  have : HasUniqueDiv R := .of_module_rat R
  let f : R⟦X⟧ := (exp R).subst (C x * log R)
  let b : R⟦X⟧ := binomialSeries R (-x)
  have hsub : HasSubst (C x * log R) := HasSubst.log.mul_right
  have hf_deriv : (1 + X) * d⁄dX f = C x * f := by
    dsimp [f]
    rw [derivative_subst hsub, derivative_exp, Derivation.leibniz, derivative_C, smul_zero,
      add_zero, smul_eq_mul]
    calc
      (1 + X) * ((exp R).subst (C x * log R) * (C x * d⁄dX (log R)))
          = (exp R).subst (C x * log R) * C x * (d⁄dX (log R) * (1 + X)) := by ring
      _ = C x * (exp R).subst (C x * log R) := by
          rw [derivative_log_mul_one_add_X, mul_one, mul_comm]
  have hb_deriv : (1 + X) * d⁄dX b = C (-x) * b := derivative_binomialSeries (-x)
  have hprod_deriv : d⁄dX (f * b) = 0 := by
    have hmul : d⁄dX (f * b) * (1 + X) = 0 := by
      calc
        d⁄dX (f * b) * (1 + X)
            = (f * d⁄dX b + b * d⁄dX f) * (1 + X) := by
              rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm]
        _ = f * ((1 + X) * d⁄dX b) + b * ((1 + X) * d⁄dX f) := by ring
        _ = f * (C (-x) * b) + b * (C x * f) := by rw [hb_deriv, hf_deriv]
        _ = 0 := by
              rw [map_neg]
              ring
    calc
      d⁄dX (f * b) = d⁄dX (f * b) * (1 + X) * d⁄dX (log R) := by
          rw [mul_assoc, mul_comm (1 + X), derivative_log_mul_one_add_X, mul_one]
      _ = 0 := by rw [hmul, zero_mul]
  have hprod_one : f * b = 1 := by
    refine derivative.ext (by simp [hprod_deriv]) ?_
    have hf0 : constantCoeff f = 1 := by
      have h0 : MvPowerSeries.constantCoeff (C x * log R) = 0 := by
        rw [← constantCoeff_eq, map_mul, constantCoeff_log, mul_zero]
      dsimp [f]
      rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero h0, constantCoeff_exp,
        map_one]
    simp [map_mul, hf0, b]
  calc
    f = f * (b * binomialSeries R x) := by
        rw [← binomialSeries_add, neg_add_cancel, binomialSeries_zero, mul_one]
    _ = (f * b) * binomialSeries R x := by rw [mul_assoc]
    _ = binomialSeries R x := by rw [hprod_one, one_mul]

/-- Substituting $X \mapsto e^X - 1$ into $(1 + X)^x$ recovers $e^{x X}$. -/
theorem subst_binomialSeries_exp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]
    (x : R) :
    (binomialSeries R x).subst (exp R - 1) = rescale x (exp R) := by
  have hsub1 : HasSubst (C x * log R) := HasSubst.log.mul_right
  have hsub2 : HasSubst (exp R - 1 : R⟦X⟧) := HasSubst.exp_sub_one
  rw [← subst_exp_C_mul_log x, subst_comp_subst_apply hsub1 hsub2, subst_mul hsub2, subst_C,
    subst_log_exp_sub_one R, rescale_eq_subst, smul_eq_C_mul]
  rfl

end BinomialSeries

/-! ### Power identities, ODEs, and compositional inversions for Stirling EGFs -/

section StirlingIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Differential recurrence $(1 + X)\, \frac{\mathrm{d}}{\mathrm{d}X} S_1(k + 1) = S_1(k)$
satisfied by `PowerSeries.stirlingFirstPow`. -/
theorem one_add_X_mul_derivative_stirlingFirstPow_succ (k : ℕ) :
    (1 + X) * d⁄dX (stirlingFirstPow R (k + 1)) = stirlingFirstPow R k := by
  ext n
  cases n with
  | zero =>
    simp only [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, coeff_derivative,
      coeff_stirlingFirstPow, zero_add, Nat.cast_one, Nat.factorial_one]
    cases k with
    | zero => simp
    | succ k =>
      simp [Nat.signedStirlingFirst_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n =>
    simp only [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_derivative,
      coeff_stirlingFirstPow]
    have hq (m : ℕ) : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
    rw [hq (n + 1), hq n, ← map_mul, ← map_mul, ← map_add]
    congr 1
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Nat.signedStirlingFirst_succ_succ (n + 1) k,
      Nat.factorial_succ (n + 1)]
    push_cast
    have hn : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring

/-- Power identity $(\log(1 + X))^k = k!\, S_1(k)$ over any commutative $\mathbb{Q}$-algebra. -/
theorem log_pow_eq_factorial_smul_stirlingFirstPow (k : ℕ) :
    (log R) ^ k = (k.factorial : R) • stirlingFirstPow R k := by
  have : HasUniqueDiv R := .of_module_rat R
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : d⁄dX ((log R) ^ (k + 1)) * (1 + X) =
        d⁄dX (((k + 1).factorial : R) • stirlingFirstPow R (k + 1)) * (1 + X) := by
      rw [derivative_pow, Nat.add_sub_cancel, ih, Derivation.map_smul, smul_eq_C_mul,
        smul_eq_C_mul, ← map_natCast (C (R := R)), mul_assoc,
        mul_comm _ (d⁄dX (log R) * (1 + X)), derivative_log_mul_one_add_X, one_mul, mul_assoc,
        mul_comm (d⁄dX _), one_add_X_mul_derivative_stirlingFirstPow_succ, Nat.factorial_succ]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, map_add, map_mul, map_one]
      ring
    have hderiv : d⁄dX ((log R) ^ (k + 1)) =
        d⁄dX (((k + 1).factorial : R) • stirlingFirstPow R (k + 1)) := by
      calc
        d⁄dX ((log R) ^ (k + 1))
            = d⁄dX ((log R) ^ (k + 1)) * (1 + X) * d⁄dX (log R) := by
              rw [mul_assoc, mul_comm (1 + X), derivative_log_mul_one_add_X, mul_one]
        _ = d⁄dX (((k + 1).factorial : R) • stirlingFirstPow R (k + 1)) * (1 + X) *
              d⁄dX (log R) := by rw [hmul]
        _ = d⁄dX (((k + 1).factorial : R) • stirlingFirstPow R (k + 1)) := by
              rw [mul_assoc, mul_comm (1 + X), derivative_log_mul_one_add_X, mul_one]
    refine derivative.ext hderiv ?_
    simp [map_pow, constantCoeff_log, constantCoeff_stirlingFirstPow]

/-- Divided form $S_1(k) = \frac{1}{k!} (\log(1 + X))^k$. -/
theorem stirlingFirstPow_eq_inv_factorial_smul_log_pow (k : ℕ) :
    stirlingFirstPow R k = algebraMap ℚ R (1 / (k.factorial : ℚ)) • (log R) ^ k := by
  rw [log_pow_eq_factorial_smul_stirlingFirstPow, smul_smul, ← map_natCast (algebraMap ℚ R),
    ← map_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one,
    one_smul]

/-- Differential recurrence
$\frac{\mathrm{d}}{\mathrm{d}X} S_2(k + 1) = (k + 1) S_2(k + 1) + S_2(k)$ satisfied by
`PowerSeries.stirlingSecondPow`. -/
theorem derivative_stirlingSecondPow_succ (k : ℕ) :
    d⁄dX (stirlingSecondPow R (k + 1)) =
      (k + 1 : R) • stirlingSecondPow R (k + 1) + stirlingSecondPow R k := by
  ext n
  simp only [coeff_derivative, coeff_stirlingSecondPow, Nat.stirlingSecond_succ_succ,
    map_add, coeff_smul, smul_eq_mul]
  have h1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  have h2 : ((k : R) + 1) = algebraMap ℚ R ((k : ℚ) + 1) := by simp
  rw [h1, h2, ← map_mul, ← map_mul, ← map_add]
  congr 1
  rw [Nat.factorial_succ n]
  push_cast
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma eq_zero_of_derivative_eq_mul_of_constantCoeff_zero {h : R⟦X⟧} (c : R)
    (hd : d⁄dX h = c • h) (hc : constantCoeff h = 0) :
    h = 0 := by
  have : HasUniqueDiv R := .of_module_rat R
  ext n
  induction n with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using hc
  | succ n ih =>
    apply nsmul_right_injective (Nat.succ_ne_zero n)
    dsimp only
    rw [map_zero, nsmul_zero, ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, Nat.cast_succ, mul_comm,
      ← coeff_derivative, hd, coeff_smul, smul_eq_mul, ih, map_zero, mul_zero]

/-- Power identity $(e^X - 1)^k = k!\, S_2(k)$ over any commutative $\mathbb{Q}$-algebra. -/
theorem exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow (k : ℕ) :
    (exp R - 1) ^ k = (k.factorial : R) • stirlingSecondPow R k := by
  have : HasUniqueDiv R := .of_module_rat R
  induction k with
  | zero => simp
  | succ k ih =>
    set f : R⟦X⟧ := (exp R - 1) ^ (k + 1)
    set g : R⟦X⟧ := ((k + 1).factorial : R) • stirlingSecondPow R (k + 1)
    have hf_deriv : d⁄dX f = (k + 1 : R) • f + ((k + 1 : R) * (k.factorial : R)) •
        stirlingSecondPow R k := by
      have hsub : d⁄dX (exp R - 1) = (exp R - 1) + 1 := by
        rw [map_sub, derivative_exp, derivative_one, sub_zero, sub_add_cancel]
      calc
        d⁄dX f = ((k + 1 : ℕ) : R⟦X⟧) * (exp R - 1) ^ k * d⁄dX (exp R - 1) := by
              rw [derivative_pow, Nat.add_sub_cancel]
        _ = C (k + 1 : R) * ((exp R - 1) ^ k * ((exp R - 1) + 1)) := by
              rw [hsub, ← map_natCast (C (R := R))]
              push_cast
              ring
        _ = (k + 1 : R) • f + ((k + 1 : R) * (k.factorial : R)) • stirlingSecondPow R k := by
              rw [mul_add, mul_one, ← pow_succ, ih, smul_eq_C_mul, smul_eq_C_mul,
                smul_eq_C_mul, map_mul]
              dsimp [f]
              ring
    have hg_deriv : d⁄dX g = (k + 1 : R) • g + ((k + 1 : R) * (k.factorial : R)) •
        stirlingSecondPow R k := by
      dsimp only [g]
      rw [Derivation.map_smul, derivative_stirlingSecondPow_succ, smul_add, smul_smul, smul_smul,
        Nat.factorial_succ]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    have hdiff : d⁄dX (f - g) = (k + 1 : R) • (f - g) := by
      rw [map_sub, hf_deriv, hg_deriv, smul_sub]
      abel
    have hc : constantCoeff (f - g) = 0 := by
      simp [f, g]
    exact sub_eq_zero.mp (eq_zero_of_derivative_eq_mul_of_constantCoeff_zero (k + 1 : R) hdiff hc)

/-- Divided form $S_2(k) = \frac{1}{k!} (e^X - 1)^k$. -/
theorem stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow (k : ℕ) :
    stirlingSecondPow R k = algebraMap ℚ R (1 / (k.factorial : ℚ)) • (exp R - 1) ^ k := by
  rw [exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_smul]

/-- Compositional inversion $S_1(k)(e^X - 1) = \frac{1}{k!} X^k$. -/
theorem subst_stirlingFirstPow_exp_sub_one (k : ℕ) :
    (stirlingFirstPow R k).subst (exp R - 1) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • (X : R⟦X⟧) ^ k := by
  rw [stirlingFirstPow_eq_inv_factorial_smul_log_pow, subst_smul HasSubst.exp_sub_one,
    subst_pow HasSubst.exp_sub_one, subst_log_exp_sub_one R]

/-- Compositional inversion $S_2(k)(\log(1 + X)) = \frac{1}{k!} X^k$. -/
theorem subst_stirlingSecondPow_log (k : ℕ) :
    (stirlingSecondPow R k).subst (log R) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • (X : R⟦X⟧) ^ k := by
  rw [stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow, subst_smul HasSubst.log,
    subst_pow HasSubst.log, subst_sub HasSubst.log, subst_exp_log R,
    ← coe_substAlgHom HasSubst.log (R := R), map_one, add_sub_cancel_left]

private lemma inv_factorial_mul_inv_factorial_mul_add (k m : ℕ) :
    1 / (k.factorial : ℚ) * (1 / (m.factorial : ℚ)) * ((k + m).factorial : ℚ) =
      ((k + m).choose k : ℚ) := by
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
  rw [Nat.add_sub_cancel_left] at hch
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hchq : ((k + m).choose k : ℚ) * (k.factorial : ℚ) * (m.factorial : ℚ) =
      ((k + m).factorial : ℚ) := by
    exact_mod_cast hch
  field_simp [hk, hm]
  linarith

/-- Binomial product law $S_1(k) S_1(m) = \binom{k + m}{k} S_1(k + m)$. -/
theorem stirlingFirstPow_mul (k m : ℕ) :
    stirlingFirstPow R k * stirlingFirstPow R m =
      ((k + m).choose k : R) • stirlingFirstPow R (k + m) := by
  have h1 : stirlingFirstPow R k * stirlingFirstPow R m =
      algebraMap ℚ R (1 / (k.factorial : ℚ) * (1 / (m.factorial : ℚ))) • (log R) ^ (k + m) := by
    rw [stirlingFirstPow_eq_inv_factorial_smul_log_pow,
      stirlingFirstPow_eq_inv_factorial_smul_log_pow, smul_mul_smul_comm, ← pow_add, ← map_mul]
  rw [h1, log_pow_eq_factorial_smul_stirlingFirstPow (k + m), smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul, inv_factorial_mul_inv_factorial_mul_add,
    map_natCast]

/-- Binomial product law $S_2(k) S_2(m) = \binom{k + m}{k} S_2(k + m)$. -/
theorem stirlingSecondPow_mul (k m : ℕ) :
    stirlingSecondPow R k * stirlingSecondPow R m =
      ((k + m).choose k : R) • stirlingSecondPow R (k + m) := by
  have h1 : stirlingSecondPow R k * stirlingSecondPow R m =
      algebraMap ℚ R (1 / (k.factorial : ℚ) * (1 / (m.factorial : ℚ))) •
        (exp R - 1) ^ (k + m) := by
    rw [stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
      stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow, smul_mul_smul_comm, ← pow_add,
      ← map_mul]
  rw [h1, exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow (k + m), smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul, inv_factorial_mul_inv_factorial_mul_add,
    map_natCast]

/-- Non-vacuity witness on `ℚ⟦X⟧`: exhibits the nontrivial `ℚ`-algebra `ℚ`, distinct Stirling
exponential generating series `stirlingFirstPow ℚ 2 ≠ stirlingSecondPow ℚ 2`, and negative versus
positive degree-$3$ coefficients. -/
theorem exists_stirling_generating_witness :
    Nontrivial ℚ⟦X⟧ ∧
      stirlingFirstPow ℚ 2 ≠ stirlingSecondPow ℚ 2 ∧
      coeff 3 (stirlingFirstPow ℚ 2) = -1 / 2 ∧
      coeff 3 (stirlingSecondPow ℚ 2) = 1 / 2 := by
  have h1 : coeff 3 (stirlingFirstPow ℚ 2) = -1 / 2 := by
    simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]
    norm_num
  have h2 : coeff 3 (stirlingSecondPow ℚ 2) = 1 / 2 := by
    simp [Nat.stirlingSecond]
    norm_num
  refine ⟨inferInstance, fun heq ↦ ?_, h1, h2⟩
  have h3 := congrArg (coeff 3) heq
  rw [h1, h2] at h3
  norm_num at h3

end StirlingIdentities

end PowerSeries

/-! ### Convergent complex and real Stirling and binomial power series -/

section Analytic

private lemma taylorSeries_complex_exp_zero :
    TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
  ext n
  have hexp : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.exp_hasFPowerSeriesAt_zero
  rw [hexp.coeff_taylorSeries, PowerSeries.coeff_exp, eq_ratCast]
  change (NormedSpace.expSeries ℂ ℂ n) (fun _ ↦ 1) = _
  rw [NormedSpace.expSeries_apply_eq]
  simp

private lemma taylorSeries_complex_log_one_add_zero :
    TauCeti.taylorSeries (fun w : ℂ ↦ Complex.log (1 + w)) 0 = PowerSeries.log ℂ := by
  ext n
  rw [hasFPowerSeriesAt_clog_one_add.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_log]
  cases n with
  | zero => simp
  | succ n => simp [eq_ratCast, pow_add]

private lemma hasSum_div_factorial_of_taylorSeries {f : ℂ → ℂ} (a : ℕ → ℤ) (k : ℕ) (z : ℂ)
    (ha : AnalyticAt ℂ f 0) (hts : TauCeti.taylorSeries f 0 =
      (k.factorial : ℂ) • PowerSeries.mk fun n ↦ algebraMap ℚ ℂ ((a n : ℚ) / (n.factorial : ℚ)))
    (hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0)
      (f z)) :
    HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n / (n.factorial : ℂ)) (f z / (k.factorial : ℂ)) := by
  have hsum' : HasSum (fun n : ℕ ↦
      (k.factorial : ℂ) * ((a n : ℂ) * z ^ n / (n.factorial : ℂ))) (f z) := by
    refine hsum.congr_fun fun n ↦ ?_
    have hcoeff : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
        PowerSeries.coeff n (TauCeti.taylorSeries f 0) := by
      rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
        div_eq_inv_mul]
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hcoeff, hts, PowerSeries.smul_eq_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, eq_ratCast]
    push_cast
    ring
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa [mul_div_cancel_left₀ _ hk0] using hsum'.div_const (k.factorial : ℂ)

namespace Complex

/-- Complex exponential generating series
$\sum_{n=0}^{\infty} s(n, k) \frac{z^n}{n!} = \frac{(\log(1 + z))^k}{k!}$ on the open unit disk
$\lVert z \rVert < 1$. -/
theorem hasSum_signedStirlingFirst_div_factorial (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.signedStirlingFirst n k : ℂ) * z ^ n / (n.factorial : ℂ))
      (Complex.log (1 + z) ^ k / (k.factorial : ℂ)) := by
  let h : ℂ → ℂ := fun w ↦ Complex.log (1 + w) ^ k
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hw_slit : 1 + w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_of_norm_lt_one (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have ha1 : AnalyticAt ℂ (fun w : ℂ ↦ 1 + w) w := by fun_prop
    exact ((ha1.clog hw_slit).pow k).differentiableAt.differentiableWithinAt
  have ha : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log (1 + w)) 0 :=
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ 1 + w) 0).clog (by simp)
  have hts : TauCeti.taylorSeries h 0 = (k.factorial : ℂ) •
      PowerSeries.mk fun n ↦
        algebraMap ℚ ℂ ((Nat.signedStirlingFirst n k : ℚ) / (n.factorial : ℚ)) := by
    change TauCeti.taylorSeries ((fun w : ℂ ↦ Complex.log (1 + w)) ^ k) 0 =
      (k.factorial : ℂ) • PowerSeries.stirlingFirstPow ℂ k
    rw [TauCeti.taylorSeries_pow ha k, taylorSeries_complex_log_one_add_zero,
      PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow]
  exact hasSum_div_factorial_of_taylorSeries (fun n ↦ Nat.signedStirlingFirst n k) k z
    (ha.pow k) hts (Complex.hasSum_taylorSeries_on_ball hh_diff (mem_ball_zero_iff.mpr hz))

/-- Complex exponential generating series
$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k} \frac{z^n}{n!} = \frac{(e^z - 1)^k}{k!}$ for
every $z \in \mathbb{C}$. -/
theorem hasSum_stirlingSecond_div_factorial (k : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingSecond n k : ℂ) * z ^ n / (n.factorial : ℂ))
      ((Complex.exp z - 1) ^ k / (k.factorial : ℂ)) := by
  let g : ℂ → ℂ := (fun w : ℂ ↦ Complex.exp w - 1) ^ k
  have hg_diff : Differentiable ℂ g :=
    (Complex.differentiable_exp.sub (differentiable_const 1)).pow k
  have ha : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp w - 1) 0 := analyticAt_cexp.sub analyticAt_const
  have hsub_ts :
      TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp w - 1) 0 = PowerSeries.exp ℂ - 1 := by
    have hsub_eq : (fun w : ℂ ↦ Complex.exp w - 1) = Complex.exp + fun _ ↦ (-1 : ℂ) := by
      ext w
      simp [sub_eq_add_neg]
    rw [hsub_eq, TauCeti.taylorSeries_add analyticAt_cexp analyticAt_const,
      taylorSeries_complex_exp_zero, TauCeti.taylorSeries_const, map_neg, map_one, sub_eq_add_neg]
  have hts : TauCeti.taylorSeries g 0 = (k.factorial : ℂ) •
      PowerSeries.mk fun n ↦
        algebraMap ℚ ℂ (((Nat.stirlingSecond n k : ℤ) : ℚ) / (n.factorial : ℚ)) := by
    change TauCeti.taylorSeries ((fun w : ℂ ↦ Complex.exp w - 1) ^ k) 0 =
      (k.factorial : ℂ) • PowerSeries.stirlingSecondPow ℂ k
    rw [TauCeti.taylorSeries_pow ha k, hsub_ts,
      PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow]
  exact hasSum_div_factorial_of_taylorSeries (fun n ↦ (Nat.stirlingSecond n k : ℤ)) k z
    (ha.pow k) hts (Complex.hasSum_taylorSeries_of_entire hg_diff 0 z)

/-- Complex Newton binomial series $\sum_{n=0}^{\infty} \binom{a}{n} z^n = (1 + z)^a$ on the open
unit disk $\lVert z \rVert < 1$. -/
theorem hasSum_choose_mul_pow (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose a n * z ^ n) ((1 + z) ^ a) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hz
  simpa [_root_.binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using
    (one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum_sub hmem

end Complex

namespace Real

/-- Real exponential generating series
$\sum_{n=0}^{\infty} s(n, k) \frac{t^n}{n!} = \frac{(\log(1 + t))^k}{k!}$ on $(-1, 1)$. -/
theorem hasSum_signedStirlingFirst_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.signedStirlingFirst n k : ℝ) * t ^ n / (n.factorial : ℝ))
      (Real.log (1 + t) ^ k / (k.factorial : ℝ)) := by
  have hC := Complex.hasSum_re
    (Complex.hasSum_signedStirlingFirst_div_factorial k (by simpa using ht : ‖(t : ℂ)‖ < 1))
  have hpos : 0 ≤ 1 + t := by linarith [(abs_lt.mp ht).1]
  have hlog : Complex.log (1 + (t : ℂ)) = (Real.log (1 + t) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_log hpos]
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : (Nat.signedStirlingFirst n k : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((Nat.signedStirlingFirst n k : ℝ) * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hterm, Complex.ofReal_re]
  · have hlim : (Real.log (1 + t) : ℂ) ^ k / (k.factorial : ℂ) =
        ((Real.log (1 + t) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hlog, hlim, Complex.ofReal_re]

/-- Real exponential generating series
$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k} \frac{t^n}{n!} = \frac{(e^t - 1)^k}{k!}$ for
every $t \in \mathbb{R}$. -/
theorem hasSum_stirlingSecond_div_factorial (k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingSecond n k : ℝ) * t ^ n / (n.factorial : ℝ))
      ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) := by
  have hC := Complex.hasSum_re (Complex.hasSum_stirlingSecond_div_factorial k (t : ℂ))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : (Nat.stirlingSecond n k : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((Nat.stirlingSecond n k : ℝ) * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hterm, Complex.ofReal_re]
  · have hlim : ((Real.exp t : ℂ) - 1) ^ k / (k.factorial : ℂ) =
        (((Real.exp t - 1) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [← Complex.ofReal_exp, hlim, Complex.ofReal_re]

end Real

end Analytic
