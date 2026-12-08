module

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Combinatorics.Enumerative.Bell

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Touchard Polynomials, Lah--Bell Polynomials, Exponential Bell Polynomials, and Forward Differences

Touchard polynomials, Lah--Bell numbers and polynomials, formal and convergent exponential
generating series, exponential partial and complete Bell polynomials, and multi-step forward
difference operators.

## Main declarations
- `Polynomial.bellPoly`, `Polynomial.eval_one_bellPoly`, `PowerSeries.subst_exp_C_mul_exp_sub_one`
- `Nat.lahBell`, `Polynomial.lahBellPoly`, `PowerSeries.lahPow`,
  `PowerSeries.invOneSubPow_one_sub_one_pow_eq_factorial_smul_lahPow`,
  `PowerSeries.subst_exp_C_mul_invOneSubPow_sub_one`, `Real.hasSum_lahNumber_div_factorial`,
  `Real.hasSum_lahBellPoly_div_factorial`
- `Combinatorics.expPartialBellPoly`, `Combinatorics.expCompleteBellPoly`,
  `Combinatorics.expPartialBellPoly_congr`, `Combinatorics.expPartialBellPoly_eq_ordBellPoly`,
  `PowerSeries.coeff_pow_eq_expPartialBellPoly`,
  `Combinatorics.expPartialBellPoly_eq_sum_multinomial`,
  `PowerSeries.coeff_subst_exp_eq_expCompleteBellPoly`,
  `Combinatorics.expPartialBellPoly_const_one`, `Combinatorics.expPartialBellPoly_factorial`,
  `Combinatorics.expCompleteBellPoly_const_one`, `Combinatorics.expCompleteBellPoly_factorial`
- `Combinatorics.multiFwdDiff`, `Combinatorics.multiFwdDiff_apply_eq_sum_powerset`,
  `Combinatorics.multiFwdDiff_of_map_add_eq_mul`, `Combinatorics.multiFwdDiff_inv_one_sub_rpow`,
  `Polynomial.multiFwdDiff_eval_eq_zero_of_natDegree_lt`,
  `Combinatorics.multiFwdDiff_ascPochhammer_eq_zero_of_lt`,
  `Real.hasSum_ascPochhammer_div_factorial`,
  `Real.hasSum_multiFwdDiff_ascPochhammer_div_factorial`,
  `Combinatorics.exists_lahBell_expPartialBellPoly_witness`
-/
@[expose] public section
open Finset
open scoped Polynomial PowerSeries
/-! ### Single-variable Bell (Touchard) polynomials -/

private lemma stirlingSecond_succ_eq_sum_choose_mul (n k : ℕ) :
    (n + 1).stirlingSecond (k + 1) = ∑ m ∈ range (n + 1), n.choose m * m.stirlingSecond k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k; · simp [Nat.stirlingSecond_self]
    simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    rcases k with _ | r
    · rw [Nat.stirlingSecond_one_right, sum_range_succ' _ (n + 1)]; simp
    · have hshift : ∑ j ∈ range (n + 1), n.choose (j + 1) * (j + 1).stirlingSecond (r + 1) =
          ∑ m ∈ range (n + 1), n.choose m * m.stirlingSecond (r + 1) := by
        have h1 : ∑ m ∈ range (n + 2), n.choose m * m.stirlingSecond (r + 1) =
            ∑ m ∈ range (n + 1), n.choose m * m.stirlingSecond (r + 1) := by
          rw [sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero]
        rw [← h1, sum_range_succ' _ (n + 1)]; simp
      have hrec : ∑ j ∈ range (n + 1), n.choose j * (j + 1).stirlingSecond (r + 1) =
          (r + 1) * (∑ j ∈ range (n + 1), n.choose j * j.stirlingSecond (r + 1)) +
            ∑ j ∈ range (n + 1), n.choose j * j.stirlingSecond r := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by rw [Nat.stirlingSecond_succ_succ j r]; ring
      rw [sum_range_succ' _ (n + 1), Nat.stirlingSecond_zero_succ, mul_zero, add_zero]
      simp_rw [Nat.choose_succ_succ, add_mul]; rw [sum_add_distrib, hshift, hrec,
        ← ih (r + 1), ← ih r, Nat.stirlingSecond_succ_succ (n + 1) (r + 1)]; ring

private lemma nat_bell_eq_sum_stirlingSecond (n : ℕ) :
    n.bell = ∑ k ∈ range (n + 1), n.stirlingSecond k := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_; rcases n with _ | n; · simp
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, sum_range_succ' _ (n + 1),
    Nat.stirlingSecond_succ_zero, add_zero]
  simp_rw [stirlingSecond_succ_eq_sum_choose_mul]; rw [sum_comm]
  have hsum : ∑ m ∈ range (n + 1), ∑ k ∈ range (n + 1),
        n.choose m * m.stirlingSecond k = ∑ m ∈ range (n + 1), n.choose m * m.bell := by
    refine sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [← mul_sum, ih m (Nat.lt_succ_of_le hmn)]; congr 1
    refine (sum_subset (range_mono (by omega)) fun _ _ hk ↦ ?_).symm
    exact Nat.stirlingSecond_eq_zero_of_lt
      (Nat.lt_of_not_ge fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle)))
  rw [hsum, ← sum_range_reflect]; refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Nat.add_one_sub_one, Nat.choose_symm hin, Nat.sub_sub_self hin]

namespace Polynomial
private lemma coeff_sum_natCast_X_pow {R : Type*} [Semiring R] (a : ℕ → ℕ → ℕ)
    (ha : ∀ {n k}, n < k → a n k = 0) (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1), C (a n j : R) * X ^ j).coeff k = (a n k : R) := by
  rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk; · rfl
  symm; simp [ha (by omega : n < k)]

/-- The $n$-th single-variable Bell (Touchard) polynomial
$B_n(X) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} X^k \in R[X]$ over a semiring $R$. -/
noncomputable def bellPoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingSecond n k : R) * X ^ k

section BellPolyAPI
variable {R : Type*} [Semiring R]
theorem bellPoly_def (n : ℕ) :
    bellPoly R n = ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingSecond n k : R) * X ^ k := rfl

@[simp, grind =] theorem coeff_bellPoly (n k : ℕ) :
    (bellPoly R n).coeff k = (Nat.stirlingSecond n k : R) :=
  coeff_sum_natCast_X_pow Nat.stirlingSecond Nat.stirlingSecond_eq_zero_of_lt n k

@[simp] theorem bellPoly_zero : bellPoly R 0 = 1 := by simp [bellPoly_def]

@[simp] theorem bellPoly_one : bellPoly R 1 = X := by
  rw [bellPoly_def, Finset.sum_range_succ, Finset.sum_range_one]; simp [Nat.stirlingSecond_self]

/-- Second Bell polynomial $B_2(X) = X + X^2$. -/
theorem bellPoly_two : bellPoly R 2 = X + X ^ 2 := by
  rw [bellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_self]

/-- Evaluation of `Polynomial.bellPoly R n` at $x \in R$. -/
theorem eval_bellPoly (n : ℕ) (x : R) :
    (bellPoly R n).eval x = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : R) * x ^ k := by
  simp [bellPoly_def, eval_finsetSum]

@[simp] theorem map_bellPoly {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) :
    (bellPoly R n).map f = bellPoly S n := by
  rw [bellPoly_def, bellPoly_def, Polynomial.map_sum]; exact sum_congr rfl fun _ _ ↦ by simp

/-- Evaluating `Polynomial.bellPoly R n` at $1$ recovers the $n$-th Bell number `Nat.bell n`. -/
@[simp] theorem eval_one_bellPoly (n : ℕ) : (bellPoly R n).eval 1 = (Nat.bell n : R) := by
  rw [eval_bellPoly, nat_bell_eq_sum_stirlingSecond]; simp

/-- Evaluating `Polynomial.bellPoly R n` at $0$ gives $\delta_{n, 0}$. -/
theorem eval_zero_bellPoly (n : ℕ) : (bellPoly R n).eval 0 = if n = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_bellPoly]; cases n <;> simp
end BellPolyAPI
/-- Algebra evaluation of `Polynomial.bellPoly R n` at $x \in A$. -/
theorem aeval_bellPoly {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (n : ℕ) (x : A) :
    aeval x (bellPoly R n) = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : A) * x ^ k := by
  rw [bellPoly_def, map_sum]; exact sum_congr rfl fun _ _ ↦ by simp
end Polynomial

/-! ### Lah--Bell numbers, Lah--Bell polynomials, and formal generating series -/
namespace Nat
/-- The $n$-th Lah--Bell number $LB_n = \sum_{k=0}^{n} L(n, k) \in \mathbb{N}$. -/
def lahBell (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), Nat.lahNumber n k

theorem lahBell_def (n : ℕ) : lahBell n = ∑ k ∈ range (n + 1), Nat.lahNumber n k := rfl

@[simp] theorem lahBell_zero : lahBell 0 = 1 := rfl

@[simp] theorem lahBell_one : lahBell 1 = 1 := rfl

/-- Second Lah--Bell number $LB_2 = 3$. -/
theorem lahBell_two : lahBell 2 = 3 := rfl
end Nat

namespace Polynomial
/-- The $n$-th Lah--Bell polynomial $LB_n(X) = \sum_{k=0}^{n} L(n, k) X^k \in R[X]$. -/
noncomputable def lahBellPoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ range (n + 1), C (Nat.lahNumber n k : R) * X ^ k
section LahBellPolyAPI
variable {R : Type*} [Semiring R]
theorem lahBellPoly_def (n : ℕ) :
    lahBellPoly R n = ∑ k ∈ range (n + 1), C (Nat.lahNumber n k : R) * X ^ k := rfl

@[simp, grind =] theorem coeff_lahBellPoly (n k : ℕ) :
    (lahBellPoly R n).coeff k = (Nat.lahNumber n k : R) :=
  coeff_sum_natCast_X_pow Nat.lahNumber Nat.lahNumber_eq_zero_of_lt n k

@[simp] theorem lahBellPoly_zero : lahBellPoly R 0 = 1 := by simp [lahBellPoly_def]

@[simp] theorem lahBellPoly_one : lahBellPoly R 1 = X := by
  rw [lahBellPoly_def, sum_range_succ, sum_range_one]; simp

/-- Second Lah--Bell polynomial $LB_2(X) = 2 X + X^2$. -/
theorem lahBellPoly_two : lahBellPoly R 2 = 2 * X + X ^ 2 := by
  rw [lahBellPoly_def, sum_range_succ, sum_range_succ, sum_range_one]; simp [C_ofNat]

/-- Evaluation of `Polynomial.lahBellPoly R n` at $x \in R$. -/
theorem eval_lahBellPoly (n : ℕ) (x : R) :
    (lahBellPoly R n).eval x = ∑ k ∈ range (n + 1), (Nat.lahNumber n k : R) * x ^ k := by
  simp [lahBellPoly_def, eval_finsetSum]

@[simp] theorem map_lahBellPoly {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) :
    (lahBellPoly R n).map f = lahBellPoly S n := by
  rw [lahBellPoly_def, lahBellPoly_def, Polynomial.map_sum]; exact sum_congr rfl fun _ _ ↦ by simp

/-- Evaluating `Polynomial.lahBellPoly R n` at $1$ recovers `Nat.lahBell n`. -/
@[simp] theorem eval_one_lahBellPoly (n : ℕ) : (lahBellPoly R n).eval 1 = (Nat.lahBell n : R) := by
  rw [eval_lahBellPoly, Nat.lahBell_def]; simp

/-- Evaluating `Polynomial.lahBellPoly R n` at $0$ gives $\delta_{n, 0}$. -/
theorem eval_zero_lahBellPoly (n : ℕ) : (lahBellPoly R n).eval 0 = if n = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_lahBellPoly]; cases n <;> simp
end LahBellPolyAPI
/-- Algebra evaluation of `Polynomial.lahBellPoly R n` at $x \in A$. -/
theorem aeval_lahBellPoly {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (n : ℕ)
    (x : A) :
    aeval x (lahBellPoly R n) = ∑ k ∈ range (n + 1), (Nat.lahNumber n k : A) * x ^ k := by
  rw [lahBellPoly_def, map_sum]; exact sum_congr rfl fun _ _ ↦ by simp
end Polynomial

namespace PowerSeries
private lemma invOneSubPow_one_sub_one_eq_X_mul {R : Type*} [CommRing R] :
    ((invOneSubPow R 1 : R⟦X⟧) - 1) = X * (invOneSubPow R 1 : R⟦X⟧) := by
  ext n; cases n <;> simp [invOneSubPow_val_succ_eq_mk_add_choose]

private lemma invOneSubPow_one_pow_eq {R : Type*} [CommRing R] (d : ℕ) :
    ((invOneSubPow R 1 : R⟦X⟧) ^ d) = (invOneSubPow R d : R⟦X⟧) := by
  induction d with | zero => simp [invOneSubPow_zero] | succ _ ih =>
    rw [pow_succ, ih, ← Units.val_mul, ← invOneSubPow_add]

private lemma subst_exp_C_mul_eq_mk_sum {R : Type*} [CommRing R] [Algebra ℚ R] {b : R⟦X⟧}
    (hb0 : HasSubst b) (a : ℕ → ℕ → ℕ) (ha_lt : ∀ {n k}, n < k → a n k = 0)
    (hpow : ∀ k, b ^ k = (k.factorial : R) •
      mk fun n ↦ algebraMap ℚ R ((a n k : ℚ) / (n.factorial : ℚ))) (x : R) :
    (exp R).subst (C x * b) = mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) *
      ∑ k ∈ range (n + 1), (a n k : R) * x ^ k := by
  ext n; rw [coeff_subst' hb0.mul_right, coeff_mk, mul_sum]
  have hterm : ∀ k : ℕ, coeff k (exp R) • coeff n ((C x * b) ^ k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * ((a n k : R) * x ^ k) := fun k ↦ by
    rw [mul_pow, ← map_pow, hpow k, smul_eq_C_mul, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_mk,
      coeff_exp, smul_eq_mul, ← mul_assoc]
    have hfac : algebraMap ℚ R (1 / (k.factorial : ℚ)) * (x ^ k * (k.factorial : R)) = x ^ k := by
      rw [mul_comm (x ^ k), ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_mul]
    rw [hfac, mul_comm (x ^ k), one_div, ← map_natCast (algebraMap ℚ R), ← mul_assoc, ← map_mul,
      div_eq_mul_inv, mul_comm (a n k : ℚ)]
  simp_rw [hterm]; refine finsum_eq_sum_of_support_subset _ (s := range (n + 1)) fun k hk ↦ ?_
  rw [Function.mem_support] at hk; by_contra hkn; apply hk
  rw [ha_lt (Nat.lt_of_not_ge fun hle ↦ hkn (mem_range.mpr (Nat.lt_succ_of_le hle))),
    Nat.cast_zero, zero_mul, mul_zero]

/-- Formal EGF $\exp(x (e^X - 1)) = \sum_{n=0}^{\infty} \frac{B_n(x)}{n!} X^n$. -/
theorem subst_exp_C_mul_exp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (exp R).subst (C x * (exp R - 1)) =
      mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * (Polynomial.bellPoly R n).eval x := by
  simp_rw [Polynomial.eval_bellPoly]; exact subst_exp_C_mul_eq_mk_sum HasSubst.exp_sub_one
    Nat.stirlingSecond Nat.stirlingSecond_eq_zero_of_lt
    exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow x

/-- The $k$-th formal EGF $\sum_{n=0}^{\infty} \frac{L(n, k)}{n!} X^n \in R\llbracket X \rrbracket$
of `Nat.lahNumber`. -/
def lahPow (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.lahNumber n k : ℚ) / (n.factorial : ℚ))
section LahSeries
variable {R : Type*} [CommRing R] [Algebra ℚ R]
theorem lahPow_def (k : ℕ) : lahPow R k =
    PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.lahNumber n k : ℚ) / (n.factorial : ℚ)) := rfl

@[simp, grind =] theorem coeff_lahPow (k n : ℕ) :
    coeff n (lahPow R k) = algebraMap ℚ R ((Nat.lahNumber n k : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk _ _

@[simp] theorem constantCoeff_lahPow (k : ℕ) :
    constantCoeff (lahPow R k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lahPow]; cases k <;> simp

@[simp] theorem map_lahPow {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) :
    map f (lahPow R k) = lahPow S k := by ext n; simp [RingHom.map_rat_algebraMap]

@[simp] theorem lahPow_zero : lahPow R 0 = 1 := by ext n; cases n <;> simp

/-- Formal power-series identity $\bigl(\frac{1}{1 - X} - 1\bigr)^k = k!\, L_k(X)$. -/
theorem invOneSubPow_one_sub_one_pow_eq_factorial_smul_lahPow (k : ℕ) :
    ((invOneSubPow R 1 : R⟦X⟧) - 1) ^ k = (k.factorial : R) • lahPow R k := by
  rcases k with _ | k; · simp
  rw [invOneSubPow_one_sub_one_eq_X_mul, mul_pow, invOneSubPow_one_pow_eq]; ext n
  rw [coeff_X_pow_mul', coeff_smul, coeff_lahPow, smul_eq_mul,
    ← map_natCast (algebraMap ℚ R), ← map_mul]
  split_ifs with hge
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [Nat.add_sub_cancel_left, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]
    have hnat := Nat.factorial_succ_mul_lahNumber_succ (k + m) k
    rw [show k + m + 1 = k + 1 + m by omega] at hnat
    have hq : ((k + 1).factorial : ℚ) * (Nat.lahNumber (k + 1 + m) (k + 1) : ℚ) =
        ((k + 1 + m).factorial : ℚ) * ((k + m).choose k : ℚ) := by exact_mod_cast hnat
    rw [← mul_div_assoc, hq, mul_div_cancel_left₀ _
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_natCast]
  · rw [Nat.lahNumber_eq_zero_of_lt (by omega : n < k + 1)]; simp

/-- Divided EGF $L_k(X) = \frac{1}{k!} \bigl(\frac{1}{1 - X} - 1\bigr)^k$ of `Nat.lahNumber`. -/
theorem lahPow_eq_inv_factorial_smul_pow (k : ℕ) :
    lahPow R k = algebraMap ℚ R (1 / (k.factorial : ℚ)) • ((invOneSubPow R 1 : R⟦X⟧) - 1) ^ k := by
  rw [invOneSubPow_one_sub_one_pow_eq_factorial_smul_lahPow, smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_smul]

/-- Formal EGF $\exp\bigl(x \bigl(\frac{1}{1 - X} - 1\bigr)\bigr) = \sum_{n=0}^{\infty}
\frac{LB_n(x)}{n!} X^n$ of `Polynomial.lahBellPoly`. -/
theorem subst_exp_C_mul_invOneSubPow_sub_one (x : R) :
    (exp R).subst (C x * ((invOneSubPow R 1 : R⟦X⟧) - 1)) =
      mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * (Polynomial.lahBellPoly R n).eval x := by
  simp_rw [Polynomial.eval_lahBellPoly]; exact subst_exp_C_mul_eq_mk_sum
    (invOneSubPow_one_sub_one_eq_X_mul (R := R) ▸ HasSubst.X'.mul_left) Nat.lahNumber
    Nat.lahNumber_eq_zero_of_lt invOneSubPow_one_sub_one_pow_eq_factorial_smul_lahPow x
end LahSeries
end PowerSeries

/-! ### Convergent real exponential generating series for Lah numbers and Lah--Bell polynomials -/

section LahAnalytic
private lemma taylorSeries_complex_exp_zero :
    TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
  ext n; have hexp : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 :=
    Complex.exp_eq_exp_ℂ ▸ NormedSpace.exp_hasFPowerSeriesAt_zero
  rw [hexp.coeff_taylorSeries, PowerSeries.coeff_exp, eq_ratCast]
  change (NormedSpace.expSeries ℂ ℂ n) (fun _ ↦ 1) = _; rw [NormedSpace.expSeries_apply_eq]; simp

private lemma taylorSeries_complex_inv_one_sub_sub_one :
    TauCeti.taylorSeries (fun w : ℂ ↦ 1 / (1 - w) - 1) 0 =
      (PowerSeries.invOneSubPow ℂ 1 : ℂ⟦X⟧) - 1 := by
  let g : ℂ → ℂ := fun w ↦ 1 / (1 - w); let q : ℂ → ℂ := fun w ↦ 1 - w
  have hg : AnalyticAt ℂ g 0 := analyticAt_const.div (analyticAt_const.sub analyticAt_id) (by simp)
  have hq : AnalyticAt ℂ q 0 := analyticAt_const.sub analyticAt_id
  have hq_ts : TauCeti.taylorSeries q 0 = 1 - PowerSeries.X := by
    have hq_eq : q = (fun _ ↦ (1 : ℂ)) + (fun _ ↦ (-1 : ℂ)) * (fun w : ℂ ↦ w - 0) :=
      funext fun w ↦ by simp [q, sub_eq_add_neg]
    rw [hq_eq, TauCeti.taylorSeries_add analyticAt_const
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)),
      TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.sub analyticAt_const),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const]
    simp [sub_eq_add_neg]
  have hprod : q * g =ᶠ[nhds (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1)] with w hw
    exact mul_one_div_cancel (sub_ne_zero.mpr hw.symm)
  have hmul : (1 - PowerSeries.X) * TauCeti.taylorSeries g 0 = 1 := by
    rw [← hq_ts, ← TauCeti.taylorSeries_mul hq hg, TauCeti.taylorSeries_congr hprod,
      TauCeti.taylorSeries_const, map_one]
  have hunit := (PowerSeries.invOneSubPow ℂ 1).val_inv
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at hunit
  have hg_ts : TauCeti.taylorSeries g 0 = (PowerSeries.invOneSubPow ℂ 1 : ℂ⟦X⟧) := by
    rw [← one_mul (TauCeti.taylorSeries g 0), ← hunit, mul_assoc, hmul, mul_one]
  rw [show (fun w : ℂ ↦ 1 / (1 - w) - 1) = g + fun _ ↦ (-1 : ℂ) from
    funext fun _ ↦ by simp [g, sub_eq_add_neg],
    TauCeti.taylorSeries_add hg analyticAt_const, hg_ts, TauCeti.taylorSeries_const,
    map_neg, map_one, sub_eq_add_neg]

private lemma differentiableAt_inv_one_sub_sub_one {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (fun z : ℂ ↦ 1 / (1 - z) - 1) w := by
  have hw1 : 1 - w ≠ 0 := fun h0 ↦ by
    have hnorm : ‖w‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    have hlt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    linarith
  exact ((differentiableAt_const 1).div ((differentiableAt_const 1).sub differentiableAt_id)
    hw1).sub (differentiableAt_const 1)

private lemma analyticAt_and_taylorSeries_range_sum (m : ℕ) (g : ℕ → ℂ → ℂ)
    (hg : ∀ k ∈ range m, AnalyticAt ℂ (g k) 0) :
    AnalyticAt ℂ (fun w : ℂ ↦ ∑ k ∈ range m, g k w) 0 ∧
      TauCeti.taylorSeries (fun w : ℂ ↦ ∑ k ∈ range m, g k w) 0 =
        ∑ k ∈ range m, TauCeti.taylorSeries (g k) 0 := by
  induction m with
  | zero => simp only [range_zero, sum_empty]; exact ⟨analyticAt_const, by simp⟩
  | succ m ih =>
    obtain ⟨han, hts⟩ := ih fun k hk ↦ hg k (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)))
    have hgm := hg m (mem_range.mpr (Nat.lt_succ_self m))
    rw [show (fun w : ℂ ↦ ∑ k ∈ range (m + 1), g k w) = (fun w ↦ ∑ k ∈ range m, g k w) + g m from
      funext fun w ↦ sum_range_succ (fun k ↦ g k w) m]
    exact ⟨han.add hgm, by rw [TauCeti.taylorSeries_add han hgm, hts, sum_range_succ]⟩

private lemma taylorSeries_comp_of_eq_zero {F u : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0) : TauCeti.taylorSeries (fun w : ℂ ↦ F (u w)) 0 =
      (TauCeti.taylorSeries F 0).subst (TauCeti.taylorSeries u 0) := by
  have hexp : ∀ (N : ℕ) (z : ℂ), F z =
      (∑ k ∈ range N, PowerSeries.coeff k (TauCeti.taylorSeries F 0) * z ^ k) +
        z ^ N * ((Function.swap dslope 0)^[N] F z) := fun N z ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, sum_range_succ, Function.iterate_succ_apply']
      have hd := sub_smul_dslope ((Function.swap dslope 0)^[N] F) 0 z
      rw [sub_zero, smul_eq_mul, ← TauCeti.coeff_taylorSeries F 0 N] at hd
      rw [eq_add_of_sub_eq' hd.symm]; ring
  have hu_fac : ∀ w : ℂ, u w = w * dslope u 0 w := fun w ↦ by
    have hd := sub_smul_dslope u 0 w; rw [sub_zero, hu0, sub_zero, smul_eq_mul] at hd; exact hd.symm
  have hiter_an : ∀ N : ℕ, AnalyticAt ℂ ((Function.swap dslope 0)^[N] F) 0 := fun N ↦ by
    induction N with
    | zero => exact hF
    | succ _ ih => rw [Function.iterate_succ_apply']; exact ih.dslope 0
  have hu_const : PowerSeries.constantCoeff (TauCeti.taylorSeries u 0) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries,
      Function.iterate_zero_apply, hu0]
  ext n; let g : ℕ → ℂ → ℂ := fun k w ↦ PowerSeries.coeff k (TauCeti.taylorSeries F 0) * u w ^ k
  let G : ℂ → ℂ := fun w ↦ dslope u 0 w ^ (n + 1) * ((Function.swap dslope 0)^[n + 1] F (u w))
  obtain ⟨hS_an, hS_ts⟩ := analyticAt_and_taylorSeries_range_sum (n + 1) g
    (fun k _ ↦ analyticAt_const.mul (hu.pow k))
  have hG_an : AnalyticAt ℂ G 0 :=
    ((hu.dslope 0).pow (n + 1)).mul ((hiter_an (n + 1)).comp_of_eq hu hu0)
  have hid_an : AnalyticAt ℂ ((fun w : ℂ ↦ w - 0) ^ (n + 1)) 0 :=
    (analyticAt_id.sub analyticAt_const).pow (n + 1)
  have hdecomp : (fun w : ℂ ↦ F (u w)) =
      (fun w ↦ ∑ k ∈ range (n + 1), g k w) + (fun w : ℂ ↦ w - 0) ^ (n + 1) * G := by
    ext w; simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, sub_zero, g, G]
    rw [hexp (n + 1) (u w), show u w ^ (n + 1) = w ^ (n + 1) * dslope u 0 w ^ (n + 1) by
      rw [hu_fac w, mul_pow], mul_assoc]
  rw [hdecomp, TauCeti.taylorSeries_add hS_an (hid_an.mul hG_an),
    TauCeti.taylorSeries_mul hid_an hG_an,
    TauCeti.taylorSeries_pow (analyticAt_id.sub analyticAt_const) (n + 1),
    TauCeti.taylorSeries_sub_const, map_add, PowerSeries.coeff_X_pow_mul',
    ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega), add_zero, hS_ts, map_sum,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hu_const)]; symm
  refine (finsum_eq_sum_of_support_subset _ (s := range (n + 1)) fun k hk ↦ ?_).trans ?_
  · rw [Function.mem_support] at hk; by_contra hkn; apply hk
    rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hu_const, ordBellPoly_eq_zero_of_lt
      (Nat.lt_of_not_ge fun hle ↦ hkn (mem_range.mpr (Nat.lt_succ_of_le hle))), smul_zero]
  · refine sum_congr rfl fun k _ ↦ ?_
    change _ = PowerSeries.coeff n (TauCeti.taylorSeries
      ((fun _ : ℂ ↦ PowerSeries.coeff k (TauCeti.taylorSeries F 0)) * u ^ k) 0)
    rw [TauCeti.taylorSeries_mul analyticAt_const (hu.pow k), TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_pow hu k, PowerSeries.coeff_C_mul, smul_eq_mul]

private lemma real_hasSum_of_complex_ball {h : ℂ → ℂ} (a : ℕ → ℝ) (L : ℝ) {t : ℝ} (ht : |t| < 1)
    (hh_an : AnalyticAt ℂ h 0) (hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hcoeff : ∀ n, PowerSeries.coeff n (TauCeti.taylorSeries h 0) = ((a n : ℂ) / (n.factorial : ℂ)))
    (hval : h (t : ℂ) = (L : ℂ)) : HasSum (fun n : ℕ ↦ a n * t ^ n / (n.factorial : ℝ)) L := by
  have hz : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have hsumC : HasSum (fun n : ℕ ↦ (((a n * t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ)) (L : ℂ) := by
    rw [← hval]; refine (Complex.hasSum_taylorSeries_on_ball hh_diff hz).congr_fun fun n ↦ ?_
    have hc : (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0 =
        PowerSeries.coeff n (TauCeti.taylorSeries h 0) := by
      rw [hh_an.hasFPowerSeriesAt.coeff_taylorSeries,
        FormalMultilinearSeries.coeff_ofScalars, div_eq_inv_mul]
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hc, hcoeff n]; push_cast; ring
  have hRe := Complex.hasSum_re hsumC
  rw [Complex.ofReal_re] at hRe; exact hRe.congr_fun fun _ ↦ Complex.ofReal_re _

namespace Real
/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} L(n, k) \frac{t^n}{n!} = \frac{1}{k!} \bigl(\frac{1}{1 - t} - 1\bigr)^k$
for $|t| < 1$. -/
theorem hasSum_lahNumber_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.lahNumber n k : ℝ) * t ^ n / (n.factorial : ℝ))
      ((1 / (1 - t) - 1) ^ k / (k.factorial : ℝ)) := by
  let u : ℂ → ℂ := fun w ↦ 1 / (1 - w) - 1
  have hu_an : AnalyticAt ℂ u 0 :=
    (analyticAt_const.div (analyticAt_const.sub analyticAt_id) (by simp)).sub analyticAt_const
  have hts : TauCeti.taylorSeries (u ^ k) 0 = (k.factorial : ℂ) • PowerSeries.lahPow ℂ k := by
    rw [TauCeti.taylorSeries_pow hu_an k, taylorSeries_complex_inv_one_sub_sub_one,
      PowerSeries.invOneSubPow_one_sub_one_pow_eq_factorial_smul_lahPow]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsum := real_hasSum_of_complex_ball (h := u ^ k)
    (fun n ↦ (k.factorial : ℝ) * (Nat.lahNumber n k : ℝ)) ((1 / (1 - t) - 1) ^ k) ht (hu_an.pow k)
    (fun _ hw ↦ ((differentiableAt_inv_one_sub_sub_one hw).pow k).differentiableWithinAt)
    (fun n ↦ by
      rw [hts, PowerSeries.coeff_smul, PowerSeries.coeff_lahPow, smul_eq_mul, eq_ratCast]
      push_cast; ring)
    (by simp only [u, Pi.pow_apply]; push_cast; rfl)
  exact (hsum.div_const (k.factorial : ℝ)).congr_fun fun _ ↦ by field_simp [hk0]

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} LB_n(x) \frac{t^n}{n!} = \exp\!\bigl(x \bigl(\frac{1}{1 - t} - 1\bigr)\bigr)$
of `Polynomial.lahBellPoly` for $|t| < 1$. -/
theorem hasSum_lahBellPoly_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Polynomial.lahBellPoly ℝ n).eval x * t ^ n / (n.factorial : ℝ))
      (Real.exp (x * (1 / (1 - t) - 1))) := by
  let u : ℂ → ℂ := fun w ↦ (x : ℂ) * (1 / (1 - w) - 1)
  have hu0_an : AnalyticAt ℂ (fun w : ℂ ↦ 1 / (1 - w) - 1) 0 :=
    (analyticAt_const.div (analyticAt_const.sub analyticAt_id) (by simp)).sub analyticAt_const
  have hu_an : AnalyticAt ℂ u 0 := analyticAt_const.mul hu0_an
  have hu0 : u 0 = 0 := by simp [u]
  have hts : TauCeti.taylorSeries (fun w ↦ Complex.exp (u w)) 0 = PowerSeries.mk fun n ↦
      algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) * (Polynomial.lahBellPoly ℂ n).eval (x : ℂ) := by
    have hu_ts : TauCeti.taylorSeries u 0 =
        PowerSeries.C (x : ℂ) * ((PowerSeries.invOneSubPow ℂ 1 : ℂ⟦X⟧) - 1) := by
      change TauCeti.taylorSeries ((fun _ : ℂ ↦ (x : ℂ)) * (fun w : ℂ ↦ 1 / (1 - w) - 1)) 0 = _
      rw [TauCeti.taylorSeries_mul analyticAt_const hu0_an, TauCeti.taylorSeries_const,
        taylorSeries_complex_inv_one_sub_sub_one]
    rw [taylorSeries_comp_of_eq_zero analyticAt_cexp hu_an hu0, taylorSeries_complex_exp_zero,
      hu_ts, PowerSeries.subst_exp_C_mul_invOneSubPow_sub_one]
  exact real_hasSum_of_complex_ball (h := fun w ↦ Complex.exp (u w))
    (fun n ↦ (Polynomial.lahBellPoly ℝ n).eval x) (Real.exp (x * (1 / (1 - t) - 1))) ht
    (analyticAt_cexp.comp_of_eq hu_an hu0)
    (fun w hw ↦ (Complex.differentiable_exp.differentiableAt.comp w
      ((differentiableAt_const (x : ℂ)).mul
        (differentiableAt_inv_one_sub_sub_one hw))).differentiableWithinAt)
    (fun n ↦ by
      rw [hts, PowerSeries.coeff_mk, eq_ratCast, Polynomial.eval_lahBellPoly,
        Polynomial.eval_lahBellPoly]; push_cast; ring)
    (by simp only [u]; rw [Complex.ofReal_exp]; congr 1; push_cast; rfl)
end Real
end LahAnalytic

/-! ### Exponential partial Bell polynomials and complete Bell polynomials -/

namespace Combinatorics

section PartialBellCommSemiring
variable {R : Type*} [CommSemiring R]
/-- The exponential partial Bell polynomial $B_{n, k}(x_1, x_2, \dots)$ evaluated on a $1$-indexed
sequence `x : ℕ → R` (`x 0` unused). -/
def expPartialBellPoly : ℕ → ℕ → (ℕ → R) → R
  | 0, 0, _ => 1 | _ + 1, 0, _ => 0 | 0, _ + 1, _ => 0
  | n + 1, k + 1, x =>
      ∑ j ∈ Finset.Icc 1 (n + 1),
        (n.choose (j - 1) : R) * x j * expPartialBellPoly (n + 1 - j) k x

@[simp] theorem expPartialBellPoly_zero_zero (x : ℕ → R) : expPartialBellPoly 0 0 x = 1 := rfl

@[simp] theorem expPartialBellPoly_succ_zero (n : ℕ) (x : ℕ → R) :
    expPartialBellPoly (n + 1) 0 x = 0 := rfl

@[simp] theorem expPartialBellPoly_zero_succ (k : ℕ) (x : ℕ → R) :
    expPartialBellPoly 0 (k + 1) x = 0 := rfl

/-- Binomial recurrence for `expPartialBellPoly (n + 1) (k + 1) x`. -/
theorem expPartialBellPoly_succ_succ (n k : ℕ) (x : ℕ → R) :
    expPartialBellPoly (n + 1) (k + 1) x =
      ∑ j ∈ Finset.Icc 1 (n + 1),
        (n.choose (j - 1) : R) * x j * expPartialBellPoly (n + 1 - j) k x :=
  rfl

theorem expPartialBellPoly_def (n k : ℕ) (x : ℕ → R) :
    expPartialBellPoly n k x = match n, k with
      | 0, 0 => 1 | _ + 1, 0 => 0 | 0, _ + 1 => 0
      | m + 1, l + 1 =>
          ∑ j ∈ Finset.Icc 1 (m + 1),
            (m.choose (j - 1) : R) * x j * expPartialBellPoly (m + 1 - j) l x := by
  cases n <;> cases k <;> rfl

/-- Vanishing above the main diagonal: $B_{n, k}(x) = 0$ whenever $n < k$. -/
theorem expPartialBellPoly_eq_zero_of_lt {n k : ℕ} (h : n < k) (x : ℕ → R) :
    expPartialBellPoly n k x = 0 := by
  induction k generalizing n with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ k ih =>
    rcases n with _ | n; · exact expPartialBellPoly_zero_succ k x
    rw [expPartialBellPoly_succ_succ]
    exact sum_eq_zero fun j hj ↦ by rw [mem_Icc] at hj; rw [ih (by omega), mul_zero]

/-- Main-diagonal evaluation $B_{n, n}(x) = x_1^n$. -/
@[simp] theorem expPartialBellPoly_self (n : ℕ) (x : ℕ → R) :
    expPartialBellPoly n n x = x 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [expPartialBellPoly_succ_succ, sum_eq_single 1]; · simp [ih, pow_succ']
    · intro j hj _; rw [mem_Icc] at hj; rw [expPartialBellPoly_eq_zero_of_lt (by omega), mul_zero]
    · exact fun h1 ↦ absurd (mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩) h1

/-- First-column evaluation $B_{n, 1}(x) = x_n$ for $n \ge 1$. -/
theorem expPartialBellPoly_one {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    expPartialBellPoly n 1 x = x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [expPartialBellPoly_succ_succ, sum_eq_single (m + 1)]; · simp
  · intro j hj _; rw [mem_Icc] at hj
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m + 1 - j by omega)
    rw [hr, expPartialBellPoly_succ_zero, mul_zero]
  · exact fun hm ↦ absurd (mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩) hm

/-- Sharp support congruence: $B_{n, k}(x)$ depends only on $x_1, \dots, x_{n - k + 1}$. -/
theorem expPartialBellPoly_congr {n k : ℕ} {x y : ℕ → R}
    (h : ∀ j, 1 ≤ j → j ≤ n - k + 1 → x j = y j) :
    expPartialBellPoly n k x = expPartialBellPoly n k y := by
  induction k generalizing n with
  | zero => cases n <;> rfl
  | succ k ih =>
    rcases n with _ | n; · rfl
    rcases lt_or_ge n k with hlt | _
    · rw [expPartialBellPoly_eq_zero_of_lt (Nat.succ_lt_succ hlt),
        expPartialBellPoly_eq_zero_of_lt (Nat.succ_lt_succ hlt)]
    · rw [expPartialBellPoly_succ_succ, expPartialBellPoly_succ_succ]
      refine sum_congr rfl fun j hj ↦ ?_; rw [mem_Icc] at hj
      rcases lt_or_ge (n + 1 - j) k with hlt' | _
      · rw [expPartialBellPoly_eq_zero_of_lt hlt', expPartialBellPoly_eq_zero_of_lt hlt',
          mul_zero, mul_zero]
      · rw [h j hj.1 (by omega), ih fun m hm1 _ ↦ h m hm1 (by omega)]

/-- Commutative semiring homomorphisms preserve `expPartialBellPoly`. -/
theorem map_expPartialBellPoly {S : Type*} [CommSemiring S] (f : R →+* S) (n k : ℕ) (x : ℕ → R) :
    f (expPartialBellPoly n k x) = expPartialBellPoly n k (fun m ↦ f (x m)) := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ _ ih =>
    rcases n with _ | _; · simp
    rw [expPartialBellPoly_succ_succ, expPartialBellPoly_succ_succ, map_sum]
    exact sum_congr rfl fun _ _ ↦ by simp [ih]

/-- Homogeneity in the sequence: $B_{n, k}(c x) = c^k B_{n, k}(x)$. -/
theorem expPartialBellPoly_smul (n k : ℕ) (c : R) (x : ℕ → R) :
    expPartialBellPoly n k (fun m ↦ c * x m) = c ^ k * expPartialBellPoly n k x := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ _ ih =>
    rcases n with _ | _; · simp
    rw [expPartialBellPoly_succ_succ, expPartialBellPoly_succ_succ, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [ih, pow_succ']; ring

/-- Weight homogeneity: $B_{n, k}(r^m x_m) = r^n B_{n, k}(x)$. -/
theorem expPartialBellPoly_pow_mul (n k : ℕ) (r : R) (x : ℕ → R) :
    expPartialBellPoly n k (fun m ↦ r ^ m * x m) = r ^ n * expPartialBellPoly n k x := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    rcases n with _ | n; · simp
    rw [expPartialBellPoly_succ_succ, expPartialBellPoly_succ_succ, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_; rw [mem_Icc] at hj
    rw [ih, show (n.choose (j - 1) : R) * (r ^ j * x j) *
        (r ^ (n + 1 - j) * expPartialBellPoly (n + 1 - j) k x) =
      (r ^ j * r ^ (n + 1 - j)) *
        ((n.choose (j - 1) : R) * x j * expPartialBellPoly (n + 1 - j) k x) by ring,
      ← pow_add, Nat.add_sub_of_le hj.2]

/-- The $n$-th complete exponential Bell polynomial $B_n(x) = \sum_{k=0}^{n} B_{n, k}(x)$. -/
def expCompleteBellPoly (n : ℕ) (x : ℕ → R) : R :=
  ∑ k ∈ Finset.range (n + 1), expPartialBellPoly n k x

theorem expCompleteBellPoly_def (n : ℕ) (x : ℕ → R) :
    expCompleteBellPoly n x = ∑ k ∈ Finset.range (n + 1), expPartialBellPoly n k x := rfl

@[simp] theorem expCompleteBellPoly_zero (x : ℕ → R) : expCompleteBellPoly 0 x = 1 := by
  simp [expCompleteBellPoly_def]

/-- First complete Bell polynomial $B_1(x) = x_1$. -/
theorem expCompleteBellPoly_one (x : ℕ → R) : expCompleteBellPoly 1 x = x 1 := by
  rw [expCompleteBellPoly_def, sum_range_succ, sum_range_one]; simp

/-- Support congruence: $B_n(x)$ depends only on $x_1, \dots, x_n$. -/
theorem expCompleteBellPoly_congr {n : ℕ} {x y : ℕ → R} (h : ∀ j, 1 ≤ j → j ≤ n → x j = y j) :
    expCompleteBellPoly n x = expCompleteBellPoly n y := by
  rw [expCompleteBellPoly_def, expCompleteBellPoly_def]; refine sum_congr rfl fun k _ ↦ ?_
  rcases lt_or_ge n k with hlt | _
  · rw [expPartialBellPoly_eq_zero_of_lt hlt, expPartialBellPoly_eq_zero_of_lt hlt]
  · rcases k with _ | k; · cases n <;> simp
    exact expPartialBellPoly_congr fun j hj1 hj2 ↦ h j hj1 (by omega)

/-- Commutative semiring homomorphisms preserve `expCompleteBellPoly`. -/
theorem map_expCompleteBellPoly {S : Type*} [CommSemiring S] (f : R →+* S) (n : ℕ) (x : ℕ → R) :
    f (expCompleteBellPoly n x) = expCompleteBellPoly n (fun m ↦ f (x m)) := by
  rw [expCompleteBellPoly_def, expCompleteBellPoly_def, map_sum]
  exact sum_congr rfl fun k _ ↦ map_expPartialBellPoly f n k x
end PartialBellCommSemiring

section PartialBellRatAlgebra
variable {R : Type*} [CommRing R] [Algebra ℚ R]
/-- Bridge $B_{n, k}(x) = \frac{n!}{k!} \widehat{B}_{n, k}(x_1 / 1!, x_2 / 2!, \dots)$ over a
commutative $\mathbb{Q}$-algebra $R$. -/
theorem expPartialBellPoly_eq_ordBellPoly (n k : ℕ) (x : ℕ → R) :
    expPartialBellPoly n k x = algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
      ordBellPoly n k (fun j ↦ algebraMap ℚ R (1 / (j.factorial : ℚ)) * x j) := by
  let y : ℕ → R := fun j ↦ algebraMap ℚ R (1 / (j.factorial : ℚ)) * x j
  change expPartialBellPoly n k x =
    algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) * ordBellPoly n k y
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    rcases n with _ | n; · simp
    let f : R⟦X⟧ := PowerSeries.mk fun m ↦ if m = 0 then 0 else y m
    have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
    have hpow : ∀ m r, PowerSeries.coeff m (f ^ r) = ordBellPoly m r y := fun m r ↦ by
      rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf0]
      exact ordBellPoly_congr fun j hj1 _ ↦ by simp [f, Nat.ne_of_gt hj1]
    have hd := congrArg (PowerSeries.coeff n) (PowerSeries.derivative_pow f (k + 1))
    rw [Nat.add_sub_cancel, PowerSeries.coeff_derivative, hpow (n + 1) (k + 1),
      ← Nat.cast_add_one] at hd
    have hd_rhs : PowerSeries.coeff n (((k + 1 : ℕ) : R⟦X⟧) * f ^ k * d⁄dX f) = ((k + 1 : ℕ) : R) *
        ∑ j ∈ Icc 1 (n + 1), (y j * (j : R)) * ordBellPoly (n + 1 - j) k y := by
      rw [show ((k + 1 : ℕ) : R⟦X⟧) * f ^ k * d⁄dX f =
          PowerSeries.C ((k + 1 : ℕ) : R) * (d⁄dX f * f ^ k) by
        rw [← map_natCast (PowerSeries.C (R := R))]; ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; congr 1
      refine sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ mem_Icc.mpr ⟨Nat.succ_pos i, by rw [mem_range] at hi; omega⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun j hj ↦ ⟨j - 1, by rw [mem_Icc] at hj; exact mem_range.mpr (by omega),
          by rw [mem_Icc] at hj; omega⟩) fun i _ ↦ ?_
      rw [PowerSeries.coeff_derivative, hpow (n - i) k, show n + 1 - (i + 1) = n - i by omega]
      simp [f]
    have hscale : algebraMap ℚ R (((n + 1).factorial : ℚ) / ((k + 1).factorial : ℚ)) *
          ordBellPoly (n + 1) (k + 1) y = algebraMap ℚ R ((n.factorial : ℚ) /
            ((k + 1).factorial : ℚ)) * (ordBellPoly (n + 1) (k + 1) y * ((n + 1 : ℕ) : R)) := by
      rw [mul_comm (ordBellPoly _ _ _), ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul]
      congr 2; rw [Nat.factorial_succ n]; push_cast; ring
    rw [hd_rhs] at hd; rw [hscale, hd, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_sum, expPartialBellPoly_succ_succ]; symm; refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_Icc] at hj; obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj.1
    have hin : i ≤ n := by omega
    rw [show n + 1 - (i + 1) = n - i by omega, Nat.add_sub_cancel, ih (n - i)]; simp only [y]
    have hrat : ((n.factorial : ℚ) / ((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ)) *
          (1 / ((i + 1).factorial : ℚ)) * (((i + 1 : ℕ) : ℚ)) =
        (n.choose i : ℚ) * (((n - i).factorial : ℚ) / (k.factorial : ℚ)) := by
      have hch : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) = n.factorial :=
        by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hi1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
      rw [Nat.factorial_succ k, Nat.factorial_succ i]
      push_cast at hch ⊢; field_simp [hk0, hi0, hk1, hi1]; linarith
    calc algebraMap ℚ R ((n.factorial : ℚ) / ((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ)) *
          ((algebraMap ℚ R (1 / ((i + 1).factorial : ℚ)) * x (i + 1) * ((i + 1 : ℕ) : R)) *
            ordBellPoly (n - i) k y)
        = (algebraMap ℚ R ((n.factorial : ℚ) / ((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ)) *
            algebraMap ℚ R (1 / ((i + 1).factorial : ℚ)) *
              algebraMap ℚ R ((i + 1 : ℕ) : ℚ)) * x (i + 1) * ordBellPoly (n - i) k y := by
            rw [map_natCast (algebraMap ℚ R) (i + 1)]; ring
      _ = (n.choose i : R) * x (i + 1) * (algebraMap ℚ R (((n - i).factorial : ℚ) /
            (k.factorial : ℚ)) * ordBellPoly (n - i) k y) := by
            rw [← map_mul, ← map_mul, hrat, map_mul, map_natCast]; ring

/-- Comtet's multinomial expansion of `expPartialBellPoly n k x` for `k ≤ n`. -/
theorem expPartialBellPoly_eq_sum_multinomial {n k : ℕ} (hkn : k ≤ n) (x : ℕ → R) :
    expPartialBellPoly n k x =
      ∑ c ∈ (Fintype.piFinset fun _ : Fin (n - k + 1) ↦ Finset.range (k + 1)).filter
          (fun c ↦ (∑ i, c i = k) ∧ (∑ i : Fin (n - k + 1), (i.val + 1) * c i = n)),
        algebraMap ℚ R ((n.factorial : ℚ) / (∏ i, ((c i).factorial : ℚ))) *
          ∏ i : Fin (n - k + 1),
            (algebraMap ℚ R (1 / (((i.val + 1).factorial : ℚ))) * x (i.val + 1)) ^ c i := by
  set M := n - k + 1; let y : ℕ → R := fun m ↦ algebraMap ℚ R (1 / (m.factorial : ℚ)) * x m
  let z : Fin M → R := fun i ↦ y (i.val + 1)
  have hp_eq : (∑ m ∈ Icc 1 M, Polynomial.C (y m) * (Polynomial.X : R[X]) ^ m) =
      ∑ i : Fin M, Polynomial.C (z i) * (Polynomial.X : R[X]) ^ (i.val + 1) :=
    (sum_bij (fun (i : Fin M) _ ↦ i.val + 1) (fun i _ ↦ mem_Icc.mpr ⟨Nat.succ_pos i.val, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun m hm ↦ by
        rw [mem_Icc] at hm; have hm1 := hm.1; have hm2 := hm.2
        exact ⟨⟨m - 1, by omega⟩, mem_univ _, Nat.sub_add_cancel hm1⟩) fun _ _ ↦ rfl).symm
  have hprod_term : ∀ c : Fin M → ℕ,
      ∏ i : Fin M, (Polynomial.C (z i) * (Polynomial.X : R[X]) ^ (i.val + 1)) ^ c i =
        Polynomial.C (∏ i : Fin M, z i ^ c i) *
          (Polynomial.X : R[X]) ^ (∑ i : Fin M, (i.val + 1) * c i) := fun _ ↦ by
    simp_rw [mul_pow, ← map_pow, ← pow_mul, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff n)
    (hp_eq ▸ sum_pow_eq_sum_piAntidiag (univ : Finset (Fin M))
      (fun i : Fin M ↦ Polynomial.C (z i) * (Polynomial.X : R[X]) ^ (i.val + 1)) k)
  rw [Polynomial.coeff_pow_sum_Icc, Polynomial.finsetSum_coeff] at hcoeff
  simp_rw [hprod_term, ← map_natCast (Polynomial.C (R := R)), ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
  have hset : ((univ : Finset (Fin M)).piAntidiag k).filter
        (fun c ↦ n = ∑ i : Fin M, (i.val + 1) * c i) =
      (Fintype.piFinset fun _ : Fin M ↦ range (k + 1)).filter
        (fun c ↦ (∑ i, c i = k) ∧ (∑ i : Fin M, (i.val + 1) * c i = n)) := by
    ext c; simp only [mem_filter, mem_piAntidiag, mem_univ, imp_true_iff, and_true,
      Fintype.mem_piFinset, mem_range]
    refine ⟨fun ⟨hs, hn⟩ ↦ ⟨fun i ↦ Nat.lt_succ_of_le ?_, hs, hn.symm⟩,
      fun ⟨_, hs, hn⟩ ↦ ⟨hs, hn.symm⟩⟩
    rw [← hs]; exact single_le_sum (fun j _ ↦ Nat.zero_le (c j)) (mem_univ i)
  have hM_eq : M = n + 1 - k := (Nat.sub_add_comm hkn).symm
  have htr : expPartialBellPoly n k x =
      expPartialBellPoly n k (fun m ↦ if m ≤ M then x m else 0) :=
    expPartialBellPoly_congr fun j _ hjM ↦ by
      have hjM' : j ≤ M := by rw [hM_eq]; omega
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hjM' h).symm
  rw [← sum_filter, hset] at hcoeff
  rw [htr, expPartialBellPoly_eq_ordBellPoly, show (fun j ↦ algebraMap ℚ R (1 / (j.factorial : ℚ)) *
      (if j ≤ M then x j else 0)) = fun m ↦ if m ≤ M then y m else 0 from
    funext fun _ ↦ by rw [mul_ite, mul_zero], hcoeff, mul_sum]
  refine sum_congr rfl fun c hc ↦ ?_
  have hspec := Nat.multinomial_spec (univ : Finset (Fin M)) c
  rw [(mem_filter.mp hc).2.1] at hspec
  have hspec_q : (∏ i : Fin M, ((c i).factorial : ℚ)) * (Nat.multinomial univ c : ℚ) =
      (k.factorial : ℚ) := by exact_mod_cast hspec
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hp0 : (∏ i : Fin M, ((c i).factorial : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul]; congr 2; field_simp [hk0, hp0]
  linarith
end PartialBellRatAlgebra

end Combinatorics

section PowerSeriesBell
open Combinatorics
variable {R : Type*} [CommRing R] [Algebra ℚ R]
/-- Formal EGF `[X^n]((1/k!) f^k) = (1/n!) B_{n, k}(1! [X^1]f, 2! [X^2]f, ...)` when `f(0) = 0`. -/
theorem PowerSeries.coeff_pow_eq_expPartialBellPoly {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (n k : ℕ) :
    PowerSeries.coeff n (algebraMap ℚ R (1 / (k.factorial : ℚ)) • f ^ k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        expPartialBellPoly n k (fun j ↦ (j.factorial : R) * PowerSeries.coeff j f) := by
  rw [expPartialBellPoly_eq_ordBellPoly, ← mul_assoc, ← map_mul, PowerSeries.coeff_smul,
    smul_eq_mul, PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf]; congr 1
  · congr 1; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · refine ordBellPoly_congr fun j _ _ ↦ ?_
    rw [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), map_one, one_mul]

/-- Faà di Bruno formula `[X^n] exp(f) = (1/n!) B_n(1! [X^1]f, 2! [X^2]f, ...)` when `f(0) = 0`. -/
theorem PowerSeries.coeff_subst_exp_eq_expCompleteBellPoly {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp R).subst f) = algebraMap ℚ R (1 / (n.factorial : ℚ)) *
      expCompleteBellPoly n (fun j ↦ (j.factorial : R) * PowerSeries.coeff j f) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hf),
    expCompleteBellPoly_def, mul_sum]
  simp_rw [PowerSeries.coeff_exp, ← PowerSeries.coeff_smul,
    PowerSeries.coeff_pow_eq_expPartialBellPoly hf]
  refine finsum_eq_sum_of_support_subset _ (s := range (n + 1)) fun k hk ↦ ?_
  rw [Function.mem_support] at hk; by_contra hkn; apply hk
  rw [expPartialBellPoly_eq_zero_of_lt
    (Nat.lt_of_not_ge fun hle ↦ hkn (mem_range.mpr (Nat.lt_succ_of_le hle))), mul_zero]
end PowerSeriesBell

namespace Combinatorics

section PartialBellSpecializations
private lemma expPartialBellPoly_const_one_rat (n k : ℕ) :
    expPartialBellPoly n k (fun _ ↦ (1 : ℚ)) = (Nat.stirlingSecond n k : ℚ) := by
  have h1 := PowerSeries.coeff_pow_eq_expPartialBellPoly
    (by simp : PowerSeries.constantCoeff (PowerSeries.exp ℚ - 1) = 0) n k
  rw [← PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
    PowerSeries.coeff_stirlingSecondPow] at h1; simp only [eq_ratCast, Rat.cast_id] at h1
  rw [show expPartialBellPoly n k
        (fun j ↦ (j.factorial : ℚ) * PowerSeries.coeff j (PowerSeries.exp ℚ - 1)) =
      expPartialBellPoly n k (fun _ ↦ (1 : ℚ)) from expPartialBellPoly_congr fun j hj1 _ ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    simp only [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, sub_zero, eq_ratCast, Rat.cast_id, one_div]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)))] at h1
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)] at h1; exact h1.symm

private lemma expPartialBellPoly_factorial_rat (n k : ℕ) :
    expPartialBellPoly n k (fun j ↦ (j.factorial : ℚ)) = (Nat.lahNumber n k : ℚ) := by
  let f : ℚ⟦X⟧ := (PowerSeries.invOneSubPow ℚ 1 : ℚ⟦X⟧) - 1
  have h1 := PowerSeries.coeff_pow_eq_expPartialBellPoly (f := f) (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [f, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]) n k
  rw [← PowerSeries.lahPow_eq_inv_factorial_smul_pow, PowerSeries.coeff_lahPow] at h1
  simp only [eq_ratCast, Rat.cast_id] at h1
  rw [show expPartialBellPoly n k (fun j ↦ (j.factorial : ℚ) * PowerSeries.coeff j f) =
      expPartialBellPoly n k (fun j ↦ (j.factorial : ℚ)) from
    expPartialBellPoly_congr fun j hj1 _ ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      simp [f, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]] at h1
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)] at h1; exact h1.symm

/-- Evaluating `expPartialBellPoly n k` on $x_j = 1$ yields $\genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem expPartialBellPoly_const_one {R : Type*} [CommSemiring R] (n k : ℕ) :
    expPartialBellPoly n k (fun _ ↦ (1 : R)) = (Nat.stirlingSecond n k : R) := by
  have hnat : expPartialBellPoly n k (fun _ ↦ (1 : ℕ)) = Nat.stirlingSecond n k := by
    apply Nat.cast_injective (R := ℚ); simpa [expPartialBellPoly_const_one_rat] using
      map_expPartialBellPoly (Nat.castRingHom ℚ) n k (fun _ ↦ (1 : ℕ))
  simpa [hnat] using (map_expPartialBellPoly (Nat.castRingHom R) n k (fun _ ↦ (1 : ℕ))).symm

/-- Evaluating `expPartialBellPoly n k` on $x_j = j!$ yields $L(n, k)$. -/
theorem expPartialBellPoly_factorial {R : Type*} [CommSemiring R] (n k : ℕ) :
    expPartialBellPoly n k (fun j ↦ (j.factorial : R)) = (Nat.lahNumber n k : R) := by
  have hnat : expPartialBellPoly n k (fun j ↦ j.factorial) = Nat.lahNumber n k := by
    apply Nat.cast_injective (R := ℚ); simpa [expPartialBellPoly_factorial_rat] using
      map_expPartialBellPoly (Nat.castRingHom ℚ) n k (fun j ↦ j.factorial)
  simpa [hnat] using (map_expPartialBellPoly (Nat.castRingHom R) n k (fun j ↦ j.factorial)).symm

/-- Evaluating `expCompleteBellPoly n` on $x_j = 1$ yields `Nat.bell n`. -/
theorem expCompleteBellPoly_const_one {R : Type*} [CommSemiring R] (n : ℕ) :
    expCompleteBellPoly n (fun _ ↦ (1 : R)) = (Nat.bell n : R) := by
  rw [expCompleteBellPoly_def, nat_bell_eq_sum_stirlingSecond, Nat.cast_sum]
  exact sum_congr rfl fun k _ ↦ expPartialBellPoly_const_one n k

/-- Evaluating `expCompleteBellPoly n` on $x_j = j!$ yields `Nat.lahBell n`. -/
theorem expCompleteBellPoly_factorial {R : Type*} [CommSemiring R] (n : ℕ) :
    expCompleteBellPoly n (fun j ↦ (j.factorial : R)) = (Nat.lahBell n : R) := by
  rw [expCompleteBellPoly_def, Nat.lahBell_def, Nat.cast_sum]
  exact sum_congr rfl fun k _ ↦ expPartialBellPoly_factorial n k
end PartialBellSpecializations

/-! ### Multi-step forward difference operator -/

section MultiFwdDiffGroup
variable {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
/-- The multi-step forward difference operator $\Delta_{y_0, \dots, y_{m-1}} f$. -/
def multiFwdDiff : {m : ℕ} → (Fin m → M) → (M → G) → M → G
  | 0, _, f => f | _ + 1, y, f => fwdDiff (y 0) (multiFwdDiff (fun i ↦ y i.succ) f)

theorem multiFwdDiff_def {m : ℕ} (y : Fin m → M) (f : M → G) :
    multiFwdDiff y f = match m, y with
      | 0, _ => f | _ + 1, y => fwdDiff (y 0) (multiFwdDiff (fun i ↦ y i.succ) f) := by
  cases m <;> rfl

@[simp] theorem multiFwdDiff_zero (y : Fin 0 → M) (f : M → G) : multiFwdDiff y f = f := rfl

/-- Recursive step for `multiFwdDiff` on `Fin (m + 1) → M`. -/
theorem multiFwdDiff_succ {m : ℕ} (y : Fin (m + 1) → M) (f : M → G) :
    multiFwdDiff y f = fwdDiff (y 0) (multiFwdDiff (fun i ↦ y i.succ) f) := rfl

@[simp] theorem multiFwdDiff_add {m : ℕ} (y : Fin m → M) (f g : M → G) :
    multiFwdDiff y (f + g) = multiFwdDiff y f + multiFwdDiff y g := by
  induction m with | zero => rfl | succ _ ih => rw [multiFwdDiff_succ, ih, fwdDiff_add]; rfl

@[simp] theorem multiFwdDiff_const_smul {R : Type*} [Monoid R] [DistribMulAction R G] {m : ℕ}
    (y : Fin m → M) (r : R) (f : M → G) : multiFwdDiff y (r • f) = r • multiFwdDiff y f := by
  induction m with | zero => rfl | succ _ ih => rw [multiFwdDiff_succ, ih, fwdDiff_const_smul]; rfl

@[simp] theorem multiFwdDiff_finsetSum {α : Type*} {m : ℕ} (y : Fin m → M) (s : Finset α)
    (f : α → M → G) : multiFwdDiff y (∑ k ∈ s, f k) = ∑ k ∈ s, multiFwdDiff y (f k) := by
  induction m with | zero => rfl | succ _ ih => rw [multiFwdDiff_succ, ih, fwdDiff_finsetSum]; rfl

/-- Subset-sum expansion of `multiFwdDiff`. -/
theorem multiFwdDiff_apply_eq_sum_powerset {m : ℕ} (y : Fin m → M) (f : M → G) (x : M) :
    multiFwdDiff y f x =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        (-1 : ℤ) ^ (m - #s) • f (x + ∑ i ∈ s, y i) := by
  have hp : ∀ k, (univ : Finset (Fin k)).powerset = univ := fun _ ↦ by ext; simp
  simp_rw [hp]; induction m generalizing x with
  | zero =>
    rw [sum_eq_single ∅]; · simp
    · intro s _ hs; exact absurd (eq_empty_of_forall_notMem fun i ↦ Fin.elim0 i) hs
    · exact fun h ↦ absurd (mem_univ ∅) h
  | succ m ih =>
    rw [multiFwdDiff_succ, fwdDiff, ih (fun i ↦ y i.succ) (x + y 0), ih (fun i ↦ y i.succ) x,
      ← sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin (m + 1))))
        (fun s ↦ (0 : Fin (m + 1)) ∈ s)]
    have hin : ∑ s ∈ univ.filter (fun s : Finset (Fin (m + 1)) ↦ 0 ∈ s),
          (-1 : ℤ) ^ (m + 1 - #s) • f (x + ∑ i ∈ s, y i) =
        ∑ t : Finset (Fin m), (-1 : ℤ) ^ (m - #t) • f (x + y 0 + ∑ i ∈ t, y i.succ) :=
      (sum_bij (fun t _ ↦ insert 0 (t.map (Fin.succEmb m)))
        (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩)
        (fun t₁ _ t₂ _ h ↦ map_injective (Fin.succEmb m) <| by
          have h1 : (0 : Fin (m + 1)) ∉ t₁.map (Fin.succEmb m) := by simp
          have h2 : (0 : Fin (m + 1)) ∉ t₂.map (Fin.succEmb m) := by simp
          simpa [erase_insert h1, erase_insert h2] using congrArg (·.erase 0) h)
        (fun s hs ↦ ⟨s.preimage (Fin.succEmb m) (Fin.succEmb m).injective.injOn, mem_univ _,
          ext fun j ↦ Fin.cases (by simpa using (mem_filter.mp hs).2) (by simp) j⟩)
        fun t _ ↦ by
          have h0not : (0 : Fin (m + 1)) ∉ t.map (Fin.succEmb m) := by simp
          rw [card_insert_of_notMem h0not, card_map, Nat.succ_sub_succ_eq_sub, sum_insert h0not,
            sum_map, add_assoc]; rfl).symm
    have hout : ∑ s ∈ univ.filter (fun s : Finset (Fin (m + 1)) ↦ 0 ∉ s),
          (-1 : ℤ) ^ (m + 1 - #s) • f (x + ∑ i ∈ s, y i) =
        -(∑ t : Finset (Fin m), (-1 : ℤ) ^ (m - #t) • f (x + ∑ i ∈ t, y i.succ)) := by
      rw [← sum_neg_distrib]; symm
      refine sum_bij (fun t _ ↦ t.map (Fin.succEmb m))
        (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, by simp⟩)
        (fun _ _ _ _ h ↦ map_injective (Fin.succEmb m) h)
        (fun s hs ↦ ⟨s.preimage (Fin.succEmb m) (Fin.succEmb m).injective.injOn, mem_univ _,
          ext fun j ↦ Fin.cases (by simpa using (mem_filter.mp hs).2) (by simp) j⟩) fun t _ ↦ ?_
      have hcard : #t ≤ m := by simpa using card_le_univ t
      rw [card_map, sum_map, show m + 1 - #t = (m - #t) + 1 by omega, pow_succ, mul_neg, mul_one,
        neg_smul]; rfl
    rw [hin, hout, sub_eq_add_neg]

private lemma fwdDiff_multiFwdDiff_comm (h : M) {m : ℕ} (y : Fin m → M) (f : M → G) :
    fwdDiff h (multiFwdDiff y f) = multiFwdDiff y (fwdDiff h f) := by
  induction m with
  | zero => rfl
  | succ _ ih =>
    rw [multiFwdDiff_succ, multiFwdDiff_succ, ← ih]; ext x; simp only [fwdDiff]
    rw [add_assoc x (y 0) h, add_comm (y 0) h, ← add_assoc x h (y 0)]; abel
end MultiFwdDiffGroup

section MultiFwdDiffIdentities
/-- Multiplicative eigenfunction identity for `multiFwdDiff`. -/
theorem multiFwdDiff_of_map_add_eq_mul {M R : Type*} [AddCommMonoid M] [CommRing R] {m : ℕ}
    (y : Fin m → M) {φ : M → R} (hφ : ∀ a b, φ (a + b) = φ a * φ b) (x : M) :
    multiFwdDiff y φ x = (∏ i : Fin m, (φ (y i) - 1)) * φ x := by
  induction m generalizing x with
  | zero => simp
  | succ _ ih =>
    rw [multiFwdDiff_succ, fwdDiff, ih (fun i ↦ y i.succ) (x + y 0), ih (fun i ↦ y i.succ) x,
      hφ x (y 0), Fin.prod_univ_succ]; ring

/-- Real power specialization of `multiFwdDiff` for `t < 1`. -/
theorem multiFwdDiff_inv_one_sub_rpow {t : ℝ} (ht : t < 1) {m : ℕ} (y : Fin m → ℝ) (x : ℝ) :
    multiFwdDiff y (fun z : ℝ ↦ ((1 - t)⁻¹ : ℝ) ^ z) x =
      (∏ i : Fin m, (((1 - t)⁻¹ : ℝ) ^ (y i) - 1)) * ((1 - t)⁻¹ : ℝ) ^ x :=
  multiFwdDiff_of_map_add_eq_mul y (fun a b ↦ Real.rpow_add (inv_pos.mpr (sub_pos.mpr ht)) a b) x

private lemma multiFwdDiff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {m j : ℕ} (hj : j < m)
    (y : Fin m → R) : multiFwdDiff y (fun x : R ↦ x ^ j) = 0 := by
  induction m generalizing j with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ _ ih =>
    have hdiff : fwdDiff (y 0) (fun x : R ↦ x ^ j) =
        ∑ i ∈ range j, ((j.choose i : R) * (y 0) ^ (j - i)) • (fun x : R ↦ x ^ i) := by
      ext x; simp only [fwdDiff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_pow x (y 0) j, sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
        Nat.cast_one, mul_one, add_sub_cancel_right]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [multiFwdDiff_succ, fwdDiff_multiFwdDiff_comm, hdiff, multiFwdDiff_finsetSum]
    exact sum_eq_zero fun i hi ↦ by
      rw [multiFwdDiff_const_smul, ih (lt_of_lt_of_le (mem_range.mp hi) (Nat.lt_succ_iff.mp hj)),
        smul_zero]

end MultiFwdDiffIdentities

end Combinatorics

section MultiFwdDiffPolyAnalytic
open Combinatorics
/-- Any `m`-step forward difference annihilates polynomial functions of `natDegree < m`. -/
theorem Polynomial.multiFwdDiff_eval_eq_zero_of_natDegree_lt {R : Type*} [CommRing R] {p : R[X]}
    {m : ℕ} (hp : p.natDegree < m) (y : Fin m → R) : multiFwdDiff y (fun x : R ↦ p.eval x) = 0 := by
  have heval : (fun x : R ↦ p.eval x) = ∑ j ∈ range m, p.coeff j • (fun x : R ↦ x ^ j) := by
    ext x; rw [Polynomial.eval_eq_sum_range' hp x, Finset.sum_apply]; simp [smul_eq_mul]
  rw [heval, multiFwdDiff_finsetSum]; exact sum_eq_zero fun j hj ↦ by
    rw [multiFwdDiff_const_smul, multiFwdDiff_pow_eq_zero_of_lt (mem_range.mp hj), smul_zero]

/-- An `m`-step forward difference annihilates `ascPochhammer R n` whenever `n < m`. -/
theorem Combinatorics.multiFwdDiff_ascPochhammer_eq_zero_of_lt {R : Type*} [CommRing R] {n m : ℕ}
    (hnm : n < m) (y : Fin m → R) : multiFwdDiff y (fun x : R ↦ (ascPochhammer R n).eval x) = 0 :=
  Polynomial.multiFwdDiff_eval_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by
    rw [ascPochhammer_eq_sum_C_stirlingFirst R n]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _)
        (Nat.lt_succ_iff.mp (mem_range.mp hk))) hnm) y

private lemma eval_neg_descPochhammer_real (n : ℕ) (z : ℝ) :
    (descPochhammer ℝ n).eval (-z) = (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, ascPochhammer_succ_right]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, pow_succ]; ring

/-- Convergent real rising-factorial binomial series for `|t| < 1`. -/
theorem Real.hasSum_ascPochhammer_div_factorial {t : ℝ} (ht : |t| < 1) (z : ℝ) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval z * t ^ n / (n.factorial : ℝ))
      (((1 - t)⁻¹ : ℝ) ^ z) := by
  have hsum := Real.hasSum_choose_mul_pow (a := -z) (by simpa using ht : |-t| < 1)
  have hpos : 0 ≤ 1 - t := by linarith [(abs_lt.mp ht).2]
  rw [← sub_eq_add_neg, Real.rpow_neg hpos, ← Real.inv_rpow hpos] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hch := PowerSeries.factorial_mul_coeff_binomialSeries (-z) n
  rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, eval_neg_descPochhammer_real] at hch
  have hch' : Ring.choose (-z) n = (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval z / (n.factorial : ℝ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mpr (by linarith)
  rw [← neg_one_mul t, mul_pow, hch', show ((-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval z /
      (n.factorial : ℝ)) * ((-1 : ℝ) ^ n * t ^ n) =
    ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((ascPochhammer ℝ n).eval z * t ^ n / (n.factorial : ℝ)) by
    ring, ← mul_pow]; simp

/-- Convergent rising-factorial exponential generating series of `multiFwdDiff` for `|t| < 1`. -/
theorem Real.hasSum_multiFwdDiff_ascPochhammer_div_factorial {t : ℝ} (ht : |t| < 1) {m : ℕ}
    (y : Fin m → ℝ) (x : ℝ) :
    HasSum (fun n : ℕ ↦
        multiFwdDiff y (fun z : ℝ ↦ (ascPochhammer ℝ n).eval z) x * t ^ n / (n.factorial : ℝ))
      (multiFwdDiff y (fun z : ℝ ↦ ((1 - t)⁻¹ : ℝ) ^ z) x) := by
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin m)).powerset) fun s _ ↦
    (Real.hasSum_ascPochhammer_div_factorial ht (x + ∑ i ∈ s, y i)).mul_left
      (((-1 : ℤ) ^ (m - #s) : ℤ) : ℝ)
  rw [show (∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        (((-1 : ℤ) ^ (m - #s) : ℤ) : ℝ) * (((1 - t)⁻¹ : ℝ) ^ (x + ∑ i ∈ s, y i))) =
      multiFwdDiff y (fun z : ℝ ↦ ((1 - t)⁻¹ : ℝ) ^ z) x by
    rw [multiFwdDiff_apply_eq_sum_powerset]; exact sum_congr rfl fun _ _ ↦ (zsmul_eq_mul _ _).symm]
    at hsum
  refine hsum.congr_fun fun _ ↦ ?_
  rw [multiFwdDiff_apply_eq_sum_powerset, sum_mul, sum_div]
  exact sum_congr rfl fun _ _ ↦ by rw [zsmul_eq_mul]; ring
end MultiFwdDiffPolyAnalytic

/-- Concrete non-vacuity witness over `ℚ`. -/
theorem Combinatorics.exists_lahBell_expPartialBellPoly_witness :
    ∃ x : ℕ → ℚ, x 1 = 2 ∧ x 2 = 5 ∧ x 3 = 7 ∧
      Combinatorics.expPartialBellPoly 3 2 x = 30 ∧
      Combinatorics.expCompleteBellPoly 3 x = 45 ∧ Nat.lahBell 3 = 13 ∧
      (Polynomial.bellPoly ℚ 3).eval 2 = 22 ∧ (Polynomial.lahBellPoly ℚ 3).eval 2 = 44 ∧
      Combinatorics.multiFwdDiff ![1, 2] (fun z : ℚ ↦ (ascPochhammer ℚ 2).eval z) 0 = 4 := by
  open Combinatorics in
  let x : ℕ → ℚ := fun j ↦ match j with | 1 => 2 | 2 => 5 | 3 => 7 | _ => 0
  have hp32 : expPartialBellPoly 3 2 x = 30 := by
    rw [expPartialBellPoly_succ_succ, show Icc 1 3 = {1, 2, 3} by decide]
    simp only [sum_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, sum_singleton]
    rw [expPartialBellPoly_one (by decide), expPartialBellPoly_one (by decide),
      expPartialBellPoly_zero_succ]
    norm_num [x]
  have hc3 : expCompleteBellPoly 3 x = 45 := by
    rw [expCompleteBellPoly_def, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one,
      expPartialBellPoly_succ_zero, expPartialBellPoly_one (by decide), hp32,
      expPartialBellPoly_self]
    norm_num [x]
  have hb3 : (Polynomial.bellPoly ℚ 3).eval 2 = 22 := by
    rw [Polynomial.eval_bellPoly, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_self]
    norm_num
  have hlbp3 : (Polynomial.lahBellPoly ℚ 3).eval 2 = 44 := by
    rw [Polynomial.eval_lahBellPoly, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.lahNumber_succ_zero, Nat.lahNumber_succ_succ, Nat.lahNumber_self]; norm_num
  have hmfd : multiFwdDiff ![1, 2] (fun z : ℚ ↦ (ascPochhammer ℚ 2).eval z) 0 = 4 := by
    rw [multiFwdDiff_succ, multiFwdDiff_succ, multiFwdDiff_zero]
    simp only [fwdDiff, Matrix.cons_val_zero, Matrix.cons_val_succ, ascPochhammer_succ_right,
      ascPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_natCast]; norm_num
  exact ⟨x, rfl, rfl, rfl, hp32, hc3, by decide, hb3, hlbp3, hmfd⟩
