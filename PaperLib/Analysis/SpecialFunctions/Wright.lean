module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Wright's Generalized Bessel Function and Euler Differential Operators

Develops the zero-anchored Wright seed function
$$W_m(z) = \sum_{j=1}^{\infty} \frac{z^j}{j!\,\Gamma(mj)},$$
the Euler differential operator $\theta = z \frac{d}{dz}$ and its polynomial calculus $P(\theta)$,
entire power-series differentiation and Euler-operator commutation, and the order-$p$ Wright Euler
ODE $P_p(\theta) W_{p-1}(z) = z W_{p-1}(z)$ for all $p \ge 2$.

## Main declarations

* `Real.wrightSeed`, `Real.wrightSeed_def`, `Real.wrightSeed_apply`, `Real.wrightSeed_zero`:
  zero-anchored Wright seed function $W_m(z)$ and origin value $W_m(0) = 0$.
* `Real.summable_wrightSeed_term`, `Real.summable_norm_wrightSeed_term`,
  `Real.hasFPowerSeriesOnBall_wrightSeed`, `Real.hasFPowerSeriesAt_wrightSeed`,
  `Real.analyticOnNhd_wrightSeed`, `Real.contDiff_wrightSeed`, `Real.hasDerivAt_wrightSeed`,
  `Real.iteratedDeriv_wrightSeed`: entire power-series convergence, smoothness, and termwise
  derivatives of $W_m$ for $m \ge 1$.
* `Real.eulerDeriv`, `Real.eulerDeriv_def`, `Real.eulerDeriv_apply`, `Real.eulerDeriv_pow`,
  `Real.eulerDeriv_iterate_pow`: Euler differential operator $\theta f(z) = z f'(z)$ and its
  monomial eigenrelation $\theta^k(x^n) = n^k x^n$.
* `Real.eulerPolyOp`, `Real.eulerPolyOp_def`, `Real.eulerPolyOp_apply`, `Real.eulerPolyOp_add`,
  `Real.eulerPolyOp_smul`, `Real.eulerPolyOp_C`, `Real.eulerPolyOp_X`, `Real.eulerPolyOp_mul`,
  `Real.eulerPolyOp_pow`: polynomial Euler operators $P(\theta)$, linearity, multiplicative
  factorization on $C^\infty$ functions, and monomial action $P(\theta)(x^n) = P(n) x^n$.
* `Real.contDiff_of_summable_norm_pow`, `Real.iteratedDeriv_of_summable_norm_pow`,
  `Real.eulerPolyOp_of_summable_norm_pow`: general entire power-series smoothness, termwise
  iterated derivative, and termwise polynomial Euler operator lemmas.
* `Real.wrightEulerPoly`, `Real.eulerPolyOp_wrightSeed`: the Wright Euler polynomial $P_p$ and the
  Euler ODE $P_p(\theta) W_{p-1}(z) = z W_{p-1}(z)$ for $p \ge 2$.
* `Real.wrightSeed_one_one_gt_one`, `Real.wrightSeed_one_neg_one_lt_zero`: non-vacuity and
  sign-change witnesses $W_1(1) > 1$ and $W_1(-1) < 0$.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Nat Topology ContDiff

namespace Real

/-! ### General Entire Power-Series Calculus -/

private lemma summable_pow_mul_abs_of_summable_abs_mul_pow {a : ℕ → ℝ}
    (ha : ∀ R : ℝ, 0 ≤ R → Summable fun j : ℕ ↦ |a j| * R ^ j) (k : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    Summable fun j : ℕ ↦ (j : ℝ) ^ k * |a j| * R ^ j := by
  have h2 : Summable fun j : ℕ ↦ |a j| * (2 ^ k * (R + 1)) ^ j :=
    ha (2 ^ k * (R + 1)) (by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) h2
  have hj2 : (j : ℝ) ≤ (2 : ℝ) ^ j := by
    exact_mod_cast (Nat.lt_pow_self (a := 2) (by omega) (n := j)).le
  have hjk : (j : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ j := by
    calc (j : ℝ) ^ k ≤ ((2 : ℝ) ^ j) ^ k := pow_le_pow_left₀ (by positivity) hj2 k
      _ = ((2 : ℝ) ^ k) ^ j := by rw [← pow_mul, mul_comm j k, pow_mul]
  have hRle : R ^ j ≤ (R + 1) ^ j := pow_le_pow_left₀ hR (by linarith) j
  calc (j : ℝ) ^ k * |a j| * R ^ j
      = |a j| * ((j : ℝ) ^ k * R ^ j) := by ring
    _ ≤ |a j| * (((2 : ℝ) ^ k) ^ j * (R + 1) ^ j) := by gcongr
    _ = |a j| * (2 ^ k * (R + 1)) ^ j := by rw [mul_pow]

/-- Global power-series expansion for an entire scalar series `f z = ∑' j, a j * z ^ j` with
`∀ R ≥ 0, Summable (fun j ↦ |a j| * R ^ j)`. -/
theorem hasFPowerSeriesOnBall_of_summable_norm_pow {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ z, f z = ∑' j : ℕ, a j * z ^ j)
    (ha : ∀ R : ℝ, 0 ≤ R → Summable fun j : ℕ ↦ |a j| * R ^ j) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    refine (ha r.1 r.2).congr fun j ↦ ?_
    simp [p]
  refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
  have hs : Summable fun j : ℕ ↦ a j * y ^ j := by
    refine Summable.of_norm ((ha |y| (abs_nonneg y)).congr fun j ↦ ?_)
    simp [Real.norm_eq_abs]
  rw [zero_add, hf y]
  refine hs.hasSum.congr_fun fun j ↦ ?_
  simp [mul_comm]

/-- Analyticity on `ℝ` for an entire scalar series `f z = ∑' j, a j * z ^ j`. -/
theorem analyticOnNhd_of_summable_norm_pow {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ z, f z = ∑' j : ℕ, a j * z ^ j)
    (ha : ∀ R : ℝ, 0 ≤ R → Summable fun j : ℕ ↦ |a j| * R ^ j) :
    AnalyticOnNhd ℝ f Set.univ :=
  fun _ _ ↦ (hasFPowerSeriesOnBall_of_summable_norm_pow hf ha).analyticAt_of_mem (by simp)

/-- $C^\infty$-smoothness on `ℝ` for an entire scalar series `f z = ∑' j, a j * z ^ j`. -/
theorem contDiff_of_summable_norm_pow {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ z, f z = ∑' j : ℕ, a j * z ^ j)
    (ha : ∀ R : ℝ, 0 ≤ R → Summable fun j : ℕ ↦ |a j| * R ^ j) :
    ContDiff ℝ ∞ f :=
  (analyticOnNhd_of_summable_norm_pow hf ha).contDiff

/-- Termwise `n`-th iterated derivative of an entire scalar series `f z = ∑' j, a j * z ^ j`:
`iteratedDeriv n f z = ∑' j, ((j + n).descFactorial n : ℝ) * a (j + n) * z ^ j`. -/
theorem iteratedDeriv_of_summable_norm_pow {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ z, f z = ∑' j : ℕ, a j * z ^ j)
    (ha : ∀ R : ℝ, 0 ≤ R → Summable fun j : ℕ ↦ |a j| * R ^ j) (n : ℕ) (z : ℝ) :
    iteratedDeriv n f z =
      ∑' j : ℕ, ((j + n).descFactorial n : ℝ) * a (j + n) * z ^ j := by
  have hfps := hasFPowerSeriesOnBall_of_summable_norm_pow hf ha
  rw [hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := z) (by simp) n]
  have hs : Summable fun k : ℕ ↦ (k.descFactorial n : ℝ) * a k * z ^ (k - n) := by
    have hnorm : Summable fun k : ℕ ↦ (k.descFactorial n : ℝ) * |a k| * |z| ^ (k - n) := by
      have hpow := summable_pow_mul_abs_of_summable_abs_mul_pow ha n (|z| + 1) (by positivity)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hpow
      have hdesc : (k.descFactorial n : ℝ) ≤ (k : ℝ) ^ n := by
        exact_mod_cast Nat.descFactorial_le_pow k n
      have hzp : |z| ^ (k - n) ≤ (|z| + 1) ^ k :=
        (pow_le_pow_left₀ (abs_nonneg z) (by linarith) (k - n)).trans
          (pow_le_pow_right₀ (by linarith [abs_nonneg z]) (Nat.sub_le k n))
      calc (k.descFactorial n : ℝ) * |a k| * |z| ^ (k - n)
          ≤ (k : ℝ) ^ n * |a k| * (|z| + 1) ^ k := by gcongr
        _ ≤ (k : ℝ) ^ n * |a k| * (|z| + 1) ^ k := le_rfl
    exact Summable.of_norm (hnorm.congr fun k ↦ by simp [Real.norm_eq_abs])
  rw [← hs.sum_add_tsum_nat_add n]
  have hsum0 : ∑ i ∈ Finset.range n, (i.descFactorial n : ℝ) * a i * z ^ (i - n) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi)]
  rw [hsum0, zero_add]
  congr 1; ext j
  rw [Nat.add_sub_cancel]

/-! ### Zero-Anchored Wright Seed Function and Entire Convergence -/

/-- Zero-anchored Wright seed function $W_m(z) = \sum_{j \ge 1} \frac{z^j}{j!\,\Gamma(m j)}$. -/
def wrightSeed (m : ℕ) (z : ℝ) : ℝ :=
  ∑' j : ℕ, z ^ (j + 1) / (((j + 1)! : ℝ) * Real.Gamma ((m * (j + 1) : ℕ) : ℝ))

/-- Definitional unfolding of `Real.wrightSeed`. -/
lemma wrightSeed_def (m : ℕ) (z : ℝ) :
    wrightSeed m z =
      ∑' j : ℕ, z ^ (j + 1) / (((j + 1)! : ℝ) * Real.Gamma ((m * (j + 1) : ℕ) : ℝ)) := rfl

/-- Evaluation formula for `Real.wrightSeed`. -/
lemma wrightSeed_apply (m : ℕ) (z : ℝ) :
    wrightSeed m z =
      ∑' j : ℕ, z ^ (j + 1) / (((j + 1)! : ℝ) * Real.Gamma ((m * (j + 1) : ℕ) : ℝ)) := rfl

/-- Origin value $W_m(0) = 0$. -/
@[simp, grind =]
theorem wrightSeed_zero (m : ℕ) : wrightSeed m 0 = 0 := by
  simp [wrightSeed_apply]

/-- Power-series coefficient sequence for `Real.wrightSeed m`, vanishing at degree `0` and equal
to `(k! * Gamma (m * k))⁻¹` for `k ≥ 1`. -/
private def wrightSeedCoeff (m k : ℕ) : ℝ :=
  if k = 0 then 0 else ((k ! : ℝ) * Real.Gamma ((m * k : ℕ) : ℝ))⁻¹

private lemma wrightSeedCoeff_succ (m j : ℕ) :
    wrightSeedCoeff m (j + 1) = (((j + 1)! : ℝ) * Real.Gamma ((m * (j + 1) : ℕ) : ℝ))⁻¹ := by
  simp [wrightSeedCoeff]

private lemma wrightSeedCoeff_pos {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    0 < wrightSeedCoeff m k := by
  have hmk : 1 ≤ m * k := Nat.mul_pos hm hk
  rw [wrightSeedCoeff, ite_eq_right_iff.mpr (fun h ↦ by omega),
    show ((m * k : ℕ) : ℝ) = ((m * k - 1 : ℕ) : ℝ) + 1 by push_cast [hmk]; ring,
    Real.Gamma_nat_eq_factorial]
  positivity

private lemma wrightSeedCoeff_le_inv_factorial {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    |wrightSeedCoeff m k| ≤ (k ! : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [wrightSeedCoeff]
  have hmk : 1 ≤ m * k := Nat.mul_pos hm hk
  have hfac_ge : (1 : ℝ) ≤ ((m * k - 1)! : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m * k - 1))
  rw [abs_of_pos (wrightSeedCoeff_pos hm hk), wrightSeedCoeff,
    ite_eq_right_iff.mpr (fun h ↦ by omega),
    show ((m * k : ℕ) : ℝ) = ((m * k - 1 : ℕ) : ℝ) + 1 by push_cast [hmk]; ring,
    Real.Gamma_nat_eq_factorial, mul_inv]
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hfac_ge)

/-- Norm-summability of the Wright seed series for every `m ≥ 1` and `z : ℝ`. -/
theorem summable_norm_wrightSeed_term {m : ℕ} (hm : 1 ≤ m) (z : ℝ) :
    Summable fun j : ℕ ↦
      ‖z ^ (j + 1) / (((j + 1)! : ℝ) * Real.Gamma ((m * (j + 1) : ℕ) : ℝ))‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((Real.summable_pow_div_factorial |z|).comp_injective Nat.succ_injective)
  have hmk : 1 ≤ m * (j + 1) := Nat.mul_pos hm (Nat.succ_pos j)
  have hfac_ge : (1 : ℝ) ≤ ((m * (j + 1) - 1)! : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m * (j + 1) - 1))
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, Nat.abs_cast,
    show ((m * (j + 1) : ℕ) : ℝ) = ((m * (j + 1) - 1 : ℕ) : ℝ) + 1 by push_cast [hmk]; ring,
    Real.Gamma_nat_eq_factorial, Nat.abs_cast]
  calc |z| ^ (j + 1) / (((j + 1)! : ℝ) * ((m * (j + 1) - 1)! : ℝ))
      ≤ |z| ^ (j + 1) / (((j + 1)! : ℝ) * 1) := by gcongr
    _ = |z| ^ (j + 1) / ((j + 1)! : ℝ) := by rw [mul_one]

/-- Summability of the Wright seed series for every `m ≥ 1` and `z : ℝ`. -/
theorem summable_wrightSeed_term {m : ℕ} (hm : 1 ≤ m) (z : ℝ) :
    Summable fun j : ℕ ↦
      z ^ (j + 1) / (((j + 1)! : ℝ) * Real.Gamma ((m * (j + 1) : ℕ) : ℝ)) :=
  (summable_norm_wrightSeed_term hm z).of_norm

private lemma summable_abs_wrightSeedCoeff_mul_pow {m : ℕ} (hm : 1 ≤ m) (R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ |wrightSeedCoeff m k| * R ^ k := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (Real.summable_pow_div_factorial R)
  rw [div_eq_mul_inv, mul_comm (R ^ k)]
  exact mul_le_mul_of_nonneg_right (wrightSeedCoeff_le_inv_factorial hm k) (pow_nonneg hR k)

private lemma wrightSeed_eq_tsum_coeff {m : ℕ} (hm : 1 ≤ m) (z : ℝ) :
    wrightSeed m z = ∑' k : ℕ, wrightSeedCoeff m k * z ^ k := by
  have hs : Summable fun k : ℕ ↦ wrightSeedCoeff m k * z ^ k := by
    refine Summable.of_norm ((summable_abs_wrightSeedCoeff_mul_pow hm |z| (abs_nonneg z)).congr
      fun k ↦ ?_)
    simp [Real.norm_eq_abs]
  rw [hs.tsum_eq_zero_add, wrightSeedCoeff, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    zero_mul, zero_add, wrightSeed_def]
  congr 1; ext j
  rw [wrightSeedCoeff_succ, div_eq_inv_mul]

/-- Global power-series expansion of `Real.wrightSeed m` around `0` for `1 ≤ m`. -/
theorem hasFPowerSeriesOnBall_wrightSeed {m : ℕ} (hm : 1 ≤ m) :
    HasFPowerSeriesOnBall (wrightSeed m)
      (FormalMultilinearSeries.ofScalars ℝ
        (fun k : ℕ ↦ if k = 0 then 0 else ((k ! : ℝ) * Real.Gamma ((m * k : ℕ) : ℝ))⁻¹))
      0 ⊤ :=
  hasFPowerSeriesOnBall_of_summable_norm_pow (wrightSeed_eq_tsum_coeff hm)
    (summable_abs_wrightSeedCoeff_mul_pow hm)

/-- Power-series expansion of `Real.wrightSeed m` around `0` for `1 ≤ m`. -/
theorem hasFPowerSeriesAt_wrightSeed {m : ℕ} (hm : 1 ≤ m) :
    HasFPowerSeriesAt (wrightSeed m)
      (FormalMultilinearSeries.ofScalars ℝ
        (fun k : ℕ ↦ if k = 0 then 0 else ((k ! : ℝ) * Real.Gamma ((m * k : ℕ) : ℝ))⁻¹))
      0 :=
  (hasFPowerSeriesOnBall_wrightSeed hm).hasFPowerSeriesAt

/-- Real analyticity of `Real.wrightSeed m` everywhere on `ℝ` for `1 ≤ m`. -/
theorem analyticOnNhd_wrightSeed {m : ℕ} (hm : 1 ≤ m) :
    AnalyticOnNhd ℝ (wrightSeed m) Set.univ :=
  analyticOnNhd_of_summable_norm_pow (wrightSeed_eq_tsum_coeff hm)
    (summable_abs_wrightSeedCoeff_mul_pow hm)

/-- Smoothness (`C^∞`) of `Real.wrightSeed m` on `ℝ` for `1 ≤ m`. -/
@[fun_prop]
theorem contDiff_wrightSeed {m : ℕ} (hm : 1 ≤ m) : ContDiff ℝ ∞ (wrightSeed m) :=
  (analyticOnNhd_wrightSeed hm).contDiff

/-- Termwise first derivative of `Real.wrightSeed m` for `1 ≤ m`. -/
theorem hasDerivAt_wrightSeed {m : ℕ} (hm : 1 ≤ m) (z : ℝ) :
    HasDerivAt (wrightSeed m)
      (∑' j : ℕ, z ^ j / ((j ! : ℝ) * Real.Gamma ((m * (j + 1) : ℕ) : ℝ))) z := by
  have hd : DifferentiableAt ℝ (wrightSeed m) z :=
    (analyticOnNhd_wrightSeed hm z (Set.mem_univ z)).differentiableAt
  convert hd.hasDerivAt using 1
  rw [← iteratedDeriv_one,
    iteratedDeriv_of_summable_norm_pow (wrightSeed_eq_tsum_coeff hm)
      (summable_abs_wrightSeedCoeff_mul_pow hm) 1 z]
  congr 1; ext j
  rw [Nat.descFactorial_one, wrightSeedCoeff_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hG : Real.Gamma ((m * (j + 1) : ℕ) : ℝ) ≠ 0 := by
    have hmk : 1 ≤ m * (j + 1) := Nat.mul_pos hm (Nat.succ_pos j)
    rw [show ((m * (j + 1) : ℕ) : ℝ) = ((m * (j + 1) - 1 : ℕ) : ℝ) + 1 by push_cast [hmk]; ring,
      Real.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  push_cast
  field_simp

/-- Termwise `n`-th iterated derivative of `Real.wrightSeed m` for `1 ≤ m`. -/
theorem iteratedDeriv_wrightSeed {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (z : ℝ) :
    iteratedDeriv n (wrightSeed m) z =
      ∑' j : ℕ,
        (((j + n).descFactorial n : ℝ) *
          (if j + n = 0 then 0
          else (((j + n)! : ℝ) * Real.Gamma ((m * (j + n) : ℕ) : ℝ))⁻¹)) *
          z ^ j :=
  iteratedDeriv_of_summable_norm_pow (wrightSeed_eq_tsum_coeff hm)
    (summable_abs_wrightSeedCoeff_mul_pow hm) n z

/-! ### Euler Differential Operator $\theta = z \frac{d}{dz}$ and Polynomial Calculus $P(\theta)$ -/

/-- Euler differential operator $\theta f(z) = z f'(z)$. -/
def eulerDeriv (f : ℝ → ℝ) (z : ℝ) : ℝ := z * deriv f z

/-- Definitional unfolding of `Real.eulerDeriv`. -/
lemma eulerDeriv_def (f : ℝ → ℝ) (z : ℝ) : eulerDeriv f z = z * deriv f z := rfl

/-- Evaluation formula for `Real.eulerDeriv`. -/
@[simp]
lemma eulerDeriv_apply (f : ℝ → ℝ) (z : ℝ) : eulerDeriv f z = z * deriv f z := rfl

/-- Monomial eigenrelation $\theta(x^n)(z) = n z^n$. -/
theorem eulerDeriv_pow (n : ℕ) (z : ℝ) :
    eulerDeriv (fun x ↦ x ^ n) z = (n : ℝ) * z ^ n := by
  rw [eulerDeriv_apply, deriv_pow_field]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hn]

/-- Iterated monomial eigenrelation $\theta^k(x^n)(z) = n^k z^n$. -/
theorem eulerDeriv_iterate_pow (k n : ℕ) (z : ℝ) :
    eulerDeriv^[k] (fun x ↦ x ^ n) z = (n : ℝ) ^ k * z ^ n := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', eulerDeriv_apply]
    have hfun : eulerDeriv^[k] (fun x : ℝ ↦ x ^ n) = fun x ↦ (n : ℝ) ^ k * x ^ n :=
      funext ih
    rw [hfun, deriv_const_mul_field']
    dsimp only
    rw [deriv_pow_field]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [pow_succ]
    · calc z * ((n : ℝ) ^ k * ((n : ℝ) * z ^ (n - 1)))
          = ((n : ℝ) ^ k * (n : ℝ)) * (z * z ^ (n - 1)) := by ring
        _ = (n : ℝ) ^ (k + 1) * z ^ n := by
            rw [← pow_succ, ← pow_succ', Nat.sub_add_cancel hn]

private lemma contDiff_eulerDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (eulerDeriv f) := by
  have heq : eulerDeriv f = fun z ↦ z * deriv f z := funext (eulerDeriv_apply f)
  rw [heq]
  exact contDiff_id.mul (hf.deriv' (n := ∞))

private lemma contDiff_iterate_eulerDeriv (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (eulerDeriv^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_eulerDeriv ih

private lemma eulerDeriv_add {f g : ℝ → ℝ} {z : ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    eulerDeriv (fun x ↦ f x + g x) z = eulerDeriv f z + eulerDeriv g z := by
  rw [eulerDeriv_apply, eulerDeriv_apply, eulerDeriv_apply, deriv_fun_add hf hg, mul_add]

private lemma eulerDeriv_const_mul (c : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    eulerDeriv (fun x ↦ c * f x) z = c * eulerDeriv f z := by
  rw [eulerDeriv_apply, eulerDeriv_apply, deriv_const_mul_field', mul_left_comm]

private lemma eulerDeriv_iterate_add (k : ℕ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : ℝ) :
    eulerDeriv^[k] (fun x ↦ f x + g x) z = eulerDeriv^[k] f z + eulerDeriv^[k] g z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : eulerDeriv^[k] (fun x ↦ f x + g x) =
        fun x ↦ eulerDeriv^[k] f x + eulerDeriv^[k] g x :=
      funext ih
    rw [heq]
    exact eulerDeriv_add ((contDiff_iterate_eulerDeriv k hf).differentiable (by simp) z)
      ((contDiff_iterate_eulerDeriv k hg).differentiable (by simp) z)

private lemma eulerDeriv_iterate_const_mul (k : ℕ) (c : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    eulerDeriv^[k] (fun x ↦ c * f x) z = c * eulerDeriv^[k] f z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : eulerDeriv^[k] (fun x ↦ c * f x) = fun x ↦ c * eulerDeriv^[k] f x := funext ih
    rw [heq, eulerDeriv_const_mul]

/-- Polynomial Euler differential operator $P(\theta) f(z) = \sum_{k} p_k (\theta^k f)(z)$. -/
def eulerPolyOp (P : Polynomial ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  P.sum fun k c ↦ c * (eulerDeriv^[k] f z)

/-- Definitional unfolding of `Real.eulerPolyOp`. -/
lemma eulerPolyOp_def (P : Polynomial ℝ) (f : ℝ → ℝ) (z : ℝ) :
    eulerPolyOp P f z = P.sum fun k c ↦ c * (eulerDeriv^[k] f z) := rfl

/-- Evaluation formula for `Real.eulerPolyOp`. -/
lemma eulerPolyOp_apply (P : Polynomial ℝ) (f : ℝ → ℝ) (z : ℝ) :
    eulerPolyOp P f z = P.sum fun k c ↦ c * (eulerDeriv^[k] f z) := rfl

/-- Additivity in the polynomial: `(P + Q)(θ) f z = P(θ) f z + Q(θ) f z`. -/
theorem eulerPolyOp_add (P Q : Polynomial ℝ) (f : ℝ → ℝ) (z : ℝ) :
    eulerPolyOp (P + Q) f z = eulerPolyOp P f z + eulerPolyOp Q f z := by
  simp only [eulerPolyOp_def]
  exact Polynomial.sum_add_index P Q _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Scalar linearity in the polynomial: `(a • P)(θ) f z = a * P(θ) f z`. -/
theorem eulerPolyOp_smul (a : ℝ) (P : Polynomial ℝ) (f : ℝ → ℝ) (z : ℝ) :
    eulerPolyOp (a • P) f z = a * eulerPolyOp P f z := by
  simp only [eulerPolyOp_def]
  rw [Polynomial.sum_smul_index P a (fun k c ↦ c * eulerDeriv^[k] f z) (fun _ ↦ zero_mul _)]
  simp only [Polynomial.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Constant polynomial action: `C c (θ) f z = c * f z`. -/
@[simp]
theorem eulerPolyOp_C (c : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    eulerPolyOp (Polynomial.C c) f z = c * f z := by
  simp [eulerPolyOp_apply, Polynomial.sum_C_index]

/-- Linear monomial action: `X (θ) f z = eulerDeriv f z`. -/
@[simp]
theorem eulerPolyOp_X (f : ℝ → ℝ) (z : ℝ) :
    eulerPolyOp Polynomial.X f z = eulerDeriv f z := by
  simp [eulerPolyOp_apply, Polynomial.sum_X_index]

/-- Zero polynomial action: `0 (θ) f z = 0`. -/
@[simp]
theorem eulerPolyOp_zero (f : ℝ → ℝ) (z : ℝ) :
    eulerPolyOp 0 f z = 0 := by
  simp [eulerPolyOp_apply]

/-- One polynomial action: `1 (θ) f z = f z`. -/
@[simp]
theorem eulerPolyOp_one (f : ℝ → ℝ) (z : ℝ) :
    eulerPolyOp 1 f z = f z := by
  rw [← Polynomial.C_1, eulerPolyOp_C, one_mul]

private lemma contDiff_eulerPolyOp (P : Polynomial ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (eulerPolyOp P f) := by
  have heq : eulerPolyOp P f = fun z ↦ ∑ k ∈ P.support, P.coeff k * eulerDeriv^[k] f z :=
    funext fun z ↦ rfl
  rw [heq]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_iterate_eulerDeriv k hf)

/-- Additivity of `Real.eulerPolyOp P` on smooth functions. -/
theorem eulerPolyOp_fun_add (P : Polynomial ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : ℝ) :
    eulerPolyOp P (fun x ↦ f x + g x) z = eulerPolyOp P f z + eulerPolyOp P g z := by
  simp only [eulerPolyOp_def, Polynomial.sum, eulerDeriv_iterate_add _ hf hg z, mul_add,
    Finset.sum_add_distrib]

/-- Scalar homogeneity of `Real.eulerPolyOp P`. -/
theorem eulerPolyOp_fun_const_mul (P : Polynomial ℝ) (c : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    eulerPolyOp P (fun x ↦ c * f x) z = c * eulerPolyOp P f z := by
  simp only [eulerPolyOp_def, Polynomial.sum, eulerDeriv_iterate_const_mul, mul_left_comm,
    Finset.mul_sum]

private lemma eulerPolyOp_C_mul_X_pow (a : ℝ) (n : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    eulerPolyOp (Polynomial.C a * Polynomial.X ^ n) f z = a * eulerDeriv^[n] f z := by
  rw [eulerPolyOp_def, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.sum_monomial_index a (fun k c ↦ c * eulerDeriv^[k] f z) (zero_mul _)]

private lemma eulerPolyOp_mul_X (R : Polynomial ℝ) (g : ℝ → ℝ) (w : ℝ) :
    eulerPolyOp (R * Polynomial.X) g w = eulerPolyOp R (eulerDeriv g) w := by
  induction R using Polynomial.induction_on' generalizing w with
  | add R₁ R₂ hR₁ hR₂ =>
    rw [add_mul, eulerPolyOp_add, eulerPolyOp_add, hR₁ w, hR₂ w]
  | monomial k b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ,
      eulerPolyOp_C_mul_X_pow, eulerPolyOp_C_mul_X_pow, Function.iterate_succ_apply]

private lemma eulerPolyOp_X_mul (R : Polynomial ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (w : ℝ) :
    eulerPolyOp (Polynomial.X * R) g w = eulerDeriv (eulerPolyOp R g) w := by
  induction R using Polynomial.induction_on' generalizing w with
  | add R₁ R₂ ih₁ ih₂ =>
    have heqR : eulerPolyOp (R₁ + R₂) g = fun y ↦ eulerPolyOp R₁ g y + eulerPolyOp R₂ g y :=
      funext (eulerPolyOp_add R₁ R₂ g)
    rw [mul_add, eulerPolyOp_add, heqR,
      eulerDeriv_add ((contDiff_eulerPolyOp R₁ hg).differentiable (by simp) w)
        ((contDiff_eulerPolyOp R₂ hg).differentiable (by simp) w),
      ih₁ w, ih₂ w]
  | monomial k b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have heqM : eulerPolyOp (Polynomial.C b * Polynomial.X ^ k) g =
        fun y ↦ b * eulerDeriv^[k] g y :=
      funext (eulerPolyOp_C_mul_X_pow b k g)
    rw [heqM, eulerDeriv_const_mul,
      show Polynomial.X * (Polynomial.C b * Polynomial.X ^ k) =
        Polynomial.C b * Polynomial.X ^ (k + 1) by ring,
      eulerPolyOp_C_mul_X_pow, Function.iterate_succ_apply']

/-- Multiplicative composition of polynomial Euler operators on `C^∞` functions:
`(P * Q)(θ) f z = P(θ) (Q(θ) f) z`. -/
theorem eulerPolyOp_mul (P Q : Polynomial ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℝ) :
    eulerPolyOp (P * Q) f z = eulerPolyOp P (eulerPolyOp Q f) z := by
  induction P using Polynomial.induction_on generalizing f z with
  | C a =>
    rw [Polynomial.C_mul', eulerPolyOp_smul, eulerPolyOp_C]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, eulerPolyOp_add, eulerPolyOp_add, ih₁ hf z, ih₂ hf z]
  | monomial n a ih =>
    have hassoc1 : Polynomial.C a * Polynomial.X ^ (n + 1) * Q =
        (Polynomial.C a * Polynomial.X ^ n * Q) * Polynomial.X := by ring
    have hassoc2 : Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by ring
    have hcomm : eulerPolyOp Q (eulerDeriv f) = eulerDeriv (eulerPolyOp Q f) := by
      ext w
      rw [← eulerPolyOp_mul_X Q f w, mul_comm Q Polynomial.X, eulerPolyOp_X_mul Q hf w]
    calc eulerPolyOp (Polynomial.C a * Polynomial.X ^ (n + 1) * Q) f z
        = eulerPolyOp ((Polynomial.C a * Polynomial.X ^ n * Q) * Polynomial.X) f z := by
          rw [hassoc1]
      _ = eulerPolyOp (Polynomial.C a * Polynomial.X ^ n * Q) (eulerDeriv f) z :=
          eulerPolyOp_mul_X _ f z
      _ = eulerPolyOp (Polynomial.C a * Polynomial.X ^ n) (eulerPolyOp Q (eulerDeriv f)) z :=
          ih (contDiff_eulerDeriv hf) z
      _ = eulerPolyOp (Polynomial.C a * Polynomial.X ^ n) (eulerDeriv (eulerPolyOp Q f)) z := by
          rw [hcomm]
      _ = eulerPolyOp ((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X) (eulerPolyOp Q f) z :=
          (eulerPolyOp_mul_X _ (eulerPolyOp Q f) z).symm
      _ = eulerPolyOp (Polynomial.C a * Polynomial.X ^ (n + 1)) (eulerPolyOp Q f) z := by
          rw [hassoc2]

/-- Monomial eigenrelation for polynomial Euler operators: `P(θ)(x^n)(z) = P(n) * z^n`. -/
theorem eulerPolyOp_pow (P : Polynomial ℝ) (n : ℕ) (z : ℝ) :
    eulerPolyOp P (fun x ↦ x ^ n) z = P.eval (n : ℝ) * z ^ n := by
  simp only [eulerPolyOp_def, eulerDeriv_iterate_pow, Polynomial.eval_eq_sum, Polynomial.sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma summable_eulerDeriv_iterate_of_summable_norm_pow {a : ℕ → ℝ}
    (ha : ∀ R : ℝ, 0 ≤ R → Summable fun j : ℕ ↦ |a j| * R ^ j) (k : ℕ) (z : ℝ) :
    Summable fun j : ℕ ↦ (j : ℝ) ^ k * a j * z ^ j := by
  refine Summable.of_norm ((summable_pow_mul_abs_of_summable_abs_mul_pow ha k |z|
    (abs_nonneg z)).congr fun j ↦ ?_)
  simp [Real.norm_eq_abs]

private lemma eulerDeriv_iterate_of_summable_norm_pow {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ z, f z = ∑' j : ℕ, a j * z ^ j)
    (ha : ∀ R : ℝ, 0 ≤ R → Summable fun j : ℕ ↦ |a j| * R ^ j) (k : ℕ) (z : ℝ) :
    eulerDeriv^[k] f z = ∑' j : ℕ, (j : ℝ) ^ k * a j * z ^ j := by
  induction k generalizing z with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    exact hf z
  | succ k ih =>
    rw [Function.iterate_succ_apply', eulerDeriv_apply]
    have hfk : ∀ w, eulerDeriv^[k] f w = ∑' j : ℕ, ((j : ℝ) ^ k * a j) * w ^ j := fun w ↦ by
      rw [ih w]
    have hak : ∀ R : ℝ, 0 ≤ R → Summable fun j : ℕ ↦ |(j : ℝ) ^ k * a j| * R ^ j := by
      intro R hR
      refine (summable_pow_mul_abs_of_summable_abs_mul_pow ha k R hR).congr fun j ↦ ?_
      simp [abs_mul, abs_pow, mul_assoc]
    have hd := iteratedDeriv_of_summable_norm_pow hfk hak 1 z
    rw [iteratedDeriv_one] at hd
    rw [hd, ← tsum_mul_left]
    have hs0 := summable_eulerDeriv_iterate_of_summable_norm_pow ha (k + 1) z
    rw [hs0.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add]
    congr 1; ext j
    rw [Nat.descFactorial_one]
    push_cast
    rw [pow_succ']
    ring

/-- Termwise polynomial Euler operator action on an entire scalar power series: if
`f z = ∑' j, a j * z ^ j` with `∀ R ≥ 0, Summable (fun j ↦ |a j| * R ^ j)`, then
`eulerPolyOp P f z = ∑' j, P.eval (j : ℝ) * a j * z ^ j`. -/
theorem eulerPolyOp_of_summable_norm_pow (P : Polynomial ℝ) {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ z, f z = ∑' j : ℕ, a j * z ^ j)
    (ha : ∀ R : ℝ, 0 ≤ R → Summable fun j : ℕ ↦ |a j| * R ^ j) (z : ℝ) :
    eulerPolyOp P f z = ∑' j : ℕ, P.eval (j : ℝ) * a j * z ^ j := by
  have hsum_k : ∀ k ∈ P.support, Summable fun j : ℕ ↦ P.coeff k * ((j : ℝ) ^ k * a j * z ^ j) :=
    fun k _ ↦ (summable_eulerDeriv_iterate_of_summable_norm_pow ha k z).mul_left _
  simp only [eulerPolyOp_def, Polynomial.sum]
  have hcongr : (∑ k ∈ P.support, P.coeff k * eulerDeriv^[k] f z) =
      ∑ k ∈ P.support, ∑' j : ℕ, P.coeff k * ((j : ℝ) ^ k * a j * z ^ j) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eulerDeriv_iterate_of_summable_norm_pow hf ha k z, ← tsum_mul_left]
  rw [hcongr, ← Summable.tsum_finsetSum hsum_k]
  congr 1; ext j
  simp only [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### Wright Euler Differential Equation -/

/-- Characteristic Euler polynomial
$P_p(X) = X \prod_{a=0}^{p-2} ((p - 1)(X - 1) + a)$ for the Wright seed $W_{p-1}$. -/
def wrightEulerPoly (p : ℕ) : Polynomial ℝ :=
  Polynomial.X * ∏ a ∈ Finset.range (p - 1),
    (Polynomial.C ((p - 1 : ℝ)) * (Polynomial.X - 1) + Polynomial.C (a : ℝ))

private lemma wrightEulerPoly_eval_zero (p : ℕ) : (wrightEulerPoly p).eval 0 = 0 := by
  simp [wrightEulerPoly]

private lemma wrightEulerPoly_eval_succ (p j : ℕ) :
    (wrightEulerPoly p).eval ((j + 1 : ℕ) : ℝ) =
      ((j + 1 : ℕ) : ℝ) * ∏ a ∈ Finset.range (p - 1), ((p - 1 : ℝ) * (j : ℝ) + (a : ℝ)) := by
  simp [wrightEulerPoly, Polynomial.eval_prod]

private lemma prod_nat_add_mul_Gamma (s : ℝ) (hs : 0 < s) (k : ℕ) :
    (∏ a ∈ Finset.range k, (s + (a : ℝ))) * Real.Gamma s = Real.Gamma (s + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity)]
    ring

/-- Wright Euler differential equation: for every `p ≥ 2` and `z : ℝ`,
`eulerPolyOp (wrightEulerPoly p) (wrightSeed (p - 1)) z = z * wrightSeed (p - 1) z`. -/
theorem eulerPolyOp_wrightSeed {p : ℕ} (hp : 2 ≤ p) (z : ℝ) :
    eulerPolyOp (wrightEulerPoly p) (wrightSeed (p - 1)) z = z * wrightSeed (p - 1) z := by
  have hm : 1 ≤ p - 1 := by omega
  rw [eulerPolyOp_of_summable_norm_pow (wrightEulerPoly p) (wrightSeed_eq_tsum_coeff hm)
    (summable_abs_wrightSeedCoeff_mul_pow hm)]
  have hs : Summable fun k : ℕ ↦
      (wrightEulerPoly p).eval (k : ℝ) * wrightSeedCoeff (p - 1) k * z ^ k := by
    have hnorm : Summable fun k : ℕ ↦
        |(wrightEulerPoly p).eval (k : ℝ)| * |wrightSeedCoeff (p - 1) k| * |z| ^ k := by
      have hsum_k : ∀ d ∈ (wrightEulerPoly p).support,
          Summable fun k : ℕ ↦ |(wrightEulerPoly p).coeff d| * ((k : ℝ) ^ d *
            |wrightSeedCoeff (p - 1) k| * |z| ^ k) :=
        fun d _ ↦ (summable_pow_mul_abs_of_summable_abs_mul_pow
          (summable_abs_wrightSeedCoeff_mul_pow hm) d |z| (abs_nonneg z)).mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (summable_sum fun d hd ↦ hsum_k d hd)
      rw [Polynomial.eval_eq_sum, Polynomial.sum]
      calc |∑ d ∈ (wrightEulerPoly p).support, (wrightEulerPoly p).coeff d * (k : ℝ) ^ d| *
            |wrightSeedCoeff (p - 1) k| * |z| ^ k
          ≤ (∑ d ∈ (wrightEulerPoly p).support, |(wrightEulerPoly p).coeff d| * (k : ℝ) ^ d) *
              |wrightSeedCoeff (p - 1) k| * |z| ^ k := by
            gcongr
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun d _ ↦ by simp [abs_mul, abs_pow]
        _ = ∑ d ∈ (wrightEulerPoly p).support, |(wrightEulerPoly p).coeff d| *
              ((k : ℝ) ^ d * |wrightSeedCoeff (p - 1) k| * |z| ^ k) := by
            simp only [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ ↦ by ring
    exact Summable.of_norm (hnorm.congr fun k ↦ by simp [Real.norm_eq_abs])
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, wrightEulerPoly_eval_zero, zero_mul, zero_mul, zero_add]
  rw [wrightSeed_def, ← tsum_mul_left]
  have hj0 : (wrightEulerPoly p).eval ((0 + 1 : ℕ) : ℝ) = 0 := by
    rw [wrightEulerPoly_eval_succ p 0]
    simp [Finset.prod_eq_zero (Finset.mem_range.mpr hm)]
  have hs_shift : Summable fun j : ℕ ↦
      (wrightEulerPoly p).eval ((j + 1 : ℕ) : ℝ) * wrightSeedCoeff (p - 1) (j + 1) *
        z ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr hs
  rw [hs_shift.tsum_eq_zero_add, hj0, zero_mul, zero_mul, zero_add]
  congr 1; ext j
  rw [wrightEulerPoly_eval_succ p (j + 1), wrightSeedCoeff_succ]
  have hpm : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hprod_pos : 0 < (p - 1 : ℝ) * ((j + 1 : ℕ) : ℝ) := mul_pos hpm (by positivity)
  have hprod := prod_nat_add_mul_Gamma ((p - 1 : ℝ) * ((j + 1 : ℕ) : ℝ)) hprod_pos (p - 1)
  have hcast : (p - 1 : ℝ) * ((j + 1 : ℕ) : ℝ) + ((p - 1 : ℕ) : ℝ) =
      (((p - 1) * (j + 1 + 1) : ℕ) : ℝ) := by
    push_cast [show 1 ≤ p by omega]; ring
  have hcast' : (p - 1 : ℝ) * ((j + 1 : ℕ) : ℝ) = (((p - 1) * (j + 1) : ℕ) : ℝ) := by
    push_cast [show 1 ≤ p by omega]; ring
  have hprod' : (∏ a ∈ Finset.range (p - 1), ((p - 1 : ℝ) * ((j + 1 : ℕ) : ℝ) + (a : ℝ))) *
      Real.Gamma (((p - 1) * (j + 1) : ℕ) : ℝ) =
      Real.Gamma (((p - 1) * (j + 1 + 1) : ℕ) : ℝ) := by
    rw [← hcast, ← hcast']; exact hprod
  have hG1 : Real.Gamma (((p - 1) * (j + 1 + 1) : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < (((p - 1) * (j + 1 + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hm (Nat.succ_pos _)
    exact (Real.Gamma_pos_of_pos hpos).ne'
  have hG0 : Real.Gamma (((p - 1) * (j + 1) : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < (((p - 1) * (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hm (Nat.succ_pos _)
    exact (Real.Gamma_pos_of_pos hpos).ne'
  have hj2 : ((j + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hj1f : (((j + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show (j + 1 + 1)! = (j + 1 + 1) * (j + 1)! from Nat.factorial_succ (j + 1), Nat.cast_mul,
    ← hprod', pow_succ]
  field_simp

/-! ### Non-Vacuity and Boundary Witnesses -/

/-- Positive non-vacuity witness: `1 < wrightSeed 1 1`. -/
theorem wrightSeed_one_one_gt_one : 1 < wrightSeed 1 1 := by
  have hs := summable_wrightSeed_term (m := 1) le_rfl 1
  rw [wrightSeed_def, hs.tsum_eq_zero_add]
  have htail : 0 < ∑' j : ℕ, (1 : ℝ) ^ (j + 1 + 1) /
      (((j + 1 + 1)! : ℝ) * Real.Gamma ((1 * (j + 1 + 1) : ℕ) : ℝ)) := by
    refine ((summable_nat_add_iff 1).mpr hs).tsum_pos (fun j ↦ ?_) 0 ?_
    · positivity
    · norm_num [Real.Gamma_nat_eq_factorial]
  have h0 : (1 : ℝ) ^ (0 + 1) / (((0 + 1)! : ℝ) * Real.Gamma ((1 * (0 + 1) : ℕ) : ℝ)) = 1 := by
    norm_num [Real.Gamma_one]
  linarith

/-- Negative-argument non-vanishing witness: `wrightSeed 1 (-1) < 0`. -/
theorem wrightSeed_one_neg_one_lt_zero : wrightSeed 1 (-1) < 0 := by
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ (j + 1) /
    (((j + 1)! : ℝ) * Real.Gamma ((1 * (j + 1) : ℕ) : ℝ))
  have hs : Summable f := summable_wrightSeed_term (m := 1) le_rfl (-1)
  have hev : Summable fun k : ℕ ↦ f (2 * k) :=
    hs.comp_injective fun _ _ h ↦ by omega
  have hod : Summable fun k : ℕ ↦ f (2 * k + 1) :=
    hs.comp_injective fun _ _ h ↦ by omega
  have hpair : ∀ k : ℕ, f (2 * k) + f (2 * k + 1) < 0 := by
    intro k
    dsimp [f]
    have hpow1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hpow2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, neg_one_sq, one_pow]
    have hG1 : Real.Gamma ((1 * (2 * k + 1) : ℕ) : ℝ) = ((2 * k)! : ℝ) := by
      rw [one_mul, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
    have hG2 : Real.Gamma ((1 * (2 * k + 1 + 1) : ℕ) : ℝ) = ((2 * k + 1)! : ℝ) := by
      rw [one_mul, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
    rw [hpow1, hpow2, hG1, hG2, show 2 * k + 1 + 1 = 2 * k + 2 by ring]
    have h1 : (2 * k)! ≤ (2 * k + 1)! := Nat.factorial_le (by omega)
    have h2 : (2 * k + 1)! < (2 * k + 2)! := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.factorial_succ]
      exact lt_mul_of_one_lt_left (Nat.factorial_pos (2 * k + 1)) (by omega)
    have hlt : ((2 * k + 1)! : ℝ) * ((2 * k)! : ℝ) < ((2 * k + 2)! : ℝ) * ((2 * k + 1)! : ℝ) := by
      have hm1 : (2 * k + 1)! * (2 * k)! < (2 * k + 2)! * (2 * k + 1)! :=
        Nat.mul_lt_mul_of_lt_of_le h2 h1 (Nat.factorial_pos _)
      exact_mod_cast hm1
    have hpos1 : (0 : ℝ) < ((2 * k + 1)! : ℝ) * ((2 * k)! : ℝ) := by positivity
    have hdiv : 1 / (((2 * k + 2)! : ℝ) * ((2 * k + 1)! : ℝ)) <
        1 / (((2 * k + 1)! : ℝ) * ((2 * k)! : ℝ)) :=
      one_div_lt_one_div_of_lt hpos1 hlt
    rw [neg_div, neg_add_lt_iff_lt_add]
    simpa [one_div] using hdiv
  have htsum_eq : wrightSeed 1 (-1) = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
    rw [wrightSeed_def, hev.tsum_add hod, (hev.hasSum.even_add_odd hod.hasSum).tsum_eq]
  rw [htsum_eq]
  have hneg : 0 < ∑' k : ℕ, -(f (2 * k) + f (2 * k + 1)) :=
    (hev.add hod).neg.tsum_pos (fun k ↦ by linarith [hpair k]) 0 (by linarith [hpair 0])
  rw [tsum_neg] at hneg
  linarith

end Real
