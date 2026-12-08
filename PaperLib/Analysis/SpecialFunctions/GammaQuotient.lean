module

public import PaperLib.Analysis.SpecialFunctions.StirlingAppell

/-!
# Asymptotic Expansions of Gamma Quotients with Unequal Scalings

This module develops the logarithmic and multiplicative asymptotic expansions for finite quotients
of Gamma functions with unequal positive scalings and compactly varying shifts:
`F(x) = (∏ j : ι, Gamma (lam j * x + u j)) / ∏ k : κ, Gamma (mu k * x + v k)`
over arbitrary finite index types `[Fintype ι] [Fintype κ]`.

Building directly on the uniform scaled-shift Appell Stirling expansion
`Real.exists_abs_log_Gamma_mul_add_sub_stirlingScaledAppellApprox_le` and uniform asymptotic
exponentiation `Real.exists_abs_exp_sub_sum_expSeriesCoeff_le` from
`PaperLib.Analysis.SpecialFunctions.StirlingAppell`, we collect the leading logarithmic and
polynomial-in-`x⁻¹` coefficients uniformly for `c ≤ lam j`, `c ≤ mu k` (with `0 < c`, requiring no
upper scaling bound) and `u j, v k ∈ H` for any compact `H ⊆ ℝ`.

## Main declarations

* `Real.gammaQuotient`, `Real.gammaQuotient_pos`, `Real.log_gammaQuotient`:
  finite unequal-scaling Gamma quotient, positivity, and logarithmic decomposition.
* `Real.gammaQuotientLambda`, `Real.gammaQuotientTheta`, `Real.gammaQuotientU`,
  `Real.gammaQuotientK`, `Real.gammaQuotientS`, `Real.gammaQuotientLogCoeff`,
  `Real.gammaQuotientMultCoeff`:
  leading exponents, Bernoulli-polynomial sums, logarithmic asymptotic coefficients, and
  multiplicative Bell-recurrence coefficients (`Real.gammaQuotientMultCoeff_eq_sum_Icc`).
* `Real.sum_stirlingScaledAppellApprox_sub_sum`:
  exact algebraic collection identity assembling scaled Appell Stirling approximations into the
  Gamma-quotient expansion.
* `Real.exists_abs_log_gammaQuotient_sub_le`:
  uniform truncated logarithmic expansion of unequal-scaling Gamma quotients on `[c, ∞)` scalings
  and compact shift sets.
* `Real.exists_abs_gammaQuotientS_le`, `Real.exists_abs_gammaQuotientLogCoeff_le`:
  uniform bounds on the Bernoulli-polynomial sums and logarithmic expansion coefficients.
* `Real.exists_abs_gammaQuotient_div_leading_unbalanced_sub_le`,
  `Real.exists_abs_gammaQuotient_sub_leading_unbalanced_mul_le`:
  uniform truncated multiplicative expansion (ratio and product forms) for general unequal-scaling
  Gamma quotients, including the `exp (Λ * x * log x)` leading factor.
* `Real.exists_abs_gammaQuotient_div_leading_sub_le`,
  `Real.exists_abs_gammaQuotient_sub_leading_mul_le`:
  corollaries when the `x * log x` exponent vanishes (`gammaQuotientLambda lam mu = 0`).
-/

public section

open Finset

namespace Real

/-! ### Definitions and basic algebraic API -/

section Basic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The finite Gamma quotient with unequal scalings `lam : ι → ℝ`, `mu : κ → ℝ` and shifts
`u : ι → ℝ`, `v : κ → ℝ`:
`(∏ j : ι, Gamma (lam j * x + u j)) / ∏ k : κ, Gamma (mu k * x + v k)`. -/
noncomputable def gammaQuotient (lam u : ι → ℝ) (mu v : κ → ℝ) (x : ℝ) : ℝ :=
  (∏ j : ι, Gamma (lam j * x + u j)) / ∏ k : κ, Gamma (mu k * x + v k)

/-- Definitional unfolding of `Real.gammaQuotient`. -/
theorem gammaQuotient_def (lam u : ι → ℝ) (mu v : κ → ℝ) (x : ℝ) :
    gammaQuotient lam u mu v x =
      (∏ j : ι, Gamma (lam j * x + u j)) / ∏ k : κ, Gamma (mu k * x + v k) := by rfl

/-- Leading `x * log x` coefficient `Λ = ∑ j, lam j - ∑ k, mu k` in the logarithmic asymptotic
expansion of `Real.gammaQuotient`. -/
noncomputable def gammaQuotientLambda (lam : ι → ℝ) (mu : κ → ℝ) : ℝ :=
  (∑ j : ι, lam j) - ∑ k : κ, mu k

/-- Definitional unfolding of `Real.gammaQuotientLambda`. -/
theorem gammaQuotientLambda_def (lam : ι → ℝ) (mu : κ → ℝ) :
    gammaQuotientLambda lam mu = (∑ j : ι, lam j) - ∑ k : κ, mu k := by rfl

/-- Linear `x` coefficient `Θ = ∑ j, lam j * log (lam j) - ∑ k, mu k * log (mu k) - Λ` in the
logarithmic asymptotic expansion of `Real.gammaQuotient`. -/
noncomputable def gammaQuotientTheta (lam : ι → ℝ) (mu : κ → ℝ) : ℝ :=
  (∑ j : ι, lam j * log (lam j)) - (∑ k : κ, mu k * log (mu k)) - gammaQuotientLambda lam mu

/-- Definitional unfolding of `Real.gammaQuotientTheta`. -/
theorem gammaQuotientTheta_def (lam : ι → ℝ) (mu : κ → ℝ) :
    gammaQuotientTheta lam mu =
      (∑ j : ι, lam j * log (lam j)) - (∑ k : κ, mu k * log (mu k)) -
        gammaQuotientLambda lam mu := by rfl

/-- Logarithmic `log x` coefficient `U = ∑ j, (u j - 1 / 2) - ∑ k, (v k - 1 / 2)` in the
logarithmic asymptotic expansion of `Real.gammaQuotient`. -/
noncomputable def gammaQuotientU (u : ι → ℝ) (v : κ → ℝ) : ℝ :=
  (∑ j : ι, (u j - 1 / 2)) - ∑ k : κ, (v k - 1 / 2)

/-- Definitional unfolding of `Real.gammaQuotientU`. -/
theorem gammaQuotientU_def (u : ι → ℝ) (v : κ → ℝ) :
    gammaQuotientU u v = (∑ j : ι, (u j - 1 / 2)) - ∑ k : κ, (v k - 1 / 2) := by rfl

/-- Constant term
`K = ∑ j, (u j - 1 / 2) * log (lam j) - ∑ k, (v k - 1 / 2) * log (mu k) +
  ((card ι - card κ) / 2) * log (2 * π)`
in the logarithmic asymptotic expansion of `Real.gammaQuotient`. -/
noncomputable def gammaQuotientK (lam u : ι → ℝ) (mu v : κ → ℝ) : ℝ :=
  (∑ j : ι, (u j - 1 / 2) * log (lam j)) - (∑ k : κ, (v k - 1 / 2) * log (mu k)) +
    (((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) / 2) * log (2 * Real.pi)

/-- Definitional unfolding of `Real.gammaQuotientK`. -/
theorem gammaQuotientK_def (lam u : ι → ℝ) (mu v : κ → ℝ) :
    gammaQuotientK lam u mu v =
      (∑ j : ι, (u j - 1 / 2) * log (lam j)) - (∑ k : κ, (v k - 1 / 2) * log (mu k)) +
        (((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) / 2) * log (2 * Real.pi) := by rfl

/-- The `n`-th Bernoulli-polynomial sum
`S_{n+1} = ∑ j, (lam j ^ n)⁻¹ * B_{n+1}(u j) - ∑ k, (mu k ^ n)⁻¹ * B_{n+1}(v k)`
appearing in the `x ^ (-n)` term of `log (Real.gammaQuotient lam u mu v x)`. -/
noncomputable def gammaQuotientS (lam u : ι → ℝ) (mu v : κ → ℝ) (n : ℕ) : ℝ :=
  (∑ j : ι, (lam j ^ n)⁻¹ * bernoulliFun (n + 1) (u j)) -
    ∑ k : κ, (mu k ^ n)⁻¹ * bernoulliFun (n + 1) (v k)

/-- Definitional unfolding of `Real.gammaQuotientS`. -/
theorem gammaQuotientS_def (lam u : ι → ℝ) (mu v : κ → ℝ) (n : ℕ) :
    gammaQuotientS lam u mu v n =
      (∑ j : ι, (lam j ^ n)⁻¹ * bernoulliFun (n + 1) (u j)) -
        ∑ k : κ, (mu k ^ n)⁻¹ * bernoulliFun (n + 1) (v k) := by rfl

/-- Coefficient `A_n` of `x ^ (-n)` in the logarithmic asymptotic expansion of
`Real.gammaQuotient`: `A_0 = 0` and `A_n = (-1) ^ (n + 1) / (n * (n + 1)) * S_{n+1}` for
`n ≥ 1`. -/
noncomputable def gammaQuotientLogCoeff (lam u : ι → ℝ) (mu v : κ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (-1 : ℝ) ^ (n + 1) / ((n : ℝ) * (n + 1)) * gammaQuotientS lam u mu v n

/-- Definitional unfolding of `Real.gammaQuotientLogCoeff`. -/
theorem gammaQuotientLogCoeff_def (lam u : ι → ℝ) (mu v : κ → ℝ) (n : ℕ) :
    gammaQuotientLogCoeff lam u mu v n =
      if n = 0 then 0
      else (-1 : ℝ) ^ (n + 1) / ((n : ℝ) * (n + 1)) * gammaQuotientS lam u mu v n := by rfl

/-- Multiplicative asymptotic expansion coefficient `P_n` of `Real.gammaQuotient`, obtained via
`Real.expSeriesCoeff` from `Real.gammaQuotientLogCoeff`. -/
noncomputable def gammaQuotientMultCoeff (lam u : ι → ℝ) (mu v : κ → ℝ) (n : ℕ) : ℝ :=
  expSeriesCoeff (gammaQuotientLogCoeff lam u mu v) n

/-- Definitional unfolding of `Real.gammaQuotientMultCoeff`. -/
theorem gammaQuotientMultCoeff_def (lam u : ι → ℝ) (mu v : κ → ℝ) (n : ℕ) :
    gammaQuotientMultCoeff lam u mu v n =
      expSeriesCoeff (gammaQuotientLogCoeff lam u mu v) n := by rfl

/-- Positivity of `Real.gammaQuotient` whenever every Gamma argument is strictly positive. -/
theorem gammaQuotient_pos {lam u : ι → ℝ} {mu v : κ → ℝ} {x : ℝ}
    (hlam : ∀ j, 0 < lam j * x + u j) (hmu : ∀ k, 0 < mu k * x + v k) :
    0 < gammaQuotient lam u mu v x :=
  div_pos (Finset.prod_pos fun j _ ↦ Gamma_pos_of_pos (hlam j))
    (Finset.prod_pos fun k _ ↦ Gamma_pos_of_pos (hmu k))

/-- Logarithmic decomposition of `Real.gammaQuotient` when all Gamma arguments are strictly
positive. -/
theorem log_gammaQuotient {lam u : ι → ℝ} {mu v : κ → ℝ} {x : ℝ}
    (hlam : ∀ j, 0 < lam j * x + u j) (hmu : ∀ k, 0 < mu k * x + v k) :
    log (gammaQuotient lam u mu v x) =
      (∑ j : ι, log (Gamma (lam j * x + u j))) - ∑ k : κ, log (Gamma (mu k * x + v k)) := by
  rw [gammaQuotient_def,
    log_div (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (Gamma_pos_of_pos (hlam j)).ne')
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (Gamma_pos_of_pos (hmu k)).ne'),
    log_prod fun j _ ↦ (Gamma_pos_of_pos (hlam j)).ne',
    log_prod fun k _ ↦ (Gamma_pos_of_pos (hmu k)).ne']

@[simp, grind =]
theorem gammaQuotientLogCoeff_zero (lam u : ι → ℝ) (mu v : κ → ℝ) :
    gammaQuotientLogCoeff lam u mu v 0 = 0 := by simp [gammaQuotientLogCoeff_def]

/-- Explicit formula for `Real.gammaQuotientLogCoeff` at positive index `0 < n`. -/
theorem gammaQuotientLogCoeff_of_pos (lam u : ι → ℝ) (mu v : κ → ℝ) {n : ℕ} (hn : 0 < n) :
    gammaQuotientLogCoeff lam u mu v n =
      (-1 : ℝ) ^ (n + 1) / ((n : ℝ) * (n + 1)) * gammaQuotientS lam u mu v n := by
  rw [gammaQuotientLogCoeff_def, ite_eq_right hn.ne']

@[simp, grind =]
theorem gammaQuotientMultCoeff_zero (lam u : ι → ℝ) (mu v : κ → ℝ) :
    gammaQuotientMultCoeff lam u mu v 0 = 1 := by
  rw [gammaQuotientMultCoeff_def, expSeriesCoeff_zero]

/-- First-order multiplicative coefficient: `P_1 = S_2 / 2`. -/
theorem gammaQuotientMultCoeff_one (lam u : ι → ℝ) (mu v : κ → ℝ) :
    gammaQuotientMultCoeff lam u mu v 1 = gammaQuotientS lam u mu v 1 / 2 := by
  rw [gammaQuotientMultCoeff_def, expSeriesCoeff_one, gammaQuotientLogCoeff_of_pos _ _ _ _ one_pos]
  norm_num; ring

/-- Second-order multiplicative coefficient: `P_2 = -S_3 / 6 + S_2 ^ 2 / 8`. -/
theorem gammaQuotientMultCoeff_two (lam u : ι → ℝ) (mu v : κ → ℝ) :
    gammaQuotientMultCoeff lam u mu v 2 =
      -gammaQuotientS lam u mu v 2 / 6 + gammaQuotientS lam u mu v 1 ^ 2 / 8 := by
  rw [gammaQuotientMultCoeff_def, expSeriesCoeff_two,
    gammaQuotientLogCoeff_of_pos _ _ _ _ one_pos,
    gammaQuotientLogCoeff_of_pos _ _ _ _ two_pos]
  norm_num; ring

/-- Recursive formula for the multiplicative expansion coefficients `P_n` (`1 ≤ n`):
`P_n = n⁻¹ * ∑ k ∈ Finset.Icc 1 n, (-1) ^ (k + 1) / (k + 1) * S_{k+1} * P_{n-k}`. -/
theorem gammaQuotientMultCoeff_eq_sum_Icc (lam u : ι → ℝ) (mu v : κ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gammaQuotientMultCoeff lam u mu v n =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k + 1) / (k + 1 : ℝ) * gammaQuotientS lam u mu v k *
          gammaQuotientMultCoeff lam u mu v (n - k) := by
  rw [gammaQuotientMultCoeff_def, expSeriesCoeff_eq_sum_Icc _ hn]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  rw [gammaQuotientLogCoeff_of_pos _ _ _ _ hk_pos, gammaQuotientMultCoeff_def]
  field_simp [hk0, (by positivity : (k : ℝ) + 1 ≠ 0)]

/-- Swapping numerator and denominator inverts `Real.gammaQuotient`. -/
theorem gammaQuotient_swap (lam u : ι → ℝ) (mu v : κ → ℝ) (x : ℝ) :
    gammaQuotient mu v lam u x = (gammaQuotient lam u mu v x)⁻¹ := by
  rw [gammaQuotient_def, gammaQuotient_def, inv_div]

/-- Swapping numerator and denominator negates `Real.gammaQuotientLambda`. -/
theorem gammaQuotientLambda_swap (lam : ι → ℝ) (mu : κ → ℝ) :
    gammaQuotientLambda mu lam = -gammaQuotientLambda lam mu := by
  rw [gammaQuotientLambda_def, gammaQuotientLambda_def, neg_sub]

/-- Swapping numerator and denominator negates `Real.gammaQuotientTheta`. -/
theorem gammaQuotientTheta_swap (lam : ι → ℝ) (mu : κ → ℝ) :
    gammaQuotientTheta mu lam = -gammaQuotientTheta lam mu := by
  rw [gammaQuotientTheta_def, gammaQuotientTheta_def, gammaQuotientLambda_swap]; ring

/-- Swapping numerator and denominator negates `Real.gammaQuotientU`. -/
theorem gammaQuotientU_swap (u : ι → ℝ) (v : κ → ℝ) :
    gammaQuotientU v u = -gammaQuotientU u v := by
  rw [gammaQuotientU_def, gammaQuotientU_def, neg_sub]

/-- Swapping numerator and denominator negates `Real.gammaQuotientK`. -/
theorem gammaQuotientK_swap (lam u : ι → ℝ) (mu v : κ → ℝ) :
    gammaQuotientK mu v lam u = -gammaQuotientK lam u mu v := by
  rw [gammaQuotientK_def, gammaQuotientK_def]; ring

/-- Swapping numerator and denominator negates `Real.gammaQuotientS`. -/
theorem gammaQuotientS_swap (lam u : ι → ℝ) (mu v : κ → ℝ) (n : ℕ) :
    gammaQuotientS mu v lam u n = -gammaQuotientS lam u mu v n := by
  rw [gammaQuotientS_def, gammaQuotientS_def, neg_sub]

/-- Swapping numerator and denominator negates `Real.gammaQuotientLogCoeff`. -/
theorem gammaQuotientLogCoeff_swap (lam u : ι → ℝ) (mu v : κ → ℝ) (n : ℕ) :
    gammaQuotientLogCoeff mu v lam u n = -gammaQuotientLogCoeff lam u mu v n := by
  rw [gammaQuotientLogCoeff_def, gammaQuotientLogCoeff_def, gammaQuotientS_swap]
  split_ifs <;> ring

end Basic

section Self

variable {ι : Type*} [Fintype ι]

/-- Identical numerator and denominator factors give `Real.gammaQuotient = 1` when arguments are
positive. -/
theorem gammaQuotient_self {lam u : ι → ℝ} {x : ℝ} (hlam : ∀ j, 0 < lam j * x + u j) :
    gammaQuotient lam u lam u x = 1 :=
  div_self (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (Gamma_pos_of_pos (hlam j)).ne')

@[simp, grind =]
theorem gammaQuotientLambda_self (lam : ι → ℝ) : gammaQuotientLambda lam lam = 0 := by
  simp [gammaQuotientLambda_def]

@[simp, grind =]
theorem gammaQuotientTheta_self (lam : ι → ℝ) : gammaQuotientTheta lam lam = 0 := by
  simp [gammaQuotientTheta_def]

@[simp, grind =]
theorem gammaQuotientU_self (u : ι → ℝ) : gammaQuotientU u u = 0 := by
  simp [gammaQuotientU_def]

@[simp, grind =]
theorem gammaQuotientK_self (lam u : ι → ℝ) : gammaQuotientK lam u lam u = 0 := by
  simp [gammaQuotientK_def]

@[simp, grind =]
theorem gammaQuotientS_self (lam u : ι → ℝ) (n : ℕ) : gammaQuotientS lam u lam u n = 0 := by
  simp [gammaQuotientS_def]

@[simp, grind =]
theorem gammaQuotientLogCoeff_self (lam u : ι → ℝ) (n : ℕ) :
    gammaQuotientLogCoeff lam u lam u n = 0 := by
  simp [gammaQuotientLogCoeff_def]

/-- For identical numerator and denominator factors, the multiplicative coefficients satisfy
`P_0 = 1` and `P_n = 0` for `n ≥ 1`. -/
theorem gammaQuotientMultCoeff_self (lam u : ι → ℝ) (n : ℕ) :
    gammaQuotientMultCoeff lam u lam u n = if n = 0 then 1 else 0 := by
  rcases n with _ | m
  · simp
  · rw [gammaQuotientMultCoeff_def, expSeriesCoeff_succ]
    simp

end Self

/-! ### Algebraic collection of scaled Appell Stirling approximations -/

private theorem sum_stirlingScaledAppellApprox_eq {α : Type*} [Fintype α] (M : ℕ) (a b : α → ℝ)
    (x : ℝ) :
    ∑ j : α, stirlingScaledAppellApprox M (a j) (b j) x =
      (∑ j : α, a j) * x * log x +
        ((∑ j : α, a j * log (a j)) - ∑ j : α, a j) * x +
        (∑ j : α, (b j - 1 / 2)) * log x +
        (∑ j : α, (b j - 1 / 2) * log (a j)) +
        (Fintype.card α : ℝ) * (log (2 * Real.pi) / 2) +
        ∑ n ∈ Finset.Icc 1 M,
          (-1 : ℝ) ^ (n + 1) / ((n : ℝ) * (n + 1)) *
            (∑ j : α, (a j ^ n)⁻¹ * bernoulliFun (n + 1) (b j)) / x ^ n := by
  simp_rw [stirlingScaledAppellApprox_def, Finset.sum_add_distrib]
  have h1 : ∑ j : α, a j * x * log x = (∑ j : α, a j) * x * log x := by
    rw [Finset.sum_mul, Finset.sum_mul]
  have h2 : ∑ j : α, a j * (log (a j) - 1) * x =
      ((∑ j : α, a j * log (a j)) - ∑ j : α, a j) * x := by
    rw [← Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact congrArg (· * x) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have h3 : ∑ j : α, (b j - 1 / 2) * log x = (∑ j : α, (b j - 1 / 2)) * log x := by
    rw [Finset.sum_mul]
  have h4 : ∑ _j : α, log (2 * Real.pi) / 2 = (Fintype.card α : ℝ) * (log (2 * Real.pi) / 2) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h5 :
      ∑ j : α, ∑ n ∈ Finset.Icc 1 M,
          (-1 : ℝ) ^ (n + 1) * bernoulliFun (n + 1) (b j) /
            ((n : ℝ) * (n + 1) * a j ^ n * x ^ n) =
        ∑ n ∈ Finset.Icc 1 M,
          (-1 : ℝ) ^ (n + 1) / ((n : ℝ) * (n + 1)) *
            (∑ j : α, (a j ^ n)⁻¹ * bernoulliFun (n + 1) (b j)) / x ^ n := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [h1, h2, h3, h4, h5]

/-- Exact algebraic collection identity expressing the difference of numerator and denominator sums
of `Real.stirlingScaledAppellApprox` in terms of `gammaQuotientLambda`, `gammaQuotientTheta`,
`gammaQuotientU`, `gammaQuotientK`, and `gammaQuotientLogCoeff`. -/
theorem sum_stirlingScaledAppellApprox_sub_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (M : ℕ)
    (lam u : ι → ℝ) (mu v : κ → ℝ) (x : ℝ) :
    (∑ j : ι, stirlingScaledAppellApprox M (lam j) (u j) x) -
        ∑ k : κ, stirlingScaledAppellApprox M (mu k) (v k) x =
      gammaQuotientLambda lam mu * x * log x + gammaQuotientTheta lam mu * x +
        gammaQuotientU u v * log x + gammaQuotientK lam u mu v +
        ∑ n ∈ Finset.Icc 1 M, gammaQuotientLogCoeff lam u mu v n / x ^ n := by
  rw [sum_stirlingScaledAppellApprox_eq, sum_stirlingScaledAppellApprox_eq]
  have hseries :
      (∑ n ∈ Finset.Icc 1 M,
          (-1 : ℝ) ^ (n + 1) / ((n : ℝ) * (n + 1)) *
            (∑ j : ι, (lam j ^ n)⁻¹ * bernoulliFun (n + 1) (u j)) / x ^ n) -
        (∑ n ∈ Finset.Icc 1 M,
          (-1 : ℝ) ^ (n + 1) / ((n : ℝ) * (n + 1)) *
            (∑ k : κ, (mu k ^ n)⁻¹ * bernoulliFun (n + 1) (v k)) / x ^ n) =
        ∑ n ∈ Finset.Icc 1 M, gammaQuotientLogCoeff lam u mu v n / x ^ n := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [gammaQuotientLogCoeff_of_pos _ _ _ _ (Finset.mem_Icc.mp hn).1, gammaQuotientS_def]
    ring
  rw [gammaQuotientLambda_def, gammaQuotientTheta_def, gammaQuotientLambda_def, gammaQuotientU_def,
    gammaQuotientK_def]
  linarith [hseries]

/-! ### Uniform logarithmic expansion of unequal-scaling Gamma quotients -/

/-- **Uniform logarithmic expansion for unequal-scaling Gamma quotients**: for finite index types
`ι, κ`, truncation order `M : ℕ`, compact shift set `H ⊆ ℝ`, and lower scaling bound `0 < c`,
there exist `x₀ > 0` and `C ≥ 0` such that for all `x ≥ x₀`, all scalings `lam j ≥ c`, `mu k ≥ c`,
and all shifts `u j, v k ∈ H`, the quotient `gammaQuotient lam u mu v x` is strictly positive and
its logarithm differs from the truncated `M`-th Appell expansion by at most `C / x ^ (M + 1)`. -/
theorem exists_abs_log_gammaQuotient_sub_le (ι κ : Type*) [Fintype ι] [Fintype κ] (M : ℕ)
    {H : Set ℝ} (hH : IsCompact H) {c : ℝ} (hc : 0 < c) :
    ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 ≤ C ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ (lam u : ι → ℝ) (mu v : κ → ℝ),
        (∀ j, c ≤ lam j) → (∀ k, c ≤ mu k) → (∀ j, u j ∈ H) → (∀ k, v k ∈ H) →
        0 < gammaQuotient lam u mu v x ∧
          |log (gammaQuotient lam u mu v x) -
            (gammaQuotientLambda lam mu * x * log x + gammaQuotientTheta lam mu * x +
              gammaQuotientU u v * log x + gammaQuotientK lam u mu v +
              ∑ n ∈ Finset.Icc 1 M, gammaQuotientLogCoeff lam u mu v n / x ^ n)| ≤
            C / x ^ (M + 1) := by
  obtain ⟨x₀, K, hx₀, hK, hbd⟩ :=
    exists_abs_log_Gamma_mul_add_sub_stirlingScaledAppellApprox_le M hH hc
  refine ⟨x₀, ((Fintype.card ι : ℝ) + (Fintype.card κ : ℝ)) * K, hx₀, by positivity,
    fun x hx lam u mu v hlam hmu hu hv ↦ ?_⟩
  have hnum_pos : ∀ j, 0 < lam j * x + u j := fun j ↦ (hbd x hx (lam j) (hlam j) (u j) (hu j)).1
  have hden_pos : ∀ k, 0 < mu k * x + v k := fun k ↦ (hbd x hx (mu k) (hmu k) (v k) (hv k)).1
  refine ⟨gammaQuotient_pos hnum_pos hden_pos, ?_⟩
  rw [log_gammaQuotient hnum_pos hden_pos, ← sum_stirlingScaledAppellApprox_sub_sum]
  have hdiff :
      ((∑ j : ι, log (Gamma (lam j * x + u j))) - ∑ k : κ, log (Gamma (mu k * x + v k))) -
          ((∑ j : ι, stirlingScaledAppellApprox M (lam j) (u j) x) -
            ∑ k : κ, stirlingScaledAppellApprox M (mu k) (v k) x) =
        (∑ j : ι, (log (Gamma (lam j * x + u j)) -
            stirlingScaledAppellApprox M (lam j) (u j) x)) -
          ∑ k : κ, (log (Gamma (mu k * x + v k)) -
            stirlingScaledAppellApprox M (mu k) (v k) x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  have hnum_bd :
      |∑ j : ι, (log (Gamma (lam j * x + u j)) -
          stirlingScaledAppellApprox M (lam j) (u j) x)| ≤
        (Fintype.card ι : ℝ) * (K / x ^ (M + 1)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ (hbd x hx (lam j) (hlam j) (u j) (hu j)).2).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hden_bd :
      |∑ k : κ, (log (Gamma (mu k * x + v k)) -
          stirlingScaledAppellApprox M (mu k) (v k) x)| ≤
        (Fintype.card κ : ℝ) * (K / x ^ (M + 1)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ (hbd x hx (mu k) (hmu k) (v k) (hv k)).2).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  rw [hdiff]
  exact (abs_sub _ _).trans ((add_le_add hnum_bd hden_bd).trans_eq (by ring))

/-! ### Uniform coefficient bounds and multiplicative expansion -/

/-- Uniform bound on `Real.gammaQuotientS` for scalings `lam j, mu k ≥ c > 0` and shifts
`u j, v k ∈ H` in a compact set `H ⊆ ℝ`. -/
theorem exists_abs_gammaQuotientS_le (ι κ : Type*) [Fintype ι] [Fintype κ] (n : ℕ)
    {H : Set ℝ} (hH : IsCompact H) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (lam u : ι → ℝ) (mu v : κ → ℝ),
        (∀ j, c ≤ lam j) → (∀ k, c ≤ mu k) → (∀ j, u j ∈ H) → (∀ k, v k ∈ H) →
        |gammaQuotientS lam u mu v n| ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hH.exists_bound_of_continuousOn (continuous_bernoulliFun (n + 1)).continuousOn
  set B₁ : ℝ := max B₀ 0
  have hB₁_nn : 0 ≤ B₁ := le_max_right B₀ 0
  have hB₁_bd : ∀ t ∈ H, |bernoulliFun (n + 1) t| ≤ B₁ := fun t ht ↦
    (by simpa only [Real.norm_eq_abs] using hB₀ t ht : |bernoulliFun (n + 1) t| ≤ B₀).trans
      (le_max_left B₀ 0)
  have hterm : ∀ {a t : ℝ}, c ≤ a → t ∈ H → |(a ^ n)⁻¹ * bernoulliFun (n + 1) t| ≤
      (c ^ n)⁻¹ * B₁ := by
    intro a t ha ht
    have ha_pos : 0 < a := lt_of_lt_of_le hc ha
    rw [abs_mul, abs_inv, abs_pow, abs_of_pos ha_pos]
    exact mul_le_mul (inv_anti₀ (pow_pos hc n) (pow_le_pow_left₀ hc.le ha n))
      (hB₁_bd t ht) (abs_nonneg _) (by positivity)
  refine ⟨((Fintype.card ι : ℝ) + (Fintype.card κ : ℝ)) * ((c ^ n)⁻¹ * B₁), by positivity,
    fun lam u mu v hlam hmu hu hv ↦ ?_⟩
  rw [gammaQuotientS_def]
  have hnum : |∑ j : ι, (lam j ^ n)⁻¹ * bernoulliFun (n + 1) (u j)| ≤
      (Fintype.card ι : ℝ) * ((c ^ n)⁻¹ * B₁) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ hterm (hlam j) (hu j)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hden : |∑ k : κ, (mu k ^ n)⁻¹ * bernoulliFun (n + 1) (v k)| ≤
      (Fintype.card κ : ℝ) * ((c ^ n)⁻¹ * B₁) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ hterm (hmu k) (hv k)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  exact (abs_sub _ _).trans ((add_le_add hnum hden).trans_eq (by ring))

/-- Uniform bound on `Real.gammaQuotientLogCoeff lam u mu v n` across `n ≤ M`, for scalings
`lam j, mu k ≥ c > 0` and shifts `u j, v k ∈ H` in a compact set `H ⊆ ℝ`. -/
theorem exists_abs_gammaQuotientLogCoeff_le (ι κ : Type*) [Fintype ι] [Fintype κ] (M : ℕ)
    {H : Set ℝ} (hH : IsCompact H) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (lam u : ι → ℝ) (mu v : κ → ℝ),
        (∀ j, c ≤ lam j) → (∀ k, c ≤ mu k) → (∀ j, u j ∈ H) → (∀ k, v k ∈ H) →
        ∀ n ≤ M, |gammaQuotientLogCoeff lam u mu v n| ≤ B := by
  choose Bs hBs_nn hBs_le using fun n : ℕ ↦ exists_abs_gammaQuotientS_le ι κ n hH hc
  refine ⟨∑ n ∈ Finset.range (M + 1), Bs n,
    Finset.sum_nonneg fun n _ ↦ hBs_nn n,
    fun lam u mu v hlam hmu hu hv n hn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [gammaQuotientLogCoeff_zero, abs_zero]
    exact Finset.sum_nonneg fun k _ ↦ hBs_nn k
  · rw [gammaQuotientLogCoeff_of_pos _ _ _ _ hn_pos, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
      one_pow, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * (n + 1))]
    have hcoeff_le : (1 : ℝ) / ((n : ℝ) * (n + 1)) ≤ 1 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      rw [div_le_one (by positivity)]
      nlinarith
    have hmem : n ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    calc 1 / ((n : ℝ) * (n + 1)) * |gammaQuotientS lam u mu v n|
        ≤ 1 * Bs n := mul_le_mul hcoeff_le (hBs_le n lam u mu v hlam hmu hu hv)
            (abs_nonneg _) zero_le_one
      _ = Bs n := one_mul _
      _ ≤ ∑ k ∈ Finset.range (M + 1), Bs k :=
          Finset.single_le_sum (fun k _ ↦ hBs_nn k) hmem

/-- **Uniform multiplicative expansion for general unequal-scaling Gamma quotients (ratio form)**:
for finite index types `ι, κ`, truncation order `M : ℕ`, compact shift set `H ⊆ ℝ`, and lower
scaling bound `0 < c`, there exist `x₀ > 0` and `C ≥ 0` such that for all `x ≥ x₀`, `lam j ≥ c`,
`mu k ≥ c`, and `u j, v k ∈ H`,
`gammaQuotient lam u mu v x / (exp K * exp (Λ * x * log x) * exp (Θ * x) * x ^ U)` differs from
`∑ n ∈ Finset.range (M + 1), gammaQuotientMultCoeff lam u mu v n / x ^ n` by at most
`C / x ^ (M + 1)`. -/
theorem exists_abs_gammaQuotient_div_leading_unbalanced_sub_le (ι κ : Type*) [Fintype ι] [Fintype κ]
    (M : ℕ) {H : Set ℝ} (hH : IsCompact H) {c : ℝ} (hc : 0 < c) :
    ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 ≤ C ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ (lam u : ι → ℝ) (mu v : κ → ℝ),
        (∀ j, c ≤ lam j) → (∀ k, c ≤ mu k) → (∀ j, u j ∈ H) → (∀ k, v k ∈ H) →
        |gammaQuotient lam u mu v x /
            (exp (gammaQuotientK lam u mu v) *
              exp (gammaQuotientLambda lam mu * x * log x) *
              exp (gammaQuotientTheta lam mu * x) *
              x ^ gammaQuotientU u v) -
          ∑ n ∈ Finset.range (M + 1), gammaQuotientMultCoeff lam u mu v n / x ^ n| ≤
          C / x ^ (M + 1) := by
  obtain ⟨x₁, C₁, hx₁, hC₁, hlog⟩ := exists_abs_log_gammaQuotient_sub_le ι κ M hH hc
  obtain ⟨B₀, hB₀, hcoeff⟩ := exists_abs_gammaQuotientLogCoeff_le ι κ M hH hc
  set B : ℝ := max B₀ C₁
  have hB : 0 ≤ B := le_trans hB₀ (le_max_left B₀ C₁)
  obtain ⟨x₂, C, hx₂, hC, hexp⟩ := exists_abs_exp_sub_sum_expSeriesCoeff_le M hB
  refine ⟨max x₁ x₂, C, lt_of_lt_of_le hx₁ (le_max_left x₁ x₂), hC,
    fun x hx lam u mu v hlam hmu hu hv ↦ ?_⟩
  have hx1 : x₁ ≤ x := (le_max_left x₁ x₂).trans hx
  have hx2 : x₂ ≤ x := (le_max_right x₁ x₂).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le hx₁ hx1
  obtain ⟨hF_pos, hlog_bd⟩ := hlog x hx1 lam u mu v hlam hmu hu hv
  set S : ℝ := ∑ n ∈ Finset.Icc 1 M, gammaQuotientLogCoeff lam u mu v n / x ^ n
  set base : ℝ := gammaQuotientLambda lam mu * x * log x + gammaQuotientTheta lam mu * x +
    gammaQuotientU u v * log x + gammaQuotientK lam u mu v
  set r : ℝ := log (gammaQuotient lam u mu v x) - (base + S)
  have hr_bd : |r| ≤ B / x ^ (M + 1) :=
    hlog_bd.trans (div_le_div_of_nonneg_right (le_max_right B₀ C₁) (by positivity))
  have ha_bd : ∀ k ∈ Finset.Icc 1 M, |gammaQuotientLogCoeff lam u mu v k| ≤ B := fun k hk ↦
    (hcoeff lam u mu v hlam hmu hu hv k (Finset.mem_Icc.mp hk).2).trans (le_max_left B₀ C₁)
  have hlead_eq :
      exp (gammaQuotientK lam u mu v) * exp (gammaQuotientLambda lam mu * x * log x) *
          exp (gammaQuotientTheta lam mu * x) * x ^ gammaQuotientU u v = exp base := by
    rw [rpow_def_of_pos hx_pos, ← exp_add, ← exp_add, ← exp_add]
    congr 1; dsimp only [base]; ring
  have hdiv_eq :
      gammaQuotient lam u mu v x /
          (exp (gammaQuotientK lam u mu v) * exp (gammaQuotientLambda lam mu * x * log x) *
            exp (gammaQuotientTheta lam mu * x) * x ^ gammaQuotientU u v) = exp (S + r) := by
    rw [hlead_eq, ← exp_log hF_pos, ← exp_sub]
    congr 1; dsimp only [r]; ring
  rw [hdiv_eq]
  simpa only [gammaQuotientMultCoeff_def] using
    hexp (gammaQuotientLogCoeff lam u mu v) ha_bd x hx2 r hr_bd

/-- **Uniform multiplicative expansion for general unequal-scaling Gamma quotients (product form)**:
for finite index types `ι, κ`, truncation order `M : ℕ`, compact shift set `H ⊆ ℝ`, and lower
scaling bound `0 < c`, there exist `x₀ > 0` and `C ≥ 0` such that for all `x ≥ x₀`, `lam j ≥ c`,
`mu k ≥ c`, and `u j, v k ∈ H`, `gammaQuotient lam u mu v x` equals
`exp K * exp (Λ * x * log x) * exp (Θ * x) * x ^ U * ∑ n ∈ Finset.range (M + 1), P_n / x ^ n`
up to an error bounded by `exp K * exp (Λ * x * log x) * exp (Θ * x) * x ^ U * (C / x ^ (M + 1))`.
-/
theorem exists_abs_gammaQuotient_sub_leading_unbalanced_mul_le (ι κ : Type*) [Fintype ι] [Fintype κ]
    (M : ℕ) {H : Set ℝ} (hH : IsCompact H) {c : ℝ} (hc : 0 < c) :
    ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 ≤ C ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ (lam u : ι → ℝ) (mu v : κ → ℝ),
        (∀ j, c ≤ lam j) → (∀ k, c ≤ mu k) → (∀ j, u j ∈ H) → (∀ k, v k ∈ H) →
        |gammaQuotient lam u mu v x -
            exp (gammaQuotientK lam u mu v) *
              exp (gammaQuotientLambda lam mu * x * log x) *
              exp (gammaQuotientTheta lam mu * x) *
              x ^ gammaQuotientU u v *
              ∑ n ∈ Finset.range (M + 1), gammaQuotientMultCoeff lam u mu v n / x ^ n| ≤
          exp (gammaQuotientK lam u mu v) *
            exp (gammaQuotientLambda lam mu * x * log x) *
            exp (gammaQuotientTheta lam mu * x) *
            x ^ gammaQuotientU u v * (C / x ^ (M + 1)) := by
  obtain ⟨x₀, C, hx₀, hC, hdiv⟩ :=
    exists_abs_gammaQuotient_div_leading_unbalanced_sub_le ι κ M hH hc
  refine ⟨x₀, C, hx₀, hC, fun x hx lam u mu v hlam hmu hu hv ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  set L : ℝ := exp (gammaQuotientK lam u mu v) * exp (gammaQuotientLambda lam mu * x * log x) *
    exp (gammaQuotientTheta lam mu * x) * x ^ gammaQuotientU u v
  have hL_pos : 0 < L := by positivity
  set P : ℝ := ∑ n ∈ Finset.range (M + 1), gammaQuotientMultCoeff lam u mu v n / x ^ n
  have hmul : gammaQuotient lam u mu v x - L * P = L * (gammaQuotient lam u mu v x / L - P) := by
    field_simp [hL_pos.ne']
  rw [hmul, abs_mul, abs_of_pos hL_pos]
  exact mul_le_mul_of_nonneg_left (hdiv x hx lam u mu v hlam hmu hu hv) hL_pos.le

/-- **Uniform multiplicative expansion for balanced Gamma quotients (ratio form)**: under the
balance condition `gammaQuotientLambda lam mu = 0`, for finite index types `ι, κ`, truncation
order `M : ℕ`, compact shift set `H ⊆ ℝ`, and lower scaling bound `0 < c`, there exist `x₀ > 0`
and `C ≥ 0` such that for all `x ≥ x₀`, `lam j ≥ c`, `mu k ≥ c`, and `u j, v k ∈ H`,
`gammaQuotient lam u mu v x / (exp K * exp (Θ * x) * x ^ U)` differs from
`∑ n ∈ Finset.range (M + 1), gammaQuotientMultCoeff lam u mu v n / x ^ n` by at most
`C / x ^ (M + 1)`. -/
theorem exists_abs_gammaQuotient_div_leading_sub_le (ι κ : Type*) [Fintype ι] [Fintype κ] (M : ℕ)
    {H : Set ℝ} (hH : IsCompact H) {c : ℝ} (hc : 0 < c) :
    ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 ≤ C ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ (lam u : ι → ℝ) (mu v : κ → ℝ),
        (∀ j, c ≤ lam j) → (∀ k, c ≤ mu k) → (∀ j, u j ∈ H) → (∀ k, v k ∈ H) →
        gammaQuotientLambda lam mu = 0 →
        |gammaQuotient lam u mu v x /
            (exp (gammaQuotientK lam u mu v) * exp (gammaQuotientTheta lam mu * x) *
              x ^ gammaQuotientU u v) -
          ∑ n ∈ Finset.range (M + 1), gammaQuotientMultCoeff lam u mu v n / x ^ n| ≤
          C / x ^ (M + 1) := by
  obtain ⟨x₀, C, hx₀, hC, hdiv⟩ :=
    exists_abs_gammaQuotient_div_leading_unbalanced_sub_le ι κ M hH hc
  refine ⟨x₀, C, hx₀, hC, fun x hx lam u mu v hlam hmu hu hv hΛ ↦ ?_⟩
  simpa only [hΛ, zero_mul, exp_zero, mul_one] using hdiv x hx lam u mu v hlam hmu hu hv

/-- **Uniform multiplicative expansion for balanced Gamma quotients (product form)**: under the
balance condition `gammaQuotientLambda lam mu = 0`, for finite index types `ι, κ`, truncation
order `M : ℕ`, compact shift set `H ⊆ ℝ`, and lower scaling bound `0 < c`, there exist `x₀ > 0`
and `C ≥ 0` such that for all `x ≥ x₀`, `lam j ≥ c`, `mu k ≥ c`, and `u j, v k ∈ H`,
`gammaQuotient lam u mu v x` equals
`exp K * exp (Θ * x) * x ^ U * ∑ n ∈ Finset.range (M + 1), gammaQuotientMultCoeff ... n / x ^ n`
up to an error bounded by `exp K * exp (Θ * x) * x ^ U * (C / x ^ (M + 1))`. -/
theorem exists_abs_gammaQuotient_sub_leading_mul_le (ι κ : Type*) [Fintype ι] [Fintype κ] (M : ℕ)
    {H : Set ℝ} (hH : IsCompact H) {c : ℝ} (hc : 0 < c) :
    ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 ≤ C ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ (lam u : ι → ℝ) (mu v : κ → ℝ),
        (∀ j, c ≤ lam j) → (∀ k, c ≤ mu k) → (∀ j, u j ∈ H) → (∀ k, v k ∈ H) →
        gammaQuotientLambda lam mu = 0 →
        |gammaQuotient lam u mu v x -
            exp (gammaQuotientK lam u mu v) * exp (gammaQuotientTheta lam mu * x) *
              x ^ gammaQuotientU u v *
              ∑ n ∈ Finset.range (M + 1), gammaQuotientMultCoeff lam u mu v n / x ^ n| ≤
          exp (gammaQuotientK lam u mu v) * exp (gammaQuotientTheta lam mu * x) *
            x ^ gammaQuotientU u v * (C / x ^ (M + 1)) := by
  obtain ⟨x₀, C, hx₀, hC, hmul⟩ :=
    exists_abs_gammaQuotient_sub_leading_unbalanced_mul_le ι κ M hH hc
  refine ⟨x₀, C, hx₀, hC, fun x hx lam u mu v hlam hmu hu hv hΛ ↦ ?_⟩
  simpa only [hΛ, zero_mul, exp_zero, mul_one] using hmul x hx lam u mu v hlam hmu hu hv

end Real
