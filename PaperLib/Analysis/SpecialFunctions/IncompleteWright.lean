module

public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaPochhammer
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Classical and Incomplete Fox–Wright Generalized Hypergeometric Functions

This module develops the classical Fox–Wright generalized hypergeometric function ${}_p\Psi_q$
and its upper and lower incomplete generalizations ${}_p\overline{\Psi}_q$ and
${}_p\underline{\Psi}_q$ with optional per-factor truncation thresholds $\tau_i, \sigma_j \in
\mathbb{R} \cup \{\bot\}$:

* `Complex.gammaOrUpper x? s` and `Complex.gammaOrLower x? s`: factor evaluations returning
  `Complex.Gamma s` for `none` ($\bot$) and `PaperLib.IncompleteGamma.upperIncompleteGamma s x` /
  `PaperLib.IncompleteGamma.lowerIncompleteGamma s x` for `some x`.
* `Complex.foxWright a b z`: classical Fox–Wright series
  $\sum_{n=0}^{\infty} \frac{\prod_{i=1}^p \Gamma(A_i + \alpha_i n)}
  {\prod_{j=1}^q \Gamma(B_j + \beta_j n)} \frac{z^n}{n!}$.
* `Complex.foxWrightUpper a b xa xb z` and `Complex.foxWrightLower a b xa xb z`: upper and lower
  incomplete Fox–Wright functions with optional truncation arrays `xa : Fin p → Option ℝ` and
  `xb : Fin q → Option ℝ`.
* `Complex.foxWrightIndex a b`: the Fox–Wright convergence index
  $\Delta = \sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i$.

## Main declarations

* `Complex.gammaOrUpper`, `Complex.gammaOrLower`, `Complex.gammaOrUpper_def`,
  `Complex.gammaOrLower_def`: optional-threshold Gamma factor evaluations.
* `Complex.foxWrightCoeff`, `Complex.foxWrightUpperCoeff`, `Complex.foxWrightLowerCoeff`,
  `Complex.foxWright`, `Complex.foxWrightUpper`, `Complex.foxWrightLower`,
  `Complex.foxWrightIndex`: series coefficients, functions, and convergence index with `_def`,
  `_none`, and `_zero` APIs.
* `Complex.exists_norm_foxWrightCoeff_le`, `Complex.exists_norm_foxWrightUpperCoeff_le`,
  `Complex.exists_norm_foxWrightLowerCoeff_le`: Stirling-asymptotic coefficient bounds
  $\|c_n\| \le C K^n n^{-(1 + \Delta)n + \nu_0}$ for large $n$.
* `Complex.summable_norm_foxWrightTerm`, `Complex.summable_norm_foxWrightUpperTerm`,
  `Complex.summable_norm_foxWrightLowerTerm`, `Complex.hasSum_foxWright`,
  `Complex.hasSum_foxWrightUpper`, `Complex.hasSum_foxWrightLower`: absolute convergence on
  $\mathbb{C}$ under $\Delta > -1$.
* `Complex.analyticOnNhd_foxWright`, `Complex.differentiable_foxWright`,
  `Complex.analyticOnNhd_foxWrightUpper`, `Complex.differentiable_foxWrightUpper`,
  `Complex.analyticOnNhd_foxWrightLower`, `Complex.differentiable_foxWrightLower`: entireness on
  $\mathbb{C}$ under $\Delta > -1$.
* `Complex.foxWrightLower_add_foxWrightUpper`, `Complex.foxWrightLower_add_foxWrightUpper_cons`:
  single-threshold decompositions ${}_p\underline{\Psi}_q + {}_p\overline{\Psi}_q = {}_p\Psi_q$.
* `Complex.prabhakar_eq_div_foxWright`,
  `Complex.tsum_upperIncompletePochhammer_eq_inv_Gamma_mul_foxWrightUpper`,
  `Complex.tsum_lowerIncompletePochhammer_eq_inv_Gamma_mul_foxWrightLower`: reductions of
  Prabhakar and incomplete Prabhakar/Mittag-Leffler series to ${}_1\Psi_1$,
  ${}_1\overline{\Psi}_1$, and ${}_1\underline{\Psi}_1$.
* `Complex.foxWright_one_one_eq_exp`, `Complex.foxWrightUpper_one_one_zero`,
  `Complex.foxWrightLower_one_one_zero`, `Complex.foxWrightIndex_half_witness`,
  `Complex.differentiable_foxWrightUpper_half_witness`, `Complex.foxWrightUpper_half_witness_zero`:
  concrete exponential and $\rho = 1/2$ non-vacuity witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.IncompleteGamma Set
open scoped Nat Real Topology

namespace Complex

/-! ### Core definitions, unfolding lemmas, and boundary specializations -/

/-- Factor evaluation for the upper incomplete Fox–Wright series: returns `Complex.Gamma s`
when the optional threshold is `none`, and `PaperLib.IncompleteGamma.upperIncompleteGamma s x`
when it is `some x`. -/
def gammaOrUpper (x? : Option ℝ) (s : ℂ) : ℂ :=
  match x? with
  | none => Complex.Gamma s
  | some x => PaperLib.IncompleteGamma.upperIncompleteGamma s x

/-- Unfolding lemma for `Complex.gammaOrUpper`. -/
theorem gammaOrUpper_def (x? : Option ℝ) (s : ℂ) :
    gammaOrUpper x? s = match x? with
      | none => Complex.Gamma s
      | some x => PaperLib.IncompleteGamma.upperIncompleteGamma s x := by
  rfl

@[simp, grind =]
theorem gammaOrUpper_none (s : ℂ) : gammaOrUpper none s = Complex.Gamma s := by
  rfl

@[simp, grind =]
theorem gammaOrUpper_some (x : ℝ) (s : ℂ) :
    gammaOrUpper (some x) s = PaperLib.IncompleteGamma.upperIncompleteGamma s x := by
  rfl

/-- Factor evaluation for the lower incomplete Fox–Wright series: returns `Complex.Gamma s`
when the optional threshold is `none`, and `PaperLib.IncompleteGamma.lowerIncompleteGamma s x`
when it is `some x`. -/
def gammaOrLower (x? : Option ℝ) (s : ℂ) : ℂ :=
  match x? with
  | none => Complex.Gamma s
  | some x => PaperLib.IncompleteGamma.lowerIncompleteGamma s x

/-- Unfolding lemma for `Complex.gammaOrLower`. -/
theorem gammaOrLower_def (x? : Option ℝ) (s : ℂ) :
    gammaOrLower x? s = match x? with
      | none => Complex.Gamma s
      | some x => PaperLib.IncompleteGamma.lowerIncompleteGamma s x := by
  rfl

@[simp, grind =]
theorem gammaOrLower_none (s : ℂ) : gammaOrLower none s = Complex.Gamma s := by
  rfl

@[simp, grind =]
theorem gammaOrLower_some (x : ℝ) (s : ℂ) :
    gammaOrLower (some x) s = PaperLib.IncompleteGamma.lowerIncompleteGamma s x := by
  rfl

/-- The `n`-th power-series coefficient of the classical Fox–Wright function `${}_p\Psi_q`. -/
def foxWrightCoeff {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (n : ℕ) : ℂ :=
  (∏ i : Fin p, Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * n)) /
    ((∏ j : Fin q, Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * n)) * (n.factorial : ℂ))

/-- Unfolding lemma for `Complex.foxWrightCoeff`. -/
theorem foxWrightCoeff_def {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (n : ℕ) :
    foxWrightCoeff a b n =
      (∏ i : Fin p, Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * n)) /
        ((∏ j : Fin q, Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * n)) * (n.factorial : ℂ)) := by
  rfl

/-- The `n`-th power-series coefficient of the upper incomplete Fox–Wright function
`${}_p\overline{\Psi}_q`. -/
def foxWrightUpperCoeff {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) (n : ℕ) : ℂ :=
  (∏ i : Fin p, gammaOrUpper (xa i) ((a i).1 + ((a i).2 : ℂ) * n)) /
    ((∏ j : Fin q, gammaOrUpper (xb j) ((b j).1 + ((b j).2 : ℂ) * n)) * (n.factorial : ℂ))

/-- Unfolding lemma for `Complex.foxWrightUpperCoeff`. -/
theorem foxWrightUpperCoeff_def {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) (n : ℕ) :
    foxWrightUpperCoeff a b xa xb n =
      (∏ i : Fin p, gammaOrUpper (xa i) ((a i).1 + ((a i).2 : ℂ) * n)) /
        ((∏ j : Fin q, gammaOrUpper (xb j) ((b j).1 + ((b j).2 : ℂ) * n)) *
          (n.factorial : ℂ)) := by
  rfl

@[simp, grind =]
theorem foxWrightUpperCoeff_none {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (n : ℕ) :
    foxWrightUpperCoeff a b (fun _ ↦ none) (fun _ ↦ none) n = foxWrightCoeff a b n := by
  simp [foxWrightUpperCoeff_def, foxWrightCoeff_def]

/-- The `n`-th power-series coefficient of the lower incomplete Fox–Wright function
`${}_p\underline{\Psi}_q`. -/
def foxWrightLowerCoeff {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) (n : ℕ) : ℂ :=
  (∏ i : Fin p, gammaOrLower (xa i) ((a i).1 + ((a i).2 : ℂ) * n)) /
    ((∏ j : Fin q, gammaOrLower (xb j) ((b j).1 + ((b j).2 : ℂ) * n)) * (n.factorial : ℂ))

/-- Unfolding lemma for `Complex.foxWrightLowerCoeff`. -/
theorem foxWrightLowerCoeff_def {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) (n : ℕ) :
    foxWrightLowerCoeff a b xa xb n =
      (∏ i : Fin p, gammaOrLower (xa i) ((a i).1 + ((a i).2 : ℂ) * n)) /
        ((∏ j : Fin q, gammaOrLower (xb j) ((b j).1 + ((b j).2 : ℂ) * n)) *
          (n.factorial : ℂ)) := by
  rfl

@[simp, grind =]
theorem foxWrightLowerCoeff_none {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (n : ℕ) :
    foxWrightLowerCoeff a b (fun _ ↦ none) (fun _ ↦ none) n = foxWrightCoeff a b n := by
  simp [foxWrightLowerCoeff_def, foxWrightCoeff_def]

/-- The classical Fox–Wright generalized hypergeometric function
`${}_p\Psi_q[(A_i, \alpha_i); (B_j, \beta_j) \mid z]`. -/
def foxWright {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, foxWrightCoeff a b n * z ^ n

/-- Unfolding lemma for `Complex.foxWright`. -/
theorem foxWright_def {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (z : ℂ) :
    foxWright a b z = ∑' n : ℕ, foxWrightCoeff a b n * z ^ n := by
  rfl

/-- Series expansion of `Complex.foxWright` in ratio-of-products form. -/
theorem foxWright_eq_tsum_div {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (z : ℂ) :
    foxWright a b z = ∑' n : ℕ,
      ((∏ i : Fin p, Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * n)) /
        (∏ j : Fin q, Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * n))) *
        (z ^ n / (n.factorial : ℂ)) := by
  rw [foxWright_def]
  refine tsum_congr fun n ↦ ?_
  rw [foxWrightCoeff_def]
  ring

/-- The upper incomplete Fox–Wright generalized hypergeometric function
`${}_p\overline{\Psi}_q`. -/
def foxWrightUpper {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, foxWrightUpperCoeff a b xa xb n * z ^ n

/-- Unfolding lemma for `Complex.foxWrightUpper`. -/
theorem foxWrightUpper_def {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) (z : ℂ) :
    foxWrightUpper a b xa xb z = ∑' n : ℕ, foxWrightUpperCoeff a b xa xb n * z ^ n := by
  rfl

/-- Series expansion of `Complex.foxWrightUpper` in ratio-of-products form. -/
theorem foxWrightUpper_eq_tsum_div {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) (z : ℂ) :
    foxWrightUpper a b xa xb z = ∑' n : ℕ,
      ((∏ i : Fin p, gammaOrUpper (xa i) ((a i).1 + ((a i).2 : ℂ) * n)) /
        (∏ j : Fin q, gammaOrUpper (xb j) ((b j).1 + ((b j).2 : ℂ) * n))) *
        (z ^ n / (n.factorial : ℂ)) := by
  rw [foxWrightUpper_def]
  refine tsum_congr fun n ↦ ?_
  rw [foxWrightUpperCoeff_def]
  ring

@[simp, grind =]
theorem foxWrightUpper_none {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (z : ℂ) :
    foxWrightUpper a b (fun _ ↦ none) (fun _ ↦ none) z = foxWright a b z := by
  simp [foxWrightUpper_def, foxWright_def]

/-- The lower incomplete Fox–Wright generalized hypergeometric function
`${}_p\underline{\Psi}_q`. -/
def foxWrightLower {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, foxWrightLowerCoeff a b xa xb n * z ^ n

/-- Unfolding lemma for `Complex.foxWrightLower`. -/
theorem foxWrightLower_def {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) (z : ℂ) :
    foxWrightLower a b xa xb z = ∑' n : ℕ, foxWrightLowerCoeff a b xa xb n * z ^ n := by
  rfl

/-- Series expansion of `Complex.foxWrightLower` in ratio-of-products form. -/
theorem foxWrightLower_eq_tsum_div {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) (z : ℂ) :
    foxWrightLower a b xa xb z = ∑' n : ℕ,
      ((∏ i : Fin p, gammaOrLower (xa i) ((a i).1 + ((a i).2 : ℂ) * n)) /
        (∏ j : Fin q, gammaOrLower (xb j) ((b j).1 + ((b j).2 : ℂ) * n))) *
        (z ^ n / (n.factorial : ℂ)) := by
  rw [foxWrightLower_def]
  refine tsum_congr fun n ↦ ?_
  rw [foxWrightLowerCoeff_def]
  ring

@[simp, grind =]
theorem foxWrightLower_none {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (z : ℂ) :
    foxWrightLower a b (fun _ ↦ none) (fun _ ↦ none) z = foxWright a b z := by
  simp [foxWrightLower_def, foxWright_def]

@[simp, grind =]
theorem foxWright_zero {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) :
    foxWright a b 0 =
      (∏ i : Fin p, Complex.Gamma (a i).1) / (∏ j : Fin q, Complex.Gamma (b j).1) := by
  rw [foxWright_def, tsum_eq_single 0]
  · simp [foxWrightCoeff_def]
  · intro n hn
    simp [zero_pow hn]

@[simp, grind =]
theorem foxWrightUpper_zero {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) :
    foxWrightUpper a b xa xb 0 =
      (∏ i : Fin p, gammaOrUpper (xa i) (a i).1) /
        (∏ j : Fin q, gammaOrUpper (xb j) (b j).1) := by
  rw [foxWrightUpper_def, tsum_eq_single 0]
  · simp [foxWrightUpperCoeff_def]
  · intro n hn
    simp [zero_pow hn]

@[simp, grind =]
theorem foxWrightLower_zero {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) :
    foxWrightLower a b xa xb 0 =
      (∏ i : Fin p, gammaOrLower (xa i) (a i).1) /
        (∏ j : Fin q, gammaOrLower (xb j) (b j).1) := by
  rw [foxWrightLower_def, tsum_eq_single 0]
  · simp [foxWrightLowerCoeff_def]
  · intro n hn
    simp [zero_pow hn]

/-- The Fox–Wright convergence index
$\Delta = \sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i$. -/
def foxWrightIndex {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) : ℝ :=
  (∑ j : Fin q, (b j).2) - ∑ i : Fin p, (a i).2

/-- Unfolding lemma for `Complex.foxWrightIndex`. -/
theorem foxWrightIndex_def {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) :
    foxWrightIndex a b = (∑ j : Fin q, (b j).2) - ∑ i : Fin p, (a i).2 := by
  rfl

/-! ### Stirling asymptotics and entireness under `\Delta > -1` -/

private lemma abs_log_le_two_mul_abs_sub_one {t : ℝ} (ht : 1 / 2 ≤ t) :
    |Real.log t| ≤ 2 * |t - 1| := by
  have ht_pos : 0 < t := by linarith
  rcases le_or_gt 1 t with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg (sub_nonneg.2 h1)]
    have hlog := Real.log_le_sub_one_of_pos ht_pos
    linarith [abs_nonneg (t - 1)]
  · rw [abs_of_nonpos (Real.log_nonpos ht_pos.le h1.le), abs_of_nonpos (sub_nonpos.2 h1.le),
      ← Real.log_inv]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.2 ht_pos)
    have hle : t⁻¹ - 1 ≤ 2 * (1 - t) := by
      rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ ht_pos]
      nlinarith
    linarith

private lemma exists_abs_log_norm_Gamma_shift_sub_le (C : ℂ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (B : ℝ) (N : ℕ), 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      1 ≤ (C + (γ : ℂ) * (n : ℂ)).re ∧ Complex.Gamma (C + (γ : ℂ) * (n : ℂ)) ≠ 0 ∧
      |Real.log ‖Complex.Gamma (C + (γ : ℂ) * (n : ℂ))‖ -
        (γ * (n : ℝ) * Real.log n + (γ * Real.log γ - γ) * n +
          (C.re - 1 / 2) * Real.log n)| ≤ B := by
  let M : ℝ := (|C.re| + 2 * ‖C‖ + |C.re - 1 / 2| + 1) / γ
  let N : ℕ := max 1 ⌈M⌉₊
  let B : ℝ := 2 + |C.im| * π + |C.re| + |Real.log (2 * π) / 2| +
    4 * ‖C‖ + |(C.re - 1 / 2) * Real.log γ|
  refine ⟨B, N, le_max_left 1 ⌈M⌉₊, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 ⌈M⌉₊).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hM : M ≤ n := (Nat.le_ceil M).trans (by exact_mod_cast (le_max_right 1 ⌈M⌉₊).trans hn)
  have hγn : |C.re| + 2 * ‖C‖ + |C.re - 1 / 2| + 1 ≤ γ * n := by
    have := mul_le_mul_of_nonneg_left hM hγ.le
    rwa [mul_div_cancel₀ _ hγ.ne'] at this
  set s : ℂ := C + (γ : ℂ) * (n : ℂ)
  have hs_re : s.re = C.re + γ * n := by simp [s]
  have hs_im : s.im = C.im := by simp [s]
  have hs_re_ge1 : 1 ≤ s.re := by
    linarith [neg_abs_le C.re, abs_nonneg (C.re - 1 / 2), norm_nonneg C]
  have hs_re_pos : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_re_pos
  have hG_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_re_pos
  have harg : |s.arg| ≤ π - π / 2 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re_pos)]
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := π / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg hs_ne
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have herr : 2 / ‖s‖ ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith [Complex.re_le_norm s])
  have hst2 : |Real.log ‖Complex.Gamma s‖ - ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re +
      Real.log (2 * π) / 2)| ≤ 2 := hst.trans herr
  have him_arg : |s.im * s.arg| ≤ |C.im| * π := by
    rw [hs_im, abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi s) (abs_nonneg C.im)
  have hnorm_diff : |‖s‖ - γ * n| ≤ ‖C‖ := by
    have hγn_norm : ‖((γ : ℂ) * (n : ℂ))‖ = γ * n := by
      rw [norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hγ.le]
    simpa [s, add_comm, hγn_norm, abs_of_pos hγ] using
      abs_norm_sub_norm_le ((γ : ℂ) * (n : ℂ) + C) ((γ : ℂ) * (n : ℂ))
  have hγn_pos : 0 < γ * n := mul_pos hγ hn_pos
  set t : ℝ := ‖s‖ / (γ * n)
  have ht_diff : |t - 1| ≤ ‖C‖ / (γ * n) := by
    have ht1 : t - 1 = (‖s‖ - γ * n) / (γ * n) := by
      dsimp [t]; field_simp [hγn_pos.ne']
    rw [ht1, abs_div, abs_of_pos hγn_pos]
    exact div_le_div_of_nonneg_right hnorm_diff hγn_pos.le
  have ht_half : 1 / 2 ≤ t := by
    have hC_half : ‖C‖ / (γ * n) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hγn_pos zero_lt_two]
      linarith [abs_nonneg C.re, abs_nonneg (C.re - 1 / 2)]
    linarith [(abs_le.mp (ht_diff.trans hC_half)).1]
  have hlog_t : |Real.log t| ≤ 2 * (‖C‖ / (γ * n)) :=
    (abs_log_le_two_mul_abs_sub_one ht_half).trans (mul_le_mul_of_nonneg_left ht_diff zero_le_two)
  have hre_half : |s.re - 1 / 2| ≤ 2 * (γ * n) := by
    have hsub : s.re - 1 / 2 = γ * n + (C.re - 1 / 2) := by rw [hs_re]; ring
    rw [hsub]
    calc |γ * n + (C.re - 1 / 2)| ≤ |γ * n| + |C.re - 1 / 2| := abs_add_le _ _
      _ = γ * n + |C.re - 1 / 2| := by rw [abs_of_pos hγn_pos]
      _ ≤ 2 * (γ * n) := by linarith [abs_nonneg C.re, norm_nonneg C]
  have hlog_s_eq : Real.log ‖s‖ = Real.log t + (Real.log γ + Real.log n) := by
    have ht_pos : 0 < t := by linarith
    rw [← Real.log_mul hγ.ne' hn_pos.ne', ← Real.log_mul ht_pos.ne' hγn_pos.ne']
    dsimp [t]
    rw [div_mul_cancel₀ _ hγn_pos.ne']
  have hprod_t : |(s.re - 1 / 2) * Real.log t| ≤ 4 * ‖C‖ := by
    rw [abs_mul]
    calc |s.re - 1 / 2| * |Real.log t| ≤ (2 * (γ * n)) * (2 * (‖C‖ / (γ * n))) :=
          mul_le_mul hre_half hlog_t (abs_nonneg _) (by positivity)
      _ = 4 * ‖C‖ := by field_simp [hγn_pos.ne']; ring
  have hmain_eq : ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re + Real.log (2 * π) / 2) -
      (γ * (n : ℝ) * Real.log n + (γ * Real.log γ - γ) * n + (C.re - 1 / 2) * Real.log n) =
      (s.re - 1 / 2) * Real.log t - s.im * s.arg - C.re + Real.log (2 * π) / 2 +
        (C.re - 1 / 2) * Real.log γ := by
    rw [hlog_s_eq, hs_re]
    ring
  refine ⟨hs_re_ge1, hG_ne, ?_⟩
  have htri : |Real.log ‖Complex.Gamma s‖ - (γ * (n : ℝ) * Real.log n + (γ * Real.log γ - γ) * n +
      (C.re - 1 / 2) * Real.log n)| ≤
      |Real.log ‖Complex.Gamma s‖ - ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re +
        Real.log (2 * π) / 2)| +
      |((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re + Real.log (2 * π) / 2) -
        (γ * (n : ℝ) * Real.log n + (γ * Real.log γ - γ) * n + (C.re - 1 / 2) * Real.log n)| :=
    abs_sub_le _ _ _
  rw [hmain_eq] at htri
  have hrem : |(s.re - 1 / 2) * Real.log t - s.im * s.arg - C.re + Real.log (2 * π) / 2 +
      (C.re - 1 / 2) * Real.log γ| ≤ |C.im| * π + |C.re| + |Real.log (2 * π) / 2| +
      4 * ‖C‖ + |(C.re - 1 / 2) * Real.log γ| := by
    have h1 := abs_add_le ((s.re - 1 / 2) * Real.log t - s.im * s.arg - C.re +
      Real.log (2 * π) / 2) ((C.re - 1 / 2) * Real.log γ)
    have h2 := abs_add_le ((s.re - 1 / 2) * Real.log t - s.im * s.arg - C.re)
      (Real.log (2 * π) / 2)
    have h3 := abs_sub_le ((s.re - 1 / 2) * Real.log t - s.im * s.arg) 0 C.re
    have h4 := abs_sub_le ((s.re - 1 / 2) * Real.log t) 0 (s.im * s.arg)
    simp only [sub_zero, zero_sub, abs_neg] at h3 h4
    linarith
  dsimp [B]
  linarith

private lemma norm_lowerIncompleteGamma_le_max_rpow_div (s : ℂ) (hs : 0 < s.re) (y : ℝ) :
    ‖lowerIncompleteGamma s y‖ ≤ (max y 1) ^ s.re / s.re := by
  rcases le_or_gt y 0 with hy | hy
  · rw [lowerIncompleteGamma_of_nonpos_right s hy, norm_zero]
    positivity
  · have hle := (norm_lowerIncompleteGamma_le hs y).trans_eq
      (TauCeti.lowerIncompleteGamma_eq_integral hy.le)
    have hint : ∫ t in (0 : ℝ)..y, t ^ (s.re - 1) * Real.exp (-t) ≤
        ∫ t in (0 : ℝ)..y, t ^ (s.re - 1) := by
      refine intervalIntegral.integral_mono_on hy.le
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 y)
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun t ht ↦ ?_
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _) hexp
    have hpow : ∫ t in (0 : ℝ)..y, t ^ (s.re - 1) = y ^ s.re / s.re := by
      rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s.re - 1)), sub_add_cancel,
        Real.zero_rpow hs.ne', sub_zero]
    have hmax : y ^ s.re / s.re ≤ (max y 1) ^ s.re / s.re := by
      gcongr
      exact le_max_left y 1
    exact hle.trans ((hint.trans_eq hpow).trans hmax)

private lemma exists_gammaOrUpper_lower_bound (y? : Option ℝ) (B : ℂ) {β : ℝ} (hβ : 0 < β) :
    ∃ (N : ℕ), ∀ n : ℕ, N ≤ n →
      0 < ‖Complex.Gamma (B + (β : ℂ) * (n : ℂ))‖ ∧
      (1 / 2 : ℝ) * ‖Complex.Gamma (B + (β : ℂ) * (n : ℂ))‖ ≤
        ‖gammaOrUpper y? (B + (β : ℂ) * (n : ℂ))‖ := by
  match y? with
  | none =>
    obtain ⟨_, N, _, hN⟩ := exists_abs_log_norm_Gamma_shift_sub_le B hβ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpos : 0 < ‖Complex.Gamma (B + (β : ℂ) * (n : ℂ))‖ := norm_pos_iff.mpr (hN n hn).2.1
    refine ⟨hpos, ?_⟩
    rw [gammaOrUpper_none]
    linarith
  | some y =>
    obtain ⟨b, N₁, hN₁_ge1, hN₁⟩ := exists_abs_log_norm_Gamma_shift_sub_le B hβ
    let M : ℝ := max y 1
    have hM : 1 ≤ M := le_max_right y 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM
    let D : ℝ := |b| + Real.log 2 + |B.re| * Real.log M +
      |β * Real.log β - β| + |B.re - 1 / 2| + β * Real.log M
    have htend : Tendsto (fun n : ℕ ↦ β * Real.log n) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hβ
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (htend.eventually_ge_atTop D)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
    have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (hN₁_ge1.trans hn1)
    have hlog_n : 0 ≤ Real.log n := Real.log_nonneg hn_ge1
    have hlog_le : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    obtain ⟨hs_ge1, hG_ne, hst⟩ := hN₁ n hn1
    have hs_pos : 0 < (B + (β : ℂ) * (n : ℂ)).re := by linarith
    have hG_pos : 0 < ‖Complex.Gamma (B + (β : ℂ) * (n : ℂ))‖ := norm_pos_iff.mpr hG_ne
    have hs_re : (B + (β : ℂ) * (n : ℂ)).re = B.re + β * n := by simp
    have hlog_low : β * (n : ℝ) * Real.log n + (β * Real.log β - β) * n +
        (B.re - 1 / 2) * Real.log n - b ≤
        Real.log ‖Complex.Gamma (B + (β : ℂ) * (n : ℂ))‖ := by
      linarith [(abs_le.mp hst).1]
    have hDn : D * n ≤ β * n * Real.log n := by
      calc D * n ≤ (β * Real.log n) * n := mul_le_mul_of_nonneg_right (hN₂ n hn2) (by linarith)
        _ = β * n * Real.log n := by ring
    have hB_le : B.re * Real.log M ≤ |B.re| * Real.log M * n := by
      calc B.re * Real.log M ≤ |B.re| * Real.log M :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hlogM_nn
        _ ≤ |B.re| * Real.log M * n :=
            le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hlogM_nn) hn_ge1
    have hb_le : b ≤ |b| * n :=
      (le_abs_self b).trans (le_mul_of_one_le_right (abs_nonneg _) hn_ge1)
    have hlog2_le : Real.log 2 ≤ Real.log 2 * n :=
      le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hn_ge1
    have hlin_le : -( |β * Real.log β - β| * n ) ≤ (β * Real.log β - β) * n := by
      nlinarith [neg_abs_le (β * Real.log β - β)]
    have hlog_re_le : -(|B.re - 1 / 2| * n) ≤ (B.re - 1 / 2) * Real.log n := by
      have h1 : -(|B.re - 1 / 2| * Real.log n) ≤ (B.re - 1 / 2) * Real.log n := by
        nlinarith [neg_abs_le (B.re - 1 / 2)]
      have h2 : |B.re - 1 / 2| * Real.log n ≤ |B.re - 1 / 2| * n :=
        mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
      linarith
    have hlog_cmp : (B.re + β * n) * Real.log M + Real.log 2 ≤
        Real.log ‖Complex.Gamma (B + (β : ℂ) * (n : ℂ))‖ := by
      dsimp [D] at hDn
      linarith
    have hlow_bound : ‖lowerIncompleteGamma (B + (β : ℂ) * (n : ℂ)) y‖ ≤
        (1 / 2 : ℝ) * ‖Complex.Gamma (B + (β : ℂ) * (n : ℂ))‖ := by
      have h1 := norm_lowerIncompleteGamma_le_max_rpow_div (B + (β : ℂ) * (n : ℂ)) hs_pos y
      have h2 : (M ^ (B + (β : ℂ) * (n : ℂ)).re / (B + (β : ℂ) * (n : ℂ)).re) ≤
          Real.exp ((B.re + β * n) * Real.log M) := by
        rw [hs_re, Real.rpow_def_of_pos hM_pos, mul_comm (Real.log M)]
        exact div_le_self (Real.exp_pos _).le (by linarith [hs_ge1, hs_re])
      have h3 : Real.exp ((B.re + β * n) * Real.log M) ≤
          (1 / 2 : ℝ) * ‖Complex.Gamma (B + (β : ℂ) * (n : ℂ))‖ := by
        have h3' := Real.exp_le_exp.mpr (show (B.re + β * n) * Real.log M ≤
          Real.log ‖Complex.Gamma (B + (β : ℂ) * (n : ℂ))‖ - Real.log 2 by linarith)
        rw [Real.exp_sub, Real.exp_log hG_pos, Real.exp_log (by norm_num), div_eq_mul_inv] at h3'
        simpa only [one_div, mul_comm] using h3'
      exact h1.trans (h2.trans h3)
    have hcomp := lowerIncompleteGamma_add_upperIncompleteGamma_of_re_pos hs_pos y
    have htri := norm_add_le (lowerIncompleteGamma (B + (β : ℂ) * (n : ℂ)) y)
      (upperIncompleteGamma (B + (β : ℂ) * (n : ℂ)) y)
    rw [hcomp] at htri
    refine ⟨hG_pos, ?_⟩
    rw [gammaOrUpper_some]
    linarith

private lemma exists_norm_prod_div_prod_mul_factorial_le {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (num : Fin p → ℕ → ℂ) (den : Fin q → ℕ → ℂ)
    (hnum : ∀ i, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖num i n‖ ≤ Real.Gamma ((a i).1.re + (a i).2 * n))
    (hden : ∀ j, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < ‖Complex.Gamma ((b j).1 + (b j).2 * (n : ℂ))‖ ∧
      (1 / 2 : ℝ) * ‖Complex.Gamma ((b j).1 + (b j).2 * (n : ℂ))‖ ≤ ‖den j n‖) :
    ∃ (C K : ℝ) (ν₀ : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < K ∧ 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ‖(∏ i : Fin p, num i n) / ((∏ j : Fin q, den j n) * (n.factorial : ℂ))‖ ≤
        C * K ^ n * (n : ℝ) ^ (-(1 + foxWrightIndex a b) * (n : ℝ) + ν₀) := by
  classical
  choose Nnum hNnum using hnum
  choose Nden hNden using hden
  have hst_a : ∀ i : Fin p, ∃ (Ba : ℝ) (Na : ℕ), 1 ≤ Na ∧ ∀ n : ℕ, Na ≤ n →
      1 ≤ (((a i).1.re : ℂ) + ((a i).2 : ℂ) * (n : ℂ)).re ∧
      Complex.Gamma (((a i).1.re : ℂ) + ((a i).2 : ℂ) * (n : ℂ)) ≠ 0 ∧
      |Real.log ‖Complex.Gamma (((a i).1.re : ℂ) + ((a i).2 : ℂ) * (n : ℂ))‖ -
        ((a i).2 * (n : ℝ) * Real.log n + ((a i).2 * Real.log (a i).2 - (a i).2) * n +
          ((a i).1.re - 1 / 2) * Real.log n)| ≤ Ba :=
    fun i ↦ exists_abs_log_norm_Gamma_shift_sub_le ((a i).1.re : ℂ) (ha i)
  choose Ba Na hNa_ge1 hNa using hst_a
  have hst_b : ∀ j : Fin q, ∃ (Bb : ℝ) (Nb : ℕ), 1 ≤ Nb ∧ ∀ n : ℕ, Nb ≤ n →
      1 ≤ ((b j).1 + ((b j).2 : ℂ) * (n : ℂ)).re ∧
      Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * (n : ℂ)) ≠ 0 ∧
      |Real.log ‖Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * (n : ℂ))‖ -
        ((b j).2 * (n : ℝ) * Real.log n + ((b j).2 * Real.log (b j).2 - (b j).2) * n +
          ((b j).1.re - 1 / 2) * Real.log n)| ≤ Bb :=
    fun j ↦ exists_abs_log_norm_Gamma_shift_sub_le (b j).1 (hb j)
  choose Bb Nb hNb_ge1 hNb using hst_b
  obtain ⟨Bfac, Nfac, hNfac_ge1, hNfac⟩ :=
    exists_abs_log_norm_Gamma_shift_sub_le (1 : ℂ) zero_lt_one
  let N₀ : ℕ := max 1 (max (max (Finset.univ.sup Nnum) (Finset.univ.sup Na))
    (max (max (Finset.univ.sup Nden) (Finset.univ.sup Nb)) Nfac))
  let Btot : ℝ := (∑ i : Fin p, Ba i) + (∑ j : Fin q, (Bb j + Real.log 2)) + Bfac
  let L : ℝ := (1 + foxWrightIndex a b) + (∑ i : Fin p, (a i).2 * Real.log (a i).2) -
    (∑ j : Fin q, (b j).2 * Real.log (b j).2)
  let ν₀ : ℝ := (∑ i : Fin p, ((a i).1.re - 1 / 2)) - (∑ j : Fin q, ((b j).1.re - 1 / 2)) -
    (1 / 2 : ℝ)
  refine ⟨Real.exp Btot, Real.exp L, ν₀, N₀, Real.exp_pos _, Real.exp_pos _,
    le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_ge1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_ge1
  have hle_num : ∀ i : Fin p, ‖num i n‖ ≤
      Real.exp ((a i).2 * (n : ℝ) * Real.log n + ((a i).2 * Real.log (a i).2 - (a i).2) * n +
        ((a i).1.re - 1 / 2) * Real.log n + Ba i) := fun i ↦ by
    have hni : Nnum i ≤ n :=
      (Finset.le_sup (Finset.mem_univ i)).trans <|
        (le_max_left _ _).trans <| (le_max_left _ _).trans <| (le_max_right _ _).trans hn
    have hnai : Na i ≤ n :=
      (Finset.le_sup (Finset.mem_univ i)).trans <|
        (le_max_right _ _).trans <| (le_max_left _ _).trans <| (le_max_right _ _).trans hn
    obtain ⟨hre1, _, hst⟩ := hNa i n hnai
    have hre_pos : 0 < (a i).1.re + (a i).2 * n := by
      simpa using lt_of_lt_of_le zero_lt_one hre1
    have hG_pos : 0 < Real.Gamma ((a i).1.re + (a i).2 * n) := Real.Gamma_pos_of_pos hre_pos
    have hG_norm : ‖Complex.Gamma (((a i).1.re : ℂ) + ((a i).2 : ℂ) * (n : ℂ))‖ =
        Real.Gamma ((a i).1.re + (a i).2 * n) := by
      rw [show (((a i).1.re : ℂ) + ((a i).2 : ℂ) * (n : ℂ)) =
        (((a i).1.re + (a i).2 * n : ℝ) : ℂ) by push_cast; rfl,
        Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG_pos.le]
    rw [hG_norm] at hst
    have hlog_up : Real.log (Real.Gamma ((a i).1.re + (a i).2 * n)) ≤
        (a i).2 * (n : ℝ) * Real.log n + ((a i).2 * Real.log (a i).2 - (a i).2) * n +
          ((a i).1.re - 1 / 2) * Real.log n + Ba i := by
      linarith [(abs_le.mp hst).2]
    have hG_le : Real.Gamma ((a i).1.re + (a i).2 * n) ≤
        Real.exp ((a i).2 * (n : ℝ) * Real.log n + ((a i).2 * Real.log (a i).2 - (a i).2) * n +
          ((a i).1.re - 1 / 2) * Real.log n + Ba i) := by
      simpa only [Real.exp_log hG_pos] using Real.exp_le_exp.mpr hlog_up
    exact (hNnum i n hni).trans hG_le
  have hle_den : ∀ j : Fin q, ‖den j n‖⁻¹ ≤
      Real.exp (-((b j).2 * (n : ℝ) * Real.log n + ((b j).2 * Real.log (b j).2 - (b j).2) * n +
        ((b j).1.re - 1 / 2) * Real.log n) + (Bb j + Real.log 2)) := fun j ↦ by
    have hdj : Nden j ≤ n :=
      (Finset.le_sup (Finset.mem_univ j)).trans <|
        (le_max_left _ _).trans <| (le_max_left _ _).trans <|
          (le_max_right _ _).trans <| (le_max_right _ _).trans hn
    have hnbj : Nb j ≤ n :=
      (Finset.le_sup (Finset.mem_univ j)).trans <|
        (le_max_right _ _).trans <| (le_max_left _ _).trans <|
          (le_max_right _ _).trans <| (le_max_right _ _).trans hn
    obtain ⟨hG_pos, hden_ge⟩ := hNden j n hdj
    obtain ⟨_, _, hst⟩ := hNb j n hnbj
    have hden_pos : 0 < ‖den j n‖ := by linarith
    have h1 : ‖den j n‖⁻¹ ≤ 2 * ‖Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * (n : ℂ))‖⁻¹ := by
      rw [inv_le_iff_one_le_mul₀' hden_pos]
      have h2 := mul_le_mul_of_nonneg_right hden_ge (inv_nonneg.2 hG_pos.le)
      rw [mul_assoc, mul_inv_cancel₀ hG_pos.ne', mul_one] at h2
      linarith
    have hlog_low : Real.log ‖Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * (n : ℂ))‖ ≥
        (b j).2 * (n : ℝ) * Real.log n + ((b j).2 * Real.log (b j).2 - (b j).2) * n +
          ((b j).1.re - 1 / 2) * Real.log n - Bb j := by
      linarith [(abs_le.mp hst).1]
    have hG_inv : ‖Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * (n : ℂ))‖⁻¹ ≤
        Real.exp (-((b j).2 * (n : ℝ) * Real.log n + ((b j).2 * Real.log (b j).2 - (b j).2) * n +
          ((b j).1.re - 1 / 2) * Real.log n) + Bb j) := by
      rw [← Real.exp_log hG_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc ‖den j n‖⁻¹ ≤ 2 * ‖Complex.Gamma ((b j).1 + ((b j).2 : ℂ) * (n : ℂ))‖⁻¹ := h1
      _ ≤ Real.exp (Real.log 2) *
          Real.exp (-((b j).2 * (n : ℝ) * Real.log n + ((b j).2 * Real.log (b j).2 - (b j).2) * n +
            ((b j).1.re - 1 / 2) * Real.log n) + Bb j) := by
          rw [Real.exp_log (by norm_num)]
          exact mul_le_mul_of_nonneg_left hG_inv zero_le_two
      _ = Real.exp (-((b j).2 * (n : ℝ) * Real.log n + ((b j).2 * Real.log (b j).2 - (b j).2) * n +
            ((b j).1.re - 1 / 2) * Real.log n) + (Bb j + Real.log 2)) := by
          rw [← Real.exp_add]; ring_nf
  have hle_fac : (n.factorial : ℝ)⁻¹ ≤
      Real.exp (-((n : ℝ) * Real.log n - n + (1 / 2 : ℝ) * Real.log n) + Bfac) := by
    have hn_fac : Nfac ≤ n :=
      (le_max_right _ _).trans <| (le_max_right _ _).trans <| (le_max_right _ _).trans hn
    obtain ⟨_, _, hst⟩ := hNfac n hn_fac
    have hfac_norm : ‖Complex.Gamma ((1 : ℂ) + ((1 : ℝ) : ℂ) * (n : ℂ))‖ = (n.factorial : ℝ) := by
      rw [show (1 : ℂ) + ((1 : ℝ) : ℂ) * (n : ℂ) = (n : ℂ) + 1 by simp; ring,
        Complex.Gamma_nat_eq_factorial, Complex.norm_natCast]
    rw [hfac_norm] at hst
    simp only [one_mul, Real.log_one, mul_zero, zero_sub, one_re] at hst
    have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [← Real.exp_log hfac_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hst).1])
  have hprod_num : ‖∏ i : Fin p, num i n‖ ≤ Real.exp (∑ i : Fin p,
      ((a i).2 * (n : ℝ) * Real.log n + ((a i).2 * Real.log (a i).2 - (a i).2) * n +
        ((a i).1.re - 1 / 2) * Real.log n + Ba i)) := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      fun i _ ↦ hle_num i).trans_eq (Real.exp_sum _ _).symm
  have hprod_den : ‖∏ j : Fin q, den j n‖⁻¹ ≤ Real.exp (∑ j : Fin q,
      (-((b j).2 * (n : ℝ) * Real.log n + ((b j).2 * Real.log (b j).2 - (b j).2) * n +
        ((b j).1.re - 1 / 2) * Real.log n) + (Bb j + Real.log 2))) := by
    rw [norm_prod, ← Finset.prod_inv_distrib]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.2 (norm_nonneg _))
      fun j _ ↦ hle_den j).trans_eq (Real.exp_sum _ _).symm
  have hnorm_eq : ‖(∏ i : Fin p, num i n) / ((∏ j : Fin q, den j n) * (n.factorial : ℂ))‖ =
      ‖∏ i : Fin p, num i n‖ * ‖∏ j : Fin q, den j n‖⁻¹ * (n.factorial : ℝ)⁻¹ := by
    rw [norm_div, norm_mul, Complex.norm_natCast, div_eq_mul_inv, mul_inv, mul_assoc]
  have hmul_exp : ‖∏ i : Fin p, num i n‖ * ‖∏ j : Fin q, den j n‖⁻¹ * (n.factorial : ℝ)⁻¹ ≤
      Real.exp (Btot + L * (n : ℝ) + (-(1 + foxWrightIndex a b) * (n : ℝ) + ν₀) * Real.log n) := by
    have h1 := mul_le_mul hprod_num hprod_den (inv_nonneg.2 (norm_nonneg _)) (Real.exp_pos _).le
    have h2 := mul_le_mul h1 hle_fac (inv_nonneg.2 (Nat.cast_nonneg _)) (by positivity)
    refine h2.trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [Btot, L, ν₀, foxWrightIndex]
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    ring
  refine hnorm_eq.symm ▸ hmul_exp.trans_eq ?_
  rw [Real.exp_add, Real.exp_add, ← Real.exp_nat_mul, mul_comm (n : ℝ) L,
    mul_comm _ (Real.log n), ← Real.rpow_def_of_pos hn_pos, mul_assoc]

private lemma exists_gammaOrUpper_upper_bound (x? : Option ℝ) (A : ℂ) {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖gammaOrUpper x? (A + (α : ℂ) * (n : ℂ))‖ ≤ Real.Gamma (A.re + α * n) := by
  obtain ⟨_, N, _, hN⟩ := exists_abs_log_norm_Gamma_shift_sub_le A hα
  refine ⟨N, fun n hn ↦ ?_⟩
  have hre : 0 < (A + (α : ℂ) * (n : ℂ)).re := by linarith [(hN n hn).1]
  have hre_eq : (A + (α : ℂ) * (n : ℂ)).re = A.re + α * n := by simp
  rw [← hre_eq]
  match x? with
  | none =>
    rw [gammaOrUpper_none]
    exact Complex.norm_Gamma_le_Gamma_re hre
  | some x =>
    rw [gammaOrUpper_some]
    exact norm_upperIncompleteGamma_le_Gamma_re_of_re_pos hre x

private lemma exists_gammaOrLower_upper_bound (x? : Option ℝ) (A : ℂ) {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖gammaOrLower x? (A + (α : ℂ) * (n : ℂ))‖ ≤ Real.Gamma (A.re + α * n) := by
  obtain ⟨_, N, _, hN⟩ := exists_abs_log_norm_Gamma_shift_sub_le A hα
  refine ⟨N, fun n hn ↦ ?_⟩
  have hre : 0 < (A + (α : ℂ) * (n : ℂ)).re := by linarith [(hN n hn).1]
  have hre_eq : (A + (α : ℂ) * (n : ℂ)).re = A.re + α * n := by simp
  rw [← hre_eq]
  match x? with
  | none =>
    rw [gammaOrLower_none]
    exact Complex.norm_Gamma_le_Gamma_re hre
  | some x =>
    rw [gammaOrLower_some]
    exact norm_lowerIncompleteGamma_le_Gamma_re hre x

/-- Stirling-asymptotic coefficient bound for the upper incomplete Fox–Wright function
`${}_p\overline{\Psi}_q`: whenever `(a i).2 > 0` and `(b j).2 > 0`, there exist `C, K > 0`,
`ν₀ : ℝ`, and `N₀ ≥ 1` such that `‖foxWrightUpperCoeff a b xa xb n‖ ≤ C * K^n * n^{-(1+Δ)n + ν₀}`
for all `n ≥ N₀`. -/
theorem exists_norm_foxWrightUpperCoeff_le {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) :
    ∃ (C K : ℝ) (ν₀ : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < K ∧ 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ‖foxWrightUpperCoeff a b xa xb n‖ ≤
        C * K ^ n * (n : ℝ) ^ (-(1 + foxWrightIndex a b) * (n : ℝ) + ν₀) := by
  simpa only [foxWrightUpperCoeff_def] using exists_norm_prod_div_prod_mul_factorial_le a b ha hb
    (fun i n ↦ gammaOrUpper (xa i) ((a i).1 + ((a i).2 : ℂ) * n))
    (fun j n ↦ gammaOrUpper (xb j) ((b j).1 + ((b j).2 : ℂ) * n))
    (fun i ↦ exists_gammaOrUpper_upper_bound (xa i) (a i).1 (ha i))
    (fun j ↦ exists_gammaOrUpper_lower_bound (xb j) (b j).1 (hb j))

/-- Stirling-asymptotic coefficient bound for the classical Fox–Wright function `${}_p\Psi_q`. -/
theorem exists_norm_foxWrightCoeff_le {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) :
    ∃ (C K : ℝ) (ν₀ : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < K ∧ 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ‖foxWrightCoeff a b n‖ ≤
        C * K ^ n * (n : ℝ) ^ (-(1 + foxWrightIndex a b) * (n : ℝ) + ν₀) := by
  simpa only [foxWrightUpperCoeff_none] using
    exists_norm_foxWrightUpperCoeff_le a b ha hb (fun _ ↦ none) (fun _ ↦ none)

/-- Stirling-asymptotic coefficient bound for the lower incomplete Fox–Wright function
`${}_p\underline{\Psi}_q` with untruncated denominator parameters (`xb = fun _ ↦ none`). -/
theorem exists_norm_foxWrightLowerCoeff_le {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) (xa : Fin p → Option ℝ) :
    ∃ (C K : ℝ) (ν₀ : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < K ∧ 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ‖foxWrightLowerCoeff a b xa (fun _ ↦ none) n‖ ≤
        C * K ^ n * (n : ℝ) ^ (-(1 + foxWrightIndex a b) * (n : ℝ) + ν₀) := by
  simpa only [foxWrightLowerCoeff_def, gammaOrLower_none, gammaOrUpper_none] using
    exists_norm_prod_div_prod_mul_factorial_le a b ha hb
      (fun i n ↦ gammaOrLower (xa i) ((a i).1 + ((a i).2 : ℂ) * n))
      (fun j n ↦ gammaOrUpper none ((b j).1 + ((b j).2 : ℂ) * n))
      (fun i ↦ exists_gammaOrLower_upper_bound (xa i) (a i).1 (ha i))
      (fun j ↦ exists_gammaOrUpper_lower_bound none (b j).1 (hb j))

private lemma summable_norm_mul_pow_of_stirling_bound {c : ℕ → ℂ} {Δ : ℝ} (hΔ : -1 < Δ)
    (hbound : ∃ (C K : ℝ) (ν₀ : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < K ∧ 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ‖c n‖ ≤ C * K ^ n * (n : ℝ) ^ (-(1 + Δ) * (n : ℝ) + ν₀)) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖c n * z ^ n‖ := by
  obtain ⟨C, K, ν₀, N₀, hC, hK, hN₀, hc⟩ := hbound
  let R : ℝ := max ‖z‖ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKR : 0 < K * R := mul_pos hK hR
  have h1Δ : 0 < 1 + Δ := by linarith
  have hhalf : 0 < (1 + Δ) / 2 := half_pos h1Δ
  let T₁ : ℝ := Real.log (K * R) + 1 + |Real.log C|
  have htend1 : Tendsto (fun n : ℕ ↦ (1 + Δ) / 2 * Real.log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hhalf
  have htend2 : Tendsto (fun n : ℕ ↦ (1 + Δ) / 2 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hhalf
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend1.eventually_ge_atTop T₁)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (htend2.eventually_ge_atTop |ν₀|)
  let N : ℕ := max N₀ (max N₁ N₂)
  have hev : ∀ n : ℕ, N ≤ n → ‖c n * z ^ n‖ ≤ (Real.exp (-1)) ^ n := fun n hn ↦ by
    have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (hN₀.trans hn0)
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog_n : 0 ≤ Real.log n := Real.log_nonneg hn_ge1
    have hterm_le : ‖c n * z ^ n‖ ≤ C * (K * R) ^ n * (n : ℝ) ^ (-(1 + Δ) * (n : ℝ) + ν₀) := by
      rw [norm_mul, norm_pow]
      have hzR : ‖z‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) n
      calc ‖c n‖ * ‖z‖ ^ n ≤ (C * K ^ n * (n : ℝ) ^ (-(1 + Δ) * (n : ℝ) + ν₀)) * R ^ n :=
            mul_le_mul (hc n hn0) hzR (by positivity) (by positivity)
        _ = C * (K * R) ^ n * (n : ℝ) ^ (-(1 + Δ) * (n : ℝ) + ν₀) := by
            rw [mul_pow]; ring
    have hexp_eq : C * (K * R) ^ n * (n : ℝ) ^ (-(1 + Δ) * (n : ℝ) + ν₀) =
        Real.exp (Real.log C + (n : ℝ) * Real.log (K * R) +
          (-(1 + Δ) * (n : ℝ) + ν₀) * Real.log n) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hC, ← Real.rpow_natCast,
        mul_comm (n : ℝ) (Real.log (K * R)), ← Real.rpow_def_of_pos hKR,
        mul_comm (-(1 + Δ) * (n : ℝ) + ν₀) (Real.log n), ← Real.rpow_def_of_pos hn_pos, mul_assoc]
    have h1 : T₁ * (n : ℝ) ≤ (1 + Δ) / 2 * (n : ℝ) * Real.log n := by
      calc T₁ * (n : ℝ) ≤ ((1 + Δ) / 2 * Real.log n) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (hN₁ n hn1) hn_pos.le
        _ = (1 + Δ) / 2 * (n : ℝ) * Real.log n := by ring
    have h2 : ν₀ * Real.log n ≤ (1 + Δ) / 2 * (n : ℝ) * Real.log n := by
      calc ν₀ * Real.log n ≤ |ν₀| * Real.log n :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hlog_n
        _ ≤ ((1 + Δ) / 2 * (n : ℝ)) * Real.log n :=
            mul_le_mul_of_nonneg_right (hN₂ n hn2) hlog_n
    have hC_le : Real.log C ≤ |Real.log C| * (n : ℝ) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hn_ge1)
    have hexp_le : Real.log C + (n : ℝ) * Real.log (K * R) +
        (-(1 + Δ) * (n : ℝ) + ν₀) * Real.log n ≤ -(n : ℝ) := by
      dsimp [T₁] at h1
      linarith
    have hpow_eq : Real.exp (-(n : ℝ)) = (Real.exp (-1)) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    exact hterm_le.trans (hexp_eq.symm ▸ (Real.exp_le_exp.mpr hexp_le).trans_eq hpow_eq)
  rw [← summable_nat_add_iff N]
  have hgeom : Summable fun n : ℕ ↦ (Real.exp (-1)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ hev (k + N) (Nat.le_add_left N k)) (hgeom.comp_injective (add_left_injective N))

private lemma analyticOnNhd_tsum_of_stirling_bound {c : ℕ → ℂ} {Δ : ℝ} (hΔ : -1 < Δ)
    (hbound : ∃ (C K : ℝ) (ν₀ : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < K ∧ 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ‖c n‖ ≤ C * K ^ n * (n : ℝ) ^ (-(1 + Δ) * (n : ℝ) + ν₀)) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) Set.univ := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ p.le_radius_of_summable_norm ?_
    refine (summable_norm_mul_pow_of_stirling_bound hΔ hbound (r.1 : ℂ)).congr fun n ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.2]
    rfl
  have hp : HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) p 0 ⊤ := by
    have h0 := p.hasFPowerSeriesOnBall (by simp [hrad])
    rw [hrad] at h0
    refine h0.congr fun z _ ↦ ?_
    rw [FormalMultilinearSeries.sum]
    congr 1
    ext n
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  exact fun _ _ ↦ hp.analyticAt_of_mem (by simp)

/-- Absolute summability of `${}_p\overline{\Psi}_q` on all of $\mathbb{C}$ under
`foxWrightIndex a b > -1`. -/
theorem summable_norm_foxWrightUpperTerm {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) (hΔ : -1 < foxWrightIndex a b)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖foxWrightUpperCoeff a b xa xb n * z ^ n‖ :=
  summable_norm_mul_pow_of_stirling_bound hΔ
    (exists_norm_foxWrightUpperCoeff_le a b ha hb xa xb) z

/-- `HasSum` expansion of `${}_p\overline{\Psi}_q` on all of $\mathbb{C}$ under
`foxWrightIndex a b > -1`. -/
theorem hasSum_foxWrightUpper {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) (hΔ : -1 < foxWrightIndex a b)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ foxWrightUpperCoeff a b xa xb n * z ^ n)
      (foxWrightUpper a b xa xb z) :=
  (summable_norm_foxWrightUpperTerm a b ha hb hΔ xa xb z).of_norm.hasSum

/-- Analyticity of `${}_p\overline{\Psi}_q` on all of $\mathbb{C}$ under
`foxWrightIndex a b > -1`. -/
theorem analyticOnNhd_foxWrightUpper {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) (hΔ : -1 < foxWrightIndex a b)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) :
    AnalyticOnNhd ℂ (foxWrightUpper a b xa xb) Set.univ := by
  simpa only [funext (foxWrightUpper_def a b xa xb)] using
    analyticOnNhd_tsum_of_stirling_bound hΔ (exists_norm_foxWrightUpperCoeff_le a b ha hb xa xb)

/-- Entireness of `${}_p\overline{\Psi}_q` on $\mathbb{C}$ under `foxWrightIndex a b > -1`. -/
theorem differentiable_foxWrightUpper {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) (hΔ : -1 < foxWrightIndex a b)
    (xa : Fin p → Option ℝ) (xb : Fin q → Option ℝ) :
    Differentiable ℂ (foxWrightUpper a b xa xb) :=
  fun z ↦ (analyticOnNhd_foxWrightUpper a b ha hb hΔ xa xb z (mem_univ z)).differentiableAt

/-- Absolute summability of the classical Fox–Wright series `${}_p\Psi_q` on $\mathbb{C}$ under
`foxWrightIndex a b > -1`. -/
theorem summable_norm_foxWrightTerm {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) (hΔ : -1 < foxWrightIndex a b) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖foxWrightCoeff a b n * z ^ n‖ := by
  simpa only [foxWrightUpperCoeff_none] using
    summable_norm_foxWrightUpperTerm a b ha hb hΔ (fun _ ↦ none) (fun _ ↦ none) z

/-- `HasSum` expansion of the classical Fox–Wright series `${}_p\Psi_q` on $\mathbb{C}$ under
`foxWrightIndex a b > -1`. -/
theorem hasSum_foxWright {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) (hΔ : -1 < foxWrightIndex a b) (z : ℂ) :
    HasSum (fun n : ℕ ↦ foxWrightCoeff a b n * z ^ n) (foxWright a b z) :=
  (summable_norm_foxWrightTerm a b ha hb hΔ z).of_norm.hasSum

/-- Analyticity of the classical Fox–Wright function `${}_p\Psi_q` on $\mathbb{C}$ under
`foxWrightIndex a b > -1`. -/
theorem analyticOnNhd_foxWright {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) (hΔ : -1 < foxWrightIndex a b) :
    AnalyticOnNhd ℂ (foxWright a b) Set.univ := by
  simpa only [funext (foxWrightUpper_none a b)] using
    analyticOnNhd_foxWrightUpper a b ha hb hΔ (fun _ ↦ none) (fun _ ↦ none)

/-- Entireness of the classical Fox–Wright function `${}_p\Psi_q` on $\mathbb{C}$ under
`foxWrightIndex a b > -1`. -/
theorem differentiable_foxWright {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) (hΔ : -1 < foxWrightIndex a b) :
    Differentiable ℂ (foxWright a b) :=
  fun z ↦ (analyticOnNhd_foxWright a b ha hb hΔ z (mem_univ z)).differentiableAt

/-- Absolute summability of `${}_p\underline{\Psi}_q` on $\mathbb{C}$ with untruncated
denominator parameters (`xb = fun _ ↦ none`) under `foxWrightIndex a b > -1`. -/
theorem summable_norm_foxWrightLowerTerm {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) (hΔ : -1 < foxWrightIndex a b)
    (xa : Fin p → Option ℝ) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖foxWrightLowerCoeff a b xa (fun _ ↦ none) n * z ^ n‖ :=
  summable_norm_mul_pow_of_stirling_bound hΔ
    (exists_norm_foxWrightLowerCoeff_le a b ha hb xa) z

/-- `HasSum` expansion of `${}_p\underline{\Psi}_q` on $\mathbb{C}$ with untruncated
denominator parameters (`xb = fun _ ↦ none`) under `foxWrightIndex a b > -1`. -/
theorem hasSum_foxWrightLower {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) (hΔ : -1 < foxWrightIndex a b)
    (xa : Fin p → Option ℝ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ foxWrightLowerCoeff a b xa (fun _ ↦ none) n * z ^ n)
      (foxWrightLower a b xa (fun _ ↦ none) z) :=
  (summable_norm_foxWrightLowerTerm a b ha hb hΔ xa z).of_norm.hasSum

/-- Analyticity of `${}_p\underline{\Psi}_q` on $\mathbb{C}$ with untruncated denominator
parameters (`xb = fun _ ↦ none`) under `foxWrightIndex a b > -1`. -/
theorem analyticOnNhd_foxWrightLower {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) (hΔ : -1 < foxWrightIndex a b)
    (xa : Fin p → Option ℝ) :
    AnalyticOnNhd ℂ (foxWrightLower a b xa (fun _ ↦ none)) Set.univ := by
  simpa only [funext (foxWrightLower_def a b xa (fun _ ↦ none))] using
    analyticOnNhd_tsum_of_stirling_bound hΔ (exists_norm_foxWrightLowerCoeff_le a b ha hb xa)

/-- Entireness of `${}_p\underline{\Psi}_q` on $\mathbb{C}$ with untruncated denominator
parameters (`xb = fun _ ↦ none`) under `foxWrightIndex a b > -1`. -/
theorem differentiable_foxWrightLower {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2) (hΔ : -1 < foxWrightIndex a b)
    (xa : Fin p → Option ℝ) :
    Differentiable ℂ (foxWrightLower a b xa (fun _ ↦ none)) :=
  fun z ↦ (analyticOnNhd_foxWrightLower a b ha hb hΔ xa z (mem_univ z)).differentiableAt

/-! ### Decomposition, Prabhakar reductions, and non-vacuity witnesses -/

/-- Single-threshold Fox–Wright decomposition at an arbitrary numerator index `i₀ : Fin p`:
whenever `0 < (a i₀).1.re`, `∀ i, 0 < (a i).2`, `∀ j, 0 < (b j).2`, and
`-1 < foxWrightIndex a b`, truncating the `i₀`-th numerator slot at `x` splits `${}_p\Psi_q`
into lower and upper incomplete Fox–Wright functions. -/
theorem foxWrightLower_add_foxWrightUpper {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (i₀ : Fin p) (hai₀ : 0 < (a i₀).1.re) (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < foxWrightIndex a b) (x : ℝ) (z : ℂ) :
    foxWrightLower a b (Function.update (fun _ ↦ none) i₀ (some x)) (fun _ ↦ none) z +
      foxWrightUpper a b (Function.update (fun _ ↦ none) i₀ (some x)) (fun _ ↦ none) z =
        foxWright a b z := by
  let xa : Fin p → Option ℝ := Function.update (fun _ ↦ none) i₀ (some x)
  have hs_low := (summable_norm_foxWrightLowerTerm a b ha hb hΔ xa z).of_norm
  have hs_upp := (summable_norm_foxWrightUpperTerm a b ha hb hΔ xa (fun _ ↦ none) z).of_norm
  rw [foxWrightLower_def, foxWrightUpper_def, ← hs_low.tsum_add hs_upp, foxWright_def]
  refine tsum_congr fun n ↦ ?_
  rw [← add_mul]
  congr 1
  rw [foxWrightLowerCoeff_def, foxWrightUpperCoeff_def, foxWrightCoeff_def]
  simp only [gammaOrLower_none, gammaOrUpper_none, ← add_div]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hprod_low : ∏ i ∈ Finset.univ.erase i₀,
      gammaOrLower (xa i) ((a i).1 + ((a i).2 : ℂ) * n) =
      ∏ i ∈ Finset.univ.erase i₀, Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * n) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    simp [xa, Function.update_of_ne hne]
  have hprod_upp : ∏ i ∈ Finset.univ.erase i₀,
      gammaOrUpper (xa i) ((a i).1 + ((a i).2 : ℂ) * n) =
      ∏ i ∈ Finset.univ.erase i₀, Complex.Gamma ((a i).1 + ((a i).2 : ℂ) * n) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    simp [xa, Function.update_of_ne hne]
  rw [hprod_low, hprod_upp, ← add_mul]
  have hxa0 : xa i₀ = some x := by simp [xa]
  rw [hxa0, gammaOrLower_some, gammaOrUpper_some]
  have hre : 0 < ((a i₀).1 + ((a i₀).2 : ℂ) * n).re := by
    simp only [add_re, mul_re, ofReal_re, natCast_re, ofReal_im, natCast_im, mul_zero, sub_zero]
    nlinarith [ha i₀, Nat.cast_nonneg (α := ℝ) n]
  rw [lowerIncompleteGamma_add_upperIncompleteGamma_of_re_pos hre x]

/-- First-slot specialization of `Complex.foxWrightLower_add_foxWrightUpper` for `p + 1`
numerator parameters. -/
theorem foxWrightLower_add_foxWrightUpper_cons {p q : ℕ} (a : Fin (p + 1) → ℂ × ℝ)
    (b : Fin q → ℂ × ℝ) (ha0 : 0 < (a 0).1.re) (ha : ∀ i, 0 < (a i).2)
    (hb : ∀ j, 0 < (b j).2) (hΔ : -1 < foxWrightIndex a b) (x : ℝ) (z : ℂ) :
    foxWrightLower a b (Fin.cons (some x) (fun _ ↦ none)) (fun _ ↦ none) z +
      foxWrightUpper a b (Fin.cons (some x) (fun _ ↦ none)) (fun _ ↦ none) z =
        foxWright a b z := by
  have hupd : Function.update (fun _ : Fin (p + 1) ↦ none) 0 (some x) =
      Fin.cons (some x) (fun _ ↦ none) := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  simpa only [hupd] using foxWrightLower_add_foxWrightUpper a b 0 ha0 ha hb hΔ x z

private lemma complex_ne_neg_nat_of_re_pos_wright {δ : ℂ} (hδ : 0 < δ.re) (k : ℕ) :
    δ ≠ -(k : ℂ) := by
  intro h
  have hre := congrArg re h
  rw [neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma foxWright_one_one_ha (δ : ℂ) :
    ∀ i : Fin 1, 0 < ((![(δ, 1)] : Fin 1 → ℂ × ℝ) i).2 := by
  intro i; fin_cases i; exact zero_lt_one

private lemma foxWright_one_one_hb (β : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ j : Fin 1, 0 < ((![(β, ρ)] : Fin 1 → ℂ × ℝ) j).2 := by
  intro j; fin_cases j; exact hρ

private lemma foxWright_one_one_hΔ (β δ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    -1 < foxWrightIndex ![(δ, 1)] ![(β, ρ)] := by
  simp [foxWrightIndex_def, hρ]

/-- Reduction of the three-parameter Prabhakar function to `${}_1\Psi_1`:
for `0 < ρ` and `0 < δ.re`,
`prabhakar ρ β δ z = (Complex.Gamma δ)⁻¹ * foxWright ![(δ, 1)] ![(β, ρ)] z`. -/
theorem prabhakar_eq_div_foxWright {ρ : ℝ} (hρ : 0 < ρ) (β : ℂ) {δ : ℂ} (hδ : 0 < δ.re)
    (z : ℂ) :
    prabhakar ρ β δ z = (Complex.Gamma δ)⁻¹ * foxWright ![(δ, 1)] ![(β, ρ)] z := by
  have hs := (summable_norm_foxWrightTerm ![(δ, 1)] ![(β, ρ)]
    (foxWright_one_one_ha δ) (foxWright_one_one_hb β hρ)
    (foxWright_one_one_hΔ β δ hρ) z).of_norm
  rw [prabhakar_def, foxWright_def, ← hs.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [foxWrightCoeff_def]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, ofReal_one, one_mul]
  rw [← Complex.Gamma_add_nat_div_Gamma_eq δ (complex_ne_neg_nat_of_re_pos_wright hδ)]
  rw [add_comm β ((ρ : ℂ) * (n : ℂ))]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Reduction of the upper incomplete Prabhakar series to `${}_1\overline{\Psi}_1`:
for `0 < ρ` and all `β, δ, z : ℂ` and `x : ℝ`,
`∑' n, upperIncompletePochhammer δ x n / (n! * Γ(ρ * n + β)) * z^n` equals
`(Complex.Gamma δ)⁻¹ * foxWrightUpper ![(δ, 1)] ![(β, ρ)] ![some x] ![none] z`. -/
theorem tsum_upperIncompletePochhammer_eq_inv_Gamma_mul_foxWrightUpper {ρ : ℝ} (hρ : 0 < ρ)
    (β δ : ℂ) (x : ℝ) (z : ℂ) :
    ∑' n : ℕ, upperIncompletePochhammer δ x n / ((n.factorial : ℂ) *
        Complex.Gamma ((ρ : ℂ) * n + β)) * z ^ n =
      (Complex.Gamma δ)⁻¹ * foxWrightUpper ![(δ, 1)] ![(β, ρ)] ![some x] ![none] z := by
  have hs := (summable_norm_foxWrightUpperTerm ![(δ, 1)] ![(β, ρ)]
    (foxWright_one_one_ha δ) (foxWright_one_one_hb β hρ)
    (foxWright_one_one_hΔ β δ hρ) ![some x] ![none] z).of_norm
  rw [foxWrightUpper_def, ← hs.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [foxWrightUpperCoeff_def, upperIncompletePochhammer_def]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, gammaOrUpper_some, gammaOrUpper_none,
    ofReal_one, one_mul]
  rw [add_comm β ((ρ : ℂ) * (n : ℂ))]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Reduction of the lower incomplete Prabhakar series to `${}_1\underline{\Psi}_1`:
for `0 < ρ` and all `β, δ, z : ℂ` and `x : ℝ`,
`∑' n, lowerIncompletePochhammer δ x n / (n! * Γ(ρ * n + β)) * z^n` equals
`(Complex.Gamma δ)⁻¹ * foxWrightLower ![(δ, 1)] ![(β, ρ)] ![some x] ![none] z`. -/
theorem tsum_lowerIncompletePochhammer_eq_inv_Gamma_mul_foxWrightLower {ρ : ℝ} (hρ : 0 < ρ)
    (β δ : ℂ) (x : ℝ) (z : ℂ) :
    ∑' n : ℕ, lowerIncompletePochhammer δ x n / ((n.factorial : ℂ) *
        Complex.Gamma ((ρ : ℂ) * n + β)) * z ^ n =
      (Complex.Gamma δ)⁻¹ * foxWrightLower ![(δ, 1)] ![(β, ρ)] ![some x] ![none] z := by
  have hnone : (![none] : Fin 1 → Option ℝ) = fun _ ↦ none := by
    ext i; fin_cases i; rfl
  have hs := (summable_norm_foxWrightLowerTerm ![(δ, 1)] ![(β, ρ)]
    (foxWright_one_one_ha δ) (foxWright_one_one_hb β hρ)
    (foxWright_one_one_hΔ β δ hρ) ![some x] z).of_norm
  rw [foxWrightLower_def, hnone, ← hs.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [foxWrightLowerCoeff_def, lowerIncompletePochhammer_def]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, gammaOrLower_some, gammaOrLower_none,
    ofReal_one, one_mul]
  rw [add_comm β ((ρ : ℂ) * (n : ℂ))]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Classical exponential witness: `${}_1\Psi_1[(1, 1); (1, 1) \mid z] = \exp(z)` for all
`z : ℂ`. -/
theorem foxWright_one_one_eq_exp (z : ℂ) :
    foxWright ![(1, 1)] ![(1, 1)] z = Complex.exp z := by
  have h := prabhakar_eq_div_foxWright (ρ := 1) zero_lt_one (1 : ℂ) (δ := 1) (by simp) z
  rw [Complex.Gamma_one, inv_one, one_mul] at h
  rw [← h, show ((1 : ℝ) : ℂ) = 1 from Complex.ofReal_one, prabhakar_one_gamma,
    mittagLeffler_one_one]

/-- Origin upper incomplete witness: `${}_1\overline{\Psi}_1[(1, 1; 1); (1, 1) \mid 0] = e^{-1}`. -/
theorem foxWrightUpper_one_one_zero :
    foxWrightUpper ![(1, 1)] ![(1, 1)] ![some 1] ![none] 0 = Complex.exp (-1) := by
  simp

/-- Origin lower incomplete witness:
`${}_1\underline{\Psi}_1[(1, 1; 1); (1, 1) \mid 0] = 1 - e^{-1}`. -/
theorem foxWrightLower_one_one_zero :
    foxWrightLower ![(1, 1)] ![(1, 1)] ![some 1] ![none] 0 = 1 - Complex.exp (-1) := by
  simp

/-- Convergence index witness at $\rho = 1/2$:
`foxWrightIndex ![(1, 1)] ![(1, 1 / 2)] = -1 / 2`. -/
theorem foxWrightIndex_half_witness :
    foxWrightIndex ![(1, 1)] ![(1, 1 / 2)] = -1 / 2 := by
  simp [foxWrightIndex_def]
  norm_num

/-- Entireness witness at $\rho = 1/2$ ($\Delta = -1/2 > -1$):
`foxWrightUpper ![(1, 1)] ![(1, 1 / 2)] ![some 1] ![none]` is entire on $\mathbb{C}$. -/
theorem differentiable_foxWrightUpper_half_witness :
    Differentiable ℂ (foxWrightUpper ![(1, 1)] ![(1, 1 / 2)] ![some 1] ![none]) := by
  refine differentiable_foxWrightUpper ![(1, 1)] ![(1, 1 / 2)] ?_ ?_ ?_ ![some 1] ![none]
  · intro i; fin_cases i; norm_num
  · intro j; fin_cases j; norm_num
  · rw [foxWrightIndex_half_witness]; norm_num

/-- Origin value witness at $\rho = 1/2$:
`${}_1\overline{\Psi}_1[(1, 1; 1); (1, 1/2) \mid 0] = e^{-1}`. -/
theorem foxWrightUpper_half_witness_zero :
    foxWrightUpper ![(1, 1)] ![(1, 1 / 2)] ![some 1] ![none] 0 = Complex.exp (-1) := by
  simp

end Complex

end
