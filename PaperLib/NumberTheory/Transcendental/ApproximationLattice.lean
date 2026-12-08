module

public import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Linear Forms in Logarithms, Smart's Approximation Lattice, and LLL Reduction

This module develops analytic and lattice-reduction infrastructure for effective transcendence and
Diophantine approximation:
1. Bidirectional inequalities between multiplicative proximity $|e^x - 1|$ and $|x|$.
2. Real linear forms in logarithms `Real.linearFormInLog` and effective Baker lower-bound
   transference `Real.SatisfiesBakerBound` (monotonicity, nonvanishing, exponential and
   multiplicative-proximity height upper bounds, and basic examples).
3. Smart's scaled inhomogeneous approximation lattice (`Real.approxLatticeGen`,
   `Real.approxTargetVec`, `Real.smartS`, `Real.smartT`) on `EuclideanSpace ℝ (Fin (n + 1))` and
   the five Baker–Smart exponent reduction theorems (general error, nearest-integer, floor,
   logarithmic linear form, and multiplicative proximity).
4. Canonical Gram–Schmidt decomposition and LLL-reduced basis predicates on real inner product
   spaces (`InnerProductSpace.IsGramSchmidtDecomposition`, `InnerProductSpace.IsLLLReducedWith`,
   `InnerProductSpace.IsLLLReducedBasisWith`, `InnerProductSpace.IsLLLReducedBasis`), bridging
   directly to Mathlib's `InnerProductSpace.gramSchmidt` and CslibFrontier's
   `InnerProductSpace.gramSchmidtCoeff`.

## Main declarations

- `Real.abs_exp_sub_one_le_exp_abs_sub_one`, `Real.abs_exp_sub_one_le_two_mul_abs`,
  `Real.abs_lt_div_one_sub_of_abs_exp_sub_one_lt`,
  `Real.abs_lt_three_halves_mul_of_abs_exp_sub_one_lt`,
  `Real.abs_lt_two_mul_of_abs_exp_sub_one_lt`: exponential-to-linear-form reduction bounds.
- `Real.linearFormInLog`, `Real.exp_linearFormInLog`, `Real.exp_linearFormInLog_cons_one`,
  `Real.linearFormInLog_eq_zero_iff`,
  `Real.abs_prod_zpow_sub_one_le_two_mul_abs_linearFormInLog`,
  `Real.abs_linearFormInLog_lt_three_halves_mul_of_abs_prod_zpow_sub_one_lt`,
  `Real.abs_linearFormInLog_lt_two_mul_of_abs_prod_zpow_sub_one_lt`: real linear forms in
  logarithms and multiplicative-proximity bridges.
- `Real.SatisfiesBakerBound`, `Real.SatisfiesBakerBound.le_div_of_abs_le_exp`,
  `Real.SatisfiesBakerBound.le_div_of_abs_prod_zpow_sub_one_lt`,
  `Real.satisfiesBakerBound_log_two`, `Real.not_satisfiesBakerBound_zero`: Baker effective
  lower-bound predicate, height transference, and basic examples.
- `Real.approxLatticeGen`, `Real.approxTargetVec`, `Real.smartS`, `Real.smartT`,
  `Real.norm_sum_smul_approxLatticeGen_sub_sq`, `Real.norm_sq_sub_smartS_le_sq`,
  `Real.norm_sum_smul_approxLatticeGen_sub_ne_zero_iff`,
  `Real.le_div_log_sub_log_of_approxLattice`, `Real.le_div_log_sub_log_smartT_of_approxLattice`,
  `Real.le_div_log_sub_log_two_mul_smartT_of_floor`,
  `Real.le_div_log_sub_log_smartT_of_linearFormInLog`,
  `Real.le_div_log_sub_log_smartT_of_abs_mul_prod_zpow_sub_one_lt`: Smart's approximation lattice
  and Baker–Smart exponent reduction theorems.
- `InnerProductSpace.gramSchmidtCoeff_def`, `InnerProductSpace.IsGramSchmidtDecomposition`,
  `InnerProductSpace.isGramSchmidtDecomposition_gramSchmidt`,
  `InnerProductSpace.IsLLLReducedWith`, `InnerProductSpace.IsLLLReducedBasisWith`,
  `InnerProductSpace.IsLLLReducedBasis`, `InnerProductSpace.isLLLReducedBasis_of_orthogonal`:
  Gram–Schmidt decomposition and LLL reduction predicates.
-/

public section

namespace Real

/-! ### Exponential-to-Linear-Form Reduction -/

section ExpToLinearForm

private lemma one_add_add_half_sq_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.mul_one, Nat.cast_one] at h
  norm_num at h
  linarith

private lemma abs_lt_of_nonneg_of_abs_exp_sub_one_lt {x ε : ℝ} (hx : 0 ≤ x)
    (h : |Real.exp x - 1| < ε) : |x| < ε := by
  rw [abs_of_nonneg hx]
  have h1 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have h2 : Real.exp x - 1 < ε := (abs_lt.mp h).2
  linarith

/-- For every $x \in \mathbb{R}$, $|e^x - 1| \le e^{|x|} - 1$. -/
theorem abs_exp_sub_one_le_exp_abs_sub_one (x : ℝ) :
    |Real.exp x - 1| ≤ Real.exp |x| - 1 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
  · have hle : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx.le
    rw [abs_of_neg hx, abs_of_nonpos (sub_nonpos.mpr hle)]
    have hprod : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith [Real.exp_pos x]

/-- For every $x \in \mathbb{R}$ with $|x| \le 1 / 2$, $|e^x - 1| \le 2 |x|$. -/
theorem abs_exp_sub_one_le_two_mul_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have h1 : 1 - |x| ≤ Real.exp (-|x|) := by linarith [Real.add_one_le_exp (-|x|)]
  have hprod : (1 - |x|) * Real.exp |x| ≤ 1 := by
    calc (1 - |x|) * Real.exp |x|
      _ ≤ Real.exp (-|x|) * Real.exp |x| :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos |x|).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_le : Real.exp |x| ≤ 2 := by nlinarith [Real.exp_pos |x|]
  have hupper : Real.exp |x| - 1 ≤ 2 * |x| := by nlinarith [abs_nonneg x]
  exact (abs_exp_sub_one_le_exp_abs_sub_one x).trans hupper

/-- For $x, \varepsilon \in \mathbb{R}$ with $\varepsilon < 1$ and $|e^x - 1| < \varepsilon$,
one has $|x| < \varepsilon / (1 - \varepsilon)$. -/
theorem abs_lt_div_one_sub_of_abs_exp_sub_one_lt {x ε : ℝ} (hε : ε < 1)
    (h : |Real.exp x - 1| < ε) : |x| < ε / (1 - ε) := by
  have hε_pos : 0 < ε := lt_of_le_of_lt (abs_nonneg _) h
  have h1_ε : 0 < 1 - ε := sub_pos.mpr hε
  rcases le_or_gt 0 x with hx | hx
  · exact lt_of_lt_of_le (abs_lt_of_nonneg_of_abs_exp_sub_one_lt hx h)
      ((le_div_iff₀ h1_ε).mpr (by nlinarith))
  · rw [abs_of_neg hx]
    have hexp_gt : 1 - ε < Real.exp x := by linarith [(abs_lt.mp h).1]
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have h1 : -x ≤ Real.exp (-x) - 1 := by linarith [Real.add_one_le_exp (-x)]
    have h2 : Real.exp (-x) - 1 = (1 - Real.exp x) / Real.exp x := by
      rw [Real.exp_neg, inv_eq_one_div, div_sub_one hexp_pos.ne']
    have hnum : 1 - Real.exp x < ε := by linarith [(abs_lt.mp h).1]
    have h3 : (1 - Real.exp x) / Real.exp x < ε / (1 - ε) :=
      (div_lt_div_of_pos_right hnum hexp_pos).trans (div_lt_div_of_pos_left hε_pos h1_ε hexp_gt)
    linarith

/-- For $x, \varepsilon \in \mathbb{R}$ with $\varepsilon \le 1 / 2$ and $|e^x - 1| < \varepsilon$,
one has $|x| < \frac{3}{2} \varepsilon$. -/
theorem abs_lt_three_halves_mul_of_abs_exp_sub_one_lt {x ε : ℝ} (hε : ε ≤ 1 / 2)
    (h : |Real.exp x - 1| < ε) : |x| < 3 / 2 * ε := by
  have hε_pos : 0 < ε := lt_of_le_of_lt (abs_nonneg _) h
  rcases le_or_gt 0 x with hx | hx
  · have hlt := abs_lt_of_nonneg_of_abs_exp_sub_one_lt hx h
    linarith
  · rw [abs_of_neg hx]
    by_contra! hge
    have hexp_neg : 1 + (-x) + (-x) ^ 2 / 2 ≤ Real.exp (-x) :=
      one_add_add_half_sq_le_exp (by linarith)
    have hquad : 1 + 3 / 2 * ε + (3 / 2 * ε) ^ 2 / 2 ≤ 1 + (-x) + (-x) ^ 2 / 2 := by nlinarith
    have hexp_pos : 1 - ε < Real.exp x := by linarith [(abs_lt.mp h).1]
    have h1_ε : 0 < 1 - ε := by linarith
    have hprod : (1 - ε) * (1 + 3 / 2 * ε + (3 / 2 * ε) ^ 2 / 2) <
        Real.exp x * Real.exp (-x) := by
      calc (1 - ε) * (1 + 3 / 2 * ε + (3 / 2 * ε) ^ 2 / 2)
        _ ≤ (1 - ε) * Real.exp (-x) := by gcongr; exact hquad.trans hexp_neg
        _ < Real.exp x * Real.exp (-x) := by gcongr
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hprod
    nlinarith [sq_nonneg (1 / 2 - ε)]

/-- For $x, \varepsilon \in \mathbb{R}$ with $\varepsilon \le 1 / 2$ and $|e^x - 1| < \varepsilon$,
one has $|x| < 2 \varepsilon$. -/
theorem abs_lt_two_mul_of_abs_exp_sub_one_lt {x ε : ℝ} (hε : ε ≤ 1 / 2)
    (h : |Real.exp x - 1| < ε) : |x| < 2 * ε := by
  have hε_pos : 0 < ε := lt_of_le_of_lt (abs_nonneg _) h
  have hlt := abs_lt_three_halves_mul_of_abs_exp_sub_one_lt hε h
  linarith

end ExpToLinearForm

/-! ### Real Linear Forms in Logarithms and Baker Bound Transference -/

section LinearFormInLog

variable {ι : Type*} [Fintype ι]

/-- The real linear form in logarithms $\Lambda(\alpha, b) = \sum_{i \in \iota} b_i \log \alpha_i$
associated to real bases $\alpha : \iota \to \mathbb{R}$ and integer exponents
$b : \iota \to \mathbb{Z}$. -/
@[expose]
noncomputable def linearFormInLog (α : ι → ℝ) (b : ι → ℤ) : ℝ :=
  ∑ i, (b i : ℝ) * Real.log (α i)

/-- Definitional expansion of `Real.linearFormInLog`. -/
lemma linearFormInLog_def (α : ι → ℝ) (b : ι → ℤ) :
    linearFormInLog α b = ∑ i, (b i : ℝ) * Real.log (α i) := rfl

/-- Evaluating `Real.linearFormInLog` at the zero exponent vector gives $0$. -/
@[simp, grind =]
lemma linearFormInLog_zero (α : ι → ℝ) : linearFormInLog α (0 : ι → ℤ) = 0 := by
  simp [linearFormInLog]

/-- Negating the exponent vector negates `Real.linearFormInLog`. -/
@[simp, grind =]
lemma linearFormInLog_neg (α : ι → ℝ) (b : ι → ℤ) :
    linearFormInLog α (-b) = -linearFormInLog α b := by
  simp [linearFormInLog, Finset.sum_neg_distrib]

/-- `Real.linearFormInLog` is additive in the integer exponent vector. -/
@[simp]
lemma linearFormInLog_add (α : ι → ℝ) (b₁ b₂ : ι → ℤ) :
    linearFormInLog α (b₁ + b₂) = linearFormInLog α b₁ + linearFormInLog α b₂ := by
  simp [linearFormInLog, add_mul, Finset.sum_add_distrib]

/-- For positive real bases $\alpha_i > 0$, exponentiating `Real.linearFormInLog` yields the
multiplicative power product $\prod_{i \in \iota} \alpha_i^{b_i}$. -/
theorem exp_linearFormInLog {α : ι → ℝ} (hα : ∀ i, 0 < α i) (b : ι → ℤ) :
    Real.exp (linearFormInLog α b) = ∏ i, α i ^ b i := by
  rw [linearFormInLog, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Real.exp_mul, Real.exp_log (hα i), Real.rpow_intCast]

/-- For positive real bases $\alpha_i > 0$, `Real.linearFormInLog` vanishes if and only if
$\prod_{i \in \iota} \alpha_i^{b_i} = 1$. -/
theorem linearFormInLog_eq_zero_iff {α : ι → ℝ} (hα : ∀ i, 0 < α i) (b : ι → ℤ) :
    linearFormInLog α b = 0 ↔ ∏ i, α i ^ b i = 1 := by
  rw [← Real.exp_eq_one_iff, exp_linearFormInLog hα b]

/-- For positive real bases $\alpha_i > 0$, if $|\Lambda(\alpha, b)| \le 1 / 2$, then
$|\prod_{i \in \iota} \alpha_i^{b_i} - 1| \le 2 |\Lambda(\alpha, b)|$. -/
theorem abs_prod_zpow_sub_one_le_two_mul_abs_linearFormInLog {α : ι → ℝ} {b : ι → ℤ}
    (hα : ∀ i, 0 < α i) (hΛ : |linearFormInLog α b| ≤ 1 / 2) :
    |(∏ i, α i ^ b i) - 1| ≤ 2 * |linearFormInLog α b| := by
  rw [← exp_linearFormInLog hα b]; exact abs_exp_sub_one_le_two_mul_abs hΛ

/-- For positive real bases $\alpha_i > 0$ and $\varepsilon \le 1 / 2$, if
$|\prod_{i \in \iota} \alpha_i^{b_i} - 1| < \varepsilon$, then
$|\Lambda(\alpha, b)| < \frac{3}{2} \varepsilon$. -/
theorem abs_linearFormInLog_lt_three_halves_mul_of_abs_prod_zpow_sub_one_lt
    {α : ι → ℝ} {b : ι → ℤ} {ε : ℝ} (hα : ∀ i, 0 < α i) (hε : ε ≤ 1 / 2)
    (h : |(∏ i, α i ^ b i) - 1| < ε) : |linearFormInLog α b| < 3 / 2 * ε := by
  rw [← exp_linearFormInLog hα b] at h; exact abs_lt_three_halves_mul_of_abs_exp_sub_one_lt hε h

/-- For positive real bases $\alpha_i > 0$ and $\varepsilon \le 1 / 2$, if
$|\prod_{i \in \iota} \alpha_i^{b_i} - 1| < \varepsilon$, then
$|\Lambda(\alpha, b)| < 2 \varepsilon$. -/
theorem abs_linearFormInLog_lt_two_mul_of_abs_prod_zpow_sub_one_lt
    {α : ι → ℝ} {b : ι → ℤ} {ε : ℝ} (hα : ∀ i, 0 < α i) (hε : ε ≤ 1 / 2)
    (h : |(∏ i, α i ^ b i) - 1| < ε) : |linearFormInLog α b| < 2 * ε := by
  rw [← exp_linearFormInLog hα b] at h; exact abs_lt_two_mul_of_abs_exp_sub_one_lt hε h

end LinearFormInLog

section LinearFormInLogCons

variable {n : ℕ}

/-- Prepending a base $\alpha_0$ and exponent $b_0$ splits off the leading term
$b_0 \log \alpha_0$ from `Real.linearFormInLog`. -/
@[simp]
lemma linearFormInLog_cons (α₀ : ℝ) (α : Fin n → ℝ) (b₀ : ℤ) (b : Fin n → ℤ) :
    linearFormInLog (Fin.cons α₀ α) (Fin.cons b₀ b) =
      (b₀ : ℝ) * Real.log α₀ + linearFormInLog α b := by
  simp [linearFormInLog, Fin.sum_univ_succ]

/-- Explicit inhomogeneous sum expansion of `Real.linearFormInLog` with unit leading coefficient
$b_0 = 1$. -/
lemma linearFormInLog_cons_one (α₀ : ℝ) (α : Fin n → ℝ) (b : Fin n → ℤ) :
    linearFormInLog (Fin.cons α₀ α) (Fin.cons 1 b) =
      Real.log α₀ + ∑ i : Fin n, (b i : ℝ) * Real.log (α i) := by
  rw [linearFormInLog_cons, linearFormInLog_def]; simp

/-- For positive real bases $\alpha_0 > 0$ and $\alpha_i > 0$, exponentiating the inhomogeneous
logarithmic linear form `Real.linearFormInLog` with leading coefficient $1$ yields
$\alpha_0 \prod_{i=0}^{n-1} \alpha_i^{b_i}$. -/
theorem exp_linearFormInLog_cons_one {α₀ : ℝ} {α : Fin n → ℝ}
    (hα₀ : 0 < α₀) (hα : ∀ i, 0 < α i) (b : Fin n → ℤ) :
    Real.exp (linearFormInLog (Fin.cons α₀ α) (Fin.cons 1 b)) = α₀ * ∏ i, α i ^ b i := by
  rw [linearFormInLog_cons, Int.cast_one, one_mul, Real.exp_add, Real.exp_log hα₀,
    exp_linearFormInLog hα b]

end LinearFormInLogCons

section BakerBound

/-- A real number $\Lambda$ satisfies the effective Baker lower bound with height parameter $B$,
exponent constant $C$, and multiplicative constant $\kappa$ if
$\kappa \exp(-C \log B) \le |\Lambda|$. -/
@[expose]
def SatisfiesBakerBound (Λ B C κ : ℝ) : Prop :=
  κ * Real.exp (-C * Real.log B) ≤ |Λ|

/-- Definitional equality for `Real.SatisfiesBakerBound`. -/
lemma satisfiesBakerBound_def (Λ B C κ : ℝ) :
    SatisfiesBakerBound Λ B C κ = (κ * Real.exp (-C * Real.log B) ≤ |Λ|) := rfl

/-- Unfolding equivalence for `Real.SatisfiesBakerBound`. -/
lemma satisfiesBakerBound_iff (Λ B C κ : ℝ) :
    SatisfiesBakerBound Λ B C κ ↔ κ * Real.exp (-C * Real.log B) ≤ |Λ| := Iff.rfl

/-- Increasing $|\Lambda|$ preserves `Real.SatisfiesBakerBound`. -/
theorem SatisfiesBakerBound.mono_left {Λ₁ Λ₂ B C κ : ℝ} (hΛ : |Λ₁| ≤ |Λ₂|)
    (h : SatisfiesBakerBound Λ₁ B C κ) : SatisfiesBakerBound Λ₂ B C κ :=
  h.trans hΛ

/-- Increasing $B$ (for $0 < B_1 \le B_2$, $0 \le C$, $0 \le \kappa$) preserves
`Real.SatisfiesBakerBound`. -/
theorem SatisfiesBakerBound.mono_B {Λ B₁ B₂ C κ : ℝ} (hB₁ : 0 < B₁) (hB : B₁ ≤ B₂)
    (hC : 0 ≤ C) (hκ : 0 ≤ κ) (h : SatisfiesBakerBound Λ B₁ C κ) :
    SatisfiesBakerBound Λ B₂ C κ := by
  have hlog : Real.log B₁ ≤ Real.log B₂ := Real.log_le_log hB₁ hB
  have hexp : Real.exp (-C * Real.log B₂) ≤ Real.exp (-C * Real.log B₁) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact (mul_le_mul_of_nonneg_left hexp hκ).trans h

/-- Increasing $C$ (for $1 \le B$, $C_1 \le C_2$, $0 \le \kappa$) preserves
`Real.SatisfiesBakerBound`. -/
theorem SatisfiesBakerBound.mono_C {Λ B C₁ C₂ κ : ℝ} (hB : 1 ≤ B) (hC : C₁ ≤ C₂)
    (hκ : 0 ≤ κ) (h : SatisfiesBakerBound Λ B C₁ κ) : SatisfiesBakerBound Λ B C₂ κ := by
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  have hexp : Real.exp (-C₂ * Real.log B) ≤ Real.exp (-C₁ * Real.log B) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact (mul_le_mul_of_nonneg_left hexp hκ).trans h

/-- Decreasing $\kappa$ preserves `Real.SatisfiesBakerBound`. -/
theorem SatisfiesBakerBound.mono_kappa {Λ B C κ₁ κ₂ : ℝ} (hκ : κ₂ ≤ κ₁)
    (h : SatisfiesBakerBound Λ B C κ₁) : SatisfiesBakerBound Λ B C κ₂ :=
  (mul_le_mul_of_nonneg_right hκ (Real.exp_pos _).le).trans h

/-- If $\kappa > 0$ and `Real.SatisfiesBakerBound` holds, then $0 < |\Lambda|$. -/
theorem SatisfiesBakerBound.pos_abs {Λ B C κ : ℝ} (hκ : 0 < κ)
    (h : SatisfiesBakerBound Λ B C κ) : 0 < |Λ| :=
  lt_of_lt_of_le (mul_pos hκ (Real.exp_pos _)) h

/-- If $\kappa > 0$ and `Real.SatisfiesBakerBound` holds, then $\Lambda \ne 0$. -/
theorem SatisfiesBakerBound.ne_zero {Λ B C κ : ℝ} (hκ : 0 < κ)
    (h : SatisfiesBakerBound Λ B C κ) : Λ ≠ 0 :=
  _root_.abs_pos.mp (h.pos_abs hκ)

/-- Baker height transference from an exponential upper bound: if $\kappa > 0$, $\delta > 0$,
`Real.SatisfiesBakerBound` holds at $(\Lambda, B, C, \kappa)$, and
$|\Lambda| \le 2 \exp(-\delta H)$, then $H \le (C \log B + \log (2 / \kappa)) / \delta$. -/
theorem SatisfiesBakerBound.le_div_of_abs_le_exp {Λ B C κ δ H : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (h : SatisfiesBakerBound Λ B C κ)
    (h_upper : |Λ| ≤ 2 * Real.exp (-δ * H)) :
    H ≤ (C * Real.log B + Real.log (2 / κ)) / δ := by
  have hle : κ * Real.exp (-C * Real.log B) ≤ 2 * Real.exp (-δ * H) := h.trans h_upper
  have hlog : Real.log (κ * Real.exp (-C * Real.log B)) ≤ Real.log (2 * Real.exp (-δ * H)) :=
    Real.log_le_log (mul_pos hκ (Real.exp_pos _)) hle
  rw [Real.log_mul hκ.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at hlog
  rw [Real.log_div (by positivity) hκ.ne', le_div_iff₀ hδ]
  linarith

/-- Baker height transference from multiplicative proximity: if $\alpha_i > 0$, $\kappa > 0$,
$\delta > 0$, `Real.linearFormInLog` at $(\alpha, b)$ satisfies `Real.SatisfiesBakerBound` with
parameters $(B, C, \kappa)$, $\exp(-\delta H) \le 1 / 2$, and
$|\prod_i \alpha_i^{b_i} - 1| < \exp(-\delta H)$, then
$H \le (C \log B + \log (2 / \kappa)) / \delta$. -/
theorem SatisfiesBakerBound.le_div_of_abs_prod_zpow_sub_one_lt {ι : Type*} [Fintype ι]
    {α : ι → ℝ} {b : ι → ℤ} {B C κ δ H : ℝ}
    (hα : ∀ i, 0 < α i) (hκ : 0 < κ) (hδ : 0 < δ)
    (h : SatisfiesBakerBound (linearFormInLog α b) B C κ)
    (hexp : Real.exp (-δ * H) ≤ 1 / 2)
    (hprod : |(∏ i, α i ^ b i) - 1| < Real.exp (-δ * H)) :
    H ≤ (C * Real.log B + Real.log (2 / κ)) / δ :=
  h.le_div_of_abs_le_exp hκ hδ
    (abs_linearFormInLog_lt_two_mul_of_abs_prod_zpow_sub_one_lt hα hexp hprod).le

/-- $\log 2$ satisfies `Real.SatisfiesBakerBound` with parameters $(B, C, \kappa) = (2, 1, 1)$. -/
theorem satisfiesBakerBound_log_two : SatisfiesBakerBound (Real.log 2) 2 1 1 := by
  rw [satisfiesBakerBound_iff, one_mul, neg_one_mul, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_log (by norm_num) h1
    rw [Real.log_exp, one_div, Real.log_inv] at h
    linarith
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- For $\kappa > 0$, $\Lambda = 0$ does not satisfy `Real.SatisfiesBakerBound`. -/
theorem not_satisfiesBakerBound_zero {B C κ : ℝ} (hκ : 0 < κ) :
    ¬ SatisfiesBakerBound 0 B C κ :=
  fun h ↦ h.ne_zero hκ rfl

end BakerBound

/-! ### Smart's Approximation Lattice and Baker–Smart Exponent Reduction -/

section SmartApproximationLattice

/-- Smart's squared coordinate bound $S(n, X) = n X^2$ for $n$ exponents bounded in absolute
value by $X \in \mathbb{R}$. -/
@[expose]
noncomputable def smartS (n : ℕ) (X : ℝ) : ℝ :=
  (n : ℝ) * X ^ 2

/-- Definitional expansion of `Real.smartS`. -/
lemma smartS_def (n : ℕ) (X : ℝ) : smartS n X = (n : ℝ) * X ^ 2 := rfl

/-- At dimension $n = 0$, `Real.smartS` vanishes. -/
@[simp]
lemma smartS_zero_left (X : ℝ) : smartS 0 X = 0 := by simp [smartS]

/-- At bound $X = 0$, `Real.smartS` vanishes. -/
@[simp]
lemma smartS_zero_right (n : ℕ) : smartS n 0 = 0 := by simp [smartS]

/-- Smart's half-sum rounding bound $T(n, X) = (1 + n X) / 2$ for $n$ exponents bounded in
absolute value by $X \in \mathbb{R}$. -/
@[expose]
noncomputable def smartT (n : ℕ) (X : ℝ) : ℝ :=
  (1 + (n : ℝ) * X) / 2

/-- Definitional expansion of `Real.smartT`. -/
lemma smartT_def (n : ℕ) (X : ℝ) : smartT n X = (1 + (n : ℝ) * X) / 2 := rfl

/-- At dimension $n = 0$, `Real.smartT` equals $1 / 2$. -/
@[simp]
lemma smartT_zero_left (X : ℝ) : smartT 0 X = 1 / 2 := by simp [smartT]

/-- At bound $X = 0$, `Real.smartT` equals $1 / 2$. -/
@[simp]
lemma smartT_zero_right (n : ℕ) : smartT n 0 = 1 / 2 := by simp [smartT]

variable {n : ℕ}

/-- The $i$-th generator vector $a_i \in \mathbb{R}^{n+1}$ of Smart's scaled approximation
lattice for scaling factor $C \in \mathbb{R}$ and real tuple $\alpha : \mathrm{Fin}\,n \to
\mathbb{R}$, with coordinate $\delta_{j,i}$ at `Fin.castSucc j` and $C \alpha_i$ at
`Fin.last n`. -/
@[expose]
noncomputable def approxLatticeGen (C : ℝ) (α : Fin n → ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun j : Fin n ↦ if j = i then (1 : ℝ) else 0) (C * α i))

/-- Definitional expansion of `Real.approxLatticeGen`. -/
lemma approxLatticeGen_def (C : ℝ) (α : Fin n → ℝ) (i : Fin n) :
    approxLatticeGen C α i =
      WithLp.toLp 2 (Fin.snoc (fun j : Fin n ↦ if j = i then (1 : ℝ) else 0) (C * α i)) := rfl

/-- The `Fin.castSucc j` coordinate of `Real.approxLatticeGen C α i` is $1$ if $j = i$ and $0$
otherwise. -/
@[simp, grind =]
lemma approxLatticeGen_ofLp_castSucc (C : ℝ) (α : Fin n → ℝ) (i j : Fin n) :
    (approxLatticeGen C α i).ofLp (Fin.castSucc j) = if j = i then (1 : ℝ) else 0 := by
  simp [approxLatticeGen]

/-- The last coordinate `Fin.last n` of `Real.approxLatticeGen C α i` equals $C \alpha_i$. -/
@[simp, grind =]
lemma approxLatticeGen_ofLp_last (C : ℝ) (α : Fin n → ℝ) (i : Fin n) :
    (approxLatticeGen C α i).ofLp (Fin.last n) = C * α i := by
  simp [approxLatticeGen]

/-- The inhomogeneous target vector $y = (0, \dots, 0, -C \beta) \in \mathbb{R}^{n+1}$ for
Smart's scaled approximation lattice with scaling factor $C \in \mathbb{R}$ and constant term
$\beta \in \mathbb{R}$. -/
@[expose]
noncomputable def approxTargetVec (C : ℝ) (β : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (0 : Fin n → ℝ) (-(C * β)))

/-- Definitional expansion of `Real.approxTargetVec`. -/
lemma approxTargetVec_def (C : ℝ) (β : ℝ) :
    (approxTargetVec C β : EuclideanSpace ℝ (Fin (n + 1))) =
      WithLp.toLp 2 (Fin.snoc (0 : Fin n → ℝ) (-(C * β))) := rfl

/-- Every leading coordinate `Fin.castSucc j` of `Real.approxTargetVec C β` is $0$. -/
@[simp, grind =]
lemma approxTargetVec_ofLp_castSucc (C : ℝ) (β : ℝ) (j : Fin n) :
    (approxTargetVec C β : EuclideanSpace ℝ (Fin (n + 1))).ofLp (Fin.castSucc j) = 0 := by
  simp [approxTargetVec]

/-- The last coordinate `Fin.last n` of `Real.approxTargetVec C β` equals $-C \beta$. -/
@[simp, grind =]
lemma approxTargetVec_ofLp_last (C : ℝ) (β : ℝ) :
    (approxTargetVec C β : EuclideanSpace ℝ (Fin (n + 1))).ofLp (Fin.last n) = -(C * β) := by
  simp [approxTargetVec]

/-- Every integer linear combination $\sum_{i=0}^{n-1} x_i a_i$ lies in the $\mathbb{Z}$-span of
the generators `Real.approxLatticeGen`. -/
lemma sum_smul_approxLatticeGen_mem_span (C : ℝ) (α : Fin n → ℝ) (x : Fin n → ℤ) :
    (∑ i : Fin n, x i • approxLatticeGen C α i) ∈
      Submodule.span ℤ (Set.range (approxLatticeGen C α)) :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- For $j \in \mathrm{Fin}\,n$, the `Fin.castSucc j` coordinate of
$\sum_i x_i a_i - y$ equals $x_j$. -/
lemma sum_smul_approxLatticeGen_sub_ofLp_castSucc (C : ℝ) (α : Fin n → ℝ) (β : ℝ)
    (x : Fin n → ℤ) (j : Fin n) :
    ((∑ i : Fin n, x i • approxLatticeGen C α i) -
      approxTargetVec C β).ofLp (Fin.castSucc j) = (x j : ℝ) := by
  simp [WithLp.ofLp_sum, Finset.sum_apply]

/-- The last coordinate `Fin.last n` of $\sum_i x_i a_i - y$ equals
$C (\beta + \sum_i x_i \alpha_i)$. -/
lemma sum_smul_approxLatticeGen_sub_ofLp_last (C : ℝ) (α : Fin n → ℝ) (β : ℝ)
    (x : Fin n → ℤ) :
    ((∑ i : Fin n, x i • approxLatticeGen C α i) - approxTargetVec C β).ofLp (Fin.last n) =
      C * (β + ∑ i : Fin n, (x i : ℝ) * α i) := by
  simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, approxLatticeGen_ofLp_last, approxTargetVec_ofLp_last, sub_neg_eq_add]
  simp only [zsmul_eq_mul]
  rw [mul_add, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact squared Euclidean distance from a lattice combination $\sum_{i=0}^{n-1} x_i a_i$ to the
target vector $y = (0, \dots, 0, -C \beta)$:
$\|\sum_i x_i a_i - y\|^2 = \sum_i x_i^2 + (C (\beta + \sum_i x_i \alpha_i))^2$. -/
theorem norm_sum_smul_approxLatticeGen_sub_sq (C : ℝ) (α : Fin n → ℝ) (β : ℝ)
    (x : Fin n → ℤ) :
    ‖(∑ i : Fin n, x i • approxLatticeGen C α i) - approxTargetVec C β‖ ^ 2 =
      (∑ i : Fin n, (x i : ℝ) ^ 2) + (C * (β + ∑ i : Fin n, (x i : ℝ) * α i)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_smul_approxLatticeGen_sub_ofLp_castSucc, Real.norm_eq_abs, sq_abs]
  · rw [sum_smul_approxLatticeGen_sub_ofLp_last, Real.norm_eq_abs, sq_abs]

/-- If $|x_i| \le X$ for all $i \in \mathrm{Fin}\,n$, then subtracting `Real.smartS` from the
squared lattice distance bounds $(C (\beta + \sum_i x_i \alpha_i))^2$ from below. -/
theorem norm_sq_sub_smartS_le_sq (C : ℝ) (α : Fin n → ℝ) (β : ℝ) {X : ℝ}
    {x : Fin n → ℤ} (hx : ∀ i : Fin n, |(x i : ℝ)| ≤ X) :
    ‖(∑ i : Fin n, x i • approxLatticeGen C α i) - approxTargetVec C β‖ ^ 2 -
        smartS n X ≤
      (C * (β + ∑ i : Fin n, (x i : ℝ) * α i)) ^ 2 := by
  rw [norm_sum_smul_approxLatticeGen_sub_sq, smartS_def]
  have hsum : ∑ i : Fin n, (x i : ℝ) ^ 2 ≤ (n : ℝ) * X ^ 2 := by
    calc ∑ i : Fin n, (x i : ℝ) ^ 2
      _ ≤ ∑ _i : Fin n, X ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq_abs (x i : ℝ)]
        exact sq_le_sq' (by linarith [abs_nonneg (x i : ℝ), hx i]) (hx i)
      _ = (n : ℝ) * X ^ 2 := by simp
  linarith

/-- Non-degeneracy criterion for Smart's approximation lattice:
$\|\sum_{i=0}^{n-1} x_i a_i - y\| \ne 0$ if and only if $x \ne 0$ or $C \beta \ne 0$. -/
theorem norm_sum_smul_approxLatticeGen_sub_ne_zero_iff (C : ℝ) (α : Fin n → ℝ) (β : ℝ)
    (x : Fin n → ℤ) :
    ‖(∑ i : Fin n, x i • approxLatticeGen C α i) - approxTargetVec C β‖ ≠ 0 ↔
      x ≠ 0 ∨ C * β ≠ 0 := by
  rw [norm_ne_zero_iff]
  constructor
  · intro hne
    by_contra! h
    rcases h with ⟨rfl, hCβ⟩
    apply hne
    ext k
    refine Fin.lastCases (by simp [hCβ]) (fun j ↦ by simp) k
  · intro h h0
    by_cases hx : x = 0
    · subst hx
      have hCβ : C * β ≠ 0 := h.resolve_left (not_not.mpr rfl)
      have hcoord :
          ((∑ i : Fin n, (0 : Fin n → ℤ) i • approxLatticeGen C α i) -
            approxTargetVec C β).ofLp (Fin.last n) = 0 := by rw [h0]; rfl
      simp only [sum_smul_approxLatticeGen_sub_ofLp_last, Pi.zero_apply, Int.cast_zero,
        zero_mul, Finset.sum_const_zero, add_zero] at hcoord
      exact hCβ hcoord
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, x j ≠ 0 := by by_contra! hall; exact hx (funext hall)
      have hcoord :
          ((∑ i : Fin n, x i • approxLatticeGen C α i) - approxTargetVec C β).ofLp
            (Fin.castSucc j) = 0 := by rw [h0]; rfl
      rw [sum_smul_approxLatticeGen_sub_ofLp_castSucc] at hcoord
      exact hj (Int.cast_eq_zero.mp hcoord)

private lemma sum_abs_le_mul {X : ℝ} {x : Fin n → ℤ}
    (hx : ∀ i : Fin n, |(x i : ℝ)| ≤ X) :
    ∑ i : Fin n, |(x i : ℝ)| ≤ (n : ℝ) * X :=
  (Finset.sum_le_sum fun i _ ↦ hx i).trans_eq (by simp)

private lemma abs_add_sum_mul_sub_mul_le {m : Fin n → ℤ} {m₀ : ℤ} {η : Fin n → ℝ}
    {η₀ C δ : ℝ} (x : Fin n → ℤ) (h₀ : |C * η₀ - (m₀ : ℝ)| ≤ δ)
    (hη : ∀ i : Fin n, |C * η i - (m i : ℝ)| ≤ δ) :
    |((m₀ : ℝ) + ∑ i : Fin n, (x i : ℝ) * (m i : ℝ)) -
        C * (η₀ + ∑ i : Fin n, (x i : ℝ) * η i)| ≤
      δ * (1 + ∑ i : Fin n, |(x i : ℝ)|) := by
  have hrew : ((m₀ : ℝ) + ∑ i : Fin n, (x i : ℝ) * (m i : ℝ)) -
      C * (η₀ + ∑ i : Fin n, (x i : ℝ) * η i) =
      ((m₀ : ℝ) - C * η₀) + ∑ i : Fin n, (x i : ℝ) * ((m i : ℝ) - C * η i) := by
    rw [mul_add, Finset.mul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew]
  calc |((m₀ : ℝ) - C * η₀) + ∑ i : Fin n, (x i : ℝ) * ((m i : ℝ) - C * η i)|
    _ ≤ |(m₀ : ℝ) - C * η₀| + |∑ i : Fin n, (x i : ℝ) * ((m i : ℝ) - C * η i)| :=
      abs_add_le _ _
    _ ≤ δ + ∑ i : Fin n, |(x i : ℝ) * ((m i : ℝ) - C * η i)| := by
      gcongr
      · rw [abs_sub_comm]; exact h₀
      · exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ δ + ∑ i : Fin n, |(x i : ℝ)| * δ := by
      gcongr with i _
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left (hη i) (abs_nonneg _)
    _ = δ * (1 + ∑ i : Fin n, |(x i : ℝ)|) := by
      rw [← Finset.sum_mul, mul_add, mul_one, mul_comm (∑ i : Fin n, |(x i : ℝ)|) δ]

/-- Baker–Smart exponent reduction for a general approximation lattice: if $C, c_3, c_4 > 0$,
$c_2 \ge 0$, $|x_i| \le X$, $|\eta_0 + \sum_i x_i \eta_i| \le c_3 \exp(-c_4 H)$, the rounding
error $|C'(\beta + \sum_i x_i \alpha_i) - C(\eta_0 + \sum_i x_i \eta_i)|$ is at most $E$, every
lattice point $w \ne y$ satisfies $\|w - y\| \ge c_2$ with $E^2 + S(n, X) < c_2^2$, and
$x \ne 0 \lor C'\beta \ne 0$, then
$H \le \frac{1}{c_4}(\log(C c_3) - \log(\sqrt{c_2^2 - S(n, X)} - E))$. -/
theorem le_div_log_sub_log_of_approxLattice
    {C' : ℝ} {α : Fin n → ℝ} {β : ℝ}
    {η : Fin n → ℝ} {η₀ C c₂ c₃ c₄ H E X : ℝ} {x : Fin n → ℤ}
    (hC : 0 < C) (hc₂ : 0 ≤ c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hx : ∀ i : Fin n, |(x i : ℝ)| ≤ X)
    (hlin : |η₀ + ∑ i : Fin n, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H))
    (herr : |C' * (β + ∑ i : Fin n, (x i : ℝ) * α i) -
      C * (η₀ + ∑ i : Fin n, (x i : ℝ) * η i)| ≤ E)
    (hdist : ∀ w ∈ Submodule.span ℤ (Set.range (approxLatticeGen C' α)),
      w ≠ approxTargetVec C' β → c₂ ≤ ‖w - approxTargetVec C' β‖)
    (hE_lt : E ^ 2 + smartS n X < c₂ ^ 2)
    (hndeg : x ≠ 0 ∨ C' * β ≠ 0) :
    H ≤ (1 / c₄) *
      (Real.log (C * c₃) - Real.log (Real.sqrt (c₂ ^ 2 - smartS n X) - E)) := by
  let v := ∑ i : Fin n, x i • approxLatticeGen C' α i
  let A := C' * (β + ∑ i : Fin n, (x i : ℝ) * α i)
  let B := η₀ + ∑ i : Fin n, (x i : ℝ) * η i
  have hv_ne : v ≠ approxTargetVec C' β :=
    sub_ne_zero.mp (norm_ne_zero_iff.mp
      ((norm_sum_smul_approxLatticeGen_sub_ne_zero_iff C' α β x).mpr hndeg))
  have hc₂_le : c₂ ≤ ‖v - approxTargetVec C' β‖ :=
    hdist v (sum_smul_approxLatticeGen_mem_span C' α x) hv_ne
  have hsq_le : c₂ ^ 2 - smartS n X ≤ A ^ 2 := by
    have hc₂_sq : c₂ ^ 2 ≤ ‖v - approxTargetVec C' β‖ ^ 2 := by gcongr
    linarith [norm_sq_sub_smartS_le_sq C' α β hx]
  have hsqrt_abs : Real.sqrt (c₂ ^ 2 - smartS n X) ≤ |A| :=
    (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq_eq_abs A)
  have habs_le : |A| ≤ C * c₃ * Real.exp (-c₄ * H) + E := by
    calc |A| = |C * B + (A - C * B)| := by ring_nf
      _ ≤ |C * B| + |A - C * B| := abs_add_le _ _
      _ = C * |B| + |A - C * B| := by rw [abs_mul, abs_of_pos hC]
      _ ≤ C * (c₃ * Real.exp (-c₄ * H)) + E := by gcongr
      _ = C * c₃ * Real.exp (-c₄ * H) + E := by ring
  have hE : 0 ≤ E := (abs_nonneg _).trans herr
  have hE_lt_sqrt : E < Real.sqrt (c₂ ^ 2 - smartS n X) := by
    rw [← Real.sqrt_sq hE]; exact Real.sqrt_lt_sqrt (sq_nonneg E) (by linarith)
  have hpos : 0 < Real.sqrt (c₂ ^ 2 - smartS n X) - E := sub_pos.mpr hE_lt_sqrt
  have hlog_le : Real.log (Real.sqrt (c₂ ^ 2 - smartS n X) - E) ≤
      Real.log (C * c₃ * Real.exp (-c₄ * H)) :=
    Real.log_le_log hpos (by linarith)
  have hCc₃_pos : 0 < C * c₃ := mul_pos hC hc₃
  rw [Real.log_mul hCc₃_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog_le
  rw [one_div_mul_eq_div, le_div_iff₀ hc₄]
  linarith

/-- Baker–Smart exponent reduction with nearest-integer rounding error $\le 1 / 2$: under
$|C \eta_0 - m_0| \le 1 / 2$ and $|C \eta_i - m_i| \le 1 / 2$, the rounding discrepancy is bounded
by `Real.smartT`, giving
$H \le \frac{1}{c_4}(\log(C c_3) - \log(\sqrt{c_2^2 - S(n, X)} - T(n, X)))$. -/
theorem le_div_log_sub_log_smartT_of_approxLattice
    {m : Fin n → ℤ} {m₀ : ℤ} {η : Fin n → ℝ}
    {η₀ C c₂ c₃ c₄ H X : ℝ} {x : Fin n → ℤ}
    (hC : 0 < C) (hc₂ : 0 ≤ c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hx : ∀ i : Fin n, |(x i : ℝ)| ≤ X)
    (hlin : |η₀ + ∑ i : Fin n, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H))
    (hm₀ : |C * η₀ - (m₀ : ℝ)| ≤ 1 / 2)
    (hm : ∀ i : Fin n, |C * η i - (m i : ℝ)| ≤ 1 / 2)
    (hdist : ∀ w ∈ Submodule.span ℤ (Set.range (approxLatticeGen 1 (fun i ↦ (m i : ℝ)))),
      w ≠ approxTargetVec 1 (m₀ : ℝ) → c₂ ≤ ‖w - approxTargetVec 1 (m₀ : ℝ)‖)
    (hT_lt : smartT n X ^ 2 + smartS n X < c₂ ^ 2)
    (hndeg : x ≠ 0 ∨ m₀ ≠ 0) :
    H ≤ (1 / c₄) *
      (Real.log (C * c₃) - Real.log (Real.sqrt (c₂ ^ 2 - smartS n X) - smartT n X)) := by
  have hsum_X := sum_abs_le_mul hx
  have herr : |(1 : ℝ) * ((m₀ : ℝ) + ∑ i : Fin n, (x i : ℝ) * (m i : ℝ)) -
      C * (η₀ + ∑ i : Fin n, (x i : ℝ) * η i)| ≤ smartT n X := by
    rw [one_mul]
    calc |((m₀ : ℝ) + ∑ i : Fin n, (x i : ℝ) * (m i : ℝ)) -
          C * (η₀ + ∑ i : Fin n, (x i : ℝ) * η i)|
      _ ≤ (1 / 2) * (1 + ∑ i : Fin n, |(x i : ℝ)|) := abs_add_sum_mul_sub_mul_le x hm₀ hm
      _ ≤ (1 / 2) * (1 + (n : ℝ) * X) := by linarith
      _ = smartT n X := by rw [smartT_def]; ring
  exact le_div_log_sub_log_of_approxLattice hC hc₂ hc₃ hc₄ hx hlin herr hdist hT_lt
    (hndeg.imp id fun h ↦ by simp [h])

/-- Baker–Smart exponent reduction with floor rounding $m_0 = \lfloor C \eta_0 \rfloor$ and
$m_i = \lfloor C \eta_i \rfloor$, where the rounding discrepancy is bounded by $2 T(n, X)$, giving
$H \le \frac{1}{c_4}(\log(C c_3) - \log(\sqrt{c_2^2 - S(n, X)} - 2 T(n, X)))$. -/
theorem le_div_log_sub_log_two_mul_smartT_of_floor
    {η : Fin n → ℝ} {η₀ C c₂ c₃ c₄ H X : ℝ} {x : Fin n → ℤ}
    (hC : 0 < C) (hc₂ : 0 ≤ c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hx : ∀ i : Fin n, |(x i : ℝ)| ≤ X)
    (hlin : |η₀ + ∑ i : Fin n, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H))
    (hdist : ∀ w ∈ Submodule.span ℤ
        (Set.range (approxLatticeGen 1 (fun i ↦ (⌊C * η i⌋ : ℝ)))),
      w ≠ approxTargetVec 1 (⌊C * η₀⌋ : ℝ) →
        c₂ ≤ ‖w - approxTargetVec 1 (⌊C * η₀⌋ : ℝ)‖)
    (hT_lt : (2 * smartT n X) ^ 2 + smartS n X < c₂ ^ 2)
    (hndeg : x ≠ 0 ∨ ⌊C * η₀⌋ ≠ 0) :
    H ≤ (1 / c₄) *
      (Real.log (C * c₃) - Real.log (Real.sqrt (c₂ ^ 2 - smartS n X) - 2 * smartT n X)) := by
  have hfloor : ∀ z : ℝ, |z - (⌊z⌋ : ℝ)| ≤ 1 := fun z ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le z))]; linarith [Int.lt_floor_add_one z]
  have hsum_X := sum_abs_le_mul hx
  have herr : |(1 : ℝ) *
        ((⌊C * η₀⌋ : ℝ) + ∑ i : Fin n, (x i : ℝ) * (⌊C * η i⌋ : ℝ)) -
      C * (η₀ + ∑ i : Fin n, (x i : ℝ) * η i)| ≤ 2 * smartT n X := by
    rw [one_mul]
    calc |((⌊C * η₀⌋ : ℝ) + ∑ i : Fin n, (x i : ℝ) * (⌊C * η i⌋ : ℝ)) -
          C * (η₀ + ∑ i : Fin n, (x i : ℝ) * η i)|
      _ ≤ 1 * (1 + ∑ i : Fin n, |(x i : ℝ)|) :=
        abs_add_sum_mul_sub_mul_le x (hfloor (C * η₀)) (fun i ↦ hfloor (C * η i))
      _ ≤ 1 + (n : ℝ) * X := by linarith
      _ = 2 * smartT n X := by rw [smartT_def]; ring
  exact le_div_log_sub_log_of_approxLattice hC hc₂ hc₃ hc₄ hx hlin herr hdist hT_lt
    (hndeg.imp id fun h ↦ by simp [h])

/-- Smart's nearest-integer approximation-lattice reduction specialized to an inhomogeneous linear
form in logarithms `Real.linearFormInLog` at $(\alpha_0, \alpha)$ and $(1, x)$. -/
theorem le_div_log_sub_log_smartT_of_linearFormInLog
    {α : Fin n → ℝ} {α₀ C c₂ c₃ c₄ H X : ℝ} {x : Fin n → ℤ}
    (hC : 0 < C) (hc₂ : 0 ≤ c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hx : ∀ i : Fin n, |(x i : ℝ)| ≤ X)
    (hlin : |linearFormInLog (Fin.cons α₀ α) (Fin.cons 1 x)| ≤ c₃ * Real.exp (-c₄ * H))
    (hdist : ∀ w ∈ Submodule.span ℤ
        (Set.range (approxLatticeGen 1 (fun i ↦ (round (C * Real.log (α i)) : ℝ)))),
      w ≠ approxTargetVec 1 (round (C * Real.log α₀) : ℝ) →
        c₂ ≤ ‖w - approxTargetVec 1 (round (C * Real.log α₀) : ℝ)‖)
    (hT_lt : smartT n X ^ 2 + smartS n X < c₂ ^ 2)
    (hndeg : x ≠ 0 ∨ round (C * Real.log α₀) ≠ 0) :
    H ≤ (1 / c₄) *
      (Real.log (C * c₃) - Real.log (Real.sqrt (c₂ ^ 2 - smartS n X) - smartT n X)) := by
  rw [linearFormInLog_cons_one] at hlin
  exact le_div_log_sub_log_smartT_of_approxLattice hC hc₂ hc₃ hc₄ hx hlin
    (abs_sub_round _) (fun i ↦ abs_sub_round _) hdist hT_lt hndeg

/-- Smart's nearest-integer approximation-lattice reduction from multiplicative proximity: for
$\alpha_0 > 0$ and $\alpha_i > 0$, if $c_3 \exp(-c_4 H) \le 1 / 2$ and
$|\alpha_0 \prod_{i=0}^{n-1} \alpha_i^{x_i} - 1| < c_3 \exp(-c_4 H)$, then under the lattice
gap $c_2$ with $T(n, X)^2 + S(n, X) < c_2^2$ and non-degeneracy,
$H \le \frac{1}{c_4}(\log(C (2 c_3)) - \log(\sqrt{c_2^2 - S(n, X)} - T(n, X)))$. -/
theorem le_div_log_sub_log_smartT_of_abs_mul_prod_zpow_sub_one_lt
    {α : Fin n → ℝ} {α₀ C c₂ c₃ c₄ H X : ℝ} {x : Fin n → ℤ}
    (hα₀ : 0 < α₀) (hα : ∀ i, 0 < α i)
    (hC : 0 < C) (hc₂ : 0 ≤ c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hx : ∀ i : Fin n, |(x i : ℝ)| ≤ X)
    (hexp : c₃ * Real.exp (-c₄ * H) ≤ 1 / 2)
    (hprod : |α₀ * (∏ i, α i ^ x i) - 1| < c₃ * Real.exp (-c₄ * H))
    (hdist : ∀ w ∈ Submodule.span ℤ
        (Set.range (approxLatticeGen 1 (fun i ↦ (round (C * Real.log (α i)) : ℝ)))),
      w ≠ approxTargetVec 1 (round (C * Real.log α₀) : ℝ) →
        c₂ ≤ ‖w - approxTargetVec 1 (round (C * Real.log α₀) : ℝ)‖)
    (hT_lt : smartT n X ^ 2 + smartS n X < c₂ ^ 2)
    (hndeg : x ≠ 0 ∨ round (C * Real.log α₀) ≠ 0) :
    H ≤ (1 / c₄) *
      (Real.log (C * (2 * c₃)) - Real.log (Real.sqrt (c₂ ^ 2 - smartS n X) - smartT n X)) := by
  rw [← exp_linearFormInLog_cons_one hα₀ hα x] at hprod
  have hlin : |linearFormInLog (Fin.cons α₀ α) (Fin.cons 1 x)| ≤
      (2 * c₃) * Real.exp (-c₄ * H) := by
    have hlt := abs_lt_two_mul_of_abs_exp_sub_one_lt hexp hprod
    linarith
  exact le_div_log_sub_log_smartT_of_linearFormInLog hC hc₂ (by positivity) hc₄ hx hlin
    hdist hT_lt hndeg

end SmartApproximationLattice

end Real

/-! ### Gram–Schmidt Decomposition and LLL-Reduced Basis Predicates -/

namespace InnerProductSpace

section GramSchmidtAndLLL

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

/-- Definitional expansion of `InnerProductSpace.gramSchmidtCoeff` over `ℝ`. -/
lemma gramSchmidtCoeff_def (b : Fin k → V) (i j : Fin k) :
    gramSchmidtCoeff ℝ b i j =
      inner ℝ (gramSchmidt ℝ b j) (b i) / ‖gramSchmidt ℝ b j‖ ^ 2 := rfl

/-- A triple $(b, b^*, \mu)$ is a Gram–Schmidt decomposition if $b^*$ is pairwise orthogonal and
$b_i = b^*_i + \sum_{j < i} \mu_{i,j} b^*_j$ for every $i \in \mathrm{Fin}\,k$. -/
@[expose]
def IsGramSchmidtDecomposition (b bStar : Fin k → V) (μ : Fin k → Fin k → ℝ) : Prop :=
  Pairwise (fun i j ↦ inner ℝ (bStar i) (bStar j) = 0) ∧
    ∀ i : Fin k, b i = bStar i + ∑ j ∈ Finset.Iio i, μ i j • bStar j

/-- Definitional equality for `InnerProductSpace.IsGramSchmidtDecomposition`. -/
lemma isGramSchmidtDecomposition_def (b bStar : Fin k → V) (μ : Fin k → Fin k → ℝ) :
    IsGramSchmidtDecomposition b bStar μ =
      (Pairwise (fun i j ↦ inner ℝ (bStar i) (bStar j) = 0) ∧
        ∀ i : Fin k, b i = bStar i + ∑ j ∈ Finset.Iio i, μ i j • bStar j) := rfl

/-- Unfolding equivalence for `InnerProductSpace.IsGramSchmidtDecomposition`. -/
lemma isGramSchmidtDecomposition_iff {b bStar : Fin k → V} {μ : Fin k → Fin k → ℝ} :
    IsGramSchmidtDecomposition b bStar μ ↔
      Pairwise (fun i j ↦ inner ℝ (bStar i) (bStar j) = 0) ∧
        ∀ i : Fin k, b i = bStar i + ∑ j ∈ Finset.Iio i, μ i j • bStar j := Iff.rfl

/-- Bridge to Mathlib's `InnerProductSpace.gramSchmidt`: for any tuple $b : \mathrm{Fin}\,k \to V$,
$(b, \mathrm{gramSchmidt}\,\mathbb{R}\,b, \mathrm{gramSchmidtCoeff}\,\mathbb{R}\,b)$ forms a
Gram–Schmidt decomposition. -/
theorem isGramSchmidtDecomposition_gramSchmidt (b : Fin k → V) :
    IsGramSchmidtDecomposition b (gramSchmidt ℝ b) (gramSchmidtCoeff ℝ b) :=
  ⟨fun _ _ hne ↦ gramSchmidt_orthogonal ℝ b hne, fun i ↦ gramSchmidt_add_sum_coeff b i⟩

/-- A Gram–Schmidt pair $(b^*, \mu)$ is LLL-reduced with Lovász parameter $y \in \mathbb{R}$ if
$|\mu_{i,j}| \le 1 / 2$ for all $j < i$ and
$y \|b^*_i\|^2 \le \|b^*_{i+1} + \mu_{i+1,i} b^*_i\|^2$ for all $i + 1 < k$. -/
@[expose]
def IsLLLReducedWith (y : ℝ) (bStar : Fin k → V) (μ : Fin k → Fin k → ℝ) : Prop :=
  (∀ i j : Fin k, j < i → |μ i j| ≤ 1 / 2) ∧
    ∀ (i : Fin k) (hi : i.1 + 1 < k),
      y * ‖bStar i‖ ^ 2 ≤
        ‖bStar ⟨i.1 + 1, hi⟩ + μ ⟨i.1 + 1, hi⟩ i • bStar i‖ ^ 2

/-- Definitional equality for `InnerProductSpace.IsLLLReducedWith`. -/
lemma isLLLReducedWith_def (y : ℝ) (bStar : Fin k → V) (μ : Fin k → Fin k → ℝ) :
    IsLLLReducedWith y bStar μ =
      ((∀ i j : Fin k, j < i → |μ i j| ≤ 1 / 2) ∧
        ∀ (i : Fin k) (hi : i.1 + 1 < k),
          y * ‖bStar i‖ ^ 2 ≤
            ‖bStar ⟨i.1 + 1, hi⟩ + μ ⟨i.1 + 1, hi⟩ i • bStar i‖ ^ 2) := rfl

/-- Unfolding equivalence for `InnerProductSpace.IsLLLReducedWith`. -/
lemma isLLLReducedWith_iff {y : ℝ} {bStar : Fin k → V} {μ : Fin k → Fin k → ℝ} :
    IsLLLReducedWith y bStar μ ↔
      (∀ i j : Fin k, j < i → |μ i j| ≤ 1 / 2) ∧
        ∀ (i : Fin k) (hi : i.1 + 1 < k),
          y * ‖bStar i‖ ^ 2 ≤
            ‖bStar ⟨i.1 + 1, hi⟩ + μ ⟨i.1 + 1, hi⟩ i • bStar i‖ ^ 2 := Iff.rfl

/-- Antitonicity in the Lovász parameter: if $y_1 \le y_2$ and $(b^*, \mu)$ is LLL-reduced with
parameter $y_2$, then it is LLL-reduced with parameter $y_1$. -/
theorem IsLLLReducedWith.mono {y₁ y₂ : ℝ} {bStar : Fin k → V} {μ : Fin k → Fin k → ℝ}
    (hy : y₁ ≤ y₂) (h : IsLLLReducedWith y₂ bStar μ) : IsLLLReducedWith y₁ bStar μ :=
  ⟨h.1, fun i hi ↦ (mul_le_mul_of_nonneg_right hy (sq_nonneg _)).trans (h.2 i hi)⟩

/-- A tuple of vectors $b : \mathrm{Fin}\,k \to V$ is an LLL-reduced basis with Lovász parameter
$y \in \mathbb{R}$ if its Gram–Schmidt orthogonalization satisfies
`InnerProductSpace.IsLLLReducedWith`. -/
@[expose]
def IsLLLReducedBasisWith (y : ℝ) (b : Fin k → V) : Prop :=
  IsLLLReducedWith y (gramSchmidt ℝ b) (gramSchmidtCoeff ℝ b)

/-- Definitional equality for `InnerProductSpace.IsLLLReducedBasisWith`. -/
lemma isLLLReducedBasisWith_def (y : ℝ) (b : Fin k → V) :
    IsLLLReducedBasisWith y b =
      IsLLLReducedWith y (gramSchmidt ℝ b) (gramSchmidtCoeff ℝ b) := rfl

/-- Unfolding equivalence for `InnerProductSpace.IsLLLReducedBasisWith`. -/
lemma isLLLReducedBasisWith_iff {y : ℝ} {b : Fin k → V} :
    IsLLLReducedBasisWith y b ↔
      IsLLLReducedWith y (gramSchmidt ℝ b) (gramSchmidtCoeff ℝ b) := Iff.rfl

/-- Antitonicity of `InnerProductSpace.IsLLLReducedBasisWith` in the Lovász parameter $y$. -/
theorem IsLLLReducedBasisWith.mono {y₁ y₂ : ℝ} {b : Fin k → V}
    (hy : y₁ ≤ y₂) (h : IsLLLReducedBasisWith y₂ b) : IsLLLReducedBasisWith y₁ b :=
  IsLLLReducedWith.mono hy h

/-- Any pairwise orthogonal tuple $b : \mathrm{Fin}\,k \to V$ satisfying
$y \|b_i\|^2 \le \|b_{i+1}\|^2$ for all $i + 1 < k$ is LLL-reduced with parameter $y$. -/
theorem isLLLReducedBasisWith_of_orthogonal {y : ℝ} {b : Fin k → V}
    (horth : Pairwise (fun i j ↦ inner ℝ (b i) (b j) = 0))
    (hnorm : ∀ (i : Fin k) (hi : i.1 + 1 < k),
      y * ‖b i‖ ^ 2 ≤ ‖b ⟨i.1 + 1, hi⟩‖ ^ 2) :
    IsLLLReducedBasisWith y b := by
  have hgs : gramSchmidt ℝ b = b := gramSchmidt_of_orthogonal ℝ horth
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · rw [gramSchmidtCoeff_def, hgs, horth hij.ne, zero_div, abs_zero]
    norm_num
  · have hne : i ≠ ⟨i.1 + 1, hi⟩ := fun heq ↦ by simp [Fin.ext_iff] at heq
    rw [gramSchmidtCoeff_def, hgs, horth hne, zero_div, zero_smul, add_zero]
    exact hnorm i hi

/-- A tuple of vectors $b : \mathrm{Fin}\,k \to V$ is an LLL-reduced basis (with the standard
Lovász parameter $y = 3 / 4$). -/
@[expose]
def IsLLLReducedBasis (b : Fin k → V) : Prop :=
  IsLLLReducedBasisWith (3 / 4) b

/-- Definitional equality for `InnerProductSpace.IsLLLReducedBasis`. -/
lemma isLLLReducedBasis_def (b : Fin k → V) :
    IsLLLReducedBasis b = IsLLLReducedBasisWith (3 / 4) b := rfl

/-- Unfolding equivalence for `InnerProductSpace.IsLLLReducedBasis`. -/
lemma isLLLReducedBasis_iff {b : Fin k → V} :
    IsLLLReducedBasis b ↔ IsLLLReducedBasisWith (3 / 4) b := Iff.rfl

/-- Orthogonal basis criterion for `InnerProductSpace.IsLLLReducedBasis`: any pairwise orthogonal
tuple $b : \mathrm{Fin}\,k \to V$ with $\frac{3}{4} \|b_i\|^2 \le \|b_{i+1}\|^2$ is LLL-reduced. -/
theorem isLLLReducedBasis_of_orthogonal {b : Fin k → V}
    (horth : Pairwise (fun i j ↦ inner ℝ (b i) (b j) = 0))
    (hnorm : ∀ (i : Fin k) (hi : i.1 + 1 < k),
      (3 / 4 : ℝ) * ‖b i‖ ^ 2 ≤ ‖b ⟨i.1 + 1, hi⟩‖ ^ 2) :
    IsLLLReducedBasis b :=
  isLLLReducedBasisWith_of_orthogonal horth hnorm

/-- Every orthonormal family $b : \mathrm{Fin}\,k \to V$ is an LLL-reduced basis. -/
theorem isLLLReducedBasis_of_orthonormal {b : Fin k → V} (hb : Orthonormal ℝ b) :
    IsLLLReducedBasis b :=
  isLLLReducedBasis_of_orthogonal hb.2 fun i hi ↦ by
    rw [hb.1 i, hb.1 ⟨i.1 + 1, hi⟩]
    norm_num

/-- On $\mathbb{R}^2$, the standard orthonormal basis forms a Gram–Schmidt decomposition. -/
lemma exists_isGramSchmidtDecomposition_fin_two :
    ∃ (b bStar : Fin 2 → EuclideanSpace ℝ (Fin 2)) (μ : Fin 2 → Fin 2 → ℝ),
      IsGramSchmidtDecomposition b bStar μ :=
  ⟨fun i ↦ EuclideanSpace.single i 1,
    gramSchmidt ℝ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)),
    gramSchmidtCoeff ℝ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)),
    isGramSchmidtDecomposition_gramSchmidt _⟩

/-- On $\mathbb{R}^2$, repeating a nonzero vector does not form a Gram–Schmidt decomposition. -/
lemma exists_not_isGramSchmidtDecomposition_fin_two :
    ∃ (b bStar : Fin 2 → EuclideanSpace ℝ (Fin 2)) (μ : Fin 2 → Fin 2 → ℝ),
      ¬ IsGramSchmidtDecomposition b bStar μ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨fun _ ↦ e₀, fun _ ↦ e₀, 0, fun h ↦ ?_⟩
  have horth := h.1 (by decide : (0 : Fin 2) ≠ 1)
  have hin : inner ℝ e₀ e₀ = 1 := by simp [e₀]
  linarith

/-- On $\mathbb{R}^2$, the standard orthonormal basis is LLL-reduced. -/
lemma exists_isLLLReducedBasis_fin_two :
    ∃ b : Fin 2 → EuclideanSpace ℝ (Fin 2), IsLLLReducedBasis b :=
  ⟨fun i ↦ EuclideanSpace.single i 1, isLLLReducedBasis_of_orthonormal
    ⟨fun i ↦ by simp [PiLp.norm_single], fun i j hij ↦ by
      dsimp only; rw [EuclideanSpace.inner_single_right]; simp [hij]⟩⟩

/-- On $\mathbb{R}^2$, a sheared basis with Gram–Schmidt coefficient $2 > 1 / 2$ is not
LLL-reduced. -/
lemma exists_not_isLLLReducedBasis_fin_two :
    ∃ b : Fin 2 → EuclideanSpace ℝ (Fin 2), ¬ IsLLLReducedBasis b := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨![e₀, (2 : ℝ) • e₀ + e₁], fun h ↦ ?_⟩
  have hle := h.1 1 0 (by decide : (0 : Fin 2) < 1)
  have hgs0 : gramSchmidt ℝ ![e₀, (2 : ℝ) • e₀ + e₁] 0 = e₀ := by
    change gramSchmidt ℝ ![e₀, (2 : ℝ) • e₀ + e₁] ⊥ = e₀; rw [gramSchmidt_bot]; rfl
  have hcoeff : gramSchmidtCoeff ℝ ![e₀, (2 : ℝ) • e₀ + e₁] 1 0 = 2 := by
    rw [gramSchmidtCoeff_def, hgs0]
    have h_in0 : inner ℝ e₀ e₀ = 1 := by simp [e₀]
    have h_in1 : inner ℝ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
    have h_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    change inner ℝ e₀ ((2 : ℝ) • e₀ + e₁) / ‖e₀‖ ^ 2 = 2
    rw [inner_add_right, real_inner_smul_right, h_in0, h_in1, h_norm]; norm_num
  rw [hcoeff] at hle; norm_num at hle

end GramSchmidtAndLLL

end InnerProductSpace
