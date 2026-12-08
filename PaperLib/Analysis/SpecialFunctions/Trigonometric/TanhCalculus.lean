module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real Hyperbolic Tangent, Hyperbolic Secant, and Log-Cosh Calculus

This module develops a self-contained real calculus API for `Real.tanh`, `Real.sech`, and
`fun x ↦ Real.log (Real.cosh x)`, complementing `Mathlib`, `TauCeti`, and
`PaperLib.Analysis.SpecialFunctions.HyperbolicSecant`:

1. **Hyperbolic secant and algebraic identities**: Pythagorean forms of
   `tanh x ^ 2 + sech x ^ 2 = 1`, positivity and unit-bound consequences for `Real.sech`,
   sharp two-sided exponential decay `exp (-|x|) ≤ sech x ≤ 2 * exp (-|x|)`, half-line
   monotonicity of `Real.sech`, subtraction/double-angle/difference formulas for `Real.tanh`,
   and exponential rational representations.
2. **Order, sign, bounds, and range of `Real.tanh`**: strict monotonicity and monotonicity
   wrappers, sign and order equivalences, parity with `|·|`, `Set.range Real.tanh = Set.Ioo (-1) 1`,
   and two-sided linear comparison `|tanh x| ≤ |x|`.
3. **Derivatives, chain rules, and Lipschitz bounds**: `HasDerivAt`/`deriv` identities in
   `1 - tanh x ^ 2` and `sech x ^ 2` forms, global differentiability of `Real.tanh` and
   `Real.sech`, second derivative `deriv (deriv tanh) x = -2 * tanh x * sech x ^ 2`, chain rules
   `HasDerivAt.tanh` and `HasDerivAt.sech`, `1`-Lipschitzness of `Real.tanh`, and
   `1 / 2`-Lipschitzness of `Real.sech`.
4. **Concavity, convexity, cubic lower bound, and small-argument limit**: strict concavity of
   `Real.tanh` on `[0, ∞)`, strict convexity on `(-∞, 0]`, the cubic lower bound
   `x - x ^ 3 / 3 ≤ tanh x` for `0 ≤ x` (and its odd reflection for `x ≤ 0`), and
   `tanh x / x → 1` along `𝓝[≠] 0`.
5. **Log-cosh calculus, convexity, Lipschitzness, and sub-Gaussian bound**: origin value,
   evenness, nonnegativity, first derivative `tanh`, smoothness, strict convexity on `ℝ`,
   `1`-Lipschitzness, and the upper bounds `log (cosh x) ≤ x ^ 2 / 2` and `log (cosh x) ≤ |x|`.
6. **Definite interval integrals**: exact antiderivative evaluations of `∫ x in a..b, sech x ^ 2`,
   `∫ x in a..b, tanh x`, and `∫ x in a..b, sech x * tanh x`.

All results are proved under standard Lean axioms.

## Main declarations

* `Real.tanh_sq_add_sech_sq`, `Real.sech_sq_add_tanh_sq`, `Real.sech_sq_eq_one_sub_tanh_sq`
* `Real.exp_neg_abs_le_sech`, `Real.sech_le_two_mul_exp_neg_abs`
* `Real.strictAntiOn_sech_Ici`, `Real.strictMonoOn_sech_Iic`
* `Real.tanh_sub`, `Real.tanh_two_mul`, `Real.tanh_sub_tanh`
* `Real.tanh_eq_exp_sub_div`, `Real.tanh_eq_one_sub_two_div`
* `Real.tanh_eq_zero_iff`, `Real.tanh_pos_iff`, `Real.tanh_nonpos_iff`
* `Real.range_tanh`, `Real.tanh_abs`, `Real.abs_tanh_le_abs`, `Real.self_le_tanh_of_nonpos`
* `Real.hasDerivAt_tanh_one_sub_sq`, `Real.hasDerivAt_tanh_sech_sq`
* `Real.hasDerivAt_deriv_tanh`, `Real.deriv_deriv_tanh`
* `HasDerivAt.tanh`, `HasDerivAt.sech`
* `Real.lipschitzWith_tanh`, `Real.abs_tanh_sub_tanh_le`
* `Real.lipschitzWith_sech`, `Real.abs_sech_sub_sech_le`
* `Real.strictConcaveOn_tanh_Ici`, `Real.strictConvexOn_tanh_Iic`
* `Real.sub_cube_div_three_le_tanh`, `Real.tanh_le_sub_cube_div_three_of_nonpos`
* `Real.tendsto_tanh_div_nhdsNE_zero`
* `Real.log_cosh_zero`, `Real.log_cosh_neg`, `Real.contDiff_log_cosh`
* `Real.strictConvexOn_log_cosh`, `Real.lipschitzWith_log_cosh`
* `Real.log_cosh_le_half_sq`, `Real.log_cosh_le_abs`
* `Real.integral_sech_sq_interval`, `Real.integral_tanh_interval`,
  `Real.integral_sech_mul_tanh_interval`
-/

public section

open Filter Set
open scoped NNReal Topology intervalIntegral

namespace Real

/-! ### 1. Hyperbolic secant and algebraic identities -/

/-- Pythagorean identity for `Real.tanh` and `Real.sech`: `tanh x ^ 2 + sech x ^ 2 = 1`. -/
theorem tanh_sq_add_sech_sq (x : ℝ) : tanh x ^ 2 + sech x ^ 2 = 1 := by
  linarith [one_sub_tanh_sq_eq_sech_sq x]

/-- Commuted Pythagorean identity: `sech x ^ 2 + tanh x ^ 2 = 1`. -/
theorem sech_sq_add_tanh_sq (x : ℝ) : sech x ^ 2 + tanh x ^ 2 = 1 := by
  linarith [one_sub_tanh_sq_eq_sech_sq x]

/-- Expresses `sech x ^ 2` as `1 - tanh x ^ 2`. -/
theorem sech_sq_eq_one_sub_tanh_sq (x : ℝ) : sech x ^ 2 = 1 - tanh x ^ 2 :=
  (one_sub_tanh_sq_eq_sech_sq x).symm

/-- `Real.sech x` is nonnegative for every `x : ℝ`. -/
theorem sech_nonneg (x : ℝ) : 0 ≤ sech x :=
  (sech_pos x).le

/-- `Real.sech x` is nonzero for every `x : ℝ`. -/
theorem sech_ne_zero (x : ℝ) : sech x ≠ 0 :=
  (sech_pos x).ne'

/-- Absolute value of `Real.sech x` equals `Real.sech x`. -/
theorem abs_sech (x : ℝ) : |sech x| = sech x :=
  abs_of_pos (sech_pos x)

/-- Absolute value of `Real.sech x` is bounded above by `1`. -/
theorem abs_sech_le_one (x : ℝ) : |sech x| ≤ 1 := by
  rw [abs_sech]
  exact sech_le_one x

/-- `Real.sech x ^ 2` is strictly positive for every `x : ℝ`. -/
theorem sech_sq_pos (x : ℝ) : 0 < sech x ^ 2 :=
  sq_pos_of_pos (sech_pos x)

/-- `Real.sech x ^ 2` is bounded above by `1`. -/
theorem sech_sq_le_one (x : ℝ) : sech x ^ 2 ≤ 1 := by
  linarith [sq_nonneg (tanh x), tanh_sq_add_sech_sq x]

/-- `Real.sech x = 1` if and only if `x = 0`. -/
theorem sech_eq_one_iff {x : ℝ} : sech x = 1 ↔ x = 0 := by
  constructor
  · intro h
    rw [sech_def, inv_eq_one, cosh_eq] at h
    have hexp : exp x ≠ 0 := (exp_pos x).ne'
    have hneg : exp (-x) = (exp x)⁻¹ := exp_neg x
    rw [hneg] at h
    have hsq : (exp x - 1) ^ 2 = 0 := by
      field_simp at h
      nlinarith
    exact exp_injective <| by
      rw [exp_zero]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    exact sech_zero

/-- `Real.sech x < 1` if and only if `x ≠ 0`. -/
theorem sech_lt_one_iff {x : ℝ} : sech x < 1 ↔ x ≠ 0 :=
  (sech_le_one x).lt_iff_ne.trans (not_congr sech_eq_one_iff)

/-- Lower exponential bound `exp (-|x|) ≤ sech x` for every `x : ℝ`. -/
theorem exp_neg_abs_le_sech (x : ℝ) : exp (-|x|) ≤ sech x := by
  rw [sech_def, exp_neg]
  refine inv_anti₀ (cosh_pos x) ?_
  have hle : exp (-|x|) ≤ exp |x| := exp_le_exp.mpr (by linarith [abs_nonneg x])
  rw [← cosh_abs, cosh_eq]
  linarith

/-- Upper exponential decay bound `sech x ≤ 2 * exp (-|x|)` for every `x : ℝ`. -/
theorem sech_le_two_mul_exp_neg_abs (x : ℝ) : sech x ≤ 2 * exp (-|x|) := by
  rw [sech_def, exp_neg]
  have hexp : 0 < exp |x| / 2 := by positivity
  have hcosh : exp |x| / 2 ≤ cosh x := by
    rw [← cosh_abs, cosh_eq]
    linarith [exp_pos (-|x|)]
  calc
    (cosh x)⁻¹ ≤ (exp |x| / 2)⁻¹ := inv_anti₀ hexp hcosh
    _ = 2 * (exp |x|)⁻¹ := by ring

/-- `Real.sech` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_sech_Ici : StrictAntiOn sech (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) continuous_sech.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [deriv_sech]
  have hsech : 0 < sech x := sech_pos x
  have htanh : 0 < tanh x := by
    simpa [tanh_zero] using tanh_lt_tanh_iff.mpr hx
  nlinarith

/-- `Real.sech` is strictly increasing on `(-∞, 0]`. -/
theorem strictMonoOn_sech_Iic : StrictMonoOn sech (Set.Iic 0) := by
  intro a ha b hb hab
  have h1 : -b ∈ Set.Ici (0 : ℝ) := neg_nonneg.mpr hb
  have h2 : -a ∈ Set.Ici (0 : ℝ) := neg_nonneg.mpr ha
  have hlt : sech (-a) < sech (-b) := strictAntiOn_sech_Ici h1 h2 (neg_lt_neg hab)
  simpa [sech_neg] using hlt

/-- Subtraction formula for `Real.tanh`. -/
theorem tanh_sub (a b : ℝ) : tanh (a - b) = (tanh a - tanh b) / (1 - tanh a * tanh b) := by
  rw [sub_eq_add_neg, tanh_add, tanh_neg]
  ring

/-- Double-angle formula for `Real.tanh`. -/
theorem tanh_two_mul (x : ℝ) : tanh (2 * x) = 2 * tanh x / (1 + tanh x ^ 2) := by
  rw [two_mul, tanh_add]
  ring

/-- Difference identity `tanh a - tanh b = sinh (a - b) / (cosh a * cosh b)`. -/
theorem tanh_sub_tanh (a b : ℝ) : tanh a - tanh b = sinh (a - b) / (cosh a * cosh b) := by
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_sub]
  have ha : cosh a ≠ 0 := (cosh_pos a).ne'
  have hb : cosh b ≠ 0 := (cosh_pos b).ne'
  field_simp

/-- Rational exponential representation `tanh x = (exp (2 * x) - 1) / (exp (2 * x) + 1)`. -/
theorem tanh_eq_exp_sub_div (x : ℝ) :
    tanh x = (exp (2 * x) - 1) / (exp (2 * x) + 1) := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have h2 : exp (2 * x) = exp x * exp x := by rw [two_mul, exp_add]
  have hneg : exp (-x) = (exp x)⁻¹ := exp_neg x
  have hexp : exp x ≠ 0 := (exp_pos x).ne'
  have hden : exp (2 * x) + 1 ≠ 0 := by positivity
  have hcosh : (exp x + exp (-x)) / 2 ≠ 0 := by rw [← cosh_eq]; exact (cosh_pos x).ne'
  rw [h2] at hden ⊢
  rw [hneg] at hcosh ⊢
  field_simp

/-- Shifted rational exponential representation `tanh x = 1 - 2 / (exp (2 * x) + 1)`. -/
theorem tanh_eq_one_sub_two_div (x : ℝ) : tanh x = 1 - 2 / (exp (2 * x) + 1) := by
  rw [tanh_eq_exp_sub_div]
  have hden : exp (2 * x) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-! ### 2. Order, sign, bounds, and range of `Real.tanh` -/

/-- `Real.tanh` is strictly increasing on `ℝ`. -/
theorem strictMono_tanh : StrictMono tanh :=
  tanh_strictMono

/-- `Real.tanh` is monotone on `ℝ`. -/
theorem monotone_tanh : Monotone tanh :=
  tanh_strictMono.monotone

/-- `tanh a ≤ tanh b` if and only if `a ≤ b`. -/
theorem tanh_le_tanh_iff {a b : ℝ} : tanh a ≤ tanh b ↔ a ≤ b :=
  tanh_strictMono.le_iff_le

/-- `tanh a = tanh b` if and only if `a = b`. -/
theorem tanh_eq_tanh_iff {a b : ℝ} : tanh a = tanh b ↔ a = b :=
  tanh_strictMono.injective.eq_iff

/-- `tanh x = 0` if and only if `x = 0`. -/
theorem tanh_eq_zero_iff {x : ℝ} : tanh x = 0 ↔ x = 0 := by
  simpa [tanh_zero] using tanh_eq_tanh_iff (a := x) (b := 0)

/-- `0 < tanh x` if and only if `0 < x`. -/
theorem tanh_pos_iff {x : ℝ} : 0 < tanh x ↔ 0 < x := by
  simpa [tanh_zero] using tanh_lt_tanh_iff (a := 0) (b := x)

/-- If `0 < x`, then `0 < tanh x`. -/
theorem tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x :=
  tanh_pos_iff.mpr hx

/-- If `x < 0`, then `tanh x < 0`. -/
theorem tanh_neg_of_neg {x : ℝ} (hx : x < 0) : tanh x < 0 :=
  tanh_neg_iff.mpr hx

/-- `tanh x ≤ 0` if and only if `x ≤ 0`. -/
theorem tanh_nonpos_iff {x : ℝ} : tanh x ≤ 0 ↔ x ≤ 0 := by
  simpa [tanh_zero] using tanh_le_tanh_iff (a := x) (b := 0)

/-- Non-strict upper bound `tanh x ≤ 1`. -/
theorem tanh_le_one (x : ℝ) : tanh x ≤ 1 :=
  (tanh_lt_one x).le

/-- Non-strict lower bound `-1 ≤ tanh x`. -/
theorem neg_one_le_tanh (x : ℝ) : -1 ≤ tanh x :=
  (neg_one_lt_tanh x).le

/-- Non-strict absolute value bound `|tanh x| ≤ 1`. -/
theorem abs_tanh_le_one (x : ℝ) : |tanh x| ≤ 1 :=
  (abs_tanh_lt_one x).le

/-- Compatibility of `Real.tanh` with absolute value: `tanh |x| = |tanh x|`. -/
theorem tanh_abs (x : ℝ) : tanh |x| = |tanh x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (tanh_nonneg hx)]
  · rw [abs_of_nonpos hx, tanh_neg, abs_of_nonpos (tanh_nonpos_iff.mpr hx)]

/-- Every value `tanh x` lies in the open interval `(-1, 1)`. -/
theorem tanh_mem_Ioo (x : ℝ) : tanh x ∈ Set.Ioo (-1) 1 :=
  ⟨neg_one_lt_tanh x, tanh_lt_one x⟩

/-- The range of `Real.tanh` is the open interval `(-1, 1)`. -/
theorem range_tanh : Set.range tanh = Set.Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact tanh_mem_Ioo x
  · intro hy
    rcases tanh_surjOn hy with ⟨x, -, hx⟩
    exact ⟨x, hx⟩

/-- Two-sided linear upper bound `|tanh x| ≤ |x|` for every `x : ℝ`. -/
theorem abs_tanh_le_abs (x : ℝ) : |tanh x| ≤ |x| := by
  rw [← tanh_abs]
  exact tanh_le_self (abs_nonneg x)

/-- For `x ≤ 0`, `x ≤ tanh x`. -/
theorem self_le_tanh_of_nonpos {x : ℝ} (hx : x ≤ 0) : x ≤ tanh x := by
  have h := tanh_le_self (neg_nonneg.mpr hx)
  rw [tanh_neg] at h
  linarith

/-! ### 3. Derivatives, differentiability, chain rule, and Lipschitz bounds -/

/-- Derivative of `Real.tanh` written in the `1 - tanh x ^ 2` form. -/
theorem hasDerivAt_tanh_one_sub_sq (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  simpa [one_sub_tanh_sq] using hasDerivAt_tanh x

/-- Derivative of `Real.tanh` written in the `sech x ^ 2` form. -/
theorem hasDerivAt_tanh_sech_sq (x : ℝ) : HasDerivAt tanh (sech x ^ 2) x := by
  simpa [one_sub_tanh_sq_eq_sech_sq] using hasDerivAt_tanh_one_sub_sq x

/-- `deriv tanh x = 1 - tanh x ^ 2` for every `x : ℝ`. -/
theorem deriv_tanh_eq_one_sub_sq (x : ℝ) : deriv tanh x = 1 - tanh x ^ 2 :=
  (hasDerivAt_tanh_one_sub_sq x).deriv

/-- `deriv tanh x = sech x ^ 2` for every `x : ℝ`. -/
theorem deriv_tanh_eq_sech_sq (x : ℝ) : deriv tanh x = sech x ^ 2 :=
  (hasDerivAt_tanh_sech_sq x).deriv

/-- The derivative of `Real.tanh` is strictly positive everywhere. -/
theorem deriv_tanh_pos (x : ℝ) : 0 < deriv tanh x := by
  rw [deriv_tanh_eq_sech_sq]
  exact sech_sq_pos x

/-- The derivative of `Real.tanh` is bounded above by `1`. -/
theorem deriv_tanh_le_one (x : ℝ) : deriv tanh x ≤ 1 := by
  rw [deriv_tanh_eq_sech_sq]
  exact sech_sq_le_one x

/-- `Real.tanh` is differentiable at every point `x : ℝ`. -/
theorem differentiableAt_tanh (x : ℝ) : DifferentiableAt ℝ tanh x :=
  (hasDerivAt_tanh x).differentiableAt

/-- `Real.tanh` is globally differentiable on `ℝ`. -/
theorem differentiable_tanh : Differentiable ℝ tanh :=
  differentiableAt_tanh

/-- `Real.sech` is differentiable at every point `x : ℝ`. -/
theorem differentiableAt_sech (x : ℝ) : DifferentiableAt ℝ sech x :=
  (hasDerivAt_sech x).differentiableAt

/-- `Real.sech` is globally differentiable on `ℝ`. -/
theorem differentiable_sech : Differentiable ℝ sech :=
  differentiableAt_sech

/-- Second derivative of `Real.tanh` as a `HasDerivAt` statement. -/
theorem hasDerivAt_deriv_tanh (x : ℝ) :
    HasDerivAt (deriv tanh) (-2 * tanh x * sech x ^ 2) x := by
  have hfun : deriv tanh = fun y ↦ sech y ^ 2 := funext deriv_tanh_eq_sech_sq
  rw [hfun]
  have h := (hasDerivAt_sech x).pow 2
  convert h using 1
  ring

/-- Second derivative formula `deriv (deriv tanh) x = -2 * tanh x * sech x ^ 2`. -/
theorem deriv_deriv_tanh (x : ℝ) : deriv (deriv tanh) x = -2 * tanh x * sech x ^ 2 :=
  (hasDerivAt_deriv_tanh x).deriv

end Real

namespace HasDerivAt

/-- Chain rule for composing `Real.tanh` with a function having derivative `f'` at `x`. -/
theorem tanh {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ Real.tanh (f y)) (Real.sech (f x) ^ 2 * f') x :=
  (Real.hasDerivAt_tanh_sech_sq (f x)).comp x hf

/-- Chain rule for composing `Real.sech` with a function having derivative `f'` at `x`. -/
theorem sech {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ Real.sech (f y)) (-Real.sech (f x) * Real.tanh (f x) * f') x :=
  (Real.hasDerivAt_sech (f x)).comp x hf

end HasDerivAt

namespace Real

/-- `Real.tanh` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tanh : LipschitzWith 1 tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_tanh (fun x ↦ ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (deriv_tanh_pos x)]
  simpa using deriv_tanh_le_one x

/-- Explicit Lipschitz inequality `|tanh x - tanh y| ≤ |x - y|`. -/
theorem abs_tanh_sub_tanh_le (x y : ℝ) : |tanh x - tanh y| ≤ |x - y| := by
  simpa [Real.dist_eq] using lipschitzWith_tanh.dist_le_mul x y

/-- `Real.sech` is `(1 / 2)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_sech : LipschitzWith (1 / 2 : ℝ≥0) sech := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_sech (fun x ↦ ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_sech,
    abs_mul, abs_neg, abs_sech]
  have hsq : 0 ≤ (sech x - |tanh x|) ^ 2 := sq_nonneg _
  have hpyth : sech x ^ 2 + |tanh x| ^ 2 = 1 := by
    rw [sq_abs]
    exact sech_sq_add_tanh_sq x
  push_cast
  nlinarith

/-- Explicit Lipschitz inequality `|sech x - sech y| ≤ |x - y| / 2`. -/
theorem abs_sech_sub_sech_le (x y : ℝ) : |sech x - sech y| ≤ |x - y| / 2 := by
  have h := lipschitzWith_sech.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at h
  push_cast at h
  linarith

/-! ### 4. Concavity, convexity, cubic lower bound, and small-argument limit -/

/-- `Real.tanh` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_tanh_Ici : StrictConcaveOn ℝ (Set.Ici 0) tanh := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0) continuous_tanh.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  change deriv (deriv tanh) x < 0
  rw [deriv_deriv_tanh]
  have ht : 0 < tanh x := tanh_pos_of_pos hx
  have hs : 0 < sech x ^ 2 := sech_sq_pos x
  nlinarith

/-- `Real.tanh` is concave on `[0, ∞)`. -/
theorem concaveOn_tanh_Ici : ConcaveOn ℝ (Set.Ici 0) tanh :=
  strictConcaveOn_tanh_Ici.concaveOn

/-- `Real.tanh` is strictly convex on `(-∞, 0]`. -/
theorem strictConvexOn_tanh_Iic : StrictConvexOn ℝ (Set.Iic 0) tanh := by
  refine strictConvexOn_of_deriv2_pos (convex_Iic 0) continuous_tanh.continuousOn ?_
  intro x hx
  rw [interior_Iic] at hx
  change 0 < deriv (deriv tanh) x
  rw [deriv_deriv_tanh]
  have ht : tanh x < 0 := tanh_neg_of_neg hx
  have hs : 0 < sech x ^ 2 := sech_sq_pos x
  nlinarith

/-- `Real.tanh` is convex on `(-∞, 0]`. -/
theorem convexOn_tanh_Iic : ConvexOn ℝ (Set.Iic 0) tanh :=
  strictConvexOn_tanh_Iic.convexOn

/-- Cubic lower bound `x - x ^ 3 / 3 ≤ tanh x` for every `0 ≤ x`. -/
theorem sub_cube_div_three_le_tanh {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ tanh x := by
  let g : ℝ → ℝ := fun t ↦ tanh t - (t - t ^ 3 / 3)
  have hderiv : ∀ t : ℝ, HasDerivAt g (t ^ 2 - tanh t ^ 2) t := by
    intro t
    have hpoly : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 3) (1 - t ^ 2) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (3 * t ^ 2 / 3) t := by
        simpa using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      convert h1.sub h3 using 1
      ring
    convert (hasDerivAt_tanh_one_sub_sq t).sub hpoly using 1
    ring
  have hgdiff : Differentiable ℝ g := fun t ↦ (hderiv t).differentiableAt
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hgdiff.continuous.continuousOn ?_ ?_
    · exact fun t _ ↦ (hgdiff t).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      have hle : tanh t ≤ t := tanh_le_self ht.le
      have hnn : 0 ≤ tanh t := tanh_nonneg ht.le
      nlinarith
  have h0 : g 0 ≤ g x := hmono le_rfl hx hx
  dsimp only [g] at h0
  rw [tanh_zero] at h0
  linarith

/-- Cubic upper bound `tanh x ≤ x - x ^ 3 / 3` for every `x ≤ 0`. -/
theorem tanh_le_sub_cube_div_three_of_nonpos {x : ℝ} (hx : x ≤ 0) : tanh x ≤ x - x ^ 3 / 3 := by
  have h := sub_cube_div_three_le_tanh (neg_nonneg.mpr hx)
  rw [tanh_neg] at h
  linarith

/-- Small-argument limit `tanh x / x → 1` as `x → 0` along `𝓝[≠] 0`. -/
theorem tendsto_tanh_div_nhdsNE_zero :
    Filter.Tendsto (fun x : ℝ ↦ tanh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := (hasDerivAt_tanh_sech_sq 0).tendsto_slope_zero
  simpa [sech_zero, tanh_zero, div_eq_inv_mul] using h

/-! ### 5. Log-cosh calculus, convexity, Lipschitzness, and sub-Gaussian bound -/

/-- Origin value `log (cosh 0) = 0`. -/
theorem log_cosh_zero : log (cosh 0) = 0 := by
  rw [cosh_zero, log_one]

/-- Evenness of `x ↦ log (cosh x)`. -/
theorem log_cosh_neg (x : ℝ) : log (cosh (-x)) = log (cosh x) := by
  rw [cosh_neg]

/-- Nonnegativity `0 ≤ log (cosh x)` for every `x : ℝ`. -/
theorem log_cosh_nonneg (x : ℝ) : 0 ≤ log (cosh x) :=
  log_nonneg (one_le_cosh x)

/-- Derivative of `x ↦ log (cosh x)` is `Real.tanh`. -/
theorem deriv_log_cosh (x : ℝ) : deriv (fun y ↦ log (cosh y)) x = tanh x :=
  (hasDerivAt_log_cosh x).deriv

/-- `x ↦ log (cosh x)` is globally differentiable on `ℝ`. -/
theorem differentiable_log_cosh : Differentiable ℝ (fun x ↦ log (cosh x)) :=
  fun x ↦ (hasDerivAt_log_cosh x).differentiableAt

/-- `x ↦ log (cosh x)` is `C^n`-smooth for every smoothness order `n : WithTop ℕ∞`. -/
theorem contDiff_log_cosh {n : WithTop ℕ∞} : ContDiff ℝ n (fun x ↦ log (cosh x)) :=
  contDiff_cosh.log fun x ↦ (cosh_pos x).ne'

/-- `x ↦ log (cosh x)` is strictly convex on `ℝ`. -/
theorem strictConvexOn_log_cosh : StrictConvexOn ℝ Set.univ (fun x ↦ log (cosh x)) := by
  refine strictConvexOn_of_deriv2_pos convex_univ differentiable_log_cosh.continuous.continuousOn ?_
  intro x _
  change 0 < deriv (deriv (fun y ↦ log (cosh y))) x
  have hfun : deriv (fun y ↦ log (cosh y)) = tanh := funext deriv_log_cosh
  rw [hfun]
  exact deriv_tanh_pos x

/-- `x ↦ log (cosh x)` is convex on `ℝ`. -/
theorem convexOn_log_cosh : ConvexOn ℝ Set.univ (fun x ↦ log (cosh x)) :=
  strictConvexOn_log_cosh.convexOn

/-- `x ↦ log (cosh x)` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_log_cosh : LipschitzWith 1 (fun x ↦ log (cosh x)) := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_log_cosh (fun x ↦ ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_log_cosh]
  simpa using abs_tanh_le_one x

/-- Rademacher sub-Gaussian MGF bound `log (cosh x) ≤ x ^ 2 / 2` for every `x : ℝ`. -/
theorem log_cosh_le_half_sq (x : ℝ) : log (cosh x) ≤ x ^ 2 / 2 := by
  calc
    log (cosh x) ≤ log (exp (x ^ 2 / 2)) := log_le_log (cosh_pos x) (cosh_le_exp_half_sq x)
    _ = x ^ 2 / 2 := log_exp (x ^ 2 / 2)

/-- Linear upper bound `log (cosh x) ≤ |x|` for every `x : ℝ`. -/
theorem log_cosh_le_abs (x : ℝ) : log (cosh x) ≤ |x| := by
  have h := lipschitzWith_log_cosh.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, log_cosh_zero, sub_zero, sub_zero, NNReal.coe_one, one_mul,
    abs_of_nonneg (log_cosh_nonneg x)] at h
  exact h

/-! ### 6. Definite interval integrals -/

/-- Definite interval integral `∫ x in a..b, sech x ^ 2 = tanh b - tanh a`. -/
theorem integral_sech_sq_interval (a b : ℝ) :
    ∫ x in a..b, sech x ^ 2 = tanh b - tanh a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_tanh_sech_sq x)
    ((continuous_sech.pow 2).intervalIntegrable a b)

/-- Definite interval integral `∫ x in a..b, tanh x = log (cosh b) - log (cosh a)`. -/
theorem integral_tanh_interval (a b : ℝ) :
    ∫ x in a..b, tanh x = log (cosh b) - log (cosh a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_log_cosh x)
    (continuous_tanh.intervalIntegrable a b)

/-- Definite interval integral `∫ x in a..b, sech x * tanh x = sech a - sech b`. -/
theorem integral_sech_mul_tanh_interval (a b : ℝ) :
    ∫ x in a..b, sech x * tanh x = sech a - sech b := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ -sech y) (sech x * tanh x) x := by
    intro x _
    convert (hasDerivAt_sech x).neg using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_sech.mul continuous_tanh).intervalIntegrable a b)
  linarith

end Real

end
