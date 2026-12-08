module

public import PaperLib.GroupTheory.FiniteSimpleGroup.AlternatingPrimeGraph
public import PaperLib.NumberTheory.ColossallyAbundant.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Robin Quantities, Robin Convexity Interpolation, Wu's CA1–CA3 Classes, and Record Thinning

Reusable infrastructure for Robin's criterion on colossally abundant (CA) numbers:
* the Robin quotient `Nat.robinQuotient` ($G(n) = I(n) / \log\log n$), the Robin difference
  `Nat.robinDiff` ($\Delta(n) = e^\gamma \log\log n - I(n)$), and Ramanujan's normalized
  quantity `Nat.ramanujanT` ($T(n) = \Delta(n) \sqrt{\log n}$), together with the sharpness
  witness $e^\gamma < G(5040)$;
* Robin's convexity interpolation theorem (`Nat.strictConvexOn_mul_sub_log_log`,
  `Nat.robinQuotient_le_max_of_caScore_le`, `Nat.robinQuotient_lt_max_of_caScore_le`),
  monotonicity of CA maximizers in the parameter $\varepsilon$, the consecutive-CA bracket
  theorem `Nat.exists_ca_bracket_of_le`, and the reduction of Robin's inequality from all
  integers $n \ge N_0$ to CA numbers $M \ge N_0$ (specialized to $N_0 = 55440$);
* supplementary lemmas for `Nat.nextPrime`, Wu's three-class partition
  `Nat.IsCA1`, `Nat.IsCA2`, `Nat.IsCA3` with concrete witnesses in every class ($6, 55440 \in
  \mathrm{CA1}$; $360, 5040 \in \mathrm{CA2}$; $367567200 \in \mathrm{CA3}$), and Wu's
  strict-decrease theorem along single-prime steps ending in $\mathrm{CA1}$;
* general strict-record thinning `Set.strictRecords` on any linearly ordered codomain with
  monotonicity, idempotence, existence of a dominating preceding record, universal-bound
  equivalence, unbounded-image infinitude, and the single-reduction sufficiency criterion.

## Main declarations

- Robin quantities (`namespace Nat`): `Nat.robinQuotient`, `Nat.robinDiff`, `Nat.ramanujanT`,
  `Nat.log_robinDiff_eq_neg_half_log_log_add_log_ramanujanT`,
  `Nat.exp_eulerMascheroniConstant_lt_robinQuotient_5040`.
- Robin convexity & CA reduction (`namespace Nat`): `Nat.strictConvexOn_mul_sub_log_log`,
  `Nat.robinQuotient_le_max_of_caScore_le`, `Nat.robinQuotient_lt_max_of_caScore_le`,
  `Nat.le_of_isColossallyAbundantAt_lt`, `Nat.exists_ca_bracket_of_le`,
  `Nat.robinQuotient_lt_of_forall_ca_ge`, `Nat.robinQuotient_le_of_forall_ca_ge`,
  `Nat.robinQuotient_lt_exp_gamma_of_forall_ca_ge_55440`.
- Next prime & Wu's classes (`namespace Nat`): `Nat.nextPrime_eq_iff`, `Nat.IsCA1`, `Nat.IsCA2`,
  `Nat.IsCA3`, `Nat.isCA1_or_isCA2_or_isCA3`, `Nat.isCA1_six`, `Nat.isCA1_55440`,
  `Nat.isCA2_360`, `Nat.isCA2_5040`, `Nat.isCA3_367567200`,
  `Nat.robinQuotient_mul_prime_lt_of_isCA1`.
- Strict record thinning (`namespace Set`): `Set.strictRecords`, `Set.strictRecords_mono_on`,
  `Set.exists_strictRecords_le_and_le`, `Set.forall_lt_iff_forall_strictRecords_lt`,
  `Set.forall_le_iff_forall_strictRecords_le`, `Set.strictRecords_idempotent`,
  `Set.strictRecords_eq_iff_strictMonoOn`, `Set.strictRecords_infinite_of_unbounded`,
  `Set.exists_ge_iff_exists_strictRecords_ge`, `Set.forall_lt_iff_forall_subset_lt_of_dom`.
-/

@[expose] public section

namespace Nat

open Filter Set
open scoped ArithmeticFunction.sigma Topology

section RobinQuantities

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp 1 < (n : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp

private lemma log_log_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.log (Real.log (n : ℝ)) :=
  Real.log_pos (one_lt_log_of_three_le hn)

private lemma log_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

/-- The Robin quotient $G(n) = I(n) / \log\log n = \sigma_1(n) / (n \log\log n)$. -/
noncomputable def robinQuotient (n : ℕ) : ℝ :=
  (n.abundancyIndex : ℝ) / Real.log (Real.log (n : ℝ))

/-- Definitional unfolding of `Nat.robinQuotient`. -/
theorem robinQuotient_def (n : ℕ) :
    n.robinQuotient = (n.abundancyIndex : ℝ) / Real.log (Real.log (n : ℝ)) := rfl

/-- `n.robinQuotient = (σ 1 n : ℝ) / ((n : ℝ) * Real.log (Real.log (n : ℝ)))`. -/
theorem robinQuotient_eq_sigma_div (n : ℕ) :
    n.robinQuotient = (σ 1 n : ℝ) / ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  rw [robinQuotient, abundancyIndex_eq_sigma_one_div, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_natCast, div_div]

@[simp] theorem robinQuotient_zero : (0 : ℕ).robinQuotient = 0 := by
  simp [robinQuotient]

@[simp] theorem robinQuotient_one : (1 : ℕ).robinQuotient = 0 := by
  simp [robinQuotient]

/-- For $n \ge 3$, the Robin quotient $G(n)$ is strictly positive. -/
theorem robinQuotient_pos {n : ℕ} (hn : 3 ≤ n) : 0 < n.robinQuotient :=
  _root_.div_pos (by exact_mod_cast abundancyIndex_pos (by omega)) (log_log_pos_of_three_le hn)

/-- For $n > 0$ and any $\varepsilon \in \mathbb{R}$,
$G(n) = \mathrm{caScore}(\varepsilon, n) \cdot n^{\varepsilon} / \log\log n$. -/
theorem robinQuotient_eq_caScore_mul {ε : ℝ} {n : ℕ} (hn : 0 < n) :
    n.robinQuotient = caScore ε n * (n : ℝ) ^ ε / Real.log (Real.log (n : ℝ)) := by
  have hr : (n : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) ε).ne'
  rw [robinQuotient, caScore_def, div_mul_cancel₀ _ hr]

/-- The Robin difference $\Delta(n) = e^{\gamma} \log\log n - I(n) = e^{\gamma} \log\log n -
\sigma_1(n) / n$. -/
noncomputable def robinDiff (n : ℕ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) - (n.abundancyIndex : ℝ)

/-- Definitional unfolding of `Nat.robinDiff`. -/
theorem robinDiff_def (n : ℕ) :
    n.robinDiff =
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) -
        (n.abundancyIndex : ℝ) := rfl

@[simp] theorem robinDiff_zero : (0 : ℕ).robinDiff = 0 := by
  simp [robinDiff]

@[simp] theorem robinDiff_one : (1 : ℕ).robinDiff = -1 := by
  simp [robinDiff]

/-- For $n \ge 3$, $\Delta(n) = (e^{\gamma} - G(n)) \log\log n$. -/
theorem robinDiff_eq_sub_mul_log_log {n : ℕ} (hn : 3 ≤ n) :
    n.robinDiff =
      (Real.exp Real.eulerMascheroniConstant - n.robinQuotient) * Real.log (Real.log (n : ℝ)) := by
  have hll : Real.log (Real.log (n : ℝ)) ≠ 0 := (log_log_pos_of_three_le hn).ne'
  rw [robinDiff, robinQuotient, sub_mul, div_mul_cancel₀ _ hll]

/-- For every natural number $n$, `0 < n.robinDiff` iff
$I(n) < e^{\gamma} \log\log n$. -/
theorem robinDiff_pos_iff_abundancyIndex_lt (n : ℕ) :
    0 < n.robinDiff ↔
      (n.abundancyIndex : ℝ) <
        Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) :=
  sub_pos

/-- For $n \ge 3$, `0 < n.robinDiff` iff $G(n) < e^{\gamma}$. -/
theorem robinDiff_pos_iff {n : ℕ} (hn : 3 ≤ n) :
    0 < n.robinDiff ↔ n.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  rw [robinDiff_eq_sub_mul_log_log hn, mul_pos_iff_of_pos_right (log_log_pos_of_three_le hn),
    sub_pos]

/-- Ramanujan's normalized quantity
$T(n) = \Delta(n) \sqrt{\log n} = (e^{\gamma} \log\log n - \sigma_1(n) / n) \sqrt{\log n}$. -/
noncomputable def ramanujanT (n : ℕ) : ℝ :=
  n.robinDiff * Real.sqrt (Real.log (n : ℝ))

/-- Definitional unfolding of `Nat.ramanujanT`. -/
theorem ramanujanT_def (n : ℕ) :
    n.ramanujanT = n.robinDiff * Real.sqrt (Real.log (n : ℝ)) := rfl

@[simp] theorem ramanujanT_zero : (0 : ℕ).ramanujanT = 0 := by
  simp [ramanujanT]

@[simp] theorem ramanujanT_one : (1 : ℕ).ramanujanT = 0 := by
  simp [ramanujanT]

/-- Expanded form of `Nat.ramanujanT` in terms of `abundancyIndex`. -/
theorem ramanujanT_eq_sub_abundancyIndex_mul_sqrt (n : ℕ) :
    n.ramanujanT =
      (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) -
        (n.abundancyIndex : ℝ)) * Real.sqrt (Real.log (n : ℝ)) := rfl

/-- For $n \ge 3$, $T(n) = (e^{\gamma} - G(n)) \log\log n \sqrt{\log n}$. -/
theorem ramanujanT_eq_exp_sub_robinQuotient_mul {n : ℕ} (hn : 3 ≤ n) :
    n.ramanujanT =
      (Real.exp Real.eulerMascheroniConstant - n.robinQuotient) *
        Real.log (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) := by
  rw [ramanujanT, robinDiff_eq_sub_mul_log_log hn]

/-- For $n \ge 2$, $\Delta(n) = T(n) / \sqrt{\log n}$. -/
theorem robinDiff_eq_ramanujanT_div_sqrt {n : ℕ} (hn : 2 ≤ n) :
    n.robinDiff = n.ramanujanT / Real.sqrt (Real.log (n : ℝ)) := by
  have hsq : Real.sqrt (Real.log (n : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (log_pos_of_two_le hn)).ne'
  rw [ramanujanT, mul_div_cancel_right₀ _ hsq]

/-- For $n \ge 2$, `0 < n.ramanujanT` iff `0 < n.robinDiff`. -/
theorem ramanujanT_pos_iff_robinDiff_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < n.ramanujanT ↔ 0 < n.robinDiff :=
  mul_pos_iff_of_pos_right (Real.sqrt_pos.mpr (log_pos_of_two_le hn))

/-- For $n \ge 3$, `0 < n.ramanujanT` iff $G(n) < e^{\gamma}$. -/
theorem ramanujanT_pos_iff {n : ℕ} (hn : 3 ≤ n) :
    0 < n.ramanujanT ↔ n.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  rw [ramanujanT_pos_iff_robinDiff_pos (by omega), robinDiff_pos_iff hn]

/-- Briggs's logarithmic identity: for $n \ge 3$ with $\Delta(n) > 0$,
$\log \Delta(n) = -\frac{1}{2} \log\log n + \log T(n)$. -/
theorem log_robinDiff_eq_neg_half_log_log_add_log_ramanujanT {n : ℕ} (hn : 3 ≤ n)
    (hpos : 0 < n.robinDiff) :
    Real.log n.robinDiff =
      -(1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) + Real.log n.ramanujanT := by
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_two_le (by omega)
  have hsq_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hT_pos : 0 < n.ramanujanT := (ramanujanT_pos_iff_robinDiff_pos (by omega)).mpr hpos
  rw [robinDiff_eq_ramanujanT_div_sqrt (by omega), Real.log_div hT_pos.ne' hsq_pos.ne',
    Real.log_sqrt hlog_pos.le]
  ring

private lemma abundancyIndex_5040 : ((5040 : ℕ).abundancyIndex : ℝ) = 403 / 105 := by
  have h1 : (5040 : ℕ) = 2 ^ 4 * (3 ^ 2 * (5 ^ 1 * 7 ^ 1)) := by norm_num
  have h2pow := Nat.prime_two.abundancyIndex_pow_eq_sub_div 4
  have h3pow := Nat.prime_three.abundancyIndex_pow_eq_sub_div 2
  have h5pow := Nat.prime_five.abundancyIndex_pow_eq_sub_div 1
  have h7pow := (by decide : Nat.Prime 7).abundancyIndex_pow_eq_sub_div 1
  have hI : (5040 : ℕ).abundancyIndex = 403 / 105 := by
    rw [h1, (by decide : Nat.Coprime (2 ^ 4) (3 ^ 2 * (5 ^ 1 * 7 ^ 1))).abundancyIndex_mul,
      (by decide : Nat.Coprime (3 ^ 2) (5 ^ 1 * 7 ^ 1)).abundancyIndex_mul,
      (by decide : Nat.Coprime (5 ^ 1) (7 ^ 1)).abundancyIndex_mul, h2pow, h3pow, h5pow, h7pow]
    norm_num
  rw [hI]
  norm_num

private lemma rpow_lt_of_pow_lt {x y : ℝ} {a b : ℕ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (h : x ^ a < y ^ b) : x ^ ((a : ℝ) / (b : ℝ)) < y := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_pos_of_pos hx _).le hy.le hb_pos,
    ← Real.rpow_mul hx.le, div_mul_cancel₀ _ hb_pos.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact h

private lemma lt_rpow_of_pow_lt {x y : ℝ} {a b : ℕ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (h : x ^ b < y ^ a) : x < y ^ ((a : ℝ) / (b : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [← Real.rpow_lt_rpow_iff hx.le (Real.rpow_pos_of_pos hy _).le hb_pos,
    ← Real.rpow_mul hy.le, div_mul_cancel₀ _ hb_pos.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact h

/-- Sharpness witness for Robin's inequality: $e^{\gamma} < G(5040)$. -/
theorem exp_eulerMascheroniConstant_lt_robinQuotient_5040 :
    Real.exp Real.eulerMascheroniConstant < (5040 : ℕ).robinQuotient := by
  have hexp_γ : Real.exp Real.eulerMascheroniConstant < 1785 / 1000 := by
    have hγ : Real.eulerMascheroniConstant < 26 / 45 := by
      linarith [Real.eulerMascheroniConstant_lt_d6]
    have he_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp 1) ^ ((26 : ℝ) / (45 : ℝ)) <
        (272 / 100 : ℝ) ^ ((26 : ℝ) / (45 : ℝ)) :=
      Real.rpow_lt_rpow (Real.exp_pos 1).le he_lt (by norm_num)
    rw [Real.exp_one_rpow] at hpow
    have h26 : (272 / 100 : ℝ) ^ ((26 : ℝ) / (45 : ℝ)) < 1785 / 1000 :=
      rpow_lt_of_pow_lt (by norm_num) (by norm_num) (by decide) (by norm_num)
    exact (Real.exp_lt_exp.mpr hγ).trans (hpow.trans h26)
  have hlog5040 : Real.log (5040 : ℝ) < 77 / 9 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (5040 : ℝ) < (271828 / 100000 : ℝ) ^ ((77 : ℝ) / (9 : ℝ)) :=
      lt_rpow_of_pow_lt (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h2 : (271828 / 100000 : ℝ) ^ ((77 : ℝ) / (9 : ℝ)) <
        (Real.exp 1) ^ ((77 : ℝ) / (9 : ℝ)) :=
      Real.rpow_lt_rpow (by norm_num) he_gt (by norm_num)
    rw [Real.exp_one_rpow] at h2
    exact h1.trans h2
  have hloglog5040 : Real.log (Real.log (5040 : ℝ)) < 73 / 34 := by
    have hlog_pos : 0 < Real.log (5040 : ℝ) := log_pos_of_two_le (by decide)
    refine (Real.log_lt_log hlog_pos hlog5040).trans ?_
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (77 / 9 : ℝ) < (271828 / 100000 : ℝ) ^ ((73 : ℝ) / (34 : ℝ)) :=
      lt_rpow_of_pow_lt (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h2 : (271828 / 100000 : ℝ) ^ ((73 : ℝ) / (34 : ℝ)) <
        (Real.exp 1) ^ ((73 : ℝ) / (34 : ℝ)) :=
      Real.rpow_lt_rpow (by norm_num) he_gt (by norm_num)
    rw [Real.exp_one_rpow] at h2
    exact h1.trans h2
  have hll_pos : 0 < Real.log (Real.log ((5040 : ℕ) : ℝ)) := log_log_pos_of_three_le (by decide)
  rw [robinQuotient, abundancyIndex_5040]
  have hcast : ((5040 : ℕ) : ℝ) = (5040 : ℝ) := by norm_num
  rw [hcast] at hll_pos ⊢
  calc Real.exp Real.eulerMascheroniConstant
      < 1785 / 1000 := hexp_γ
    _ < (403 / 105 : ℝ) / (73 / 34) := by norm_num
    _ < (403 / 105 : ℝ) / Real.log (Real.log 5040) :=
        div_lt_div_of_pos_left (by norm_num) hll_pos hloglog5040

end RobinQuantities

section RobinConvexity

/-- The auxiliary function $t \mapsto \varepsilon t - \log\log t$ is strictly convex on
$(1, \infty)$ for every $\varepsilon \in \mathbb{R}$. -/
theorem strictConvexOn_mul_sub_log_log (ε : ℝ) :
    StrictConvexOn ℝ (Ioi (1 : ℝ)) (fun t : ℝ ↦ ε * t - Real.log (Real.log t)) := by
  let f : ℝ → ℝ := fun t ↦ ε * t - Real.log (Real.log t)
  have hderiv : ∀ t ∈ Ioi (1 : ℝ), HasDerivAt f (ε - (t * Real.log t)⁻¹) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    have hlogt : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ ε * x) ε t := by
      simpa using (hasDerivAt_id t).const_mul ε
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.log x)) (t⁻¹ / Real.log t) t :=
      (Real.hasDerivAt_log ht0).log hlogt
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.log x)) (t * Real.log t)⁻¹ t := by
      convert h2 using 1
      rw [mul_inv, div_eq_inv_mul, mul_comm]
    exact h1.sub h3
  have hcont : ContinuousOn f (Ioi (1 : ℝ)) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (deriv f) (interior (Ioi (1 : ℝ))) := by
    rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hlogx : 0 < Real.log x := Real.log_pos hx
    have hlog_lt : Real.log x < Real.log y := Real.log_lt_log hx0 hxy
    have hprod_lt : x * Real.log x < y * Real.log y :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hlog_lt hx0)
        (mul_le_mul_of_nonneg_right hxy.le (hlogx.trans hlog_lt).le)
    have hinv_lt : (y * Real.log y)⁻¹ < (x * Real.log x)⁻¹ :=
      inv_strictAnti₀ (mul_pos hx0 hlogx) hprod_lt
    linarith
  exact hmono.strictConvexOn_of_deriv (convex_Ioi 1) hcont

private lemma log_robinQuotient_eq_log_caScore_add {ε : ℝ} {n : ℕ} (hn : 3 ≤ n) :
    Real.log n.robinQuotient =
      Real.log (caScore ε n) +
        (ε * Real.log (n : ℝ) - Real.log (Real.log (Real.log (n : ℝ)))) := by
  have hn_pos : 0 < n := by omega
  have hsc : 0 < caScore ε n := caScore_pos hn_pos
  have hrp : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn_pos) ε
  have hll : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn
  rw [robinQuotient_eq_caScore_mul (ε := ε) hn_pos,
    Real.log_div (mul_pos hsc hrp).ne' hll.ne', Real.log_mul hsc.ne' hrp.ne',
    Real.log_rpow (Nat.cast_pos.mpr hn_pos)]
  ring

/-- **Robin's strict convexity interpolation**: if $3 \le N < n < M$ and
$\mathrm{caScore}(\varepsilon, n) \le \min(\mathrm{caScore}(\varepsilon, N),
\mathrm{caScore}(\varepsilon, M))$, then $G(n) < \max(G(N), G(M))$. -/
theorem robinQuotient_lt_max_of_caScore_le {ε : ℝ} {N n M : ℕ} (hN : 3 ≤ N) (hNn : N < n)
    (hnM : n < M) (hN_le : caScore ε n ≤ caScore ε N) (hM_le : caScore ε n ≤ caScore ε M) :
    n.robinQuotient < max N.robinQuotient M.robinQuotient := by
  have hn3 : 3 ≤ n := by omega
  have hM3 : 3 ≤ M := by omega
  set uN := Real.log (N : ℝ)
  set un := Real.log (n : ℝ)
  set uM := Real.log (M : ℝ)
  have huN : 1 < uN := one_lt_log_of_three_le hN
  have huM : 1 < uM := one_lt_log_of_three_le hM3
  have hN_lt_n : uN < un :=
    Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hNn)
  have hn_lt_M : un < uM :=
    Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hnM)
  have hdiff_pos : 0 < uM - uN := by linarith
  set θ := (un - uN) / (uM - uN)
  have hθ0 : 0 < θ := _root_.div_pos (by linarith) hdiff_pos
  have h1θ0 : 0 < 1 - θ := by
    have : θ < 1 := (div_lt_one hdiff_pos).mpr (by linarith)
    linarith
  have hcomb : (1 - θ) * uN + θ * uM = un := by
    simp only [θ]
    field_simp [hdiff_pos.ne']
    ring
  have hconv := (strictConvexOn_mul_sub_log_log ε).2 huN huM (by linarith) h1θ0 hθ0 (by ring)
  simp only [smul_eq_mul, hcomb] at hconv
  have hlogN : Real.log (caScore ε n) ≤ Real.log (caScore ε N) :=
    Real.log_le_log (caScore_pos (by omega)) hN_le
  have hlogM : Real.log (caScore ε n) ≤ Real.log (caScore ε M) :=
    Real.log_le_log (caScore_pos (by omega)) hM_le
  have hsc_comb : Real.log (caScore ε n) ≤
      (1 - θ) * Real.log (caScore ε N) + θ * Real.log (caScore ε M) := by
    nlinarith
  have hlog_lt : Real.log n.robinQuotient <
      (1 - θ) * Real.log N.robinQuotient + θ * Real.log M.robinQuotient := by
    rw [log_robinQuotient_eq_log_caScore_add (ε := ε) hn3,
      log_robinQuotient_eq_log_caScore_add (ε := ε) hN,
      log_robinQuotient_eq_log_caScore_add (ε := ε) hM3]
    linarith
  have hmax_pos : 0 < max N.robinQuotient M.robinQuotient :=
    (robinQuotient_pos hN).trans_le (le_max_left _ _)
  have hlog_maxN : Real.log N.robinQuotient ≤ Real.log (max N.robinQuotient M.robinQuotient) :=
    Real.log_le_log (robinQuotient_pos hN) (le_max_left _ _)
  have hlog_maxM : Real.log M.robinQuotient ≤ Real.log (max N.robinQuotient M.robinQuotient) :=
    Real.log_le_log (robinQuotient_pos hM3) (le_max_right _ _)
  have hlog_lt_max : Real.log n.robinQuotient < Real.log (max N.robinQuotient M.robinQuotient) := by
    nlinarith
  exact (Real.log_lt_log_iff (robinQuotient_pos hn3) hmax_pos).mp hlog_lt_max

/-- **Robin's convexity interpolation**: if $3 \le N \le n \le M$ and
$\mathrm{caScore}(\varepsilon, n) \le \min(\mathrm{caScore}(\varepsilon, N),
\mathrm{caScore}(\varepsilon, M))$, then $G(n) \le \max(G(N), G(M))$. -/
theorem robinQuotient_le_max_of_caScore_le {ε : ℝ} {N n M : ℕ} (hN : 3 ≤ N) (hNn : N ≤ n)
    (hnM : n ≤ M) (hN_le : caScore ε n ≤ caScore ε N) (hM_le : caScore ε n ≤ caScore ε M) :
    n.robinQuotient ≤ max N.robinQuotient M.robinQuotient := by
  rcases eq_or_lt_of_le hNn with rfl | hNn_lt
  · exact le_max_left _ _
  · rcases eq_or_lt_of_le hnM with rfl | hnM_lt
    · exact le_max_right _ _
    · exact (robinQuotient_lt_max_of_caScore_le hN hNn_lt hnM_lt hN_le hM_le).le

/-- Antitonicity of colossally abundant maximizers in the parameter $\varepsilon$: if
$\varepsilon_1 < \varepsilon_2$ and $m_i$ maximizes `caScore εᵢ`, then $m_2 \le m_1$. -/
theorem le_of_isColossallyAbundantAt_lt {ε₁ ε₂ : ℝ} {m₁ m₂ : ℕ} (hε : ε₁ < ε₂)
    (h₁ : IsColossallyAbundantAt ε₁ m₁) (h₂ : IsColossallyAbundantAt ε₂ m₂) : m₂ ≤ m₁ := by
  have hline₁ := (isColossallyAbundantAt_iff_supporting_line h₁.pos).mp h₁ m₂ h₂.pos
  have hline₂ := (isColossallyAbundantAt_iff_supporting_line h₂.pos).mp h₂ m₁ h₁.pos
  have hmul : (ε₂ - ε₁) * (caLogPoint m₂).1 ≤ (ε₂ - ε₁) * (caLogPoint m₁).1 := by linarith
  have hlog : Real.log (m₂ : ℝ) ≤ Real.log (m₁ : ℝ) := by
    have := le_of_mul_le_mul_left hmul (sub_pos.mpr hε)
    simpa [caLogPoint_def] using this
  have hcast : (m₂ : ℝ) ≤ (m₁ : ℝ) :=
    (Real.log_le_log_iff (Nat.cast_pos.mpr h₂.pos) (Nat.cast_pos.mpr h₁.pos)).mp hlog
  exact_mod_cast hcast

private lemma continuous_caScore {n : ℕ} (hn : 0 < n) : Continuous (fun ε : ℝ ↦ caScore ε n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow : Continuous (fun ε : ℝ ↦ (n : ℝ) ^ ε) := continuous_const.rpow continuous_id fun _ ↦
    Or.inl hn_pos.ne'
  refine continuous_const.div hpow fun ε ↦ (Real.rpow_pos_of_pos hn_pos ε).ne'

private lemma exists_nhds_not_isColossallyAbundantAt {εstar : ℝ} {m : ℕ} (hm : 0 < m)
    (hnot : ¬ IsColossallyAbundantAt εstar m) :
    ∃ δ > 0, ∀ ε : ℝ, |ε - εstar| < δ → ¬ IsColossallyAbundantAt ε m := by
  rw [isColossallyAbundantAt_def] at hnot
  push Not at hnot
  obtain ⟨k, hk, hlt⟩ := hnot hm
  have hcont : Continuous (fun ε : ℝ ↦ caScore ε k - caScore ε m) :=
    (continuous_caScore hk).sub (continuous_caScore hm)
  have hopen : IsOpen {ε : ℝ | 0 < caScore ε k - caScore ε m} :=
    isOpen_lt continuous_const hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen εstar (sub_pos.mpr hlt)
  refine ⟨δ, hδ, fun ε hε hca ↦ ?_⟩
  have hmem : ε ∈ Metric.ball εstar δ := by simpa [Metric.mem_ball, Real.dist_eq] using hε
  have hpos : 0 < caScore ε k - caScore ε m := hball hmem
  linarith [hca.le_caScore hk]

private lemma exists_isColossallyAbundantAt_of_finset_close {εstar : ℝ} (F : Finset ℕ)
    (hF_pos : ∀ m ∈ F, 0 < m)
    (hclose : ∀ δ > 0, ∃ ε : ℝ, |ε - εstar| < δ ∧ ∃ m ∈ F, IsColossallyAbundantAt ε m) :
    ∃ m ∈ F, IsColossallyAbundantAt εstar m := by
  by_contra hall
  push Not at hall
  have hfin : ∀ S : Finset ℕ, (∀ m ∈ S, 0 < m ∧ ¬ IsColossallyAbundantAt εstar m) →
      ∃ δ > 0, ∀ ε : ℝ, |ε - εstar| < δ → ∀ m ∈ S, ¬ IsColossallyAbundantAt ε m := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨1, zero_lt_one, fun _ _ _ hm ↦ absurd hm (Finset.notMem_empty _)⟩
    | insert a s has ih =>
      intro hS
      obtain ⟨δ₁, hδ₁, h1⟩ := exists_nhds_not_isColossallyAbundantAt
        (hS a (Finset.mem_insert_self a s)).1 (hS a (Finset.mem_insert_self a s)).2
      obtain ⟨δ₂, hδ₂, h2⟩ := ih fun m hm ↦ hS m (Finset.mem_insert_of_mem hm)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε m hm ↦ ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hms
      · exact h1 ε (lt_of_lt_of_le hε (min_le_left _ _))
      · exact h2 ε (lt_of_lt_of_le hε (min_le_right _ _)) m hms
  obtain ⟨δ, hδ, hnone⟩ := hfin F fun m hm ↦ ⟨hF_pos m hm, hall m hm⟩
  obtain ⟨ε, hε, m, hmF, hca⟩ := hclose δ hδ
  exact hnone ε hε m hmF hca

/-- **Consecutive-CA bracket theorem**: for any colossally abundant number $N_0$ and any integer
$n \ge N_0$, there exist a common parameter $\varepsilon > 0$ and colossally abundant maximizers
$N, M$ at $\varepsilon$ satisfying $N_0 \le N \le n \le M$. -/
theorem exists_ca_bracket_of_le {N₀ n : ℕ} (hN₀ : N₀.IsColossallyAbundant) (hle : N₀ ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N M : ℕ, N₀ ≤ N ∧ N ≤ n ∧ n ≤ M ∧
      IsColossallyAbundantAt ε N ∧ IsColossallyAbundantAt ε M := by
  obtain ⟨ε₀, hε₀, hN₀_ca⟩ := hN₀
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact ⟨ε₀, hε₀, N₀, N₀, le_rfl, le_rfl, le_rfl, hN₀_ca, hN₀_ca⟩
  let E : Set ℝ := {ε : ℝ | 0 < ε ∧ ∃ M : ℕ, n ≤ M ∧ IsColossallyAbundantAt ε M}
  have hE_ne : E.Nonempty := by
    obtain ⟨p, hnp, hp_pr⟩ := Nat.exists_infinite_primes n
    have hε₁ : 0 < caCriticalParam p 1 / 2 := half_pos (caCriticalParam_pos hp_pr le_rfl)
    obtain ⟨M, hM⟩ := exists_isColossallyAbundantAt hε₁
    have hp_dvd : p ∣ M := by
      by_contra hndvd
      have hfac0 : M.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
      have hle' := ((isColossallyAbundantAt_iff_factorization hM.pos).mp hM p hp_pr).2
      rw [hfac0] at hle'
      linarith [caCriticalParam_pos hp_pr le_rfl]
    exact ⟨caCriticalParam p 1 / 2, hε₁, M, hnp.trans (Nat.le_of_dvd hM.pos hp_dvd), hM⟩
  have hE_ub : ∀ ε ∈ E, ε ≤ ε₀ := by
    rintro ε ⟨_, M, hnM, hM⟩
    by_contra hgt
    have hM_le : M ≤ N₀ := le_of_isColossallyAbundantAt_lt (lt_of_not_ge hgt) hN₀_ca hM
    omega
  have hE_bdd : BddAbove E := ⟨ε₀, hE_ub⟩
  set εstar := sSup E
  have hεstar_pos : 0 < εstar := by
    obtain ⟨ε₁, hε₁_mem⟩ := hE_ne
    exact hε₁_mem.1.trans_le (le_csSup hE_bdd hε₁_mem)
  have hεstar_le : εstar ≤ ε₀ := csSup_le hE_ne hE_ub
  obtain ⟨K, hK⟩ := exists_isColossallyAbundantAt (half_pos hεstar_pos)
  have hM_exists : ∃ M ∈ Finset.Icc n K, IsColossallyAbundantAt εstar M := by
    refine exists_isColossallyAbundantAt_of_finset_close (Finset.Icc n K)
      (fun m hm ↦ by have := (Finset.mem_Icc.mp hm).1; have := hN₀_ca.pos; omega) fun δ hδ ↦ ?_
    set δ' := min δ (εstar / 2)
    have hδ' : 0 < δ' := lt_min hδ (half_pos hεstar_pos)
    obtain ⟨ε, hε_mem, hε_gt⟩ := exists_lt_of_lt_csSup hE_ne (by linarith : εstar - δ' < εstar)
    have hε_le : ε ≤ εstar := le_csSup hE_bdd hε_mem
    obtain ⟨_, M, hnM, hM_ca⟩ := hε_mem
    have hε_half : εstar / 2 < ε := by linarith [min_le_right δ (εstar / 2)]
    have hM_le_K : M ≤ K := le_of_isColossallyAbundantAt_lt hε_half hK hM_ca
    refine ⟨ε, abs_lt.mpr ⟨by linarith [min_le_left δ (εstar / 2)], by linarith⟩,
      M, Finset.mem_Icc.mpr ⟨hnM, hM_le_K⟩, hM_ca⟩
  obtain ⟨M, hM_mem, hM_ca⟩ := hM_exists
  have hN_exists : ∃ N : ℕ, N₀ ≤ N ∧ N ≤ n ∧ IsColossallyAbundantAt εstar N := by
    rcases eq_or_lt_of_le hεstar_le with heq | hlt_eps
    · exact ⟨N₀, le_rfl, hle, heq ▸ hN₀_ca⟩
    · have hfin := exists_isColossallyAbundantAt_of_finset_close (εstar := εstar) (Finset.Icc N₀ n)
        (fun m hm ↦ by have := (Finset.mem_Icc.mp hm).1; have := hN₀_ca.pos; omega) fun δ hδ ↦ ?_
      · obtain ⟨N, hN_mem, hN_ca⟩ := hfin
        exact ⟨N, (Finset.mem_Icc.mp hN_mem).1, (Finset.mem_Icc.mp hN_mem).2, hN_ca⟩
      · set η := min (δ / 2) ((ε₀ - εstar) / 2)
        have hη : 0 < η := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hlt_eps))
        set ε := εstar + η
        have hε_pos : 0 < ε := by linarith
        have hε_lt : ε < ε₀ := by linarith [min_le_right (δ / 2) ((ε₀ - εstar) / 2)]
        obtain ⟨N, hN_ca⟩ := exists_isColossallyAbundantAt hε_pos
        have hN₀_le_N : N₀ ≤ N := le_of_isColossallyAbundantAt_lt hε_lt hN_ca hN₀_ca
        have hN_lt_n : N < n := by
          by_contra hge
          have hmemE : ε ∈ E := ⟨hε_pos, N, le_of_not_gt hge, hN_ca⟩
          linarith [le_csSup hE_bdd hmemE]
        refine ⟨ε, abs_lt.mpr ⟨by linarith, by linarith [min_le_left (δ / 2) ((ε₀ - εstar) / 2)]⟩,
          N, Finset.mem_Icc.mpr ⟨hN₀_le_N, hN_lt_n.le⟩, hN_ca⟩
  obtain ⟨N, hN₀N, hNn, hN_ca⟩ := hN_exists
  exact ⟨εstar, hεstar_pos, N, M, hN₀N, hNn, (Finset.mem_Icc.mp hM_mem).1, hN_ca, hM_ca⟩

/-- **Robin's reduction to colossally abundant numbers (strict form)**: if $N_0 \ge 3$ is
colossally abundant and $G(M) < c$ for every colossally abundant $M \ge N_0$, then $G(n) < c$
for every integer $n \ge N_0$. -/
theorem robinQuotient_lt_of_forall_ca_ge {N₀ : ℕ} {c : ℝ} (h3 : 3 ≤ N₀)
    (hN₀ : N₀.IsColossallyAbundant)
    (h : ∀ M : ℕ, N₀ ≤ M → M.IsColossallyAbundant → M.robinQuotient < c) {n : ℕ} (hn : N₀ ≤ n) :
    n.robinQuotient < c := by
  obtain ⟨ε, hε, N, M, hN₀N, hNn, hnM, hN_ca, hM_ca⟩ := exists_ca_bracket_of_le hN₀ hn
  have hle := robinQuotient_le_max_of_caScore_le (by omega : 3 ≤ N) hNn hnM
    (hN_ca.le_caScore (by omega)) (hM_ca.le_caScore (by omega))
  exact hle.trans_lt (max_lt (h N hN₀N ⟨ε, hε, hN_ca⟩) (h M (hN₀N.trans (hNn.trans hnM))
    ⟨ε, hε, hM_ca⟩))

/-- **Robin's reduction to colossally abundant numbers (non-strict form)**: if $N_0 \ge 3$ is
colossally abundant and $G(M) \le c$ for every colossally abundant $M \ge N_0$, then $G(n) \le c$
for every integer $n \ge N_0$. -/
theorem robinQuotient_le_of_forall_ca_ge {N₀ : ℕ} {c : ℝ} (h3 : 3 ≤ N₀)
    (hN₀ : N₀.IsColossallyAbundant)
    (h : ∀ M : ℕ, N₀ ≤ M → M.IsColossallyAbundant → M.robinQuotient ≤ c) {n : ℕ} (hn : N₀ ≤ n) :
    n.robinQuotient ≤ c := by
  obtain ⟨ε, hε, N, M, hN₀N, hNn, hnM, hN_ca, hM_ca⟩ := exists_ca_bracket_of_le hN₀ hn
  have hle := robinQuotient_le_max_of_caScore_le (by omega : 3 ≤ N) hNn hnM
    (hN_ca.le_caScore (by omega)) (hM_ca.le_caScore (by omega))
  exact hle.trans (max_le (h N hN₀N ⟨ε, hε, hN_ca⟩) (h M (hN₀N.trans (hNn.trans hnM))
    ⟨ε, hε, hM_ca⟩))

/-- Specialization of Robin's reduction to $N_0 = 55440$: if every colossally abundant number
$M \ge 55440$ satisfies $G(M) < e^{\gamma}$, then every integer $n \ge 55440$ satisfies
$G(n) < e^{\gamma}$. -/
theorem robinQuotient_lt_exp_gamma_of_forall_ca_ge_55440
    (h : ∀ M : ℕ, 55440 ≤ M → M.IsColossallyAbundant →
      M.robinQuotient < Real.exp Real.eulerMascheroniConstant)
    {n : ℕ} (hn : 55440 ≤ n) :
    n.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  robinQuotient_lt_of_forall_ca_ge (by decide) isColossallyAbundant_55440 h hn

end RobinConvexity

section NextPrimeAndWuClasses

/-- `nextPrime n` is always prime. -/
theorem nextPrime_prime (n : ℕ) : (nextPrime n).Prime :=
  prime_nextPrime n

/-- Every prime $p > n$ satisfies `nextPrime n ≤ p`. -/
theorem nextPrime_le_of_prime_gt {n p : ℕ} (hp : p.Prime) (hnp : n < p) :
    nextPrime n ≤ p :=
  nextPrime_le hnp hp

/-- No integer strictly between $n$ and `nextPrime n` is prime. -/
theorem not_prime_of_lt_of_lt_nextPrime {n k : ℕ} (h1 : n < k) (h2 : k < nextPrime n) :
    ¬ k.Prime := fun hk ↦
  (nextPrime_le_of_prime_gt hk h1).not_gt h2

/-- Characterization of `nextPrime n = p`. -/
theorem nextPrime_eq_iff {n p : ℕ} :
    nextPrime n = p ↔ p.Prime ∧ n < p ∧ ∀ q : ℕ, n < q → q < p → ¬ q.Prime := by
  constructor
  · rintro rfl
    exact ⟨nextPrime_prime n, lt_nextPrime n, fun _ h1 h2 ↦
      not_prime_of_lt_of_lt_nextPrime h1 h2⟩
  · rintro ⟨hp, hnp, hno⟩
    refine le_antisymm (nextPrime_le_of_prime_gt hp hnp) ?_
    by_contra hlt
    exact hno (nextPrime n) (lt_nextPrime n) (lt_of_not_ge hlt) (nextPrime_prime n)

private lemma nextPrime_eq_of_Ioo {n p : ℕ} (hp : p.Prime) (hlt : n < p)
    (hno : ∀ q ∈ Finset.Ioo n p, ¬ q.Prime) : nextPrime n = p :=
  nextPrime_eq_iff.mpr ⟨hp, hlt, fun q h1 h2 ↦ hno q (Finset.mem_Ioo.mpr ⟨h1, h2⟩)⟩

@[simp] theorem nextPrime_zero : nextPrime 0 = 2 :=
  nextPrime_eq_of_Ioo Nat.prime_two (by decide) (by decide)

@[simp] theorem nextPrime_one : nextPrime 1 = 2 :=
  nextPrime_eq_of_Ioo Nat.prime_two (by decide) (by decide)

@[simp] theorem nextPrime_two : nextPrime 2 = 3 :=
  nextPrime_eq_of_Ioo Nat.prime_three (by decide) (by decide)

theorem nextPrime_three : nextPrime 3 = 5 :=
  nextPrime_eq_of_Ioo Nat.prime_five (by decide) (by decide)

theorem nextPrime_five : nextPrime 5 = 7 :=
  nextPrime_eq_of_Ioo (by decide) (by decide) (by decide)

theorem nextPrime_seven : nextPrime 7 = 11 :=
  nextPrime_eq_of_Ioo (by decide) (by decide) (by decide)

theorem nextPrime_11 : nextPrime 11 = 13 :=
  nextPrime_eq_of_Ioo (by decide) (by decide) (by decide)

theorem nextPrime_13 : nextPrime 13 = 17 :=
  nextPrime_eq_of_Ioo (by decide) (by decide) (by decide)

theorem nextPrime_17 : nextPrime 17 = 19 :=
  nextPrime_eq_of_Ioo (by decide) (by decide) (by decide)

/-- Wu's class $\mathrm{CA1}$: colossally abundant numbers $n \ge 2$ with $\log n \le P^+(n)$. -/
def IsCA1 (n : ℕ) : Prop :=
  n.IsColossallyAbundant ∧ 2 ≤ n ∧ Real.log (n : ℝ) ≤ (n.greatestPrimeFactor : ℝ)

/-- Unfolding characterization of `Nat.IsCA1`. -/
@[grind =]
theorem isCA1_def {n : ℕ} :
    n.IsCA1 ↔ n.IsColossallyAbundant ∧ 2 ≤ n ∧ Real.log (n : ℝ) ≤ (n.greatestPrimeFactor : ℝ) :=
  Iff.rfl

/-- Wu's class $\mathrm{CA2}$: colossally abundant numbers $n \ge 2$ with
$P^+(n) < \log n < \mathrm{nextPrime}(P^+(n))$. -/
def IsCA2 (n : ℕ) : Prop :=
  n.IsColossallyAbundant ∧ 2 ≤ n ∧ (n.greatestPrimeFactor : ℝ) < Real.log (n : ℝ) ∧
    Real.log (n : ℝ) < (nextPrime n.greatestPrimeFactor : ℝ)

/-- Unfolding characterization of `Nat.IsCA2`. -/
@[grind =]
theorem isCA2_def {n : ℕ} :
    n.IsCA2 ↔ n.IsColossallyAbundant ∧ 2 ≤ n ∧ (n.greatestPrimeFactor : ℝ) < Real.log (n : ℝ) ∧
      Real.log (n : ℝ) < (nextPrime n.greatestPrimeFactor : ℝ) :=
  Iff.rfl

/-- Wu's class $\mathrm{CA3}$: colossally abundant numbers $n \ge 2$ with
$\mathrm{nextPrime}(P^+(n)) \le \log n$. -/
def IsCA3 (n : ℕ) : Prop :=
  n.IsColossallyAbundant ∧ 2 ≤ n ∧ (nextPrime n.greatestPrimeFactor : ℝ) ≤ Real.log (n : ℝ)

/-- Unfolding characterization of `Nat.IsCA3`. -/
@[grind =]
theorem isCA3_def {n : ℕ} :
    n.IsCA3 ↔ n.IsColossallyAbundant ∧ 2 ≤ n ∧
      (nextPrime n.greatestPrimeFactor : ℝ) ≤ Real.log (n : ℝ) :=
  Iff.rfl

/-- Every colossally abundant number $n \ge 2$ belongs to $\mathrm{CA1}$, $\mathrm{CA2}$, or
$\mathrm{CA3}$. -/
theorem isCA1_or_isCA2_or_isCA3 {n : ℕ} (hca : n.IsColossallyAbundant) (hn : 2 ≤ n) :
    n.IsCA1 ∨ n.IsCA2 ∨ n.IsCA3 := by
  by_cases h1 : Real.log (n : ℝ) ≤ (n.greatestPrimeFactor : ℝ)
  · exact Or.inl ⟨hca, hn, h1⟩
  · by_cases h2 : Real.log (n : ℝ) < (nextPrime n.greatestPrimeFactor : ℝ)
    · exact Or.inr (Or.inl ⟨hca, hn, lt_of_not_ge h1, h2⟩)
    · exact Or.inr (Or.inr ⟨hca, hn, le_of_not_gt h2⟩)

/-- $\mathrm{CA1}$ and $\mathrm{CA2}$ are disjoint. -/
theorem IsCA1.not_isCA2 {n : ℕ} (h : n.IsCA1) : ¬ n.IsCA2 := fun h2 ↦
  h.2.2.not_gt h2.2.2.1

/-- $\mathrm{CA1}$ and $\mathrm{CA3}$ are disjoint. -/
theorem IsCA1.not_isCA3 {n : ℕ} (h : n.IsCA1) : ¬ n.IsCA3 := fun h3 ↦ by
  have hlt : (n.greatestPrimeFactor : ℝ) < (nextPrime n.greatestPrimeFactor : ℝ) := by
    exact_mod_cast lt_nextPrime n.greatestPrimeFactor
  linarith [h.2.2, h3.2.2]

/-- $\mathrm{CA2}$ and $\mathrm{CA3}$ are disjoint. -/
theorem IsCA2.not_isCA3 {n : ℕ} (h : n.IsCA2) : ¬ n.IsCA3 := fun h3 ↦
  h.2.2.2.not_ge h3.2.2

private lemma mem_map_fst_of_dvd_prod_pow {L : List (ℕ × ℕ)} (hL : ∀ x ∈ L, x.1.Prime)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ (L.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod) :
    p ∈ L.map Prod.fst := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at hdvd
    exact absurd (Nat.le_of_dvd zero_lt_one hdvd) hp.one_lt.not_ge
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons] at hdvd ⊢
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact List.mem_cons.mpr
        (Or.inl ((prime_dvd_prime_iff_eq hp (hL a (by simp))).mp (hp.dvd_of_dvd_pow h1)))
    · exact List.mem_cons_of_mem _ (ih (fun x hx ↦ hL x (by simp [hx])) h2)

private lemma greatestPrimeFactor_eq_of_factor_list {n p : ℕ} (L : List (ℕ × ℕ))
    (hn2 : 2 ≤ n) (hn : n = (L.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod)
    (hp : p.Prime) (hdvd : p ∣ n) (hL : ∀ x ∈ L, x.1.Prime ∧ x.1 ≤ p) :
    n.greatestPrimeFactor = p := by
  rw [greatestPrimeFactor_eq_iff hn2]
  refine ⟨mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩, fun q hq ↦ ?_⟩
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ (L.map fun x : ℕ × ℕ ↦ x.1 ^ x.2).prod := hn ▸ dvd_of_mem_primeFactors hq
  obtain ⟨x, hxL, hxq⟩ := List.mem_map.mp
    (mem_map_fst_of_dvd_prod_pow (fun x hx ↦ (hL x hx).1) hq_pr hq_dvd)
  exact hxq ▸ (hL x hxL).2

private lemma log_lt_nat_of_lt_pow {n k : ℕ} (hn : 0 < n) (h : (n : ℝ) < (2718 / 1000 : ℝ) ^ k) :
    Real.log (n : ℝ) < (k : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr hn), ← Real.exp_one_rpow, Real.rpow_natCast]
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact h.trans_le (pow_le_pow_left₀ (by norm_num) he.le k)

private lemma nat_lt_log_of_pow_lt {n k : ℕ} (hn : 0 < n) (h : (27183 / 10000 : ℝ) ^ k < (n : ℝ)) :
    (k : ℝ) < Real.log (n : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hn), ← Real.exp_one_rpow, Real.rpow_natCast]
  have he : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le he.le k).trans_lt h

/-- Concrete $\mathrm{CA1}$ witness: $6 \in \mathrm{CA1}$ ($P^+(6) = 3$, $\log 6 < 3$). -/
theorem isCA1_six : (6 : ℕ).IsCA1 := by
  refine ⟨isColossallyAbundant_six, by decide, ?_⟩
  have hg : (6 : ℕ).greatestPrimeFactor = 3 :=
    greatestPrimeFactor_eq_of_factor_list [(2, 1), (3, 1)] (by decide) (by norm_num)
      Nat.prime_three (by decide) (by decide)
  rw [hg]
  exact (log_lt_nat_of_lt_pow (n := 6) (k := 3) (by decide) (by norm_num)).le

/-- Concrete $\mathrm{CA1}$ witness: $55440 \in \mathrm{CA1}$ ($P^+(55440) = 11$,
$\log 55440 < 11$). -/
theorem isCA1_55440 : (55440 : ℕ).IsCA1 := by
  refine ⟨isColossallyAbundant_55440, by decide, ?_⟩
  have hg : (55440 : ℕ).greatestPrimeFactor = 11 :=
    greatestPrimeFactor_eq_of_factor_list [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1)]
      (by decide) (by norm_num) (by decide) (by decide) (by decide)
  rw [hg]
  exact (log_lt_nat_of_lt_pow (n := 55440) (k := 11) (by decide) (by norm_num)).le

/-- Concrete $\mathrm{CA2}$ witness: $360 \in \mathrm{CA2}$ ($P^+(360) = 5$, $q(360) = 7$,
$5 < \log 360 < 7$). -/
theorem isCA2_360 : (360 : ℕ).IsCA2 := by
  have hg : (360 : ℕ).greatestPrimeFactor = 5 :=
    greatestPrimeFactor_eq_of_factor_list [(2, 3), (3, 2), (5, 1)]
      (by decide) (by norm_num) Nat.prime_five (by decide) (by decide)
  refine ⟨isColossallyAbundant_360, by decide, ?_, ?_⟩
  · rw [hg]
    exact nat_lt_log_of_pow_lt (n := 360) (k := 5) (by decide) (by norm_num)
  · rw [hg, nextPrime_five]
    exact log_lt_nat_of_lt_pow (n := 360) (k := 7) (by decide) (by norm_num)

/-- Concrete $\mathrm{CA2}$ witness: $5040 \in \mathrm{CA2}$ ($P^+(5040) = 7$, $q(5040) = 11$,
$7 < \log 5040 < 11$). -/
theorem isCA2_5040 : (5040 : ℕ).IsCA2 := by
  have hg : (5040 : ℕ).greatestPrimeFactor = 7 :=
    greatestPrimeFactor_eq_of_factor_list [(2, 4), (3, 2), (5, 1), (7, 1)]
      (by decide) (by norm_num) (by decide) (by decide) (by decide)
  refine ⟨isColossallyAbundant_5040, by decide, ?_, ?_⟩
  · rw [hg]
    exact nat_lt_log_of_pow_lt (n := 5040) (k := 7) (by decide) (by norm_num)
  · rw [hg, nextPrime_seven]
    exact log_lt_nat_of_lt_pow (n := 5040) (k := 11) (by decide) (by norm_num)

/-- Concrete $\mathrm{CA3}$ witness: $367567200 \in \mathrm{CA3}$ ($P^+(367567200) = 17$,
$q(367567200) = 19$, $19 < \log 367567200$). -/
theorem isCA3_367567200 : (367567200 : ℕ).IsCA3 := by
  refine ⟨isColossallyAbundant_367567200, by decide, ?_⟩
  have hg : (367567200 : ℕ).greatestPrimeFactor = 17 :=
    greatestPrimeFactor_eq_of_factor_list
      [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)]
      (by decide) (by norm_num) (by decide) (by decide) (by decide)
  rw [hg, nextPrime_17]
  exact (nat_lt_log_of_pow_lt (n := 367567200) (k := 19) (by decide) (by norm_num)).le

/-- **Wu's $\mathrm{CA1}$ step-decrease theorem**: if $N \ge 3$ and $r N$ both maximize
`caScore ε` for a prime $r$, and $r N \in \mathrm{CA1}$, then $G(r N) < G(N)$. -/
theorem robinQuotient_mul_prime_lt_of_isCA1 {ε : ℝ} {N r : ℕ} (hN : 3 ≤ N) (hr : r.Prime)
    (hN_ca : IsColossallyAbundantAt ε N) (hN'_ca : IsColossallyAbundantAt ε (r * N))
    (hca1 : (r * N).IsCA1) :
    (r * N).robinQuotient < N.robinQuotient := by
  have hN_pos : 0 < N := by omega
  have hN'_ge3 : 3 ≤ r * N := by nlinarith [hr.two_le]
  have hIN_pos : (0 : ℝ) < (N.abundancyIndex : ℝ) := by exact_mod_cast abundancyIndex_pos hN_pos
  have hIN'_pos : (0 : ℝ) < ((r * N).abundancyIndex : ℝ) := by
    exact_mod_cast abundancyIndex_pos (by omega)
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast hr.one_lt)
  have hscore_eq : caScore ε (r * N) = caScore ε N :=
    le_antisymm (hN_ca.le_caScore (by omega)) (hN'_ca.le_caScore hN_pos)
  have hlog_ratio_eq :
      Real.log (((r * N).abundancyIndex : ℝ) / (N.abundancyIndex : ℝ)) = ε * Real.log (r : ℝ) := by
    have h1 := congrArg Real.log hscore_eq
    have hrpN : (0 : ℝ) < (N : ℝ) ^ ε := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN_pos) ε
    have hrpN' : (0 : ℝ) < ((r * N : ℕ) : ℝ) ^ ε :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) ε
    rw [caScore_def, caScore_def, Real.log_div hIN'_pos.ne' hrpN'.ne',
      Real.log_div hIN_pos.ne' hrpN.ne', Real.log_rpow (Nat.cast_pos.mpr (by omega)),
      Real.log_rpow (Nat.cast_pos.mpr hN_pos), log_mul_prime hN_pos.ne' hr] at h1
    rw [Real.log_div hIN'_pos.ne' hIN_pos.ne']
    linarith
  set p := (r * N).greatestPrimeFactor
  have hp_mem : p ∈ (r * N).primeFactors := greatestPrimeFactor_mem_primeFactors (by omega)
  have hp_pr : p.Prime := greatestPrimeFactor_prime (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
  have hr_le_p : r ≤ p :=
    le_greatestPrimeFactor_of_mem_primeFactors
      (mem_primeFactors.mpr ⟨hr, dvd_mul_right r N, by omega⟩)
  have hfac_p : 1 ≤ (r * N).factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization (r * N) ▸ hp_mem))
  have hε_le_p : ε ≤ caCriticalParam p 1 := by
    have hloc := ((isColossallyAbundantAt_iff_factorization (by omega)).mp hN'_ca p hp_pr).1 hfac_p
    rcases eq_or_lt_of_le hfac_p with heq | hgt
    · rwa [← heq] at hloc
    · exact hloc.trans (caCriticalParam_strictAnti_right hp_pr le_rfl hgt).le
  set α := Real.log (r : ℝ) / Real.log (p : ℝ)
  have hα_pos : 0 < α := _root_.div_pos hlogr_pos hlogp_pos
  have hα_le1 : α ≤ 1 := by
    rw [div_le_one hlogp_pos]
    exact Real.log_le_log (Nat.cast_pos.mpr hr.pos) (by exact_mod_cast hr_le_p)
  have hI_upper : ((r * N).abundancyIndex : ℝ) / (N.abundancyIndex : ℝ) ≤
      1 + Real.log (r : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) := by
    have hlog_le : Real.log (((r * N).abundancyIndex : ℝ) / (N.abundancyIndex : ℝ)) ≤
        Real.log (1 + Real.log (r : ℝ) / ((p : ℝ) * Real.log (p : ℝ))) := by
      have h1 : ε * Real.log (r : ℝ) ≤ α * Real.log (1 + 1 / (p : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hε_le_p hlogr_pos.le
        rw [caCriticalParam_one hp_pr] at hmul
        calc ε * Real.log (r : ℝ)
            ≤ Real.log (1 + 1 / (p : ℝ)) / Real.log (p : ℝ) * Real.log (r : ℝ) := hmul
          _ = α * Real.log (1 + 1 / (p : ℝ)) := by simp only [α]; ring
      have hconc : (1 - α) * Real.log 1 + α * Real.log (1 + 1 / (p : ℝ)) ≤
          Real.log ((1 - α) * 1 + α * (1 + 1 / (p : ℝ))) := by
        have h := strictConcaveOn_log_Ioi.concaveOn.2
          (mem_Ioi.mpr zero_lt_one)
          (mem_Ioi.mpr (by positivity : (0 : ℝ) < 1 + 1 / (p : ℝ)))
          (sub_nonneg.mpr hα_le1) hα_pos.le (by ring)
        simpa [smul_eq_mul] using h
      rw [Real.log_one, mul_zero, zero_add] at hconc
      have harg : (1 - α) * 1 + α * (1 + 1 / (p : ℝ)) =
          1 + Real.log (r : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) := by
        simp only [α]
        field_simp [hp_pos.ne', hlogp_pos.ne']
        ring
      rw [harg] at hconc
      rw [hlog_ratio_eq]
      exact h1.trans hconc
    exact (Real.log_le_log_iff (_root_.div_pos hIN'_pos hIN_pos) (by positivity)).mp hlog_le
  set x := Real.log (N : ℝ)
  set y := Real.log ((r * N : ℕ) : ℝ)
  have hx1 : 1 < x := one_lt_log_of_three_le hN
  have hy_eq : y = x + Real.log (r : ℝ) := log_mul_prime hN_pos.ne' hr
  have hxy : x < y := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hlogy_pos : 0 < Real.log y := Real.log_pos (hx1.trans hxy)
  have hlog_sub_ge : Real.log (r : ℝ) / y ≤ Real.log y - Real.log x := by
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hy_pos : 0 < y := hx_pos.trans hxy
    have hle := Real.log_le_sub_one_of_pos (_root_.div_pos hx_pos hy_pos)
    rw [Real.log_div hx_pos.ne' hy_pos.ne'] at hle
    have hfrac : 1 - x / y = Real.log (r : ℝ) / y := by
      rw [hy_eq]
      field_simp [hy_pos.ne']
      ring
    linarith
  have hll_lower : 1 + Real.log (r : ℝ) / (y * Real.log x) ≤ Real.log y / Real.log x := by
    have h1 : Real.log y / Real.log x = 1 + (Real.log y - Real.log x) / Real.log x := by
      field_simp [hlogx_pos.ne']
      ring
    rw [h1, ← div_div]
    linarith [div_le_div_of_nonneg_right hlog_sub_ge hlogx_pos.le]
  have hy_le_p : y ≤ (p : ℝ) := hca1.2.2
  have hlogx_lt_logp : Real.log x < Real.log (p : ℝ) :=
    (Real.log_lt_log (zero_lt_one.trans hx1) hxy).trans_le
      (Real.log_le_log (zero_lt_one.trans (hx1.trans hxy)) hy_le_p)
  have hden_lt : y * Real.log x < (p : ℝ) * Real.log (p : ℝ) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hlogx_lt_logp (zero_lt_one.trans (hx1.trans hxy)))
      (mul_le_mul_of_nonneg_right hy_le_p hlogp_pos.le)
  have hmid_lt : Real.log (r : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) <
      Real.log (r : ℝ) / (y * Real.log x) :=
    div_lt_div_of_pos_left hlogr_pos (mul_pos (zero_lt_one.trans (hx1.trans hxy)) hlogx_pos) hden_lt
  have hratio_lt : ((r * N).abundancyIndex : ℝ) / (N.abundancyIndex : ℝ) <
      Real.log y / Real.log x := by linarith
  rw [robinQuotient, robinQuotient]
  change ((r * N).abundancyIndex : ℝ) / Real.log y < (N.abundancyIndex : ℝ) / Real.log x
  rw [div_lt_div_iff₀ hlogy_pos hlogx_pos]
  have hcross := (div_lt_div_iff₀ hIN_pos hlogx_pos).mp hratio_lt
  linarith

end NextPrimeAndWuClasses

end Nat

namespace Set

section StrictRecords

variable {α : Type*} [LinearOrder α]

/-- The set of strict records of a sequence `f : ℕ → α` restricted to `S : Set ℕ`:
elements `n ∈ S` strictly exceeding all earlier values `f m` (`m ∈ S`, `m < n`). -/
def strictRecords (f : ℕ → α) (S : Set ℕ) : Set ℕ :=
  {n ∈ S | ∀ m ∈ S, m < n → f m < f n}

/-- Membership characterization of `Set.strictRecords`. -/
@[grind =]
theorem mem_strictRecords_iff {f : ℕ → α} {S : Set ℕ} {n : ℕ} :
    n ∈ strictRecords f S ↔ n ∈ S ∧ ∀ m ∈ S, m < n → f m < f n := Iff.rfl

/-- Strict records form a subset of `S`. -/
theorem strictRecords_subset (f : ℕ → α) (S : Set ℕ) : strictRecords f S ⊆ S :=
  fun _ hn ↦ hn.1

@[simp] theorem strictRecords_empty (f : ℕ → α) : strictRecords f ∅ = ∅ := by
  ext n; simp [strictRecords]

/-- A function `f` is strictly increasing on `strictRecords f S`. -/
theorem strictRecords_mono_on (f : ℕ → α) (S : Set ℕ) : StrictMonoOn f (strictRecords f S) :=
  fun _ hm _ hn hmn ↦ hn.2 _ hm.1 hmn

/-- Every `n ∈ S` is dominated by some strict record `k ∈ strictRecords f S` with `k ≤ n` and
`f n ≤ f k`. -/
theorem exists_strictRecords_le_and_le {f : ℕ → α} {S : Set ℕ} {n : ℕ} (hn : n ∈ S) :
    ∃ k ∈ strictRecords f S, k ≤ n ∧ f n ≤ f k := by
  classical
  set A : Finset ℕ := (Finset.Iic n).filter (· ∈ S)
  have hnA : n ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, hn⟩
  obtain ⟨k₀, hk₀A, hk₀_max⟩ := Finset.exists_max_image A f ⟨n, hnA⟩
  have hex : ∃ k : ℕ, k ∈ S ∧ k ≤ n ∧ f k = f k₀ :=
    ⟨k₀, (Finset.mem_filter.mp hk₀A).2, Finset.mem_Iic.mp (Finset.mem_filter.mp hk₀A).1, rfl⟩
  set k := Nat.find hex
  obtain ⟨hkS, hkn, hfk⟩ := Nat.find_spec hex
  refine ⟨k, ⟨hkS, fun m hmS hmk ↦ ?_⟩, hkn, ?_⟩
  · have hmA : m ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hmk.le.trans hkn), hmS⟩
    have hle : f m ≤ f k := hfk ▸ hk₀_max m hmA
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    exact Nat.find_min hex hmk ⟨hmS, hmk.le.trans hkn, heq.trans hfk⟩
  · exact hfk ▸ hk₀_max n hnA

/-- A strict upper bound `f n < c` holds on all of `S` iff it holds on `strictRecords f S`. -/
theorem forall_lt_iff_forall_strictRecords_lt (f : ℕ → α) (S : Set ℕ) (c : α) :
    (∀ n ∈ S, f n < c) ↔ (∀ n ∈ strictRecords f S, f n < c) := by
  constructor
  · exact fun h n hn ↦ h n hn.1
  · intro h n hn
    obtain ⟨k, hk, _, hle⟩ := exists_strictRecords_le_and_le (f := f) hn
    exact lt_of_le_of_lt hle (h k hk)

/-- A non-strict upper bound `f n ≤ c` holds on all of `S` iff it holds on `strictRecords f S`. -/
theorem forall_le_iff_forall_strictRecords_le (f : ℕ → α) (S : Set ℕ) (c : α) :
    (∀ n ∈ S, f n ≤ c) ↔ (∀ n ∈ strictRecords f S, f n ≤ c) := by
  constructor
  · exact fun h n hn ↦ h n hn.1
  · intro h n hn
    obtain ⟨k, hk, _, hle⟩ := exists_strictRecords_le_and_le (f := f) hn
    exact hle.trans (h k hk)

/-- Existence of a threshold violation `c ≤ f n` on `S` is equivalent to existence on
`strictRecords f S`. -/
theorem exists_ge_iff_exists_strictRecords_ge (f : ℕ → α) (S : Set ℕ) (c : α) :
    (∃ n ∈ S, c ≤ f n) ↔ (∃ n ∈ strictRecords f S, c ≤ f n) := by
  have h := (forall_lt_iff_forall_strictRecords_lt f S c).not
  push Not at h
  exact h

/-- Taking strict records is idempotent:
`strictRecords f (strictRecords f S) = strictRecords f S`. -/
theorem strictRecords_idempotent (f : ℕ → α) (S : Set ℕ) :
    strictRecords f (strictRecords f S) = strictRecords f S := by
  refine Subset.antisymm (strictRecords_subset f _) fun n hn ↦ ?_
  exact ⟨hn, fun m hm hmn ↦ hn.2 m hm.1 hmn⟩

/-- `strictRecords f S = S` iff `f` is strictly increasing on `S`. -/
theorem strictRecords_eq_iff_strictMonoOn (f : ℕ → α) (S : Set ℕ) :
    strictRecords f S = S ↔ StrictMonoOn f S := by
  constructor
  · intro heq
    rw [← heq]
    exact strictRecords_mono_on f S
  · intro hmono
    refine Subset.antisymm (strictRecords_subset f S) fun n hn ↦ ?_
    exact ⟨hn, fun m hm hmn ↦ hmono hm hn hmn⟩

/-- If `f` is unbounded above on `S`, then `strictRecords f S` is infinite. -/
theorem strictRecords_infinite_of_unbounded [Nonempty α] {f : ℕ → α} {S : Set ℕ}
    (hunb : ∀ M : α, ∃ n ∈ S, M < f n) :
    (strictRecords f S).Infinite := by
  classical
  refine infinite_of_forall_exists_gt fun B ↦ ?_
  set A : Finset ℕ := (Finset.Iic B).filter (· ∈ S)
  by_cases hA : A.Nonempty
  · obtain ⟨m₀, _, hm₀_max⟩ := Finset.exists_max_image A f hA
    obtain ⟨n, hnS, hlt⟩ := hunb (f m₀)
    obtain ⟨k, hk, _, hle⟩ := exists_strictRecords_le_and_le (f := f) hnS
    refine ⟨k, hk, ?_⟩
    by_contra hB
    have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (le_of_not_gt hB), hk.1⟩
    exact (hlt.trans_le hle).not_ge (hm₀_max k hkA)
  · obtain ⟨M⟩ := ‹Nonempty α›
    obtain ⟨n, hnS, _⟩ := hunb M
    obtain ⟨k, hk, _, _⟩ := exists_strictRecords_le_and_le (f := f) hnS
    refine ⟨k, hk, ?_⟩
    by_contra hB
    exact hA ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (le_of_not_gt hB), hk.1⟩⟩

/-- **Single-reduction sufficiency criterion**: if `T ⊆ S` and every `n ∈ S` either satisfies
`f n < c` or is dominated (`f n ≤ f k`) by some retained member `k ∈ T`, then testing `f < c`
on `T` is equivalent to testing `f < c` on all of `S`. -/
theorem forall_lt_iff_forall_subset_lt_of_dom {f : ℕ → α} {S T : Set ℕ} {c : α} (hTS : T ⊆ S)
    (hdom : ∀ n ∈ S, f n < c ∨ ∃ k ∈ T, f n ≤ f k) :
    (∀ n ∈ S, f n < c) ↔ (∀ n ∈ T, f n < c) := by
  constructor
  · exact fun h n hn ↦ h n (hTS hn)
  · intro h n hn
    rcases hdom n hn with hlt | ⟨k, hkT, hle⟩
    · exact hlt
    · exact lt_of_le_of_lt hle (h k hkT)

end StrictRecords

end Set
