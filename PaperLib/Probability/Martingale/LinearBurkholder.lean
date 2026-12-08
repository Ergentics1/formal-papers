module

public import PaperLib.Probability.Martingale.Transform.Basic

import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Linear-in-$p$ Upper Burkholder Inequality for Discrete-Time Martingales ($p \ge 2$)

This module establishes the discrete-time upper Burkholder moment inequality with explicit linear
growth $O(p)$ in the exponent $p \ge 2$ for real-valued martingales $M : \mathbb{N} \to \Omega \to
\mathbb{R}$ on a finite measure space, together with maximal, general-initial-value, and fair-coin
witnesses:

* **Terminal-value linear Burkholder inequality** (`2 ≤ p`): for every real martingale $M$ with
  $M_0 = 0$ $\mu$-a.e. and $[M]_N^{p/2} \in L^1(\mu)$,
  `MeasureTheory.Martingale.integral_abs_rpow_le_linear_mul_quadraticVariation` proves
  $\int_\Omega |M_N|^p \, d\mu \le (4 p)^p \int_\Omega [M]_N^{p/2} \, d\mu$, and
  `MeasureTheory.Martingale.rpow_integral_abs_rpow_le_linear_mul_quadraticVariation` gives the
  $L^p$-norm form $\|M_N\|_{L^p(\mu)} \le 4 p \|[M]_N^{1/2}\|_{L^p(\mu)}$. For $p > 2$, the proof
  expands $|M_{k+1}|^p - |M_k|^p$ to second order via the mean-value remainder of $|x|^p$, kills
  the first-order martingale term by orthogonality, decouples $(|M_k| + |\Delta_k|)^{p-2}$ with
  sharp factor $\exp(1)$, and closes via Hölder's inequality and Doob's $L^p$ maximal inequality
  from `PaperLib.Probability.Martingale.ConvexComposition`.
* **Maximal and general-initial corollaries**: Doob's $L^p$ maximal inequality gives constant
  $(8 p)^p$ (resp. $8 p$ in $L^p$ norm) for $\sup_{k \le N} |M_k|$, and Minkowski's inequality gives
  general-initial bounds without $M_0 =_{\text{a.e.}} 0$.
* **Witnesses on `Bool`**: `MeasureTheory.exists_nontrivial_martingale_linear_burkholder` verifies
  strict non-vacuity on `fairCoinWalk` at $p = 3, N = 2$, and
  `MeasureTheory.exists_nonzero_initial_not_linear_burkholder` shows sharpness of
  $M_0 =_{\text{a.e.}} 0$.

## Main declarations

* `MeasureTheory.Martingale.integral_abs_rpow_le_linear_mul_quadraticVariation`,
  `MeasureTheory.Martingale.rpow_integral_abs_rpow_le_linear_mul_quadraticVariation`,
  `MeasureTheory.Martingale.integral_partialSups_abs_rpow_le_linear_mul_quadraticVariation`,
  `MeasureTheory.Martingale.rpow_integral_partialSups_abs_rpow_le_linear_mul_quadraticVariation`.
* `Martingale.rpow_integral_abs_rpow_le_add_linear_mul_quadraticVariation`,
  `Martingale.integral_abs_rpow_le_add_linear_mul_quadraticVariation`,
  `Martingale.rpow_integral_partialSups_abs_rpow_le_add_linear_mul_quadraticVariation`,
  `Martingale.integral_partialSups_abs_rpow_le_add_linear_mul_quadraticVariation`.
* `MeasureTheory.exists_nontrivial_martingale_linear_burkholder`,
  `MeasureTheory.exists_nonzero_initial_not_linear_burkholder`.
-/

public section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### Analytic Taylor remainder and elementary real-power bounds -/

section AnalyticHelpers

private noncomputable def absPowDeriv (p x : ℝ) : ℝ :=
  if 0 < x then p * x ^ (p - 1)
  else if x < 0 then -(p * (-x) ^ (p - 1))
  else 0

private lemma abs_absPowDeriv {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |absPowDeriv p x| = p * |x| ^ (p - 1) := by
  have hp0 : 0 ≤ p := by linarith
  have hpm1 : p - 1 ≠ 0 := by linarith
  dsimp only [absPowDeriv]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [hx.not_gt, hx, ↓reduceIte, abs_neg, abs_of_neg hx]
    exact abs_of_nonneg (mul_nonneg hp0 (Real.rpow_nonneg (neg_pos.mpr hx).le _))
  · simp [hpm1]
  · simp only [hx, ↓reduceIte, abs_of_pos hx]
    exact abs_of_nonneg (mul_nonneg hp0 (Real.rpow_nonneg hx.le _))

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (absPowDeriv p x) x := by
  have hp0 : p ≠ 0 := by linarith
  have hpm1 : p - 1 ≠ 0 := by linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 x] fun t : ℝ ↦ (-t) ^ p :=
      (eventually_lt_nhds hx).mono fun t ht ↦ by dsimp only; rw [abs_of_neg ht]
    have hd : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (p * (-x) ^ (p - 1) * (-1)) x := by
      simpa only [Function.comp_def] using
        ((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hx).ne')).comp x
          (hasDerivAt_id x).neg)
    have hval : p * (-x) ^ (p - 1) * (-1) = absPowDeriv p x := by
      simp [absPowDeriv, hx.not_gt, hx]
    exact (hd.congr_of_eventuallyEq hev).congr_deriv hval
  · rw [hasDerivAt_iff_tendsto_slope]
    have hslope : slope (fun t : ℝ ↦ |t| ^ p) 0 =ᶠ[𝓝[≠] (0 : ℝ)]
        fun t : ℝ ↦ |t| ^ (p - 1) * (if 0 < t then (1 : ℝ) else -1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := mem_compl_singleton_iff.mp ht
      rw [slope_def_field, abs_zero, Real.zero_rpow hp0, sub_zero, sub_zero]
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · simp only [ht_neg.not_gt, ↓reduceIte, mul_neg_one, abs_of_neg ht_neg]
        rw [div_eq_mul_inv, show t⁻¹ = -((-t)⁻¹) by rw [neg_inv, neg_neg], mul_neg]
        congr 1
        rw [← div_eq_mul_inv, ← Real.rpow_sub_one (neg_pos.mpr ht_neg).ne']
      · simp only [ht_pos, ↓reduceIte, mul_one, abs_of_pos ht_pos]
        rw [← Real.rpow_sub_one ht_pos.ne']
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1) * (if 0 < t then (1 : ℝ) else -1))
        (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hnorm : (fun t : ℝ ↦ ‖|t| ^ (p - 1) * (if 0 < t then (1 : ℝ) else -1)‖) =
          fun t ↦ |t| ^ (p - 1) := by
        ext t
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
        split_ifs <;> simp
      rw [hnorm]
      have hc : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      simpa [Real.zero_rpow hpm1] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [absPowDeriv] using htend.congr' hslope.symm
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ p :=
      (eventually_gt_nhds hx).mono fun t ht ↦ by dsimp only; rw [abs_of_pos ht]
    have hd := Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := p)
    have hval : p * x ^ (p - 1) = absPowDeriv p x := by simp [absPowDeriv, hx]
    exact (hd.congr_of_eventuallyEq hev).congr_deriv hval

private lemma hasDerivAt_absPowDeriv {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (absPowDeriv p) (p * (p - 1) * |x| ^ (p - 2)) x := by
  have hpm2 : p - 2 ≠ 0 := by linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : absPowDeriv p =ᶠ[𝓝 x] fun t : ℝ ↦ -(p * (-t) ^ (p - 1)) :=
      (eventually_lt_nhds hx).mono fun t ht ↦ by simp [absPowDeriv, ht.not_gt, ht]
    have hd : HasDerivAt (fun t : ℝ ↦ -(p * (-t) ^ (p - 1)))
        (-(p * ((p - 1) * (-x) ^ (p - 1 - 1) * (-1)))) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ p * (-t) ^ (p - 1))
          (p * ((p - 1) * (-x) ^ (p - 1 - 1) * (-1))) x := by
        simpa only [Function.comp_def] using
          ((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hx).ne')).comp x
            (hasDerivAt_id x).neg).const_mul p
      exact h1.fun_neg
    have hval : -(p * ((p - 1) * (-x) ^ (p - 1 - 1) * (-1))) =
        p * (p - 1) * |x| ^ (p - 2) := by
      rw [abs_of_neg hx, show p - 1 - 1 = p - 2 by ring]; ring
    exact (hd.congr_of_eventuallyEq hev).congr_deriv hval
  · rw [hasDerivAt_iff_tendsto_slope]
    have hslope : slope (absPowDeriv p) 0 =ᶠ[𝓝[≠] (0 : ℝ)]
        fun t : ℝ ↦ p * |t| ^ (p - 2) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := mem_compl_singleton_iff.mp ht
      rw [slope_def_field, show absPowDeriv p 0 = 0 by simp [absPowDeriv], sub_zero, sub_zero]
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · simp only [absPowDeriv, ht_neg.not_gt, ht_neg, ↓reduceIte, abs_of_neg ht_neg]
        rw [show -(p * (-t) ^ (p - 1)) / t = p * (-t) ^ (p - 1) / (-t) by field_simp [ht_ne],
          mul_div_assoc, ← Real.rpow_sub_one (neg_pos.mpr ht_neg).ne',
          show p - 1 - 1 = p - 2 by ring]
      · simp only [absPowDeriv, ht_pos, ↓reduceIte, abs_of_pos ht_pos]
        rw [mul_div_assoc, ← Real.rpow_sub_one ht_pos.ne', show p - 1 - 1 = p - 2 by ring]
    have hc : Continuous (fun t : ℝ ↦ p * |t| ^ (p - 2)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    have htend : Tendsto (fun t : ℝ ↦ p * |t| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hpm2] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [abs_zero, Real.zero_rpow hpm2] using htend.congr' hslope.symm
  · have hev : absPowDeriv p =ᶠ[𝓝 x] fun t : ℝ ↦ p * t ^ (p - 1) :=
      (eventually_gt_nhds hx).mono fun t ht ↦ by simp [absPowDeriv, ht]
    have hd : HasDerivAt (fun t : ℝ ↦ p * t ^ (p - 1)) (p * ((p - 1) * x ^ (p - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul p
    have hval : p * ((p - 1) * x ^ (p - 1 - 1)) = p * (p - 1) * |x| ^ (p - 2) := by
      rw [abs_of_pos hx, show p - 1 - 1 = p - 2 by ring]; ring
    exact (hd.congr_of_eventuallyEq hev).congr_deriv hval

private lemma measurable_absPowDeriv {p : ℝ} (hp : 2 < p) : Measurable (absPowDeriv p) :=
  (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_absPowDeriv hp x).continuousAt).measurable

private lemma abs_add_rpow_sub_le_quadratic {p : ℝ} (hp : 2 < p) (x d : ℝ) :
    |x + d| ^ p - |x| ^ p - absPowDeriv p x * d ≤
      (1 / 2 : ℝ) * p * (p - 1) * (|x| + |d|) ^ (p - 2) * d ^ 2 := by
  have hp1 : 1 < p := by linarith
  rcases eq_or_ne d 0 with rfl | hd
  · simp [add_zero, sub_self, mul_zero]
  let f : ℝ → ℝ := fun t ↦ |x + t * d| ^ p - |x| ^ p - t * (absPowDeriv p x * d)
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2
  have hf_deriv : ∀ t : ℝ,
      HasDerivAt f ((absPowDeriv p (x + t * d) - absPowDeriv p x) * d) t := fun t ↦ by
    have ha : HasDerivAt (fun s ↦ x + s * d) d t := by
      have h0 : HasDerivAt (fun s ↦ x + s * d) (0 + 1 * d) t :=
        (hasDerivAt_const t x).fun_add ((hasDerivAt_id t).mul_const d)
      simpa using h0
    have h1 : HasDerivAt (fun s ↦ |x + s * d| ^ p) (absPowDeriv p (x + t * d) * d) t := by
      simpa only [Function.comp_def] using (hasDerivAt_abs_rpow hp1 (x + t * d)).comp t ha
    have h2 : HasDerivAt (fun s ↦ |x| ^ p + s * (absPowDeriv p x * d))
        (0 + 1 * (absPowDeriv p x * d)) t :=
      (hasDerivAt_const t (|x| ^ p)).fun_add ((hasDerivAt_id t).mul_const _)
    have hsub := h1.fun_sub h2
    refine (hsub.congr_of_eventuallyEq (.of_forall fun s ↦ by dsimp only [f]; ring)).congr_deriv ?_
    ring
  have hg_deriv : ∀ t : ℝ, HasDerivAt g t t := fun t ↦ by
    simpa [g] using ((hasDerivAt_pow 2 t).div_const 2)
  have hf_cont : ContinuousOn f (Icc 0 1) := fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Icc 0 1) := fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f _ zero_lt_one hf_cont
    (fun t _ ↦ hf_deriv t) g _ hg_cont (fun t _ ↦ hg_deriv t)
  have hc_pos : 0 < c := hc.1
  have hcd_ne : c * d ≠ 0 := mul_ne_zero hc_pos.ne' hd
  have hslope_phi' : ∃ ξ : ℝ, |ξ| ≤ |x| + |d| ∧
      absPowDeriv p (x + c * d) - absPowDeriv p x = p * (p - 1) * |ξ| ^ (p - 2) * (c * d) := by
    have hcont' : Continuous (absPowDeriv p) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_absPowDeriv hp t).continuousAt
    rcases lt_or_gt_of_ne hcd_ne with hneg | hpos
    · have hlt : x + c * d < x := by linarith
      obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (absPowDeriv p) _ hlt hcont'.continuousOn
        fun t _ ↦ hasDerivAt_absPowDeriv hp t
      refine ⟨ξ, ?_, ?_⟩
      · have hξ_abs : |ξ| ≤ max |x + c * d| |x| := by
          rw [abs_le]
          constructor <;> linarith [hξ.1, hξ.2, neg_abs_le (x + c * d), neg_abs_le x,
            le_abs_self (x + c * d), le_abs_self x, le_max_left |x + c * d| |x|,
            le_max_right |x + c * d| |x|]
        refine hξ_abs.trans (max_le ?_ (le_add_of_nonneg_right (abs_nonneg d)))
        calc |x + c * d| ≤ |x| + |c * d| := abs_add_le _ _
          _ = |x| + c * |d| := by rw [abs_mul, abs_of_pos hc_pos]
          _ ≤ |x| + 1 * |d| := by gcongr; exact hc.2.le
          _ = |x| + |d| := by ring
      · have hne : x - (x + c * d) ≠ 0 := by linarith
        rw [eq_div_iff hne, show x - (x + c * d) = -(c * d) by ring] at hEq
        linarith
    · have hlt : x < x + c * d := by linarith
      obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (absPowDeriv p) _ hlt hcont'.continuousOn
        fun t _ ↦ hasDerivAt_absPowDeriv hp t
      refine ⟨ξ, ?_, ?_⟩
      · have hξ_abs : |ξ| ≤ max |x| |x + c * d| := by
          rw [abs_le]
          constructor <;> linarith [hξ.1, hξ.2, neg_abs_le (x + c * d), neg_abs_le x,
            le_abs_self (x + c * d), le_abs_self x, le_max_left |x| |x + c * d|,
            le_max_right |x| |x + c * d|]
        refine hξ_abs.trans (max_le (le_add_of_nonneg_right (abs_nonneg d)) ?_)
        calc |x + c * d| ≤ |x| + |c * d| := abs_add_le _ _
          _ = |x| + c * |d| := by rw [abs_mul, abs_of_pos hc_pos]
          _ ≤ |x| + 1 * |d| := by gcongr; exact hc.2.le
          _ = |x| + |d| := by ring
      · have hne : x + c * d - x ≠ 0 := by linarith
        rw [eq_div_iff hne, show x + c * d - x = c * d by ring] at hEq
        linarith
  obtain ⟨ξ, hξ_le, hdiff⟩ := hslope_phi'
  have hg10 : g 1 - g 0 = 1 / 2 := by norm_num [g]
  have hf0 : f 0 = 0 := by simp [f]
  rw [hg10, hf0, sub_zero, hdiff] at hratio
  have hf1_eq : f 1 = (1 / 2 : ℝ) * p * (p - 1) * |ξ| ^ (p - 2) * d ^ 2 :=
    mul_left_cancel₀ hc_pos.ne' (by linear_combination -hratio)
  have hf1_val : f 1 = |x + d| ^ p - |x| ^ p - absPowDeriv p x * d := by simp [f]
  rw [← hf1_val, hf1_eq]
  have hpow : |ξ| ^ (p - 2) ≤ (|x| + |d|) ^ (p - 2) :=
    Real.rpow_le_rpow (abs_nonneg ξ) hξ_le (by linarith)
  have hpref : 0 ≤ (1 / 2 : ℝ) * p * (p - 1) := by positivity
  calc (1 / 2 : ℝ) * p * (p - 1) * |ξ| ^ (p - 2) * d ^ 2
      ≤ (1 / 2 : ℝ) * p * (p - 1) * (|x| + |d|) ^ (p - 2) * d ^ 2 := by
        gcongr

private lemma add_rpow_le_exp_mul_add_const_mul {q a b : ℝ} (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ q ≤ Real.exp 1 * a ^ q + (q + 1) ^ q * b ^ q := by
  by_cases h : q * b ≤ a
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb0 : b = 0 := by nlinarith
      subst hb0; simp [Real.zero_rpow hq.ne']
    · have hba : b / a ≤ 1 / q := (div_le_div_iff₀ ha_pos hq).mpr (by linarith)
      have hexp1 : 1 + b / a ≤ Real.exp (1 / q) := by
        linarith [Real.add_one_le_exp (1 / q)]
      have hpow := Real.rpow_le_rpow (by positivity) hexp1 hq.le
      rw [← Real.exp_mul, one_div_mul_cancel hq.ne'] at hpow
      have h1 : (a + b) ^ q ≤ Real.exp 1 * a ^ q := by
        calc (a + b) ^ q = ((1 + b / a) * a) ^ q := by
              congr 1; field_simp [ha_pos.ne']
          _ = (1 + b / a) ^ q * a ^ q := Real.mul_rpow (by positivity) ha
          _ ≤ Real.exp 1 * a ^ q := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ha q)
      linarith [mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ q + 1) q)
        (Real.rpow_nonneg hb q)]
  · have hlt : a < q * b := not_le.mp h
    have hpow : (a + b) ^ q ≤ ((q + 1) * b) ^ q :=
      Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hq.le
    rw [Real.mul_rpow (by linarith) hb] at hpow
    linarith [mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg ha q)]

private lemma div_sub_one_rpow_le_exp {p : ℝ} (hp : 2 < p) :
    (p / (p - 1)) ^ (p - 2) ≤ Real.exp 1 := by
  have hp1 : 0 < p - 1 := by linarith
  have hrew : p / (p - 1) = 1 / (p - 1) + 1 := by field_simp [hp1.ne']; ring
  have h1 : p / (p - 1) ≤ Real.exp (1 / (p - 1)) := by
    rw [hrew]; exact Real.add_one_le_exp _
  have hpow := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ p - 2)
  rw [← Real.exp_mul] at hpow
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  rw [one_div_mul_eq_div, div_le_one hp1]
  linarith

private lemma add_rpow_le_two_rpow_mul {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconv
  have h2pos : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos p
  have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne',
    show (2 : ℝ) ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) = 2 ^ (p - 1) * (a ^ p + b ^ p) by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring] at hmul
  exact hmul

end AnalyticHelpers

/-! ### Horizon stopping and $L^p$ integrability from $[M]_N^{p/2} \in L^1(\mu)$ -/

section StoppedProcessHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma martingale_stopped_sub_zero [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (N : ℕ) :
    Martingale (fun n ω ↦ M (min n N) ω - M 0 ω) ℱ μ := by
  refine Martingale.sub ⟨fun n ↦ (hM.stronglyMeasurable (min n N)).mono (ℱ.mono (min_le_left n N)),
    fun s t hst ↦ ?_⟩ ⟨fun n ↦ (hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le n)),
      fun s _ _ ↦ (condExp_of_stronglyMeasurable (ℱ.le s)
        ((hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le s))) (hM.integrable 0)).eventuallyEq⟩
  dsimp only
  by_cases hs : s ≤ N
  · rw [min_eq_left hs]; exact hM.condExp_ae_eq (le_min hst hs)
  · have hN : N < s := not_le.mp hs
    rw [min_eq_right hN.le, min_eq_right (hN.le.trans hst)]
    exact (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hM.stronglyMeasurable N).mono (ℱ.mono hN.le)) (hM.integrable N)).eventuallyEq

private lemma quadraticVariation_stopped_sub_zero (M : ℕ → Ω → ℝ) (N : ℕ) {n : ℕ} (hn : n ≤ N)
    (ω : Ω) :
    quadraticVariation (fun k ω' ↦ M (min k N) ω' - M 0 ω') n ω = quadraticVariation M n ω := by
  simp only [quadraticVariation_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k + 1 ≤ N := (Finset.mem_range.mp hk).trans_le hn
  rw [min_eq_left hkN, min_eq_left (Nat.le_of_succ_le hkN), sub_sub_sub_cancel_right]

private lemma abs_sub_le_sqrt_quadraticVariation (M : ℕ → Ω → ℝ) {k N : ℕ} (hk : k < N) (ω : Ω) :
    |M (k + 1) ω - M k ω| ≤ Real.sqrt (quadraticVariation M N ω) := by
  rw [← Real.sqrt_sq (abs_nonneg _), quadraticVariation_def]
  exact Real.sqrt_le_sqrt (by
    simpa only [Real.norm_eq_abs] using
      Finset.single_le_sum (f := fun j ↦ ‖M (j + 1) ω - M j ω‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hk))

private lemma abs_stopped_le_mul_sqrt_quadraticVariation (M : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω)
    (hM0 : M 0 ω = 0) (k : ℕ) :
    |M (min k N) ω| ≤ (N : ℝ) * Real.sqrt (quadraticVariation M N ω) := by
  rw [show M (min k N) ω = ∑ j ∈ Finset.range (min k N), (M (j + 1) ω - M j ω) by
    rw [Finset.sum_range_sub (fun j ↦ M j ω) (min k N), hM0, sub_zero]]
  have hsum := Finset.sum_le_sum fun j (hj : j ∈ Finset.range (min k N)) ↦
    abs_sub_le_sqrt_quadraticVariation M
      ((Finset.mem_range.mp hj).trans_le (min_le_right k N)) ω
  have hcard : ((min k N : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (min_le_right k N)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans ?_)
  simpa using mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _)

private lemma sqrt_quadraticVariation_rpow_eq (M : ℕ → Ω → ℝ) (N : ℕ) (p : ℝ) (ω : Ω) :
    Real.sqrt (quadraticVariation M N ω) ^ p = quadraticVariation M N ω ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (quadraticVariation_nonneg M N ω)]; congr 1; ring

private lemma memLp_sqrt_quadraticVariation {M : ℕ → Ω → ℝ} {p : ℝ}
    (hM : Martingale M ℱ μ) (hp : 1 ≤ p) (N : ℕ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    MemLp (fun ω ↦ Real.sqrt (quadraticVariation M N ω)) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (integrable_norm_rpow_iff (Real.continuous_sqrt.comp_stronglyMeasurable
    ((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N))).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  exact hquad.congr (.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), sqrt_quadraticVariation_rpow_eq])

private lemma memLp_of_stopped_zero {M : ℕ → Ω → ℝ} {p : ℝ}
    (hM : Martingale M ℱ μ) (hM0 : ∀ ω, M 0 ω = 0) (N : ℕ) (hstop : ∀ n, M n = M (min n N))
    (hp : 1 ≤ p) (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ)
    (k : ℕ) : MemLp (M k) (ENNReal.ofReal p) μ :=
  ((memLp_sqrt_quadraticVariation hM hp N hquad).const_mul (N : ℝ)).mono'
    ((hM.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, congrFun (hstop k) ω]
      exact abs_stopped_le_mul_sqrt_quadraticVariation M N ω (hM0 ω) k)

private lemma eLpNorm_ofReal_toReal_rpow {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p = ∫ ω, |f ω| ^ p ∂μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hint := (integrable_norm_rpow_iff hf.aestronglyMeasurable hp0 hp_top).mpr hf
  rw [ENNReal.toReal_ofReal hp.le] at hint
  have heq : (∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ ω, |f ω| ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (hint.congr (.of_forall fun ω ↦ by simp only [Real.norm_eq_abs]))
      (.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [heq, ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)]

private def stoppedSubZero (M : ℕ → Ω → ℝ) (N n : ℕ) (ω : Ω) : ℝ :=
  M (min n N) ω - M 0 ω

private lemma stoppedSubZero_zero (M : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    stoppedSubZero M N 0 ω = 0 := by
  simp [stoppedSubZero]

private lemma stoppedSubZero_min (M : ℕ → Ω → ℝ) (N n : ℕ) :
    stoppedSubZero M N n = stoppedSubZero M N (min n N) := by
  ext ω; simp [stoppedSubZero]

private lemma martingale_stoppedSubZero [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (N : ℕ) :
    Martingale (stoppedSubZero M N) ℱ μ :=
  martingale_stopped_sub_zero hM N

private lemma quadraticVariation_stoppedSubZero (M : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    quadraticVariation (stoppedSubZero M N) N ω = quadraticVariation M N ω :=
  quadraticVariation_stopped_sub_zero M N le_rfl ω

private lemma integrable_quadraticVariation_stoppedSubZero {M : ℕ → Ω → ℝ} {p : ℝ} (N : ℕ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    Integrable (fun ω ↦ quadraticVariation (stoppedSubZero M N) N ω ^ (p / 2)) μ :=
  hquad.congr (.of_forall fun ω ↦ by
    dsimp only; rw [quadraticVariation_stoppedSubZero M N ω])

private lemma memLp_stoppedSubZero [SigmaFiniteFiltration μ ℱ] {M : ℕ → Ω → ℝ} {p : ℝ}
    (hM : Martingale M ℱ μ) (hp : 1 ≤ p) (N : ℕ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ)
    (k : ℕ) : MemLp (stoppedSubZero M N k) (ENNReal.ofReal p) μ :=
  memLp_of_stopped_zero (martingale_stoppedSubZero hM N) (stoppedSubZero_zero M N) N
    (stoppedSubZero_min M N) hp (integrable_quadraticVariation_stoppedSubZero N hquad) k

private lemma memLp_zero_of_integrable_abs_rpow {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {p : ℝ} (hp : 0 < p) (hM0_int : Integrable (fun ω ↦ |M 0 ω| ^ p) μ) :
    MemLp (M 0) (ENNReal.ofReal p) μ :=
  (integrable_norm_rpow_iff ((hM.stronglyMeasurable 0).mono (ℱ.le 0)).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mp (by
      rw [ENNReal.toReal_ofReal hp.le]
      exact hM0_int.congr (.of_forall fun ω ↦ by simp only [Real.norm_eq_abs]))

private lemma integrable_rpow_of_memLp_nonneg {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hf_nn : ∀ ω, 0 ≤ f ω) :
    Integrable (fun ω ↦ f ω ^ p) μ := by
  have h := (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mpr hf
  rw [ENNReal.toReal_ofReal hp.le] at h
  exact h.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hf_nn ω)])

private lemma eLpNorm_ofReal_toReal_eq_rpow_integral {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) := by
  rw [← eLpNorm_ofReal_toReal_rpow hp hf, ← Real.rpow_mul ENNReal.toReal_nonneg,
    mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma rpow_integral_abs_add_le_of_memLp {f g : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    (∫ ω, |f ω + g ω| ^ p ∂μ) ^ (1 / p) ≤
      (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) + (∫ ω, |g ω| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have htoReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) (eLpNorm_add_le hp1_enn)
  rw [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top,
    eLpNorm_ofReal_toReal_eq_rpow_integral hp0 (hf.add hg),
    eLpNorm_ofReal_toReal_eq_rpow_integral hp0 hf,
    eLpNorm_ofReal_toReal_eq_rpow_integral hp0 hg] at htoReal
  exact htoReal

end StoppedProcessHelpers

/-! ### Core case $p > 2$: second-order expansion and Doob closure -/

section CaseGtTwo

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma memLp_absPowDeriv_comp {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 2 < p)
    (hLp : ∀ k, MemLp (M k) (ENNReal.ofReal p) μ) (k : ℕ) :
    MemLp (fun ω ↦ absPowDeriv p (M k ω)) (ENNReal.ofReal (p / (p - 1))) μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hphi_sm : StronglyMeasurable[ℱ k] (fun ω ↦ absPowDeriv p (M k ω)) :=
    ((measurable_absPowDeriv hp).comp (hM.stronglyMeasurable k).measurable).stronglyMeasurable
  refine (integrable_norm_rpow_iff (hphi_sm.mono (ℱ.le k)).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hM_int := (integrable_norm_rpow_iff
    ((hM.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mpr (hLp k)
  rw [ENNReal.toReal_ofReal hp0.le] at hM_int
  refine (hM_int.const_mul (p ^ (p / (p - 1)))).mono'
    ((hphi_sm.mono (ℱ.le k)).measurable.norm.pow_const _).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  have hpow_eq : |absPowDeriv p (M k ω)| ^ (p / (p - 1)) =
      p ^ (p / (p - 1)) * ‖M k ω‖ ^ p := by
    rw [abs_absPowDeriv hp1 (M k ω), Real.mul_rpow hp0.le (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), Real.norm_eq_abs,
      show (p - 1) * (p / (p - 1)) = p by field_simp [hpm1.ne']]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs, hpow_eq]

private lemma integrable_absPowDeriv_mul_increment {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {p : ℝ} (hp : 2 < p) (hLp : ∀ k, MemLp (M k) (ENNReal.ofReal p) μ) (k : ℕ) :
    Integrable (fun ω ↦ absPowDeriv p (M k ω) * (M (k + 1) ω - M k ω)) μ := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hconj : p.HolderConjugate (p / (p - 1)) :=
    Real.holderConjugate_iff.mpr ⟨by linarith, by field_simp [hp0.ne', hpm1.ne']; ring⟩
  have hconj_enn : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
    hconj.symm.ennrealOfReal
  have hd_Lp : MemLp (fun ω ↦ M (k + 1) ω - M k ω) (ENNReal.ofReal p) μ :=
    (hLp (k + 1)).sub (hLp k)
  exact ((memLp_absPowDeriv_comp hM hp hLp k).integrable_mul hd_Lp).congr
    (.of_forall fun ω ↦ rfl)

private lemma integral_absPowDeriv_mul_increment_eq_zero [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 2 < p)
    (hLp : ∀ k, MemLp (M k) (ENNReal.ofReal p) μ) (k : ℕ) :
    ∫ ω, absPowDeriv p (M k ω) * (M (k + 1) ω - M k ω) ∂μ = 0 := by
  have hphi_sm : StronglyMeasurable[ℱ k] (fun ω ↦ absPowDeriv p (M k ω)) :=
    ((measurable_absPowDeriv hp).comp (hM.stronglyMeasurable k).measurable).stronglyMeasurable
  have hint := integrable_absPowDeriv_mul_increment hM hp hLp k
  have hce_zero : μ[fun ω ↦ M (k + 1) ω - M k ω | ℱ k] =ᵐ[μ] 0 :=
    (condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)).trans (by
      filter_upwards [hM.condExp_ae_eq (Nat.le_succ k),
        (condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k)
          (hM.integrable k)).eventuallyEq] with ω h1 h2
      simp only [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self])
  have hint_pi : Integrable
      ((fun ω ↦ absPowDeriv p (M k ω)) * (fun ω ↦ M (k + 1) ω - M k ω)) μ := hint
  have hpull := condExp_mul_of_stronglyMeasurable_left (f := fun ω ↦ absPowDeriv p (M k ω))
    (g := fun ω ↦ M (k + 1) ω - M k ω) hphi_sm hint_pi
    ((hM.integrable (k + 1)).sub (hM.integrable k))
  have hrew : (fun ω' ↦ absPowDeriv p (M k ω') * (M (k + 1) ω' - M k ω')) =
      (fun ω' ↦ absPowDeriv p (M k ω')) * (fun ω' ↦ M (k + 1) ω' - M k ω') := rfl
  rw [← integral_condExp (ℱ.le k)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hpull, hce_zero] with ω hp_mul h0
  simp only [Pi.zero_apply] at h0
  rw [hrew]
  exact hp_mul.trans (by simp only [Pi.mul_apply, Pi.zero_apply, h0, mul_zero])

private lemma sum_rpow_le_quadraticVariation_rpow {p : ℝ} (hp : 2 ≤ p) (d : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, |d k| ^ p ≤ (∑ k ∈ Finset.range N, d k ^ 2) ^ (p / 2) := by
  set S : ℝ := ∑ k ∈ Finset.range N, d k ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpm2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hterm : ∀ k ∈ Finset.range N, |d k| ^ p ≤ S ^ ((p - 2) / 2) * d k ^ 2 := fun k hk ↦ by
    have hdk_le : d k ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun j ↦ d j ^ 2) (fun _ _ ↦ sq_nonneg _) hk
    have hpow : (d k ^ 2) ^ ((p - 2) / 2) ≤ S ^ ((p - 2) / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) hdk_le (by positivity)
    have hleft : |d k| ^ p = (d k ^ 2) ^ ((p - 2) / 2) * d k ^ 2 := by
      rcases eq_or_lt_of_le (abs_nonneg (d k)) with h0 | hpos
      · have hdk0 : d k = 0 := abs_eq_zero.mp h0.symm
        simp [hdk0, Real.zero_rpow (by linarith : p ≠ 0)]
      · rw [← sq_abs (d k), ← Real.rpow_natCast |d k| 2, ← Real.rpow_mul hpos.le,
          ← Real.rpow_add hpos]
        congr 1; push_cast; ring
    rw [hleft]
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  calc ∑ k ∈ Finset.range N, |d k| ^ p
      ≤ ∑ k ∈ Finset.range N, S ^ ((p - 2) / 2) * d k ^ 2 := Finset.sum_le_sum hterm
    _ = S ^ ((p - 2) / 2) * S := (Finset.mul_sum _ _ _).symm
    _ = S ^ (p / 2) := by
        rcases eq_or_lt_of_le hS_nn with h0 | hpos
        · rw [← h0, Real.zero_rpow (by linarith : p / 2 ≠ 0), mul_zero]
        · nth_rw 2 [← Real.rpow_one S]
          rw [← Real.rpow_add hpos]
          congr 1; ring

private lemma linear_burkholder_gt_two [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : ∀ ω, M 0 ω = 0)
    (N : ℕ) (hstop : ∀ n, M n = M (min n N)) {p : ℝ} (hp : 2 < p)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    ∫ ω, |M N ω| ^ p ∂μ ≤ (4 * p) ^ p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1
  have hpm2 : 0 < p - 2 := sub_pos.mpr hp
  have hLp : ∀ k, MemLp (M k) (ENNReal.ofReal p) μ :=
    fun k ↦ memLp_of_stopped_zero hM hM0 N hstop hp1 hquad k
  let U : Ω → ℝ := partialSups (fun k ω' ↦ |M k ω'|) N
  let V : Ω → ℝ := fun ω ↦ Real.sqrt (quadraticVariation M N ω)
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦
    (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (Nat.zero_le N) ω)
  have hV_nn : ∀ ω, 0 ≤ V ω := fun _ ↦ Real.sqrt_nonneg _
  have hV_Lp : MemLp V (ENNReal.ofReal p) μ := memLp_sqrt_quadraticVariation hM hp1 N hquad
  have hU_Lp : MemLp U (ENNReal.ofReal p) μ := by
    simpa only [U, Pi.partialSups_apply, Real.norm_eq_abs] using
      hM.memLp_partialSups_norm hp1_enn (hLp N)
  have hU_int_p : Integrable (fun ω ↦ U ω ^ p) μ := by
    have h := (integrable_norm_rpow_iff hU_Lp.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mpr hU_Lp
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hU_nn ω)])
  have hV_int_p : Integrable (fun ω ↦ V ω ^ p) μ :=
    hquad.congr (.of_forall fun ω ↦ (sqrt_quadraticVariation_rpow_eq M N p ω).symm)
  have hM_int_p : ∀ k, Integrable (fun ω ↦ |M k ω| ^ p) μ := fun k ↦ by
    have h := (integrable_norm_rpow_iff (hLp k).aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mpr (hLp k)
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs])
  have hconjUV : (p / (p - 2)).HolderConjugate (p / 2) :=
    Real.holderConjugate_iff.mpr ⟨by rw [lt_div_iff₀ hpm2]; linarith,
      by field_simp [hp0.ne', hpm2.ne']; ring⟩
  have hconjUV_enn :
      ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 2))) (ENNReal.ofReal (p / 2)) :=
    hconjUV.ennrealOfReal
  have hUp_Lp : MemLp (fun ω ↦ U ω ^ (p - 2)) (ENNReal.ofReal (p / (p - 2))) μ := by
    have hae : AEStronglyMeasurable (fun ω ↦ U ω ^ (p - 2)) μ :=
      ((measurable_id.pow_const (p - 2)).comp_aemeasurable
        hU_Lp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hae
      (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    refine hU_int_p.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hU_nn ω) _), ← Real.rpow_mul (hU_nn ω),
      mul_div_cancel₀ _ hpm2.ne']
  have hVp_Lp : MemLp (fun ω ↦ V ω ^ 2) (ENNReal.ofReal (p / 2)) μ := by
    have hae : AEStronglyMeasurable (fun ω ↦ V ω ^ 2) μ :=
      ((measurable_id.pow_const 2).comp_aemeasurable
        hV_Lp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hae
      (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    refine hV_int_p.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast (V ω) 2,
      ← Real.rpow_mul (hV_nn ω), show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]
  have hholder : ∫ ω, U ω ^ (p - 2) * V ω ^ 2 ∂μ ≤
      (∫ ω, U ω ^ p ∂μ) ^ ((p - 2) / p) * (∫ ω, V ω ^ p ∂μ) ^ (2 / p) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconjUV
      (.of_forall fun ω ↦ Real.rpow_nonneg (hU_nn ω) _)
      (.of_forall fun ω ↦ sq_nonneg (V ω)) hUp_Lp hVp_Lp
    have hL : (∫ ω, (U ω ^ (p - 2)) ^ (p / (p - 2)) ∂μ) ^ (1 / (p / (p - 2))) =
        (∫ ω, U ω ^ p ∂μ) ^ ((p - 2) / p) := by
      rw [one_div_div]
      congr 1; exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [← Real.rpow_mul (hU_nn ω), mul_div_cancel₀ _ hpm2.ne'])
    have hR : (∫ ω, (V ω ^ 2) ^ (p / 2) ∂μ) ^ (1 / (p / 2)) =
        (∫ ω, V ω ^ p ∂μ) ^ (2 / p) := by
      rw [one_div_div]
      congr 1; exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [← Real.rpow_natCast (V ω) 2, ← Real.rpow_mul (hV_nn ω),
          show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring])
    rwa [hL, hR] at h
  have hUV_int : Integrable (fun ω ↦ U ω ^ (p - 2) * V ω ^ 2) μ := hUp_Lp.integrable_mul hVp_Lp
  have hpt : ∀ ω, |M N ω| ^ p ≤
      (∑ k ∈ Finset.range N, absPowDeriv p (M k ω) * (M (k + 1) ω - M k ω)) +
        ((1 / 2 : ℝ) * p * (p - 1) * Real.exp 1) * (U ω ^ (p - 2) * V ω ^ 2) +
        ((1 / 2 : ℝ) * p * (p - 1) ^ (p - 1)) * V ω ^ p := fun ω ↦ by
    have htel : |M N ω| ^ p =
        ∑ k ∈ Finset.range N, (|M (k + 1) ω| ^ p - |M k ω| ^ p) := by
      rw [Finset.sum_range_sub (fun k ↦ |M k ω| ^ p) N, hM0 ω, abs_zero,
        Real.zero_rpow hp0.ne', sub_zero]
    have hterm_le : ∀ k ∈ Finset.range N, |M (k + 1) ω| ^ p - |M k ω| ^ p ≤
        absPowDeriv p (M k ω) * (M (k + 1) ω - M k ω) +
          (1 / 2 : ℝ) * p * (p - 1) * Real.exp 1 *
            (U ω ^ (p - 2) * (M (k + 1) ω - M k ω) ^ 2) +
          (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) * |M (k + 1) ω - M k ω| ^ p := fun k hk ↦ by
      have hkN : k ≤ N := (Finset.mem_range.mp hk).le
      have htaylor := abs_add_rpow_sub_le_quadratic hp (M k ω) (M (k + 1) ω - M k ω)
      rw [add_sub_cancel] at htaylor
      have hsplit := add_rpow_le_exp_mul_add_const_mul hpm2 (abs_nonneg (M k ω))
        (abs_nonneg (M (k + 1) ω - M k ω))
      have hMkU : |M k ω| ^ (p - 2) ≤ U ω ^ (p - 2) :=
        Real.rpow_le_rpow (abs_nonneg _) (le_partialSups_of_le (fun j ω' ↦ |M j ω'|) hkN ω)
          hpm2.le
      have hsplit' : (|M k ω| + |M (k + 1) ω - M k ω|) ^ (p - 2) ≤
          Real.exp 1 * U ω ^ (p - 2) + (p - 1) ^ (p - 2) * |M (k + 1) ω - M k ω| ^ (p - 2) :=
        hsplit.trans (add_le_add
          (mul_le_mul_of_nonneg_left hMkU (Real.exp_pos 1).le)
          (by rw [show p - 2 + 1 = p - 1 by ring]))
      have hmul : (1 / 2 : ℝ) * p * (p - 1) *
            (|M k ω| + |M (k + 1) ω - M k ω|) ^ (p - 2) * (M (k + 1) ω - M k ω) ^ 2 ≤
          (1 / 2 : ℝ) * p * (p - 1) * Real.exp 1 *
            (U ω ^ (p - 2) * (M (k + 1) ω - M k ω) ^ 2) +
          (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) * |M (k + 1) ω - M k ω| ^ p := by
        have hstep := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsplit' (by positivity : 0 ≤ (1 / 2 : ℝ) * p * (p - 1)))
          (sq_nonneg (M (k + 1) ω - M k ω))
        have hpow_d : |M (k + 1) ω - M k ω| ^ (p - 2) * (M (k + 1) ω - M k ω) ^ 2 =
            |M (k + 1) ω - M k ω| ^ p := by
          rcases eq_or_lt_of_le (abs_nonneg (M (k + 1) ω - M k ω)) with h0 | hpos
          · have hdz : M (k + 1) ω - M k ω = 0 := abs_eq_zero.mp h0.symm
            simp [hdz, Real.zero_rpow hp0.ne']
          · rw [← sq_abs (M (k + 1) ω - M k ω), ← Real.rpow_natCast _ 2, ← Real.rpow_add hpos]
            congr 1; norm_num
        have hpow_p1 : (p - 1) * (p - 1) ^ (p - 2) = (p - 1) ^ (p - 1) := by
          nth_rw 1 [← Real.rpow_one (p - 1)]
          rw [← Real.rpow_add (by linarith : 0 < p - 1)]
          congr 1; ring
        calc (1 / 2 : ℝ) * p * (p - 1) *
              (|M k ω| + |M (k + 1) ω - M k ω|) ^ (p - 2) * (M (k + 1) ω - M k ω) ^ 2
            ≤ (1 / 2 : ℝ) * p * (p - 1) *
                (Real.exp 1 * U ω ^ (p - 2) +
                  (p - 1) ^ (p - 2) * |M (k + 1) ω - M k ω| ^ (p - 2)) *
                (M (k + 1) ω - M k ω) ^ 2 := hstep
          _ = (1 / 2 : ℝ) * p * (p - 1) * Real.exp 1 *
                (U ω ^ (p - 2) * (M (k + 1) ω - M k ω) ^ 2) +
              (1 / 2 : ℝ) * p * ((p - 1) * (p - 1) ^ (p - 2)) *
                (|M (k + 1) ω - M k ω| ^ (p - 2) * (M (k + 1) ω - M k ω) ^ 2) := by ring
          _ = (1 / 2 : ℝ) * p * (p - 1) * Real.exp 1 *
                (U ω ^ (p - 2) * (M (k + 1) ω - M k ω) ^ 2) +
              (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) * |M (k + 1) ω - M k ω| ^ p := by
                rw [hpow_p1, hpow_d]
      linarith
    have hVsq : ∑ k ∈ Finset.range N, (M (k + 1) ω - M k ω) ^ 2 = V ω ^ 2 := by
      rw [Real.sq_sqrt (quadraticVariation_nonneg M N ω), quadraticVariation_def]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hVp_sum : ∑ k ∈ Finset.range N, |M (k + 1) ω - M k ω| ^ p ≤ V ω ^ p := by
      refine (sum_rpow_le_quadraticVariation_rpow hp.le (fun k ↦ M (k + 1) ω - M k ω) N).trans_eq ?_
      have hV_eq : ∑ k ∈ Finset.range N, (M (k + 1) ω - M k ω) ^ 2 =
          quadraticVariation M N ω := by
        rw [quadraticVariation_def]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [hV_eq, ← sqrt_quadraticVariation_rpow_eq M N p ω]
    have hc3_nn : 0 ≤ (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) := by positivity
    calc |M N ω| ^ p
        = ∑ k ∈ Finset.range N, (|M (k + 1) ω| ^ p - |M k ω| ^ p) := htel
      _ ≤ ∑ k ∈ Finset.range N, (absPowDeriv p (M k ω) * (M (k + 1) ω - M k ω) +
            (1 / 2 : ℝ) * p * (p - 1) * Real.exp 1 *
              (U ω ^ (p - 2) * (M (k + 1) ω - M k ω) ^ 2) +
            (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) * |M (k + 1) ω - M k ω| ^ p) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ k ∈ Finset.range N, absPowDeriv p (M k ω) * (M (k + 1) ω - M k ω)) +
            (1 / 2 : ℝ) * p * (p - 1) * Real.exp 1 *
              (U ω ^ (p - 2) * ∑ k ∈ Finset.range N, (M (k + 1) ω - M k ω) ^ 2) +
            (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) *
              ∑ k ∈ Finset.range N, |M (k + 1) ω - M k ω| ^ p := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by
          rw [hVsq]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hVp_sum hc3_nn)
  have hint_orth : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range N, absPowDeriv p (M k ω) * (M (k + 1) ω - M k ω)) μ :=
    integrable_finsetSum _ fun k _ ↦ integrable_absPowDeriv_mul_increment hM hp hLp k
  have horth_zero :
      ∫ ω, ∑ k ∈ Finset.range N, absPowDeriv p (M k ω) * (M (k + 1) ω - M k ω) ∂μ = 0 := by
    rw [integral_finsetSum _ fun k _ ↦ integrable_absPowDeriv_mul_increment hM hp hLp k]
    exact Finset.sum_eq_zero fun k _ ↦ integral_absPowDeriv_mul_increment_eq_zero hM hp hLp k
  have hint_rhs : Integrable (fun ω ↦
      (∑ k ∈ Finset.range N, absPowDeriv p (M k ω) * (M (k + 1) ω - M k ω)) +
        ((1 / 2 : ℝ) * p * (p - 1) * Real.exp 1) * (U ω ^ (p - 2) * V ω ^ 2) +
        ((1 / 2 : ℝ) * p * (p - 1) ^ (p - 1)) * V ω ^ p) μ :=
    (hint_orth.add (hUV_int.const_mul _)).add (hV_int_p.const_mul _)
  have hint_bound : ∫ ω, |M N ω| ^ p ∂μ ≤
      ((1 / 2 : ℝ) * p * (p - 1) * Real.exp 1) * ∫ ω, U ω ^ (p - 2) * V ω ^ 2 ∂μ +
        ((1 / 2 : ℝ) * p * (p - 1) ^ (p - 1)) * ∫ ω, V ω ^ p ∂μ := by
    have hmono := integral_mono (hM_int_p N) hint_rhs hpt
    have hsplit_int : ∫ ω,
        ((∑ k ∈ Finset.range N, absPowDeriv p (M k ω) * (M (k + 1) ω - M k ω)) +
          ((1 / 2 : ℝ) * p * (p - 1) * Real.exp 1) * (U ω ^ (p - 2) * V ω ^ 2) +
          ((1 / 2 : ℝ) * p * (p - 1) ^ (p - 1)) * V ω ^ p) ∂μ =
        0 + ((1 / 2 : ℝ) * p * (p - 1) * Real.exp 1) * ∫ ω, U ω ^ (p - 2) * V ω ^ 2 ∂μ +
          ((1 / 2 : ℝ) * p * (p - 1) ^ (p - 1)) * ∫ ω, V ω ^ p ∂μ := by
      rw [integral_add (f := fun ω ↦
            (∑ k ∈ Finset.range N, absPowDeriv p (M k ω) * (M (k + 1) ω - M k ω)) +
              ((1 / 2 : ℝ) * p * (p - 1) * Real.exp 1) * (U ω ^ (p - 2) * V ω ^ 2))
            (g := fun ω ↦ ((1 / 2 : ℝ) * p * (p - 1) ^ (p - 1)) * V ω ^ p)
            (hint_orth.add (hUV_int.const_mul _)) (hV_int_p.const_mul _),
        integral_add (f := fun ω ↦ ∑ k ∈ Finset.range N,
              absPowDeriv p (M k ω) * (M (k + 1) ω - M k ω))
            (g := fun ω ↦ ((1 / 2 : ℝ) * p * (p - 1) * Real.exp 1) * (U ω ^ (p - 2) * V ω ^ 2))
            hint_orth (hUV_int.const_mul _),
        horth_zero, integral_const_mul, integral_const_mul]
    linarith
  have hdoob := hM.integral_rpow_partialSups_norm_le N (one_lt_two.trans hp) (hLp N)
  simp only [Real.norm_eq_abs] at hdoob
  have hdoob_pow : (∫ ω, U ω ^ p ∂μ) ^ ((p - 2) / p) ≤
      Real.exp 1 * (∫ ω, |M N ω| ^ p ∂μ) ^ ((p - 2) / p) := by
    have hU_nn_int : 0 ≤ ∫ ω, U ω ^ p ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (hU_nn _) _
    have hM_nn_int : 0 ≤ ∫ ω, |M N ω| ^ p ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hpow := Real.rpow_le_rpow hU_nn_int hdoob (div_nonneg hpm2.le hp0.le)
    rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hp0.le (by linarith)) p) hM_nn_int,
      ← Real.rpow_mul (div_nonneg hp0.le (by linarith)),
      mul_div_cancel₀ _ hp0.ne'] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right (div_sub_one_rpow_le_exp hp)
      (Real.rpow_nonneg hM_nn_int _))
  set X : ℝ := (∫ ω, |M N ω| ^ p ∂μ) ^ (1 / p)
  set Y : ℝ := (∫ ω, V ω ^ p ∂μ) ^ (1 / p)
  have hX_nn : 0 ≤ X :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hY_nn : 0 ≤ Y := Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (hV_nn _) _) _
  have hXp : X ^ p = ∫ ω, |M N ω| ^ p ∂μ := by
    dsimp only [X]
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hYp : Y ^ p = ∫ ω, V ω ^ p ∂μ := by
    dsimp only [Y]
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (hV_nn _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hX_pm2 : (∫ ω, |M N ω| ^ p ∂μ) ^ ((p - 2) / p) = X ^ (p - 2) := by
    dsimp only [X]
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_eq_div]
  have hY_sq : (∫ ω, V ω ^ p ∂μ) ^ (2 / p) = Y ^ 2 := by
    dsimp only [Y]
    rw [← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (hV_nn _) _),
      show (1 / p) * ((2 : ℕ) : ℝ) = 2 / p by push_cast; ring]
  have hmaster : X ^ p ≤
      (1 / 2 : ℝ) * p * (p - 1) * (Real.exp 1) ^ 2 * X ^ (p - 2) * Y ^ 2 +
        (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) * Y ^ p := by
    calc X ^ p = ∫ ω, |M N ω| ^ p ∂μ := hXp
      _ ≤ (1 / 2 : ℝ) * p * (p - 1) * Real.exp 1 * ∫ ω, U ω ^ (p - 2) * V ω ^ 2 ∂μ +
            (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) * ∫ ω, V ω ^ p ∂μ := hint_bound
      _ ≤ (1 / 2 : ℝ) * p * (p - 1) * Real.exp 1 *
            ((∫ ω, U ω ^ p ∂μ) ^ ((p - 2) / p) * (∫ ω, V ω ^ p ∂μ) ^ (2 / p)) +
            (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) * Y ^ p := by
          rw [hYp]; exact add_le_add (mul_le_mul_of_nonneg_left hholder (by positivity)) le_rfl
      _ ≤ (1 / 2 : ℝ) * p * (p - 1) * Real.exp 1 *
            ((Real.exp 1 * X ^ (p - 2)) * Y ^ 2) +
            (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) * Y ^ p := by
          rw [← hX_pm2, ← hY_sq]
          exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdoob_pow
            (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (hV_nn _) _) _))
            (by positivity)) le_rfl
      _ = _ := by ring
  have hXY : X ≤ 4 * p * Y := by
    by_contra hlt
    push Not at hlt
    have hX_pos : 0 < X := (mul_nonneg (by positivity) hY_nn).trans_lt hlt
    have hp1_pos : 0 < p - 1 := by linarith
    have hXp2_pos : 0 < X ^ (p - 2) := Real.rpow_pos_of_pos hX_pos _
    have hX_div_pos : 0 < X / (4 * p) := div_pos hX_pos (by positivity)
    have hY_lt : Y < X / (4 * p) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have hY_sq_lt : Y ^ 2 < (X / (4 * p)) ^ 2 := by
      nlinarith [hY_nn, hX_div_pos]
    have hY_p_lt : Y ^ p < (X / (4 * p)) ^ p := Real.rpow_lt_rpow hY_nn hY_lt hp0
    have hexp_sq : (Real.exp 1) ^ 2 < 9 := by
      have := Real.exp_one_lt_three; nlinarith [Real.exp_pos 1]
    have ht1 : (1 / 2 : ℝ) * p * (p - 1) * (Real.exp 1) ^ 2 * X ^ (p - 2) * Y ^ 2 <
        (9 / 32 : ℝ) * X ^ p := by
      have ha : (1 / 2 : ℝ) * p * (p - 1) * (Real.exp 1) ^ 2 * X ^ (p - 2) * Y ^ 2 <
          (1 / 2 : ℝ) * p * p * 9 * X ^ (p - 2) * (X / (4 * p)) ^ 2 := by
        have hpref_pos :
            0 < (1 / 2 : ℝ) * p * (p - 1) * (Real.exp 1) ^ 2 * X ^ (p - 2) := by
          positivity
        have hstep1 : (1 / 2 : ℝ) * p * (p - 1) * (Real.exp 1) ^ 2 * X ^ (p - 2) * Y ^ 2 <
            (1 / 2 : ℝ) * p * (p - 1) * (Real.exp 1) ^ 2 * X ^ (p - 2) * (X / (4 * p)) ^ 2 :=
          mul_lt_mul_of_pos_left hY_sq_lt hpref_pos
        have hstep2 : (1 / 2 : ℝ) * p * (p - 1) * (Real.exp 1) ^ 2 * X ^ (p - 2) *
              (X / (4 * p)) ^ 2 <
            (1 / 2 : ℝ) * p * p * 9 * X ^ (p - 2) * (X / (4 * p)) ^ 2 := by
          have hb1 : (1 / 2 : ℝ) * p * (p - 1) * (Real.exp 1) ^ 2 < (1 / 2 : ℝ) * p * p * 9 := by
            have h1 : (1 / 2 : ℝ) * p * (p - 1) ≤ (1 / 2 : ℝ) * p * p := by gcongr; linarith
            have h2 : (1 / 2 : ℝ) * p * (p - 1) * (Real.exp 1) ^ 2 <
                (1 / 2 : ℝ) * p * (p - 1) * 9 :=
              mul_lt_mul_of_pos_left hexp_sq (by positivity)
            exact h2.trans_le (mul_le_mul_of_nonneg_right h1 (by norm_num))
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hb1 hXp2_pos)
            (sq_pos_of_pos hX_div_pos)
        exact hstep1.trans hstep2
      have hcoef : (1 / 2 : ℝ) * p * p * 9 * (X ^ (p - 2) * (X ^ 2 / (16 * p ^ 2))) =
          (9 / 32 : ℝ) * (X ^ (p - 2) * X ^ 2) := by
        field_simp [hp0.ne']; ring
      have hX_eq : X ^ (p - 2) * X ^ 2 = X ^ p := by
        rw [← Real.rpow_natCast X 2, ← Real.rpow_add hX_pos,
          show p - 2 + ((2 : ℕ) : ℝ) = p by push_cast; ring]
      refine ha.trans_eq ?_
      calc (1 / 2 : ℝ) * p * p * 9 * X ^ (p - 2) * (X / (4 * p)) ^ 2
          = (1 / 2 : ℝ) * p * p * 9 * (X ^ (p - 2) * (X ^ 2 / (16 * p ^ 2))) := by
            rw [div_pow, show (4 * p) ^ 2 = 16 * p ^ 2 by ring]; ring
        _ = (9 / 32 : ℝ) * (X ^ (p - 2) * X ^ 2) := hcoef
        _ = (9 / 32 : ℝ) * X ^ p := by rw [hX_eq]
    have ht2 : (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) * Y ^ p < (1 / 32 : ℝ) * X ^ p := by
      have ha : (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) * Y ^ p <
          (1 / 2 : ℝ) * p * p ^ (p - 1) * (X / (4 * p)) ^ p := by
        have hstep1 : (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) * Y ^ p <
            (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) * (X / (4 * p)) ^ p :=
          mul_lt_mul_of_pos_left hY_p_lt (by positivity)
        have hstep2 : (1 / 2 : ℝ) * p * (p - 1) ^ (p - 1) * (X / (4 * p)) ^ p ≤
            (1 / 2 : ℝ) * p * p ^ (p - 1) * (X / (4 * p)) ^ p := by
          gcongr; linarith
        exact hstep1.trans_le hstep2
      have h4p : (16 : ℝ) ≤ (4 : ℝ) ^ p :=
        calc (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (4 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.le
      have hp_eq : p * p ^ (p - 1) = p ^ p := by
        conv_lhs => arg 1; rw [← Real.rpow_one p]
        rw [← Real.rpow_add hp0, add_sub_cancel]
      refine ha.trans_le ?_
      rw [Real.div_rpow hX_nn (by positivity), Real.mul_rpow (by norm_num) hp0.le,
        show (1 / 2 : ℝ) * p * p ^ (p - 1) * (X ^ p / ((4 : ℝ) ^ p * p ^ p)) =
          (1 / (2 * (4 : ℝ) ^ p)) * (p * p ^ (p - 1) / p ^ p) * X ^ p by ring,
        hp_eq, div_self (Real.rpow_pos_of_pos hp0 p).ne', mul_one]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith))
        (Real.rpow_nonneg hX_nn p)
    linarith [Real.rpow_pos_of_pos hX_pos p]
  have hpow := Real.rpow_le_rpow hX_nn hXY hp0.le
  rw [Real.mul_rpow (by positivity) hY_nn, hXp, hYp] at hpow
  simpa only [integral_congr_ae (.of_forall fun ω ↦ (sqrt_quadraticVariation_rpow_eq M N p ω).symm)]
    using hpow

end CaseGtTwo

/-! ### Main linear-in-$p$ discrete Burkholder theorems ($p \ge 2$) -/

section MainTheorems

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- **Linear-in-$p$ upper Burkholder inequality (terminal integral form, zero initial value)**:
for every real-valued martingale $M$ on a finite measure space with $M_0 = 0$ $\mu$-a.e., every
real exponent $p \ge 2$, and every horizon $N \in \mathbb{N}$ with $[M]_N^{p/2} \in L^1(\mu)$,
$\int_\Omega |M_N|^p \, d\mu \le (4 p)^p \int_\Omega [M]_N^{p/2} \, d\mu$. -/
theorem Martingale.integral_abs_rpow_le_linear_mul_quadraticVariation [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    ∫ ω, |M N ω| ^ p ∂μ ≤ (4 * p) ^ p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ := by
  have hM'_mg := martingale_stoppedSubZero hM N
  have hquad' := integrable_quadraticVariation_stoppedSubZero N hquad
  have hMN_ae : (fun ω ↦ |M N ω| ^ p) =ᵐ[μ] fun ω ↦ |stoppedSubZero M N N ω| ^ p :=
    hM0.mono fun ω hω ↦ by
      have hω0 : M 0 ω = 0 := hω
      simp only [stoppedSubZero, min_self, hω0, sub_zero]
  rw [integral_congr_ae hMN_ae, integral_congr_ae (.of_forall fun ω ↦
    congrArg (· ^ (p / 2)) (quadraticVariation_stoppedSubZero M N ω).symm)]
  rcases eq_or_lt_of_le hp with rfl | hgt
  · have hL2 : ∀ n, MemLp (stoppedSubZero M N n) 2 μ := fun n ↦ by
      simpa only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using
        memLp_stoppedSubZero hM one_le_two N hquad n
    have hiso := hM'_mg.integral_norm_sub_zero_sq_eq_quadraticVariation hL2 N
    have hqv_nn : 0 ≤ ∫ ω, quadraticVariation (stoppedSubZero M N) N ω ∂μ :=
      integral_nonneg fun ω ↦ quadraticVariation_nonneg _ N ω
    have hL2_eq : ∫ ω, |stoppedSubZero M N N ω| ^ (2 : ℝ) ∂μ =
        ∫ ω, quadraticVariation (stoppedSubZero M N) N ω ∂μ :=
      (integral_congr_ae (.of_forall fun ω ↦ Real.rpow_two _)).trans (by
        simpa only [stoppedSubZero_zero, sub_zero, Real.norm_eq_abs, sq_abs] using hiso)
    have hq_eq : ∫ ω, quadraticVariation (stoppedSubZero M N) N ω ^ ((2 : ℝ) / 2) ∂μ =
        ∫ ω, quadraticVariation (stoppedSubZero M N) N ω ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ by
        simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one])
    rw [hq_eq, hL2_eq, show (4 * (2 : ℝ)) ^ (2 : ℝ) = 64 by norm_num]
    linarith
  · exact linear_burkholder_gt_two hM'_mg (stoppedSubZero_zero M N) N
      (stoppedSubZero_min M N) hgt hquad'

/-- **Linear-in-$p$ upper Burkholder inequality (terminal $L^p$-norm form, zero initial value)**:
$(\int_\Omega |M_N|^p \, d\mu)^{1/p} \le
4 p (\int_\Omega [M]_N^{p/2} \, d\mu)^{1/p}$ for $p \ge 2$. -/
theorem Martingale.rpow_integral_abs_rpow_le_linear_mul_quadraticVariation [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    (∫ ω, |M N ω| ^ p ∂μ) ^ (1 / p) ≤
      4 * p * (∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hI_nn : 0 ≤ ∫ ω, |M N ω| ^ p ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hQ_nn : 0 ≤ ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (quadraticVariation_nonneg M N ω) _
  have hpow := Real.rpow_le_rpow hI_nn
    (hM.integral_abs_rpow_le_linear_mul_quadraticVariation hM0 hp N hquad)
    (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) p) hQ_nn,
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
  exact hpow

/-- **Linear-in-$p$ maximal upper Burkholder inequality (integral form, zero initial value)**:
$\int_\Omega (\sup_{k \le N} |M_k|)^p \, d\mu \le (8 p)^p \int_\Omega [M]_N^{p/2} \, d\mu$ for
$p \ge 2$. -/
theorem Martingale.integral_partialSups_abs_rpow_le_linear_mul_quadraticVariation
    [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ ≤
      (8 * p) ^ p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hM'_mg := martingale_stoppedSubZero hM N
  have hquad' := integrable_quadraticVariation_stoppedSubZero N hquad
  have hM'_Lp := memLp_stoppedSubZero hM hp1 N hquad N
  have hdoob := hM'_mg.integral_rpow_partialSups_norm_le N (by linarith : 1 < p) hM'_Lp
  simp only [Real.norm_eq_abs] at hdoob
  have hterm := hM'_mg.integral_abs_rpow_le_linear_mul_quadraticVariation
    (.of_forall (stoppedSubZero_zero M N)) hp N hquad'
  have hratio_le : p / (p - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hconst_le : (p / (p - 1)) ^ p * (4 * p) ^ p ≤ (8 * p) ^ p := by
    rw [← Real.mul_rpow (div_nonneg hp0.le (by linarith)) (by positivity)]
    exact Real.rpow_le_rpow (mul_nonneg (div_nonneg hp0.le (by linarith)) (by positivity))
      (by linarith [mul_le_mul_of_nonneg_right hratio_le (by positivity : 0 ≤ 4 * p)]) hp0.le
  have hsup_ae : (fun ω ↦ partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p) =ᵐ[μ]
      fun ω ↦ partialSups (fun k ω' ↦ |stoppedSubZero M N k ω'|) N ω ^ p :=
    hM0.mono fun ω hω ↦ congrArg (· ^ p) (by
      simp only [Pi.partialSups_apply, partialSups_apply]
      exact Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦ by
        have hω0 : M 0 ω = 0 := hω
        simp only [stoppedSubZero, min_eq_left (Finset.mem_Iic.mp hk), hω0, sub_zero])
  have hQ_nn : 0 ≤ ∫ ω, quadraticVariation (stoppedSubZero M N) N ω ^ (p / 2) ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (quadraticVariation_nonneg _ N ω) _
  rw [integral_congr_ae hsup_ae, integral_congr_ae (.of_forall fun ω ↦
    congrArg (· ^ (p / 2)) (quadraticVariation_stoppedSubZero M N ω).symm)]
  calc ∫ ω, partialSups (fun k ω' ↦ |stoppedSubZero M N k ω'|) N ω ^ p ∂μ
      ≤ (p / (p - 1)) ^ p * ∫ ω, |stoppedSubZero M N N ω| ^ p ∂μ := hdoob
    _ ≤ (p / (p - 1)) ^ p *
          ((4 * p) ^ p * ∫ ω, quadraticVariation (stoppedSubZero M N) N ω ^ (p / 2) ∂μ) :=
        mul_le_mul_of_nonneg_left hterm (Real.rpow_nonneg (div_nonneg hp0.le (by linarith)) p)
    _ = ((p / (p - 1)) ^ p * (4 * p) ^ p) *
          ∫ ω, quadraticVariation (stoppedSubZero M N) N ω ^ (p / 2) ∂μ := by ring
    _ ≤ (8 * p) ^ p * ∫ ω, quadraticVariation (stoppedSubZero M N) N ω ^ (p / 2) ∂μ :=
        mul_le_mul_of_nonneg_right hconst_le hQ_nn

/-- **Linear-in-$p$ maximal upper Burkholder inequality ($L^p$-norm form, zero initial value)**:
$(\int_\Omega (\sup_{k \le N} |M_k|)^p \, d\mu)^{1/p} \le
8 p (\int_\Omega [M]_N^{p/2} \, d\mu)^{1/p}$ for $p \ge 2$. -/
theorem Martingale.rpow_integral_partialSups_abs_rpow_le_linear_mul_quadraticVariation
    [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    (∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ) ^ (1 / p) ≤
      8 * p * (∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hI_nn : 0 ≤ ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg
      ((abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (Nat.zero_le N) ω)) _
  have hQ_nn : 0 ≤ ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (quadraticVariation_nonneg M N ω) _
  have hpow := Real.rpow_le_rpow hI_nn
    (hM.integral_partialSups_abs_rpow_le_linear_mul_quadraticVariation hM0 hp N hquad)
    (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) p) hQ_nn,
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
  exact hpow

/-- **General initial-value linear-in-$p$ upper Burkholder inequality (terminal $L^p$-norm form)**:
$(\int_\Omega |M_N|^p \, d\mu)^{1/p} \le
(\int_\Omega |M_0|^p \, d\mu)^{1/p} + 4 p (\int_\Omega [M]_N^{p/2} \, d\mu)^{1/p}$ for $p \ge 2$. -/
theorem Martingale.rpow_integral_abs_rpow_le_add_linear_mul_quadraticVariation
    [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hM0_int : Integrable (fun ω ↦ |M 0 ω| ^ p) μ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    (∫ ω, |M N ω| ^ p ∂μ) ^ (1 / p) ≤
      (∫ ω, |M 0 ω| ^ p ∂μ) ^ (1 / p) +
        4 * p * (∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hM'_mg := martingale_stoppedSubZero hM N
  have hquad' := integrable_quadraticVariation_stoppedSubZero N hquad
  have hM0_Lp := memLp_zero_of_integrable_abs_rpow hM hp0 hM0_int
  have hM'_Lp := memLp_stoppedSubZero hM hp1 N hquad N
  have hmink := rpow_integral_abs_add_le_of_memLp hp1 hM0_Lp hM'_Lp
  have hMN_eq : ∀ ω, M 0 ω + stoppedSubZero M N N ω = M N ω := fun ω ↦ by
    simp [stoppedSubZero]
  simp_rw [hMN_eq] at hmink
  have hbd' := hM'_mg.rpow_integral_abs_rpow_le_linear_mul_quadraticVariation
    (.of_forall (stoppedSubZero_zero M N)) hp N hquad'
  rw [integral_congr_ae (.of_forall fun ω ↦
    congrArg (· ^ (p / 2)) (quadraticVariation_stoppedSubZero M N ω))] at hbd'
  exact hmink.trans (add_le_add le_rfl hbd')

/-- **General initial-value linear-in-$p$ upper Burkholder inequality (terminal integral form)**:
$\int_\Omega |M_N|^p \, d\mu \le
2^{p - 1} \left(\int_\Omega |M_0|^p \, d\mu + (4 p)^p \int_\Omega [M]_N^{p/2} \, d\mu\right)$ for
$p \ge 2$. -/
theorem Martingale.integral_abs_rpow_le_add_linear_mul_quadraticVariation [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hM0_int : Integrable (fun ω ↦ |M 0 ω| ^ p) μ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    ∫ ω, |M N ω| ^ p ∂μ ≤
      2 ^ (p - 1) * (∫ ω, |M 0 ω| ^ p ∂μ +
        (4 * p) ^ p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ) := by
  have hp0 : 0 < p := by linarith
  have hI_nn : 0 ≤ ∫ ω, |M N ω| ^ p ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have h0_nn : 0 ≤ ∫ ω, |M 0 ω| ^ p ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hQ_nn : 0 ≤ ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (quadraticVariation_nonneg M N ω) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _)
    (hM.rpow_integral_abs_rpow_le_add_linear_mul_quadraticVariation hp N hM0_int hquad) hp0.le
  rw [← Real.rpow_mul hI_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  refine hpow.trans ((add_rpow_le_two_rpow_mul (by linarith) (Real.rpow_nonneg h0_nn _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg hQ_nn _))).trans_eq ?_)
  rw [← Real.rpow_mul h0_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hQ_nn _), ← Real.rpow_mul hQ_nn,
    one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- **General initial-value linear-in-$p$ maximal upper Burkholder inequality ($L^p$-norm form)**:
$(\int_\Omega (\sup_{k \le N} |M_k|)^p \, d\mu)^{1/p} \le
(\int_\Omega |M_0|^p \, d\mu)^{1/p} + 8 p (\int_\Omega [M]_N^{p/2} \, d\mu)^{1/p}$ for $p \ge 2$. -/
theorem Martingale.rpow_integral_partialSups_abs_rpow_le_add_linear_mul_quadraticVariation
    [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hM0_int : Integrable (fun ω ↦ |M 0 ω| ^ p) μ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    (∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ) ^ (1 / p) ≤
      (∫ ω, |M 0 ω| ^ p ∂μ) ^ (1 / p) +
        8 * p * (∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1
  have hM'_mg := martingale_stoppedSubZero hM N
  have hquad' := integrable_quadraticVariation_stoppedSubZero N hquad
  let aM0 : Ω → ℝ := fun ω ↦ |M 0 ω|
  have haM0_Lp : MemLp aM0 (ENNReal.ofReal p) μ := by
    simpa only [aM0, Real.norm_eq_abs] using (memLp_zero_of_integrable_abs_rpow hM hp0 hM0_int).norm
  have hM'_Lp := memLp_stoppedSubZero hM hp1 N hquad N
  let S : Ω → ℝ := partialSups (fun k ω' ↦ |M k ω'|) N
  let S' : Ω → ℝ := partialSups (fun k ω' ↦ |stoppedSubZero M N k ω'|) N
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦
    (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (Nat.zero_le N) ω)
  have hS'_nn : ∀ ω, 0 ≤ S' ω := fun ω ↦
    (abs_nonneg _).trans (le_partialSups_of_le
      (fun k ω' ↦ |stoppedSubZero M N k ω'|) (Nat.zero_le N) ω)
  have hS'_Lp : MemLp S' (ENNReal.ofReal p) μ := by
    simpa only [S', Pi.partialSups_apply, Real.norm_eq_abs] using
      hM'_mg.memLp_partialSups_norm hp1_enn hM'_Lp
  have hS_sm : StronglyMeasurable S := by
    change StronglyMeasurable (partialSups (fun k ω' ↦ |M k ω'|) N)
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun k _ ↦
      continuous_abs.comp_stronglyMeasurable ((hM.stronglyMeasurable k).mono (ℱ.le k))
  have hS_le : ∀ ω, S ω ≤ aM0 ω + S' ω := fun ω ↦ by
    dsimp only [S, S', aM0]; rw [Pi.partialSups_apply]
    refine partialSups_le _ _ _ fun k hk ↦ ?_
    have htri : |M k ω| ≤ |M 0 ω| + |stoppedSubZero M N k ω| := by
      simpa only [show M 0 ω + stoppedSubZero M N k ω = M k ω by
        simp [stoppedSubZero, min_eq_left hk]] using abs_add_le (M 0 ω) (stoppedSubZero M N k ω)
    linarith [le_partialSups_of_le (fun j ω' ↦ |stoppedSubZero M N j ω'|) hk ω]
  have hS_Lp : MemLp S (ENNReal.ofReal p) μ :=
    (haM0_Lp.add hS'_Lp).mono' hS_sm.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hS_nn ω), Pi.add_apply]
      exact hS_le ω)
  have hS_int_le : (∫ ω, S ω ^ p ∂μ) ^ (1 / p) ≤ (∫ ω, |aM0 ω + S' ω| ^ p ∂μ) ^ (1 / p) := by
    have hint_S := integrable_rpow_of_memLp_nonneg hp0 hS_Lp hS_nn
    have hint_sum : Integrable (fun ω ↦ |aM0 ω + S' ω| ^ p) μ :=
      (integrable_rpow_of_memLp_nonneg hp0 (haM0_Lp.add hS'_Lp)
        fun ω ↦ add_nonneg (abs_nonneg _) (hS'_nn ω)).congr (.of_forall fun ω ↦ by
          dsimp only [Pi.add_apply]; rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (hS'_nn ω))])
    have hmono := integral_mono hint_S hint_sum fun ω ↦
      Real.rpow_le_rpow (hS_nn ω) ((hS_le ω).trans (le_abs_self _)) hp0.le
    exact Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (hS_nn ω) _)
      hmono (by positivity : 0 ≤ 1 / p)
  have hmink := rpow_integral_abs_add_le_of_memLp hp1 haM0_Lp hS'_Lp
  have h0_eq : ∫ ω, |aM0 ω| ^ p ∂μ = ∫ ω, |M 0 ω| ^ p ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only [aM0]; rw [abs_abs])
  have hS'_eq : ∫ ω, |S' ω| ^ p ∂μ = ∫ ω, S' ω ^ p ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_of_nonneg (hS'_nn ω)])
  have hbd' := hM'_mg.rpow_integral_partialSups_abs_rpow_le_linear_mul_quadraticVariation
    (.of_forall (stoppedSubZero_zero M N)) hp N hquad'
  rw [integral_congr_ae (.of_forall fun ω ↦
    congrArg (· ^ (p / 2)) (quadraticVariation_stoppedSubZero M N ω))] at hbd'
  rw [h0_eq, hS'_eq] at hmink
  exact hS_int_le.trans (hmink.trans (add_le_add le_rfl hbd'))

/-- **General initial-value linear-in-$p$ maximal upper Burkholder inequality (integral form)**:
$\int_\Omega (\sup_{k \le N} |M_k|)^p \, d\mu \le
2^{p - 1} \left(\int_\Omega |M_0|^p \, d\mu + (8 p)^p \int_\Omega [M]_N^{p/2} \, d\mu\right)$ for
$p \ge 2$. -/
theorem Martingale.integral_partialSups_abs_rpow_le_add_linear_mul_quadraticVariation
    [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 2 ≤ p) (N : ℕ)
    (hM0_int : Integrable (fun ω ↦ |M 0 ω| ^ p) μ)
    (hquad : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ ≤
      2 ^ (p - 1) * (∫ ω, |M 0 ω| ^ p ∂μ +
        (8 * p) ^ p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ) := by
  have hp0 : 0 < p := by linarith
  have hI_nn : 0 ≤ ∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg
      ((abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (Nat.zero_le N) ω)) _
  have h0_nn : 0 ≤ ∫ ω, |M 0 ω| ^ p ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hQ_nn : 0 ≤ ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (quadraticVariation_nonneg M N ω) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _)
    (hM.rpow_integral_partialSups_abs_rpow_le_add_linear_mul_quadraticVariation hp N hM0_int hquad)
    hp0.le
  rw [← Real.rpow_mul hI_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  refine hpow.trans ((add_rpow_le_two_rpow_mul (by linarith) (Real.rpow_nonneg h0_nn _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg hQ_nn _))).trans_eq ?_)
  rw [← Real.rpow_mul h0_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hQ_nn _), ← Real.rpow_mul hQ_nn,
    one_div_mul_cancel hp0.ne', Real.rpow_one]

end MainTheorems

/-! ### Non-vacuity and sharpness witnesses on the fair-coin space `Bool` -/

section Witnesses

/-- Non-vacuity witness on the nontrivial fair-coin probability space over `Bool`: at horizon
$N = 2$ and exponent $p = 3$, `fairCoinWalk` satisfies the zero-initial linear-in-$p$ Burkholder
inequality with strictly positive $L^3$ moment. -/
theorem exists_nontrivial_martingale_linear_burkholder :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ M 0 =ᵐ[μ] 0 ∧
      0 < ∫ ω, |M 2 ω| ^ (3 : ℝ) ∂μ ∧
      ∫ ω, |M 2 ω| ^ (3 : ℝ) ∂μ ≤
        (4 * (3 : ℝ)) ^ (3 : ℝ) * ∫ ω, quadraticVariation M 2 ω ^ ((3 : ℝ) / 2) ∂μ := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, inferInstance, martingale_fairCoinWalk,
    .of_forall fairCoinWalk_zero, ?_,
    martingale_fairCoinWalk.integral_abs_rpow_le_linear_mul_quadraticVariation
      (.of_forall fairCoinWalk_zero) (by norm_num : (2 : ℝ) ≤ 3) 2
      (ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _)⟩
  have hval : ∀ b : Bool, |fairCoinWalk 2 b| ^ (3 : ℝ) = 1 := fun b ↦ by
    cases b <;> simp [fairCoinWalk_succ]
  simp_rw [hval]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num

/-- Sharpness witness on the fair-coin probability space over `Bool`: the zero-initial-value
hypothesis $M_0 = 0$ $\mu$-a.e. cannot be omitted from the linear-in-$p$ Burkholder inequality, as
witnessed by the constant martingale $M_n \equiv 1$ for every $p \ge 2$ and $N \in \mathbb{N}$. -/
theorem exists_nonzero_initial_not_linear_burkholder :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧
      ∀ (p : ℝ), 2 ≤ p → ∀ N : ℕ,
        (∀ ω, quadraticVariation M N ω = 0) ∧
        (4 * p) ^ p * ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ < ∫ ω, |M N ω| ^ p ∂μ := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨μ, fairCoinFiltration, fun _ _ ↦ (1 : ℝ), inferInstance,
    martingale_const fairCoinFiltration μ 1, fun p hp N ↦ ?_⟩
  have hqv0 : ∀ b : Bool, quadraticVariation (fun _ _ ↦ (1 : ℝ)) N b = 0 := fun _ ↦ by
    simp [quadraticVariation_def]
  refine ⟨hqv0, ?_⟩
  simp_rw [hqv0, Real.zero_rpow (by linarith : p / 2 ≠ 0), integral_zero, mul_zero,
    abs_one, Real.one_rpow]
  rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num

end Witnesses

end MeasureTheory
