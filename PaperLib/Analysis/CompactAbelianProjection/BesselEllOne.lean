module

public import PaperLib.Analysis.Fourier.CompactAbelianProjection.FourierProjection
public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.CompactAbelianProjection.Weissler
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.RepresentationTheory.Compact.Circle

/-!
# Bessel Generating Functions and the Projection Constant of $\ell_1^n(\mathbb{C})$

This module develops Jacobi–Anger Laurent generating expansions of integer-order Bessel functions
$J_k(t)$ (`Real.besselJ (k : ℝ) t`) on `Circle` and proves the
Rutovitz–König–Schütt–Tomczak-Jaegermann Bessel-integral formula and
$\frac{\sqrt{\pi}}{2}\sqrt{n}$ asymptotic for the projection constant of $\ell_1^n(\mathbb{C})$
(`PiLp 1 (fun _ : Fin n ↦ ℂ)`).

## Main declarations

- `Real.besselJ_neg_intCast`, `Real.besselJ_intCast_neg`,
  `Real.abs_besselJ_intCast_le_one`, `Real.summable_abs_besselJ_intCast`,
  `Real.besselJ_natCast_bounds_of_mem_Icc`, `Real.besselJ_zero_bounds_of_abs_le_two`,
  `Real.besselJ_zero_eq_inv_two_pi_mul_integral_cos_cos`,
  `Real.tendsto_besselJ_zero_div_sqrt_pow`:
  integer-order Bessel reflection identities, Laurent summability, alternating-series bounds on
  $[0, 2]$, cosine integral of $J_0$, and $J_0(s/\sqrt{n})^n \to e^{-s^2/4}$.
- `Circle.besselSineGen`, `Circle.besselCosineGen`, `Circle.hasSum_besselSineGen`,
  `Circle.hasSum_besselCosineGen_neg`, `Circle.integral_besselSineGen_mul_zpow_neg`,
  `Circle.integral_besselCosineGen_mul_zpow`,
  `Circle.integral_zpow_add_neg_one_pow_mul_besselSineGen_neg`: uniform Jacobi–Anger Laurent series
  in `C(Circle, ℂ)` and Haar Fourier extractions.
- `PontryaginDual.torusCoordSpectrum`, `PontryaginDual.piLpOneEquivCoordTrigPoly`,
  `PontryaginDual.projectionConstant_piLp_one_complex`,
  `PontryaginDual.projectionConstant_piLp_one_complex_one`,
  `PontryaginDual.one_lt_projectionConstant_piLp_one_complex_two`,
  `Real.integral_one_sub_exp_neg_sq_div_four_div_sq_Ioi`,
  `PontryaginDual.tendsto_toReal_projectionConstant_piLp_one_complex_div_sqrt`: linear isometric
  identification $\ell_1^n(\mathbb{C}) \simeq_{\mathrm{li}} C_{\{e_1,\dots,e_n\}}(\mathbb{T}^n)$,
  Bessel integral $\int_0^\infty \frac{1 - J_0(t)^n}{t^2}\,dt$, separating witnesses at $n = 1, 2$,
  and $\lim_{n \to \infty} \lambda_{\mathbb{C}}(\ell_1^n(\mathbb{C})) / \sqrt{n} = \sqrt{\pi} / 2$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Integer-Order Bessel Functions, Alternating-Series Bounds, and Gaussian Scaling -/

namespace Real

/-- Continuity of `Real.besselJ 0`. -/
theorem continuous_besselJ_zero : Continuous (besselJ 0) := by
  simpa using continuous_besselJ_natCast 0

/-- Uniform bound `|J_0(t)| ≤ 1` for all `t : ℝ`. -/
theorem abs_besselJ_zero_le_one (t : ℝ) : |besselJ 0 t| ≤ 1 := by
  simpa using abs_besselJ_natCast_le_one 0 t

/-- Reflection identity $J_{-k}(t) = (-1)^k J_k(t)$ for all `k : ℤ` and `t : ℝ`. -/
theorem besselJ_neg_intCast (k : ℤ) (t : ℝ) :
    besselJ ((-k : ℤ) : ℝ) t = (-1 : ℝ) ^ k * besselJ (k : ℝ) t := by
  apply Complex.ofReal_injective
  rw [ofReal_besselJ_intCast, Complex.ofReal_mul, ofReal_besselJ_intCast]
  have h := Complex.besselJ_neg_int k (t : ℂ); push_cast at h ⊢; exact h

/-- Parity identity $J_k(-t) = (-1)^k J_k(t)$ for all `k : ℤ` and `t : ℝ`. -/
theorem besselJ_intCast_neg (k : ℤ) (t : ℝ) :
    besselJ (k : ℝ) (-t) = (-1 : ℝ) ^ k * besselJ (k : ℝ) t := by
  apply Complex.ofReal_injective
  rw [ofReal_besselJ_intCast, Complex.ofReal_mul, ofReal_besselJ_intCast]
  have h := Complex.besselJ_int_neg k (t : ℂ); push_cast at h ⊢; exact h

/-- Uniform bound $|J_k(t)| \le 1$ for all integer orders `k : ℤ` and `t : ℝ`. -/
theorem abs_besselJ_intCast_le_one (k : ℤ) (t : ℝ) : |besselJ (k : ℝ) t| ≤ 1 := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact_mod_cast abs_besselJ_natCast_le_one n t
  · rw [besselJ_neg_intCast, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    exact_mod_cast abs_besselJ_natCast_le_one n t

/-- Exponential series majorant $|J_k(t)| \le \frac{(|t|/2)^k}{k!} e^{t^2/4}$ for `k : ℕ`. -/
theorem abs_besselJ_natCast_le_pow_div_factorial_mul_exp (k : ℕ) (t : ℝ) :
    |besselJ (k : ℝ) t| ≤ (|t| / 2) ^ k / k.factorial * exp (t ^ 2 / 4) := by
  have hle (m : ℕ) :
      |(-1 : ℝ) ^ m * (t / 2) ^ (2 * m + k) / ((m.factorial : ℝ) * (m + k).factorial)| ≤
        (|t| / 2) ^ k / (k.factorial : ℝ) * ((t ^ 2 / 4) ^ m / (m.factorial : ℝ)) := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ) * (m + k).factorial),
      abs_pow, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos, pow_add, pow_mul, div_pow,
      sq_abs]
    have hden : (m.factorial : ℝ) * k.factorial ≤ (m.factorial : ℝ) * (m + k).factorial :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left k m)))
        (Nat.cast_nonneg _)
    norm_num
    exact (div_le_div_of_nonneg_left (by positivity)
      (by positivity : (0 : ℝ) < (m.factorial : ℝ) * k.factorial) hden).trans_eq (by ring)
  have hexp : HasSum (fun m : ℕ ↦ (t ^ 2 / 4) ^ m / (m.factorial : ℝ)) (exp (t ^ 2 / 4)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (t ^ 2 / 4)
  exact le_of_tendsto_of_tendsto'
    ((continuous_abs.tendsto _).comp (hasSum_besselJ_natCast k t).tendsto_sum_nat)
    ((hexp.mul_left ((|t| / 2) ^ k / (k.factorial : ℝ))).tendsto_sum_nat)
    fun N ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ hle m)

/-- For every `t : ℝ`, the bi-infinite integer Bessel sequence `k ↦ |J_k(t)|` is summable. -/
theorem summable_abs_besselJ_intCast (t : ℝ) :
    Summable fun k : ℤ ↦ |besselJ (k : ℝ) t| := by
  have hnat : Summable fun k : ℕ ↦ |besselJ (k : ℝ) t| :=
    (((NormedSpace.expSeries_div_hasSum_exp (|t| / 2)).summable).mul_right
      (exp (t ^ 2 / 4))).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦
      abs_besselJ_natCast_le_pow_div_factorial_mul_exp k t
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa using hnat, hnat.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_⟩
  rw [besselJ_neg_intCast, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, Int.cast_natCast]

private lemma alternating_hasSum_bounds {c : ℕ → ℝ} {S : ℝ}
    (hc_anti : ∀ r, c (r + 1) ≤ c r) (hS : HasSum (fun r ↦ (-1 : ℝ) ^ r * c r) S) :
    c 0 - c 1 ≤ S ∧ S ≤ c 0 ∧ S ≤ c 0 - c 1 + c 2 := by
  let s : ℕ → ℝ := fun n ↦ ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * c r
  have heven_mono : Monotone (fun N : ℕ ↦ s (2 * N)) := monotone_nat_of_le_succ fun N ↦ by
    dsimp only [s]
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Even.neg_one_pow ⟨N, by ring⟩, Odd.neg_one_pow ⟨N, rfl⟩]; linarith [hc_anti (2 * N)]
  have hodd_anti : Antitone (fun N : ℕ ↦ s (2 * N + 1)) := antitone_nat_of_succ_le fun N ↦ by
    dsimp only [s]
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Odd.neg_one_pow ⟨N, rfl⟩, Even.neg_one_pow ⟨N + 1, by ring⟩]
    linarith [hc_anti (2 * N + 1)]
  have heven_lim := hS.tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N two_pos) tendsto_id)
  have hodd_lim := hS.tendsto_sum_nat.comp (tendsto_atTop_mono
    (fun N ↦ (Nat.le_mul_of_pos_left N two_pos).trans (Nat.le_succ _)) tendsto_id)
  refine ⟨by simpa [s, Finset.sum_range_succ, sub_eq_add_neg] using
      ge_of_tendsto heven_lim (eventually_atTop.mpr ⟨1, fun N hN ↦ heven_mono hN⟩),
    by simpa [s] using le_of_tendsto hodd_lim (eventually_atTop.mpr ⟨0, fun N hN ↦ hodd_anti hN⟩),
    ?_⟩
  have hup1 := le_of_tendsto hodd_lim (eventually_atTop.mpr ⟨1, fun N hN ↦ hodd_anti hN⟩)
  have hs3 : s 3 = c 0 - c 1 + c 2 := by simp [s, Finset.sum_range_succ]; ring
  exact hs3 ▸ hup1

/-- **Alternating-series Bessel bounds on `[0, 2]`**:
$\frac{(t/2)^k}{k!}(1 - \frac{t^2}{4(k+1)}) \le J_k(t) \le \frac{(t/2)^k}{k!}$. -/
theorem besselJ_natCast_bounds_of_mem_Icc (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    (t / 2) ^ k / k.factorial * (1 - t ^ 2 / (4 * ((k : ℝ) + 1))) ≤ besselJ (k : ℝ) t ∧
      besselJ (k : ℝ) t ≤ (t / 2) ^ k / k.factorial := by
  let x : ℝ := t ^ 2 / 4
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by dsimp only [x]; nlinarith [ht.1, ht.2]
  let c : ℕ → ℝ := fun r ↦ (k.factorial : ℝ) * x ^ r / ((r.factorial : ℝ) * (r + k).factorial)
  have hc_anti (r : ℕ) : c (r + 1) ≤ c r := div_le_div₀ (by positivity)
    (by rw [pow_succ]; exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (pow_nonneg hx0 r) hx1) (by positivity))
    (by positivity) (by gcongr <;> omega)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · cases k with
    | zero => simp
    | succ k =>
      simp [besselJ_zero, (by positivity : (k : ℝ) + 1 ≠ 0), zero_pow (Nat.succ_ne_zero k)]
  · set A : ℝ := (t / 2) ^ k / k.factorial
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hS : HasSum (fun r ↦ (-1 : ℝ) ^ r * c r) (A⁻¹ * besselJ (k : ℝ) t) := by
      refine ((hasSum_besselJ_natCast k t).mul_left A⁻¹).congr_fun fun r ↦ ?_
      dsimp only [A, c, x]
      rw [pow_add, pow_mul, show (t / 2) ^ 2 = t ^ 2 / 4 by ring]
      field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, pow_ne_zero k (by linarith : t / 2 ≠ 0)]
    obtain ⟨hlow, hup, _⟩ := alternating_hasSum_bounds hc_anti hS
    have hc0 : c 0 = 1 := by dsimp only [c]; simp [Nat.factorial_ne_zero]
    have hc1 : c 1 = t ^ 2 / (4 * ((k : ℝ) + 1)) := by
      dsimp only [c, x]
      rw [Nat.factorial_one, pow_one, show 1 + k = k + 1 by omega, Nat.factorial_succ]
      push_cast; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
    rw [hc0, hc1] at hlow; rw [hc0] at hup
    exact ⟨by have := mul_le_mul_of_nonneg_left hlow hA_pos.le
              rwa [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul] at this,
      by have := mul_le_mul_of_nonneg_left hup hA_pos.le
         rwa [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul, mul_one] at this⟩

/-- **Two-sided quartic bounds for $J_0(t)$ on `|t| ≤ 2`**:
$1 - \frac{t^2}{4} \le J_0(t) \le 1 - \frac{t^2}{4} + \frac{t^4}{64}$. -/
theorem besselJ_zero_bounds_of_abs_le_two {t : ℝ} (ht : |t| ≤ 2) :
    1 - t ^ 2 / 4 ≤ besselJ 0 t ∧ besselJ 0 t ≤ 1 - t ^ 2 / 4 + t ^ 4 / 64 := by
  let x : ℝ := t ^ 2 / 4
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by dsimp only [x]; nlinarith [abs_le.mp ht]
  let c : ℕ → ℝ := fun r ↦ x ^ r / ((r.factorial : ℝ) * r.factorial)
  have hc_anti (r : ℕ) : c (r + 1) ≤ c r := div_le_div₀ (by positivity)
    (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hx0 r) hx1)
    (by positivity) (by gcongr <;> omega)
  have hS : HasSum (fun r ↦ (-1 : ℝ) ^ r * c r) (besselJ 0 t) := by
    have hraw := hasSum_besselJ_natCast 0 t; push_cast at hraw
    refine hraw.congr_fun fun r ↦ ?_; dsimp only [c, x]
    rw [show 2 * r + 0 = 2 * r by omega, add_zero, pow_mul, show (t / 2) ^ 2 = t ^ 2 / 4 by ring]
    ring
  obtain ⟨hlow, _, hup2⟩ := alternating_hasSum_bounds hc_anti hS
  have hc0 : c 0 = 1 := by simp [c]
  have hc1 : c 1 = t ^ 2 / 4 := by simp [c, x]
  have hc2 : c 2 = t ^ 4 / 64 := by dsimp only [c, x]; norm_num; ring
  exact ⟨by linarith, by linarith⟩

/-- Cosine integral representation
$J_0(t) = \frac{1}{2\pi} \int_0^{2\pi} \cos(t \cos\varphi)\,d\varphi$. -/
theorem besselJ_zero_eq_inv_two_pi_mul_integral_cos_cos (t : ℝ) :
    besselJ 0 t = (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, cos (t * cos φ) := by
  have h := congrArg Complex.reCLM (integral_exp_I_mul_cos_sub t 0)
  have hcont : IntervalIntegrable
      (fun φ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (cos (φ - 0) : ℂ))) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
  rw [← Complex.reCLM.intervalIntegral_comp_comm hcont] at h
  have hre : Complex.reCLM ((2 : ℂ) * (π : ℂ) * (besselJ 0 t : ℂ)) = 2 * π * besselJ 0 t := by
    change ((2 : ℂ) * (π : ℂ) * (besselJ 0 t : ℂ)).re = 2 * π * besselJ 0 t
    rw [show (2 : ℂ) * (π : ℂ) * (besselJ 0 t : ℂ) = ((2 * π * besselJ 0 t : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re]
  have hfun : (∫ φ in (0 : ℝ)..2 * π,
        Complex.reCLM (Complex.exp (Complex.I * (t : ℂ) * (cos (φ - 0) : ℂ)))) =
      ∫ φ in (0 : ℝ)..2 * π, cos (t * cos φ) :=
    intervalIntegral.integral_congr fun φ _ ↦ by
      change (Complex.exp (Complex.I * (t : ℂ) * (cos (φ - 0) : ℂ))).re = cos (t * cos φ)
      rw [show Complex.I * (t : ℂ) * (cos (φ - 0) : ℂ) = ((t * cos φ : ℝ) : ℂ) * Complex.I by
        rw [sub_zero]; push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [hre, hfun] at h; field_simp [(by positivity : (2 * π : ℝ) ≠ 0)]; linarith

private lemma abs_div_sqrt_le_two_of_sq_lt {s : ℝ} {n : ℕ} (hn_gt : s ^ 2 + 1 < (n : ℝ)) :
    |s / √(n : ℝ)| ≤ 2 := by
  have hn_pos : (0 : ℝ) < n := by nlinarith [sq_nonneg s]
  rw [abs_div, abs_of_pos (sqrt_pos.mpr hn_pos), div_le_iff₀ (sqrt_pos.mpr hn_pos)]
  have hsq : |s| ^ 2 ≤ (2 * √(n : ℝ)) ^ 2 := by rw [sq_abs, mul_pow, sq_sqrt hn_pos.le]; linarith
  nlinarith [abs_nonneg s, sqrt_nonneg (n : ℝ)]

/-- **Gaussian scaling limit of $J_0$**: for every `s : ℝ`,
$J_0(s / \sqrt{n})^n \to e^{-s^2 / 4}$ as $n \to \infty$. -/
theorem tendsto_besselJ_zero_div_sqrt_pow (s : ℝ) :
    Tendsto (fun n : ℕ ↦ besselJ 0 (s / √(n : ℝ)) ^ n) atTop (𝓝 (exp (-s ^ 2 / 4))) := by
  let g : ℝ → ℝ := fun u ↦ log (1 - u * (s ^ 2 / 4))
  have hg_deriv : HasDerivAt g (-(s ^ 2 / 4)) 0 := by
    have hinner := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (s ^ 2 / 4))
    rw [zero_sub, one_mul] at hinner; simpa [g] using hinner.log (by norm_num)
  have hu_nhds : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_nhds_zero_nat
      (by filter_upwards [eventually_gt_atTop 0] with n hn
          exact Set.mem_compl_singleton_iff.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')))
  have hlow_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * log (1 - s ^ 2 / (4 * (n : ℝ))))
      atTop (𝓝 (-s ^ 2 / 4)) := by
    have hslope := hg_deriv.tendsto_slope_zero.comp hu_nhds
    rw [show -(s ^ 2 / 4) = -s ^ 2 / 4 by ring] at hslope
    refine hslope.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n _
    dsimp only [Function.comp_apply, smul_eq_mul, g]
    rw [zero_mul, sub_zero, log_one, sub_zero, zero_add, inv_inv]; congr 2; ring
  have hup_lim : Tendsto (fun n : ℕ ↦ -s ^ 2 / 4 + s ^ 4 / (64 * (n : ℝ)))
      atTop (𝓝 (-s ^ 2 / 4)) := by
    have h0 := tendsto_inv_atTop_nhds_zero_nat.const_mul (s ^ 4 / 64)
    rw [mul_zero] at h0
    have hsum := (tendsto_const_nhds (x := -s ^ 2 / 4)).add h0
    rw [add_zero] at hsum; exact hsum.congr fun n ↦ by ring
  obtain ⟨N, hN⟩ := exists_nat_gt (s ^ 2 + 1)
  have hlog_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * log (besselJ 0 (s / √(n : ℝ))))
      atTop (𝓝 (-s ^ 2 / 4)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop N] with n hn
      have hn_gt : s ^ 2 + 1 < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
      have hn_pos : (0 : ℝ) < n := by nlinarith [sq_nonneg s]
      have hb := (besselJ_zero_bounds_of_abs_le_two (abs_div_sqrt_le_two_of_sq_lt hn_gt)).1
      rw [div_pow, sq_sqrt hn_pos.le, show s ^ 2 / n / 4 = s ^ 2 / (4 * (n : ℝ)) by ring] at hb
      exact mul_le_mul_of_nonneg_left
        (log_le_log (by rw [sub_pos, div_lt_one (by positivity)]; linarith) hb) hn_pos.le
    · filter_upwards [eventually_ge_atTop N] with n hn
      have hn_gt : s ^ 2 + 1 < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
      have hn_pos : (0 : ℝ) < n := by nlinarith [sq_nonneg s]
      obtain ⟨hb1, hb2⟩ := besselJ_zero_bounds_of_abs_le_two (abs_div_sqrt_le_two_of_sq_lt hn_gt)
      rw [div_pow, sq_sqrt hn_pos.le, show s ^ 2 / n / 4 = s ^ 2 / (4 * (n : ℝ)) by ring] at hb1 hb2
      rw [div_pow, show √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 by ring, sq_sqrt hn_pos.le,
        show s ^ 4 / (n : ℝ) ^ 2 / 64 = s ^ 4 / (64 * (n : ℝ) ^ 2) by ring] at hb2
      have hpos : 0 < besselJ 0 (s / √(n : ℝ)) := lt_of_lt_of_le
        (by rw [sub_pos, div_lt_one (by positivity)]; linarith) hb1
      have hlog_le : log (besselJ 0 (s / √(n : ℝ))) ≤
          -(s ^ 2 / (4 * (n : ℝ))) + s ^ 4 / (64 * (n : ℝ) ^ 2) :=
        (log_le_sub_one_of_pos hpos).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left hlog_le hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
  refine ((continuous_exp.tendsto _).comp hlog_lim).congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn_gt : s ^ 2 + 1 < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
  have hn_pos : (0 : ℝ) < n := by nlinarith [sq_nonneg s]
  have hb1 := (besselJ_zero_bounds_of_abs_le_two (abs_div_sqrt_le_two_of_sq_lt hn_gt)).1
  rw [div_pow, sq_sqrt hn_pos.le, show s ^ 2 / n / 4 = s ^ 2 / (4 * (n : ℝ)) by ring] at hb1
  have hpos : 0 < besselJ 0 (s / √(n : ℝ)) := lt_of_lt_of_le
    (by rw [sub_pos, div_lt_one (by positivity)]; linarith) hb1
  dsimp only [Function.comp_apply]; rw [exp_nat_mul, exp_log hpos]

/-- Small-argument scaling limit $2\sqrt{n}\,J_1(s / \sqrt{n}) \to s$ for all `s : ℝ`. -/
theorem tendsto_two_mul_sqrt_mul_besselJ_one_div_sqrt (s : ℝ) :
    Tendsto (fun n : ℕ ↦ 2 * √(n : ℝ) * besselJ 1 (s / √(n : ℝ))) atTop (𝓝 s) := by
  have hnonneg (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun n : ℕ ↦ 2 * √(n : ℝ) * besselJ 1 (t / √(n : ℝ))) atTop (𝓝 t) := by
    have hlow_lim : Tendsto (fun n : ℕ ↦ t * (1 - t ^ 2 / (8 * (n : ℝ)))) atTop (𝓝 t) := by
      have h0 := tendsto_inv_atTop_nhds_zero_nat.const_mul (t ^ 2 / 8); rw [mul_zero] at h0
      have hmul := (tendsto_const_nhds (x := t)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
      rw [sub_zero, mul_one] at hmul; exact hmul.congr fun n ↦ by ring
    obtain ⟨N, hN⟩ := exists_nat_gt (t ^ 2 + 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop N] with n hn
      have hn_gt : t ^ 2 + 1 < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
      have hn_pos : (0 : ℝ) < n := by nlinarith [sq_nonneg t]
      have hb := (besselJ_natCast_bounds_of_mem_Icc 1 ⟨by positivity,
        (le_abs_self _).trans (abs_div_sqrt_le_two_of_sq_lt hn_gt)⟩).1
      push_cast at hb
      refine (le_of_eq ?_).trans
        (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * √(n : ℝ)))
      have hsq : √(n : ℝ) ≠ 0 := (sqrt_pos.mpr hn_pos).ne'
      norm_num; field_simp [hsq]; rw [sq_sqrt hn_pos.le]; ring
    · filter_upwards [eventually_ge_atTop N] with n hn
      have hn_gt : t ^ 2 + 1 < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
      have hn_pos : (0 : ℝ) < n := by nlinarith [sq_nonneg t]
      have hb := (besselJ_natCast_bounds_of_mem_Icc 1 ⟨by positivity,
        (le_abs_self _).trans (abs_div_sqrt_le_two_of_sq_lt hn_gt)⟩).2
      push_cast at hb
      refine (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * √(n : ℝ))).trans
        (le_of_eq ?_)
      have hsq : √(n : ℝ) ≠ 0 := (sqrt_pos.mpr hn_pos).ne'
      norm_num; field_simp [hsq]
  rcases le_or_gt 0 s with hs | hs
  · exact hnonneg s hs
  · have hneg := (hnonneg (-s) (by linarith)).neg; rw [neg_neg] at hneg
    exact hneg.congr fun n ↦ by
      rw [show -s / √(n : ℝ) = -(s / √(n : ℝ)) by ring, odd_besselJ_one]; ring

end Real

/-! ### 2. Jacobi–Anger Laurent Generating Functions and Fourier Extractions on `Circle` -/

namespace Circle

private lemma continuous_coe_circle : Continuous fun z : Circle ↦ (z : ℂ) :=
  continuous_subtype_val.comp (continuous_id (X := Circle))

private lemma continuous_coe_zpow_circle (k : ℤ) : Continuous fun z : Circle ↦ (z : ℂ) ^ k := by
  have h : (fun z : Circle ↦ (z : ℂ) ^ k) =
      (fun z : Circle ↦ (z : ℂ)) ∘ fun z : Circle ↦ z ^ k := funext fun z ↦ (coe_zpow z k).symm
  rw [h]; exact continuous_coe_circle.comp (continuous_zpow k)

private lemma norm_toContinuousMap_le_one (χ : PontryaginDual Circle) :
    ‖PontryaginDual.toContinuousMap χ‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr fun z ↦
    (PontryaginDual.norm_toContinuousMap_apply χ z).le

private lemma integral_haarProb_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Circle → E) :
    ∫ z : Circle, f z ∂TauCeti.haarProb Circle =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, f (Circle.exp θ) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let e : Multiplicative (AddCircle (2 * Real.pi)) →* Circle :=
    AddCircle.toCircle_addChar.toMonoidHom
  have he : MeasurePreserving e (TauCeti.haarProb (Multiplicative (AddCircle (2 * Real.pi))))
      (TauCeti.haarProb Circle) := MonoidHom.measurePreserving AddCircle.continuous_toCircle
    (fun z ↦ by
      obtain ⟨θ, hθ⟩ :=
        (AddCircle.homeomorphCircle (T := 2 * Real.pi) Real.two_pi_pos.ne').surjective z
      exact ⟨Multiplicative.ofAdd θ, (AddCircle.homeomorphCircle_apply _ θ).symm.trans hθ⟩)
    (by simp)
  have hmap := he.comp (TauCeti.measurePreserving_ofAdd_haarAddCircle (T := 2 * Real.pi))
  have hmeas : MeasurableEmbedding (fun θ : AddCircle (2 * Real.pi) ↦ AddCircle.toCircle θ) := by
    convert (AddCircle.homeomorphCircle (T := 2 * Real.pi) Real.two_pi_pos.ne').measurableEmbedding
      using 1
    funext θ; exact (AddCircle.homeomorphCircle_apply _ θ).symm
  have hparam (θ : ℝ) : AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) = Circle.exp θ := by
    rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]
  rw [← hmap.integral_comp hmeas f, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage _ 0]
  simp only [e, Function.comp_apply, AddChar.toMonoidHom_apply, AddCircle.toCircle_addChar,
    AddChar.coe_mk, toAdd_ofAdd, zero_add, hparam]

/-- The sine-phase Jacobi–Anger generating function
$z \mapsto \exp\bigl(\frac{t}{2}(z - z^{-1})\bigr)$ in `C(Circle, ℂ)`. -/
def besselSineGen (t : ℝ) : C(Circle, ℂ) where
  toFun z := Complex.exp (((t : ℂ) / 2) * ((z : ℂ) - (z : ℂ)⁻¹))
  continuous_toFun := Complex.continuous_exp.comp (continuous_const.mul
    (continuous_coe_circle.sub ((continuous_coe_zpow_circle (-1)).congr fun _ ↦ zpow_neg_one _)))

/-- Defining formula for `Circle.besselSineGen`. -/
theorem besselSineGen_def (t : ℝ) (z : Circle) :
    besselSineGen t z = Complex.exp (((t : ℂ) / 2) * ((z : ℂ) - (z : ℂ)⁻¹)) := by
  rw [besselSineGen]; rfl

@[simp, grind =]
theorem besselSineGen_apply (t : ℝ) (z : Circle) :
    besselSineGen t z = Complex.exp (((t : ℂ) / 2) * ((z : ℂ) - (z : ℂ)⁻¹)) :=
  besselSineGen_def t z

/-- `Circle.besselSineGen t` is unimodular everywhere on `Circle`. -/
theorem norm_besselSineGen_apply (t : ℝ) (z : Circle) : ‖besselSineGen t z‖ = 1 := by
  rw [besselSineGen_apply, ← coe_inv, coe_inv_eq_conj,
    show ((t : ℂ) / 2) * ((z : ℂ) - starRingEnd ℂ (z : ℂ)) =
      ((t * (z : ℂ).im : ℝ) : ℂ) * Complex.I by rw [Complex.sub_conj]; push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- The cosine-phase Jacobi–Anger generating function
$z \mapsto \exp\bigl(\frac{i t}{2}(z + z^{-1})\bigr)$ in `C(Circle, ℂ)`. -/
def besselCosineGen (t : ℝ) : C(Circle, ℂ) where
  toFun z := Complex.exp ((Complex.I * (t : ℂ) / 2) * ((z : ℂ) + (z : ℂ)⁻¹))
  continuous_toFun := Complex.continuous_exp.comp (continuous_const.mul
    (continuous_coe_circle.add ((continuous_coe_zpow_circle (-1)).congr fun _ ↦ zpow_neg_one _)))

/-- Defining formula for `Circle.besselCosineGen`. -/
theorem besselCosineGen_def (t : ℝ) (z : Circle) :
    besselCosineGen t z = Complex.exp ((Complex.I * (t : ℂ) / 2) * ((z : ℂ) + (z : ℂ)⁻¹)) := by
  rw [besselCosineGen]; rfl

@[simp, grind =]
theorem besselCosineGen_apply (t : ℝ) (z : Circle) :
    besselCosineGen t z = Complex.exp ((Complex.I * (t : ℂ) / 2) * ((z : ℂ) + (z : ℂ)⁻¹)) :=
  besselCosineGen_def t z

/-- `Circle.besselCosineGen t` is unimodular everywhere on `Circle`. -/
theorem norm_besselCosineGen_apply (t : ℝ) (z : Circle) : ‖besselCosineGen t z‖ = 1 := by
  rw [besselCosineGen_apply, ← coe_inv, coe_inv_eq_conj,
    show (Complex.I * (t : ℂ) / 2) * ((z : ℂ) + starRingEnd ℂ (z : ℂ)) =
      ((t * (z : ℂ).re : ℝ) : ℂ) * Complex.I by rw [Complex.add_conj]; push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Haar Fourier extraction
$\int_{\mathbb{T}} \exp(\frac{i t}{2}(z + z^{-1})) z^k\,d\mu_{\mathbb{T}}(z) =
i^{|k|} J_{|k|}(t)$. -/
theorem integral_besselCosineGen_mul_zpow (t : ℝ) (k : ℤ) :
    ∫ z : Circle, besselCosineGen t z * (z : ℂ) ^ k ∂TauCeti.haarProb Circle =
      Complex.I ^ k.natAbs * (Real.besselJ (k.natAbs : ℝ) t : ℂ) := by
  have hnat (n : ℕ) :
      ∫ z : Circle, besselCosineGen t z * (z : ℂ) ^ (n : ℤ) ∂TauCeti.haarProb Circle =
        Complex.I ^ n * (Real.besselJ (n : ℝ) t : ℂ) := by
    rw [integral_haarProb_eq_intervalIntegral, Complex.real_smul]
    have hcongr : (∫ θ in (0 : ℝ)..2 * Real.pi,
          besselCosineGen t (Circle.exp θ) * (Circle.exp θ : ℂ) ^ (n : ℤ)) =
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          Complex.exp (Complex.I * (n : ℂ) * ((θ : ℂ) - ((0 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (t : ℂ) * (Real.cos (θ - 0) : ℂ)) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        rw [besselCosineGen_apply, zpow_natCast, ← coe_pow, ← exp_nsmul, nsmul_eq_mul,
          ← coe_inv, ← exp_neg, coe_exp, coe_exp, coe_exp]
        have hcos : ((Complex.exp ((θ : ℂ) * Complex.I) +
            Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) : ℂ) = 2 * (Real.cos θ : ℂ) := by
          rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
          push_cast; ring
        rw [show (Complex.I * (t : ℂ) / 2) *
            (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) =
            Complex.I * (t : ℂ) * (Real.cos (θ - 0) : ℂ) by rw [hcos, sub_zero]; ring,
          show (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I =
            Complex.I * (n : ℂ) * ((θ : ℂ) - ((0 : ℝ) : ℂ)) by push_cast; ring]; ring
    have hja := Real.integral_jacobiAnger_sub n t 0
    push_cast at hcongr hja ⊢; rw [hcongr, hja]
    field_simp [(by norm_cast; positivity : (2 * (Real.pi : ℂ)) ≠ 0)]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using hnat n
  · rw [Int.natAbs_neg, Int.natAbs_natCast, ← hnat n,
      ← MeasureTheory.integral_inv_eq_self (μ := TauCeti.haarProb Circle)
        (fun z : Circle ↦ besselCosineGen t z * (z : ℂ) ^ (-(n : ℤ)))]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [besselCosineGen_apply, besselCosineGen_apply, coe_inv, inv_inv,
        add_comm ((z : ℂ)⁻¹), inv_zpow, ← zpow_neg, neg_neg])

/-- Absolute norm summability of the Jacobi–Anger Laurent series in `C(Circle, ℂ)`. -/
theorem summable_norm_besselSineGen_laurent (t : ℝ) :
    Summable fun k : ℤ ↦
      ‖(Real.besselJ (k : ℝ) t : ℂ) •
        PontryaginDual.toContinuousMap (PontryaginDual.zpowHom k)‖ := by
  refine (Real.summable_abs_besselJ_intCast t).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_toContinuousMap_le_one _)

/-- **Uniform Jacobi–Anger cosine Laurent expansion in `C(Circle, ℂ)`**:
$\exp(-\frac{i t}{2}(z + z^{-1})) = \sum_{k \in \mathbb{Z}} (-i)^{|k|} J_{|k|}(t)\,z^k$. -/
theorem hasSum_besselCosineGen_neg (t : ℝ) :
    HasSum (fun k : ℤ ↦ ((-Complex.I) ^ k.natAbs * (Real.besselJ (k.natAbs : ℝ) t : ℂ)) •
      PontryaginDual.toContinuousMap (PontryaginDual.zpowHom k)) (besselCosineGen (-t)) := by
  classical
  let term : ℤ → C(Circle, ℂ) := fun k ↦
    ((-Complex.I) ^ k.natAbs * (Real.besselJ (k.natAbs : ℝ) t : ℂ)) •
      PontryaginDual.toContinuousMap (PontryaginDual.zpowHom k)
  have hsum_norm : Summable fun k : ℤ ↦ ‖term k‖ := by
    refine (Real.summable_abs_besselJ_intCast t).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    dsimp only [term]
    rw [norm_smul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (norm_toContinuousMap_le_one _)).trans_eq ?_
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · simp
    · rw [Real.besselJ_neg_intCast, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]; simp
  set S : C(Circle, ℂ) := ∑' k : ℤ, term k
  have hS : HasSum term S := hsum_norm.of_norm.hasSum
  suffices hEq : S = besselCosineGen (-t) by rwa [← hEq]
  refine PontryaginDual.eq_of_forall_fourierCoeff_eq fun χ ↦ ?_
  obtain ⟨m, rfl⟩ := PontryaginDual.surjective_zpowHom χ
  have hLHS : PontryaginDual.fourierCoeff S (PontryaginDual.zpowHom m) =
      (-Complex.I) ^ m.natAbs * (Real.besselJ (m.natAbs : ℝ) t : ℂ) := by
    have hmap :=
      (PaperLib.PontryaginDual.pontryaginFourierCoeffCLM (PontryaginDual.zpowHom m)).hasSum hS
    rw [PaperLib.PontryaginDual.pontryaginFourierCoeffCLM_apply] at hmap
    refine hmap.unique ?_
    convert hasSum_ite_eq m ((-Complex.I) ^ m.natAbs * (Real.besselJ (m.natAbs : ℝ) t : ℂ)) using 1
    funext k; dsimp only [Function.comp_apply, term]
    rw [map_smul, PaperLib.PontryaginDual.pontryaginFourierCoeffCLM_apply,
      PontryaginDual.fourierCoeff_toContinuousMap, smul_eq_mul]
    simp only [PontryaginDual.zpowHom_injective.eq_iff, @eq_comm _ m k]
    split_ifs with hkm <;> [subst hkm; skip] <;> ring
  have hRHS : PontryaginDual.fourierCoeff (besselCosineGen (-t)) (PontryaginDual.zpowHom m) =
      (-Complex.I) ^ m.natAbs * (Real.besselJ (m.natAbs : ℝ) t : ℂ) := by
    rw [PontryaginDual.fourierCoeff_def, show (∫ g : Circle,
          star (PontryaginDual.zpowHom m g : ℂ) * besselCosineGen (-t) g
          ∂TauCeti.haarProb Circle) =
        ∫ z : Circle, besselCosineGen (-t) z * (z : ℂ) ^ (-m) ∂TauCeti.haarProb Circle from
      integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only; rw [Complex.star_def, PontryaginDual.zpowHom_apply, ← coe_inv_eq_conj,
          ← zpow_neg, coe_zpow, mul_comm]),
      integral_besselCosineGen_mul_zpow (-t) (-m), Int.natAbs_neg, Real.besselJ_natCast_neg]
    push_cast; rw [← mul_assoc, ← mul_pow]; ring
  exact hLHS.trans hRHS.symm

/-- Pointwise evaluation of the Jacobi–Anger cosine Laurent series on `Circle`. -/
theorem hasSum_besselCosineGen_neg_apply (t : ℝ) (z : Circle) :
    HasSum (fun k : ℤ ↦
        ((-Complex.I) ^ k.natAbs * (Real.besselJ (k.natAbs : ℝ) t : ℂ)) * (z : ℂ) ^ k)
      (Complex.exp (-(Complex.I * (t : ℂ) / 2) * ((z : ℂ) + (z : ℂ)⁻¹))) := by
  have heval := (ContinuousMap.evalCLM ℂ z).hasSum (hasSum_besselCosineGen_neg t)
  rw [ContinuousMap.evalCLM_apply, besselCosineGen_apply, Complex.ofReal_neg,
    show Complex.I * -(t : ℂ) / 2 = -(Complex.I * (t : ℂ) / 2) by ring] at heval
  exact heval.congr_fun fun k ↦ by
    rw [ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      PontryaginDual.toContinuousMap_apply, PontryaginDual.zpowHom_apply, coe_zpow]

/-- **Uniform Jacobi–Anger sine Laurent expansion in `C(Circle, ℂ)`**:
$\exp(\frac{t}{2}(z - z^{-1})) = \sum_{k \in \mathbb{Z}} J_k(t)\,z^k$. -/
theorem hasSum_besselSineGen (t : ℝ) :
    HasSum (fun k : ℤ ↦ (Real.besselJ (k : ℝ) t : ℂ) •
      PontryaginDual.toContinuousMap (PontryaginDual.zpowHom k)) (besselSineGen t) := by
  let w₀ : Circle := Circle.exp (Real.pi / 2)
  have hw₀ : (w₀ : ℂ) = Complex.I := by
    rw [coe_exp, show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2) * Complex.I by
      push_cast; rfl, Complex.exp_pi_div_two_mul_I]
  let T : C(Circle, ℂ) →L[ℂ] C(Circle, ℂ) :=
    PaperLib.ContinuousMap.leftTranslateCLM ℂ Circle w₀⁻¹
  have hT_gen : T (besselCosineGen (-t)) = besselSineGen t := by
    ext z; dsimp only [T]
    rw [PaperLib.ContinuousMap.leftTranslateCLM_apply, inv_inv, besselCosineGen_apply,
      besselSineGen_apply, coe_mul, mul_inv, hw₀, Complex.inv_I]
    congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hT_sum := T.hasSum (hasSum_besselCosineGen_neg t); rw [hT_gen] at hT_sum
  refine hT_sum.congr_fun fun k ↦ ?_
  ext z; dsimp only [Function.comp_apply, T]
  rw [map_smul, ContinuousMap.coe_smul, ContinuousMap.coe_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, PaperLib.ContinuousMap.leftTranslateCLM_apply, inv_inv,
    PontryaginDual.toContinuousMap_apply, PontryaginDual.toContinuousMap_apply,
    PontryaginDual.zpowHom_apply, PontryaginDual.zpowHom_apply, mul_zpow, coe_mul,
    coe_zpow, coe_zpow, hw₀, ← mul_assoc]
  congr 1; symm
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [Int.natAbs_natCast, zpow_natCast, Int.cast_natCast, ← mul_rotate, ← mul_pow,
      mul_neg, Complex.I_mul_I, neg_neg, one_pow, one_mul]
  · rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, Real.besselJ_neg_intCast,
      Int.cast_natCast]
    have hI : (-Complex.I) ^ n * (Complex.I ^ n)⁻¹ = (-1 : ℂ) ^ n := by
      rw [← inv_pow, Complex.inv_I, ← mul_pow, neg_mul_neg, Complex.I_mul_I]
    push_cast; rw [zpow_natCast, show (-Complex.I) ^ n * (Real.besselJ (n : ℝ) t : ℂ) *
      (Complex.I ^ n)⁻¹ = ((-Complex.I) ^ n * (Complex.I ^ n)⁻¹) * (Real.besselJ (n : ℝ) t : ℂ)
      by ring, hI]

/-- Pointwise evaluation of the Jacobi–Anger sine Laurent series on `Circle`. -/
theorem hasSum_besselSineGen_apply (t : ℝ) (z : Circle) :
    HasSum (fun k : ℤ ↦ (Real.besselJ (k : ℝ) t : ℂ) * (z : ℂ) ^ k)
      (Complex.exp (((t : ℂ) / 2) * ((z : ℂ) - (z : ℂ)⁻¹))) := by
  have heval := (ContinuousMap.evalCLM ℂ z).hasSum (hasSum_besselSineGen t)
  rw [ContinuousMap.evalCLM_apply, besselSineGen_apply] at heval
  exact heval.congr_fun fun k ↦ by
    rw [ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      PontryaginDual.toContinuousMap_apply, PontryaginDual.zpowHom_apply, coe_zpow]

/-- Haar Fourier extraction
$\int_{\mathbb{T}} \exp(\frac{t}{2}(z - z^{-1})) z^{-k}\,d\mu_{\mathbb{T}}(z) = J_k(t)$. -/
theorem integral_besselSineGen_mul_zpow_neg (t : ℝ) (k : ℤ) :
    ∫ z : Circle, besselSineGen t z * (z : ℂ) ^ (-k) ∂TauCeti.haarProb Circle =
      (Real.besselJ (k : ℝ) t : ℂ) := by
  classical
  rw [show ∫ z : Circle, besselSineGen t z * (z : ℂ) ^ (-k) ∂TauCeti.haarProb Circle =
      PontryaginDual.fourierCoeff (besselSineGen t) (PontryaginDual.zpowHom k) by
    rw [PontryaginDual.fourierCoeff_def]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [Complex.star_def, PontryaginDual.zpowHom_apply, ← coe_inv_eq_conj,
        ← zpow_neg, coe_zpow, mul_comm])]
  have hmap := (PaperLib.PontryaginDual.pontryaginFourierCoeffCLM (PontryaginDual.zpowHom k)).hasSum
    (hasSum_besselSineGen t)
  rw [PaperLib.PontryaginDual.pontryaginFourierCoeffCLM_apply] at hmap
  refine hmap.unique ?_
  convert hasSum_ite_eq k (Real.besselJ (k : ℝ) t : ℂ) using 1
  funext j
  rw [map_smul, PaperLib.PontryaginDual.pontryaginFourierCoeffCLM_apply,
    PontryaginDual.fourierCoeff_toContinuousMap, smul_eq_mul]
  simp only [PontryaginDual.zpowHom_injective.eq_iff, @eq_comm _ k j]
  split_ifs with hjk <;> [subst hjk; skip] <;> ring

/-- Symmetrized Haar extraction
$\int_{\mathbb{T}} (z^m + (-1)^m z^{-m}) \exp(-\frac{t}{2}(z - z^{-1}))\,d\mu_{\mathbb{T}}(z)
= 2 J_m(t)$. -/
theorem integral_zpow_add_neg_one_pow_mul_besselSineGen_neg (t : ℝ) (m : ℕ) :
    ∫ z : Circle, ((z : ℂ) ^ m + (-1 : ℂ) ^ m * (z : ℂ) ^ (-(m : ℤ))) * besselSineGen (-t) z
      ∂TauCeti.haarProb Circle = 2 * (Real.besselJ (m : ℝ) t : ℂ) := by
  have h1 : Integrable (fun z : Circle ↦ besselSineGen (-t) z * (z : ℂ) ^ (m : ℤ))
      (TauCeti.haarProb Circle) :=
    ((besselSineGen (-t)).continuous.mul
      (continuous_coe_zpow_circle (m : ℤ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable
      (fun z : Circle ↦ (-1 : ℂ) ^ m * (besselSineGen (-t) z * (z : ℂ) ^ (-(m : ℤ))))
      (TauCeti.haarProb Circle) :=
    (((besselSineGen (-t)).continuous.mul (continuous_coe_zpow_circle (-(m : ℤ)))).const_mul
      ((-1 : ℂ) ^ m)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show (fun z : Circle ↦
        ((z : ℂ) ^ m + (-1 : ℂ) ^ m * (z : ℂ) ^ (-(m : ℤ))) * besselSineGen (-t) z) =
      fun z : Circle ↦ besselSineGen (-t) z * (z : ℂ) ^ (m : ℤ) +
        (-1 : ℂ) ^ m * (besselSineGen (-t) z * (z : ℂ) ^ (-(m : ℤ))) from funext fun z ↦ by
      rw [zpow_natCast]; ring,
    integral_add h1 h2, integral_const_mul,
    show (m : ℤ) = -(-(m : ℤ)) from (neg_neg _).symm,
    integral_besselSineGen_mul_zpow_neg (-t) (-(m : ℤ)), neg_neg,
    integral_besselSineGen_mul_zpow_neg (-t) (m : ℤ),
    Real.besselJ_neg_intCast, Real.besselJ_intCast_neg, Int.cast_natCast]
  push_cast; rw [zpow_natCast]
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination 2 * (Real.besselJ (m : ℝ) t : ℂ) * hsq

private lemma integral_comp_re_mul_haarProb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (w : ℂ) :
    ∫ ω : Circle, f (((ω : ℂ) * w).re) ∂TauCeti.haarProb Circle =
      ∫ ζ : Circle, f (‖w‖ * (ζ : ℂ).re) ∂TauCeti.haarProb Circle := by
  by_cases hw : w = 0
  · subst hw; simp
  · let u₀ : Circle := ⟨w / ‖w‖,
      show w / ‖w‖ ∈ Metric.sphere (0 : ℂ) 1 from mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hw)]⟩
    have hw_eq : w = (‖w‖ : ℂ) * (u₀ : ℂ) :=
      (mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))).symm
    rw [← MeasureTheory.integral_mul_right_eq_self (μ := TauCeti.haarProb Circle)
      (fun ζ : Circle ↦ f (‖w‖ * (ζ : ℂ).re)) u₀]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hmul : (ω : ℂ) * w = (‖w‖ : ℂ) * ((ω : ℂ) * (u₀ : ℂ)) := by
      conv_lhs => rw [hw_eq]
      ring
    rw [hmul, Complex.re_ofReal_mul, coe_mul]

/-- Rotational Haar identity
$\int_{\omega \in \mathbb{T}} e^{i t\,\mathrm{Re}(\omega w)}\,d\mu_{\mathbb{T}}(\omega) =
J_0(\|w\| t)$. -/
theorem integral_exp_I_mul_re_haarProb (t : ℝ) (w : ℂ) :
    ∫ ω : Circle, Complex.exp (Complex.I * (t : ℂ) * (((ω : ℂ) * w).re : ℂ))
      ∂TauCeti.haarProb Circle = (Real.besselJ 0 (‖w‖ * t) : ℂ) := by
  rw [integral_comp_re_mul_haarProb (fun u ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) w]
  have h0 := integral_besselCosineGen_mul_zpow (‖w‖ * t) 0
  simp only [zpow_zero, mul_one, Int.natAbs_zero, pow_zero, one_mul, Nat.cast_zero] at h0
  rw [← h0]
  exact integral_congr_ae (Eventually.of_forall fun ζ ↦ by
    dsimp only; rw [besselCosineGen_apply, ← coe_inv, coe_inv_eq_conj, Complex.add_conj]
    congr 1; push_cast; ring)

/-- Real-part rotational Haar identity
$\int_{\omega \in \mathbb{T}} \cos(t\,\mathrm{Re}(\omega w))\,d\mu_{\mathbb{T}}(\omega) =
J_0(\|w\| t)$. -/
theorem integral_cos_mul_re_haarProb (t : ℝ) (w : ℂ) :
    ∫ ω : Circle, Real.cos (t * ((ω : ℂ) * w).re) ∂TauCeti.haarProb Circle =
      Real.besselJ 0 (‖w‖ * t) := by
  have hint : Integrable
      (fun ω : Circle ↦ Complex.exp (Complex.I * (t : ℂ) * (((ω : ℂ) * w).re : ℂ)))
      (TauCeti.haarProb Circle) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp (continuous_coe_circle.mul
        continuous_const))))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := (Complex.reCLM.integral_comp_comm hint).trans
    (congrArg Complex.reCLM (integral_exp_I_mul_re_haarProb t w))
  rw [Complex.reCLM_apply, Complex.ofReal_re] at h; rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [Complex.reCLM_apply, show Complex.I * (t : ℂ) * (((ω : ℂ) * w).re : ℂ) =
      ((t * ((ω : ℂ) * w).re : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re])

/-- Rotational Haar projection identity
$\int_{\omega \in \mathbb{T}} |\mathrm{Re}(\omega w)|\,d\mu_{\mathbb{T}}(\omega) =
\frac{2}{\pi}\|w\|$. -/
theorem integral_abs_re_mul_haarProb (w : ℂ) :
    ∫ ω : Circle, |((ω : ℂ) * w).re| ∂TauCeti.haarProb Circle = 2 / Real.pi * ‖w‖ := by
  rw [integral_comp_re_mul_haarProb (fun u ↦ |u|) w]
  have hmul : (fun ζ : Circle ↦ |‖w‖ * (ζ : ℂ).re|) = fun ζ : Circle ↦ ‖w‖ * |(ζ : ℂ).re| :=
    funext fun ζ ↦ by rw [abs_mul, abs_norm]
  rw [hmul, integral_const_mul, integral_haarProb_eq_intervalIntegral, smul_eq_mul]
  have hcongr : (∫ θ in (0 : ℝ)..2 * Real.pi, |(Circle.exp θ : ℂ).re|) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, |Real.cos θ| :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [coe_exp, Complex.exp_ofReal_mul_I_re]
  have hcont : Continuous fun θ : ℝ ↦ |Real.cos θ| := by fun_prop
  rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (3 * Real.pi / 2))
    (hcont.intervalIntegrable (3 * Real.pi / 2) (2 * Real.pi)),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (Real.pi / 2))
    (hcont.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))]
  have hc1 : (∫ θ in (0 : ℝ)..Real.pi / 2, |Real.cos θ|) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, Real.cos θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le (by positivity)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  have hc2 : (∫ θ in Real.pi / 2..3 * Real.pi / 2, |Real.cos θ|) =
      ∫ θ in Real.pi / 2..3 * Real.pi / 2, -Real.cos θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))
  have hc3 : (∫ θ in 3 * Real.pi / 2..2 * Real.pi, |Real.cos θ|) =
      ∫ θ in 3 * Real.pi / 2..2 * Real.pi, Real.cos θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ; rw [← Real.cos_sub_two_pi θ]
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩)
  rw [hc1, hc2, hc3, intervalIntegral.integral_neg, integral_cos, integral_cos, integral_cos,
    show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two, Real.cos_pi,
    Real.sin_pi_div_two, Real.sin_zero, Real.sin_two_pi]
  field_simp [Real.pi_ne_zero]; ring

end Circle

/-! ### 3. Projection Constant of $\ell_1^n(\mathbb{C})$ and $\frac{\sqrt{\pi}}{2}\sqrt{n}$ Limit -/

namespace Real

private lemma one_sub_pow_le_mul_one_sub (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - u ^ n ≤ (n : ℝ) * (1 - u) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hdecomp : 1 - u ^ (k + 1) = (1 - u ^ k) + u ^ k * (1 - u) := by rw [pow_succ]; ring
    have huk : u ^ k * (1 - u) ≤ 1 * (1 - u) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hu0 hu1) (sub_nonneg.mpr hu1)
    push_cast; linarith

private lemma integrableOn_div_sq_Ioi_of_bounds {f : ℝ → ℝ} (hf : Measurable f) {C M : ℝ}
    (h0 : ∀ t ∈ Ioc (0 : ℝ) 1, |f t| ≤ C * t ^ 2) (h1 : ∀ t ∈ Ioi (1 : ℝ), |f t| ≤ M) :
    IntegrableOn (fun t : ℝ ↦ f t / t ^ 2) (Ioi 0) := by
  have hm : Measurable (fun t : ℝ ↦ f t / t ^ 2) := hf.div (measurable_id.pow_const 2)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht.1),
      div_le_iff₀ (sq_pos_of_pos ht.1)]
    exact h0 t ht
  · refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul M).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht0), rpow_neg ht0.le, rpow_two,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (h1 t ht) (sq_nonneg t)

/-- Integrability of $t \mapsto \frac{1 - \cos(u t)}{t^2}$ on `(0, ∞)`. -/
theorem integrableOn_one_sub_cos_mul_div_sq_Ioi (u : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (1 - cos (u * t)) / t ^ 2) (Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (q := 1) (t := u)
    one_pos one_lt_two).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht; dsimp only
  rw [show -((1 : ℝ) + 1) = -2 by ring, rpow_neg ht0.le, rpow_two]; ring

/-- Singular cosine integral $\int_0^\infty \frac{1 - \cos(u t)}{t^2}\,dt = \frac{\pi}{2}|u|$. -/
theorem integral_one_sub_cos_mul_div_sq_Ioi (u : ℝ) :
    ∫ t in Ioi (0 : ℝ), (1 - cos (u * t)) / t ^ 2 = π / 2 * |u| := by
  have heq : EqOn (fun t : ℝ ↦ (1 - cos (u * t)) / t ^ 2)
      (fun t : ℝ ↦ t ^ (-((1 : ℝ) + 1)) * (1 - cos (u * t))) (Ioi 0) := fun t ht ↦ by
    have ht0 : 0 < t := ht; dsimp only
    rw [show -((1 : ℝ) + 1) = -2 by ring, rpow_neg ht0.le, rpow_two]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos one_pos one_lt_two u,
    rpow_one, show (1 : ℝ) + 1 = 2 by ring, Gamma_two, mul_one,
    show π * 1 / 2 = π / 2 by ring, sin_pi_div_two, mul_one]; ring

/-- Global quadratic estimate $1 - J_0(x) \le \frac{x^2}{2}$ for all `x : ℝ`. -/
theorem one_sub_besselJ_zero_le_sq_div_two (x : ℝ) : 1 - besselJ 0 x ≤ x ^ 2 / 2 := by
  rcases le_or_gt |x| 2 with hx | hx
  · linarith [(besselJ_zero_bounds_of_abs_le_two hx).1, sq_nonneg x]
  · have hsq : 4 < x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    linarith [(abs_le.mp (abs_besselJ_zero_le_one x)).1]

/-- Integrability of $t \mapsto \frac{1 - J_0(r t)}{t^2}$ on `(0, ∞)`. -/
theorem integrableOn_one_sub_besselJ_zero_mul_div_sq_Ioi (r : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (1 - besselJ 0 (r * t)) / t ^ 2) (Ioi 0) :=
  integrableOn_div_sq_Ioi_of_bounds
    (measurable_const.sub (continuous_besselJ_zero.measurable.comp
      (measurable_const.mul measurable_id)))
    (C := r ^ 2 / 2) (M := 2)
    (fun t _ ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (abs_besselJ_zero_le_one _)))]
      exact (one_sub_besselJ_zero_le_sq_div_two (r * t)).trans_eq (by ring))
    (fun t _ ↦ by
      have hb := abs_le.mp (abs_besselJ_zero_le_one (r * t))
      rw [abs_of_nonneg (by linarith)]; linarith)

/-- Integrability of $t \mapsto \frac{1 - J_0(t)^n}{t^2}$ on `(0, ∞)` for every `n : ℕ`. -/
theorem integrableOn_one_sub_besselJ_zero_pow_div_sq_Ioi (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (1 - besselJ 0 t ^ n) / t ^ 2) (Ioi 0) :=
  integrableOn_div_sq_Ioi_of_bounds
    (measurable_const.sub (continuous_besselJ_zero.measurable.pow_const n))
    (C := (n : ℝ) / 4) (M := 2)
    (fun t ht ↦ by
      have htabs : |t| ≤ 2 := by rw [abs_of_pos ht.1]; linarith [ht.2]
      have hb1 := (besselJ_zero_bounds_of_abs_le_two htabs).1
      have hb_up : besselJ 0 t ≤ 1 := (le_abs_self _).trans (abs_besselJ_zero_le_one t)
      have hb_nn : 0 ≤ besselJ 0 t := by nlinarith [ht.1, ht.2]
      rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hb_nn hb_up))]
      exact ((one_sub_pow_le_mul_one_sub n hb_nn hb_up).trans (mul_le_mul_of_nonneg_left
        (by linarith : 1 - besselJ 0 t ≤ t ^ 2 / 4) (Nat.cast_nonneg n))).trans_eq (by ring))
    (fun t _ ↦ by
      have hpow_abs : |besselJ 0 t ^ n| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_besselJ_zero_le_one t)
      have hb := abs_le.mp hpow_abs
      rw [abs_of_nonneg (by linarith)]; linarith)

/-- Exact Bessel-zero norm representation $\int_0^\infty \frac{1 - J_0(\|w\| t)}{t^2}\,dt = \|w\|$
for every `w : ℂ`. -/
theorem integral_one_sub_besselJ_zero_mul_norm_div_sq_Ioi (w : ℂ) :
    ∫ t in Ioi (0 : ℝ), (1 - besselJ 0 (‖w‖ * t)) / t ^ 2 = ‖w‖ := by
  let F : Circle → ℝ → ℝ := fun ω t ↦ (1 - cos (((ω : ℂ) * w).re * t)) / t ^ 2
  have hF_meas : Measurable (Function.uncurry F) :=
    (measurable_const.sub (continuous_cos.measurable.comp ((Complex.continuous_re.measurable.comp
      (((continuous_subtype_val.comp (continuous_id (X := Circle))).measurable.comp
        measurable_fst).mul measurable_const)).mul measurable_snd))).div
      (measurable_snd.pow_const 2)
  have hF_norm : ∀ ω : Circle,
      ∫ t in Ioi (0 : ℝ), ‖Function.uncurry F (ω, t)‖ = π / 2 * |((ω : ℂ) * w).re| := fun ω ↦ by
    have hnn : (fun t ↦ ‖Function.uncurry F (ω, t)‖) =ᵐ[volume.restrict (Ioi 0)] F ω := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg t))
    rw [integral_congr_ae hnn]; exact integral_one_sub_cos_mul_div_sq_Ioi _
  have hF_prod : Integrable (Function.uncurry F)
      ((TauCeti.haarProb Circle).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun ω ↦
      integrableOn_one_sub_cos_mul_div_sq_Ioi ((ω : ℂ) * w).re, ?_⟩
    exact ((continuous_const.mul (continuous_abs.comp (Complex.continuous_re.comp
      ((continuous_subtype_val.comp (continuous_id (X := Circle))).mul
        continuous_const)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).congr (Eventually.of_forall fun ω ↦ (hF_norm ω).symm)
  have hswap := integral_integral_swap hF_prod
  have hLHS : (∫ ω, (∫ t in Ioi (0 : ℝ), F ω t) ∂TauCeti.haarProb Circle) = ‖w‖ := by
    rw [integral_congr_ae (Eventually.of_forall fun ω ↦ integral_one_sub_cos_mul_div_sq_Ioi _),
      integral_const_mul, Circle.integral_abs_re_mul_haarProb w]
    field_simp [pi_ne_zero]
  have hRHS : (∫ t in Ioi (0 : ℝ), (∫ ω, F ω t ∂TauCeti.haarProb Circle)) =
      ∫ t in Ioi (0 : ℝ), (1 - besselJ 0 (‖w‖ * t)) / t ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [F]; simp_rw [div_eq_mul_inv]; rw [integral_mul_const]
    have hcos_int : Integrable (fun ω : Circle ↦ cos (((ω : ℂ) * w).re * t))
        (TauCeti.haarProb Circle) :=
      (continuous_cos.comp ((Complex.continuous_re.comp
        ((continuous_subtype_val.comp (continuous_id (X := Circle))).mul continuous_const)).mul
        continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const 1) hcos_int, integral_const, probReal_univ, one_smul,
      show (∫ ω : Circle, cos (((ω : ℂ) * w).re * t) ∂TauCeti.haarProb Circle) =
        ∫ ω : Circle, cos (t * ((ω : ℂ) * w).re) ∂TauCeti.haarProb Circle from
        integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [mul_comm]),
      Circle.integral_cos_mul_re_haarProb t w]
  exact hRHS.symm.trans (hswap.symm.trans hLHS)

/-- **Gaussian singular integral**:
$\int_0^\infty \frac{1 - e^{-s^2 / 4}}{s^2}\,ds = \frac{\sqrt{\pi}}{2}$. -/
theorem integral_one_sub_exp_neg_sq_div_four_div_sq_Ioi :
    ∫ s in Ioi (0 : ℝ), (1 - exp (-s ^ 2 / 4)) / s ^ 2 = √π / 2 := by
  let f : ℝ → ℝ := fun s ↦
    if s = 0 then 0 else -(1 - exp (-s ^ 2 / 4)) / s + 2⁻¹ * ∫ u in (0 : ℝ)..s, exp (-u ^ 2 / 4)
  let f' : ℝ → ℝ := fun s ↦ (1 - exp (-s ^ 2 / 4)) / s ^ 2
  have hexp_cont : Continuous fun u : ℝ ↦ exp (-u ^ 2 / 4) := by fun_prop
  have hexp_int : IntegrableOn (fun u : ℝ ↦ exp (-u ^ 2 / 4)) (Ioi 0) :=
    ((integrableOn_Ioi_exp_neg_mul_sq_iff (b := 1 / 4)).mpr (by norm_num)).congr_fun
      (fun u _ ↦ by dsimp only; congr 1; ring) measurableSet_Ioi
  have hf'_int : IntegrableOn f' (Ioi 0) :=
    integrableOn_div_sq_Ioi_of_bounds (by fun_prop) (C := (1 : ℝ) / 4) (M := (1 : ℝ))
      (fun s _ ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith)))]
        linarith [add_one_le_exp (-s ^ 2 / 4)])
      (fun s _ ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith)))]
        linarith [exp_pos (-s ^ 2 / 4)])
  have hf_cont0 : ContinuousWithinAt f (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min 1 ε, lt_min one_pos hε, fun s hs hdist ↦ ?_⟩
    have hf0 : f 0 = 0 := by simp [f]
    rw [Real.dist_eq, sub_zero] at hdist; rw [Real.dist_eq, hf0, sub_zero]
    by_cases hs0 : s = 0
    · simp [f, hs0, hε]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      rw [abs_of_pos hs_pos] at hdist
      have h1 : |-(1 - exp (-s ^ 2 / 4)) / s| ≤ s / 4 := by
        have hup : 1 - exp (-s ^ 2 / 4) ≤ s ^ 2 / 4 := by linarith [add_one_le_exp (-s ^ 2 / 4)]
        have hnn : 0 ≤ 1 - exp (-s ^ 2 / 4) := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
        rw [abs_div, abs_neg, abs_of_nonneg hnn, abs_of_pos hs_pos, div_le_iff₀ hs_pos]; linarith
      have h2 : |2⁻¹ * ∫ u in (0 : ℝ)..s, exp (-u ^ 2 / 4)| ≤ s / 2 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹), ← Real.norm_eq_abs]
        have hint_le : ‖∫ u in (0 : ℝ)..s, exp (-u ^ 2 / 4)‖ ≤ 1 * |s - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
            exact exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
        rw [sub_zero, abs_of_pos hs_pos, one_mul] at hint_le; linarith
      simp only [f, hs0, ↓reduceIte]
      linarith [abs_add_le (-(1 - exp (-s ^ 2 / 4)) / s)
        (2⁻¹ * ∫ u in (0 : ℝ)..s, exp (-u ^ 2 / 4)), lt_of_lt_of_le hdist (min_le_right 1 ε)]
  have hf_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt f (f' s) s := fun s hs ↦ by
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hq_deriv : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 4) (-s / 2) s :=
      (((hasDerivAt_pow 2 s).neg).div_const (4 : ℝ)).congr_deriv (by ring)
    have hnum : HasDerivAt (fun x : ℝ ↦ -(1 - exp (-x ^ 2 / 4))) (-s / 2 * exp (-s ^ 2 / 4)) s :=
      (((hasDerivAt_const s (1 : ℝ)).sub hq_deriv.exp).neg).congr_deriv (by ring)
    have hdiv := hnum.div (hasDerivAt_id' s) hs0
    have hint_d := (intervalIntegral.integral_hasDerivAt_right (hexp_cont.intervalIntegrable 0 s)
      (hexp_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hexp_cont.continuousAt).const_mul 2⁻¹
    have hsum : HasDerivAt (fun x : ℝ ↦
          -(1 - exp (-x ^ 2 / 4)) / x + 2⁻¹ * ∫ u in (0 : ℝ)..x, exp (-u ^ 2 / 4)) (f' s) s :=
      (hdiv.add hint_d).congr_deriv (by dsimp only [f']; field_simp [hs0]; ring)
    exact hsum.congr_of_eventuallyEq (by
      filter_upwards [eventually_ne_nhds hs0] with x hx; simp only [f, hx, ↓reduceIte])
  have hf_top : Tendsto f atTop (𝓝 (√π / 2)) := by
    have h1 : Tendsto (fun s : ℝ ↦ -(1 - exp (-s ^ 2 / 4)) / s) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have h0 : 0 ≤ 1 - exp (-s ^ 2 / 4) := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg h0, abs_of_pos hs]
      exact (div_le_div_of_nonneg_right (by linarith [exp_pos (-s ^ 2 / 4)]) hs.le).trans_eq
        (one_div s)
    have hgauss : ∫ u in Ioi (0 : ℝ), exp (-u ^ 2 / 4) = √π := by
      rw [setIntegral_congr_fun measurableSet_Ioi
          (fun u _ ↦ show exp (-u ^ 2 / 4) = exp (-(1 / 4 : ℝ) * u ^ 2) by congr 1; ring),
        integral_gaussian_Ioi (1 / 4), show π / (1 / 4 : ℝ) = 4 * π by ring,
        sqrt_mul (by norm_num),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq two_pos.le],
        mul_div_cancel_left₀ _ two_ne_zero]
    have h2 : Tendsto (fun s : ℝ ↦ 2⁻¹ * ∫ u in (0 : ℝ)..s, exp (-u ^ 2 / 4)) atTop
        (𝓝 (√π / 2)) := by
      have hlim := (intervalIntegral_tendsto_integral_Ioi 0 hexp_int tendsto_id).const_mul (2⁻¹ : ℝ)
      rwa [hgauss, show (2 : ℝ)⁻¹ * √π = √π / 2 by ring] at hlim
    have hsum := h1.add h2; rw [zero_add] at hsum
    exact hsum.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; simp [f, hs.ne'])
  simpa [f, f'] using integral_Ioi_of_hasDerivAt_of_tendsto hf_cont0 hf_deriv hf'_int hf_top

/-- **Dominated-convergence Gaussian limit of the Bessel singular integral**:
$\lim_{n \to \infty} n^{-1/2} \int_0^\infty \frac{1 - J_0(t)^n}{t^2}\,dt = \frac{\sqrt{\pi}}{2}$. -/
theorem tendsto_integral_one_sub_besselJ_zero_pow_div_sq_div_sqrt :
    Tendsto (fun n : ℕ ↦ (∫ t in Ioi (0 : ℝ), (1 - besselJ 0 t ^ n) / t ^ 2) / √(n : ℝ))
      atTop (𝓝 (√π / 2)) := by
  let F : ℕ → ℝ → ℝ := fun n s ↦ (1 - besselJ 0 (s / √(n : ℝ)) ^ n) / s ^ 2
  let bound : ℝ → ℝ := Set.piecewise (Ioc 0 1) (fun _ ↦ (1 : ℝ) / 4) (fun s ↦ 2 / s ^ 2)
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    refine IntegrableOn.union
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ) / 4)).congr_fun
        (fun s hs ↦ by simp [bound, hs]) measurableSet_Ioc) ?_
    refine IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul 2)
      (fun s hs ↦ ?_) measurableSet_Ioi
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hnot : s ∉ Ioc (0 : ℝ) 1 := fun h ↦ not_le.mpr hs h.2
    simp only [bound, Set.piecewise_eq_of_notMem _ _ _ hnot, rpow_neg hs0.le, rpow_two]; ring
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) :=
    ((measurable_const.sub ((continuous_besselJ_zero.measurable.comp
      (measurable_id.div_const _)).pow_const n)).div
      (measurable_id.pow_const 2)).aestronglyMeasurable
  have hF_le : ∀ᶠ n : ℕ in atTop, ∀ᵐ s ∂volume.restrict (Ioi 0), ‖F n s‖ ≤ bound s := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    by_cases hs1 : s ≤ 1
    · have hmem : s ∈ Ioc (0 : ℝ) 1 := ⟨hs0, hs1⟩
      have hsqrt_ge : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
      have habs : |s / √(n : ℝ)| ≤ 2 := by
        rw [abs_of_pos (div_pos hs0 (sqrt_pos.mpr hn_pos)), div_le_iff₀ (sqrt_pos.mpr hn_pos)]
        linarith
      have hb1 := (besselJ_zero_bounds_of_abs_le_two habs).1
      have hb_up : besselJ 0 (s / √(n : ℝ)) ≤ 1 :=
        (le_abs_self _).trans (abs_besselJ_zero_le_one _)
      rw [div_pow, sq_sqrt hn_pos.le, show s ^ 2 / n / 4 = s ^ 2 / (4 * (n : ℝ)) by ring] at hb1
      have hsub_le : s ^ 2 / (4 * (n : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [show s ^ 2 ≤ 1 by nlinarith]
      have hb_nn : 0 ≤ besselJ 0 (s / √(n : ℝ)) := by linarith
      dsimp only [F, bound]
      rw [Set.piecewise_eq_of_mem _ _ _ hmem, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hb_nn hb_up)) (sq_nonneg s)),
        div_le_iff₀ (sq_pos_of_pos hs0)]
      exact ((one_sub_pow_le_mul_one_sub n hb_nn hb_up).trans (mul_le_mul_of_nonneg_left
        (by linarith : 1 - besselJ 0 (s / √(n : ℝ)) ≤ s ^ 2 / (4 * (n : ℝ)))
        hn_pos.le)).trans_eq (by field_simp [hn_pos.ne'])
    · have hnot : s ∉ Ioc (0 : ℝ) 1 := fun h ↦ hs1 h.2
      have hpow_abs : |besselJ 0 (s / √(n : ℝ)) ^ n| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_besselJ_zero_le_one _)
      have hb := abs_le.mp hpow_abs
      dsimp only [F, bound]
      rw [Set.piecewise_eq_of_notMem _ _ _ hnot, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg s))]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg s)
  have hF_lim : ∀ᵐ s ∂volume.restrict (Ioi 0),
      Tendsto (fun n : ℕ ↦ F n s) atTop (𝓝 ((1 - exp (-s ^ 2 / 4)) / s ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    exact (tendsto_const_nhds.sub (tendsto_besselJ_zero_div_sqrt_pow s)).div_const (s ^ 2)
  have hdct := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hF_meas) hF_le hbound_int hF_lim
  rw [integral_one_sub_exp_neg_sq_div_four_div_sq_Ioi] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := sqrt_pos.mpr hn_pos
  have hsub := integral_comp_mul_right_Ioi
    (g := fun t : ℝ ↦ (1 - besselJ 0 t ^ n) / t ^ 2) 0 (inv_pos.mpr hsq_pos)
  rw [zero_mul, inv_inv, smul_eq_mul] at hsub
  have hlhs : (∫ x in Ioi (0 : ℝ),
        (1 - besselJ 0 (x * (√(n : ℝ))⁻¹) ^ n) / (x * (√(n : ℝ))⁻¹) ^ 2) =
      (n : ℝ) * ∫ s in Ioi (0 : ℝ), F n s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp only [F]
    rw [div_eq_mul_inv s, mul_pow, inv_pow, sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  rw [hlhs] at hsub
  calc ∫ s in Ioi (0 : ℝ), F n s
      = ((n : ℝ) * ∫ s in Ioi (0 : ℝ), F n s) / (n : ℝ) :=
        (mul_div_cancel_left₀ _ hn_pos.ne').symm
    _ = (√(n : ℝ) * ∫ t in Ioi (0 : ℝ), (1 - besselJ 0 t ^ n) / t ^ 2) /
          (√(n : ℝ) * √(n : ℝ)) := by rw [hsub, mul_self_sqrt hn_pos.le]
    _ = (∫ t in Ioi (0 : ℝ), (1 - besselJ 0 t ^ n) / t ^ 2) / √(n : ℝ) :=
        mul_div_mul_left _ _ hsq_pos.ne'

end Real

namespace Circle

/-- Haar expectation of $J_0(\|\sum_{j=1}^n z_j\| t)$ over $\mathbb{T}^n$ equals $J_0(t)^n$. -/
theorem integral_besselJ_zero_norm_sum_mul (n : ℕ) (t : ℝ) :
    ∫ z : Fin n → Circle, Real.besselJ 0 (‖∑ j : Fin n, (z j : ℂ)‖ * t)
      ∂TauCeti.haarProb (Fin n → Circle) = Real.besselJ 0 t ^ n := by
  let H : (Fin n → Circle) → Circle → ℂ := fun z ω ↦
    Complex.exp (Complex.I * (t : ℂ) * (((ω : ℂ) * ∑ j : Fin n, (z j : ℂ)).re : ℂ))
  have hprod_eval (ω : Circle) :
      ∫ z : Fin n → Circle, H z ω ∂TauCeti.haarProb (Fin n → Circle) =
        (Real.besselJ 0 t ^ n : ℂ) := by
    have hfactor : (fun z : Fin n → Circle ↦ H z ω) = fun z : Fin n → Circle ↦
        ∏ j : Fin n, Complex.exp (Complex.I * (t : ℂ) * (((z j : ℂ) * (ω : ℂ)).re : ℂ)) :=
      funext fun z ↦ by
        dsimp only [H]; rw [← Complex.exp_sum, Finset.mul_sum]; congr 1
        have hre_sum : (∑ j : Fin n, (ω : ℂ) * (z j : ℂ)).re =
            ∑ j : Fin n, ((z j : ℂ) * (ω : ℂ)).re := by
          rw [Complex.re_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
        rw [hre_sum, Complex.ofReal_sum, Finset.mul_sum]
    have hint : ∀ _ : Fin n, Integrable
        (fun ζ : Circle ↦ Complex.exp (Complex.I * (t : ℂ) * (((ζ : ℂ) * (ω : ℂ)).re : ℂ)))
        (TauCeti.haarProb Circle) := fun _ ↦
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp (continuous_coe_circle.mul
          continuous_const))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hfactor, (integral_haarProb_pi_prod _ hint).2]
    simp_rw [integral_exp_I_mul_re_haarProb t (ω : ℂ), norm_coe, one_mul, Finset.prod_const,
      Finset.card_fin]
  have hcont_joint : Continuous (Function.uncurry H) := by
    dsimp only [Function.uncurry, H]; fun_prop
  have hswap := integral_integral_swap
    (hcont_joint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) :
      Integrable (Function.uncurry H)
        ((TauCeti.haarProb (Fin n → Circle)).prod (TauCeti.haarProb Circle)))
  have hlhs : (∫ z, ∫ ω, H z ω ∂TauCeti.haarProb Circle ∂TauCeti.haarProb (Fin n → Circle)) =
      ((∫ z : Fin n → Circle, Real.besselJ 0 (‖∑ j : Fin n, (z j : ℂ)‖ * t)
        ∂TauCeti.haarProb (Fin n → Circle) : ℝ) : ℂ) := by
    simp_rw [H, integral_exp_I_mul_re_haarProb t]; exact integral_ofReal
  have hrhs : (∫ ω, ∫ z, H z ω ∂TauCeti.haarProb (Fin n → Circle) ∂TauCeti.haarProb Circle) =
      ((Real.besselJ 0 t ^ n : ℝ) : ℂ) := by
    simp_rw [hprod_eval]; rw [integral_const, probReal_univ, one_smul, Complex.ofReal_pow]
  rw [hlhs, hrhs] at hswap; exact Complex.ofReal_injective hswap

/-- **Kluyver–Rutovitz Bessel identity**: for every `n : ℕ`,
$\int_{\mathbb{T}^n} \|\sum_{j=1}^n z_j\|\,d\mu_{\mathbb{T}^n}(z) =
\int_0^\infty \frac{1 - J_0(t)^n}{t^2}\,dt$. -/
theorem integral_norm_sum_coe_eq_integral_besselJ_zero_pow (n : ℕ) :
    ∫ z : Fin n → Circle, ‖∑ j : Fin n, (z j : ℂ)‖ ∂TauCeti.haarProb (Fin n → Circle) =
      ∫ t in Ioi (0 : ℝ), (1 - Real.besselJ 0 t ^ n) / t ^ 2 := by
  let G : (Fin n → Circle) → ℝ → ℝ := fun z t ↦
    (1 - Real.besselJ 0 (‖∑ j : Fin n, (z j : ℂ)‖ * t)) / t ^ 2
  have hsum_cont : Continuous fun z : Fin n → Circle ↦ ‖∑ j : Fin n, (z j : ℂ)‖ := by fun_prop
  have hG_meas : Measurable (Function.uncurry G) :=
    (measurable_const.sub (Real.continuous_besselJ_zero.measurable.comp
      ((hsum_cont.measurable.comp measurable_fst).mul measurable_snd))).div
      (measurable_snd.pow_const 2)
  have hG_norm (z : Fin n → Circle) :
      ∫ t in Ioi (0 : ℝ), ‖Function.uncurry G (z, t)‖ = ‖∑ j : Fin n, (z j : ℂ)‖ := by
    have hnn : (fun t ↦ ‖Function.uncurry G (z, t)‖) =ᵐ[volume.restrict (Ioi 0)] G z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact Real.norm_of_nonneg (div_nonneg
        (sub_nonneg.mpr ((le_abs_self _).trans (Real.abs_besselJ_zero_le_one _))) (sq_nonneg t))
    rw [integral_congr_ae hnn]; exact Real.integral_one_sub_besselJ_zero_mul_norm_div_sq_Ioi _
  have hG_prod : Integrable (Function.uncurry G)
      ((TauCeti.haarProb (Fin n → Circle)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hG_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z ↦
      Real.integrableOn_one_sub_besselJ_zero_mul_div_sq_Ioi ‖∑ j : Fin n, (z j : ℂ)‖, ?_⟩
    exact (hsum_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).congr (Eventually.of_forall fun z ↦ (hG_norm z).symm)
  have hswap := integral_integral_swap hG_prod
  have hlhs : (∫ z, (∫ t in Ioi (0 : ℝ), G z t) ∂TauCeti.haarProb (Fin n → Circle)) =
      ∫ z : Fin n → Circle, ‖∑ j : Fin n, (z j : ℂ)‖ ∂TauCeti.haarProb (Fin n → Circle) :=
    integral_congr_ae (Eventually.of_forall fun z ↦
      Real.integral_one_sub_besselJ_zero_mul_norm_div_sq_Ioi _)
  have hrhs : (∫ t in Ioi (0 : ℝ), (∫ z, G z t ∂TauCeti.haarProb (Fin n → Circle))) =
      ∫ t in Ioi (0 : ℝ), (1 - Real.besselJ 0 t ^ n) / t ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [G]; simp_rw [div_eq_mul_inv]; rw [integral_mul_const]
    have hb_int : Integrable
        (fun z : Fin n → Circle ↦ Real.besselJ 0 (‖∑ j : Fin n, (z j : ℂ)‖ * t))
        (TauCeti.haarProb (Fin n → Circle)) :=
      (Real.continuous_besselJ_zero.comp
        (hsum_cont.mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const 1) hb_int, integral_const, probReal_univ, one_smul,
      integral_besselJ_zero_norm_sum_mul n t]
  exact hlhs.symm.trans (hswap.trans hrhs)

end Circle

namespace PontryaginDual

open PaperLib.PontryaginDual

/-- The coordinate spectrum $\{e_1, \dots, e_n\} \subseteq \widehat{\mathbb{T}^n}$ corresponding
to linear coordinate characters $z \mapsto z_j$. -/
def torusCoordSpectrum (n : ℕ) : Finset (PontryaginDual (Fin n → Circle)) :=
  Finset.univ.map ⟨fun j : Fin n ↦ piCircleMonomial (Finsupp.single j 1), fun i j hij ↦ by
    have h := piCircleMonomial_injective hij
    by_contra hne
    have hi := congrArg (fun f : Fin n →₀ ℤ ↦ f i) h
    simp [Finsupp.single_eq_of_ne hne] at hi⟩

/-- Defining formula for `PontryaginDual.torusCoordSpectrum`. -/
theorem torusCoordSpectrum_def (n : ℕ) :
    torusCoordSpectrum n =
      Finset.univ.map ⟨fun j : Fin n ↦ piCircleMonomial (Finsupp.single j 1), fun i j hij ↦ by
        have h := piCircleMonomial_injective hij
        by_contra hne
        have hi := congrArg (fun f : Fin n →₀ ℤ ↦ f i) h
        simp [Finsupp.single_eq_of_ne hne] at hi⟩ := by
  rw [torusCoordSpectrum]

@[grind =]
theorem dirichletKernel_torusCoordSpectrum_apply (n : ℕ) (z : Fin n → Circle) :
    dirichletKernel (torusCoordSpectrum n) z = ∑ j : Fin n, (z j : ℂ) := by
  rw [dirichletKernel_apply, torusCoordSpectrum_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ ↦ by
    change piCircleMonomial (Finsupp.single j 1) z = (z j : ℂ)
    rw [piCircleMonomial_single_apply, zpow_one]

/-- Linear isometric equivalence $\ell_1^n(\mathbb{C}) \simeq_{\mathrm{li}}
C_{\{e_1,\dots,e_n\}}(\mathbb{T}^n)$. -/
def piLpOneEquivCoordTrigPoly (n : ℕ) :
    PiLp 1 (fun _ : Fin n ↦ ℂ) ≃ₗᵢ[ℂ] trigPolySubmodule (torusCoordSpectrum n) := by
  let φ : Fin n → PontryaginDual (Fin n → Circle) :=
    fun j ↦ piCircleMonomial (Finsupp.single j 1)
  have hφ_mem (j : Fin n) : φ j ∈ torusCoordSpectrum n := by
    rw [torusCoordSpectrum_def]; exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  let toSub : PiLp 1 (fun _ : Fin n ↦ ℂ) →ₗ[ℂ] trigPolySubmodule (torusCoordSpectrum n) :=
    { toFun := fun a ↦ ⟨∑ j : Fin n, a j • toContinuousMap (φ j),
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
          (toContinuousMap_mem_trigPolySubmodule (hφ_mem j))⟩
      map_add' := fun a b ↦ by ext z; simp [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by ext z; simp [PiLp.smul_apply, mul_smul, Finset.smul_sum] }
  have hiso (a : PiLp 1 (fun _ : Fin n ↦ ℂ)) : ‖toSub a‖ = ‖a‖ := by
    change ‖(∑ j : Fin n, a j • toContinuousMap (φ j) : C(Fin n → Circle, ℂ))‖ = ‖a‖
    rw [PiLp.norm_eq_of_L1]
    apply le_antisymm
    · refine (ContinuousMap.norm_le _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun z ↦ ?_
      rw [ContinuousMap.coe_sum, Finset.sum_apply]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, toContinuousMap_apply,
        piCircleMonomial_single_apply, zpow_one, norm_mul, Circle.norm_coe, mul_one]
    · let zStar : Fin n → Circle := fun j ↦
        if hj : a j = 0 then 1
        else ⟨starRingEnd ℂ (a j) / ‖a j‖,
          show starRingEnd ℂ (a j) / ‖a j‖ ∈ Metric.sphere (0 : ℂ) 1 from
            mem_sphere_zero_iff_norm.mpr <| by
              rw [norm_div, RingHomIsometric.norm_map, Complex.norm_real, norm_norm,
                div_self (norm_ne_zero_iff.mpr hj)]⟩
      have heval : (∑ j : Fin n, a j • toContinuousMap (φ j) : C(Fin n → Circle, ℂ)) zStar =
          ((∑ j : Fin n, ‖a j‖ : ℝ) : ℂ) := by
        rw [ContinuousMap.coe_sum, Finset.sum_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, toContinuousMap_apply,
          piCircleMonomial_single_apply, zpow_one]
        by_cases hj : a j = 0
        · simp [zStar, hj]
        · simp only [zStar, hj, ↓reduceDIte]
          change a j * (starRingEnd ℂ (a j) / ‖a j‖) = (‖a j‖ : ℂ)
          rw [← mul_div_assoc, Complex.mul_conj', sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj))]
      have hle := ContinuousMap.norm_coe_le_norm
        (∑ j : Fin n, a j • toContinuousMap (φ j)) zStar
      rwa [heval, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hle
  have hsurj : Function.Surjective toSub := fun f ↦ by
    let g : C(Fin n → Circle, ℂ) := f.1
    refine ⟨WithLp.toLp 1 (fun j : Fin n ↦ fourierCoeff g (φ j)), ?_⟩
    ext z
    have hrep : g = ∑ γ ∈ torusCoordSpectrum n, fourierCoeff g γ • toContinuousMap γ :=
      eq_sum_fourierCoeff_of_mem_trigPolySubmodule f.2
    have hmap : (∑ γ ∈ torusCoordSpectrum n, fourierCoeff g γ • toContinuousMap γ) =
        ∑ j : Fin n, fourierCoeff g (φ j) • toContinuousMap (φ j) := by
      rw [torusCoordSpectrum_def, Finset.sum_map]; rfl
    exact congrArg (fun h : C(Fin n → Circle, ℂ) ↦ h z) (hmap.symm.trans hrep.symm)
  exact LinearIsometryEquiv.ofSurjective { toLinearMap := toSub, norm_map' := hiso } hsurj

/-- Pointwise evaluation of `piLpOneEquivCoordTrigPoly`. -/
@[simp, grind =]
theorem piLpOneEquivCoordTrigPoly_apply (n : ℕ) (a : PiLp 1 (fun _ : Fin n ↦ ℂ))
    (z : Fin n → Circle) :
    ((piLpOneEquivCoordTrigPoly n a : trigPolySubmodule (torusCoordSpectrum n)) :
        C(Fin n → Circle, ℂ)) z =
      ∑ j : Fin n, a j * (z j : ℂ) := by
  change (∑ j : Fin n, a j •
      toContinuousMap (piCircleMonomial (Finsupp.single j 1)) : C(Fin n → Circle, ℂ)) z = _
  rw [ContinuousMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, toContinuousMap_apply,
      piCircleMonomial_single_apply, zpow_one]

/-- **Bessel-integral formula for the projection constant of $\ell_1^n(\mathbb{C})$**: for all
`n : ℕ`, $\lambda_{\mathbb{C}}(\ell_1^n(\mathbb{C})) =
\int_0^\infty \frac{1 - J_0(t)^n}{t^2}\,dt$. -/
theorem projectionConstant_piLp_one_complex (n : ℕ) :
    NormedSpace.projectionConstant ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ)) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), (1 - Real.besselJ 0 t ^ n) / t ^ 2) := by
  rw [(piLpOneEquivCoordTrigPoly n).projectionConstant_eq, projectionConstant_trigPolySubmodule,
    ← Circle.integral_norm_sum_coe_eq_integral_besselJ_zero_pow n]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    dsimp only; rw [dirichletKernel_torusCoordSpectrum_apply])

/-- Real-valued form of `PontryaginDual.projectionConstant_piLp_one_complex`. -/
theorem toReal_projectionConstant_piLp_one_complex (n : ℕ) :
    (NormedSpace.projectionConstant ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ))).toReal =
      ∫ t in Ioi (0 : ℝ), (1 - Real.besselJ 0 t ^ n) / t ^ 2 := by
  rw [projectionConstant_piLp_one_complex,
    ← Circle.integral_norm_sum_coe_eq_integral_besselJ_zero_pow n,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- Exact evaluation $\lambda_{\mathbb{C}}(\ell_1^1(\mathbb{C})) = 1$ ($1$-complemented witness). -/
theorem projectionConstant_piLp_one_complex_one :
    NormedSpace.projectionConstant ℂ (PiLp 1 (fun _ : Fin 1 ↦ ℂ)) = 1 := by
  rw [projectionConstant_piLp_one_complex,
    ← Circle.integral_norm_sum_coe_eq_integral_besselJ_zero_pow]
  have h1 : (∫ z : Fin 1 → Circle, ‖∑ j : Fin 1, (z j : ℂ)‖ ∂TauCeti.haarProb (Fin 1 → Circle)) =
      1 := by simp only [Fin.sum_univ_one, Circle.norm_coe, integral_const, probReal_univ, one_smul]
  rw [h1, ENNReal.ofReal_one]

/-- Strict non-$1$-complementedness $\lambda_{\mathbb{C}}(\ell_1^2(\mathbb{C})) > 1$ (separating
$n = 2$ from $n = 1$). -/
theorem one_lt_projectionConstant_piLp_one_complex_two :
    1 < NormedSpace.projectionConstant ℂ (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) := by
  rw [projectionConstant_piLp_one_complex,
    ← Circle.integral_norm_sum_coe_eq_integral_besselJ_zero_pow, ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr ?_
  let D : C(Fin 2 → Circle, ℂ) := dirichletKernel (torusCoordSpectrum 2)
  have hL2 : ∫ z : Fin 2 → Circle, ‖D z‖ ^ 2 ∂TauCeti.haarProb (Fin 2 → Circle) = 2 := by
    rw [integral_norm_sq_dirichletKernel, torusCoordSpectrum_def, Finset.card_map, Finset.card_fin]
    norm_num
  let χ₂₀ : PontryaginDual (Fin 2 → Circle) := piCircleMonomial (Finsupp.single 0 2)
  let χ₁₁ : PontryaginDual (Fin 2 → Circle) :=
    piCircleMonomial (Finsupp.single 0 1 + Finsupp.single 1 1)
  let χ₀₂ : PontryaginDual (Fin 2 → Circle) := piCircleMonomial (Finsupp.single 1 2)
  have hne12 : χ₂₀ ≠ χ₁₁ := fun h ↦ by
    have := congrArg (fun f : Fin 2 →₀ ℤ ↦ f 0) (piCircleMonomial_injective h); simp at this
  have hne13 : χ₂₀ ≠ χ₀₂ := fun h ↦ by
    have := congrArg (fun f : Fin 2 →₀ ℤ ↦ f 0) (piCircleMonomial_injective h); simp at this
  have hne23 : χ₁₁ ≠ χ₀₂ := fun h ↦ by
    have := congrArg (fun f : Fin 2 →₀ ℤ ↦ f 0) (piCircleMonomial_injective h); simp at this
  have hL4 : ∫ z : Fin 2 → Circle, ‖D z‖ ^ 4 ∂TauCeti.haarProb (Fin 2 → Circle) = 6 := by
    classical
    let c : PontryaginDual (Fin 2 → Circle) → ℂ := fun γ ↦ if γ = χ₁₁ then 2 else 1
    have hDsq (z : Fin 2 → Circle) : ‖D z‖ ^ 4 =
        ‖(∑ γ ∈ ({χ₂₀, χ₁₁, χ₀₂} : Finset _), c γ • toContinuousMap γ : C(_, ℂ)) z‖ ^ 2 := by
      have hval : (∑ γ ∈ ({χ₂₀, χ₁₁, χ₀₂} : Finset _), c γ • toContinuousMap γ : C(_, ℂ)) z =
          D z ^ 2 := by
        rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
          Finset.sum_singleton]
        simp only [c, hne12, hne23.symm, ↓reduceIte, one_smul]
        simp only [D, ContinuousMap.add_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
          toContinuousMap_apply, χ₂₀, χ₁₁, χ₀₂, piCircleMonomial_add, mul_apply,
          piCircleMonomial_single_apply, zpow_one, zpow_two, Circle.coe_mul,
          dirichletKernel_torusCoordSpectrum_apply, Fin.sum_univ_two]; ring
      rw [hval, norm_pow]; ring
    simp_rw [hDsq]
    rw [integral_norm_sq_sum_smul_toContinuousMap, Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
    simp only [c, hne12, hne23.symm, ↓reduceIte]; norm_num
  have hpoly (z : Fin 2 → Circle) : (3 / 4 : ℝ) * ‖D z‖ ^ 2 - (1 / 16 : ℝ) * ‖D z‖ ^ 4 ≤ ‖D z‖ := by
    have hnn : 0 ≤ ‖D z‖ * (‖D z‖ - 2) ^ 2 * (‖D z‖ + 4) / 16 := by positivity
    linarith [show ‖D z‖ - ((3 / 4 : ℝ) * ‖D z‖ ^ 2 - (1 / 16 : ℝ) * ‖D z‖ ^ 4) =
      ‖D z‖ * (‖D z‖ - 2) ^ 2 * (‖D z‖ + 4) / 16 by ring]
  have hint1 : Integrable (fun z : Fin 2 → Circle ↦ ‖D z‖) (TauCeti.haarProb (Fin 2 → Circle)) :=
    D.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun z : Fin 2 → Circle ↦ (3 / 4 : ℝ) * ‖D z‖ ^ 2)
      (TauCeti.haarProb (Fin 2 → Circle)) :=
    ((D.continuous.norm.pow 2).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint4 : Integrable (fun z : Fin 2 → Circle ↦ (1 / 16 : ℝ) * ‖D z‖ ^ 4)
      (TauCeti.haarProb (Fin 2 → Circle)) :=
    ((D.continuous.norm.pow 4).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : (∫ z : Fin 2 → Circle,
        ((3 / 4 : ℝ) * ‖D z‖ ^ 2 - (1 / 16 : ℝ) * ‖D z‖ ^ 4)
        ∂TauCeti.haarProb (Fin 2 → Circle)) ≤
      ∫ z : Fin 2 → Circle, ‖D z‖ ∂TauCeti.haarProb (Fin 2 → Circle) :=
    integral_mono (hint2.sub hint4) hint1 hpoly
  rw [integral_sub hint2 hint4, integral_const_mul, integral_const_mul, hL2, hL4] at hmono
  have hD_eq : (∫ z : Fin 2 → Circle, ‖D z‖ ∂TauCeti.haarProb (Fin 2 → Circle)) =
      ∫ z : Fin 2 → Circle, ‖∑ j : Fin 2, (z j : ℂ)‖ ∂TauCeti.haarProb (Fin 2 → Circle) :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only [D]; rw [dirichletKernel_torusCoordSpectrum_apply])
  linarith

/-- **König–Schütt–Tomczak-Jaegermann $\frac{\sqrt{\pi}}{2}\sqrt{n}$ asymptotic**:
$\lim_{n \to \infty} \lambda_{\mathbb{C}}(\ell_1^n(\mathbb{C})) / \sqrt{n} =
\frac{\sqrt{\pi}}{2}$. -/
theorem tendsto_toReal_projectionConstant_piLp_one_complex_div_sqrt :
    Tendsto
      (fun n : ℕ ↦
        (NormedSpace.projectionConstant ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ))).toReal / √(n : ℝ))
      atTop (𝓝 (√Real.pi / 2)) := by
  simp_rw [toReal_projectionConstant_piLp_one_complex]
  exact Real.tendsto_integral_one_sub_besselJ_zero_pow_div_sq_div_sqrt

end PontryaginDual

end
