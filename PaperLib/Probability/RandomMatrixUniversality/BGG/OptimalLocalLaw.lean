/-
Copyright (c) 2026 PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.FluctuationMoment
public import PaperLib.Probability.RandomMatrixUniversality.BGG.LocalLawBootstrap

/-!
# Deterministic Groundwork for the Optimal Local Semicircle Law

This file provides deterministic stability, spectral-grid, and Schur-complement estimates
supporting the optimal local semicircle law bootstrap:

1. **Semicircle stability and additive quadratic dichotomy**:
   exterior lower bounds on `‖semicircleStabilityDenom 0 1 z‖` and upper bounds on
   `Im m_sc(z)` (`norm_semicircleStabilityDenom_ge_two_sqrt_sub_two`,
   `im_resolventTransform_le_div_sqrt_sub_two`), the lower bound
   `inv_le_sq_mul_localLawControl_sq` on `localLawControl N z`, and the additive quadratic
   stability dichotomy `norm_sub_m_sc_le_of_quadratic_dichotomy_add`.
2. **Optimal `N⁻⁴`-net subgrid and sharp Schur error split**:
   the `N⁻⁴`-spaced grid `optGridPt` on `[-5, 5] × [η_min, η_max]`, its embedding into
   `localLawGridPt` (`optGridPt_eq_localLawGridPt`), approximation and control comparison
   estimates (`exists_optGridPt_close`, `localLawControl_le_three_mul_of_close`), and the
   sharp single-entry bounds on `wignerQuadFluct` and `wignerMinorShift`
   (`norm_wignerQuadFluct_and_minorShift_le_sharp`).
-/

open scoped Matrix BigOperators NNReal
open Matrix MeasureTheory ProbabilityTheory Set Complex TauCeti.Probability

namespace ProbabilityTheory

@[expose] public section

/-! ### 1. Semicircle stability helpers and additive quadratic dichotomy -/

section SemicircleDichotomyHelpers

/-- Outside `[-2, 2]`, the semicircle stability denominator obeys the square-root lower bound
`2 √(|Re z| - 2) ≤ ‖D(z)‖`. -/
theorem norm_semicircleStabilityDenom_ge_two_sqrt_sub_two {z : ℂ} (hz : 0 < z.im)
    (hre : 2 ≤ |z.re|) :
    2 * Real.sqrt (|z.re| - 2) ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  have hsq : ‖semicircleStabilityDenom 0 1 z‖ ^ 2 = ‖z ^ 2 - 4‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq hz]; simp
  have h4 : (4 * (|z.re| - 2)) ^ 2 ≤ ‖z ^ 2 - 4‖ ^ 2 := by
    rw [norm_sq_sub_four_eq]
    have hre4 : 4 * (|z.re| - 2) ≤ z.re ^ 2 - 4 := by
      have habs : z.re ^ 2 = |z.re| ^ 2 := (sq_abs z.re).symm
      nlinarith
    have hsq_re : (4 * (|z.re| - 2)) ^ 2 ≤ (z.re ^ 2 - 4) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hre4 2
    nlinarith [sq_nonneg (z.re * z.im), sq_nonneg (z.im ^ 2)]
  have h2 : 4 * (|z.re| - 2) ≤ ‖z ^ 2 - 4‖ :=
    (sq_le_sq₀ (by linarith) (norm_nonneg _)).mp h4
  rw [← hsq] at h2
  have hsq2 : (2 * Real.sqrt (|z.re| - 2)) ^ 2 ≤ ‖semicircleStabilityDenom 0 1 z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq2

/-- Sharp exterior imaginary-part bound for `m_sc(z)`: when `2 < |z.re|` and
`z.im² ≤ 2 (|z.re| - 2)`, `Im m_sc(z) ≤ |z.re| z.im / (2 √(2 (|z.re| - 2)))`. -/
theorem im_resolventTransform_le_div_sqrt_sub_two {z : ℂ} (hz : 0 < z.im)
    (hre : 2 < |z.re|) (him : z.im ^ 2 ≤ 2 * (|z.re| - 2)) :
    (resolventTransform (semicircleReal 0 1) z).im ≤
      |z.re| * z.im / (2 * Real.sqrt (2 * (|z.re| - 2))) := by
  set m := resolventTransform (semicircleReal 0 1) z
  set D := semicircleStabilityDenom 0 1 z
  have hD_sq : D ^ 2 = z ^ 2 - 4 := by
    have h := semicircleStabilityDenom_sq (a := 0) (v := 1) hz
    simpa [D] using h
  have hD_re : D.re ^ 2 - D.im ^ 2 = z.re ^ 2 - z.im ^ 2 - 4 := by
    have := congrArg Complex.re hD_sq
    simp only [sq, Complex.mul_re, Complex.sub_re, re_ofNat] at this
    linarith
  have hD_im_prod : D.re * D.im = z.re * z.im := by
    have := congrArg Complex.im hD_sq
    simp only [sq, Complex.mul_im, Complex.sub_im, im_ofNat, sub_zero] at this
    linarith
  have hDim_ge : 2 * m.im ≤ D.im := by
    have h1 : D.im = 2 * m.im + z.im := by
      rw [show D = semicircleStabilityDenom 0 1 z from rfl, semicircleStabilityDenom_def]
      simp [m]
    linarith
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hDim_pos : 0 < D.im := by linarith
  have hDre_sq : 2 * (|z.re| - 2) ≤ D.re ^ 2 := by
    have habs : z.re ^ 2 = |z.re| ^ 2 := (sq_abs z.re).symm
    have h4 : 4 * (|z.re| - 2) ≤ z.re ^ 2 - 4 := by nlinarith
    nlinarith [sq_nonneg D.im]
  have hDre_ge : Real.sqrt (2 * (|z.re| - 2)) ≤ |D.re| := by
    have h1 : Real.sqrt (2 * (|z.re| - 2)) ^ 2 ≤ |D.re| ^ 2 := by
      rw [Real.sq_sqrt (by linarith), sq_abs]; exact hDre_sq
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mp h1
  have habs_prod : |D.re| * D.im = |z.re| * z.im := by
    calc |D.re| * D.im = |D.re| * |D.im| := by rw [abs_of_pos hDim_pos]
      _ = |D.re * D.im| := (abs_mul _ _).symm
      _ = |z.re * z.im| := by rw [hD_im_prod]
      _ = |z.re| * |z.im| := abs_mul _ _
      _ = |z.re| * z.im := by rw [abs_of_pos hz]
  have hdenom_pos : 0 < 2 * Real.sqrt (2 * (|z.re| - 2)) := by
    exact mul_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith))
  rw [le_div_iff₀ hdenom_pos]
  calc m.im * (2 * Real.sqrt (2 * (|z.re| - 2)))
      = Real.sqrt (2 * (|z.re| - 2)) * (2 * m.im) := by ring
    _ ≤ |D.re| * D.im := mul_le_mul hDre_ge hDim_ge (by linarith) (abs_nonneg _)
    _ = |z.re| * z.im := habs_prod

/-- Universal lower bound on `localLawControl N z`:
`(N : ℝ)⁻¹ ≤ (‖z‖ + 1)² Ψ_N(z)²` for all `0 < N` and `0 < z.im`. -/
theorem inv_le_sq_mul_localLawControl_sq {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) :
    (N : ℝ)⁻¹ ≤ (‖z‖ + 1) ^ 2 * localLawControl N z ^ 2 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_le1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hm_ge : (‖z‖ + 1)⁻¹ ≤ ‖m‖ := by
    simpa [add_comm] using bgg_norm_resTrans_semi_ge hz
  have h1 : ‖m‖ ^ 2 * z.im ≤ m.im := by
    have hid := one_sub_norm_sq_mul_im_resolventTransform hz
    nlinarith [sq_nonneg ‖m‖]
  have h2 : (‖z‖ + 1)⁻¹ ^ 2 * z.im ≤ m.im := by
    have hsq : (‖z‖ + 1)⁻¹ ^ 2 ≤ ‖m‖ ^ 2 := pow_le_pow_left₀ (by positivity) hm_ge 2
    exact (mul_le_mul_of_nonneg_right hsq hz.le).trans h1
  have h3 : (N : ℝ)⁻¹ ≤ (‖z‖ + 1) ^ 2 * (m.im / ((N : ℝ) * z.im)) := by
    have hpos : 0 < ‖z‖ + 1 := by linarith [norm_nonneg z]
    have hNη_pos : 0 < (N : ℝ) * z.im := mul_pos hN_pos hz
    have hmul : (N : ℝ)⁻¹ * ((N : ℝ) * z.im) ≤ (‖z‖ + 1) ^ 2 * m.im := by
      have : (N : ℝ)⁻¹ * ((N : ℝ) * z.im) = z.im := by field_simp [hN_pos.ne']
      rw [this]
      have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (‖z‖ + 1))
      have hcancel : (‖z‖ + 1) ^ 2 * ((‖z‖ + 1)⁻¹ ^ 2 * z.im) = z.im := by
        field_simp [hpos.ne']
      linarith
    rw [mul_div_assoc', le_div_iff₀ hNη_pos]
    exact hmul
  have h4 : m.im / ((N : ℝ) * z.im) ≤ localLawControl N z ^ 2 := by
    have hnn : 0 ≤ m.im / ((N : ℝ) * z.im) := div_nonneg hm_im_pos.le (mul_pos hN_pos hz).le
    rw [← Real.sq_sqrt hnn]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2
    rw [localLawControl_def]
    linarith [inv_nonneg.mpr (mul_pos hN_pos hz).le]
  exact h3.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))

/-- Strict barrier helper for the additive quadratic residual `A Ψ² + E²`: whenever
`4 √A Ψ + 4 E ≤ ‖D(z)‖` (`A ≥ 0`, `E ≥ 0`), we have
`4 ‖semicircleResidual 0 1 z w‖ < ‖D(z)‖²`. -/
theorem four_mul_residual_lt_denom_sq_of_le_add {N : ℕ} (hN : 0 < N) {z w : ℂ} (hz : 0 < z.im)
    {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hres : ‖semicircleResidual 0 1 z w‖ ≤ A * localLawControl N z ^ 2 + E ^ 2)
    (hD : 4 * Real.sqrt A * localLawControl N z + 4 * E ≤
      ‖semicircleStabilityDenom 0 1 z‖) :
    4 * ‖semicircleResidual 0 1 z w‖ < ‖semicircleStabilityDenom 0 1 z‖ ^ 2 := by
  have hΨ_pos : 0 < localLawControl N z := localLawControl_pos hN hz
  have hD_pos : 0 < ‖semicircleStabilityDenom 0 1 z‖ := norm_semicircleStabilityDenom_pos hz
  set a : ℝ := 4 * Real.sqrt A * localLawControl N z
  set b : ℝ := 4 * E
  have ha_nn : 0 ≤ a := by positivity
  have hb_nn : 0 ≤ b := by positivity
  have hsq : (a + b) ^ 2 ≤ ‖semicircleStabilityDenom 0 1 z‖ ^ 2 :=
    pow_le_pow_left₀ (add_nonneg ha_nn hb_nn) hD 2
  have ha2 : a ^ 2 = 16 * A * localLawControl N z ^ 2 := by
    dsimp only [a]; rw [mul_pow, mul_pow, Real.sq_sqrt hA]; ring
  have hb2 : b ^ 2 = 16 * E ^ 2 := by dsimp only [b]; ring
  have hsum : 16 * (A * localLawControl N z ^ 2 + E ^ 2) ≤
      ‖semicircleStabilityDenom 0 1 z‖ ^ 2 := by
    nlinarith only [hsq, ha2, hb2, mul_nonneg ha_nn hb_nn]
  nlinarith only [hres, hsum, sq_pos_of_pos hD_pos]

/-- **Universal additive quadratic stability dichotomy** (valid for ALL `0 < z.im` without upper
bound on `z.im`): if `‖semicircleResidual 0 1 z w‖ ≤ A Ψ² + E²` (`A ≥ 1`, `E ≥ 0`) and
branch selection holds whenever `4 √A Ψ + 4 E ≤ ‖D(z)‖`, then
`‖w - m_sc(z)‖ ≤ 20 A / (N Im z) + 10 E`. -/
theorem norm_sub_m_sc_le_of_quadratic_dichotomy_add {N : ℕ} (hN : 0 < N) {z w : ℂ}
    (hz : 0 < z.im) {A E : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hres : ‖semicircleResidual 0 1 z w‖ ≤ A * localLawControl N z ^ 2 + E ^ 2)
    (hbranch : 4 * Real.sqrt A * localLawControl N z + 4 * E ≤
        ‖semicircleStabilityDenom 0 1 z‖ →
      ‖w - resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖semicircleStabilityDenom 0 1 z‖ / 2) :
    ‖w - resolventTransform (semicircleReal 0 1) z‖ ≤
      20 * A / ((N : ℝ) * z.im) + 10 * E := by
  set m := resolventTransform (semicircleReal 0 1) z
  set D := semicircleStabilityDenom 0 1 z
  set Ψ := localLawControl N z
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNη_pos : 0 < (N : ℝ) * z.im := mul_pos hN_pos hz
  have hΨ_pos : 0 < Ψ := localLawControl_pos hN hz
  have hD_pos : 0 < ‖D‖ := norm_semicircleStabilityDenom_pos hz
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have h2im : 2 * m.im ≤ ‖D‖ := by
    linarith [two_mul_im_add_im_le_norm_semicircleStabilityDenom z]
  have hA_pos : 0 < A := by linarith
  have hsqA : Real.sqrt A ≤ A := by
    nlinarith only [hA, Real.sq_sqrt hA_pos.le, Real.sqrt_nonneg A]
  set q : ℝ := A / ((N : ℝ) * z.im)
  have hq_nn : 0 ≤ q := by positivity
  have hgoal_rw : 20 * A / ((N : ℝ) * z.im) = 20 * q := by dsimp only [q]; ring
  rw [hgoal_rw]
  by_cases hcase : 4 * Real.sqrt A * Ψ + 4 * E ≤ ‖D‖
  · have hstab := norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1) hz
      (by simpa only [NNReal.coe_one, one_mul] using hbranch hcase)
    have hΨ_sq : Ψ ^ 2 ≤ 2 * (m.im / ((N : ℝ) * z.im)) + 2 * ((N : ℝ) * z.im)⁻¹ ^ 2 := by
      have him_nn : 0 ≤ m.im / ((N : ℝ) * z.im) := div_nonneg hm_im_pos.le hNη_pos.le
      have hsq : Real.sqrt (m.im / ((N : ℝ) * z.im)) ^ 2 = m.im / ((N : ℝ) * z.im) :=
        Real.sq_sqrt him_nn
      rw [show Ψ = Real.sqrt (m.im / ((N : ℝ) * z.im)) + ((N : ℝ) * z.im)⁻¹ from
        localLawControl_def N z]
      have hdiff_sq :=
        sq_nonneg (Real.sqrt (m.im / ((N : ℝ) * z.im)) - ((N : ℝ) * z.im)⁻¹)
      nlinarith only [hsq, hdiff_sq]
    have hterm1 : 2 * A * (2 * (m.im / ((N : ℝ) * z.im))) / ‖D‖ ≤ 2 * q := by
      rw [div_le_iff₀ hD_pos]
      have h1 : 2 * A * (2 * (m.im / ((N : ℝ) * z.im))) = (2 * q) * (2 * m.im) := by
        dsimp only [q]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2im (by positivity)
    have hterm2 : 2 * A * (2 * ((N : ℝ) * z.im)⁻¹ ^ 2) / ‖D‖ ≤ q := by
      have hD_inv : 4 * Real.sqrt A * ((N : ℝ) * z.im)⁻¹ ≤ ‖D‖ := by
        have hΨ_ge : ((N : ℝ) * z.im)⁻¹ ≤ Ψ := by
          dsimp only [Ψ]; rw [localLawControl_def]
          linarith [Real.sqrt_nonneg (m.im / ((N : ℝ) * z.im))]
        have h1 := mul_le_mul_of_nonneg_left hΨ_ge (by positivity : 0 ≤ 4 * Real.sqrt A)
        linarith only [hcase, h1, hE]
      rw [div_le_iff₀ hD_pos]
      calc 2 * A * (2 * ((N : ℝ) * z.im)⁻¹ ^ 2)
          = (Real.sqrt A / ((N : ℝ) * z.im)) * (4 * Real.sqrt A * ((N : ℝ) * z.im)⁻¹) := by
            rw [inv_eq_one_div]; field_simp [hNη_pos.ne']
            rw [Real.sq_sqrt hA_pos.le]; ring
        _ ≤ q * ‖D‖ :=
            mul_le_mul (div_le_div_of_nonneg_right hsqA hNη_pos.le) hD_inv
              (by positivity) hq_nn
    have hterm3 : 2 * E ^ 2 / ‖D‖ ≤ E / 2 := by
      rw [div_le_iff₀ hD_pos]
      have h4E : 4 * E ≤ ‖D‖ := by
        linarith only [hcase, mul_nonneg (by positivity : 0 ≤ 4 * Real.sqrt A) hΨ_pos.le]
      nlinarith only [h4E, hE]
    calc ‖w - m‖ ≤ 2 * ‖semicircleResidual 0 1 z w‖ / ‖D‖ := hstab
      _ ≤ 2 * (A * Ψ ^ 2 + E ^ 2) / ‖D‖ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hres zero_le_two) hD_pos.le
      _ ≤ (2 * A * (2 * (m.im / ((N : ℝ) * z.im))) / ‖D‖ +
            2 * A * (2 * ((N : ℝ) * z.im)⁻¹ ^ 2) / ‖D‖) + 2 * E ^ 2 / ‖D‖ := by
          have hsplit : 2 * (A * (2 * (m.im / ((N : ℝ) * z.im)) +
              2 * ((N : ℝ) * z.im)⁻¹ ^ 2) + E ^ 2) / ‖D‖ =
              (2 * A * (2 * (m.im / ((N : ℝ) * z.im))) / ‖D‖ +
                2 * A * (2 * ((N : ℝ) * z.im)⁻¹ ^ 2) / ‖D‖) +
                2 * E ^ 2 / ‖D‖ := by ring
          rw [← hsplit]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left hΨ_sq hA_pos.le) le_rfl) zero_le_two) hD_pos.le
      _ ≤ (2 * q + q) + E / 2 := add_le_add (add_le_add hterm1 hterm2) hterm3
      _ ≤ 20 * q + 10 * E := by linarith only [hq_nn, hE]
  · push Not at hcase
    have hamgm :
        4 * Real.sqrt A * Real.sqrt (m.im / ((N : ℝ) * z.im)) ≤ ‖D‖ / 2 + 4 * q := by
      have h1 : (4 * Real.sqrt A * Real.sqrt (m.im / ((N : ℝ) * z.im))) ^ 2 =
          (2 * m.im) * (8 * q) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hA_pos.le,
          Real.sq_sqrt (div_nonneg hm_im_pos.le hNη_pos.le)]
        dsimp only [q]; ring
      have h2 : (2 * m.im) * (8 * q) ≤ ‖D‖ * (8 * q) :=
        mul_le_mul_of_nonneg_right h2im (by positivity)
      have h3 : ‖D‖ * (8 * q) ≤ (‖D‖ / 2 + 4 * q) ^ 2 := by
        nlinarith only [sq_nonneg (‖D‖ / 2 - 4 * q)]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp (by linarith only [h1, h2, h3])
    have h4Ψ : 4 * Real.sqrt A * Ψ ≤ ‖D‖ / 2 + 8 * q := by
      have hΨ_eq : Ψ = Real.sqrt (m.im / ((N : ℝ) * z.im)) + ((N : ℝ) * z.im)⁻¹ :=
        localLawControl_def N z
      rw [hΨ_eq, mul_add]
      have hinv : 4 * Real.sqrt A * ((N : ℝ) * z.im)⁻¹ ≤ 4 * q := by
        have h4q : 4 * q = 4 * A / ((N : ℝ) * z.im) := by dsimp only [q]; ring
        rw [inv_eq_one_div, mul_one_div, h4q]
        exact div_le_div_of_nonneg_right (by linarith only [hsqA]) hNη_pos.le
      linarith only [hamgm, hinv]
    have hD_le : ‖D‖ ≤ 16 * q + 8 * E := by linarith only [hcase, h4Ψ]
    have hsqrtAΨ : Real.sqrt A * Ψ ≤ 4 * q + E := by linarith only [h4Ψ, hD_le]
    have hsqrt_res : Real.sqrt ‖semicircleResidual 0 1 z w‖ ≤ 4 * q + 2 * E := by
      have hsub : Real.sqrt ‖semicircleResidual 0 1 z w‖ ≤ Real.sqrt A * Ψ + E := by
        calc Real.sqrt ‖semicircleResidual 0 1 z w‖
            ≤ Real.sqrt (A * Ψ ^ 2 + E ^ 2) := Real.sqrt_le_sqrt hres
          _ ≤ Real.sqrt A * Ψ + E := by
              refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
              have hsq : (Real.sqrt A * Ψ) ^ 2 = A * Ψ ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hA_pos.le]
              nlinarith only [hsq, mul_nonneg (mul_nonneg (Real.sqrt_nonneg A) hΨ_pos.le) hE]
      linarith only [hsub, hsqrtAΨ]
    have hmin := min_norm_sub_semicircleReal_roots_le_sqrt (a := 0) (v := 1) zero_lt_one hz w
    simp only [NNReal.coe_one, div_one] at hmin
    have htri : ‖w - m‖ ≤ ‖D‖ + Real.sqrt ‖semicircleResidual 0 1 z w‖ := by
      rcases le_or_gt ‖w - m‖ ‖w - semicircleUnstableRoot 0 1 z‖ with hle | hgt
      · have h1 : ‖w - m‖ ≤ Real.sqrt ‖semicircleResidual 0 1 z w‖ := by
          rwa [min_eq_left hle] at hmin
        linarith only [h1, norm_nonneg D]
      · have h1 : ‖w - semicircleUnstableRoot 0 1 z‖ ≤
            Real.sqrt ‖semicircleResidual 0 1 z w‖ := by
          rwa [min_eq_right hgt.le] at hmin
        have hdiff : w - m = (w - semicircleUnstableRoot 0 1 z) - D := by
          dsimp only [D, m]; rw [← resolventTransform_sub_unstableRoot_eq_denom hz]; ring
        rw [hdiff]
        have h2 := norm_sub_le (w - semicircleUnstableRoot 0 1 z) D
        linarith only [h1, h2]
    linarith only [htri, hD_le, hsqrt_res]

end SemicircleDichotomyHelpers

/-! ### 2. Optimal `N⁻⁴`-net subgrid and sharp Schur error split -/

section OptGridAndSchur

/-- Real-axis `N⁻⁴`-grid coordinate on `[-5, 5]`. -/
noncomputable def optGridRe (N : ℕ) (a : Fin (10 * N ^ 4 + 1)) : ℝ :=
  -5 + (a.val : ℝ) / (N : ℝ) ^ 4

/-- Definitional expansion of `ProbabilityTheory.optGridRe`. -/
theorem optGridRe_def (N : ℕ) (a : Fin (10 * N ^ 4 + 1)) :
    optGridRe N a = -5 + (a.val : ℝ) / (N : ℝ) ^ 4 := rfl

/-- Imaginary-axis `N⁻⁴`-grid height on `[η_min, η_max]`. -/
noncomputable def optGridIm (N : ℕ) (η_max η_min : ℝ)
    (b : Fin (⌈η_max * (N : ℝ) ^ 4⌉₊ + 1)) : ℝ :=
  max η_min (η_max - (b.val : ℝ) / (N : ℝ) ^ 4)

/-- Definitional expansion of `ProbabilityTheory.optGridIm`. -/
theorem optGridIm_def (N : ℕ) (η_max η_min : ℝ)
    (b : Fin (⌈η_max * (N : ℝ) ^ 4⌉₊ + 1)) :
    optGridIm N η_max η_min b = max η_min (η_max - (b.val : ℝ) / (N : ℝ) ^ 4) := rfl

/-- Spectral `N⁻⁴`-grid point on `[-5, 5] × [η_min, η_max]`. -/
noncomputable def optGridPt (N : ℕ) (η_max η_min : ℝ)
    (a : Fin (10 * N ^ 4 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 4⌉₊ + 1)) : ℂ :=
  (optGridRe N a : ℂ) + (optGridIm N η_max η_min b : ℂ) * I

/-- Definitional expansion of `ProbabilityTheory.optGridPt`. -/
theorem optGridPt_def (N : ℕ) (η_max η_min : ℝ)
    (a : Fin (10 * N ^ 4 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 4⌉₊ + 1)) :
    optGridPt N η_max η_min a b =
      (optGridRe N a : ℂ) + (optGridIm N η_max η_min b : ℂ) * I := rfl

/-- Real part of `optGridPt`. -/
@[simp] theorem optGridPt_re (N : ℕ) (η_max η_min : ℝ)
    (a : Fin (10 * N ^ 4 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 4⌉₊ + 1)) :
    (optGridPt N η_max η_min a b).re = optGridRe N a := by
  simp [optGridPt_def]

/-- Imaginary part of `optGridPt`. -/
@[simp] theorem optGridPt_im (N : ℕ) (η_max η_min : ℝ)
    (a : Fin (10 * N ^ 4 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 4⌉₊ + 1)) :
    (optGridPt N η_max η_min a b).im = optGridIm N η_max η_min b := by
  simp [optGridPt_def]

/-- Every `optGridPt` point has `|re| ≤ 5` and `η_min ≤ im ≤ η_max`. -/
theorem optGridPt_bounds {N : ℕ} (hN : 1 ≤ N) {η_max η_min : ℝ} (hη : η_min ≤ η_max)
    (a : Fin (10 * N ^ 4 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 4⌉₊ + 1)) :
    |(optGridPt N η_max η_min a b).re| ≤ 5 ∧
      η_min ≤ (optGridPt N η_max η_min a b).im ∧
      (optGridPt N η_max η_min a b).im ≤ η_max := by
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hN) 4
  refine ⟨?_, ?_, ?_⟩
  · rw [optGridPt_re, optGridRe_def, abs_le]
    have ha_le : (a.val : ℝ) ≤ 10 * (N : ℝ) ^ 4 := by exact_mod_cast Nat.le_of_lt_succ a.isLt
    have hdiv_nn : 0 ≤ (a.val : ℝ) / (N : ℝ) ^ 4 := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hdiv_le : (a.val : ℝ) / (N : ℝ) ^ 4 ≤ 10 := (div_le_iff₀ hN_pos).mpr ha_le
    constructor <;> linarith
  · rw [optGridPt_im, optGridIm_def]; exact le_max_left _ _
  · rw [optGridPt_im, optGridIm_def]
    exact max_le hη (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) b.val) hN_pos.le])

/-- Every `optGridPt` point (for `3 ≤ N`, `0 < η_min`) is identically equal to a point of
`localLawGridPt`, so `weakLocalLawEvent` directly gives the Schur bounds at `optGridPt`. -/
theorem optGridPt_eq_localLawGridPt {N : ℕ} (hN : 3 ≤ N)
    {η_max η_min : ℝ} (hη_pos : 0 < η_min)
    (a : Fin (10 * N ^ 4 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 4⌉₊ + 1)) :
    ∃ (a' : Fin (4 * N ^ 6 + 1)) (b' : Fin (⌈η_max * (N : ℝ) ^ 5⌉₊ + 1)),
      optGridPt N η_max η_min a b = localLawGridPt N η_max η_min a' b' := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h5le : 5 * N ^ 5 ≤ 2 * N ^ 6 := by
    have : 5 * N ^ 5 ≤ 2 * N * N ^ 5 := Nat.mul_le_mul_right _ (by omega)
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using this
  have ha_lt : 2 * N ^ 6 - 5 * N ^ 5 + a.val * N < 4 * N ^ 6 + 1 := by
    have ha1 : a.val * N ≤ 10 * N ^ 4 * N := Nat.mul_le_mul_right N (Nat.le_of_lt_succ a.isLt)
    have ha2 : 10 * N ^ 4 * N = 10 * N ^ 5 := by ring
    omega
  refine ⟨⟨2 * N ^ 6 - 5 * N ^ 5 + a.val * N, ha_lt⟩,
    ⟨min (b.val * N) ⌈η_max * (N : ℝ) ^ 5⌉₊, by omega⟩, ?_⟩
  rw [optGridPt_def, localLawGridPt_def]
  congr 1
  · congr 1
    rw [optGridRe_def, localLawGridRe_def]
    have hcast : ((2 * N ^ 6 - 5 * N ^ 5 + a.val * N : ℕ) : ℝ) =
        2 * (N : ℝ) ^ 6 - 5 * (N : ℝ) ^ 5 + (a.val : ℝ) * (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub h5le]; push_cast; ring
    rw [hcast]
    field_simp [hN_pos.ne']
    ring
  · congr 2
    rw [optGridIm_def, localLawGridIm_def]
    by_cases hle : b.val * N ≤ ⌈η_max * (N : ℝ) ^ 5⌉₊
    · simp only [Nat.min_eq_left hle, Nat.cast_mul]
      congr 1; field_simp [hN_pos.ne']
    · push Not at hle
      simp only [Nat.min_eq_right hle.le]
      have h1 : η_max * (N : ℝ) ^ 5 ≤ (⌈η_max * (N : ℝ) ^ 5⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : η_max ≤ (⌈η_max * (N : ℝ) ^ 5⌉₊ : ℝ) / (N : ℝ) ^ 5 :=
        (le_div_iff₀ (pow_pos hN_pos 5)).mpr h1
      have h3 : (⌈η_max * (N : ℝ) ^ 5⌉₊ : ℝ) < (b.val : ℝ) * (N : ℝ) := by
        exact_mod_cast hle
      have h4 : η_max < (b.val : ℝ) / (N : ℝ) ^ 4 := by
        rw [lt_div_iff₀ (pow_pos hN_pos 4)]
        have : η_max * (N : ℝ) ^ 5 < (b.val : ℝ) * (N : ℝ) := h1.trans_lt h3
        have hN5 : (N : ℝ) ^ 5 = (N : ℝ) ^ 4 * (N : ℝ) := by ring
        rw [hN5, ← mul_assoc] at this
        exact lt_of_mul_lt_mul_right this hN_pos.le
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]

/-- Every point `z` with `|z.re| ≤ 5` and `η_min ≤ z.im ≤ η_max` lies within `2 / N⁴` of
an `optGridPt` point `z_g` with `z.im ≤ z_g.im`. -/
theorem exists_optGridPt_close {N : ℕ} (hN : 1 ≤ N) {η_max η_min : ℝ} (hη_pos : 0 < η_min)
    {z : ℂ} (hre : |z.re| ≤ 5) (him_lo : η_min ≤ z.im) (him_hi : z.im ≤ η_max) :
    ∃ (a : Fin (10 * N ^ 4 + 1)) (b : Fin (⌈η_max * (N : ℝ) ^ 4⌉₊ + 1)),
      ‖z - optGridPt N η_max η_min a b‖ ≤ 2 / (N : ℝ) ^ 4 ∧
      z.im ≤ (optGridPt N η_max η_min a b).im := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN4_pos : (0 : ℝ) < (N : ℝ) ^ 4 := pow_pos hN_pos 4
  have hre_lo : -5 ≤ z.re := (abs_le.mp hre).1
  have hre_hi : z.re ≤ 5 := (abs_le.mp hre).2
  set a0 : ℕ := ⌊(z.re + 5) * (N : ℝ) ^ 4⌋₊
  have ha0_le : a0 ≤ 10 * N ^ 4 := by
    refine Nat.floor_le_of_le ?_
    have : (z.re + 5) * (N : ℝ) ^ 4 ≤ 10 * (N : ℝ) ^ 4 := by nlinarith
    exact_mod_cast this
  set b0 : ℕ := ⌊(η_max - z.im) * (N : ℝ) ^ 4⌋₊
  have hb0_le : b0 ≤ ⌈η_max * (N : ℝ) ^ 4⌉₊ := by
    refine Nat.floor_le_of_le ?_
    have h1 : (η_max - z.im) * (N : ℝ) ^ 4 ≤ η_max * (N : ℝ) ^ 4 := by nlinarith
    exact h1.trans (Nat.le_ceil _)
  refine ⟨⟨a0, Nat.lt_succ_of_le ha0_le⟩, ⟨b0, Nat.lt_succ_of_le hb0_le⟩, ?_, ?_⟩
  · have ha_abs :
        |z.re - optGridRe N ⟨a0, Nat.lt_succ_of_le ha0_le⟩| ≤ 1 / (N : ℝ) ^ 4 := by
      rw [optGridRe_def]
      have hlo : (a0 : ℝ) ≤ (z.re + 5) * (N : ℝ) ^ 4 :=
        Nat.floor_le (mul_nonneg (by linarith) hN4_pos.le)
      have hhi : (z.re + 5) * (N : ℝ) ^ 4 < (a0 : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_le]
      have h1 : (a0 : ℝ) / (N : ℝ) ^ 4 ≤ z.re + 5 := (div_le_iff₀ hN4_pos).mpr hlo
      have h2 : z.re + 5 < ((a0 : ℝ) + 1) / (N : ℝ) ^ 4 := (lt_div_iff₀ hN4_pos).mpr hhi
      rw [add_div] at h2
      constructor <;> linarith
    have hb_lo : (b0 : ℝ) ≤ (η_max - z.im) * (N : ℝ) ^ 4 :=
      Nat.floor_le (mul_nonneg (by linarith) hN4_pos.le)
    have hb_hi : (η_max - z.im) * (N : ℝ) ^ 4 < (b0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have him_ge : z.im ≤ η_max - (b0 : ℝ) / (N : ℝ) ^ 4 := by
      have h1 : (b0 : ℝ) / (N : ℝ) ^ 4 ≤ η_max - z.im := (div_le_iff₀ hN4_pos).mpr hb_lo
      linarith
    have hb_abs : |z.im - optGridIm N η_max η_min ⟨b0, Nat.lt_succ_of_le hb0_le⟩| ≤
        1 / (N : ℝ) ^ 4 := by
      rw [optGridIm_def, max_eq_right (him_lo.trans him_ge), abs_le]
      have h2 : η_max - z.im < ((b0 : ℝ) + 1) / (N : ℝ) ^ 4 :=
        (lt_div_iff₀ hN4_pos).mpr hb_hi
      rw [add_div] at h2
      constructor <;> linarith
    calc ‖z - optGridPt N η_max η_min ⟨a0, Nat.lt_succ_of_le ha0_le⟩
            ⟨b0, Nat.lt_succ_of_le hb0_le⟩‖
        ≤ |z.re - optGridRe N ⟨a0, Nat.lt_succ_of_le ha0_le⟩| +
            |z.im - optGridIm N η_max η_min ⟨b0, Nat.lt_succ_of_le hb0_le⟩| := by
          have h := norm_le_abs_re_add_abs_im (z - optGridPt N η_max η_min
            ⟨a0, Nat.lt_succ_of_le ha0_le⟩ ⟨b0, Nat.lt_succ_of_le hb0_le⟩)
          simpa only [Complex.sub_re, Complex.sub_im, optGridPt_re, optGridPt_im] using h
      _ ≤ 1 / (N : ℝ) ^ 4 + 1 / (N : ℝ) ^ 4 := add_le_add ha_abs hb_abs
      _ = 2 / (N : ℝ) ^ 4 := by ring
  · rw [optGridPt_im, optGridIm_def]
    have hb_lo : (b0 : ℝ) ≤ (η_max - z.im) * (N : ℝ) ^ 4 :=
      Nat.floor_le (mul_nonneg (by linarith) hN4_pos.le)
    have h1 : (b0 : ℝ) / (N : ℝ) ^ 4 ≤ η_max - z.im := (div_le_iff₀ hN4_pos).mpr hb_lo
    exact le_max_of_le_right (by linarith)

/-- Comparing `Ψ_N(z_g)` with `Ψ_N(z)` when `‖z - z_g‖ ≤ 2 / N⁴`,
`N⁻¹ ≤ z.im ≤ z_g.im`, and `z.im ≤ N`: we have `Ψ_N(z_g) ≤ 3 Ψ_N(z)`. -/
theorem localLawControl_le_three_mul_of_close {N : ℕ} (hN : 1 ≤ N) {z zg : ℂ}
    (hz_lo : (N : ℝ)⁻¹ ≤ z.im) (hz_hi : z.im ≤ (N : ℝ))
    (hdist : ‖z - zg‖ ≤ 2 / (N : ℝ) ^ 4) (him_le : z.im ≤ zg.im) :
    localLawControl N zg ≤ 3 * localLawControl N z := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hz_pos : 0 < z.im := lt_of_lt_of_le (inv_pos.mpr hN_pos) hz_lo
  have hzg_pos : 0 < zg.im := lt_of_lt_of_le hz_pos him_le
  have hNη_pos : 0 < (N : ℝ) * z.im := mul_pos hN_pos hz_pos
  have hNηg_pos : 0 < (N : ℝ) * zg.im := mul_pos hN_pos hzg_pos
  set m := resolventTransform (semicircleReal 0 1) z
  set mg := resolventTransform (semicircleReal 0 1) zg
  have hm_im_nn : 0 ≤ m.im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_pos).le
  have hmg_sub : mg.im ≤ m.im + 2 / (N : ℝ) ^ 2 := by
    have hdiff := bgg_norm_resTrans_semi_sub_le hz_pos hzg_pos
    have h1 : |m.im - mg.im| ≤ ‖z - zg‖ / (z.im * zg.im) := by
      have := (Complex.abs_im_le_norm (m - mg)).trans hdiff
      simpa only [Complex.sub_im] using this
    have h2 : ‖z - zg‖ / (z.im * zg.im) ≤ 2 / (N : ℝ) ^ 2 := by
      have hdenom : (N : ℝ)⁻¹ * (N : ℝ)⁻¹ ≤ z.im * zg.im :=
        mul_le_mul hz_lo (hz_lo.trans him_le) (by positivity) hz_pos.le
      calc ‖z - zg‖ / (z.im * zg.im)
          ≤ (2 / (N : ℝ) ^ 4) / ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) :=
            div_le_div₀ (by positivity) hdist (by positivity) hdenom
        _ = 2 / (N : ℝ) ^ 2 := by field_simp [hN_pos.ne']
    linarith [(abs_le.mp (h1.trans h2)).1]
  have hdiv : mg.im / ((N : ℝ) * zg.im) ≤
      m.im / ((N : ℝ) * z.im) + 2 * ((N : ℝ) * z.im)⁻¹ ^ 2 := by
    have h1 : mg.im / ((N : ℝ) * zg.im) ≤ (m.im + 2 / (N : ℝ) ^ 2) / ((N : ℝ) * z.im) :=
      (div_le_div_of_nonneg_right hmg_sub hNηg_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hNη_pos
          (mul_le_mul_of_nonneg_left him_le hN_pos.le))
    have h2 : (2 / (N : ℝ) ^ 2) / ((N : ℝ) * z.im) ≤ 2 * ((N : ℝ) * z.im)⁻¹ ^ 2 := by
      have hle : (N : ℝ) * z.im ≤ (N : ℝ) ^ 2 := by nlinarith only [hN_pos, hz_hi]
      have hrew :
          2 * ((N : ℝ) * z.im)⁻¹ ^ 2 = 2 / (((N : ℝ) * z.im) * ((N : ℝ) * z.im)) := by
        field_simp [hNη_pos.ne']
      rw [div_div, hrew]
      exact div_le_div_of_nonneg_left zero_le_two (mul_pos hNη_pos hNη_pos)
        (mul_le_mul_of_nonneg_right hle hNη_pos.le)
    rw [add_div] at h1
    linarith
  have hsqrt : Real.sqrt (mg.im / ((N : ℝ) * zg.im)) ≤
      Real.sqrt (m.im / ((N : ℝ) * z.im)) + 2 * ((N : ℝ) * z.im)⁻¹ := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    have hsq1 : Real.sqrt (m.im / ((N : ℝ) * z.im)) ^ 2 = m.im / ((N : ℝ) * z.im) :=
      Real.sq_sqrt (div_nonneg hm_im_nn hNη_pos.le)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (m.im / ((N : ℝ) * z.im)))
      (inv_nonneg.mpr hNη_pos.le), sq_nonneg ((N : ℝ) * z.im)⁻¹]
  have hinv_le : ((N : ℝ) * zg.im)⁻¹ ≤ ((N : ℝ) * z.im)⁻¹ :=
    inv_anti₀ hNη_pos (mul_le_mul_of_nonneg_left him_le hN_pos.le)
  rw [localLawControl_def, localLawControl_def]
  linarith [Real.sqrt_nonneg (m.im / ((N : ℝ) * z.im))]

/-- Sharp single-entry bound for `wignerQuadFluct` and `wignerMinorShift` separately. -/
theorem norm_wignerQuadFluct_and_minorShift_le_sharp {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0)
    (S : Fin N → Fin N → ℝ) {c₂ : ℝ} (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_le : ∀ i j, S i j ≤ c₂ / (N : ℝ)) {z : ℂ} (hz : 0 < z.im)
    {B : ℝ} (hB : 0 ≤ B) (hBη : 4 * B ≤ z.im) (i : Fin N)
    (hGii : ‖(A - z • 1)⁻¹ i i‖ ≤ 2) (hdiag : ‖A i i‖ ≤ Real.sqrt B)
    (hoff : ∀ j : {a : Fin N // a ≠ i},
      ‖∑ a : {a : Fin N // a ≠ i},
        (((A.submatrix (↑) (↑) :
          Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j a * A a.1 i‖ ≤
        Real.sqrt B * Real.sqrt
          (((((A.submatrix (↑) (↑) :
            Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im / z.im))
    (hquad : ‖star (fun a : {a // a ≠ i} ↦ A a.1 i) ⬝ᵥ
        ((((A.submatrix (↑) (↑) :
          Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
          fun a : {a // a ≠ i} ↦ A a.1 i) -
        ∑ j : {a // a ≠ i}, (S i j.1 : ℂ) *
          (((A.submatrix (↑) (↑) :
            Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j‖ ≤
      B * Real.sqrt
        (((((A.submatrix (↑) (↑) :
          Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im / z.im)) :
    let mN : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin N, (A - z • 1)⁻¹ j j
    ‖wignerQuadFluct A S z i‖ ≤
      Real.sqrt B + ((N : ℝ) * B) * Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) ∧
    ‖wignerMinorShift A S z i‖ ≤ 4 * c₂ * ((N : ℝ) * B) * mN.im / ((N : ℝ) * z.im) := by
  intro mN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂_nn : 0 ≤ c₂ := by
    have := (hS_nn i i).trans (hS_le i i)
    exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have htr := im_minorResolvent_trace_le_two_mul hN hA hR hz hB hBη i hGii hoff
  have hmN_im_nn : 0 ≤ mN.im := by
    have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    simp only [mN, hcast, Complex.im_ofReal_mul, Complex.im_sum]
    exact mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun j _ ↦
        (hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) j).le)
  refine ⟨?_, ?_⟩
  · rw [wignerQuadFluct_def]
    have hq2 : B * Real.sqrt
        (((((A.submatrix (↑) (↑) :
          Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im / z.im) ≤
        ((N : ℝ) * B) * Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) := by
      have h1 : B * Real.sqrt (2 * (N : ℝ) * mN.im / z.im) =
          ((N : ℝ) * B) * Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) := by
        have h2 : 2 * (N : ℝ) * mN.im / z.im =
            (N : ℝ) ^ 2 * (2 * mN.im / ((N : ℝ) * z.im)) := by
          field_simp [hN_pos.ne', hz.ne']
        rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_pos.le]; ring
      calc B * Real.sqrt
            (((((A.submatrix (↑) (↑) :
              Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace).im / z.im)
          ≤ B * Real.sqrt (2 * (N : ℝ) * mN.im / z.im) := by gcongr
        _ = ((N : ℝ) * B) * Real.sqrt (2 * mN.im / ((N : ℝ) * z.im)) := h1
    exact (norm_sub_le _ _).trans (add_le_add hdiag (hquad.trans hq2))
  · have hms := norm_wignerMinorShift_le_of_offDiag_le hA hR S hz i (hS_nn i) (hS_le i) hoff
    rw [Real.sq_sqrt hB] at hms
    have htr_nn : 0 ≤ ((((A.submatrix (↑) (↑) :
        Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace.im / z.im) := by
      have : 0 ≤ ((((A.submatrix (↑) (↑) :
          Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace.im) := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
        exact Finset.sum_nonneg fun j _ ↦
          ((hA.submatrix _).im_inv_sub_smul_one_apply_self_pos (by simpa using hz) j).le
      exact div_nonneg this hz.le
    calc ‖wignerMinorShift A S z i‖
        ≤ ‖(A - z • 1)⁻¹ i i‖ * (c₂ / (N : ℝ)) * B *
            ((((A.submatrix (↑) (↑) :
              Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace.im / z.im) := hms
      _ ≤ 2 * (c₂ / (N : ℝ)) * B * (2 * (N : ℝ) * mN.im / z.im) := by gcongr
      _ = 4 * c₂ * ((N : ℝ) * B) * mN.im / ((N : ℝ) * z.im) := by
          field_simp [hN_pos.ne', hz.ne']; ring

end OptGridAndSchur

end

end ProbabilityTheory
