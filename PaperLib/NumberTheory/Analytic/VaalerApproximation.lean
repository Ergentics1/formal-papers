module

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Vaaler Trigonometric Polynomial Approximation of the Sawtooth Function

Vaaler's degree-$J$ trigonometric approximation $\psi^*_J(x)$ of $\tilde{B}_1(x) = \{x\} - 1/2$
(`Asymptotics.periodicBernoulli 1`), its nonnegative Fejér error majorant $\sigma_J(x)$, and
the unconditional 1D indicator sandwich for `Real.distInt y ≤ δ` ($J \ge 0$,
$0 \le \delta \le 1/2$).

## Main declarations

- `CircleMethod.vaalerWeight`, `CircleMethod.vaalerWeight_nonneg`,
  `CircleMethod.vaalerWeight_le_one`, `CircleMethod.vaalerWeight_add_one_sub`,
  `CircleMethod.continuous_vaalerWeight`: Vaaler's compactly supported continuous smoothing weight
  $W(t) \in [0, 1]$ on $\mathbb{R}$ ($W(0) = 1$, $W(t) = 0$ for $|t| \ge 1$).
- `CircleMethod.vaalerSawtooth`, `CircleMethod.vaalerError`, `CircleMethod.vaalerCoeff`,
  `CircleMethod.vaalerErrorCoeff`: trigonometric approximants and complex Fourier coefficients.
- `CircleMethod.vaalerError_nonneg`, `CircleMethod.abs_vaalerSawtooth_sub_periodicBernoulli_le`:
  Fejér nonnegativity and Vaaler's sawtooth inequality $|\psi^*_J(x) - \tilde{B}_1(x)| \le
  \sigma_J(x)$.
- `CircleMethod.vaalerSawtoothDiff`, `CircleMethod.vaalerErrorSum`,
  `CircleMethod.vaalerDiffCoeff`, `CircleMethod.vaalerErrorSumCoeff`,
  `CircleMethod.abs_indicator_distInt_sub_vaaler_le`: 1D indicator sandwich for
  `Real.distInt y ≤ δ` with Fourier coefficient bounds.
-/

public section

namespace CircleMethod

/-! ### 1. Vaaler Weight -/

/-- Vaaler's smoothing weight $W(t) = \pi |t| (1 - |t|) \cot(\pi |t|) + |t|$ for $0 < |t| < 1$,
extended continuously by $W(0) = 1$ and $W(t) = 0$ for $|t| \ge 1$. -/
noncomputable def vaalerWeight (t : ℝ) : ℝ :=
  if t = 0 then 1
  else if 1 ≤ |t| then 0
  else Real.pi * |t| * (1 - |t|) * Real.cot (Real.pi * |t|) + |t|

theorem vaalerWeight_def (t : ℝ) : vaalerWeight t =
    if t = 0 then 1
    else if 1 ≤ |t| then 0
    else Real.pi * |t| * (1 - |t|) * Real.cot (Real.pi * |t|) + |t| := by
  rfl

@[simp, grind =] theorem vaalerWeight_zero : vaalerWeight 0 = 1 := by simp [vaalerWeight]

@[simp, grind =] theorem vaalerWeight_neg (t : ℝ) : vaalerWeight (-t) = vaalerWeight t := by
  simp [vaalerWeight]

@[simp, grind =] theorem vaalerWeight_one : vaalerWeight 1 = 0 := by simp [vaalerWeight]

/-- Vanishing `W(t) = 0` for `|t| ≥ 1`. -/
theorem vaalerWeight_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : vaalerWeight t = 0 := by
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht
  simp [vaalerWeight_def, ht0, ht]

/-- Evaluation `W(1/2) = 1/2`. -/
theorem vaalerWeight_half : vaalerWeight (1 / 2) = 1 / 2 := by
  have hcot : Real.cot (Real.pi * |(1 / 2 : ℝ)|) = 0 := by
    rw [abs_of_pos (by positivity), show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
  have hlt : ¬ (1 ≤ |(1 / 2 : ℝ)|) := by norm_num
  simp only [vaalerWeight_def, show ¬((1 / 2 : ℝ) = 0) by norm_num, hlt, ↓reduceIte, hcot]
  norm_num

/-- Explicit cotangent formula for `vaalerWeight t` when `0 < |t| < 1`. -/
theorem vaalerWeight_of_ne_zero {t : ℝ} (ht : t ≠ 0) (ht1 : |t| < 1) :
    vaalerWeight t = Real.pi * |t| * (1 - |t|) * Real.cot (Real.pi * |t|) + |t| := by
  simp [vaalerWeight_def, ht, not_le.mpr ht1]

private lemma cot_pi_one_sub (t : ℝ) :
    Real.cot (Real.pi * (1 - t)) = -Real.cot (Real.pi * t) := by
  rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.cot_eq_cos_div_sin,
    Real.cos_pi_sub, Real.sin_pi_sub, neg_div, ← Real.cot_eq_cos_div_sin]

/-- Complementary symmetry `W(t) + W(1 - t) = 1` for `t ∈ [0, 1]`. -/
theorem vaalerWeight_add_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    vaalerWeight t + vaalerWeight (1 - t) = 1 := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simp
  have h1 : |t| < 1 := by rwa [abs_of_pos hpos]
  have h2 : |1 - t| < 1 := by rw [abs_of_pos (sub_pos.mpr hlt)]; linarith
  rw [vaalerWeight_of_ne_zero hpos.ne' h1, vaalerWeight_of_ne_zero (sub_pos.mpr hlt).ne' h2,
    abs_of_pos hpos, abs_of_pos (sub_pos.mpr hlt), cot_pi_one_sub]
  ring

private lemma continuousAt_vaalerWeight_zero : ContinuousAt vaalerWeight 0 := by
  rw [continuousAt_iff_punctured_nhds, vaalerWeight_zero]
  have hsin_deriv : Filter.Tendsto (fun y : ℝ ↦ Real.sin y / y) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [div_eq_inv_mul, Real.sin_zero, Real.cos_zero] using h
  have hpi_abs : Filter.Tendsto (fun x : ℝ ↦ Real.pi * |x|) (nhdsWithin 0 {0}ᶜ)
      (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun x : ℝ ↦ Real.pi * |x|) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero Real.pi_ne_zero (abs_ne_zero.mpr hx)
  have hquot : Filter.Tendsto (fun x : ℝ ↦ (Real.pi * |x|) / Real.sin (Real.pi * |x|))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (hsin_deriv.comp hpi_abs).inv₀ one_ne_zero
    simpa [Function.comp_def, inv_div] using h
  have hmain : Filter.Tendsto
      (fun x : ℝ ↦ (1 - |x|) * ((Real.pi * |x|) / Real.sin (Real.pi * |x|)) *
        Real.cos (Real.pi * |x|) + |x|)
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ 1 - |x|) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hc : Continuous (fun x : ℝ ↦ 1 - |x|) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun x : ℝ ↦ Real.cos (Real.pi * |x|))
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hc : Continuous (fun x : ℝ ↦ Real.cos (Real.pi * |x|)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Filter.Tendsto (fun x : ℝ ↦ |x|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : Continuous (fun x : ℝ ↦ |x|) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using ((h1.mul hquot).mul h2).add h3
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with x hx0 hx1
  have hlt1 : |x| < 1 := by simpa [Real.dist_eq] using hx1
  rw [vaalerWeight_of_ne_zero hx0 hlt1, Real.cot_eq_cos_div_sin]
  ring

/-- Continuity of Vaaler's smoothing weight `W : ℝ → ℝ` on all of `ℝ`. -/
@[fun_prop] theorem continuous_vaalerWeight : Continuous vaalerWeight := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → ContinuousAt vaalerWeight t := by
    intro t ht0
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · exact continuousAt_vaalerWeight_zero
    rcases lt_trichotomy t 1 with ht_lt | rfl | ht_gt
    · have hEq : vaalerWeight =ᶠ[nhds t]
          fun x ↦ Real.pi * x * (1 - x) *
            (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) + x := by
        filter_upwards [Ioo_mem_nhds ht_pos ht_lt] with x hx
        have hlt1 : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
        rw [vaalerWeight_of_ne_zero hx.1.ne' hlt1, abs_of_pos hx.1, Real.cot_eq_cos_div_sin]
      have hsin : Real.sin (Real.pi * t) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht_pos)
          (mul_lt_of_lt_one_right Real.pi_pos ht_lt)).ne'
      have hc : ContinuousAt
          (fun x ↦ Real.pi * x * (1 - x) * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) + x)
          t := by
        fun_prop (disch := assumption)
      exact hc.congr hEq.symm
    · rw [continuousAt_iff_continuous_left_right]
      constructor
      · have hleft : ContinuousWithinAt (fun x ↦ 1 - vaalerWeight (1 - x)) (Set.Iic 1) 1 := by
          have hsub : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := by fun_prop
          have hcomp : ContinuousAt (fun x : ℝ ↦ 1 - vaalerWeight (1 - x)) 1 :=
            continuousAt_const.sub
              (ContinuousAt.comp (g := vaalerWeight) (f := fun x : ℝ ↦ 1 - x)
                (by simpa using continuousAt_vaalerWeight_zero) hsub)
          exact hcomp.continuousWithinAt
        refine hleft.congr_of_eventuallyEq ?_ (by simp)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with x hx0 hx1
        linarith [vaalerWeight_add_one_sub (le_of_lt hx0) hx1]
      · have hright : ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 1) 1 :=
          continuousWithinAt_const
        refine hright.congr_of_eventuallyEq ?_ (by simp)
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact vaalerWeight_of_one_le_abs (le_trans hx (le_abs_self x))
    · have hEq : vaalerWeight =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht_gt] with x hx
        exact vaalerWeight_of_one_le_abs (le_trans (le_of_lt hx) (le_abs_self x))
      exact continuousAt_const.congr hEq.symm
  rw [continuous_iff_continuousAt]
  intro t
  rcases le_or_gt 0 t with ht | ht
  · exact hnonneg t ht
  · have hEq : vaalerWeight = fun x ↦ vaalerWeight (-x) := funext fun x ↦ (vaalerWeight_neg x).symm
    rw [hEq]
    exact (hnonneg (-t) (by linarith)).comp continuousAt_neg

private lemma mul_cos_le_sin_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    θ * Real.cos θ ≤ Real.sin θ := by
  have hd (x : ℝ) : HasDerivAt (fun t ↦ Real.sin t - t * Real.cos t) (x * Real.sin x) x :=
    ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv
      (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) (by fun_prop)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hd x).deriv]
      exact mul_nonneg hx.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le)
  have hle := hmono ⟨le_rfl, Real.pi_pos.le⟩ hθ hθ.1
  simp only [Real.sin_zero, zero_mul, sub_zero] at hle; linarith

/-- Nonnegativity `0 ≤ W(t)` for `|t| ≤ 1`. -/
theorem vaalerWeight_nonneg {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ vaalerWeight t := by
  by_cases ht0 : t = 0
  · simp [ht0]
  rcases eq_or_lt_of_le ht with h1 | hlt1
  · rcases (abs_eq zero_le_one).mp h1 with rfl | rfl <;> simp
  have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (abs_pos.mpr ht0))
    (mul_lt_of_lt_one_right Real.pi_pos hlt1)
  have hineq := mul_cos_le_sin_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht),
    mul_le_of_le_one_right Real.pi_pos.le (by linarith [abs_nonneg t])⟩
  rw [show Real.pi * (1 - |t|) = Real.pi - Real.pi * |t| by ring, Real.sin_pi_sub,
    Real.cos_pi_sub] at hineq
  rw [vaalerWeight_of_ne_zero ht0 hlt1, Real.cot_eq_cos_div_sin,
    show Real.pi * |t| * (1 - |t|) * (Real.cos (Real.pi * |t|) / Real.sin (Real.pi * |t|)) + |t| =
      |t| * (Real.sin (Real.pi * |t|) + (Real.pi - Real.pi * |t|) * Real.cos (Real.pi * |t|)) /
        Real.sin (Real.pi * |t|) by field_simp [hsin.ne']; ring]
  exact div_nonneg (mul_nonneg (abs_nonneg t) (by linarith)) hsin.le

/-- Upper bound `W(t) ≤ 1` for `|t| ≤ 1`. -/
theorem vaalerWeight_le_one {t : ℝ} (ht : |t| ≤ 1) : vaalerWeight t ≤ 1 := by
  by_cases ht0 : t = 0
  · simp [ht0]
  rcases eq_or_lt_of_le ht with h1 | hlt1
  · rcases (abs_eq zero_le_one).mp h1 with rfl | rfl <;> simp
  have hp0 : 0 < Real.pi * |t| := mul_pos Real.pi_pos (abs_pos.mpr ht0)
  have hp1 : Real.pi * |t| < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hlt1
  have hsin := Real.sin_pos_of_pos_of_lt_pi hp0 hp1
  have hineq := mul_cos_le_sin_of_mem_Icc ⟨hp0.le, hp1.le⟩
  rw [vaalerWeight_of_ne_zero ht0 hlt1, Real.cot_eq_cos_div_sin, ← sub_nonneg,
    show 1 - (Real.pi * |t| * (1 - |t|) *
      (Real.cos (Real.pi * |t|) / Real.sin (Real.pi * |t|)) + |t|) =
      (1 - |t|) * (Real.sin (Real.pi * |t|) - Real.pi * |t| * Real.cos (Real.pi * |t|)) /
        Real.sin (Real.pi * |t|) by field_simp [hsin.ne']; ring]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hineq)) hsin.le

/-! ### 2. Vaaler Sawtooth Approximant, Fejér Error, and Fourier Coefficients -/

/-- Vaaler's degree-$J$ trigonometric polynomial approximant $\psi^*_J(x)$ to $\tilde{B}_1(x)$. -/
noncomputable def vaalerSawtooth (J : ℕ) (x : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ h ∈ Finset.Icc 1 J,
    (1 / (h : ℝ)) * vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) * Real.sin (2 * Real.pi * (h : ℝ) * x)

theorem vaalerSawtooth_def (J : ℕ) (x : ℝ) : vaalerSawtooth J x = -(1 / Real.pi) *
    ∑ h ∈ Finset.Icc 1 J, (1 / (h : ℝ)) * vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) *
      Real.sin (2 * Real.pi * (h : ℝ) * x) := by rfl

@[simp, grind =] theorem vaalerSawtooth_zero_left (x : ℝ) : vaalerSawtooth 0 x = 0 := by
  simp [vaalerSawtooth]

/-- Vaaler's Fejér-type error majorant $\sigma_J(x)$. -/
noncomputable def vaalerError (J : ℕ) (x : ℝ) : ℝ :=
  (1 / (2 * ((J : ℝ) + 1))) * (1 + 2 * ∑ h ∈ Finset.Icc 1 J,
    (1 - (h : ℝ) / ((J : ℝ) + 1)) * Real.cos (2 * Real.pi * (h : ℝ) * x))

theorem vaalerError_def (J : ℕ) (x : ℝ) : vaalerError J x = (1 / (2 * ((J : ℝ) + 1))) *
    (1 + 2 * ∑ h ∈ Finset.Icc 1 J,
      (1 - (h : ℝ) / ((J : ℝ) + 1)) * Real.cos (2 * Real.pi * (h : ℝ) * x)) := by rfl

@[simp, grind =] theorem vaalerError_zero_left (x : ℝ) : vaalerError 0 x = 1 / 2 := by
  simp [vaalerError]

/-- The $h$-th complex Fourier coefficient of `CircleMethod.vaalerSawtooth J`. -/
noncomputable def vaalerCoeff (J : ℕ) (h : ℤ) : ℂ :=
  if h = 0 ∨ (J : ℤ) < |h| then 0
  else -((2 * (Real.pi : ℂ) * Complex.I * (h : ℂ))⁻¹) *
    (vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) : ℂ)

theorem vaalerCoeff_def (J : ℕ) (h : ℤ) : vaalerCoeff J h =
    if h = 0 ∨ (J : ℤ) < |h| then 0
    else -((2 * (Real.pi : ℂ) * Complex.I * (h : ℂ))⁻¹) *
      (vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) : ℂ) := by rfl

@[simp, grind =] theorem vaalerCoeff_zero_right (J : ℕ) : vaalerCoeff J 0 = 0 := by
  simp [vaalerCoeff]

/-- Vanishing of `vaalerCoeff J h` for frequencies `|h| > J`. -/
theorem vaalerCoeff_of_lt_abs {J : ℕ} {h : ℤ} (hh : (J : ℤ) < |h|) : vaalerCoeff J h = 0 := by
  simp [vaalerCoeff, hh]

/-- Oddness `vaalerCoeff J (-h) = -vaalerCoeff J h`. -/
theorem vaalerCoeff_neg (J : ℕ) (h : ℤ) : vaalerCoeff J (-h) = -vaalerCoeff J h := by
  by_cases hh : h = 0 ∨ (J : ℤ) < |h|
  · rcases hh with rfl | hlt <;> simp [vaalerCoeff_of_lt_abs, *]
  · have hneg : ¬ (-h = 0 ∨ (J : ℤ) < |-h|) := by simpa [neg_eq_zero, abs_neg] using hh
    simp only [vaalerCoeff_def, hneg, hh, ↓reduceIte, Int.cast_neg, neg_div, vaalerWeight_neg]; ring

/-- The $h$-th complex Fourier coefficient of `CircleMethod.vaalerError J`. -/
noncomputable def vaalerErrorCoeff (J : ℕ) (h : ℤ) : ℂ :=
  if (J : ℤ) < |h| then 0
  else (((1 / (2 * ((J : ℝ) + 1))) * (1 - |(h : ℝ)| / ((J : ℝ) + 1)) : ℝ) : ℂ)

theorem vaalerErrorCoeff_def (J : ℕ) (h : ℤ) : vaalerErrorCoeff J h = if (J : ℤ) < |h| then 0
    else (((1 / (2 * ((J : ℝ) + 1))) * (1 - |(h : ℝ)| / ((J : ℝ) + 1)) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem vaalerErrorCoeff_zero (J : ℕ) :
    vaalerErrorCoeff J 0 = 1 / (2 * ((J : ℂ) + 1)) := by simp [vaalerErrorCoeff]

/-- Vanishing of `vaalerErrorCoeff J h` for frequencies `|h| > J`. -/
theorem vaalerErrorCoeff_of_lt_abs {J : ℕ} {h : ℤ} (hh : (J : ℤ) < |h|) :
    vaalerErrorCoeff J h = 0 := by simp [vaalerErrorCoeff, hh]

/-- Evenness `vaalerErrorCoeff J (-h) = vaalerErrorCoeff J h`. -/
theorem vaalerErrorCoeff_neg (J : ℕ) (h : ℤ) :
    vaalerErrorCoeff J (-h) = vaalerErrorCoeff J h := by simp [vaalerErrorCoeff, abs_neg]

private lemma sum_Icc_erase_zero_eq {M : Type*} [AddCommMonoid M] (J : ℕ) (f : ℤ → M) :
    ∑ h ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, f h =
      ∑ h ∈ Finset.Icc 1 J, (f (h : ℤ) + f (-(h : ℤ))) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hsp : (Finset.Icc (-((J + 1 : ℕ) : ℤ)) (J + 1 : ℕ)).erase 0 =
        insert ((J + 1 : ℕ) : ℤ) (insert (-((J + 1 : ℕ) : ℤ))
          ((Finset.Icc (-(J : ℤ)) J).erase 0)) := by
      ext h; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc : Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih, hIcc,
      Finset.sum_insert (by simp)]
    abel

private lemma stdExp_eq_cos_add_sin_mul_I (θ : ℝ) :
    stdExp θ = (Real.cos (2 * Real.pi * θ) : ℂ) + (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I := by
  rw [stdExp_def, show (2 * Real.pi * Complex.I * (θ : ℂ)) =
    ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]

private lemma stdExp_sub_stdExp_neg (θ : ℝ) :
    stdExp θ - stdExp (-θ) = 2 * Complex.I * (Real.sin (2 * Real.pi * θ) : ℂ) := by
  rw [stdExp_eq_cos_add_sin_mul_I θ, stdExp_eq_cos_add_sin_mul_I (-θ), mul_neg,
    Real.cos_neg, Real.sin_neg]; push_cast; ring

private lemma stdExp_add_stdExp_neg (θ : ℝ) :
    stdExp θ + stdExp (-θ) = 2 * (Real.cos (2 * Real.pi * θ) : ℂ) := by
  rw [stdExp_eq_cos_add_sin_mul_I θ, stdExp_eq_cos_add_sin_mul_I (-θ), mul_neg,
    Real.cos_neg, Real.sin_neg]; push_cast; ring

/-- Fourier expansion of `CircleMethod.vaalerSawtooth J`. -/
theorem vaalerSawtooth_eq_sum_stdExp (J : ℕ) (x : ℝ) :
    (vaalerSawtooth J x : ℂ) =
      ∑ h ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, vaalerCoeff J h * stdExp ((h : ℝ) * x) := by
  rw [sum_Icc_erase_zero_eq, vaalerSawtooth_def]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [Finset.mem_Icc] at hh
  have hcond : ¬ ((h : ℤ) = 0 ∨ (J : ℤ) < |(h : ℤ)|) := by
    rw [abs_of_nonneg (Int.natCast_nonneg h)]; omega
  rw [vaalerCoeff_neg, neg_mul _ (stdExp _), ← sub_eq_add_neg, ← mul_sub]
  simp only [Int.cast_neg, Int.cast_natCast, neg_mul, stdExp_sub_stdExp_neg,
    vaalerCoeff_def, hcond, ↓reduceIte, Complex.ofReal_natCast, mul_assoc]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hhC : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hpi, hhC, Complex.I_ne_zero]

/-- Fourier expansion of `CircleMethod.vaalerError J`. -/
theorem vaalerError_eq_sum_stdExp (J : ℕ) (x : ℝ) :
    (vaalerError J x : ℂ) =
      ∑ h ∈ Finset.Icc (-(J : ℤ)) J, vaalerErrorCoeff J h * stdExp ((h : ℝ) * x) := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(J : ℤ)) J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase (Finset.Icc (-(J : ℤ)) J) _ h0_mem, sum_Icc_erase_zero_eq,
    vaalerError_def]
  simp only [Int.cast_zero, zero_mul, stdExp_zero, mul_one, vaalerErrorCoeff_zero,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_sub,
    mul_add, ← mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [Finset.mem_Icc] at hh
  have hle : ¬ ((J : ℤ) < |(h : ℤ)|) := by rw [abs_of_nonneg (Int.natCast_nonneg h)]; omega
  rw [vaalerErrorCoeff_neg, ← mul_add]
  simp only [Int.cast_neg, Int.cast_natCast, neg_mul, stdExp_add_stdExp_neg,
    vaalerErrorCoeff_def, hle, ↓reduceIte]
  rw [abs_of_nonneg (Nat.cast_nonneg h),
    show 2 * Real.pi * ((h : ℝ) * x) = 2 * Real.pi * (h : ℝ) * x by ring]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_add]; ring

/-- Sharp Fourier coefficient bound `‖vaalerCoeff J h‖ ≤ 1 / (2π |h|)` for `h ≠ 0`. -/
theorem norm_vaalerCoeff_le (J : ℕ) {h : ℤ} (hh : h ≠ 0) :
    ‖vaalerCoeff J h‖ ≤ 1 / (2 * Real.pi * |(h : ℝ)|) := by
  by_cases hlt : (J : ℤ) < |h|
  · rw [vaalerCoeff_of_lt_abs hlt, norm_zero]; positivity
  have hcond : ¬ (h = 0 ∨ (J : ℤ) < |h|) := not_or.mpr ⟨hh, hlt⟩
  have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have ht : |(h : ℝ) / ((J : ℝ) + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hJ1, div_le_one hJ1]
    exact le_trans (by exact_mod_cast not_lt.mp hlt) (le_add_of_nonneg_right zero_le_one)
  simp only [vaalerCoeff_def, hcond, ↓reduceIte, norm_mul, norm_neg, norm_inv, Complex.norm_ofNat,
    Complex.norm_real, Complex.norm_I, Complex.norm_intCast, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one, abs_of_nonneg (vaalerWeight_nonneg ht), ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (vaalerWeight_le_one ht) (by positivity)

/-- Coarse Fourier coefficient bound `‖vaalerCoeff J h‖ ≤ 1 / |h|` for `h ≠ 0`. -/
theorem norm_vaalerCoeff_le_inv (J : ℕ) {h : ℤ} (hh : h ≠ 0) :
    ‖vaalerCoeff J h‖ ≤ 1 / |(h : ℝ)| :=
  (norm_vaalerCoeff_le J hh).trans (one_div_le_one_div_of_le
    (abs_pos.mpr (Int.cast_ne_zero.mpr hh))
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])))

/-- Uniform Fourier coefficient bound `‖vaalerErrorCoeff J h‖ ≤ 1 / (2(J + 1))`. -/
theorem norm_vaalerErrorCoeff_le (J : ℕ) (h : ℤ) :
    ‖vaalerErrorCoeff J h‖ ≤ 1 / (2 * ((J : ℝ) + 1)) := by
  by_cases hlt : (J : ℤ) < |h|
  · rw [vaalerErrorCoeff_of_lt_abs hlt, norm_zero]; positivity
  have hle : |(h : ℝ)| ≤ (J : ℝ) := by exact_mod_cast not_lt.mp hlt
  have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hfrac1 : |(h : ℝ)| / ((J : ℝ) + 1) ≤ 1 := (div_le_one hJ1).mpr (by linarith)
  simp only [vaalerErrorCoeff_def, hlt, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hfrac1))]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

@[simp, grind =] theorem vaalerSawtooth_add_intCast (J : ℕ) (x : ℝ) (m : ℤ) :
    vaalerSawtooth J (x + m) = vaalerSawtooth J x := by
  rw [vaalerSawtooth_def, vaalerSawtooth_def]; congr 1
  exact Finset.sum_congr rfl fun h _ ↦ by
    rw [show 2 * Real.pi * (h : ℝ) * (x + m) =
      2 * Real.pi * (h : ℝ) * x + ((h : ℤ) * m : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]

@[simp, grind =] theorem vaalerSawtooth_sub_intCast (J : ℕ) (x : ℝ) (m : ℤ) :
    vaalerSawtooth J (x - m) = vaalerSawtooth J x := by
  simpa [sub_eq_add_neg] using vaalerSawtooth_add_intCast J x (-m)

theorem periodic_vaalerSawtooth (J : ℕ) : Function.Periodic (vaalerSawtooth J) 1 := fun x ↦ by
  exact_mod_cast vaalerSawtooth_add_intCast J x 1

@[simp, grind =] theorem vaalerSawtooth_neg (J : ℕ) (x : ℝ) :
    vaalerSawtooth J (-x) = -vaalerSawtooth J x := by
  simp only [vaalerSawtooth_def, mul_neg, Real.sin_neg, Finset.sum_neg_distrib, neg_mul, neg_neg]

@[simp, grind =] theorem vaalerSawtooth_intCast (J : ℕ) (m : ℤ) : vaalerSawtooth J m = 0 := by
  have h0 : vaalerSawtooth J 0 = 0 := by
    have h := vaalerSawtooth_neg J 0; rw [neg_zero] at h; linarith
  simpa [h0] using vaalerSawtooth_add_intCast J 0 m

@[simp, grind =] theorem vaalerSawtooth_zero_right (J : ℕ) : vaalerSawtooth J 0 = 0 := by
  simpa using vaalerSawtooth_intCast J 0

@[fun_prop] theorem continuous_vaalerSawtooth (J : ℕ) : Continuous (vaalerSawtooth J) := by
  change Continuous (fun x ↦ vaalerSawtooth J x); simp_rw [vaalerSawtooth_def]; fun_prop

@[simp, grind =] theorem vaalerError_add_intCast (J : ℕ) (x : ℝ) (m : ℤ) :
    vaalerError J (x + m) = vaalerError J x := by
  rw [vaalerError_def, vaalerError_def]; congr 3
  exact Finset.sum_congr rfl fun h _ ↦ by
    rw [show 2 * Real.pi * (h : ℝ) * (x + m) =
      2 * Real.pi * (h : ℝ) * x + ((h : ℤ) * m : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]

@[simp, grind =] theorem vaalerError_sub_intCast (J : ℕ) (x : ℝ) (m : ℤ) :
    vaalerError J (x - m) = vaalerError J x := by
  simpa [sub_eq_add_neg] using vaalerError_add_intCast J x (-m)

theorem periodic_vaalerError (J : ℕ) : Function.Periodic (vaalerError J) 1 := fun x ↦ by
  exact_mod_cast vaalerError_add_intCast J x 1

@[simp, grind =] theorem vaalerError_neg (J : ℕ) (x : ℝ) :
    vaalerError J (-x) = vaalerError J x := by
  simp only [vaalerError_def, mul_neg, Real.cos_neg]

@[fun_prop] theorem continuous_vaalerError (J : ℕ) : Continuous (vaalerError J) := by
  change Continuous (fun x ↦ vaalerError J x); simp_rw [vaalerError_def]; fun_prop

/-! ### 3. Fejér Positivity and Vaaler's Sawtooth Lemma -/

private lemma card_fiber_sub_range (J : ℕ) {h : ℤ} (hh : h ∈ Finset.Icc (-(J : ℤ)) J) :
    (Finset.filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = h)
      (Finset.range (J + 1) ×ˢ Finset.range (J + 1))).card = J + 1 - h.natAbs := by
  rw [Finset.mem_Icc] at hh
  let φ : ℕ → ℕ × ℕ := fun m ↦ if 0 ≤ h then (m + h.natAbs, m) else (m, m + h.natAbs)
  refine (Finset.card_nbij' φ (fun p ↦ min p.1 p.2) ?_ ?_ ?_ ?_).symm.trans (Finset.card_range _)
  · intro m hm; simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_product,
      φ] at hm ⊢; split_ifs <;> omega
  · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hp ⊢; omega
  · intro m _; simp only [φ]; split_ifs <;> omega
  · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, φ] at hp ⊢; split_ifs <;> ext <;> omega

/-- Fejér sum-of-squares representation of `CircleMethod.vaalerError J x`. -/
theorem vaalerError_eq_fejer_norm_sq (J : ℕ) (x : ℝ) :
    vaalerError J x = (1 / (2 * ((J : ℝ) + 1) ^ 2)) *
      ‖∑ k ∈ Finset.range (J + 1), stdExp ((k : ℝ) * x)‖ ^ 2 := by
  rw [← Complex.ofReal_inj, vaalerError_eq_sum_stdExp]
  set S : ℂ := ∑ k ∈ Finset.range (J + 1), stdExp ((k : ℝ) * x)
  have hS_sq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
    simpa [Complex.star_def] using (Complex.mul_conj' S).symm
  have hprod : S * star S = ∑ p ∈ Finset.range (J + 1) ×ˢ Finset.range (J + 1),
      stdExp (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) * x) := by
    dsimp only [S]; rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, star_stdExp, ← stdExp_add]; rw [← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by congr 1; push_cast; ring
  have hfib : (∑ p ∈ Finset.range (J + 1) ×ˢ Finset.range (J + 1),
      stdExp (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) * x)) =
      ∑ h ∈ Finset.Icc (-(J : ℤ)) J, ((J + 1 - h.natAbs : ℕ) : ℂ) * stdExp ((h : ℝ) * x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ))
      (t := Finset.Icc (-(J : ℤ)) J) fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hcongr : ∑ p ∈ Finset.range (J + 1) ×ˢ Finset.range (J + 1) with
        (p.1 : ℤ) - (p.2 : ℤ) = h, stdExp (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) * x) =
        ∑ p ∈ Finset.range (J + 1) ×ˢ Finset.range (J + 1) with
        (p.1 : ℤ) - (p.2 : ℤ) = h, stdExp ((h : ℝ) * x) :=
      Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
    rw [hcongr, Finset.sum_const, card_fiber_sub_range J hh, nsmul_eq_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, hS_sq, hprod, hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [Finset.mem_Icc] at hh
  have hle : ¬ ((J : ℤ) < |h|) := not_lt.mpr (abs_le.mpr hh)
  rw [← mul_assoc, vaalerErrorCoeff_def]; simp only [hle, ↓reduceIte]; congr 1
  have hJ1 : ((J : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (show (J : ℝ) + 1 ≠ 0 by positivity)
  have hsub : ((J + 1 - h.natAbs : ℕ) : ℝ) = (J : ℝ) + 1 - |(h : ℝ)| := by
    rw [Nat.cast_sub (by omega : h.natAbs ≤ J + 1), Nat.cast_add, Nat.cast_one,
      Nat.cast_natAbs, Int.cast_abs]
  rw [show ((J + 1 - h.natAbs : ℕ) : ℂ) = (((J + 1 - h.natAbs : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    hsub]; push_cast; field_simp [hJ1]

@[simp, grind =] theorem vaalerError_intCast (J : ℕ) (m : ℤ) : vaalerError J m = 1 / 2 := by
  rw [vaalerError_eq_fejer_norm_sq]
  have hsum : ∑ k ∈ Finset.range (J + 1), stdExp ((k : ℝ) * m) = (((J : ℝ) + 1 : ℝ) : ℂ) := by
    have h1 : ∀ k ∈ Finset.range (J + 1), stdExp ((k : ℝ) * m) = 1 := fun k _ ↦ by
      rw [show (k : ℝ) * (m : ℤ) = (((k : ℤ) * m : ℤ) : ℝ) by push_cast; ring, stdExp_intCast]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; rfl
  have hJ1 : (J : ℝ) + 1 ≠ 0 := by positivity
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp [hJ1]

@[simp, grind =] theorem vaalerError_zero_right (J : ℕ) : vaalerError J 0 = 1 / 2 := by
  simpa using vaalerError_intCast J 0

/-- Nonnegativity `0 ≤ σ_J(x)`. -/
theorem vaalerError_nonneg (J : ℕ) (x : ℝ) : 0 ≤ vaalerError J x := by
  rw [vaalerError_eq_fejer_norm_sq]; positivity

/-- Uniform upper bound `σ_J(x) ≤ 1 / 2`. -/
theorem vaalerError_le_half (J : ℕ) (x : ℝ) : vaalerError J x ≤ 1 / 2 := by
  rw [vaalerError_eq_fejer_norm_sq]
  have hn : ‖∑ k ∈ Finset.range (J + 1), stdExp ((k : ℝ) * x)‖ ≤ (J : ℝ) + 1 :=
    (norm_sum_le _ _).trans_eq (by simp [norm_stdExp])
  have hsq : ‖∑ k ∈ Finset.range (J + 1), stdExp ((k : ℝ) * x)‖ ^ 2 ≤ ((J : ℝ) + 1) ^ 2 := by
    nlinarith [norm_nonneg (∑ k ∈ Finset.range (J + 1), stdExp ((k : ℝ) * x))]
  have hJ1 : (J : ℝ) + 1 ≠ 0 := by positivity
  exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [hJ1])

/-! #### 3A. Interpolation at $k/(J+1)$ and Vaaler--Rolle Zero Counting -/

private lemma sum_range_stdExp_div_eq_zero {J k : ℕ} (hk1 : 1 ≤ k) (hkJ : k ≤ J) :
    ∑ h ∈ Finset.range (J + 1), (stdExp ((k : ℝ) / ((J : ℝ) + 1))) ^ h = 0 := by
  have hN0 : (J : ℝ) + 1 ≠ 0 := by positivity
  have hne : stdExp ((k : ℝ) / ((J : ℝ) + 1)) - 1 ≠ 0 := fun heq ↦ by
    have hnorm : ‖stdExp ((k : ℝ) / ((J : ℝ) + 1)) - 1‖ = 0 := by simp [heq]
    rw [show stdExp ((k : ℝ) / ((J : ℝ) + 1)) =
        Complex.exp (Complex.I * ((2 * Real.pi * ((k : ℝ) / ((J : ℝ) + 1)) : ℝ) : ℂ)) by
          rw [stdExp_def]; push_cast; ring_nf,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos,
      mul_eq_zero, abs_eq_zero] at hnorm
    rcases hnorm with h2 | hsin
    · norm_num at h2
    · have hkpos : (0 : ℝ) < (k : ℝ) / ((J : ℝ) + 1) :=
        div_pos (by exact_mod_cast hk1) (by positivity)
      have hklt : (k : ℝ) / ((J : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr
        (by exact_mod_cast (by omega : k < J + 1))
      have hpos := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hkpos)
        (mul_lt_of_lt_one_right Real.pi_pos hklt)
      rw [show 2 * Real.pi * ((k : ℝ) / ((J : ℝ) + 1)) / 2 =
        Real.pi * ((k : ℝ) / ((J : ℝ) + 1)) by ring] at hsin
      linarith
  have hpow : (stdExp ((k : ℝ) / ((J : ℝ) + 1))) ^ (J + 1) = 1 := by
    have hmul : ((J + 1 : ℕ) : ℝ) * ((k : ℝ) / ((J : ℝ) + 1)) = (k : ℤ) := by
      push_cast; field_simp [hN0]
    rw [← stdExp_nat_mul, hmul, stdExp_intCast]
  have hg := geom_sum_mul (stdExp ((k : ℝ) / ((J : ℝ) + 1))) (J + 1)
  rw [hpow, sub_self] at hg; exact (mul_eq_zero.mp hg).resolve_right hne

private lemma cos_sum_Icc_div_natCast_succ {J k : ℕ} (hk1 : 1 ≤ k) (hkJ : k ≤ J) :
    ∑ h ∈ Finset.Icc 1 J, Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / ((J : ℝ) + 1))) = -1 := by
  have herase : (Finset.range (J + 1)).erase 0 = Finset.Icc 1 J := by
    ext h; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
  have hadd := Finset.add_sum_erase (Finset.range (J + 1))
    (fun h ↦ (stdExp ((k : ℝ) / ((J : ℝ) + 1))) ^ h) (Finset.mem_range.mpr (Nat.succ_pos J))
  rw [sum_range_stdExp_div_eq_zero hk1 hkJ, pow_zero, herase] at hadd
  have hre := congr_arg Complex.re hadd
  have hterm (h : ℕ) : ((stdExp ((k : ℝ) / ((J : ℝ) + 1))) ^ h).re =
      Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / ((J : ℝ) + 1))) := by
    rw [← stdExp_nat_mul, stdExp_eq_cos_add_sin_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_assoc]
  simp only [Complex.add_re, Complex.one_re, Complex.re_sum, hterm, Complex.zero_re] at hre
  linarith

private lemma sum_Icc_pair_symm {M : Type*} [AddCommMonoid M] (J : ℕ) (f : ℕ → M) :
    ∑ h ∈ Finset.Icc 1 J, f h + ∑ h ∈ Finset.Icc 1 J, f h =
      ∑ h ∈ Finset.Icc 1 J, (f h + f (J + 1 - h)) := by
  have hrev : ∑ h ∈ Finset.Icc 1 J, f (J + 1 - h) = ∑ h ∈ Finset.Icc 1 J, f h :=
    Finset.sum_nbij (fun h ↦ J + 1 - h)
      (fun h hh ↦ by simp only [Finset.mem_Icc] at hh ⊢; omega)
      (fun a ha b hb hab ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega)
      (fun h hh ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hh
        exact ⟨J + 1 - h, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega,
          by dsimp only; omega⟩)
      (fun _ _ ↦ rfl)
  rw [Finset.sum_add_distrib, hrev]

private lemma sin_mul_sum_cos_eq (θ : ℝ) (k : ℕ) :
    Real.sin θ * ∑ m ∈ Finset.range k,
        (Real.cos (2 * ((m : ℝ) + 1) * θ) + Real.cos (2 * (m : ℝ) * θ)) =
      Real.cos θ * Real.sin (2 * (k : ℝ) * θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hstep : Real.sin θ * (Real.cos (2 * ((k : ℝ) + 1) * θ) + Real.cos (2 * (k : ℝ) * θ)) =
        Real.cos θ * (Real.sin (2 * ((k : ℝ) + 1) * θ) - Real.sin (2 * (k : ℝ) * θ)) := by
      rw [show 2 * ((k : ℝ) + 1) * θ = (2 * (k : ℝ) + 1) * θ + θ by ring,
        show 2 * (k : ℝ) * θ = (2 * (k : ℝ) + 1) * θ - θ by ring,
        Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
    push_cast; linarith

private lemma sin_nat_sub_div_natCast_succ {J k h : ℕ} (hh : h ≤ J + 1) :
    Real.sin (2 * Real.pi * ((J + 1 - h : ℕ) : ℝ) * ((k : ℝ) / ((J : ℝ) + 1))) =
      -Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / ((J : ℝ) + 1))) := by
  have hJ1 : (J : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.cast_sub hh, show 2 * Real.pi * (((J + 1 : ℕ) : ℝ) - h) * ((k : ℝ) / ((J : ℝ) + 1)) =
    -(2 * Real.pi * (h : ℝ) * ((k : ℝ) / ((J : ℝ) + 1))) + (k : ℕ) * (2 * Real.pi) by
      push_cast; field_simp [hJ1]; ring, Real.sin_add_nat_mul_two_pi, Real.sin_neg]

private lemma vaalerSawtooth_div_natCast_succ {J k : ℕ} (hk1 : 1 ≤ k) (hkJ : k ≤ J) :
    vaalerSawtooth J ((k : ℝ) / ((J : ℝ) + 1)) = (k : ℝ) / ((J : ℝ) + 1) - 1 / 2 := by
  set N : ℝ := (J : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hN_cast : ((J + 1 : ℕ) : ℝ) = N := by simp only [N]; push_cast; rfl
  let u : ℕ → ℝ := fun h ↦
    (1 / (h : ℝ)) * vaalerWeight ((h : ℝ) / N) * Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))
  have hsaw : -(2 * Real.pi) * vaalerSawtooth J ((k : ℝ) / N) =
      ∑ h ∈ Finset.Icc 1 J, (u h + u (J + 1 - h)) := by
    rw [← sum_Icc_pair_symm, ← two_mul, vaalerSawtooth_def]; dsimp only [N, u]
    rw [← mul_assoc, show -(2 * Real.pi) * -(1 / Real.pi) = 2 by field_simp [Real.pi_ne_zero]]
  have hpair (h : ℕ) (hh : h ∈ Finset.Icc 1 J) :
      u h + u (J + 1 - h) = (Real.pi / N) *
        ((Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
          Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))) := by
    rw [Finset.mem_Icc] at hh
    have ht0 : 0 < (h : ℝ) / N := div_pos (by exact_mod_cast hh.1) hN_pos
    have ht1 : (h : ℝ) / N < 1 := (div_lt_one hN_pos).mpr
      (by simp only [N]; exact_mod_cast (by omega : h < J + 1))
    have hsin : Real.sin (Real.pi * ((h : ℝ) / N)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
        (mul_lt_of_lt_one_right Real.pi_pos ht1)).ne'
    have hNh : N - h ≠ 0 := by
      have : (h : ℝ) < N := by simp only [N]; exact_mod_cast (by omega : h < J + 1)
      linarith
    have habs1 : |(h : ℝ) / N| < 1 := by rwa [abs_of_pos ht0]
    have habs2 : |1 - (h : ℝ) / N| < 1 := by rw [abs_of_pos (sub_pos.mpr ht1)]; linarith
    dsimp only [u]
    rw [show Real.sin (2 * Real.pi * ((J + 1 - h : ℕ) : ℝ) * ((k : ℝ) / N)) =
        -Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) by
          simpa [N] using sin_nat_sub_div_natCast_succ (J := J) (k := k) (by omega : h ≤ J + 1),
      show ((J + 1 - h : ℕ) : ℝ) / N = 1 - (h : ℝ) / N by
        rw [Nat.cast_sub (by omega : h ≤ J + 1), hN_cast]; field_simp [hN_pos.ne'],
      vaalerWeight_of_ne_zero ht0.ne' habs1, vaalerWeight_of_ne_zero (sub_pos.mpr ht1).ne' habs2,
      abs_of_pos ht0, abs_of_pos (sub_pos.mpr ht1), cot_pi_one_sub,
      Real.cot_eq_cos_div_sin, Nat.cast_sub (by omega : h ≤ J + 1), hN_cast]
    field_simp [hN_pos.ne', hNh, hsin, (by exact_mod_cast hh.1 : (0 : ℝ) < h).ne']; ring
  have hcot (h : ℕ) (hh : h ∈ Finset.Icc 1 J) :
      (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
          Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) =
        ∑ m ∈ Finset.range k,
          (Real.cos (2 * Real.pi * (h : ℝ) * (((m + 1 : ℕ) : ℝ) / N)) +
            Real.cos (2 * Real.pi * (h : ℝ) * ((m : ℝ) / N))) := by
    rw [Finset.mem_Icc] at hh
    have hsin_ne : Real.sin (Real.pi * ((h : ℝ) / N)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (div_pos (by exact_mod_cast hh.1) hN_pos))
        (mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hN_pos).mpr
          (by simp only [N]; exact_mod_cast (by omega : h < J + 1))))).ne'
    rw [div_mul_eq_mul_div, div_eq_iff hsin_ne, show 2 * Real.pi * (h : ℝ) * ((k : ℝ) / N) =
      2 * (k : ℝ) * (Real.pi * ((h : ℝ) / N)) by ring,
      ← sin_mul_sum_cos_eq (Real.pi * ((h : ℝ) / N)) k, mul_comm _ (Real.sin _)]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by push_cast; ring_nf
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum, Finset.sum_congr rfl hcot, Finset.sum_comm]
    at hsaw
  have hm_sum (m : ℕ) (hm : m ∈ Finset.range k) :
      ∑ h ∈ Finset.Icc 1 J, (Real.cos (2 * Real.pi * (h : ℝ) * (((m + 1 : ℕ) : ℝ) / N)) +
        Real.cos (2 * Real.pi * (h : ℝ) * ((m : ℝ) / N))) = (if m = 0 then N else 0) - 2 := by
    rw [Finset.mem_range] at hm
    rw [Finset.sum_add_distrib, cos_sum_Icc_div_natCast_succ (Nat.succ_pos m) (by omega)]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [↓reduceIte, Nat.cast_zero, zero_div, mul_zero, Real.cos_zero, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, N]; ring
    · simp only [hm0, ↓reduceIte]
      rw [cos_sum_Icc_div_natCast_succ (Nat.pos_of_ne_zero hm0) (by omega)]; ring
  rw [Finset.sum_congr rfl hm_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' (Finset.range k) 0 _, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    at hsaw
  simp only [Finset.mem_range.mpr hk1, ↓reduceIte] at hsaw
  have hdiv := congrArg (· / -(2 * Real.pi)) hsaw
  change vaalerSawtooth J ((k : ℝ) / N) = _
  field_simp [Real.pi_ne_zero, hN_pos.ne'] at hdiv ⊢; linarith

private noncomputable def vaalerUpper (J : ℕ) (x : ℝ) : ℝ :=
  vaalerSawtooth J x + vaalerError J x - (x - 1 / 2)

private noncomputable def vaalerUpperDeriv (J : ℕ) (x : ℝ) : ℝ :=
  -1 - 2 * ∑ h ∈ Finset.Icc 1 J,
    vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) * Real.cos (2 * Real.pi * (h : ℝ) * x) -
    (2 * Real.pi / ((J : ℝ) + 1)) * ∑ h ∈ Finset.Icc 1 J,
      (h : ℝ) * (1 - (h : ℝ) / ((J : ℝ) + 1)) * Real.sin (2 * Real.pi * (h : ℝ) * x)

private lemma continuous_vaalerUpper (J : ℕ) : Continuous (vaalerUpper J) :=
  ((continuous_vaalerSawtooth J).add (continuous_vaalerError J)).sub
    (continuous_id.sub continuous_const)

private lemma hasDerivAt_vaalerUpper (J : ℕ) (x : ℝ) :
    HasDerivAt (vaalerUpper J) (vaalerUpperDeriv J x) x := by
  have hd_saw : HasDerivAt (vaalerSawtooth J) (-2 * ∑ h ∈ Finset.Icc 1 J,
      vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) * Real.cos (2 * Real.pi * (h : ℝ) * x)) x := by
    have hterm : ∀ h ∈ Finset.Icc 1 J, HasDerivAt
        (fun t ↦ (1 / (h : ℝ)) * vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) *
          Real.sin (2 * Real.pi * (h : ℝ) * t))
        (2 * Real.pi * vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) *
          Real.cos (2 * Real.pi * (h : ℝ) * x)) x := fun h hh ↦ by
      rw [Finset.mem_Icc] at hh; have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (((Real.hasDerivAt_sin (2 * Real.pi * (h : ℝ) * x)).comp x
        ((hasDerivAt_id' x).const_mul (2 * Real.pi * (h : ℝ)))).const_mul
        ((1 / (h : ℝ)) * vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)))).congr_deriv
        (by field_simp [hh_ne])
    have hs := (HasDerivAt.sum hterm).const_mul (-(1 / Real.pi))
    rw [show (fun t ↦ -(1 / Real.pi) * (∑ i ∈ Finset.Icc 1 J, fun s ↦ (1 / (i : ℝ)) *
        vaalerWeight ((i : ℝ) / ((J : ℝ) + 1)) * Real.sin (2 * Real.pi * (i : ℝ) * s)) t) =
        vaalerSawtooth J from funext fun t ↦ by simp [vaalerSawtooth_def, Finset.sum_apply]] at hs
    refine hs.congr_deriv ?_; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [Real.pi_ne_zero]
  have hd_err : HasDerivAt (vaalerError J) (-((2 * Real.pi / ((J : ℝ) + 1)) *
      ∑ h ∈ Finset.Icc 1 J, (h : ℝ) * (1 - (h : ℝ) / ((J : ℝ) + 1)) *
        Real.sin (2 * Real.pi * (h : ℝ) * x))) x := by
    have hterm : ∀ h ∈ Finset.Icc 1 J, HasDerivAt
        (fun t ↦ (1 - (h : ℝ) / ((J : ℝ) + 1)) * Real.cos (2 * Real.pi * (h : ℝ) * t))
        (-2 * Real.pi * (h : ℝ) * (1 - (h : ℝ) / ((J : ℝ) + 1)) *
          Real.sin (2 * Real.pi * (h : ℝ) * x)) x := fun h _ ↦
      (((Real.hasDerivAt_cos (2 * Real.pi * (h : ℝ) * x)).comp x
        ((hasDerivAt_id' x).const_mul (2 * Real.pi * (h : ℝ)))).const_mul
        (1 - (h : ℝ) / ((J : ℝ) + 1))).congr_deriv (by ring)
    have hs := (((HasDerivAt.sum hterm).const_mul 2).const_add 1).const_mul
      (1 / (2 * ((J : ℝ) + 1)))
    rw [show (fun t ↦ (1 / (2 * ((J : ℝ) + 1))) * (1 + 2 * (∑ i ∈ Finset.Icc 1 J, fun s ↦
        (1 - (i : ℝ) / ((J : ℝ) + 1)) * Real.cos (2 * Real.pi * (i : ℝ) * s)) t)) =
        vaalerError J from funext fun t ↦ by simp [vaalerError_def, Finset.sum_apply]] at hs
    refine hs.congr_deriv ?_; have hJ1 : (J : ℝ) + 1 ≠ 0 := by positivity
    rw [← neg_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hJ1]
  exact ((hd_saw.add hd_err).sub ((hasDerivAt_id' x).sub_const (1 / 2))).congr_deriv
    (by dsimp [vaalerUpperDeriv]; ring)

private lemma vaalerUpper_div_natCast_succ {J k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ J + 1) :
    vaalerUpper J ((k : ℝ) / ((J : ℝ) + 1)) = 0 := by
  rcases eq_or_lt_of_le hkN with rfl | hkJ
  · have hJ1 : (J : ℝ) + 1 ≠ 0 := by positivity
    rw [show ((J + 1 : ℕ) : ℝ) / ((J : ℝ) + 1) = 1 by push_cast; exact div_self hJ1,
      vaalerUpper, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num,
      vaalerSawtooth_intCast, vaalerError_intCast]; norm_num
  · have hsum := sum_range_stdExp_div_eq_zero hk1 (by omega : k ≤ J)
    simp_rw [← stdExp_nat_mul] at hsum
    rw [vaalerUpper, vaalerSawtooth_div_natCast_succ hk1 (by omega),
      vaalerError_eq_fejer_norm_sq, hsum, norm_zero]; ring

private lemma vaalerUpperDeriv_div_natCast_succ {J k : ℕ} (hk1 : 1 ≤ k) (hkJ : k ≤ J) :
    vaalerUpperDeriv J ((k : ℝ) / ((J : ℝ) + 1)) = 0 := by
  set N : ℝ := (J : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hN_cast : ((J + 1 : ℕ) : ℝ) = N := by simp only [N]; push_cast; rfl
  have hsum1 : 2 * ∑ h ∈ Finset.Icc 1 J,
      vaalerWeight ((h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) = -1 := by
    rw [two_mul, sum_Icc_pair_symm]
    refine (Finset.sum_congr rfl fun h hh ↦ ?_).trans (cos_sum_Icc_div_natCast_succ hk1 hkJ)
    rw [Finset.mem_Icc] at hh
    have ht0 : 0 < (h : ℝ) / N := div_pos (by exact_mod_cast hh.1) hN_pos
    have ht1 : (h : ℝ) / N < 1 := (div_lt_one hN_pos).mpr
      (by simp only [N]; exact_mod_cast (by omega : h < J + 1))
    have hcos : Real.cos (2 * Real.pi * ((J + 1 - h : ℕ) : ℝ) * ((k : ℝ) / N)) =
        Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) := by
      rw [Nat.cast_sub (by omega : h ≤ J + 1),
        show 2 * Real.pi * (((J + 1 : ℕ) : ℝ) - h) * ((k : ℝ) / N) =
          -(2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) + (k : ℕ) * (2 * Real.pi) by
            rw [hN_cast]; field_simp [hN_pos.ne']; ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    have hW : vaalerWeight ((h : ℝ) / N) + vaalerWeight (1 - (h : ℝ) / N) = 1 :=
      vaalerWeight_add_one_sub ht0.le ht1.le
    rw [show ((J + 1 - h : ℕ) : ℝ) / N = 1 - (h : ℝ) / N by
        rw [Nat.cast_sub (by omega : h ≤ J + 1), hN_cast]; field_simp [hN_pos.ne'],
      hcos, ← add_mul, hW, one_mul]
  have hsum2 : ∑ h ∈ Finset.Icc 1 J,
      (h : ℝ) * (1 - (h : ℝ) / N) * Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) = 0 := by
    suffices h2 : ∑ h ∈ Finset.Icc 1 J,
        (h : ℝ) * (1 - (h : ℝ) / N) * Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) +
        ∑ h ∈ Finset.Icc 1 J,
        (h : ℝ) * (1 - (h : ℝ) / N) * Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) = 0 by
      linarith
    rw [sum_Icc_pair_symm]
    refine Finset.sum_eq_zero fun h hh ↦ ?_; rw [Finset.mem_Icc] at hh
    rw [show Real.sin (2 * Real.pi * ((J + 1 - h : ℕ) : ℝ) * ((k : ℝ) / N)) =
        -Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) by
          simpa [N] using sin_nat_sub_div_natCast_succ (J := J) (k := k) (by omega : h ≤ J + 1),
      Nat.cast_sub (by omega : h ≤ J + 1), hN_cast]
    field_simp [hN_pos.ne']; ring
  dsimp [vaalerUpperDeriv]; simp only [N] at hsum1 hsum2; rw [hsum1, hsum2]; ring

private lemma stdExp_injOn_Ico : Set.InjOn stdExp (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have h1 : stdExp (x - y) = 1 := by rw [stdExp_sub, hxy, div_self (stdExp_ne_zero y)]
  rw [stdExp_def, Complex.exp_eq_one_iff] at h1; obtain ⟨m, hm⟩ := h1
  have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : 2 * (Real.pi : ℂ) * Complex.I * ((x - y : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (m : ℂ) := by linear_combination hm
  have hsubR : x - y = (m : ℝ) := by exact_mod_cast mul_left_cancel₀ hpi hmul
  have hm0 : m = 0 := by
    have : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hx.1, hy.2, hsubR] : (-1 : ℝ) < m)
    have : m < 1 := by exact_mod_cast (by linarith [hx.2, hy.1, hsubR] : (m : ℝ) < 1)
    omega
  linarith [show (m : ℝ) = 0 by exact_mod_cast hm0]

private lemma stdExp_sub_pair_eq (x a b : ℝ) :
    (stdExp x - stdExp a) * (stdExp x - stdExp b) =
      (-4 * (Complex.exp (Real.pi * Complex.I * a) * Complex.exp (Real.pi * Complex.I * b)) *
        stdExp x) * ((Real.sin (Real.pi * (x - a)) * Real.sin (Real.pi * (x - b)) : ℝ) : ℂ) := by
  have hhalf (u v : ℝ) : stdExp u - stdExp v =
      2 * Complex.I * Complex.exp (Real.pi * Complex.I * u) *
        Complex.exp (Real.pi * Complex.I * v) * (Real.sin (Real.pi * (u - v)) : ℂ) := by
    have h1 : Complex.exp (Real.pi * Complex.I * u) * Complex.exp (Real.pi * Complex.I * v) *
        stdExp ((u - v) / 2) = stdExp u := by
      rw [stdExp_def, ← Complex.exp_add, ← Complex.exp_add, stdExp_def]; congr 1; push_cast; ring
    have h2 : Complex.exp (Real.pi * Complex.I * u) * Complex.exp (Real.pi * Complex.I * v) *
        stdExp (-((u - v) / 2)) = stdExp v := by
      rw [stdExp_def, ← Complex.exp_add, ← Complex.exp_add, stdExp_def]; congr 1; push_cast; ring
    rw [← h1, ← h2, ← mul_sub, stdExp_sub_stdExp_neg,
      show 2 * Real.pi * ((u - v) / 2) = Real.pi * (u - v) by ring]; ring
  have hx2 : Complex.exp (Real.pi * Complex.I * x) * Complex.exp (Real.pi * Complex.I * x) =
      stdExp x := by rw [← Complex.exp_add, stdExp_def]; congr 1; ring
  have h4 : (2 * Complex.I) * (2 * Complex.I) = -4 := by
    rw [show (2 * Complex.I) * (2 * Complex.I) = 4 * Complex.I ^ 2 by ring, Complex.I_sq]; ring
  rw [hhalf x a, hhalf x b, Complex.ofReal_mul]
  calc _ = ((2 * Complex.I) * (2 * Complex.I)) *
      (Complex.exp (Real.pi * Complex.I * x) * Complex.exp (Real.pi * Complex.I * x)) *
      (Complex.exp (Real.pi * Complex.I * a) * Complex.exp (Real.pi * Complex.I * b)) *
      ((Real.sin (Real.pi * (x - a)) : ℂ) * (Real.sin (Real.pi * (x - b)) : ℂ)) := by ring
    _ = _ := by rw [h4, hx2]; ring

private lemma stdExp_pow_mul_vaalerUpperDeriv (J : ℕ) (x : ℝ) :
    (stdExp x) ^ J * (vaalerUpperDeriv J x : ℂ) =
      (-Polynomial.X ^ J + ∑ h ∈ Finset.Icc 1 J,
        (Polynomial.C (-(vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) : ℂ) +
            (Real.pi * (h : ℝ) / ((J : ℝ) + 1) * (1 - (h : ℝ) / ((J : ℝ) + 1)) : ℝ) *
              Complex.I) * Polynomial.X ^ (J + h) +
          Polynomial.C (star (-(vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) : ℂ) +
            (Real.pi * (h : ℝ) / ((J : ℝ) + 1) * (1 - (h : ℝ) / ((J : ℝ) + 1)) : ℝ) *
              Complex.I)) * Polynomial.X ^ (J - h))).eval (stdExp x) := by
  let c : ℕ → ℂ := fun h ↦ -(vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) : ℂ) +
    (Real.pi * (h : ℝ) / ((J : ℝ) + 1) * (1 - (h : ℝ) / ((J : ℝ) + 1)) : ℝ) * Complex.I
  simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  have hterm (h : ℕ) (hh : h ∈ Finset.Icc 1 J) :
      c h * (stdExp x) ^ (J + h) + star (c h) * (stdExp x) ^ (J - h) =
        (stdExp x) ^ J * (-(2 * (vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) : ℂ) *
          (Real.cos (2 * Real.pi * (h : ℝ) * x) : ℂ)) -
          (2 * (Real.pi : ℂ) / ((J : ℂ) + 1) * (h : ℂ) * (1 - (h : ℂ) / ((J : ℂ) + 1))) *
            (Real.sin (2 * Real.pi * (h : ℝ) * x) : ℂ)) := by
    rw [Finset.mem_Icc] at hh
    have hz_inv : (stdExp x) ^ (J - h) = (stdExp x) ^ J * (stdExp (-x)) ^ h := by
      have h1 : (stdExp x) ^ h * (stdExp (-x)) ^ h = 1 := by
        rw [← mul_pow, stdExp_neg, mul_inv_cancel₀ (stdExp_ne_zero x), one_pow]
      calc (stdExp x) ^ (J - h) = (stdExp x) ^ (J - h) * ((stdExp x) ^ h * (stdExp (-x)) ^ h) := by
            rw [h1, mul_one]
        _ = (stdExp x) ^ (J - h + h) * (stdExp (-x)) ^ h := by rw [pow_add]; ring
        _ = (stdExp x) ^ J * (stdExp (-x)) ^ h := by rw [Nat.sub_add_cancel hh.2]
    have hst : star (c h) = -(vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) : ℂ) -
        (Real.pi * (h : ℝ) / ((J : ℝ) + 1) * (1 - (h : ℝ) / ((J : ℝ) + 1)) : ℝ) * Complex.I := by
      simp [c, Complex.conj_ofReal, Complex.conj_I]; ring
    have hadd : (stdExp x) ^ h + (stdExp (-x)) ^ h =
        2 * (Real.cos (2 * Real.pi * (h : ℝ) * x) : ℂ) := by
      rw [← stdExp_nat_mul, ← stdExp_nat_mul, show (h : ℝ) * (-x) = -((h : ℝ) * x) by ring,
        stdExp_add_stdExp_neg, show 2 * Real.pi * ((h : ℝ) * x) = 2 * Real.pi * (h : ℝ) * x by ring]
    have hsub : (stdExp x) ^ h - (stdExp (-x)) ^ h =
        2 * Complex.I * (Real.sin (2 * Real.pi * (h : ℝ) * x) : ℂ) := by
      rw [← stdExp_nat_mul, ← stdExp_nat_mul, show (h : ℝ) * (-x) = -((h : ℝ) * x) by ring,
        stdExp_sub_stdExp_neg, show 2 * Real.pi * ((h : ℝ) * x) = 2 * Real.pi * (h : ℝ) * x by ring]
    rw [pow_add, hz_inv]
    calc c h * ((stdExp x) ^ J * (stdExp x) ^ h) + star (c h) * ((stdExp x) ^ J * (stdExp (-x)) ^ h)
        = (stdExp x) ^ J * (-(vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) : ℂ) *
            ((stdExp x) ^ h + (stdExp (-x)) ^ h) +
            (Real.pi * (h : ℝ) / ((J : ℝ) + 1) * (1 - (h : ℝ) / ((J : ℝ) + 1)) : ℝ) * Complex.I *
              ((stdExp x) ^ h - (stdExp (-x)) ^ h)) := by rw [hst]; dsimp [c]; ring
      _ = _ := by rw [hadd, hsub]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  dsimp [vaalerUpperDeriv]
  simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_add,
    Complex.ofReal_sum]
  have hL1 : (2 : ℂ) * ∑ h ∈ Finset.Icc 1 J,
      (vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) : ℂ) * (Real.cos (2 * Real.pi * (h : ℝ) * x) : ℂ) =
      ∑ h ∈ Finset.Icc 1 J, 2 * (vaalerWeight ((h : ℝ) / ((J : ℝ) + 1)) : ℂ) *
        (Real.cos (2 * Real.pi * (h : ℝ) * x) : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hL2 : (2 * (Real.pi : ℂ) / ((J : ℂ) + 1)) * ∑ h ∈ Finset.Icc 1 J,
      (h : ℂ) * (1 - (h : ℂ) / ((J : ℂ) + 1)) * (Real.sin (2 * Real.pi * (h : ℝ) * x) : ℂ) =
      ∑ h ∈ Finset.Icc 1 J,
        (2 * (Real.pi : ℂ) / ((J : ℂ) + 1) * (h : ℂ) * (1 - (h : ℂ) / ((J : ℂ) + 1))) *
          (Real.sin (2 * Real.pi * (h : ℝ) * x) : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL1, hL2]; ring

private lemma vaalerUpperDeriv_eq_mul_prod {J : ℕ} (hJ : 1 ≤ J) :
    ∃ ξ : Fin J → ℝ, ∃ c₀ : ℝ,
      (∀ k : Fin J, (((k : ℕ) + 1 : ℝ) / ((J : ℝ) + 1) < ξ k ∧
          ξ k < ((k : ℕ) + 2 : ℝ) / ((J : ℝ) + 1))) ∧
      c₀ < 0 ∧
      ∀ x : ℝ, vaalerUpperDeriv J x = c₀ * ∏ k : Fin J,
        Real.sin (Real.pi * (x - ((k : ℕ) + 1 : ℝ) / ((J : ℝ) + 1))) *
          Real.sin (Real.pi * (x - ξ k)) := by
  set N : ℝ := (J : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hdiv_le {a b : ℕ} (h : a ≤ b) : (a : ℝ) / N ≤ (b : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) hN_pos.le
  have hdiv_le_one {a : ℕ} (h : a ≤ J + 1) : (a : ℝ) / N ≤ 1 :=
    (div_le_one hN_pos).mpr (by simp only [N]; exact_mod_cast h)
  have hξ_ex (k : Fin J) : ∃ ξk ∈ Set.Ioo (((k : ℕ) + 1 : ℝ) / N) (((k : ℕ) + 2 : ℝ) / N),
      vaalerUpperDeriv J ξk = 0 := by
    refine exists_hasDerivAt_eq_zero (div_lt_div_of_pos_right (by linarith) hN_pos)
      (continuous_vaalerUpper J).continuousOn ?_ (fun x _ ↦ hasDerivAt_vaalerUpper J x)
    have h1 := vaalerUpper_div_natCast_succ (J := J) (k := (k : ℕ) + 1) (Nat.succ_pos _) (by omega)
    have h2 := vaalerUpper_div_natCast_succ (J := J) (k := (k : ℕ) + 2) (by omega) (by omega)
    push_cast at h1 h2; simp only [N]; linarith
  choose ξ hξ_mem hξ_zero using hξ_ex
  let r : Fin J → ℝ := fun k ↦ ((k : ℕ) + 1 : ℝ) / N
  let c : ℕ → ℂ := fun h ↦ -(vaalerWeight ((h : ℝ) / N) : ℂ) +
    (Real.pi * (h : ℝ) / N * (1 - (h : ℝ) / N) : ℝ) * Complex.I
  let P : Polynomial ℂ := -Polynomial.X ^ J + ∑ h ∈ Finset.Icc 1 J,
    (Polynomial.C (c h) * Polynomial.X ^ (J + h) +
      Polynomial.C (star (c h)) * Polynomial.X ^ (J - h))
  have hP_eval (x : ℝ) : (stdExp x) ^ J * (vaalerUpperDeriv J x : ℂ) = P.eval (stdExp x) :=
    stdExp_pow_mul_vaalerUpperDeriv J x
  have hP_deg : P.natDegree = 2 * J := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_) ?_
    · simp only [P, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_X_pow,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        show ¬ d = J by omega, ↓reduceIte, neg_zero, zero_add]
      refine Finset.sum_eq_zero fun h hh ↦ ?_; rw [Finset.mem_Icc] at hh
      simp [show d ≠ J + h by omega, show d ≠ J - h by omega]
    · simp only [P, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_X_pow,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        show ¬ 2 * J = J by omega, ↓reduceIte, neg_zero, zero_add]
      rw [Finset.sum_eq_single_of_mem J (Finset.mem_Icc.mpr ⟨hJ, le_rfl⟩) fun h hh _ ↦ by
        rw [Finset.mem_Icc] at hh
        simp [show 2 * J ≠ J + h by omega, show 2 * J ≠ J - h by omega]]
      simp only [two_mul, ↓reduceIte, show J + J ≠ J - J by omega, add_zero]
      intro h0; have him := congr_arg Complex.im h0
      simp only [c, Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, neg_zero,
        Complex.zero_im] at him
      have : 0 < Real.pi * (J : ℝ) / N * (1 - (J : ℝ) / N) :=
        mul_pos (by positivity) (sub_pos.mpr ((div_lt_one hN_pos).mpr (by simp only [N]; linarith)))
      linarith
  let pts : Fin J ⊕ Fin J → ℝ := Sum.elim r ξ
  have hξ_lt_r {a b : Fin J} (hab : (a : ℕ) < b) : ξ a < r b :=
    (hξ_mem a).2.trans_le (by simpa [r] using hdiv_le (by omega : (a : ℕ) + 2 ≤ (b : ℕ) + 1))
  have hpts_Ico (i : Fin J ⊕ Fin J) : pts i ∈ Set.Ico 0 1 := by
    rcases i with k | k <;> simp only [pts, Sum.elim_inl, Sum.elim_inr]
    · exact ⟨by dsimp [r]; positivity,
        (div_lt_one hN_pos).mpr (by simp only [N]; exact_mod_cast Nat.succ_lt_succ k.isLt)⟩
    · exact ⟨le_trans (by positivity) (hξ_mem k).1.le, (hξ_mem k).2.trans_le
        (by simpa using hdiv_le_one (by omega : (k : ℕ) + 2 ≤ J + 1))⟩
  have hpts_inj : Function.Injective pts := fun a b hab ↦ by
    have hr_inj : Function.Injective r := fun i j hij ↦ Fin.ext <| by
      have := congrArg (· * N) hij
      have hij' : ((i : ℕ) : ℝ) + 1 = j + 1 := by simpa [r, div_mul_cancel₀ _ hN_pos.ne'] using this
      exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = j)
    have hr_ne (i j : Fin J) : r i ≠ ξ j := fun heq ↦ by
      rcases le_or_gt (i : ℕ) (j : ℕ) with hle | hgt
      · have hle' : r i ≤ r j := by simpa [r] using hdiv_le (by omega : (i : ℕ) + 1 ≤ (j : ℕ) + 1)
        linarith [(hξ_mem j).1]
      · linarith [hξ_lt_r hgt]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [pts, Sum.elim_inl, Sum.elim_inr] at hab
    · exact congrArg Sum.inl (hr_inj hab)
    · exact False.elim (hr_ne a b hab)
    · exact False.elim (hr_ne b a hab.symm)
    · rcases lt_trichotomy (a : ℕ) (b : ℕ) with hlt | heq | hgt
      · linarith [hξ_lt_r hlt, (hξ_mem b).1]
      · exact congrArg Sum.inr (Fin.ext heq)
      · linarith [hξ_lt_r hgt, (hξ_mem a).1]
  have hroot_inj : Function.Injective (fun i ↦ stdExp (pts i)) := fun a b h ↦
    hpts_inj (stdExp_injOn_Ico (hpts_Ico a) (hpts_Ico b) h)
  let S : Finset ℂ := Finset.univ.image (fun i ↦ stdExp (pts i))
  have hS_root : ∀ w ∈ S, P.IsRoot w := fun w hw ↦ by
    rw [Finset.mem_image] at hw; rcases hw with ⟨i, _, rfl⟩; rw [Polynomial.IsRoot, ← hP_eval]
    rcases i with k | k
    · have hk0 := vaalerUpperDeriv_div_natCast_succ (J := J) (k := (k : ℕ) + 1)
        (Nat.succ_pos _) k.isLt
      simp only [pts, Sum.elim_inl, r, N]; push_cast at hk0 ⊢; rw [hk0]; simp
    · simp only [pts, Sum.elim_inr, hξ_zero k, Complex.ofReal_zero, mul_zero]
  have hP_fact : P = Polynomial.C P.leadingCoeff * ∏ w ∈ S, (Polynomial.X - Polynomial.C w) :=
    Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_of_monic S _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
      (Finset.prod_dvd_of_coprime
        (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab)
        fun w hw ↦ Polynomial.dvd_iff_isRoot.mpr (hS_root w hw))
      (by rw [hP_deg, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
          simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, S,
            Finset.card_image_of_injective _ hroot_inj, Finset.card_univ, Fintype.card_sum,
            Fintype.card_fin, two_mul, le_rfl])
  have hprod_S (x : ℝ) : ∏ w ∈ S, (stdExp x - w) =
      (((-4 : ℂ) ^ J * ∏ k : Fin J, (Complex.exp (Real.pi * Complex.I * r k) *
        Complex.exp (Real.pi * Complex.I * ξ k))) * (stdExp x) ^ J) *
      ((∏ k : Fin J, Real.sin (Real.pi * (x - r k)) * Real.sin (Real.pi * (x - ξ k)) : ℝ) : ℂ) := by
    rw [Finset.prod_image fun a _ b _ hab ↦ hroot_inj hab, Fintype.prod_sum_type,
      ← Finset.prod_mul_distrib]
    simp_rw [pts, Sum.elim_inl, Sum.elim_inr, stdExp_sub_pair_eq]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, Finset.card_fin, Complex.ofReal_prod]
  let p0 : ℝ := ∏ k : Fin J, Real.sin (Real.pi * (0 - r k)) * Real.sin (Real.pi * (0 - ξ k))
  have hp0_pos : 0 < p0 := Finset.prod_pos fun k _ ↦ by
    have hnsin {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : Real.sin (Real.pi * (0 - u)) < 0 := by
      rw [zero_sub, mul_neg, Real.sin_neg, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu0)
        (mul_lt_of_lt_one_right Real.pi_pos hu1)
    have hr0 : 0 < r k := by dsimp [r]; positivity
    have hr1 : r k < 1 := (div_lt_one hN_pos).mpr
      (by simp only [N]; exact_mod_cast Nat.succ_lt_succ k.isLt)
    exact mul_pos_of_neg_of_neg (hnsin hr0 hr1) (hnsin (hr0.trans (hξ_mem k).1)
      ((hξ_mem k).2.trans_le (by simpa using hdiv_le_one (by omega : (k : ℕ) + 2 ≤ J + 1))))
  have hg0_neg : vaalerUpperDeriv J 0 < 0 := by
    have hsum_nn : 0 ≤ ∑ h ∈ Finset.Icc 1 J, vaalerWeight ((h : ℝ) / N) * Real.cos 0 :=
      Finset.sum_nonneg fun h hh ↦ by
        rw [Finset.mem_Icc] at hh
        simpa using vaalerWeight_nonneg (by
          rw [abs_of_pos (div_pos (by exact_mod_cast hh.1) hN_pos)]
          exact hdiv_le_one (by omega : h ≤ J + 1))
    dsimp [vaalerUpperDeriv]; simp only [mul_zero, Real.sin_zero, Finset.sum_const_zero]
    linarith [hsum_nn]
  let Cstar : ℂ := P.leadingCoeff * ((-4 : ℂ) ^ J * ∏ k : Fin J,
    (Complex.exp (Real.pi * Complex.I * r k) * Complex.exp (Real.pi * Complex.I * ξ k)))
  have hfact (x : ℝ) : (vaalerUpperDeriv J x : ℂ) = Cstar *
      ((∏ k : Fin J, Real.sin (Real.pi * (x - r k)) * Real.sin (Real.pi * (x - ξ k)) : ℝ) : ℂ) := by
    have he := hP_eval x
    rw [hP_fact, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at he
    have hpe : ∏ w ∈ S, (Polynomial.X - Polynomial.C w).eval (stdExp x) =
        ∏ w ∈ S, (stdExp x - w) := Finset.prod_congr rfl fun _ _ ↦ by simp
    rw [hpe, hprod_S x] at he
    exact mul_left_cancel₀ (pow_ne_zero J (stdExp_ne_zero x)) (by linear_combination he)
  have hCstar_eq : Cstar = ((vaalerUpperDeriv J 0 / p0 : ℝ) : ℂ) := by
    have h0 := hfact 0; change (vaalerUpperDeriv J 0 : ℂ) = Cstar * (p0 : ℂ) at h0
    rw [Complex.ofReal_div]; exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hp0_pos.ne') h0.symm
  refine ⟨ξ, vaalerUpperDeriv J 0 / p0, hξ_mem, div_neg_of_neg_of_pos hg0_neg hp0_pos, fun x ↦ ?_⟩
  rw [← Complex.ofReal_inj]; simpa [hCstar_eq, r, N] using hfact x

private lemma vaalerUpper_nonneg_of_mem_Icc (J : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ vaalerUpper J x := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · rw [vaalerUpper, vaalerSawtooth_zero_left, vaalerError_zero_left]; linarith [hx.2]
  obtain ⟨ξ, c₀, hξ, hc₀, hderiv_eq⟩ := vaalerUpperDeriv_eq_mul_prod hJ
  set N : ℝ := (J : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hdiv_le {a b : ℕ} (h : a ≤ b) : (a : ℝ) / N ≤ (b : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) hN_pos.le
  have hdiv_le_one {a : ℕ} (h : a ≤ J + 1) : (a : ℝ) / N ≤ 1 :=
    (div_le_one hN_pos).mpr (by simp only [N]; exact_mod_cast h)
  let r : Fin J → ℝ := fun k ↦ ((k : ℕ) + 1 : ℝ) / N
  have hr_b (j : Fin J) : 0 < r j ∧ r j < 1 := ⟨by dsimp [r]; positivity,
    (div_lt_one hN_pos).mpr (by simp only [N]; exact_mod_cast Nat.succ_lt_succ j.isLt)⟩
  have hξ_b (j : Fin J) : 0 < ξ j ∧ ξ j < 1 := ⟨(hr_b j).1.trans (hξ j).1,
    (hξ j).2.trans_le (by simpa using hdiv_le_one (by omega : (j : ℕ) + 2 ≤ J + 1))⟩
  have hsin_pos {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
      0 < Real.sin (Real.pi * (v - u)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr huv))
      (mul_lt_of_lt_one_right Real.pi_pos (by linarith))
  have hsin_neg {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
      Real.sin (Real.pi * (u - v)) < 0 := by
    rw [show Real.pi * (u - v) = -(Real.pi * (v - u)) by ring, Real.sin_neg, neg_lt_zero]
    exact hsin_pos hu huv hv
  have hpair_nn {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (j : Fin J) (hsep : ξ j < t ∨ t < r j) :
      0 ≤ Real.sin (Real.pi * (t - r j)) * Real.sin (Real.pi * (t - ξ j)) := by
    rcases hsep with hgt | hlt_r
    · exact mul_nonneg (hsin_pos (hr_b j).1 ((hξ j).1.trans hgt) ht1).le
        (hsin_pos (hξ_b j).1 hgt ht1).le
    · exact mul_nonneg_of_nonpos_of_nonpos (hsin_neg ht0 hlt_r (hr_b j).2).le
        (hsin_neg ht0 (hlt_r.trans (hξ j).1) (hξ_b j).2).le
  have hanti {a b : ℝ} (hab : a ≤ b) (hb0 : vaalerUpper J b = 0)
      (hd : ∀ t ∈ Set.Ioo a b, 0 < t ∧ t < 1 ∧ ∀ j : Fin J, ξ j < t ∨ t < r j)
      (hx_mem : x ∈ Set.Icc a b) : 0 ≤ vaalerUpper J x := by
    have ha := antitoneOn_of_deriv_nonpos (convex_Icc a b) (continuous_vaalerUpper J).continuousOn
      (fun t _ ↦ (hasDerivAt_vaalerUpper J t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht; obtain ⟨ht0, ht1, hsep⟩ := hd t ht
        rw [(hasDerivAt_vaalerUpper J t).deriv, hderiv_eq t]
        exact mul_nonpos_of_nonpos_of_nonneg hc₀.le
          (Finset.prod_nonneg fun j _ ↦ hpair_nn ht0 ht1 j (hsep j))
    linarith [ha hx_mem ⟨hab, le_rfl⟩ hx_mem.2]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · have h1 := vaalerUpper_div_natCast_succ (J := J) (k := J + 1) (Nat.succ_pos J) le_rfl
    rw [show ((J + 1 : ℕ) : ℝ) / ((J : ℝ) + 1) = 1 by push_cast; exact div_self hN_pos.ne'] at h1
    linarith
  rcases le_or_gt x (1 / N) with hx_low | hx_high
  · refine hanti (by positivity)
      (by simpa [N] using vaalerUpper_div_natCast_succ (J := J) (k := 1) le_rfl (Nat.succ_pos J))
      (fun t ht ↦ ⟨ht.1, ht.2.trans_le ((div_le_one hN_pos).mpr (by simp only [N]; linarith)),
        fun j ↦ Or.inr (ht.2.trans_le (by simpa [r] using hdiv_le (by omega : 1 ≤ (j : ℕ) + 1)))⟩)
      ⟨hx.1, hx_low⟩
  · have hNx_gt : 1 < N * x := (div_lt_iff₀' hN_pos).mp hx_high |>.trans_eq (by ring)
    have hNx_lt : N * x < ((J + 1 : ℕ) : ℝ) := by simpa [N] using mul_lt_of_lt_one_right hN_pos hx1
    have hk_ge : 1 ≤ ⌊N * x⌋ := Int.le_floor.mpr (by exact_mod_cast hNx_gt.le)
    have hk_le : ⌊N * x⌋ ≤ J := by have := Int.floor_lt.mpr hNx_lt; omega
    let k : Fin J := ⟨⌊N * x⌋.toNat - 1, by omega⟩
    have hk_cast : ((k : ℕ) + 1 : ℝ) = (⌊N * x⌋ : ℝ) := by
      have : ((⌊N * x⌋.toNat - 1 : ℕ) + 1 : ℤ) = ⌊N * x⌋ := by omega
      exact_mod_cast this
    have hx_rk : r k ≤ x := by
      dsimp [r]; rw [div_le_iff₀' hN_pos, hk_cast]; exact Int.floor_le (N * x)
    have hx_rk1 : x < ((k : ℕ) + 2 : ℝ) / N := by
      rw [lt_div_iff₀' hN_pos, show ((k : ℕ) + 2 : ℝ) = (⌊N * x⌋ : ℝ) + 1 by linarith [hk_cast]]
      exact Int.lt_floor_add_one (N * x)
    rcases le_or_gt x (ξ k) with hxk | hkx
    · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (r k) (ξ k))
        (continuous_vaalerUpper J).continuousOn
        (fun t _ ↦ (hasDerivAt_vaalerUpper J t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hasDerivAt_vaalerUpper J t).deriv, hderiv_eq t]
          have ht0 : 0 < t := (hr_b k).1.trans ht.1
          have ht1 : t < 1 := ht.2.trans (hξ_b k).2
          have hneg_k := mul_nonpos_of_nonneg_of_nonpos
            (hsin_pos (hr_b k).1 ht.1 ht1).le (hsin_neg ht0 ht.2 (hξ_b k).2).le
          have hpos_j (j : Fin J) (hj : j ≠ k) :
              0 ≤ Real.sin (Real.pi * (t - r j)) * Real.sin (Real.pi * (t - ξ j)) := by
            refine hpair_nn ht0 ht1 j ?_
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
            · exact Or.inl (((hξ j).2.trans_le (by
                simpa [r] using hdiv_le (by omega : (j : ℕ) + 2 ≤ (k : ℕ) + 1))).trans ht.1)
            · exact Or.inr (ht.2.trans ((hξ k).2.trans_le (by
                simpa [r] using hdiv_le (by omega : (k : ℕ) + 2 ≤ (j : ℕ) + 1))))
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          exact mul_nonneg_of_nonpos_of_nonpos hc₀.le (mul_nonpos_of_nonpos_of_nonneg hneg_k
            (Finset.prod_nonneg fun j hj ↦ hpos_j j (Finset.ne_of_mem_erase hj)))
      have hrk0 : vaalerUpper J (r k) = 0 := by
        simpa [r, N] using vaalerUpper_div_natCast_succ (J := J) (k := (k : ℕ) + 1)
          (Nat.succ_pos _) (by omega)
      linarith [hmono ⟨le_rfl, (hξ k).1.le⟩ ⟨hx_rk, hxk⟩ hx_rk]
    · have hk2_0 : vaalerUpper J (((k : ℕ) + 2 : ℝ) / N) = 0 := by
        simpa [N] using vaalerUpper_div_natCast_succ (J := J) (k := (k : ℕ) + 2)
          (by omega) (by omega)
      refine hanti (hξ k).2.le hk2_0
        (fun t ht ↦ ⟨(hξ_b k).1.trans ht.1,
          ht.2.trans_le (by simpa using hdiv_le_one (by omega : (k : ℕ) + 2 ≤ J + 1)), fun j ↦ by
            rcases lt_trichotomy (j : ℕ) (k : ℕ) with hlt | heq | hgt
            · exact Or.inl (((hξ j).2.trans_le (by
                simpa using hdiv_le (by omega : (j : ℕ) + 2 ≤ (k : ℕ) + 1))).trans
                ((hξ k).1.trans ht.1))
            · obtain rfl : j = k := Fin.ext heq; exact Or.inl ht.1
            · exact Or.inr (ht.2.trans_le (by
                simpa [r] using hdiv_le (by omega : (k : ℕ) + 2 ≤ (j : ℕ) + 1)))⟩)
        ⟨hkx.le, hx_rk1.le⟩

/-- **Vaaler's sawtooth approximation lemma**: $|\psi^*_J(x) - \tilde{B}_1(x)| \le \sigma_J(x)$
for every $J \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem abs_vaalerSawtooth_sub_periodicBernoulli_le (J : ℕ) (x : ℝ) :
    |vaalerSawtooth J x - Asymptotics.periodicBernoulli 1 x| ≤ vaalerError J x := by
  let f : ℝ := Int.fract x
  rw [show x = f + (⌊x⌋ : ℤ) by simp [f, Int.fract_add_floor], vaalerSawtooth_add_intCast,
    vaalerError_add_intCast, Asymptotics.periodicBernoulli_add_intCast]
  rcases eq_or_lt_of_le (Int.fract_nonneg x) with hf0 | hf_pos
  · rw [show f = 0 from hf0.symm, vaalerSawtooth_zero_right, vaalerError_zero_right,
      Asymptotics.periodicBernoulli_one_eq, Int.fract_zero]; norm_num
  · have hf_lt : f < 1 := Int.fract_lt_one x
    rw [Asymptotics.periodicBernoulli_one_eq, Int.fract_eq_self.mpr ⟨hf_pos.le, hf_lt⟩, abs_le]
    have hu := vaalerUpper_nonneg_of_mem_Icc J ⟨hf_pos.le, hf_lt.le⟩
    have hl := vaalerUpper_nonneg_of_mem_Icc J ⟨(sub_pos.mpr hf_lt).le, (sub_lt_self 1 hf_pos).le⟩
    dsimp [vaalerUpper] at hu hl
    rw [show 1 - f = -f + ((1 : ℤ) : ℝ) by push_cast; ring, vaalerSawtooth_add_intCast,
      vaalerSawtooth_neg, vaalerError_add_intCast, vaalerError_neg] at hl
    constructor <;> linarith

/-! ### 4. Unconditional 1D Indicator Sandwich for `Real.distInt y ≤ δ` -/

/-- Vaaler difference polynomial $\psi^*_J(\delta - y) - \psi^*_J(-\delta - y)$. -/
noncomputable def vaalerSawtoothDiff (J : ℕ) (δ y : ℝ) : ℝ :=
  vaalerSawtooth J (δ - y) - vaalerSawtooth J (-δ - y)

theorem vaalerSawtoothDiff_def (J : ℕ) (δ y : ℝ) :
    vaalerSawtoothDiff J δ y = vaalerSawtooth J (δ - y) - vaalerSawtooth J (-δ - y) := by rfl

@[simp, grind =] theorem vaalerSawtoothDiff_zero_left (δ y : ℝ) :
    vaalerSawtoothDiff 0 δ y = 0 := by simp [vaalerSawtoothDiff]

@[simp, grind =] theorem vaalerSawtoothDiff_zero_mid (J : ℕ) (y : ℝ) :
    vaalerSawtoothDiff J 0 y = 0 := by simp [vaalerSawtoothDiff]

@[simp, grind =] theorem vaalerSawtoothDiff_neg_right (J : ℕ) (δ y : ℝ) :
    vaalerSawtoothDiff J δ (-y) = vaalerSawtoothDiff J δ y := by
  simp only [vaalerSawtoothDiff_def, sub_neg_eq_add,
    show δ + y = -(-δ - y) by ring, show -δ + y = -(δ - y) by ring, vaalerSawtooth_neg]; ring

@[simp, grind =] theorem vaalerSawtoothDiff_add_intCast_right (J : ℕ) (δ y : ℝ) (m : ℤ) :
    vaalerSawtoothDiff J δ (y + m) = vaalerSawtoothDiff J δ y := by
  simp only [vaalerSawtoothDiff_def, show δ - (y + m) = (δ - y) - m by ring,
    show -δ - (y + m) = (-δ - y) - m by ring, vaalerSawtooth_sub_intCast]

@[fun_prop] theorem continuous_vaalerSawtoothDiff (J : ℕ) (δ : ℝ) :
    Continuous (vaalerSawtoothDiff J δ) := by
  change Continuous (fun y ↦ vaalerSawtoothDiff J δ y); simp_rw [vaalerSawtoothDiff_def]; fun_prop

/-- Vaaler Fejér error sum $\sigma_J(\delta - y) + \sigma_J(-\delta - y)$. -/
noncomputable def vaalerErrorSum (J : ℕ) (δ y : ℝ) : ℝ :=
  vaalerError J (δ - y) + vaalerError J (-δ - y)

theorem vaalerErrorSum_def (J : ℕ) (δ y : ℝ) :
    vaalerErrorSum J δ y = vaalerError J (δ - y) + vaalerError J (-δ - y) := by rfl

@[simp, grind =] theorem vaalerErrorSum_zero_left (δ y : ℝ) : vaalerErrorSum 0 δ y = 1 := by
  simp [vaalerErrorSum]; norm_num

@[simp, grind =] theorem vaalerErrorSum_neg_right (J : ℕ) (δ y : ℝ) :
    vaalerErrorSum J δ (-y) = vaalerErrorSum J δ y := by
  simp only [vaalerErrorSum_def, sub_neg_eq_add,
    show δ + y = -(-δ - y) by ring, show -δ + y = -(δ - y) by ring, vaalerError_neg]; ring

@[simp, grind =] theorem vaalerErrorSum_add_intCast_right (J : ℕ) (δ y : ℝ) (m : ℤ) :
    vaalerErrorSum J δ (y + m) = vaalerErrorSum J δ y := by
  simp only [vaalerErrorSum_def, show δ - (y + m) = (δ - y) - m by ring,
    show -δ - (y + m) = (-δ - y) - m by ring, vaalerError_sub_intCast]

/-- Nonnegativity of `CircleMethod.vaalerErrorSum`. -/
theorem vaalerErrorSum_nonneg (J : ℕ) (δ y : ℝ) : 0 ≤ vaalerErrorSum J δ y :=
  add_nonneg (vaalerError_nonneg J (δ - y)) (vaalerError_nonneg J (-δ - y))

@[fun_prop] theorem continuous_vaalerErrorSum (J : ℕ) (δ : ℝ) :
    Continuous (vaalerErrorSum J δ) := by
  change Continuous (fun y ↦ vaalerErrorSum J δ y); simp_rw [vaalerErrorSum_def]; fun_prop

/-- The $h$-th complex Fourier coefficient of `CircleMethod.vaalerSawtoothDiff J δ`. -/
noncomputable def vaalerDiffCoeff (J : ℕ) (δ : ℝ) (h : ℤ) : ℂ :=
  vaalerCoeff J h * (stdExp ((h : ℝ) * δ) - stdExp (-((h : ℝ) * δ)))

theorem vaalerDiffCoeff_def (J : ℕ) (δ : ℝ) (h : ℤ) : vaalerDiffCoeff J δ h =
    vaalerCoeff J h * (stdExp ((h : ℝ) * δ) - stdExp (-((h : ℝ) * δ))) := by rfl

@[simp, grind =] theorem vaalerDiffCoeff_zero_right (J : ℕ) (δ : ℝ) :
    vaalerDiffCoeff J δ 0 = 0 := by simp [vaalerDiffCoeff]

theorem vaalerDiffCoeff_neg (J : ℕ) (δ : ℝ) (h : ℤ) :
    vaalerDiffCoeff J δ (-h) = vaalerDiffCoeff J δ h := by
  simp only [vaalerDiffCoeff_def, vaalerCoeff_neg, Int.cast_neg, neg_mul, neg_neg]; ring

private lemma sum_neg_reidx_Icc (s : Finset ℤ) (hs : ∀ h ∈ s, -h ∈ s) (f : ℤ → ℂ)
    (hf : ∀ h, f (-h) = f h) (y : ℝ) :
    ∑ h ∈ s, f h * stdExp ((h : ℝ) * y) = ∑ h ∈ s, f h * stdExp (-((h : ℝ) * y)) :=
  Finset.sum_nbij (fun h ↦ -h) (fun h hh ↦ hs h hh) (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun h hh ↦ ⟨-h, hs h hh, neg_neg h⟩) (fun h _ ↦ by rw [hf, Int.cast_neg, neg_mul, neg_neg])

/-- Fourier expansion of `CircleMethod.vaalerSawtoothDiff J δ y`. -/
theorem vaalerSawtoothDiff_eq_sum_stdExp (J : ℕ) (δ y : ℝ) :
    (vaalerSawtoothDiff J δ y : ℂ) =
      ∑ h ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, vaalerDiffCoeff J δ h * stdExp ((h : ℝ) * y) := by
  rw [sum_neg_reidx_Icc _ (fun h hh ↦ by
      simp only [Finset.mem_erase, Finset.mem_Icc] at hh ⊢; omega) _ (vaalerDiffCoeff_neg J δ) y,
    vaalerSawtoothDiff_def, Complex.ofReal_sub, vaalerSawtooth_eq_sum_stdExp,
    vaalerSawtooth_eq_sum_stdExp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [vaalerDiffCoeff_def, show (h : ℝ) * (δ - y) = (h : ℝ) * δ + -((h : ℝ) * y) by ring,
    show (h : ℝ) * (-δ - y) = -((h : ℝ) * δ) + -((h : ℝ) * y) by ring, stdExp_add, stdExp_add]
  ring

/-- Sharp Fourier coefficient bound `‖vaalerDiffCoeff J δ h‖ ≤ min (2δ) (1 / (π |h|))`. -/
theorem norm_vaalerDiffCoeff_le (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {h : ℤ} (hh : h ≠ 0) :
    ‖vaalerDiffCoeff J δ h‖ ≤ min (2 * δ) (1 / (Real.pi * |(h : ℝ)|)) := by
  rw [vaalerDiffCoeff_def, norm_mul, le_min_iff]
  have hW := norm_vaalerCoeff_le J hh
  have h1 : ‖stdExp ((h : ℝ) * δ) - stdExp (-((h : ℝ) * δ))‖ ≤ 4 * Real.pi * |(h : ℝ)| * δ := by
    have hlip := norm_stdExp_sub_stdExp_le ((h : ℝ) * δ) (-((h : ℝ) * δ))
    rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos, abs_mul, abs_of_nonneg hδ] at hlip
    linarith
  have h2 : ‖stdExp ((h : ℝ) * δ) - stdExp (-((h : ℝ) * δ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by simp [norm_stdExp]; norm_num)
  have habs : 0 < |(h : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hh)
  exact ⟨(mul_le_mul hW h1 (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp [Real.pi_ne_zero, habs.ne']; ring),
    (mul_le_mul hW h2 (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp [Real.pi_ne_zero, habs.ne'])⟩

/-- Coarse Fourier coefficient bound `‖vaalerDiffCoeff J δ h‖ ≤ min (2δ) (1 / |h|)`. -/
theorem norm_vaalerDiffCoeff_le_min_inv (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {h : ℤ} (hh : h ≠ 0) :
    ‖vaalerDiffCoeff J δ h‖ ≤ min (2 * δ) (1 / |(h : ℝ)|) :=
  (norm_vaalerDiffCoeff_le J hδ hh).trans (min_le_min_left (2 * δ)
    (one_div_le_one_div_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hh))
      (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi]))))

/-- The $h$-th complex Fourier coefficient of `CircleMethod.vaalerErrorSum J δ`. -/
noncomputable def vaalerErrorSumCoeff (J : ℕ) (δ : ℝ) (h : ℤ) : ℂ :=
  vaalerErrorCoeff J h * (stdExp ((h : ℝ) * δ) + stdExp (-((h : ℝ) * δ)))

theorem vaalerErrorSumCoeff_def (J : ℕ) (δ : ℝ) (h : ℤ) : vaalerErrorSumCoeff J δ h =
    vaalerErrorCoeff J h * (stdExp ((h : ℝ) * δ) + stdExp (-((h : ℝ) * δ))) := by rfl

@[simp, grind =] theorem vaalerErrorSumCoeff_zero_right (J : ℕ) (δ : ℝ) :
    vaalerErrorSumCoeff J δ 0 = 1 / ((J : ℂ) + 1) := by
  simp only [vaalerErrorSumCoeff_def, vaalerErrorCoeff_zero, Int.cast_zero, zero_mul, neg_zero,
    stdExp_zero]
  have hJ1 : (J : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero J)
  field_simp [hJ1]; ring

theorem vaalerErrorSumCoeff_neg (J : ℕ) (δ : ℝ) (h : ℤ) :
    vaalerErrorSumCoeff J δ (-h) = vaalerErrorSumCoeff J δ h := by
  simp only [vaalerErrorSumCoeff_def, vaalerErrorCoeff_neg, Int.cast_neg, neg_mul, neg_neg,
    add_comm]

/-- Fourier expansion of `CircleMethod.vaalerErrorSum J δ y`. -/
theorem vaalerErrorSum_eq_sum_stdExp (J : ℕ) (δ y : ℝ) :
    (vaalerErrorSum J δ y : ℂ) =
      ∑ h ∈ Finset.Icc (-(J : ℤ)) J, vaalerErrorSumCoeff J δ h * stdExp ((h : ℝ) * y) := by
  rw [sum_neg_reidx_Icc _ (fun h hh ↦ by simp only [Finset.mem_Icc] at hh ⊢; omega) _
      (vaalerErrorSumCoeff_neg J δ) y,
    vaalerErrorSum_def, Complex.ofReal_add, vaalerError_eq_sum_stdExp,
    vaalerError_eq_sum_stdExp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [vaalerErrorSumCoeff_def, show (h : ℝ) * (δ - y) = (h : ℝ) * δ + -((h : ℝ) * y) by ring,
    show (h : ℝ) * (-δ - y) = -((h : ℝ) * δ) + -((h : ℝ) * y) by ring, stdExp_add, stdExp_add]
  ring

/-- Separated zero-frequency Fourier expansion of `CircleMethod.vaalerErrorSum J δ y`. -/
theorem vaalerErrorSum_eq_inv_add_sum_stdExp (J : ℕ) (δ y : ℝ) :
    (vaalerErrorSum J δ y : ℂ) = 1 / ((J : ℂ) + 1) +
      ∑ h ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
        vaalerErrorSumCoeff J δ h * stdExp ((h : ℝ) * y) := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(J : ℤ)) J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [vaalerErrorSum_eq_sum_stdExp, ← Finset.add_sum_erase (Finset.Icc (-(J : ℤ)) J) _ h0_mem]
  simp

/-- Uniform Fourier coefficient bound `‖vaalerErrorSumCoeff J δ h‖ ≤ 1 / (J + 1)`. -/
theorem norm_vaalerErrorSumCoeff_le (J : ℕ) (δ : ℝ) (h : ℤ) :
    ‖vaalerErrorSumCoeff J δ h‖ ≤ 1 / ((J : ℝ) + 1) := by
  rw [vaalerErrorSumCoeff_def, norm_mul]
  have h2 : ‖stdExp ((h : ℝ) * δ) + stdExp (-((h : ℝ) * δ))‖ ≤ 2 :=
    (norm_add_le _ _).trans_eq (by simp [norm_stdExp]; norm_num)
  have hJ1 : (J : ℝ) + 1 ≠ 0 := by positivity
  exact (mul_le_mul (norm_vaalerErrorCoeff_le J h) h2 (norm_nonneg _) (by positivity)).trans_eq
    (by field_simp [hJ1])

private lemma eval_distInt_eq_of_even_periodic {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hper : ∀ x (m : ℤ), f (x + m) = f x) (y : ℝ) : f (Real.distInt y) = f y := by
  rw [Real.distInt_def]
  rcases le_or_gt 0 (y - round y) with h | h
  · rw [abs_of_nonneg h, show y - (round y : ℝ) = y + ((-round y : ℤ) : ℝ) by push_cast; ring, hper]
  · rw [abs_of_neg h, heven, show y - (round y : ℝ) = y + ((-round y : ℤ) : ℝ) by push_cast; ring,
      hper]

/-- **Unconditional 1D indicator sandwich for `Real.distInt y ≤ δ`**: for every $J \in \mathbb{N}$,
every $0 \le \delta \le 1/2$, and every $y \in \mathbb{R}$ (including $\|y\| = \delta$),
$|\mathbf{1}_{\|y\| \le \delta} - (2\delta - (\psi^*_J(\delta - y) - \psi^*_J(-\delta - y)))| \le
\sigma_J(\delta - y) + \sigma_J(-\delta - y)$. -/
theorem abs_indicator_distInt_sub_vaaler_le (J : ℕ) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2)
    (y : ℝ) :
    |(if Real.distInt y ≤ δ then (1 : ℝ) else 0) - (2 * δ - vaalerSawtoothDiff J δ y)| ≤
      vaalerErrorSum J δ y := by
  let u : ℝ := Real.distInt y
  have hu0 : 0 ≤ u := Real.distInt_nonneg y
  have hu_half : u ≤ 1 / 2 := Real.distInt_le_half y
  rw [← eval_distInt_eq_of_even_periodic (vaalerSawtoothDiff_neg_right J δ)
      (vaalerSawtoothDiff_add_intCast_right J δ) y,
    ← eval_distInt_eq_of_even_periodic (vaalerErrorSum_neg_right J δ)
      (vaalerErrorSum_add_intCast_right J δ) y]
  change |(if u ≤ δ then (1 : ℝ) else 0) - (2 * δ - vaalerSawtoothDiff J δ u)| ≤
    vaalerErrorSum J δ u
  rcases eq_or_lt_of_le hδ₀ with rfl | hδ_pos
  · rw [vaalerSawtoothDiff_zero_mid, mul_zero, sub_zero, sub_zero]
    by_cases hu0' : u = 0
    · simp only [hu0', le_rfl, ↓reduceIte, vaalerErrorSum_def, zero_sub, vaalerError_neg,
        vaalerError_zero_right]; norm_num
    · simp only [show ¬(u ≤ 0) from fun h ↦ hu0' (le_antisymm h hu0), ↓reduceIte, abs_zero]
      exact vaalerErrorSum_nonneg J 0 u
  rcases eq_or_lt_of_le hδ₁ with rfl | hδ_lt
  · simp only [hu_half, ↓reduceIte, vaalerSawtoothDiff_def,
      show (1 / 2 : ℝ) - u = (-(1 / 2 : ℝ) - u) + ((1 : ℤ) : ℝ) by push_cast; ring,
      vaalerSawtooth_add_intCast, sub_self, sub_zero]
    norm_num; exact vaalerErrorSum_nonneg J (1 / 2) u
  have hber_neg (z : ℝ) (hz0 : -1 ≤ z) (hz1 : z < 0) :
      Asymptotics.periodicBernoulli 1 z = z + 1 / 2 := by
    rw [Asymptotics.periodicBernoulli_one_eq, ← Int.fract_add_one,
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; ring
  have hber_pos (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
      Asymptotics.periodicBernoulli 1 z = z - 1 / 2 := by
    rw [Asymptotics.periodicBernoulli_one_eq, Int.fract_eq_self.mpr ⟨hz0, hz1⟩]
  have h2 := abs_vaalerSawtooth_sub_periodicBernoulli_le J (-δ - u)
  rw [hber_neg (-δ - u) (by linarith) (by linarith)] at h2
  rcases lt_trichotomy u δ with hu_lt | rfl | hu_gt
  · have h1 := abs_vaalerSawtooth_sub_periodicBernoulli_le J (δ - u)
    rw [hber_pos (δ - u) (by linarith) (by linarith)] at h1
    simp only [hu_lt.le, ↓reduceIte, show (1 : ℝ) - (2 * δ - vaalerSawtoothDiff J δ u) =
      (vaalerSawtooth J (δ - u) - (δ - u - 1 / 2)) -
        (vaalerSawtooth J (-δ - u) - (-δ - u + 1 / 2)) by rw [vaalerSawtoothDiff_def]; ring,
      vaalerErrorSum_def]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  · simp only [le_rfl, ↓reduceIte, show (1 : ℝ) - (2 * u - vaalerSawtoothDiff J u u) =
      1 / 2 - (vaalerSawtooth J (-u - u) - (-u - u + 1 / 2)) by
        rw [vaalerSawtoothDiff_def, sub_self, vaalerSawtooth_zero_right]; ring,
      vaalerErrorSum_def, sub_self, vaalerError_zero_right]
    exact (abs_sub _ _).trans (by rw [abs_of_pos (by positivity)]; linarith)
  · have h1 := abs_vaalerSawtooth_sub_periodicBernoulli_le J (δ - u)
    rw [hber_neg (δ - u) (by linarith) (by linarith)] at h1
    simp only [not_le.mpr hu_gt, ↓reduceIte, show (0 : ℝ) - (2 * δ - vaalerSawtoothDiff J δ u) =
      (vaalerSawtooth J (δ - u) - (δ - u + 1 / 2)) -
        (vaalerSawtooth J (-δ - u) - (-δ - u + 1 / 2)) by rw [vaalerSawtoothDiff_def]; ring,
      vaalerErrorSum_def]
    exact (abs_sub _ _).trans (add_le_add h1 h2)

end CircleMethod
