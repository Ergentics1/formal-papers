module

public import PaperLib.Probability.MarkovBranching.RegularVariationConvolution
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Karamata Uniform Convolution Asymptotics for Regularly Varying Functions

This module establishes Karamata-type asymptotic equivalents for convolutions
$\int_0^t r(t - u) q(u)\,\mathrm{d}u$, where $r$ is a Borel measurable regularly varying
intensity (without monotonicity assumptions) and $q$ is a non-increasing kernel. Parameterized
Laplace-type and tail-equivalent convolution asymptotics are developed in
`PaperLib.Probability.MarkovBranching.ParameterizedConvolutions`.

## Main declarations

- **Beta reflection identity**: `Asymptotics.beta_one_sub_eq_pi_div_sin`.
- **Convolution integrability and unparameterized asymptotics**:
  `Asymptotics.convolution_intervalIntegrable`,
  `Asymptotics.convolution_isEquivalent_of_ge_one_ge_one`,
  `Asymptotics.convolution_isEquivalent_of_ge_one_lt_one`,
  `Asymptotics.convolution_isEquivalent_of_lt_one_ge_one`,
  `Asymptotics.convolution_isEquivalent_of_lt_one_lt_one`,
  `Asymptotics.convolution_isEquivalent_of_add_eq_one` (and `_of_antitone` companions).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Beta Reflection Identity and Integrability Helpers -/

/-- Euler reflection identity for the Beta function: $\mathrm{B}(1 - \theta, \theta) =
\frac{\pi}{\sin(\pi \theta)}$ for $\theta \in (0, 1)$. -/
theorem beta_one_sub_eq_pi_div_sin {θ : ℝ} (_hθ0 : 0 < θ) (_hθ1 : θ < 1) :
    ProbabilityTheory.beta (1 - θ) θ = Real.pi / Real.sin (Real.pi * θ) := by
  unfold ProbabilityTheory.beta
  rw [ sub_add_cancel, Real.Gamma_one, div_one, mul_comm,
    Real.Gamma_mul_Gamma_one_sub]

/-- Interval integrability of the convolution integrand $u \mapsto r(t - u) q(u)$ on $[0, t]$
when $r$ is Borel measurable and locally integrable on $[0, \infty)$ and $q \ge 0$ is
non-increasing on $[0, \infty)$. -/
theorem convolution_intervalIntegrable {r q : ℝ → ℝ}
    (_hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u ↦ r (t - u) * q u) volume 0 t := by
  have hr_int : IntervalIntegrable r volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      ((hr_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
  have hr_sub' : IntervalIntegrable (fun u ↦ r (t - u)) volume 0 t := by
    simpa only [sub_self, sub_zero] using (hr_int.comp_sub_left t).symm
  have hr_sub : IntegrableOn (fun u ↦ r (t - u)) (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hr_sub'
  let q' : ℝ → ℝ := fun u ↦ if 0 ≤ u then if u ≤ t then q u else q t else q 0
  have hq'_anti : Antitone q' := fun x y hxy ↦ by
    dsimp only [q']
    by_cases hx0 : 0 ≤ x <;> by_cases hy0 : 0 ≤ y
    · simp only [hx0, hy0, ↓reduceIte]
      by_cases hxt : x ≤ t <;> by_cases hyt : y ≤ t <;> simp only [hxt, hyt, ↓reduceIte]
      · exact hq_anti hx0 hy0 hxy
      · exact hq_anti hx0 ht hxt
      · exact absurd (hyt.trans' hxy) hxt
      · exact le_rfl
    · exact absurd (hx0.trans hxy) hy0
    · simp only [hx0, hy0, ↓reduceIte]
      by_cases hyt : y ≤ t <;> simp only [hyt, ↓reduceIte]
      · exact hq_anti le_rfl hy0 hy0
      · exact hq_anti le_rfl ht ht
    · simp only [hx0, hy0, ↓reduceIte]; exact le_rfl
  have hq'_meas : Measurable q' := hq'_anti.measurable
  have hq'_bound : ∀ u, ‖q' u‖ ≤ q 0 := fun u ↦ by
    have hnn : 0 ≤ q' u := by
      dsimp only [q']; split_ifs with hu hu'
      · exact hq_nn u hu
      · exact hq_nn t ht
      · exact hq_nn 0 le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp only [q']; split_ifs with hu hu'
    · exact hq_anti le_rfl hu hu
    · exact hq_anti le_rfl ht ht
    · exact le_rfl
  have h_prod_int : IntegrableOn (fun u ↦ r (t - u) * q' u) (Ioc 0 t) volume :=
    hr_sub.mul_bdd hq'_meas.aestronglyMeasurable (ae_of_all _ hq'_bound)
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr ?_
  refine h_prod_int.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
  simp only [q', hu.1.le, hu.2, ↓reduceIte]

private lemma antitoneOn_extend_measurable {q : ℝ → ℝ}
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u) :
    ∃ q' : ℝ → ℝ, Measurable q' ∧ LocallyIntegrableOn q' (Ici 0) volume ∧
      AntitoneOn q' (Ici 0) ∧ (∀ u ≥ 0, 0 ≤ q' u) ∧ (∀ u ≥ 0, q' u = q u) := by
  let q' : ℝ → ℝ := fun u ↦ if 0 ≤ u then q u else q 0
  have h_anti : Antitone q' := fun x y hxy ↦ by
    dsimp only [q']
    split_ifs with hy hx hx
    · exact hq_anti hx hy hxy
    · exact hq_anti le_rfl hy hy
    · exact absurd (hx.trans hxy) hy
    · exact le_rfl
  have h_meas : Measurable q' := h_anti.measurable
  have h_nn : ∀ u, 0 ≤ q' u := fun u ↦ by
    dsimp only [q']; split_ifs with hu
    · exact hq_nn u hu
    · exact hq_nn 0 le_rfl
  have h_eq : ∀ u ≥ 0, q' u = q u := fun u hu ↦ ite_eq_left hu
  have h_int : LocallyIntegrable q' volume := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    refine (integrableOn_const (C := q 0) (hs := hK.measure_lt_top.ne)).mono'
      h_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with u _
    rw [Real.norm_eq_abs, abs_of_nonneg (h_nn u)]
    dsimp only [q']; split_ifs with hu
    · exact hq_anti le_rfl hu hu
    · exact le_rfl
  exact ⟨q', h_meas, h_int.locallyIntegrableOn (Ici 0), h_anti.antitoneOn (Ici 0),
    fun u _ ↦ h_nn u, h_eq⟩

private lemma isEquivalent_add_of_pos {a₁ b₁ a₂ b₂ : ℝ → ℝ}
    (h₁ : a₁ ~[atTop] b₁) (h₂ : a₂ ~[atTop] b₂)
    (hb₁ : ∀ᶠ t in atTop, 0 < b₁ t) (hb₂ : ∀ᶠ t in atTop, 0 < b₂ t) :
    (fun t ↦ a₁ t + a₂ t) ~[atTop] (fun t ↦ b₁ t + b₂ t) := by
  refine isEquivalent_of_tendsto_one ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  have hr₁ := (isEquivalent_iff_tendsto_one (hb₁.mono fun _ ht ↦ ht.ne')).mp h₁
  have hr₂ := (isEquivalent_iff_tendsto_one (hb₂.mono fun _ ht ↦ ht.ne')).mp h₂
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    hb₁.and <| hb₂.and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp hr₁ (ε / 2) (half_pos hε))).and
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp hr₂ (ε / 2) (half_pos hε)))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨h1_pos, h2_pos, hd1, hd2⟩ := hT t ht
  rw [Real.dist_eq] at hd1 hd2 ⊢
  have hden_pos : 0 < b₁ t + b₂ t := add_pos h1_pos h2_pos
  have h_id : (a₁ t + a₂ t) / (b₁ t + b₂ t) - 1 =
      (b₁ t / (b₁ t + b₂ t)) * (a₁ t / b₁ t - 1) +
      (b₂ t / (b₁ t + b₂ t)) * (a₂ t / b₂ t - 1) := by
    field_simp [h1_pos.ne', h2_pos.ne', hden_pos.ne']
    ring
  have hw1 : |b₁ t / (b₁ t + b₂ t)| ≤ 1 := by
    rw [abs_of_pos (div_pos h1_pos hden_pos)]
    exact (div_le_one hden_pos).mpr (le_add_of_nonneg_right h2_pos.le)
  have hw2 : |b₂ t / (b₁ t + b₂ t)| ≤ 1 := by
    rw [abs_of_pos (div_pos h2_pos hden_pos)]
    exact (div_le_one hden_pos).mpr (le_add_of_nonneg_left h1_pos.le)
  calc |(a₁ t + a₂ t) / (b₁ t + b₂ t) - 1|
      = |(b₁ t / (b₁ t + b₂ t)) * (a₁ t / b₁ t - 1) +
          (b₂ t / (b₁ t + b₂ t)) * (a₂ t / b₂ t - 1)| := by rw [h_id]
    _ ≤ |(b₁ t / (b₁ t + b₂ t)) * (a₁ t / b₁ t - 1)| +
        |(b₂ t / (b₁ t + b₂ t)) * (a₂ t / b₂ t - 1)| := abs_add_le _ _
    _ = |b₁ t / (b₁ t + b₂ t)| * |a₁ t / b₁ t - 1| +
        |b₂ t / (b₁ t + b₂ t)| * |a₂ t / b₂ t - 1| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |a₁ t / b₁ t - 1| + 1 * |a₂ t / b₂ t - 1| := by gcongr
    _ < ε / 2 + ε / 2 := by rw [one_mul, one_mul]; exact add_lt_add hd1 hd2
    _ = ε := add_halves ε

/-! ### 2. Primitive Scaling & Interval Decomposition Helpers -/

private lemma eventually_pos_primitive_of_rv {r : ℝ → ℝ} {θ : ℝ}
    (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ)) :
    ∀ᶠ t in atTop, 0 < ∫ u in (0 : ℝ)..t, r u := by
  let L : ℝ → ℝ := fun t ↦ if 0 < t then t ^ θ * r t else 0
  have hL_sv : IsSlowlyVarying L :=
    ((isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hr).congr
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp only [L]; rw [ite_eq_left ht, neg_neg]))
  exact eventually_pos_integral_of_rpow_mul hL_sv hr_loc hr_nn fun t ht ↦ by
    dsimp only [L]; rw [ite_eq_left ht, ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel,
      Real.rpow_zero, one_mul]

private lemma isSlowlyVarying_rpow_pos_mul {r : ℝ → ℝ} {θ : ℝ}
    (hr : IsRegularlyVarying r (-θ)) :
    IsSlowlyVarying (fun t ↦ if 0 < t then t ^ θ * r t else 0) ∧
    ∀ t > 0, r t = t ^ (-θ) * (if 0 < t then t ^ θ * r t else 0) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have h1 : IsSlowlyVarying (fun t ↦ t ^ θ * r t) := by
      simpa only [neg_neg] using isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hr
    exact h1.congr ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (ite_eq_left ht).symm)
  · rw [ite_eq_left ht, ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma tendsto_primitive_scaled_div_of_ge_one {r : ℝ → ℝ} {θ δ : ℝ}
    (hθ : 1 ≤ θ) (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hδ0 : 0 < δ) :
    Tendsto (fun t ↦ (∫ u in (0 : ℝ)..(δ * t), r u) / ∫ u in (0 : ℝ)..t, r u)
      atTop (𝓝 1) := by
  let L : ℝ → ℝ := fun t ↦ if 0 < t then t ^ θ * r t else 0
  have hL_meas : Measurable L :=
    Measurable.ite measurableSet_Ioi ((measurable_id.pow_const θ).mul hr_meas) measurable_const
  obtain ⟨hL_sv, hr_eq⟩ := isSlowlyVarying_rpow_pos_mul hr
  have hR_sv := isSlowlyVarying_integral_of_ge_one hθ hL_sv hr_meas hr_loc hr_nn hr_eq
  exact hR_sv.tendsto_div hδ0

private lemma tendsto_mul_div_primitive_of_ge_one {r : ℝ → ℝ} {θ : ℝ}
    (hθ : 1 ≤ θ) (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ)) :
    Tendsto (fun t ↦ t * r t / ∫ u in (0 : ℝ)..t, r u) atTop (𝓝 0) := by
  let L : ℝ → ℝ := fun t ↦ if 0 < t then t ^ θ * r t else 0
  have hL_meas : Measurable L :=
    Measurable.ite measurableSet_Ioi ((measurable_id.pow_const θ).mul hr_meas) measurable_const
  obtain ⟨hL_sv, hr_eq⟩ := isSlowlyVarying_rpow_pos_mul hr
  exact tendsto_mul_div_integral_atTop_of_ge_one hθ hL_sv hr_meas hr_loc hr_nn hr_eq

private lemma tendsto_primitive_scaled_div_of_lt_one {r : ℝ → ℝ} {θ δ : ℝ}
    (hθ : θ < 1) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr : IsRegularlyVarying r (-θ)) (hδ0 : 0 < δ) :
    Tendsto (fun t ↦ (∫ u in (0 : ℝ)..(δ * t), r u) / (t * r t))
      atTop (𝓝 (δ ^ (1 - θ) / (1 - θ))) := by
  let L : ℝ → ℝ := fun t ↦ if 0 < t then t ^ θ * r t else 0
  obtain ⟨hL_sv, hr_eq⟩ := isSlowlyVarying_rpow_pos_mul hr
  have h_eq := isEquivalent_integral_of_lt_one hθ hL_sv hr_loc hr_eq
  have h_pos : ∀ᶠ t in atTop, 0 < t * r t / (1 - θ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hr.1] with t ht hrt
    exact div_pos (mul_pos ht hrt) (sub_pos.mpr hθ)
  have h_ratio := (isEquivalent_iff_tendsto_one (h_pos.mono fun _ ht ↦ ht.ne')).mp h_eq
  have h_comp := h_ratio.comp (tendsto_id.const_mul_atTop hδ0)
  have h_div_r := hr.tendsto_div hδ0
  have h_prod := (h_comp.mul h_div_r).const_mul (δ / (1 - θ))
  have h_val : (δ / (1 - θ)) * (1 * δ ^ (-θ)) = δ ^ (1 - θ) / (1 - θ) := by
    rw [one_mul]
    have h_rpow : δ ^ (1 - θ) = δ ^ (-θ) * δ := by
      rw [← Real.rpow_add_one hδ0.ne' (-θ), neg_add_eq_sub]
    rw [h_rpow]
    ring
  rw [h_val] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hr.1,
    (tendsto_id.const_mul_atTop hδ0).eventually hr.1] with t ht hrt hrδt
  dsimp only [Function.comp_apply, id_eq, Pi.div_apply] at hrδt ⊢
  have h1θ : (1 - θ) ≠ 0 := (sub_pos.mpr hθ).ne'
  field_simp [ht.ne', hrt.ne', hrδt.ne', hδ0.ne', h1θ]

private lemma eventually_left_convolution_bounds {r q : ℝ → ℝ} {θ δ ε : ℝ}
    (hθ : 0 < θ) (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr : IsRegularlyVarying r (-θ))
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      (1 - ε) * (r t * ∫ u in (0 : ℝ)..(δ * t), q u) ≤
        ∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u ∧
      ∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u ≤
        (1 + ε) * (1 - δ) ^ (-θ) * (r t * ∫ u in (0 : ℝ)..(δ * t), q u) := by
  have ha : 0 < 1 - δ := by linarith
  have hab : 1 - δ ≤ 1 := by linarith
  have h_unif : TendstoUniformlyOn (fun t c ↦ r (c * t) / r t) (fun c ↦ c ^ (-θ)) atTop
      (Icc (1 - δ) 1) :=
    hr.tendstoUniformlyOn_div hr_meas ha
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    hr.1.and (Metric.tendstoUniformlyOn_iff.mp h_unif ε hε)
  refine eventually_atTop.mpr ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht_pos, hrt_pos, hunif⟩ := hT t ht
  have hδt_nn : 0 ≤ δ * t := mul_nonneg hδ0.le ht_pos.le
  have hδt_le : δ * t ≤ t := mul_le_of_le_one_left ht_pos.le (by linarith)
  have hint_prod : IntervalIntegrable (fun u ↦ r (t - u) * q u) volume 0 (δ * t) :=
    (convolution_intervalIntegrable hr_meas hr_loc hq_anti hq_nn ht_pos.le).mono_set
      (uIcc_subset_uIcc_left (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨hδt_nn, hδt_le⟩))
  obtain ⟨q', _, hq'_loc, _, hq'_eq⟩ := antitoneOn_extend_measurable hq_anti hq_nn
  have hint_q : IntervalIntegrable q volume 0 (δ * t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδt_nn).mpr
      (((hq'_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).congr_fun
        (fun u hu ↦ hq'_eq.2 u hu.1) measurableSet_Icc)
  have h_r_bounds : ∀ u ∈ Icc 0 (δ * t),
      (1 - ε) * r t ≤ r (t - u) ∧ r (t - u) ≤ (1 + ε) * (1 - δ) ^ (-θ) * r t := by
    intro u hu
    let c : ℝ := (t - u) / t
    have hc_mem : c ∈ Icc (1 - δ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ ht_pos]; nlinarith [hu.2]
      · rw [div_le_one ht_pos]; linarith [hu.1]
    have h_dist := hunif c hc_mem
    rw [Real.dist_eq, abs_sub_comm, abs_sub_lt_iff] at h_dist
    have hct : c * t = t - u := div_mul_cancel₀ _ ht_pos.ne'
    rw [hct] at h_dist
    have hc_pow_lo : 1 ≤ c ^ (-θ) := by
      simpa using Real.rpow_le_rpow_of_nonpos (ha.trans_le hc_mem.1) hc_mem.2
        (neg_nonpos.mpr hθ.le)
    have hc_pow_hi : c ^ (-θ) ≤ (1 - δ) ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos ha hc_mem.1 (neg_nonpos.mpr hθ.le)
    have h_lo : (1 - ε) * r t ≤ r (t - u) := by
      have h1 : 1 - ε ≤ r (t - u) / r t := by linarith [h_dist.2, hc_pow_lo]
      exact (le_div_iff₀ hrt_pos).mp h1
    have h_hi : r (t - u) ≤ (1 + ε) * (1 - δ) ^ (-θ) * r t := by
      have h1 : r (t - u) / r t ≤ (1 - δ) ^ (-θ) + ε := by linarith [h_dist.1, hc_pow_hi]
      have h2 : (1 - δ) ^ (-θ) + ε ≤ (1 + ε) * (1 - δ) ^ (-θ) := by
        have h_one_le : 1 ≤ (1 - δ) ^ (-θ) := hc_pow_lo.trans hc_pow_hi
        nlinarith [hε]
      exact (div_le_iff₀ hrt_pos).mp (h1.trans h2)
    exact ⟨h_lo, h_hi⟩
  constructor
  · have h_mono : ∫ u in (0 : ℝ)..(δ * t), ((1 - ε) * r t) * q u ≤
        ∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u := by
      refine intervalIntegral.integral_mono_on hδt_nn (hint_q.const_mul _) hint_prod
        fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_right (h_r_bounds u hu).1 (hq_nn u hu.1)
    rwa [intervalIntegral.integral_const_mul, mul_assoc] at h_mono
  · have h_mono : ∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u ≤
        ∫ u in (0 : ℝ)..(δ * t), ((1 + ε) * (1 - δ) ^ (-θ) * r t) * q u := by
      refine intervalIntegral.integral_mono_on hδt_nn hint_prod (hint_q.const_mul _)
        fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_right (h_r_bounds u hu).2 (hq_nn u hu.1)
    rwa [intervalIntegral.integral_const_mul, mul_assoc] at h_mono

private lemma eventually_right_convolution_bounds {r q : ℝ → ℝ} {η δ ε : ℝ}
    (hη : 0 < η) (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t)
    (hq_meas : Measurable q) (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hq : IsRegularlyVarying q (-η))
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      (1 - ε) * (q t * ∫ u in (0 : ℝ)..(δ * t), r u) ≤
        ∫ u in ((1 - δ) * t)..t, r (t - u) * q u ∧
      ∫ u in ((1 - δ) * t)..t, r (t - u) * q u ≤
        (1 + ε) * (1 - δ) ^ (-η) * (q t * ∫ u in (0 : ℝ)..(δ * t), r u) := by
  have ha : 0 < 1 - δ := by linarith
  have h_unif : TendstoUniformlyOn (fun t c ↦ q (c * t) / q t) (fun c ↦ c ^ (-η))
      atTop (Icc (1 - δ) 1) := hq.tendstoUniformlyOn_div hq_meas ha
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    hq.1.and (Metric.tendstoUniformlyOn_iff.mp h_unif ε hε)
  refine eventually_atTop.mpr ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht_pos, hqt_pos, hunif⟩ := hT t ht
  have h1δ_le : (1 - δ) * t ≤ t := mul_le_of_le_one_left ht_pos.le (by linarith)
  have h1δ_nn : 0 ≤ (1 - δ) * t := mul_nonneg ha.le ht_pos.le
  have hint_prod : IntervalIntegrable (fun u ↦ r (t - u) * q u) volume ((1 - δ) * t) t :=
    (convolution_intervalIntegrable hr_meas hr_loc hq_anti hq_nn ht_pos.le).mono_set
      (uIcc_subset_uIcc_right (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨h1δ_nn, h1δ_le⟩))
  have hint_r0t : IntervalIntegrable r volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le).mpr
      ((hr_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
  have hint_r0t' : IntervalIntegrable (fun u ↦ r (t - u)) volume 0 t := by
    simpa only [sub_self, sub_zero] using (hint_r0t.comp_sub_left t).symm
  have hint_r : IntervalIntegrable (fun u ↦ r (t - u)) volume ((1 - δ) * t) t :=
    hint_r0t'.mono_set
      (uIcc_subset_uIcc_right (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨h1δ_nn, h1δ_le⟩))
  have h_int_r : ∫ u in ((1 - δ) * t)..t, r (t - u) = ∫ w in (0 : ℝ)..(δ * t), r w := by
    have hcomp := intervalIntegral.integral_comp_sub_left r t (a := (1 - δ) * t) (b := t)
    rw [show t - (1 - δ) * t = δ * t by ring, sub_self] at hcomp
    exact hcomp
  have h_q_bounds : ∀ u ∈ Icc ((1 - δ) * t) t,
      (1 - ε) * q t ≤ q u ∧ q u ≤ (1 + ε) * (1 - δ) ^ (-η) * q t := by
    intro u hu
    let c : ℝ := u / t
    have hc_mem : c ∈ Icc (1 - δ) 1 :=
      ⟨(le_div_iff₀ ht_pos).mpr hu.1, (div_le_one ht_pos).mpr hu.2⟩
    have h_dist := hunif c hc_mem
    rw [Real.dist_eq, abs_sub_comm, abs_sub_lt_iff] at h_dist
    have hct : c * t = u := div_mul_cancel₀ _ ht_pos.ne'
    rw [hct] at h_dist
    have hc_pow_lo : 1 ≤ c ^ (-η) := by
      simpa using Real.rpow_le_rpow_of_nonpos (ha.trans_le hc_mem.1) hc_mem.2
        (neg_nonpos.mpr hη.le)
    have hc_pow_hi : c ^ (-η) ≤ (1 - δ) ^ (-η) :=
      Real.rpow_le_rpow_of_nonpos ha hc_mem.1 (neg_nonpos.mpr hη.le)
    have h_lo : (1 - ε) * q t ≤ q u :=
      (le_div_iff₀ hqt_pos).mp (by linarith [h_dist.2, hc_pow_lo])
    have h_hi : q u ≤ (1 + ε) * (1 - δ) ^ (-η) * q t := by
      have h1 : q u / q t ≤ (1 - δ) ^ (-η) + ε := by linarith [h_dist.1, hc_pow_hi]
      have h2 : (1 - δ) ^ (-η) + ε ≤ (1 + ε) * (1 - δ) ^ (-η) := by
        have h_one_le : 1 ≤ (1 - δ) ^ (-η) := hc_pow_lo.trans hc_pow_hi
        nlinarith [hε]
      exact (div_le_iff₀ hqt_pos).mp (h1.trans h2)
    exact ⟨h_lo, h_hi⟩
  constructor
  · have h_mono : ∫ u in ((1 - δ) * t)..t, r (t - u) * ((1 - ε) * q t) ≤
        ∫ u in ((1 - δ) * t)..t, r (t - u) * q u := by
      refine intervalIntegral.integral_mono_on h1δ_le (hint_r.mul_const _) hint_prod
        fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_left (h_q_bounds u hu).1 (hr_nn _ (by linarith [hu.2]))
    rw [intervalIntegral.integral_mul_const, h_int_r] at h_mono
    linarith [h_mono]
  · have h_mono : ∫ u in ((1 - δ) * t)..t, r (t - u) * q u ≤
        ∫ u in ((1 - δ) * t)..t, r (t - u) * ((1 + ε) * (1 - δ) ^ (-η) * q t) := by
      refine intervalIntegral.integral_mono_on h1δ_le hint_prod (hint_r.mul_const _)
        fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_left (h_q_bounds u hu).2 (hr_nn _ (by linarith [hu.2]))
    rw [intervalIntegral.integral_mul_const, h_int_r] at h_mono
    linarith [h_mono]

private lemma tendsto_middle_convolution_div {r q : ℝ → ℝ} {θ η δ : ℝ}
    (hr_meas : Measurable r) (hr : IsRegularlyVarying r (-θ))
    (hq_meas : Measurable q) (hq : IsRegularlyVarying q (-η))
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Tendsto
      (fun t ↦ (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t))
      atTop (𝓝 (∫ v in δ..(1 - δ), (1 - v) ^ (-θ) * v ^ (-η))) := by
  have hδ_le : δ ≤ 1 - δ := by linarith
  have h_unif_r : TendstoUniformlyOn (fun t c ↦ r (c * t) / r t) (fun c ↦ c ^ (-θ)) atTop
      (Icc δ (1 - δ)) :=
    hr.tendstoUniformlyOn_div hr_meas hδ0
  have h_unif_q : TendstoUniformlyOn (fun t c ↦ q (c * t) / q t) (fun c ↦ c ^ (-η)) atTop
      (Icc δ (1 - δ)) :=
    hq.tendstoUniformlyOn_div hq_meas hδ0
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp h_unif_r 1 zero_lt_one)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp h_unif_q 1 zero_lt_one)
  let μ : Measure ℝ := volume.restrict (Ioc δ (1 - δ))
  let F : ℝ → ℝ → ℝ := fun t v ↦ (r (t * (1 - v)) / r t) * (q (t * v) / q t)
  let M_r : ℝ := max (δ ^ (-θ)) ((1 - δ) ^ (-θ)) + 1
  let M_q : ℝ := max (δ ^ (-η)) ((1 - δ) ^ (-η)) + 1
  let bound : ℝ → ℝ := fun _ ↦ M_r * M_q
  have hM_r_pos : 0 ≤ M_r := by
    have : 0 < δ ^ (-θ) := Real.rpow_pos_of_pos hδ0 _
    linarith [le_max_left (δ ^ (-θ)) ((1 - δ) ^ (-θ))]
  have hM_q_pos : 0 ≤ M_q := by
    have : 0 < δ ^ (-η) := Real.rpow_pos_of_pos hδ0 _
    linarith [le_max_left (δ ^ (-η)) ((1 - δ) ^ (-η))]
  have h_bound_int : Integrable bound μ :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hF_meas : ∀ᶠ t in atTop, AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t ↦
      ((hr_meas.comp (measurable_id.const_sub 1 |>.const_mul t)).div_const _ |>.mul
        ((hq_meas.comp (measurable_id.const_mul t)).div_const _)).aestronglyMeasurable
  have hF_le : ∀ᶠ t in atTop, ∀ᵐ v ∂μ, ‖F t v‖ ≤ bound v := by
    filter_upwards [eventually_ge_atTop (max T₁ T₂)] with t ht
    have ht₁ : T₁ ≤ t := (le_max_left _ _).trans ht
    have ht₂ : T₂ ≤ t := (le_max_right _ _).trans ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv_mem : v ∈ Icc δ (1 - δ) := Ioc_subset_Icc_self hv
    have h1v_mem : 1 - v ∈ Icc δ (1 - δ) := ⟨by linarith [hv_mem.2], by linarith [hv_mem.1]⟩
    have hdr := hT₁ t ht₁ (1 - v) h1v_mem
    have hdq := hT₂ t ht₂ v hv_mem
    rw [Real.dist_eq, abs_sub_comm, mul_comm (1 - v) t] at hdr
    rw [Real.dist_eq, abs_sub_comm, mul_comm v t] at hdq
    have hr_le : |r (t * (1 - v)) / r t| ≤ M_r := by
      have h1 : |r (t * (1 - v)) / r t| ≤ |(1 - v) ^ (-θ)| + 1 := by
        have := abs_sub_abs_le_abs_sub (r (t * (1 - v)) / r t) ((1 - v) ^ (-θ))
        linarith
      have h2 : |(1 - v) ^ (-θ)| ≤ max (δ ^ (-θ)) ((1 - δ) ^ (-θ)) := by
        rw [abs_of_pos (Real.rpow_pos_of_pos (hδ0.trans_le h1v_mem.1) _)]
        rcases le_total 0 (-θ) with h_nn | h_np
        · exact le_max_of_le_right
            (Real.rpow_le_rpow (hδ0.trans_le h1v_mem.1).le h1v_mem.2 h_nn)
        · exact le_max_of_le_left
            (Real.rpow_le_rpow_of_nonpos hδ0 h1v_mem.1 h_np)
      linarith
    have hq_le : |q (t * v) / q t| ≤ M_q := by
      have h1 : |q (t * v) / q t| ≤ |v ^ (-η)| + 1 := by
        have := abs_sub_abs_le_abs_sub (q (t * v) / q t) (v ^ (-η))
        linarith
      have h2 : |v ^ (-η)| ≤ max (δ ^ (-η)) ((1 - δ) ^ (-η)) := by
        rw [abs_of_pos (Real.rpow_pos_of_pos (hδ0.trans_le hv_mem.1) _)]
        rcases le_total 0 (-η) with h_nn | h_np
        · exact le_max_of_le_right
            (Real.rpow_le_rpow (hδ0.trans_le hv_mem.1).le hv_mem.2 h_nn)
        · exact le_max_of_le_left
            (Real.rpow_le_rpow_of_nonpos hδ0 hv_mem.1 h_np)
      linarith
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hr_le hq_le (abs_nonneg _) hM_r_pos
  have hF_lim : ∀ᵐ v ∂μ, Tendsto (fun t ↦ F t v) atTop (𝓝 ((1 - v) ^ (-θ) * v ^ (-η))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hr_v := (hr.tendsto_div (by linarith [hv.2] : 0 < 1 - v)).congr
      (fun t ↦ by rw [mul_comm (1 - v) t])
    have hq_v := (hq.tendsto_div (hδ0.trans hv.1)).congr (fun t ↦ by rw [mul_comm v t])
    exact hr_v.mul hq_v
  have h_dct :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_le h_bound_int hF_lim
  rw [intervalIntegral.integral_of_le hδ_le]
  refine h_dct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hr.1, hq.1] with t ht hrt hqt
  change ∫ v in Ioc δ (1 - δ), F t v =
    (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t)
  symm
  have hcomp := intervalIntegral.smul_integral_comp_mul_left
    (f := fun u ↦ r (t - u) * q u) (a := δ) (b := 1 - δ) t
  rw [mul_comm t δ, mul_comm t (1 - δ)] at hcomp
  rw [← hcomp, smul_eq_mul, intervalIntegral.integral_of_le hδ_le]
  have h_eq : ∫ v in Ioc δ (1 - δ), r (t - t * v) * q (t * v) =
      ∫ v in Ioc δ (1 - δ), (r t * q t) * F t v :=
    setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by
      dsimp only [F]
      rw [show t - t * v = t * (1 - v) by ring]
      field_simp [hrt.ne', hqt.ne']
  rw [h_eq, MeasureTheory.integral_const_mul]
  field_simp [ht.ne', hrt.ne', hqt.ne']

private lemma split_three_intervals {f : ℝ → ℝ} {a b t : ℝ}
    (hf : IntervalIntegrable f volume 0 t) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    ∫ u in (0 : ℝ)..t, f u =
      (∫ u in (0 : ℝ)..a, f u) + (∫ u in a..b, f u) + (∫ u in b..t, f u) := by
  have hat : a ≤ t := hab.trans hbt
  have h0b : 0 ≤ b := ha0.trans hab
  have h0a_sub : uIcc 0 a ⊆ uIcc 0 t :=
    uIcc_subset_uIcc_left (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨ha0, hat⟩)
  have hab_sub : uIcc a b ⊆ uIcc 0 t :=
    (uIcc_subset_uIcc_right (Icc_subset_uIcc (a := (0 : ℝ)) (b := b) ⟨ha0, hab⟩)).trans
      (uIcc_subset_uIcc_left (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨h0b, hbt⟩))
  have h0b_sub : uIcc 0 b ⊆ uIcc 0 t :=
    uIcc_subset_uIcc_left (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨h0b, hbt⟩)
  have hbt_sub : uIcc b t ⊆ uIcc 0 t :=
    uIcc_subset_uIcc_right (Icc_subset_uIcc (a := (0 : ℝ)) (b := t) ⟨h0b, hbt⟩)
  have hA := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set h0a_sub) (hf.mono_set hab_sub)
  have hB := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set h0b_sub) (hf.mono_set hbt_sub)
  linarith

/-! ### 3. Unparameterized Convolution Asymptotics -/

private lemma convolution_mid_nonneg {r q : ℝ → ℝ} {δ t : ℝ}
    (hr_nn : ∀ u ≥ 0, 0 ≤ r u) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (ht0 : 0 ≤ t) :
    0 ≤ ∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u := by
  have hle : δ * t ≤ (1 - δ) * t := mul_le_mul_of_nonneg_right (by linarith) ht0
  exact intervalIntegral.integral_nonneg hle fun u hu ↦
    mul_nonneg (hr_nn _ (by linarith [hu.2, mul_le_of_le_one_left ht0 (by linarith : 1 - δ ≤ 1)]))
      (hq_nn _ ((mul_nonneg hδ0 ht0).trans hu.1))



private lemma exists_delta_one_sub_rpow_lt {p c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ (1 - δ) ^ (-p) < 1 + c := by
  have hcont : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ (-p)) 0 :=
    (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inl (by norm_num))
  obtain ⟨d, hd0, hd⟩ := Metric.continuousAt_iff.mp hcont c hc
  simp only [sub_zero, Real.one_rpow] at hd
  let δ₀ : ℝ := min (d / 2) (1 / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hd0) (by norm_num)
  refine ⟨δ₀, hδ₀_pos, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  have hlt := hd (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hd0))
  rw [Real.dist_eq] at hlt
  linarith [(abs_lt.mp hlt).2]



private lemma isEquivalent_of_forall_pos_le_one {f g : ℝ → ℝ}
    (h : ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 → ∃ T : ℝ, ∀ t ≥ T, dist (f t / g t) 1 < ε₀) :
    f ~[atTop] g := by
  refine isEquivalent_of_tendsto_one (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  obtain ⟨T, hT⟩ := h (min ε 1) (lt_min hε zero_lt_one) (min_le_right _ _)
  exact ⟨T, fun t ht ↦ (hT t ht).trans_le (min_le_left _ _)⟩



private lemma convolution_split_delta {r q : ℝ → ℝ} {δ t : ℝ}
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (ht0 : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, r (t - u) * q u =
      ((∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) +
        ∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) +
      ∫ u in ((1 - δ) * t)..t, r (t - u) * q u :=
  split_three_intervals (a := δ * t) (b := (1 - δ) * t)
    (convolution_intervalIntegrable hr_meas hr_loc hq_anti hq_nn ht0)
    (mul_nonneg hδ0 ht0) (mul_le_mul_of_nonneg_right (by linarith) ht0)
    (mul_le_of_le_one_left ht0 (by linarith))



/-- Karamata convolution asymptotic in the boundary/integrable regime $\theta \ge 1, \eta \ge 1$:
$$\int_0^t r(t - u) q(u)\,\mathrm{d}u \sim R(t) q(t) + Q(t) r(t) \qquad (t \to +\infty).$$ -/
theorem convolution_isEquivalent_of_ge_one_ge_one {r q : ℝ → ℝ} {θ η : ℝ}
    (hθ : 1 ≤ θ) (hη : 1 ≤ η)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hq_meas : Measurable q) (hq_loc : LocallyIntegrableOn q (Ici 0) volume)
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hq : IsRegularlyVarying q (-η)) :
    (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * q u) ~[atTop]
      (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * q t + (∫ u in (0 : ℝ)..t, q u) * r t) := by
  let R : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, r u
  let Q : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, q u
  let D : ℝ → ℝ := fun t ↦ R t * q t + Q t * r t
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  have hη_pos : 0 < η := zero_lt_one.trans_le hη
  have hR_pos : ∀ᶠ t in atTop, 0 < R t := eventually_pos_primitive_of_rv hr_loc hr_nn hr
  have hQ_pos : ∀ᶠ t in atTop, 0 < Q t := eventually_pos_primitive_of_rv hq_loc hq_nn hq
  have hD_pos : ∀ᶠ t in atTop, 0 < D t := by
    filter_upwards [hR_pos, hQ_pos, hr.1, hq.1] with t hRt hQt hrt hqt
    exact add_pos (mul_pos hRt hqt) (mul_pos hQt hrt)
  refine isEquivalent_of_forall_pos_le_one fun ε₀ hε₀ hε₀_le1 ↦ ?_
  obtain ⟨δ, hδ0, hδ1, hδ_pow⟩ :=
    exists_delta_one_sub_rpow_lt (p := max θ η) (by positivity : 0 < ε₀ / 6)
  let ε₁ : ℝ := min (ε₀ / 6) (ε₀ / (6 * (1 - δ) ^ (-max θ η)))
  have hε₁_pos : 0 < ε₁ := by
    have hpow_pos : 0 < (1 - δ) ^ (-max θ η) := Real.rpow_pos_of_pos (by linarith) _
    exact lt_min (by positivity) (div_pos hε₀ (by positivity))
  have h_left := eventually_left_convolution_bounds hθ_pos hr_meas hr_loc hr hq_anti hq_nn
    hδ0 hδ1 hε₁_pos
  have h_right := eventually_right_convolution_bounds hη_pos hr_meas hr_loc hr_nn hq_meas hq_anti
    hq_nn hq hδ0 hδ1 hε₁_pos
  have h_mid := tendsto_middle_convolution_div hr_meas hr hq_meas hq hδ0 hδ1
  have h_R_div := tendsto_primitive_scaled_div_of_ge_one hθ hr_meas hr_loc hr_nn hr hδ0
  have h_Q_div := tendsto_primitive_scaled_div_of_ge_one hη hq_meas hq_loc hq_nn hq hδ0
  have h_tr_div := tendsto_mul_div_primitive_of_ge_one hθ hr_meas hr_loc hr_nn hr
  have h_mid_D : Tendsto (fun t ↦ (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t)
      atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun t ↦
        ((∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t)) * (t * r t / R t))
        atTop (𝓝 0) := by simpa using h_mid.mul h_tr_div
    refine squeeze_zero' ?_ ?_ hlim0
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hD_pos] with t ht hDt
      have hle : δ * t ≤ (1 - δ) * t := by nlinarith
      refine div_nonneg (intervalIntegral.integral_nonneg hle fun u hu ↦
        mul_nonneg (hr_nn _
          (by linarith [hu.2, mul_le_of_le_one_left ht.le (by linarith : 1 - δ ≤ 1)]))
        (hq_nn _ (by linarith [hu.1, mul_nonneg hδ0.le ht.le]))) hDt.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hR_pos, hQ_pos, hr.1, hq.1]
        with t ht hRt hQt hrt hqt
      have hle : δ * t ≤ (1 - δ) * t := by nlinarith
      have hint_nn : 0 ≤ ∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u :=
        intervalIntegral.integral_nonneg hle fun u hu ↦
          mul_nonneg (hr_nn _
          (by linarith [hu.2, mul_le_of_le_one_left ht.le (by linarith : 1 - δ ≤ 1)]))
            (hq_nn _ (by linarith [hu.1, mul_nonneg hδ0.le ht.le]))
      have hDt_ge : R t * q t ≤ D t := le_add_of_nonneg_right (mul_pos hQt hrt).le
      have h_eq : (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (R t * q t) =
          ((∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t)) *
          (t * r t / R t) := by
        field_simp [ht.ne', hrt.ne', hqt.ne', hRt.ne']
      exact (div_le_div_of_nonneg_left hint_nn (mul_pos hRt hqt) hDt_ge).trans_eq h_eq
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    hR_pos.and <| hQ_pos.and <| hr.1.and <| hq.1.and <|
    h_left.and <| h_right.and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_R_div (ε₀ / 6) (by positivity))).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_Q_div (ε₀ / 6) (by positivity))).and
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_mid_D (ε₀ / 6) (by positivity)))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht_pos, hRt, hQt, hrt, hqt, ⟨hl_lo, hl_hi⟩, ⟨hr_lo, hr_hi⟩, hRd, hQd, hmd⟩ := hT t ht
  have hDt : 0 < D t := add_pos (mul_pos hRt hqt) (mul_pos hQt hrt)
  have h_split := convolution_split_delta hr_meas hr_loc hq_anti hq_nn hδ0.le hδ1.le ht_pos.le
  rw [Real.dist_eq] at hRd hQd hmd ⊢
  have h_mid_abs : |(∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t| < ε₀ / 6 := by
    simpa using hmd
  have h_pow_θ : (1 - δ) ^ (-θ) ≤ (1 - δ) ^ (-max θ η) :=
    Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (neg_le_neg (le_max_left θ η))
  have h_pow_η : (1 - δ) ^ (-η) ≤ (1 - δ) ^ (-max θ η) :=
    Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (neg_le_neg (le_max_right θ η))
  have h_cap : (1 + ε₁) * (1 - δ) ^ (-max θ η) < 1 + ε₀ / 3 := by
    have h1 : ε₁ * (1 - δ) ^ (-max θ η) ≤ ε₀ / 6 := by
      have hle : ε₁ ≤ ε₀ / (6 * (1 - δ) ^ (-max θ η)) := min_le_right _ _
      have hpos : 0 < (1 - δ) ^ (-max θ η) := Real.rpow_pos_of_pos (by linarith) _
      calc ε₁ * (1 - δ) ^ (-max θ η)
          ≤ (ε₀ / (6 * (1 - δ) ^ (-max θ η))) * (1 - δ) ^ (-max θ η) :=
            mul_le_mul_of_nonneg_right hle hpos.le
        _ = ε₀ / 6 := by field_simp [hpos.ne']
    linarith
  have h_sum_abs : |(r t * Q (δ * t) + q t * R (δ * t)) / D t - 1| < ε₀ / 3 := by
    have h_id : (r t * Q (δ * t) + q t * R (δ * t)) / D t - 1 =
        (Q t * r t / D t) * (Q (δ * t) / Q t - 1) +
        (R t * q t / D t) * (R (δ * t) / R t - 1) := by
      rw [div_sub_one hDt.ne']
      have hQ_eq : Q t * (Q (δ * t) / Q t - 1) = Q (δ * t) - Q t := by
        rw [mul_sub_one, mul_div_cancel₀ _ hQt.ne']
      have hR_eq : R t * (R (δ * t) / R t - 1) = R (δ * t) - R t := by
        rw [mul_sub_one, mul_div_cancel₀ _ hRt.ne']
      have h_num : r t * Q (δ * t) + q t * R (δ * t) - D t =
          (Q t * r t) * (Q (δ * t) / Q t - 1) + (R t * q t) * (R (δ * t) / R t - 1) := by
        calc r t * Q (δ * t) + q t * R (δ * t) - D t
            = r t * (Q (δ * t) - Q t) + q t * (R (δ * t) - R t) := by
                dsimp only [D]; ring
          _ = (Q t * r t) * (Q (δ * t) / Q t - 1) + (R t * q t) * (R (δ * t) / R t - 1) := by
                rw [← hQ_eq, ← hR_eq]; ring
      rw [h_num, add_div, mul_div_right_comm (Q t * r t), mul_div_right_comm (R t * q t)]
    have hw1 : |Q t * r t / D t| ≤ 1 := by
      rw [abs_of_pos (div_pos (mul_pos hQt hrt) hDt)]
      exact (div_le_one hDt).mpr (le_add_of_nonneg_left (mul_pos hRt hqt).le)
    have hw2 : |R t * q t / D t| ≤ 1 := by
      rw [abs_of_pos (div_pos (mul_pos hRt hqt) hDt)]
      exact (div_le_one hDt).mpr (le_add_of_nonneg_right (mul_pos hQt hrt).le)
    calc |(r t * Q (δ * t) + q t * R (δ * t)) / D t - 1|
        = |(Q t * r t / D t) * (Q (δ * t) / Q t - 1) +
            (R t * q t / D t) * (R (δ * t) / R t - 1)| := by rw [h_id]
      _ ≤ |Q t * r t / D t| * |Q (δ * t) / Q t - 1| +
            |R t * q t / D t| * |R (δ * t) / R t - 1| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ 1 * |Q (δ * t) / Q t - 1| + 1 * |R (δ * t) / R t - 1| := by gcongr
      _ < ε₀ / 6 + ε₀ / 6 := by rw [one_mul, one_mul]; exact add_lt_add hQd hRd
      _ = ε₀ / 3 := by ring
  have hQ_nn : 0 ≤ Q (δ * t) :=
    intervalIntegral.integral_nonneg (mul_nonneg hδ0.le ht_pos.le) fun u hu ↦ hq_nn u hu.1
  have hR_nn : 0 ≤ R (δ * t) :=
    intervalIntegral.integral_nonneg (mul_nonneg hδ0.le ht_pos.le) fun u hu ↦ hr_nn u hu.1
  have h_sum_nn : 0 ≤ (r t * Q (δ * t) + q t * R (δ * t)) / D t :=
    div_nonneg (add_nonneg (mul_nonneg hrt.le hQ_nn) (mul_nonneg hqt.le hR_nn)) hDt.le
  have h_mid_nn : 0 ≤ (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t :=
    div_nonneg (convolution_mid_nonneg hr_nn hq_nn hδ0.le hδ1.le ht_pos.le) hDt.le
  have h_sum_lt : (r t * Q (δ * t) + q t * R (δ * t)) / D t < 1 + ε₀ / 3 := by
    linarith [(abs_lt.mp h_sum_abs).2]
  have h_sum_gt : 1 - ε₀ / 3 < (r t * Q (δ * t) + q t * R (δ * t)) / D t := by
    linarith [(abs_lt.mp h_sum_abs).1]
  have h_upper : (∫ u in (0 : ℝ)..t, r (t - u) * q u) / D t < 1 + ε₀ := by
    have h_l_le : ∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u ≤
        (1 + ε₁) * (1 - δ) ^ (-max θ η) * (r t * Q (δ * t)) :=
      (hl_hi : ∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u ≤
        (1 + ε₁) * (1 - δ) ^ (-θ) * (r t * Q (δ * t))).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h_pow_θ (by linarith)) (mul_nonneg hrt.le hQ_nn))
    have h_r_le : ∫ u in ((1 - δ) * t)..t, r (t - u) * q u ≤
        (1 + ε₁) * (1 - δ) ^ (-max θ η) * (q t * R (δ * t)) :=
      (hr_hi : ∫ u in ((1 - δ) * t)..t, r (t - u) * q u ≤
        (1 + ε₁) * (1 - δ) ^ (-η) * (q t * R (δ * t))).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h_pow_η (by linarith)) (mul_nonneg hqt.le hR_nn))
    have h_lr_sum : (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / D t +
        (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / D t ≤
        (1 + ε₁) * (1 - δ) ^ (-max θ η) * ((r t * Q (δ * t) + q t * R (δ * t)) / D t) := by
      have h_ring : (1 + ε₁) * (1 - δ) ^ (-max θ η) * (r t * Q (δ * t)) / D t +
          (1 + ε₁) * (1 - δ) ^ (-max θ η) * (q t * R (δ * t)) / D t =
          (1 + ε₁) * (1 - δ) ^ (-max θ η) * ((r t * Q (δ * t) + q t * R (δ * t)) / D t) := by ring
      exact (add_le_add (div_le_div_of_nonneg_right h_l_le hDt.le)
        (div_le_div_of_nonneg_right h_r_le hDt.le)).trans_eq h_ring
    have h1 : (1 + ε₁) * (1 - δ) ^ (-max θ η) * ((r t * Q (δ * t) + q t * R (δ * t)) / D t) ≤
        (1 + ε₀ / 3) * (1 + ε₀ / 3) :=
      mul_le_mul h_cap.le h_sum_lt.le h_sum_nn (by positivity)
    have h_mid_lt : (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t < ε₀ / 6 :=
      (abs_lt.mp h_mid_abs).2
    have h_sq : (1 + ε₀ / 3) * (1 + ε₀ / 3) + ε₀ / 6 < 1 + ε₀ := by
      have h_id2 : (1 + ε₀ / 3) * (1 + ε₀ / 3) + ε₀ / 6 = 1 + 5 * ε₀ / 6 + ε₀ ^ 2 / 9 := by ring
      have h_pow2 : ε₀ ^ 2 ≤ ε₀ := by
        simpa [sq] using mul_le_of_le_one_left hε₀.le hε₀_le1
      linarith
    rw [h_split, add_div, add_div]
    calc (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / D t +
          (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t +
          (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / D t
        = ((∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / D t +
            (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / D t) +
            (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t := by ring
      _ < (1 + ε₀ / 3) * (1 + ε₀ / 3) + ε₀ / 6 :=
            add_lt_add_of_le_of_lt (h_lr_sum.trans h1) h_mid_lt
      _ < 1 + ε₀ := h_sq
  have h_lower : 1 - ε₀ < (∫ u in (0 : ℝ)..t, r (t - u) * q u) / D t := by
    have hε₁_le : ε₁ ≤ ε₀ / 6 := min_le_left _ _
    have h1 : (1 - ε₀ / 6) * (1 - ε₀ / 3) ≤
        (1 - ε₁) * ((r t * Q (δ * t) + q t * R (δ * t)) / D t) :=
      mul_le_mul (by linarith) h_sum_gt.le (by linarith [hε₀_le1]) (by linarith)
    have h_ring : (1 - ε₁) * ((r t * Q (δ * t) + q t * R (δ * t)) / D t) =
        (1 - ε₁) * (r t * Q (δ * t)) / D t + (1 - ε₁) * (q t * R (δ * t)) / D t := by ring
    have h_lo_l : (1 - ε₁) * (r t * Q (δ * t)) / D t ≤
        (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / D t :=
      div_le_div_of_nonneg_right (hl_lo : (1 - ε₁) * (r t * Q (δ * t)) ≤
        ∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) hDt.le
    have h_lo_r : (1 - ε₁) * (q t * R (δ * t)) / D t ≤
        (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / D t :=
      div_le_div_of_nonneg_right (hr_lo : (1 - ε₁) * (q t * R (δ * t)) ≤
        ∫ u in ((1 - δ) * t)..t, r (t - u) * q u) hDt.le
    have h_sq : 1 - ε₀ < (1 - ε₀ / 6) * (1 - ε₀ / 3) := by
      have h_id2 : (1 - ε₀ / 6) * (1 - ε₀ / 3) = 1 - ε₀ / 2 + ε₀ ^ 2 / 18 := by ring
      have h_pos2 : 0 < ε₀ ^ 2 := sq_pos_of_pos hε₀
      linarith
    have h_sum_lo : (1 - ε₀ / 6) * (1 - ε₀ / 3) ≤
        (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / D t +
        (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / D t :=
      (h1.trans_eq h_ring).trans (add_le_add h_lo_l h_lo_r)
    rw [h_split, add_div, add_div]
    calc 1 - ε₀
        < (1 - ε₀ / 6) * (1 - ε₀ / 3) := h_sq
      _ ≤ (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / D t +
            (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / D t := h_sum_lo
      _ ≤ ((∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / D t +
            (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / D t) +
            (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t :=
          le_add_of_nonneg_right h_mid_nn
      _ = (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / D t +
            (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t +
            (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / D t := by ring
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Karamata convolution asymptotic in the regime $\theta \ge 1, 0 < \eta < 1$:
$$\int_0^t r(t - u) q(u)\,\mathrm{d}u \sim R(t) q(t) \qquad (t \to +\infty).$$ -/
theorem convolution_isEquivalent_of_ge_one_lt_one {r q : ℝ → ℝ} {θ η : ℝ}
    (hθ : 1 ≤ θ) (hη0 : 0 < η) (hη1 : η < 1)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hq_meas : Measurable q) (hq_loc : LocallyIntegrableOn q (Ici 0) volume)
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hq : IsRegularlyVarying q (-η)) :
    (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * q u) ~[atTop]
      (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * q t) := by
  let R : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, r u
  let Q : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, q u
  let D : ℝ → ℝ := fun t ↦ R t * q t
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  have hR_pos : ∀ᶠ t in atTop, 0 < R t := eventually_pos_primitive_of_rv hr_loc hr_nn hr
  have hD_pos : ∀ᶠ t in atTop, 0 < D t := by
    filter_upwards [hR_pos, hq.1] with t hRt hqt
    exact mul_pos hRt hqt
  refine isEquivalent_of_forall_pos_le_one fun ε₀ hε₀ hε₀_le1 ↦ ?_
  obtain ⟨δ, hδ0, hδ1, hδ_pow⟩ := exists_delta_one_sub_rpow_lt (p := η) (by positivity : 0 < ε₀ / 6)
  let ε₁ : ℝ := min (ε₀ / 6) (ε₀ / (6 * (1 - δ) ^ (-η)))
  have hε₁_pos : 0 < ε₁ := by
    have hpow_pos : 0 < (1 - δ) ^ (-η) := Real.rpow_pos_of_pos (by linarith) _
    exact lt_min (by positivity) (div_pos hε₀ (by positivity))
  have h_left := eventually_left_convolution_bounds hθ_pos hr_meas hr_loc hr hq_anti hq_nn
    hδ0 hδ1 zero_lt_one
  have h_right := eventually_right_convolution_bounds hη0 hr_meas hr_loc hr_nn hq_meas hq_anti
    hq_nn hq hδ0 hδ1 hε₁_pos
  have h_mid := tendsto_middle_convolution_div hr_meas hr hq_meas hq hδ0 hδ1
  have h_R_div := tendsto_primitive_scaled_div_of_ge_one hθ hr_meas hr_loc hr_nn hr hδ0
  have h_tr_div := tendsto_mul_div_primitive_of_ge_one hθ hr_meas hr_loc hr_nn hr
  have h_Q_div := tendsto_primitive_scaled_div_of_lt_one hη1 hq_loc hq hδ0
  have h_left_D : Tendsto (fun t ↦ (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / D t)
      atTop (𝓝 0) := by
    have h_lim_zero : Tendsto
        (fun t ↦ 2 * (1 - δ) ^ (-θ) * (t * r t / R t) * (Q (δ * t) / (t * q t)))
        atTop (𝓝 (2 * (1 - δ) ^ (-θ) * 0 * (δ ^ (1 - η) / (1 - η)))) :=
      ((h_tr_div.const_mul (2 * (1 - δ) ^ (-θ))).mul h_Q_div)
    rw [mul_zero, zero_mul] at h_lim_zero
    refine squeeze_zero' ?_ ?_ h_lim_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hD_pos] with t ht hDt
      exact div_nonneg (intervalIntegral.integral_nonneg (mul_nonneg hδ0.le ht.le) fun u hu ↦
        mul_nonneg (hr_nn _ (by linarith [hu.2, mul_le_of_le_one_left ht.le (by linarith : δ ≤ 1)]))
        (hq_nn _ hu.1)) hDt.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hR_pos, hr.1, hq.1, h_left]
        with t ht hRt hrt hqt ⟨_, hl_hi⟩
      have hDt : 0 < D t := mul_pos hRt hqt
      have h_eq : 2 * (1 - δ) ^ (-θ) * (r t * Q (δ * t)) / D t =
          2 * (1 - δ) ^ (-θ) * (t * r t / R t) * (Q (δ * t) / (t * q t)) := by
        dsimp only [D, R, Q]
        field_simp [ht.ne', hRt.ne', hrt.ne', hqt.ne']
      have h1 : (1 + 1) * (1 - δ) ^ (-θ) * (r t * Q (δ * t)) =
          2 * (1 - δ) ^ (-θ) * (r t * Q (δ * t)) := by ring
      rw [h1] at hl_hi
      exact (div_le_div_of_nonneg_right hl_hi hDt.le).trans_eq h_eq
  have h_mid_D : Tendsto (fun t ↦ (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t)
      atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun t ↦
        ((∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t)) * (t * r t / R t))
        atTop (𝓝 0) := by simpa using h_mid.mul h_tr_div
    refine squeeze_zero' ?_ ?_ hlim0
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hD_pos] with t ht hDt
      have hle : δ * t ≤ (1 - δ) * t := by nlinarith
      exact div_nonneg (intervalIntegral.integral_nonneg hle fun u hu ↦
        mul_nonneg (hr_nn _
          (by linarith [hu.2, mul_le_of_le_one_left ht.le (by linarith : 1 - δ ≤ 1)]))
        (hq_nn _ (by linarith [hu.1, mul_nonneg hδ0.le ht.le]))) hDt.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hR_pos, hr.1, hq.1] with t ht hRt hrt hqt
      have h_eq : (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t =
          ((∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t)) *
          (t * r t / R t) := by
        dsimp only [D, R]
        field_simp [ht.ne', hRt.ne', hrt.ne', hqt.ne']
      exact h_eq.le
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    hR_pos.and <| hq.1.and <| h_right.and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_R_div (ε₀ / 6) (by positivity))).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_left_D (ε₀ / 6) (by positivity))).and
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_mid_D (ε₀ / 6) (by positivity)))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht_pos, hRt, hqt, ⟨hr_lo, hr_hi⟩, hRd, hld, hmd⟩ := hT t ht
  have hDt : 0 < D t := mul_pos hRt hqt
  have h_split := convolution_split_delta hr_meas hr_loc hq_anti hq_nn hδ0.le hδ1.le ht_pos.le
  rw [Real.dist_eq] at hRd hld hmd ⊢
  have h_left_abs : |(∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / D t| < ε₀ / 6 := by
    simpa using hld
  have h_mid_abs : |(∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t| < ε₀ / 6 := by
    simpa using hmd
  have h_cap : (1 + ε₁) * (1 - δ) ^ (-η) < 1 + ε₀ / 3 := by
    have h1 : ε₁ * (1 - δ) ^ (-η) ≤ ε₀ / 6 := by
      have hle : ε₁ ≤ ε₀ / (6 * (1 - δ) ^ (-η)) := min_le_right _ _
      have hpos : 0 < (1 - δ) ^ (-η) := Real.rpow_pos_of_pos (by linarith) _
      calc ε₁ * (1 - δ) ^ (-η)
          ≤ (ε₀ / (6 * (1 - δ) ^ (-η))) * (1 - δ) ^ (-η) :=
            mul_le_mul_of_nonneg_right hle hpos.le
        _ = ε₀ / 6 := by field_simp [hpos.ne']
    linarith
  have hR_nn : 0 ≤ R (δ * t) :=
    intervalIntegral.integral_nonneg (mul_nonneg hδ0.le ht_pos.le) fun u hu ↦ hr_nn u hu.1
  have h_R_eq : (q t * R (δ * t)) / D t = R (δ * t) / R t := by
    dsimp only [D, R]; field_simp [hRt.ne', hqt.ne']
  have h_R_lt : R (δ * t) / R t < 1 + ε₀ / 6 := by dsimp only [R]; linarith [(abs_lt.mp hRd).2]
  have h_R_gt : 1 - ε₀ / 6 < R (δ * t) / R t := by dsimp only [R]; linarith [(abs_lt.mp hRd).1]
  have h_left_nn : 0 ≤ (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / D t :=
    div_nonneg (intervalIntegral.integral_nonneg (mul_nonneg hδ0.le ht_pos.le) fun u hu ↦
      mul_nonneg (hr_nn _
        (by linarith [hu.2, mul_le_of_le_one_left ht_pos.le (by linarith : δ ≤ 1)]))
        (hq_nn _ hu.1)) hDt.le
  have h_mid_nn : 0 ≤ (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t :=
    div_nonneg (convolution_mid_nonneg hr_nn hq_nn hδ0.le hδ1.le ht_pos.le) hDt.le
  have h_upper : (∫ u in (0 : ℝ)..t, r (t - u) * q u) / D t < 1 + ε₀ := by
    rw [h_split, add_div, add_div]
    have hr_div : (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / D t ≤
        (1 + ε₁) * (1 - δ) ^ (-η) * (R (δ * t) / R t) := by
      rw [← h_R_eq, ← mul_div_assoc]; dsimp only [R]; exact div_le_div_of_nonneg_right hr_hi hDt.le
    have h1 : (1 + ε₁) * (1 - δ) ^ (-η) * (R (δ * t) / R t) ≤
        (1 + ε₀ / 3) * (1 + ε₀ / 6) :=
      mul_le_mul h_cap.le h_R_lt.le (div_nonneg hR_nn hRt.le) (by positivity)
    have h2 : (1 + ε₀ / 3) * (1 + ε₀ / 6) + ε₀ / 6 + ε₀ / 6 < 1 + ε₀ := by nlinarith [hε₀, hε₀_le1]
    linarith [(abs_lt.mp h_left_abs).2, (abs_lt.mp h_mid_abs).2]
  have h_lower : 1 - ε₀ < (∫ u in (0 : ℝ)..t, r (t - u) * q u) / D t := by
    have hε₁_le : ε₁ ≤ ε₀ / 6 := min_le_left _ _
    rw [h_split, add_div, add_div]
    have hr_div : (1 - ε₁) * (R (δ * t) / R t) ≤
        (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / D t := by
      rw [← h_R_eq, ← mul_div_assoc]; dsimp only [R]; exact div_le_div_of_nonneg_right hr_lo hDt.le
    have h1 : (1 - ε₀ / 6) * (1 - ε₀ / 6) ≤ (1 - ε₁) * (R (δ * t) / R t) :=
      mul_le_mul (by linarith) h_R_gt.le (by linarith [hε₀_le1]) (by linarith)
    linarith [h_left_nn, h_mid_nn, show 1 - ε₀ < (1 - ε₀ / 6) * (1 - ε₀ / 6) by nlinarith [hε₀]]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Karamata convolution asymptotic in the regime $0 < \theta < 1, \eta \ge 1$:
$$\int_0^t r(t - u) q(u)\,\mathrm{d}u \sim r(t) Q(t) \qquad (t \to +\infty).$$ -/
theorem convolution_isEquivalent_of_lt_one_ge_one {r q : ℝ → ℝ} {θ η : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 1 ≤ η)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hq_meas : Measurable q) (hq_loc : LocallyIntegrableOn q (Ici 0) volume)
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hq : IsRegularlyVarying q (-η)) :
    (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * q u) ~[atTop]
      (fun t ↦ r t * ∫ u in (0 : ℝ)..t, q u) := by
  let R : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, r u
  let Q : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, q u
  let D : ℝ → ℝ := fun t ↦ r t * Q t
  have hη_pos : 0 < η := zero_lt_one.trans_le hη
  have hQ_pos : ∀ᶠ t in atTop, 0 < Q t := eventually_pos_primitive_of_rv hq_loc hq_nn hq
  have hD_pos : ∀ᶠ t in atTop, 0 < D t := by
    filter_upwards [hr.1, hQ_pos] with t hrt hQt
    exact mul_pos hrt hQt
  refine isEquivalent_of_forall_pos_le_one fun ε₀ hε₀ hε₀_le1 ↦ ?_
  obtain ⟨δ, hδ0, hδ1, hδ_pow⟩ := exists_delta_one_sub_rpow_lt (p := θ) (by positivity : 0 < ε₀ / 6)
  let ε₁ : ℝ := min (ε₀ / 6) (ε₀ / (6 * (1 - δ) ^ (-θ)))
  have hε₁_pos : 0 < ε₁ := by
    have hpow_pos : 0 < (1 - δ) ^ (-θ) := Real.rpow_pos_of_pos (by linarith) _
    exact lt_min (by positivity) (div_pos hε₀ (by positivity))
  have h_left := eventually_left_convolution_bounds hθ0 hr_meas hr_loc hr hq_anti hq_nn
    hδ0 hδ1 hε₁_pos
  have h_right := eventually_right_convolution_bounds hη_pos hr_meas hr_loc hr_nn hq_meas hq_anti
    hq_nn hq hδ0 hδ1 zero_lt_one
  have h_mid := tendsto_middle_convolution_div hr_meas hr hq_meas hq hδ0 hδ1
  have h_Q_div := tendsto_primitive_scaled_div_of_ge_one hη hq_meas hq_loc hq_nn hq hδ0
  have h_tq_div := tendsto_mul_div_primitive_of_ge_one hη hq_meas hq_loc hq_nn hq
  have h_R_div := tendsto_primitive_scaled_div_of_lt_one hθ1 hr_loc hr hδ0
  have h_right_D : Tendsto (fun t ↦ (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / D t)
      atTop (𝓝 0) := by
    have h_lim_zero : Tendsto
        (fun t ↦ 2 * (1 - δ) ^ (-η) * (t * q t / Q t) * (R (δ * t) / (t * r t)))
        atTop (𝓝 (2 * (1 - δ) ^ (-η) * 0 * (δ ^ (1 - θ) / (1 - θ)))) :=
      ((h_tq_div.const_mul (2 * (1 - δ) ^ (-η))).mul h_R_div)
    rw [mul_zero, zero_mul] at h_lim_zero
    refine squeeze_zero' ?_ ?_ h_lim_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hD_pos] with t ht hDt
      have hle : (1 - δ) * t ≤ t := by nlinarith
      exact div_nonneg (intervalIntegral.integral_nonneg hle fun u hu ↦
        mul_nonneg (hr_nn _ (by linarith [hu.2]))
        (hq_nn _ (by linarith [hu.1, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) ht.le]))) hDt.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hQ_pos, hr.1, hq.1, h_right]
        with t ht hQt hrt hqt ⟨_, hr_hi⟩
      have hDt : 0 < D t := mul_pos hrt hQt
      have h_eq : 2 * (1 - δ) ^ (-η) * (q t * R (δ * t)) / D t =
          2 * (1 - δ) ^ (-η) * (t * q t / Q t) * (R (δ * t) / (t * r t)) := by
        dsimp only [D, R, Q]
        field_simp [ht.ne', hQt.ne', hrt.ne', hqt.ne']
      have h1 : (1 + 1) * (1 - δ) ^ (-η) * (q t * R (δ * t)) =
          2 * (1 - δ) ^ (-η) * (q t * R (δ * t)) := by ring
      rw [h1] at hr_hi
      exact (div_le_div_of_nonneg_right hr_hi hDt.le).trans_eq h_eq
  have h_mid_D : Tendsto (fun t ↦ (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t)
      atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun t ↦
        ((∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t)) * (t * q t / Q t))
        atTop (𝓝 0) := by simpa using h_mid.mul h_tq_div
    refine squeeze_zero' ?_ ?_ hlim0
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hD_pos] with t ht hDt
      have hle : δ * t ≤ (1 - δ) * t := by nlinarith
      exact div_nonneg (intervalIntegral.integral_nonneg hle fun u hu ↦
        mul_nonneg (hr_nn _
          (by linarith [hu.2, mul_le_of_le_one_left ht.le (by linarith : 1 - δ ≤ 1)]))
        (hq_nn _ (by linarith [hu.1, mul_nonneg hδ0.le ht.le]))) hDt.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hQ_pos, hr.1, hq.1] with t ht hQt hrt hqt
      have h_eq : (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t =
          ((∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t)) *
          (t * q t / Q t) := by
        dsimp only [D, Q]
        field_simp [ht.ne', hQt.ne', hrt.ne', hqt.ne']
      exact h_eq.le
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    hQ_pos.and <| hr.1.and <| h_left.and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_Q_div (ε₀ / 6) (by positivity))).and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_right_D (ε₀ / 6) (by positivity))).and
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_mid_D (ε₀ / 6) (by positivity)))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht_pos, hQt, hrt, ⟨hl_lo, hl_hi⟩, hQd, hrd, hmd⟩ := hT t ht
  have hDt : 0 < D t := mul_pos hrt hQt
  have h_split := convolution_split_delta hr_meas hr_loc hq_anti hq_nn hδ0.le hδ1.le ht_pos.le
  rw [Real.dist_eq] at hQd hrd hmd ⊢
  have h_right_abs : |(∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / D t| < ε₀ / 6 := by
    simpa using hrd
  have h_mid_abs : |(∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t| < ε₀ / 6 := by
    simpa using hmd
  have h_cap : (1 + ε₁) * (1 - δ) ^ (-θ) < 1 + ε₀ / 3 := by
    have h1 : ε₁ * (1 - δ) ^ (-θ) ≤ ε₀ / 6 := by
      have hle : ε₁ ≤ ε₀ / (6 * (1 - δ) ^ (-θ)) := min_le_right _ _
      have hpos : 0 < (1 - δ) ^ (-θ) := Real.rpow_pos_of_pos (by linarith) _
      calc ε₁ * (1 - δ) ^ (-θ)
          ≤ (ε₀ / (6 * (1 - δ) ^ (-θ))) * (1 - δ) ^ (-θ) :=
            mul_le_mul_of_nonneg_right hle hpos.le
        _ = ε₀ / 6 := by field_simp [hpos.ne']
    linarith
  have hQ_nn : 0 ≤ Q (δ * t) :=
    intervalIntegral.integral_nonneg (mul_nonneg hδ0.le ht_pos.le) fun u hu ↦ hq_nn u hu.1
  have h_Q_eq : (r t * Q (δ * t)) / D t = Q (δ * t) / Q t := by
    dsimp only [D, Q]; field_simp [hQt.ne', hrt.ne']
  have h_Q_lt : Q (δ * t) / Q t < 1 + ε₀ / 6 := by dsimp only [Q]; linarith [(abs_lt.mp hQd).2]
  have h_Q_gt : 1 - ε₀ / 6 < Q (δ * t) / Q t := by dsimp only [Q]; linarith [(abs_lt.mp hQd).1]
  have h_right_nn : 0 ≤ (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / D t := by
    have hle : (1 - δ) * t ≤ t := by nlinarith
    exact div_nonneg (intervalIntegral.integral_nonneg hle fun u hu ↦
      mul_nonneg (hr_nn _ (by linarith [hu.2]))
        (hq_nn _ (by linarith [hu.1, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) ht_pos.le]))) hDt.le
  have h_mid_nn : 0 ≤ (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / D t :=
    div_nonneg (convolution_mid_nonneg hr_nn hq_nn hδ0.le hδ1.le ht_pos.le) hDt.le
  have h_upper : (∫ u in (0 : ℝ)..t, r (t - u) * q u) / D t < 1 + ε₀ := by
    rw [h_split, add_div, add_div]
    have hl_div : (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / D t ≤
        (1 + ε₁) * (1 - δ) ^ (-θ) * (Q (δ * t) / Q t) := by
      rw [← h_Q_eq, ← mul_div_assoc]; dsimp only [Q]; exact div_le_div_of_nonneg_right hl_hi hDt.le
    have h1 : (1 + ε₁) * (1 - δ) ^ (-θ) * (Q (δ * t) / Q t) ≤
        (1 + ε₀ / 3) * (1 + ε₀ / 6) :=
      mul_le_mul h_cap.le h_Q_lt.le (div_nonneg hQ_nn hQt.le) (by positivity)
    have h2 : (1 + ε₀ / 3) * (1 + ε₀ / 6) + ε₀ / 6 + ε₀ / 6 < 1 + ε₀ := by nlinarith [hε₀, hε₀_le1]
    linarith [(abs_lt.mp h_right_abs).2, (abs_lt.mp h_mid_abs).2]
  have h_lower : 1 - ε₀ < (∫ u in (0 : ℝ)..t, r (t - u) * q u) / D t := by
    have hε₁_le : ε₁ ≤ ε₀ / 6 := min_le_left _ _
    rw [h_split, add_div, add_div]
    have hl_div : (1 - ε₁) * (Q (δ * t) / Q t) ≤
        (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / D t := by
      rw [← h_Q_eq, ← mul_div_assoc]; dsimp only [Q]; exact div_le_div_of_nonneg_right hl_lo hDt.le
    have h1 : (1 - ε₀ / 6) * (1 - ε₀ / 6) ≤ (1 - ε₁) * (Q (δ * t) / Q t) :=
      mul_le_mul (by linarith) h_Q_gt.le (by linarith [hε₀_le1]) (by linarith)
    linarith [h_right_nn, h_mid_nn, show 1 - ε₀ < (1 - ε₀ / 6) * (1 - ε₀ / 6) by nlinarith [hε₀]]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Karamata convolution asymptotic in the Beta-integral regime $0 < \theta < 1, 0 < \eta < 1$:
$$\int_0^t r(t - u) q(u)\,\mathrm{d}u \sim t r(t) q(t) \mathrm{B}(1 - \eta, 1 - \theta)
\qquad (t \to +\infty).$$ -/
theorem convolution_isEquivalent_of_lt_one_lt_one {r q : ℝ → ℝ} {θ η : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hq_meas : Measurable q) (hq_loc : LocallyIntegrableOn q (Ici 0) volume)
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hq : IsRegularlyVarying q (-η)) :
    (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * q u) ~[atTop]
      (fun t ↦ t * r t * q t * ProbabilityTheory.beta (1 - η) (1 - θ)) := by
  let a : ℝ := 1 - η
  let b : ℝ := 1 - θ
  have ha : 0 < a := sub_pos.mpr hη1
  have hb : 0 < b := sub_pos.mpr hθ1
  let B : ℝ := ProbabilityTheory.beta a b
  have hB_pos : 0 < B := ProbabilityTheory.beta_pos ha hb
  let f : ℝ → ℝ := fun v ↦ v ^ (a - 1) * (1 - v) ^ (b - 1)
  have hf_int : IntervalIntegrable f volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
      (mem_Icc.2 ⟨le_rfl, zero_le_one⟩) (mem_Icc.2 ⟨zero_le_one, le_rfl⟩)
  have hf_eval : ∫ v in (0 : ℝ)..1, f v = B :=
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb
  have h_tendsto_delta : Tendsto
      (fun δ : ℝ ↦ 2 ^ (1 + θ) * (δ ^ a / a) + 2 ^ (1 + η) * (δ ^ b / b) +
        |(∫ v in δ..(1 - δ), f v) - B|)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦ 2 ^ (1 + θ) * (δ ^ a / a)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ δ ^ a) 0 :=
        continuous_id.continuousAt.rpow_const (Or.inr ha.le)
      have h0 : Tendsto (fun δ : ℝ ↦ 2 ^ (1 + θ) * (δ ^ a / a)) (𝓝 0)
          (𝓝 (2 ^ (1 + θ) * (0 ^ a / a))) :=
        ((hc.tendsto.div_const a).const_mul _)
      rw [Real.zero_rpow ha.ne', zero_div, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ ↦ 2 ^ (1 + η) * (δ ^ b / b)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ δ ^ b) 0 :=
        continuous_id.continuousAt.rpow_const (Or.inr hb.le)
      have h0 : Tendsto (fun δ : ℝ ↦ 2 ^ (1 + η) * (δ ^ b / b)) (𝓝 0)
          (𝓝 (2 ^ (1 + η) * (0 ^ b / b))) :=
        ((hc.tendsto.div_const b).const_mul _)
      rw [Real.zero_rpow hb.ne', zero_div, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun δ : ℝ ↦ |(∫ v in δ..(1 - δ), f v) - B|) (𝓝[>] 0) (𝓝 0) := by
      let G : ℝ → ℝ := fun x ↦ ∫ v in (0 : ℝ)..x, f v
      have hG_cont : ContinuousOn G (Icc 0 1) :=
        (intervalIntegral.continuousOn_primitive_interval (by
          rw [uIcc_of_le zero_le_one]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hf_int)).mono
          Icc_subset_uIcc
      have hG0 : G 0 = 0 := intervalIntegral.integral_same
      have hG1 : G 1 = B := hf_eval
      have h_eq : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
          ∫ v in δ..(1 - δ), f v = G (1 - δ) - G δ := fun δ hδ ↦ by
        have hsub1 : uIcc 0 δ ⊆ uIcc 0 1 :=
          uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨hδ.1.le, by linarith [hδ.2]⟩)
        have hsub2 : uIcc δ (1 - δ) ⊆ uIcc 0 (1 - δ) :=
          uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨hδ.1.le, by linarith [hδ.2]⟩)
        have hsub3 : uIcc 0 (1 - δ) ⊆ uIcc 0 1 :=
          uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨by linarith [hδ.2], by linarith [hδ.1]⟩)
        have h_add := intervalIntegral.integral_add_adjacent_intervals
          (hf_int.mono_set hsub1) (hf_int.mono_set (hsub2.trans hsub3))
        dsimp only [G]; linarith
      have h_sub_lim : Tendsto (fun δ : ℝ ↦ G (1 - δ) - G δ) (𝓝[>] 0) (𝓝 (B - 0)) := by
        have h_right_lim : Tendsto (fun δ : ℝ ↦ G (1 - δ)) (𝓝[>] 0) (𝓝 B) := by
          rw [← hG1]
          refine (hG_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp ?_
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc0 : Tendsto (fun δ : ℝ ↦ 1 - δ) (𝓝[>] 0) (𝓝 (1 - 0)) :=
              (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            rw [sub_zero] at hc0; exact hc0
          · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
            exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
        have h_left_lim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
          have h_nhds_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := fun s hs ↦ by
            obtain ⟨u, hu_open, hu0, hus⟩ := mem_nhdsWithin.mp hs
            exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (hu_open.mem_nhds hu0))
              (Ioo_mem_nhdsGT zero_lt_one)) fun x hx ↦ hus ⟨hx.1, Ioo_subset_Icc_self hx.2⟩
          have h0 := (hG_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left h_nhds_le
          rwa [hG0] at h0
        exact h_right_lim.sub h_left_lim
      rw [sub_zero] at h_sub_lim
      have h_abs := (h_sub_lim.sub_const B).abs
      rw [sub_self, abs_zero] at h_abs
      refine h_abs.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
      rw [h_eq δ hδ]
    simpa using (h1.add h2).add h3
  refine isEquivalent_of_tendsto_one ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨d, hd0, hd⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp h_tendsto_delta (ε * B / 3) (by positivity)
  let δ : ℝ := min (d / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (half_pos hd0) (by norm_num)
  have hδ1 : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_small := hd hδ0 (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact (min_le_left _ _).trans_lt (half_lt_self hd0))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hδ_small
  have h_left := eventually_left_convolution_bounds hθ0 hr_meas hr_loc hr hq_anti hq_nn
    hδ0 hδ1 zero_lt_one
  have h_right := eventually_right_convolution_bounds hη0 hr_meas hr_loc hr_nn hq_meas hq_anti
    hq_nn hq hδ0 hδ1 zero_lt_one
  have h_mid := tendsto_middle_convolution_div hr_meas hr hq_meas hq hδ0 hδ1
  have h_Q_div := tendsto_primitive_scaled_div_of_lt_one hη1 hq_loc hq hδ0
  have h_R_div := tendsto_primitive_scaled_div_of_lt_one hθ1 hr_loc hr hδ0
  let R : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, r u
  let Q : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, q u
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    hr.1.and <| hq.1.and <| h_left.and <| h_right.and <|
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp h_mid (ε * B / 3) (by positivity))).and <|
    (eventually_atTop.mpr
      (Metric.tendsto_atTop.mp h_Q_div (ε * B / (12 * 2 ^ (1 + θ))) (by positivity))).and
    (eventually_atTop.mpr
      (Metric.tendsto_atTop.mp h_R_div (ε * B / (12 * 2 ^ (1 + η))) (by positivity)))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht_pos, hrt, hqt, ⟨hl_lo, hl_hi⟩, ⟨hr_lo, hr_hi⟩, hmd, hQd, hRd⟩ := hT t ht
  have hden_pos : 0 < t * r t * q t := mul_pos (mul_pos ht_pos hrt) hqt
  have h_split := convolution_split_delta hr_meas hr_loc hq_anti hq_nn hδ0.le hδ1.le ht_pos.le
  rw [Real.dist_eq] at hmd hQd hRd ⊢
  have h_pow_θ : (1 - δ) ^ (-θ) ≤ 2 ^ θ := by
    have h2 : (2 : ℝ) ^ θ = (2⁻¹ : ℝ) ^ (-θ) := by
      rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    rw [h2]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (neg_nonpos.mpr hθ0.le)
  have h_pow_η : (1 - δ) ^ (-η) ≤ 2 ^ η := by
    have h2 : (2 : ℝ) ^ η = (2⁻¹ : ℝ) ^ (-η) := by
      rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    rw [h2]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (neg_nonpos.mpr hη0.le)
  have hQ_nn : 0 ≤ Q (δ * t) :=
    intervalIntegral.integral_nonneg (mul_nonneg hδ0.le ht_pos.le) fun u hu ↦ hq_nn u hu.1
  have hR_nn : 0 ≤ R (δ * t) :=
    intervalIntegral.integral_nonneg (mul_nonneg hδ0.le ht_pos.le) fun u hu ↦ hr_nn u hu.1
  have h_left_nn : 0 ≤ (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / (t * r t * q t) :=
    div_nonneg (intervalIntegral.integral_nonneg (mul_nonneg hδ0.le ht_pos.le) fun u hu ↦
      mul_nonneg (hr_nn _
        (by linarith [hu.2, mul_le_of_le_one_left ht_pos.le (by linarith : δ ≤ 1)]))
        (hq_nn _ hu.1)) hden_pos.le
  have h_right_nn : 0 ≤ (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / (t * r t * q t) := by
    have hle : (1 - δ) * t ≤ t := by nlinarith
    exact div_nonneg (intervalIntegral.integral_nonneg hle fun u hu ↦
      mul_nonneg (hr_nn _ (by linarith [hu.2]))
        (hq_nn _ (by linarith [hu.1, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) ht_pos.le])))
      hden_pos.le
  have h_left_lt : (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / (t * r t * q t) <
      2 ^ (1 + θ) * (δ ^ a / a) + ε * B / 6 := by
    have h2θ : (1 + 1) * (1 - δ) ^ (-θ) ≤ 2 ^ (1 + θ) := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; linarith
    have h1 : (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / (t * r t * q t) ≤
        2 ^ (1 + θ) * (Q (δ * t) / (t * q t)) := by
      have h_eq : 2 ^ (1 + θ) * (Q (δ * t) / (t * q t)) =
          (2 ^ (1 + θ) * (r t * Q (δ * t))) / (t * r t * q t) := by
        dsimp only [Q]; field_simp [ht_pos.ne', hrt.ne', hqt.ne']
      rw [h_eq]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      exact hl_hi.trans (mul_le_mul_of_nonneg_right h2θ (mul_nonneg hrt.le hQ_nn))
    have h2 : Q (δ * t) / (t * q t) < δ ^ a / a + ε * B / (12 * 2 ^ (1 + θ)) := by
      dsimp only [Q, a]; linarith [(abs_lt.mp hQd).2]
    have h2pos : (0 : ℝ) < 2 ^ (1 + θ) := Real.rpow_pos_of_pos two_pos _
    calc (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / (t * r t * q t)
        ≤ 2 ^ (1 + θ) * (Q (δ * t) / (t * q t)) := h1
      _ < 2 ^ (1 + θ) * (δ ^ a / a + ε * B / (12 * 2 ^ (1 + θ))) :=
          mul_lt_mul_of_pos_left h2 h2pos
      _ = 2 ^ (1 + θ) * (δ ^ a / a) + ε * B / 12 := by field_simp [h2pos.ne']
      _ < 2 ^ (1 + θ) * (δ ^ a / a) + ε * B / 6 := by linarith [mul_pos hε hB_pos]
  have h_right_lt : (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / (t * r t * q t) <
      2 ^ (1 + η) * (δ ^ b / b) + ε * B / 6 := by
    have h2η : (1 + 1) * (1 - δ) ^ (-η) ≤ 2 ^ (1 + η) := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; linarith
    have h1 : (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / (t * r t * q t) ≤
        2 ^ (1 + η) * (R (δ * t) / (t * r t)) := by
      have h_eq : 2 ^ (1 + η) * (R (δ * t) / (t * r t)) =
          (2 ^ (1 + η) * (q t * R (δ * t))) / (t * r t * q t) := by
        dsimp only [R]; field_simp [ht_pos.ne', hrt.ne', hqt.ne']
      rw [h_eq]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      exact hr_hi.trans (mul_le_mul_of_nonneg_right h2η (mul_nonneg hqt.le hR_nn))
    have h2 : R (δ * t) / (t * r t) < δ ^ b / b + ε * B / (12 * 2 ^ (1 + η)) := by
      dsimp only [R, b]; linarith [(abs_lt.mp hRd).2]
    have h2pos : (0 : ℝ) < 2 ^ (1 + η) := Real.rpow_pos_of_pos two_pos _
    calc (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / (t * r t * q t)
        ≤ 2 ^ (1 + η) * (R (δ * t) / (t * r t)) := h1
      _ < 2 ^ (1 + η) * (δ ^ b / b + ε * B / (12 * 2 ^ (1 + η))) :=
          mul_lt_mul_of_pos_left h2 h2pos
      _ = 2 ^ (1 + η) * (δ ^ b / b) + ε * B / 12 := by field_simp [h2pos.ne']
      _ < 2 ^ (1 + η) * (δ ^ b / b) + ε * B / 6 := by linarith [mul_pos hε hB_pos]
  have h_mid_eq_f : ∫ v in δ..(1 - δ), (1 - v) ^ (-θ) * v ^ (-η) = ∫ v in δ..(1 - δ), f v := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v _ ↦ ?_)
    dsimp only [f, a, b]; rw [show 1 - η - 1 = -η by ring, show 1 - θ - 1 = -θ by ring, mul_comm]
  rw [h_mid_eq_f] at hmd
  have h_total_dist : |(∫ u in (0 : ℝ)..t, r (t - u) * q u) / (t * r t * q t) - B| < ε * B := by
    rw [h_split, add_div, add_div]
    have h_tri :
        |(∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / (t * r t * q t) +
          (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t) +
          (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / (t * r t * q t) - B| ≤
        (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / (t * r t * q t) +
        (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / (t * r t * q t) +
        |(∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t) -
          ∫ v in δ..(1 - δ), f v| +
        |(∫ v in δ..(1 - δ), f v) - B| := by
      calc |(∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / (t * r t * q t) +
            (∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t) +
            (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / (t * r t * q t) - B|
          = |((∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / (t * r t * q t) +
              (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / (t * r t * q t)) +
              (((∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t) -
                ∫ v in δ..(1 - δ), f v) + ((∫ v in δ..(1 - δ), f v) - B))| := by
              congr 1; ring
        _ ≤ |(∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / (t * r t * q t) +
              (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / (t * r t * q t)| +
              |((∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t) -
                ∫ v in δ..(1 - δ), f v) + ((∫ v in δ..(1 - δ), f v) - B)| :=
              abs_add_le _ _
        _ ≤ (|(∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / (t * r t * q t)| +
              |(∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / (t * r t * q t)|) +
              (|(∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t) -
                ∫ v in δ..(1 - δ), f v| + |(∫ v in δ..(1 - δ), f v) - B|) :=
              add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ = (∫ u in (0 : ℝ)..(δ * t), r (t - u) * q u) / (t * r t * q t) +
              (∫ u in ((1 - δ) * t)..t, r (t - u) * q u) / (t * r t * q t) +
              |(∫ u in (δ * t)..((1 - δ) * t), r (t - u) * q u) / (t * r t * q t) -
                ∫ v in δ..(1 - δ), f v| +
              |(∫ v in δ..(1 - δ), f v) - B| := by
              rw [abs_of_nonneg h_left_nn, abs_of_nonneg h_right_nn]; ring
    linarith
  have h_ratio_eq : (∫ u in (0 : ℝ)..t, r (t - u) * q u) / (t * r t * q t * B) - 1 =
      ((∫ u in (0 : ℝ)..t, r (t - u) * q u) / (t * r t * q t) - B) / B := by
    field_simp [hB_pos.ne']
  dsimp only [Pi.div_apply]
  rw [h_ratio_eq, abs_div, abs_of_pos hB_pos, div_lt_iff₀ hB_pos]
  exact h_total_dist

/-- Beta-reflection specialization of `convolution_isEquivalent_of_lt_one_lt_one` when
$\theta + \eta = 1$:
$$\int_0^t r(t - u) q(u)\,\mathrm{d}u \sim \frac{\pi}{\sin(\pi \theta)} t r(t) q(t)
\qquad (t \to +\infty).$$ -/
theorem convolution_isEquivalent_of_add_eq_one {r q : ℝ → ℝ} {θ η : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη0 : 0 < η) (hη1 : η < 1) (hsum : θ + η = 1)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hq_meas : Measurable q) (hq_loc : LocallyIntegrableOn q (Ici 0) volume)
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hq : IsRegularlyVarying q (-η)) :
    (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * q u) ~[atTop]
      (fun t ↦ (Real.pi / Real.sin (Real.pi * θ)) * (t * r t * q t)) := by
  have h_eq := convolution_isEquivalent_of_lt_one_lt_one hθ0 hθ1 hη0 hη1
    hr_meas hr_loc hr_nn hr hq_meas hq_loc hq_anti hq_nn hq
  have h1η : 1 - η = θ := by linarith
  have h1θ : 1 - θ = 1 - θ := rfl
  refine h_eq.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
  rw [h1η, ProbabilityTheory.beta_comm, beta_one_sub_eq_pi_div_sin hθ0 hθ1]
  ring

/-! ### 4. Measurability-Free `_of_antitone` Companion Theorems -/

private lemma intervalIntegral_congr_nonneg {f g : ℝ → ℝ}
    (hfg : ∀ u ≥ 0, f u = g u) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, f u = ∫ u in (0 : ℝ)..t, g u := by
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
  rw [uIoc_of_le ht] at hu
  exact hfg u hu.1.le

private lemma convolution_congr_nonneg {r q q' : ℝ → ℝ}
    (hq_eq : ∀ u ≥ 0, q' u = q u) :
    (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * q u) =ᶠ[atTop]
      (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * q' u) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact intervalIntegral_congr_nonneg (fun u hu ↦ by rw [hq_eq u hu]) ht

/-- Measurability-free companion to `convolution_isEquivalent_of_ge_one_ge_one` assuming only
monotonicity and non-negativity of $q$ on $[0, \infty)$. -/
theorem convolution_isEquivalent_of_ge_one_ge_one_of_antitone {r q : ℝ → ℝ} {θ η : ℝ}
    (hθ : 1 ≤ θ) (hη : 1 ≤ η)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hq : IsRegularlyVarying q (-η)) :
    (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * q u) ~[atTop]
      (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * q t + (∫ u in (0 : ℝ)..t, q u) * r t) := by
  obtain ⟨q', hq'_meas, hq'_loc, hq'_anti, hq'_nn, hq'_eq⟩ :=
    antitoneOn_extend_measurable hq_anti hq_nn
  have hq' : IsRegularlyVarying q' (-η) :=
    hq.congr ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ (hq'_eq u hu).symm)
  have h_main := convolution_isEquivalent_of_ge_one_ge_one hθ hη
    hr_meas hr_loc hr_nn hr hq'_meas hq'_loc hq'_anti hq'_nn hq'
  refine (EventuallyEq.isEquivalent (convolution_congr_nonneg hq'_eq)).trans
    (h_main.trans (EventuallyEq.isEquivalent ?_))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hq'_eq t ht, intervalIntegral_congr_nonneg hq'_eq ht]

/-- Measurability-free companion to `convolution_isEquivalent_of_ge_one_lt_one` assuming only
monotonicity and non-negativity of $q$ on $[0, \infty)$. -/
theorem convolution_isEquivalent_of_ge_one_lt_one_of_antitone {r q : ℝ → ℝ} {θ η : ℝ}
    (hθ : 1 ≤ θ) (hη0 : 0 < η) (hη1 : η < 1)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hq : IsRegularlyVarying q (-η)) :
    (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * q u) ~[atTop]
      (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * q t) := by
  obtain ⟨q', hq'_meas, hq'_loc, hq'_anti, hq'_nn, hq'_eq⟩ :=
    antitoneOn_extend_measurable hq_anti hq_nn
  have hq' : IsRegularlyVarying q' (-η) :=
    hq.congr ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ (hq'_eq u hu).symm)
  have h_main := convolution_isEquivalent_of_ge_one_lt_one hθ hη0 hη1
    hr_meas hr_loc hr_nn hr hq'_meas hq'_loc hq'_anti hq'_nn hq'
  refine (EventuallyEq.isEquivalent (convolution_congr_nonneg hq'_eq)).trans
    (h_main.trans (EventuallyEq.isEquivalent ?_))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hq'_eq t ht]

/-- Measurability-free companion to `convolution_isEquivalent_of_lt_one_ge_one` assuming only
monotonicity and non-negativity of $q$ on $[0, \infty)$. -/
theorem convolution_isEquivalent_of_lt_one_ge_one_of_antitone {r q : ℝ → ℝ} {θ η : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 1 ≤ η)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hq : IsRegularlyVarying q (-η)) :
    (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * q u) ~[atTop]
      (fun t ↦ r t * ∫ u in (0 : ℝ)..t, q u) := by
  obtain ⟨q', hq'_meas, hq'_loc, hq'_anti, hq'_nn, hq'_eq⟩ :=
    antitoneOn_extend_measurable hq_anti hq_nn
  have hq' : IsRegularlyVarying q' (-η) :=
    hq.congr ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ (hq'_eq u hu).symm)
  have h_main := convolution_isEquivalent_of_lt_one_ge_one hθ0 hθ1 hη
    hr_meas hr_loc hr_nn hr hq'_meas hq'_loc hq'_anti hq'_nn hq'
  refine (EventuallyEq.isEquivalent (convolution_congr_nonneg hq'_eq)).trans
    (h_main.trans (EventuallyEq.isEquivalent ?_))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [intervalIntegral_congr_nonneg hq'_eq ht]

/-- Measurability-free companion to `convolution_isEquivalent_of_lt_one_lt_one` assuming only
monotonicity and non-negativity of $q$ on $[0, \infty)$. -/
theorem convolution_isEquivalent_of_lt_one_lt_one_of_antitone {r q : ℝ → ℝ} {θ η : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr : IsRegularlyVarying r (-θ))
    (hq_anti : AntitoneOn q (Ici 0)) (hq_nn : ∀ u ≥ 0, 0 ≤ q u)
    (hq : IsRegularlyVarying q (-η)) :
    (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * q u) ~[atTop]
      (fun t ↦ t * r t * q t * ProbabilityTheory.beta (1 - η) (1 - θ)) := by
  obtain ⟨q', hq'_meas, hq'_loc, hq'_anti, hq'_nn, hq'_eq⟩ :=
    antitoneOn_extend_measurable hq_anti hq_nn
  have hq' : IsRegularlyVarying q' (-η) :=
    hq.congr ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ (hq'_eq u hu).symm)
  have h_main := convolution_isEquivalent_of_lt_one_lt_one hθ0 hθ1 hη0 hη1
    hr_meas hr_loc hr_nn hr hq'_meas hq'_loc hq'_anti hq'_nn hq'
  refine (EventuallyEq.isEquivalent (convolution_congr_nonneg hq'_eq)).trans
    (h_main.trans (EventuallyEq.isEquivalent ?_))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hq'_eq t ht]

end Asymptotics
