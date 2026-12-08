module

public import PaperLib.Probability.RandomMatrixUniversality.SpectralEdgeBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Optimal Kolmogorov--Smirnov Bound via Stieltjes Rectangle Inversion

This file proves the optimal Kolmogorov--Smirnov bound (`exists_N0_kolmogorov_bound`) between
the empirical spectral distribution of a Wigner matrix and the semicircle law:
1. Exact 4-edge `arctan` rectangle identity (`integral_arctan_sub_eq_boundary`) expressing
   `∫ t, (arctan ((E - t) / η) - arctan ((-4 - t) / η)) ∂μ` as the sum of one horizontal
   `Im m_μ` integral at height `y = 1` and two vertical `Re m_μ` integrals on `[η, 1]`.
2. Pointwise `arctan`-to-CDF comparison dominated by a dyadic sum of Poisson kernels, giving a
   quantitative Kolmogorov--Smirnov bound (`semicircleKolmogorovDist_le_of_resolvent_bound`)
   from a uniform averaged local law on `[-4, 4] × [η, 14]`.
3. Union-bound discretization of the averaged local law
   (`isAsymptoticallyDominated_averaged_local_law`) on an `N^(-3)`-mesh over
   `[-4, 4] × [N^(-1 + δ), 14]` (`exists_N0_uniform_averaged_rect`), combined with the spectral
   edge bound (`exists_N0_spectral_edge_bound`), to obtain `exists_N0_kolmogorov_bound`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Exact 4-edge `arctan` rectangle identity and Kolmogorov bound -/

section ArctanRectangle

/-- Real part of the real resolvent kernel `(t - z)⁻¹`. -/
private lemma re_resolvent_real (z : ℂ) (t : ℝ) :
    (resolvent (R := ℝ) z t).re = (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2) := by
  simp [resolvent, Ring.inverse_eq_inv', Complex.inv_re, Complex.normSq_apply, sq]

/-- Real part of the resolvent transform of a finite measure off the real axis. -/
theorem re_resolventTransform {μ : Measure ℝ} [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    (resolventTransform μ z).re =
      ∫ t, (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2) ∂μ := by
  simpa only [resolventTransform_apply, RCLike.re_eq_complex_re, re_resolvent_real] using
    (integral_re (integrable_resolvent_of_im_ne_zero (μ := μ) hz)).symm

/-- Vertical-segment integral of `Re m_μ(c + i y)` from `η` to `1`:
`∫_η^1 Re m_μ(c + i y) dy = ∫ (arctan (c - t) - arctan ((c - t) / η)) dμ(t)`. -/
theorem intervalIntegral_re_resolventTransform {μ : Measure ℝ} [IsFiniteMeasure μ]
    (c : ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∫ y in η..1, (resolventTransform μ ((c : ℂ) + (y : ℂ) * Complex.I)).re =
      ∫ t, (Real.arctan (c - t) - Real.arctan ((c - t) / η)) ∂μ := by
  have hre : ∀ y ∈ uIoc η 1,
      (resolventTransform μ ((c : ℂ) + (y : ℂ) * Complex.I)).re =
        ∫ t, (t - c) / ((t - c) ^ 2 + y ^ 2) ∂μ := by
    intro y hy
    rw [Set.uIoc_of_le hη1] at hy
    have hy_pos : 0 < y := hη.trans hy.1
    rw [re_resolventTransform (by simp [hy_pos.ne'])]
    simp
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ hre y hy)]
  have hpos : ∀ y ∈ uIoc η 1, ∀ t : ℝ, 0 < (t - c) ^ 2 + y ^ 2 := by
    intro y hy t
    rw [Set.uIoc_of_le hη1] at hy
    have hy_pos : 0 < y := hη.trans hy.1
    positivity
  have hswap : ∫ y in η..1, ∫ t, (t - c) / ((t - c) ^ 2 + y ^ 2) ∂μ =
      ∫ t, (∫ y in η..1, (t - c) / ((t - c) ^ 2 + y ^ 2)) ∂μ := by
    rw [intervalIntegral_integral_swap]
    have : IsFiniteMeasure (volume.restrict (uIoc η 1)) := isFiniteMeasure_restrict.2
      (ne_top_of_le_ne_top isCompact_uIcc.measure_lt_top.ne (measure_mono uIoc_subset_uIcc))
    refine Integrable.of_bound ?_ η⁻¹ ?_
    · have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 - c) / ((p.2 - c) ^ 2 + p.1 ^ 2))
          (uIoc η 1 ×ˢ Set.univ) := by
        refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
        rintro ⟨y, t⟩ ⟨hy, _⟩
        exact (hpos y hy t).ne'
      have hmeas : MeasurableSet (uIoc η 1 ×ˢ (Set.univ : Set ℝ)) :=
        measurableSet_uIoc.prod MeasurableSet.univ
      have hprod : (volume.restrict (uIoc η 1)).prod μ =
          (volume.prod μ).restrict (uIoc η 1 ×ˢ Set.univ) := by
        rw [Measure.restrict_prod_eq_prod_univ]
      rw [hprod]
      exact (hcont.aestronglyMeasurable hmeas)
    · have hprod : (volume.restrict (uIoc η 1)).prod μ =
          (volume.prod μ).restrict (uIoc η 1 ×ˢ Set.univ) := by
        rw [Measure.restrict_prod_eq_prod_univ]
      rw [hprod]
      filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod MeasurableSet.univ)] with p hp
      rcases p with ⟨y, t⟩
      have hy_mem : y ∈ uIoc η 1 := hp.1
      rw [Set.uIoc_of_le hη1] at hy_mem
      have hy_pos : 0 < y := hη.trans hy_mem.1
      have hden : 0 < (t - c) ^ 2 + y ^ 2 := by positivity
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_div, abs_of_pos hden]
      have h2 : 2 * |t - c| * y ≤ (t - c) ^ 2 + y ^ 2 := by
        have hsq : 0 ≤ (|t - c| - y) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (t - c)]
      have hle_y : |t - c| / ((t - c) ^ 2 + y ^ 2) ≤ y⁻¹ := by
        rw [div_le_iff₀ hden, inv_mul_eq_div, le_div_iff₀ hy_pos]
        nlinarith [abs_nonneg (t - c)]
      exact hle_y.trans (inv_anti₀ hη hy_mem.1.le)
  rw [hswap]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hderiv : ∀ y ∈ uIcc η 1,
      HasDerivAt (fun s ↦ Real.arctan ((c - t) / s)) ((t - c) / ((t - c) ^ 2 + y ^ 2)) y := by
    intro y hy
    rw [Set.uIcc_of_le hη1] at hy
    have hy_pos : 0 < y := hη.trans_le hy.1
    have h1 := ((hasDerivAt_const y (c - t)).div (hasDerivAt_id y) hy_pos.ne').arctan
    refine h1.congr_deriv ?_
    simp only [Pi.div_apply, id_eq]
    have hden : (t - c) ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hy_pos.ne', hden]
    ring
  have hint : IntervalIntegrable (fun y ↦ (t - c) / ((t - c) ^ 2 + y ^ 2)) volume η 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun y hy ↦ ?_
    rw [Set.uIcc_of_le hη1] at hy
    have hy_pos : 0 < y := hη.trans_le hy.1
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa only [div_one] using hftc

/-- Exact 4-edge `arctan` rectangle identity for any finite measure `μ` on `ℝ`, `E : ℝ`, and
`0 < η ≤ 1`. -/
theorem integral_arctan_sub_eq_boundary {μ : Measure ℝ} [IsFiniteMeasure μ]
    (E : ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∫ t, (Real.arctan ((E - t) / η) - Real.arctan ((-4 - t) / η)) ∂μ =
      (∫ x in (-4 : ℝ)..E, (resolventTransform μ ((x : ℂ) + (1 : ℂ) * Complex.I)).im) -
      (∫ y in η..1, (resolventTransform μ ((E : ℂ) + (y : ℂ) * Complex.I)).re) +
      (∫ y in η..1, (resolventTransform μ ((-4 : ℂ) + (y : ℂ) * Complex.I)).re) := by
  have htop := intervalIntegral_im_resolventTransform (μ := μ) (-4) E 1
  simp only [Complex.ofReal_one, div_one] at htop
  have hleft := intervalIntegral_re_resolventTransform (μ := μ) (-4) hη hη1
  simp only [Complex.ofReal_neg, Complex.ofReal_ofNat] at hleft
  rw [htop, intervalIntegral_re_resolventTransform E hη hη1, hleft]
  have hint1 : Integrable (fun t ↦ Real.arctan (E - t) - Real.arctan (-4 - t)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) Real.pi
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.arctan_lt_pi_div_two (E - t),
          Real.neg_pi_div_two_lt_arctan (E - t), Real.arctan_lt_pi_div_two (-4 - t),
          Real.neg_pi_div_two_lt_arctan (-4 - t)])
  have hint2 : Integrable (fun t ↦ Real.arctan (E - t) - Real.arctan ((E - t) / η)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) Real.pi
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.arctan_lt_pi_div_two (E - t),
          Real.neg_pi_div_two_lt_arctan (E - t), Real.arctan_lt_pi_div_two ((E - t) / η),
          Real.neg_pi_div_two_lt_arctan ((E - t) / η)])
  have hint3 : Integrable (fun t ↦ Real.arctan (-4 - t) - Real.arctan ((-4 - t) / η)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) Real.pi
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.arctan_lt_pi_div_two (-4 - t),
          Real.neg_pi_div_two_lt_arctan (-4 - t), Real.arctan_lt_pi_div_two ((-4 - t) / η),
          Real.neg_pi_div_two_lt_arctan ((-4 - t) / η)])
  have hint12 : Integrable (fun t ↦
      Real.arctan (E - t) - Real.arctan (-4 - t) -
        (Real.arctan (E - t) - Real.arctan ((E - t) / η))) μ := hint1.sub hint2
  rw [← integral_sub hint1 hint2, ← integral_add hint12 hint3]
  refine integral_congr_ae (ae_of_all _ fun t ↦ by ring)

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hmono : MonotoneOn (fun s : ℝ ↦ s - Real.arctan s) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Continuous.continuousOn (by fun_prop))
      (fun s _ ↦
        ((hasDerivAt_id s).sub (Real.hasDerivAt_arctan s)).differentiableAt.differentiableWithinAt)
      fun s _ ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ s - Real.arctan s) (1 - 1 / (1 + s ^ 2)) s :=
          (hasDerivAt_id s).sub (Real.hasDerivAt_arctan s)
        rw [hd.deriv, one_div]
        have h1 : (1 : ℝ) ≤ 1 + s ^ 2 := by nlinarith
        have hinv : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        linarith
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [Real.arctan_zero, sub_zero] at h0
  linarith

/-- Pointwise comparison between the smoothed `arctan` kernel and the indicator `1_{t ≤ E}` for
`t, E ∈ [-3, 3]` and `0 < η ≤ 1`. -/
private lemma abs_arctan_kernel_sub_indicator_le {t E η : ℝ}
    (ht : t ∈ Set.Icc (-3 : ℝ) 3) (hη : 0 < η) :
    |Real.pi⁻¹ * (Real.arctan ((E - t) / η) - Real.arctan ((-4 - t) / η)) -
      (Set.Iic E).indicator (1 : ℝ → ℝ) t| ≤
      η + η / (|t - E| + η) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ge2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  -- Left endpoint `-4 - t ≤ -1`: `arctan ((-4 - t) / η) = -π/2 + r₁` with `0 ≤ r₁ ≤ η`
  have ht4_pos : 0 < t + 4 := by linarith [ht.1]
  have ht4_ge1 : 1 ≤ t + 4 := by linarith [ht.1]
  let r₁ : ℝ := Real.arctan (η / (t + 4))
  have hr₁_nn : 0 ≤ r₁ := Real.arctan_nonneg.mpr (by positivity)
  have hr₁_le : r₁ ≤ η :=
    (arctan_le_self_of_nonneg (by positivity)).trans (div_le_self hη.le ht4_ge1)
  have hleft : Real.arctan ((-4 - t) / η) = -(Real.pi / 2) + r₁ := by
    have heq : (-4 - t) / η = -((t + 4) / η) := by ring
    rw [heq, Real.arctan_neg]
    have hinv := Real.arctan_inv_of_pos (div_pos ht4_pos hη)
    rw [inv_div] at hinv
    dsimp only [r₁]
    linarith
  -- Right endpoint error bound: for any `d ≥ 0`, `(π / 2 - arctan (d / η)) / π ≤ η / (d + η)`
  have htail (d : ℝ) (hd : 0 ≤ d) :
      (Real.pi / 2 - Real.arctan (d / η)) / Real.pi ≤ η / (d + η) := by
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · rw [zero_div, Real.arctan_zero, sub_zero, zero_add, div_self hη.ne']
      have : Real.pi / 2 / Real.pi = 1 / 2 := by field_simp [hpi.ne']
      linarith
    · have hinv := Real.arctan_inv_of_pos (div_pos hd_pos hη)
      rw [inv_div] at hinv
      have hsub : Real.pi / 2 - Real.arctan (d / η) = Real.arctan (η / d) := by linarith
      rw [hsub]
      by_cases hle : d ≤ η
      · have h1 : Real.arctan (η / d) / Real.pi ≤ 1 / 2 := by
          rw [div_le_iff₀ hpi]
          linarith [Real.arctan_lt_pi_div_two (η / d)]
        have h2 : (1 / 2 : ℝ) ≤ η / (d + η) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        exact h1.trans h2
      · push Not at hle
        have h1 : Real.arctan (η / d) / Real.pi ≤ (η / d) / Real.pi :=
          div_le_div_of_nonneg_right (arctan_le_self_of_nonneg (by positivity)) hpi.le
        have h2 : (η / d) / Real.pi ≤ η / (d + η) := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hpi_ge2, hle]) hη.le
        exact h1.trans h2
  by_cases hte : t ≤ E
  · have hind : (Set.Iic E).indicator (1 : ℝ → ℝ) t = 1 := Set.indicator_of_mem hte 1
    rw [hind, hleft]
    have hd_eq : |t - E| = E - t := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hdiff : Real.pi⁻¹ * (Real.arctan ((E - t) / η) - (-(Real.pi / 2) + r₁)) - 1 =
        -((r₁ / Real.pi) + (Real.pi / 2 - Real.arctan ((E - t) / η)) / Real.pi) := by
      field_simp [hpi.ne']; ring
    rw [hdiff, abs_neg, abs_of_nonneg]
    · have hr₁_div : r₁ / Real.pi ≤ η :=
        (div_le_self hr₁_nn (by linarith [hpi_ge2])).trans hr₁_le
      have h2 := htail (E - t) (by linarith)
      rw [hd_eq]
      linarith
    · have h1 : 0 ≤ Real.pi / 2 - Real.arctan ((E - t) / η) :=
        by linarith [Real.arctan_lt_pi_div_two ((E - t) / η)]
      positivity
  · push Not at hte
    have hind : (Set.Iic E).indicator (1 : ℝ → ℝ) t = 0 :=
      Set.indicator_of_notMem (not_le.mpr hte) 1
    rw [hind, sub_zero, hleft]
    have hd_eq : |t - E| = t - E := abs_of_pos (by linarith)
    have harg : (E - t) / η = -((t - E) / η) := by ring
    rw [harg, Real.arctan_neg]
    have hdiff : Real.pi⁻¹ * (-Real.arctan ((t - E) / η) - (-(Real.pi / 2) + r₁)) =
        (Real.pi / 2 - Real.arctan ((t - E) / η)) / Real.pi - r₁ / Real.pi := by
      field_simp [hpi.ne']; ring
    rw [hdiff]
    have ha_nn : 0 ≤ (Real.pi / 2 - Real.arctan ((t - E) / η)) / Real.pi := by
      have : 0 ≤ Real.pi / 2 - Real.arctan ((t - E) / η) :=
        by linarith [Real.arctan_lt_pi_div_two ((t - E) / η)]
      positivity
    have hb_nn : 0 ≤ r₁ / Real.pi := by positivity
    have h2 := htail (t - E) (by linarith)
    have hr₁_div : r₁ / Real.pi ≤ η :=
      (div_le_self hr₁_nn (by linarith [hpi_ge2])).trans hr₁_le
    rw [hd_eq, abs_le]
    constructor <;> linarith

/-- Pointwise dyadic Poisson domination for `t, E ∈ [-3, 3]`, `0 < η`, and `6 ≤ 2^K * η`. -/
private lemma div_abs_add_le_dyadic_poisson {t E η : ℝ}
    (ht : t ∈ Set.Icc (-3 : ℝ) 3) (hE : E ∈ Set.Icc (-3 : ℝ) 3)
    (hη : 0 < η) {K : ℕ} (hK : 6 ≤ (2 : ℝ) ^ K * η) :
    η / (|t - E| + η) ≤
      4 * η * ∑ j ∈ Finset.range (K + 1),
        ((2 : ℝ) ^ j * η) / ((t - E) ^ 2 + ((2 : ℝ) ^ j * η) ^ 2) := by
  have hterm_nn (j : ℕ) :
      0 ≤ ((2 : ℝ) ^ j * η) / ((t - E) ^ 2 + ((2 : ℝ) ^ j * η) ^ 2) := by positivity
  set d : ℝ := |t - E|
  have hd_nn : 0 ≤ d := abs_nonneg _
  have hd_le6 : d ≤ 6 := abs_le.mpr ⟨by linarith [ht.1, hE.2], by linarith [ht.2, hE.1]⟩
  have hd_leK : d ≤ (2 : ℝ) ^ K * η := hd_le6.trans hK
  by_cases hsmall : d ≤ η
  · have hmem : (0 : ℕ) ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.succ_pos K)
    have hsingle := Finset.single_le_sum (fun j _ ↦ hterm_nn j) hmem
    have h0 : η / (d + η) ≤
        4 * η * (((2 : ℝ) ^ 0 * η) / ((t - E) ^ 2 + ((2 : ℝ) ^ 0 * η) ^ 2)) := by
      simp only [pow_zero, one_mul]
      have hsq : (t - E) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ hd_nn hsmall 2
      have hden_pos : 0 < (t - E) ^ 2 + η ^ 2 := by positivity
      have hlhs : η / (d + η) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hrhs : (1 : ℝ) ≤ 4 * η * (η / ((t - E) ^ 2 + η ^ 2)) := by
        rw [← mul_div_assoc, one_le_div hden_pos]; nlinarith
      exact hlhs.trans hrhs
    exact h0.trans (mul_le_mul_of_nonneg_left hsingle (by positivity))
  · push Not at hsmall
    classical
    have hex : ∃ j : ℕ, d ≤ (2 : ℝ) ^ j * η := ⟨K, hd_leK⟩
    let j : ℕ := Nat.find hex
    have hj_spec : d ≤ (2 : ℝ) ^ j * η := Nat.find_spec hex
    have hj_leK : j ≤ K := Nat.find_min' hex hd_leK
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, one_mul] at hj_spec
      linarith
    have hj_prev : (2 : ℝ) ^ (j - 1) * η < d := by
      have hmin := Nat.find_min hex (show j - 1 < j by omega)
      exact lt_of_not_ge hmin
    have hmem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum (fun m _ ↦ hterm_nn m) hmem
    set y : ℝ := (2 : ℝ) ^ j * η
    have hy_pos : 0 < y := by positivity
    have hy_eq : y = 2 * ((2 : ℝ) ^ (j - 1) * η) := by
      dsimp only [y]
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj_pos]
    have hsq : (t - E) ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ hd_nn hj_spec 2
    have hterm : η / (d + η) ≤ 4 * η * (y / ((t - E) ^ 2 + y ^ 2)) := by
      have h1 : η / (d + η) ≤ η / d :=
        div_le_div_of_nonneg_left hη.le (hη.trans hsmall) (by linarith)
      have h2 : η / d ≤ 2 * η / y := by
        rw [div_le_div_iff₀ (hη.trans hsmall) hy_pos]
        nlinarith [hy_eq, hj_prev]
      have h3 : 2 * η / y ≤ 4 * η * (y / ((t - E) ^ 2 + y ^ 2)) := by
        have hden : 0 < (t - E) ^ 2 + y ^ 2 := by positivity
        rw [← mul_div_assoc, div_le_div_iff₀ hy_pos hden]
        nlinarith
      exact h1.trans (h2.trans h3)
    exact hterm.trans (mul_le_mul_of_nonneg_left hsingle (by positivity))

/-- Integrated smoothed-to-CDF discrepancy for any probability measure supported on `[-3, 3]`. -/
private lemma abs_cdf_sub_arctan_integral_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ t ∂ν, t ∈ Set.Icc (-3 : ℝ) 3)
    {E η : ℝ} (hE : E ∈ Set.Icc (-3 : ℝ) 3) (hη : 0 < η)
    {K : ℕ} (hK : 6 ≤ (2 : ℝ) ^ K * η) :
    |cdf ν E - ∫ t, Real.pi⁻¹ * (Real.arctan ((E - t) / η) - Real.arctan ((-4 - t) / η)) ∂ν| ≤
      η + 4 * η * ∑ j ∈ Finset.range (K + 1),
        (resolventTransform ν ((E : ℂ) + (((2 : ℝ) ^ j * η : ℝ) : ℂ) * Complex.I)).im := by
  let g : ℝ → ℝ := fun t ↦ Real.pi⁻¹ * (Real.arctan ((E - t) / η) - Real.arctan ((-4 - t) / η))
  let ind : ℝ → ℝ := (Set.Iic E).indicator (1 : ℝ → ℝ)
  have hind_eq : cdf ν E = ∫ t, ind t ∂ν := by
    rw [cdf_eq_real, integral_indicator_one measurableSet_Iic]
  have hint_ind : Integrable ind ν := (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hint_g : Integrable g ν :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by unfold g; fun_prop)) 1
      (ae_of_all _ fun t ↦ by
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos Real.pi_pos,
          inv_mul_le_iff₀ Real.pi_pos, mul_one, abs_le]
        constructor <;> linarith [Real.arctan_lt_pi_div_two ((E - t) / η),
          Real.neg_pi_div_two_lt_arctan ((E - t) / η), Real.arctan_lt_pi_div_two ((-4 - t) / η),
          Real.neg_pi_div_two_lt_arctan ((-4 - t) / η)])
  let P_j (j : ℕ) : ℝ → ℝ := fun t ↦
    ((2 : ℝ) ^ j * η) / ((t - E) ^ 2 + ((2 : ℝ) ^ j * η) ^ 2)
  have hint_P (j : ℕ) : Integrable (P_j j) ν :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by
      unfold P_j; exact continuous_const.div (by fun_prop) fun t ↦ by positivity))
      (((2 : ℝ) ^ j * η)⁻¹) (ae_of_all _ fun t ↦ by
        dsimp only [P_j]
        have hy : 0 < (2 : ℝ) ^ j * η := by positivity
        have hden : 0 < (t - E) ^ 2 + ((2 : ℝ) ^ j * η) ^ 2 := by positivity
        rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hden, inv_mul_eq_div,
          le_div_iff₀ hy]
        nlinarith)
  have hP_int (j : ℕ) :
      ∫ t, P_j j t ∂ν =
        (resolventTransform ν ((E : ℂ) + (((2 : ℝ) ^ j * η : ℝ) : ℂ) * Complex.I)).im := by
    rw [im_resolventTransform]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rfl
  have hrhs_int : Integrable (fun t ↦ η + 4 * η * ∑ j ∈ Finset.range (K + 1), P_j j t) ν :=
    (integrable_const η).add ((integrable_finsetSum _ fun j _ ↦ hint_P j).const_mul (4 * η))
  have hpt : ∀ᵐ t ∂ν, |ind t - g t| ≤ η + 4 * η * ∑ j ∈ Finset.range (K + 1), P_j j t :=
    hsupp.mono fun t ht ↦ by
      rw [abs_sub_comm]
      exact (abs_arctan_kernel_sub_indicator_le ht hη).trans
        (add_le_add le_rfl (div_abs_add_le_dyadic_poisson ht hE hη hK))
  calc |cdf ν E - ∫ t, g t ∂ν|
      = |∫ t, (ind t - g t) ∂ν| := by rw [hind_eq, ← integral_sub hint_ind hint_g]
    _ ≤ ∫ t, |ind t - g t| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ t, (η + 4 * η * ∑ j ∈ Finset.range (K + 1), P_j j t) ∂ν :=
        integral_mono_ae (hint_ind.sub hint_g).abs hrhs_int hpt
    _ = η + 4 * η * ∑ j ∈ Finset.range (K + 1),
          (resolventTransform ν ((E : ℂ) + (((2 : ℝ) ^ j * η : ℝ) : ℂ) * Complex.I)).im := by
        rw [integral_add (integrable_const η)
            ((integrable_finsetSum _ fun j _ ↦ hint_P j).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_finsetSum _ fun j _ ↦ hint_P j]
        simp_rw [hP_int]

/-- **Deterministic Kolmogorov--Smirnov bound** from uniform averaged local law on
`[-4, 4] × [η, 14]`:
if all eigenvalues lie in `[-3, 3]` and `‖N⁻¹ tr (A - (x + iy)I)⁻¹ - m_sc(x + iy)‖ ≤ M / y` on
`[-4, 4] × [η, 14]` with `M ≤ η`, `0 < η ≤ 1`, and `6 ≤ 2^K * η ≤ 14`, then
`semicircleKolmogorovDist A hA ≤ π⁻¹ * (7 + 2 * log (η⁻¹)) * M + (12 * K + 14) * η`. -/
theorem semicircleKolmogorovDist_le_of_resolvent_bound {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hedge : ∀ k : Fin (Fintype.card (Fin N)), |hA.eigenvalues₀ k| ≤ 3)
    {η M : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hM_nn : 0 ≤ M) (hM_le : M ≤ η)
    {K : ℕ} (hK_lo : 6 ≤ (2 : ℝ) ^ K * η) (hK_hi : (2 : ℝ) ^ K * η ≤ 14)
    (hres : ∀ x ∈ Set.Icc (-4 : ℝ) 4, ∀ y ∈ Set.Icc η 14,
      ‖(N : ℂ)⁻¹ * (A - ((x : ℂ) + (y : ℂ) * Complex.I) •
          (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
        resolventTransform (semicircleReal 0 1) ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M / y) :
    semicircleKolmogorovDist A hA ≤
      Real.pi⁻¹ * (7 + 2 * Real.log η⁻¹) * M + (12 * (K : ℝ) + 14) * η := by
  let ν₁ : Measure ℝ := (A.spectralMeasure hA : Measure ℝ)
  let ν₂ : Measure ℝ := semicircleReal 0 1
  have hres_ν : ∀ x ∈ Set.Icc (-4 : ℝ) 4, ∀ y ∈ Set.Icc η 14,
      ‖resolventTransform ν₁ ((x : ℂ) + (y : ℂ) * Complex.I) -
        resolventTransform ν₂ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M / y := by
    intro x hx y hy
    have hy_pos : 0 < y := hη.trans_le hy.1
    have hspec : (x : ℂ) + (y : ℂ) * Complex.I ∉ spectrum ℂ A :=
      hA.notMem_spectrum_of_im_ne_zero (by simp [hy_pos.ne'])
    have htr := Matrix.resolventTransform_spectralMeasure A hA hspec
    rw [Fintype.card_fin] at htr
    rw [show resolventTransform ν₁ ((x : ℂ) + (y : ℂ) * Complex.I) =
      (N : ℂ)⁻¹ * (A - ((x : ℂ) + (y : ℂ) * Complex.I) •
        (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace from htr]
    exact hres x hx y hy
  have hsupp₁ : ∀ᵐ t ∂ν₁, t ∈ Set.Icc (-3 : ℝ) 3 := by
    rw [ae_iff]
    have hreal : ν₁.real (Set.Icc (-3 : ℝ) 3)ᶜ = 0 := by
      rw [← integral_indicator_one measurableSet_Icc.compl]
      dsimp only [ν₁]
      rw [Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀]
      have hzero : ∀ k : Fin (Fintype.card (Fin N)),
          (Set.Icc (-3 : ℝ) 3)ᶜ.indicator (1 : ℝ → ℝ) (hA.eigenvalues₀ k) = 0 := fun k ↦
        Set.indicator_of_notMem (not_not.mpr (abs_le.mp (hedge k))) 1
      simp [hzero]
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top _ _)
  have hsupp₂ : ∀ᵐ t ∂ν₂, t ∈ Set.Icc (-3 : ℝ) 3 := by
    rw [ae_iff]
    have h1 : ν₂ (Set.Iic (-3 : ℝ)) = 0 := by
      have hr : ν₂.real (Set.Iic (-3 : ℝ)) = 0 := by
        rw [← cdf_eq_real]
        exact cdf_semicircleReal_zero_one_of_le_neg_two (by norm_num)
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr
      exact hr.resolve_right (measure_ne_top _ _)
    have h2 : ν₂ (Set.Iic (3 : ℝ))ᶜ = 0 := by
      have hr : ν₂.real (Set.Iic (3 : ℝ)) = 1 := by
        rw [← cdf_eq_real]
        exact cdf_semicircleReal_zero_one_of_two_le (by norm_num)
      have hc : ν₂.real (Set.Iic (3 : ℝ))ᶜ = 0 := by
        rw [probReal_compl_eq_one_sub measurableSet_Iic, hr, sub_self]
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hc
      exact hc.resolve_right (measure_ne_top _ _)
    have hsub : (Set.Icc (-3 : ℝ) 3)ᶜ ⊆ Set.Iic (-3 : ℝ) ∪ (Set.Iic (3 : ℝ))ᶜ := by
      intro t ht
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · exact Or.inl hlt.le
      · exact Or.inr (not_le.mpr hgt)
    exact measure_mono_null hsub (measure_union_null h1 h2)
  have hlog_nn : 0 ≤ Real.log η⁻¹ := Real.log_nonneg (one_le_inv₀ hη |>.mpr hη1)
  have hbound_nn : 0 ≤ Real.pi⁻¹ * (7 + 2 * Real.log η⁻¹) * M + (12 * (K : ℝ) + 14) * η := by
    positivity
  rw [semicircleKolmogorovDist_le_iff]
  intro E
  by_cases hE_lo : E < -3
  · have hc₁ : cdf ν₁ E = 0 := by
      rw [cdf_eq_real, hA.spectralMeasure_real_Iic]
      have hemp : (Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
          hA.eigenvalues₀ k ≤ E) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _
        linarith [(abs_le.mp (hedge k)).1]
      simp [hemp]
    have hc₂ : cdf ν₂ E = 0 := cdf_semicircleReal_zero_one_of_le_neg_two (by linarith)
    rw [hc₁, hc₂, sub_self, abs_zero]
    exact hbound_nn
  · by_cases hE_hi : 3 < E
    · have hc₁ : cdf ν₁ E = 1 := by
        rw [cdf_eq_real, hA.spectralMeasure_real_Iic]
        have hall : (Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
            hA.eigenvalues₀ k ≤ E) = Finset.univ := by
          rw [Finset.filter_eq_self]
          intro k _
          linarith [(abs_le.mp (hedge k)).2]
        rw [hall, Finset.card_univ, Fintype.card_fin, div_self (by
          have : 0 < N := NeZero.pos N
          exact_mod_cast (show Fintype.card (Fin N) ≠ 0 by rw [Fintype.card_fin]; omega))]
      have hc₂ : cdf ν₂ E = 1 := cdf_semicircleReal_zero_one_of_two_le (by linarith)
      rw [hc₁, hc₂, sub_self, abs_zero]
      exact hbound_nn
    · have hE : E ∈ Set.Icc (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
      -- Step 1: bound the difference of smoothed `arctan` integrals via the 4-edge identity
      have hcont_re (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ) :
          ContinuousOn (fun y : ℝ ↦ (resolventTransform ν ((c : ℂ) + (y : ℂ) * Complex.I)).re)
            (Set.Icc η 1) := by
        rw [Metric.continuousOn_iff]
        intro y hy ε hε
        refine ⟨ε * η ^ 2 / 2, by positivity, fun y' hy' hdist ↦ ?_⟩
        have hy_pos : 0 < y := hη.trans_le hy.1
        have hy'_pos : 0 < y' := hη.trans_le hy'.1
        have hlip := norm_resolventTransform_sub_le (μ := ν)
          (z := (c : ℂ) + (y' : ℂ) * Complex.I) (w := (c : ℂ) + (y : ℂ) * Complex.I)
          (by simp [hy'_pos.ne']) (by simp [hy_pos.ne'])
        simp only [probReal_univ, mul_one, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
          Complex.mul_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero,
          abs_of_pos hy'_pos, abs_of_pos hy_pos] at hlip
        have hzd : ‖((c : ℂ) + (y' : ℂ) * Complex.I) - ((c : ℂ) + (y : ℂ) * Complex.I)‖ =
            |y' - y| := by
          rw [show ((c : ℂ) + (y' : ℂ) * Complex.I) - ((c : ℂ) + (y : ℂ) * Complex.I) =
            ((y' - y : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
        rw [hzd] at hlip
        rw [Real.dist_eq, ← Complex.sub_re]
        calc |(resolventTransform ν ((c : ℂ) + (y' : ℂ) * Complex.I) -
                resolventTransform ν ((c : ℂ) + (y : ℂ) * Complex.I)).re|
            ≤ ‖resolventTransform ν ((c : ℂ) + (y' : ℂ) * Complex.I) -
                resolventTransform ν ((c : ℂ) + (y : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
          _ ≤ |y' - y| / (y' * y) := hlip
          _ ≤ |y' - y| / η ^ 2 := by
              refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
              rw [sq]; exact mul_le_mul hy'.1 hy.1 hη.le hy'_pos.le
          _ < ε := by
              rw [Real.dist_eq] at hdist
              rw [div_lt_iff₀ (by positivity)]
              have hεη : 0 < ε * η ^ 2 := by positivity
              linarith
      have hcont_im (ν : Measure ℝ) [IsProbabilityMeasure ν] :
          ContinuousOn (fun x : ℝ ↦ (resolventTransform ν ((x : ℂ) + (1 : ℂ) * Complex.I)).im)
            (Set.Icc (-4 : ℝ) E) := by
        rw [Metric.continuousOn_iff]
        intro x _ ε hε
        refine ⟨ε, hε, fun x' _ hdist ↦ ?_⟩
        have hlip := norm_resolventTransform_sub_le (μ := ν)
          (z := (x' : ℂ) + (1 : ℂ) * Complex.I) (w := (x : ℂ) + (1 : ℂ) * Complex.I)
          (by simp) (by simp)
        simp only [probReal_univ, mul_one, Complex.add_im, Complex.ofReal_im, Complex.one_im,
          Complex.one_re, Complex.mul_im, Complex.I_im, Complex.I_re, mul_one, mul_zero,
          zero_add, add_zero, abs_one, div_one] at hlip
        have hzd : ‖((x' : ℂ) + (1 : ℂ) * Complex.I) - ((x : ℂ) + (1 : ℂ) * Complex.I)‖ =
            |x' - x| := by
          rw [show ((x' : ℂ) + (1 : ℂ) * Complex.I) - ((x : ℂ) + (1 : ℂ) * Complex.I) =
            ((x' - x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
        rw [hzd] at hlip
        rw [Real.dist_eq, ← Complex.sub_im]
        calc |(resolventTransform ν ((x' : ℂ) + (1 : ℂ) * Complex.I) -
                resolventTransform ν ((x : ℂ) + (1 : ℂ) * Complex.I)).im|
            ≤ ‖resolventTransform ν ((x' : ℂ) + (1 : ℂ) * Complex.I) -
                resolventTransform ν ((x : ℂ) + (1 : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
          _ ≤ |x' - x| := hlip
          _ < ε := by rwa [Real.dist_eq] at hdist
      have hE_ge4 : (-4 : ℝ) ≤ E := by linarith [hE.1]
      have htop_bd :
          |(∫ x in (-4 : ℝ)..E, (resolventTransform ν₁ ((x : ℂ) + (1 : ℂ) * Complex.I)).im) -
           (∫ x in (-4 : ℝ)..E, (resolventTransform ν₂ ((x : ℂ) + (1 : ℂ) * Complex.I)).im)| ≤
            7 * M := by
        rw [← intervalIntegral.integral_sub
          ((hcont_im ν₁).intervalIntegrable_of_Icc hE_ge4)
          ((hcont_im ν₂).intervalIntegrable_of_Icc hE_ge4)]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun x : ℝ ↦ (resolventTransform ν₁ ((x : ℂ) + (1 : ℂ) * Complex.I)).im -
            (resolventTransform ν₂ ((x : ℂ) + (1 : ℂ) * Complex.I)).im)
          (C := M) fun x hx ↦ by
            rw [Set.uIoc_of_le hE_ge4] at hx
            rw [Real.norm_eq_abs, ← Complex.sub_im]
            have h := hres_ν x ⟨hx.1.le, hx.2.trans (by linarith [hE.2])⟩ 1 ⟨hη1, by norm_num⟩
            rw [div_one] at h
            exact (Complex.abs_im_le_norm _).trans (by simpa only [Complex.ofReal_one] using h)
        have habs : |E - -4| = E + 4 := by
          rw [abs_of_nonneg (by linarith [hE.1])]; ring
        rw [Real.norm_eq_abs, habs] at h1
        exact h1.trans (by nlinarith [hE.2, hM_nn])
      have hvert_bd (c : ℝ) (hc : c ∈ Set.Icc (-4 : ℝ) 4) :
          |(∫ y in η..1, (resolventTransform ν₁ ((c : ℂ) + (y : ℂ) * Complex.I)).re) -
           (∫ y in η..1, (resolventTransform ν₂ ((c : ℂ) + (y : ℂ) * Complex.I)).re)| ≤
            M * Real.log η⁻¹ := by
        rw [← intervalIntegral.integral_sub
          ((hcont_re ν₁ c).intervalIntegrable_of_Icc hη1)
          ((hcont_re ν₂ c).intervalIntegrable_of_Icc hη1)]
        have hint_diff : IntervalIntegrable (fun y : ℝ ↦
            (resolventTransform ν₁ ((c : ℂ) + (y : ℂ) * Complex.I)).re -
            (resolventTransform ν₂ ((c : ℂ) + (y : ℂ) * Complex.I)).re) volume η 1 :=
          ((hcont_re ν₁ c).intervalIntegrable_of_Icc hη1).sub
            ((hcont_re ν₂ c).intervalIntegrable_of_Icc hη1)
        have hint_inv : IntervalIntegrable (fun y : ℝ ↦ M * y⁻¹) volume η 1 :=
          ContinuousOn.intervalIntegrable_of_Icc hη1
            (continuousOn_const.mul (continuousOn_inv₀.mono fun y hy ↦ (hη.trans_le hy.1).ne'))
        have hinv_eq : ∫ y in η..1, M * y⁻¹ = M * Real.log η⁻¹ := by
          rw [intervalIntegral.integral_const_mul]
          congr 1
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := Real.log) (f' := fun y ↦ y⁻¹) (a := η) (b := 1)
            (fun y hy ↦ by
              rw [Set.uIcc_of_le hη1] at hy
              exact Real.hasDerivAt_log (hη.trans_le hy.1).ne')
            (ContinuousOn.intervalIntegrable_of_Icc hη1
              (continuousOn_inv₀.mono fun y hy ↦ (hη.trans_le hy.1).ne'))
          rw [hftc, Real.log_one, zero_sub, Real.log_inv]
        calc |∫ y in η..1,
                ((resolventTransform ν₁ ((c : ℂ) + (y : ℂ) * Complex.I)).re -
                 (resolventTransform ν₂ ((c : ℂ) + (y : ℂ) * Complex.I)).re)|
            ≤ ∫ y in η..1,
                |(resolventTransform ν₁ ((c : ℂ) + (y : ℂ) * Complex.I)).re -
                 (resolventTransform ν₂ ((c : ℂ) + (y : ℂ) * Complex.I)).re| :=
              intervalIntegral.abs_integral_le_integral_abs hη1
          _ ≤ ∫ y in η..1, M * y⁻¹ := by
              refine intervalIntegral.integral_mono_on hη1 hint_diff.abs hint_inv fun y hy ↦ ?_
              rw [← Complex.sub_re, ← div_eq_mul_inv]
              exact (Complex.abs_re_le_norm _).trans
                (hres_ν c hc y ⟨hy.1, hy.2.trans (by norm_num)⟩)
          _ = M * Real.log η⁻¹ := hinv_eq
      have hrect :
          |∫ t, Real.pi⁻¹ * (Real.arctan ((E - t) / η) - Real.arctan ((-4 - t) / η)) ∂ν₁ -
           ∫ t, Real.pi⁻¹ * (Real.arctan ((E - t) / η) - Real.arctan ((-4 - t) / η)) ∂ν₂| ≤
            Real.pi⁻¹ * (7 + 2 * Real.log η⁻¹) * M := by
        rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr Real.pi_pos),
          integral_arctan_sub_eq_boundary (μ := ν₁) E hη hη1,
          integral_arctan_sub_eq_boundary (μ := ν₂) E hη hη1]
        have h1 := htop_bd
        have h2 := hvert_bd E ⟨by linarith [hE.1], by linarith [hE.2]⟩
        have h3 := hvert_bd (-4) ⟨le_rfl, by norm_num⟩
        simp only [Complex.ofReal_neg, Complex.ofReal_ofNat] at h3
        have htri :
            |((∫ x in (-4 : ℝ)..E, (resolventTransform ν₁ ((x : ℂ) + (1 : ℂ) * Complex.I)).im) -
              (∫ y in η..1, (resolventTransform ν₁ ((E : ℂ) + (y : ℂ) * Complex.I)).re) +
              (∫ y in η..1, (resolventTransform ν₁ ((-4 : ℂ) + (y : ℂ) * Complex.I)).re)) -
             ((∫ x in (-4 : ℝ)..E, (resolventTransform ν₂ ((x : ℂ) + (1 : ℂ) * Complex.I)).im) -
              (∫ y in η..1, (resolventTransform ν₂ ((E : ℂ) + (y : ℂ) * Complex.I)).re) +
              (∫ y in η..1, (resolventTransform ν₂ ((-4 : ℂ) + (y : ℂ) * Complex.I)).re))| ≤
            7 * M + M * Real.log η⁻¹ + M * Real.log η⁻¹ := by
          set A1 := ∫ x in (-4 : ℝ)..E, (resolventTransform ν₁ ((x : ℂ) + (1 : ℂ) * Complex.I)).im
          set A2 := ∫ x in (-4 : ℝ)..E, (resolventTransform ν₂ ((x : ℂ) + (1 : ℂ) * Complex.I)).im
          set B1 := ∫ y in η..1, (resolventTransform ν₁ ((E : ℂ) + (y : ℂ) * Complex.I)).re
          set B2 := ∫ y in η..1, (resolventTransform ν₂ ((E : ℂ) + (y : ℂ) * Complex.I)).re
          set C1 := ∫ y in η..1, (resolventTransform ν₁ ((-4 : ℂ) + (y : ℂ) * Complex.I)).re
          set C2 := ∫ y in η..1, (resolventTransform ν₂ ((-4 : ℂ) + (y : ℂ) * Complex.I)).re
          have hrew : (A1 - B1 + C1) - (A2 - B2 + C2) = (A1 - A2) - (B1 - B2) + (C1 - C2) := by ring
          rw [hrew]
          have ha := abs_add_le ((A1 - A2) - (B1 - B2)) (C1 - C2)
          have hb := abs_sub (A1 - A2) (B1 - B2)
          linarith
        calc Real.pi⁻¹ * _ ≤ Real.pi⁻¹ * (7 * M + M * Real.log η⁻¹ + M * Real.log η⁻¹) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
          _ = Real.pi⁻¹ * (7 + 2 * Real.log η⁻¹) * M := by ring
      -- Step 2: bound the dyadic Poisson sums for `ν₁` and `ν₂`
      have hsum_im :
          ∑ j ∈ Finset.range (K + 1),
            (resolventTransform ν₁ ((E : ℂ) + (((2 : ℝ) ^ j * η : ℝ) : ℂ) * Complex.I)).im +
          ∑ j ∈ Finset.range (K + 1),
            (resolventTransform ν₂ ((E : ℂ) + (((2 : ℝ) ^ j * η : ℝ) : ℂ) * Complex.I)).im ≤
            3 * ((K : ℝ) + 1) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ j ∈ Finset.range (K + 1),
              ((resolventTransform ν₁ ((E : ℂ) + (((2 : ℝ) ^ j * η : ℝ) : ℂ) * Complex.I)).im +
               (resolventTransform ν₂ ((E : ℂ) + (((2 : ℝ) ^ j * η : ℝ) : ℂ) * Complex.I)).im)
            ≤ ∑ _j ∈ Finset.range (K + 1), (3 : ℝ) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              set y : ℝ := (2 : ℝ) ^ j * η
              have hy_ge : η ≤ y := by
                have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
                nlinarith
              have hy_le : y ≤ 14 :=
                (mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj_le) hη.le).trans hK_hi
              have hy_pos : 0 < y := hη.trans_le hy_ge
              have hm2 : (resolventTransform ν₂ ((E : ℂ) + (y : ℂ) * Complex.I)).im ≤ 1 := by
                have hnorm := norm_resolventTransform_semicircleReal_zero_one_le_one
                  (z := (E : ℂ) + (y : ℂ) * Complex.I) (by simp [hy_pos])
                exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hnorm
              have hm_diff :
                  (resolventTransform ν₁ ((E : ℂ) + (y : ℂ) * Complex.I)).im -
                  (resolventTransform ν₂ ((E : ℂ) + (y : ℂ) * Complex.I)).im ≤ 1 := by
                rw [← Complex.sub_im]
                have h := hres_ν E ⟨by linarith [hE.1], by linarith [hE.2]⟩ y ⟨hy_ge, hy_le⟩
                have hMy : M / y ≤ 1 := (div_le_one hy_pos).mpr (hM_le.trans hy_ge)
                exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (h.trans hMy)
              linarith
          _ = 3 * ((K : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
              ring
      have h1 := abs_cdf_sub_arctan_integral_le hsupp₁ hE hη hK_lo
      have h2 := abs_cdf_sub_arctan_integral_le hsupp₂ hE hη hK_lo
      set I₁ := ∫ t, Real.pi⁻¹ * (Real.arctan ((E - t) / η) - Real.arctan ((-4 - t) / η)) ∂ν₁
      set I₂ := ∫ t, Real.pi⁻¹ * (Real.arctan ((E - t) / η) - Real.arctan ((-4 - t) / η)) ∂ν₂
      have htri : |cdf ν₁ E - cdf ν₂ E| ≤ |cdf ν₁ E - I₁| + |I₁ - I₂| + |cdf ν₂ E - I₂| := by
        have ha := abs_add_le (cdf ν₁ E - I₁) (I₁ - cdf ν₂ E)
        have hb := abs_add_le (I₁ - I₂) (I₂ - cdf ν₂ E)
        rw [abs_sub_comm I₂ (cdf ν₂ E)] at hb
        have heq1 : (cdf ν₁ E - I₁) + (I₁ - cdf ν₂ E) = cdf ν₁ E - cdf ν₂ E := by ring
        have heq2 : (I₁ - I₂) + (I₂ - cdf ν₂ E) = I₁ - cdf ν₂ E := by ring
        rw [heq1] at ha; rw [heq2] at hb; linarith
      have hprod : 4 * η * (∑ j ∈ Finset.range (K + 1),
            (resolventTransform ν₁ ((E : ℂ) + (((2 : ℝ) ^ j * η : ℝ) : ℂ) * Complex.I)).im +
          ∑ j ∈ Finset.range (K + 1),
            (resolventTransform ν₂ ((E : ℂ) + (((2 : ℝ) ^ j * η : ℝ) : ℂ) * Complex.I)).im) ≤
          4 * η * (3 * ((K : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsum_im (by positivity)
      linarith

end ArctanRectangle

/-! ### Section 2: Uniform averaged local law on `[-4, 4] × [η, 14]` and Kolmogorov bound -/

section UniformKolmogorov

private lemma norm_normalized_trace_sub_le {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    ‖(N : ℂ)⁻¹ * (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
     (N : ℂ)⁻¹ * (A - w • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace‖ ≤
      ‖z - w‖ / (|z.im| * |w.im|) := by
  have hz' := Matrix.resolventTransform_spectralMeasure A hA (hA.notMem_spectrum_of_im_ne_zero hz)
  have hw' := Matrix.resolventTransform_spectralMeasure A hA (hA.notMem_spectrum_of_im_ne_zero hw)
  rw [Fintype.card_fin] at hz' hw'
  rw [← hz', ← hw']
  simpa only [probReal_univ, mul_one] using
    norm_resolventTransform_sub_le (μ := (A.spectralMeasure hA : Measure ℝ)) hz hw

/-- Uniform averaged trace local law over the entire rectangle `[-4, 4] × [N^(-1 + δ), 14]`
obtained by union-bounding `isAsymptoticallyDominated_averaged_local_law` on an `N^(-3)`-mesh. -/
theorem exists_N0_uniform_averaged_rect
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {δ D : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → 1 ≤ N →
      (P N).real {ω | ∃ x ∈ Set.Icc (-4 : ℝ) 4,
        ∃ y ∈ Set.Icc ((N : ℝ) ^ (-1 + δ)) 14,
          (N : ℝ) ^ (-1 + δ / 2) / y <
            ‖(N : ℂ)⁻¹ * (H N ω - ((x : ℂ) + (y : ℂ) * Complex.I) •
                (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
              resolventTransform (semicircleReal 0 1) ((x : ℂ) + (y : ℂ) * Complex.I)‖} ≤
        (N : ℝ) ^ (-D) := by
  let τ : ℝ := min (δ / 2) (1 / 32)
  have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  have havg := isAsymptoticallyDominated_averaged_local_law hW hmom hτ
  rw [isAsymptoticallyDominated_iff] at havg
  obtain ⟨N₁, hN₁⟩ := havg (δ / 4) (by positivity) (D + 7) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_mul_rpow_neg_le (C := 8) (a := δ / 4) (b := 1)
    (by positivity) zero_lt_one
  refine ⟨max 200 (max N₁ N₂), fun N hN hN1 ↦ ?_⟩
  have hN200 : 200 ≤ N := (le_max_left _ _).trans hN
  have hN₁_le : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂_le : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_ge200 : (200 : ℝ) ≤ N := by exact_mod_cast hN200
  let η : ℝ := (N : ℝ) ^ (-1 + δ)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
  have hη_ge : (N : ℝ)⁻¹ ≤ η := by
    rw [← Real.rpow_neg_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have h8 : (8 : ℝ) ≤ (N : ℝ) ^ (δ / 4) := by
    have h := hN₂ N hN₂_le
    rw [Real.rpow_neg hN_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hN_pos _), one_mul] at h
    exact h
  -- 2D grid of step `N^(-3)` on `[-4, 4] × [η, 14]`
  let nx : ℕ := 8 * N ^ 3 + 1
  let ny : ℕ := 14 * N ^ 3 + 1
  let xg : Fin nx → ℝ := fun i ↦ -4 + (i.val : ℝ) / (N : ℝ) ^ 3
  let yg : Fin ny → ℝ := fun j ↦ min (η + (j.val : ℝ) / (N : ℝ) ^ 3) 14
  let zg : Fin nx × Fin ny → ℂ := fun p ↦ (xg p.1 : ℂ) + (yg p.2 : ℂ) * Complex.I
  have hzg_mem : ∀ p : Fin nx × Fin ny, zg p ∈ localLawDomain N τ τ⁻¹ τ⁻¹ := by
    intro p
    rw [mem_localLawDomain_iff]
    have hτ_inv : (32 : ℝ) ≤ τ⁻¹ := by
      have hle : τ ≤ 1 / 32 := min_le_right _ _
      rw [show (32 : ℝ) = (1 / 32 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ hτ.1 hle
    have hxg_lo : -4 ≤ xg p.1 := by
      have hnn : 0 ≤ (p.1.val : ℝ) / (N : ℝ) ^ 3 := by positivity
      dsimp only [xg]; linarith
    have hxg_hi : xg p.1 ≤ 4 := by
      have hi : (p.1.val : ℝ) ≤ 8 * (N : ℝ) ^ 3 := by
        have : p.1.val ≤ 8 * N ^ 3 := Nat.lt_succ_iff.mp p.1.isLt
        exact_mod_cast this
      dsimp only [xg]
      have hdiv : (p.1.val : ℝ) / (N : ℝ) ^ 3 ≤ 8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have hyg_lo : η ≤ yg p.2 := by
      dsimp only [yg]
      have hnn : 0 ≤ (p.2.val : ℝ) / (N : ℝ) ^ 3 := by positivity
      refine le_min (by linarith) ?_
      have hη1 : η ≤ 1 := by
        calc η = (N : ℝ) ^ (-1 + δ) := rfl
          _ ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
          _ = 1 := Real.rpow_zero _
      linarith
    have hyg_hi : yg p.2 ≤ 14 := min_le_right _ _
    have hre : (zg p).re = xg p.1 := by simp [zg]
    have him : (zg p).im = yg p.2 := by simp [zg]
    refine ⟨?_, ?_, ?_⟩
    · rw [hre, abs_le]; constructor <;> linarith
    · rw [him]
      have hpow : (N : ℝ) ^ (-1 + τ) ≤ η :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [min_le_left (δ / 2) (1 / 32 : ℝ)])
      exact hpow.trans hyg_lo
    · rw [him]; linarith
  -- Good event on the grid implies the continuous bound everywhere on `[-4, 4] × [η, 14]`
  let badGrid (p : Fin nx × Fin ny) : Set (Ω N) :=
    {ω | (N : ℝ) ^ (δ / 4) * ((N : ℝ) * (zg p).im)⁻¹ <
      ‖(N : ℂ)⁻¹ * (H N ω - (zg p) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
        resolventTransform (semicircleReal 0 1) (zg p)‖}
  have hsub :
      {ω | ∃ x ∈ Set.Icc (-4 : ℝ) 4, ∃ y ∈ Set.Icc η 14,
        (N : ℝ) ^ (-1 + δ / 2) / y <
          ‖(N : ℂ)⁻¹ * (H N ω - ((x : ℂ) + (y : ℂ) * Complex.I) •
              (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
            resolventTransform (semicircleReal 0 1) ((x : ℂ) + (y : ℂ) * Complex.I)‖} ⊆
        ⋃ p : Fin nx × Fin ny, badGrid p := by
    intro ω hω
    by_contra hgood
    simp only [Set.mem_iUnion, not_exists, badGrid, Set.mem_ofPred_eq, not_lt] at hgood
    rcases hω with ⟨x, hx, y, hy, hgt⟩
    -- Pick nearest grid indices `(i, j)`
    have hix_nn : 0 ≤ (x + 4) * (N : ℝ) ^ 3 := mul_nonneg (by linarith [hx.1]) (by positivity)
    let iNat : ℕ := Nat.floor ((x + 4) * (N : ℝ) ^ 3)
    have hi_lt : iNat < nx := by
      have h1 : (iNat : ℝ) ≤ (x + 4) * (N : ℝ) ^ 3 := Nat.floor_le hix_nn
      have h2 : (x + 4) * (N : ℝ) ^ 3 ≤ 8 * (N : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith [hx.2]) (by positivity)
      have hle : iNat ≤ 8 * N ^ 3 := by exact_mod_cast h1.trans h2
      omega
    let i : Fin nx := ⟨iNat, hi_lt⟩
    have hx_dist : |x - xg i| ≤ ((N : ℝ) ^ 3)⁻¹ := by
      have hlo : (iNat : ℝ) ≤ (x + 4) * (N : ℝ) ^ 3 := Nat.floor_le hix_nn
      have hhi : (x + 4) * (N : ℝ) ^ 3 < (iNat : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp only [xg, i]
      rw [abs_le]
      have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
      constructor
      · have : (iNat : ℝ) / (N : ℝ) ^ 3 ≤ x + 4 := (div_le_iff₀ hN3_pos).mpr hlo
        linarith [inv_nonneg.mpr hN3_pos.le]
      · have : x + 4 ≤ ((iNat : ℝ) + 1) / (N : ℝ) ^ 3 := (le_div_iff₀ hN3_pos).mpr hhi.le
        rw [add_div, one_div] at this
        linarith
    have hjy_nn : 0 ≤ (y - η) * (N : ℝ) ^ 3 := mul_nonneg (by linarith [hy.1]) (by positivity)
    let jNat : ℕ := Nat.floor ((y - η) * (N : ℝ) ^ 3)
    have hj_lt : jNat < ny := by
      have h1 : (jNat : ℝ) ≤ (y - η) * (N : ℝ) ^ 3 := Nat.floor_le hjy_nn
      have h2 : (y - η) * (N : ℝ) ^ 3 ≤ 14 * (N : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith [hy.2, hη_pos]) (by positivity)
      have hle : jNat ≤ 14 * N ^ 3 := by exact_mod_cast h1.trans h2
      omega
    let j : Fin ny := ⟨jNat, hj_lt⟩
    have hy_dist : |y - yg j| ≤ ((N : ℝ) ^ 3)⁻¹ := by
      have hlo : (jNat : ℝ) ≤ (y - η) * (N : ℝ) ^ 3 := Nat.floor_le hjy_nn
      have hhi : (y - η) * (N : ℝ) ^ 3 < (jNat : ℝ) + 1 := Nat.lt_floor_add_one _
      have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
      have h1 : η + (jNat : ℝ) / (N : ℝ) ^ 3 ≤ y := by
        have := (div_le_iff₀ hN3_pos).mpr hlo
        linarith
      have h2 : y ≤ η + (jNat : ℝ) / (N : ℝ) ^ 3 + ((N : ℝ) ^ 3)⁻¹ := by
        have := (le_div_iff₀ hN3_pos).mpr hhi.le
        rw [add_div, one_div] at this
        linarith
      have hyg_eq : yg j = η + (jNat : ℝ) / (N : ℝ) ^ 3 :=
        min_eq_left (h1.trans hy.2)
      rw [hyg_eq, abs_le]
      exact ⟨by linarith [inv_nonneg.mpr hN3_pos.le], by linarith⟩
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    let w : ℂ := zg (i, j)
    have hz_im : z.im = y := by simp [z]
    have hw_im : w.im = yg j := by simp [w, zg]
    have hy_pos : 0 < y := hη_pos.trans_le hy.1
    have hyg_ge : η ≤ yg j := by
      have h1 : η ≤ η + (j.val : ℝ) / (N : ℝ) ^ 3 := le_add_of_nonneg_right (by positivity)
      have h2 : η ≤ 14 := by
        calc η ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
          _ = 1 := Real.rpow_zero _
          _ ≤ 14 := by norm_num
      exact le_min h1 h2
    have hyg_pos : 0 < yg j := hη_pos.trans_le hyg_ge
    have hzw_le : ‖z - w‖ ≤ 2 * ((N : ℝ) ^ 3)⁻¹ := by
      have hrew : z - w = ((x - xg i : ℝ) : ℂ) + ((y - yg j : ℝ) : ℂ) * Complex.I := by
        dsimp only [z, w, zg]; push_cast; ring
      rw [hrew]
      calc ‖((x - xg i : ℝ) : ℂ) + ((y - yg j : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((x - xg i : ℝ) : ℂ)‖ + ‖((y - yg j : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |x - xg i| + |y - yg j| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 * ((N : ℝ) ^ 3)⁻¹ := by linarith
    -- Lipschitz of empirical Stieltjes transform
    have hlip₁ :
        ‖(N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
         (N : ℂ)⁻¹ * (H N ω - w • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace‖ ≤
          2 * ((N : ℝ) ^ 2)⁻¹ / y := by
      have hlip := @norm_normalized_trace_sub_le N ⟨by omega⟩ (H N ω) ((hW N hN1).isHermitian ω)
        z w (by rw [hz_im]; exact hy_pos.ne') (by rw [hw_im]; exact hyg_pos.ne')
      rw [hz_im, hw_im, abs_of_pos hy_pos, abs_of_pos hyg_pos] at hlip
      have hyg_inv : (yg j)⁻¹ ≤ (N : ℝ) := by
        have := hη_ge.trans hyg_ge
        calc (yg j)⁻¹ ≤ ((N : ℝ)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hN_pos) this
          _ = (N : ℝ) := inv_inv _
      calc _ ≤ ‖z - w‖ / (y * yg j) := hlip
        _ = (‖z - w‖ * (yg j)⁻¹) / y := by field_simp [hy_pos.ne', hyg_pos.ne']
        _ ≤ (2 * ((N : ℝ) ^ 3)⁻¹ * (N : ℝ)) / y :=
            div_le_div_of_nonneg_right
              (mul_le_mul hzw_le hyg_inv (by positivity) (by positivity)) hy_pos.le
        _ = 2 * ((N : ℝ) ^ 2)⁻¹ / y := by field_simp [hN_pos.ne']
    -- Lipschitz of semicircle Stieltjes transform
    have hlip₂ :
        ‖resolventTransform (semicircleReal 0 1) z -
          resolventTransform (semicircleReal 0 1) w‖ ≤ 2 * ((N : ℝ) ^ 2)⁻¹ / y := by
      have h1 := norm_resolventTransform_semicircleReal_sub_le (z := z) (w := w)
        (by rw [hz_im]; exact hy_pos) (by rw [hw_im]; exact hyg_pos)
      rw [hz_im] at h1
      have hN32 : ((N : ℝ) ^ 3)⁻¹ ≤ ((N : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      exact h1.trans (div_le_div_of_nonneg_right (hzw_le.trans (by linarith)) hy_pos.le)
    -- Grid bound at `w`, with `yg j ≥ y / 2`
    have hyg_half : y / 2 ≤ yg j := by
      have hstep : ((N : ℝ) ^ 3)⁻¹ ≤ y / 2 := by
        have h1 : ((N : ℝ) ^ 3)⁻¹ ≤ (N : ℝ)⁻¹ / 2 := by
          rw [div_eq_mul_inv, ← mul_inv]
          exact inv_anti₀ (by positivity) (by nlinarith)
        exact h1.trans (div_le_div_of_nonneg_right (hη_ge.trans hy.1) zero_le_two)
      linarith [(abs_le.mp hy_dist).2]
    have hgrid :
        ‖(N : ℂ)⁻¹ * (H N ω - w • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) w‖ ≤
          2 * (N : ℝ) ^ (-1 + δ / 4) / y := by
      have hg := hgood (i, j)
      rw [hw_im] at hg
      have hpow : (N : ℝ) ^ (δ / 4) * ((N : ℝ) * yg j)⁻¹ =
          (N : ℝ) ^ (-1 + δ / 4) / yg j := by
        rw [mul_inv, ← mul_assoc, mul_comm ((N : ℝ) ^ (δ / 4)) (N : ℝ)⁻¹,
          ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos, ← div_eq_mul_inv]
      rw [hpow] at hg
      calc _ ≤ (N : ℝ) ^ (-1 + δ / 4) / yg j := hg
        _ ≤ (N : ℝ) ^ (-1 + δ / 4) / (y / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hyg_half
        _ = 2 * (N : ℝ) ^ (-1 + δ / 4) / y := by field_simp [hy_pos.ne']
    -- Combine the three bounds
    have htri :
        ‖(N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) z‖ ≤
          2 * (N : ℝ) ^ (-1 + δ / 4) / y + 4 * ((N : ℝ) ^ 2)⁻¹ / y := by
      set A1 := (N : ℂ)⁻¹ * (H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace
      set A2 := (N : ℂ)⁻¹ * (H N ω - w • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace
      set B1 := resolventTransform (semicircleReal 0 1) z
      set B2 := resolventTransform (semicircleReal 0 1) w
      have hrew : A1 - B1 = (A1 - A2) + (A2 - B2) - (B1 - B2) := by ring
      rw [hrew]
      have h1 := norm_sub_le ((A1 - A2) + (A2 - B2)) (B1 - B2)
      have h2 := norm_add_le (A1 - A2) (A2 - B2)
      have hsum4 : 2 * ((N : ℝ) ^ 2)⁻¹ / y + 2 * ((N : ℝ) ^ 2)⁻¹ / y =
          4 * ((N : ℝ) ^ 2)⁻¹ / y := by ring
      linarith
    have hnum : 2 * (N : ℝ) ^ (-1 + δ / 4) + 4 * ((N : ℝ) ^ 2)⁻¹ ≤ (N : ℝ) ^ (-1 + δ / 2) := by
      have h2le : ((N : ℝ) ^ 2)⁻¹ ≤ (N : ℝ) ^ (-1 + δ / 4) := by
        rw [show ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-(2 : ℝ)) by
          rw [Real.rpow_neg hN_pos.le]; norm_cast]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      have hfac : (N : ℝ) ^ (-1 + δ / 2) = (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (-1 + δ / 4) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      rw [hfac]
      have hnn : 0 ≤ (N : ℝ) ^ (-1 + δ / 4) := by positivity
      nlinarith
    have htot :
        2 * (N : ℝ) ^ (-1 + δ / 4) / y + 4 * ((N : ℝ) ^ 2)⁻¹ / y ≤
          (N : ℝ) ^ (-1 + δ / 2) / y := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hnum hy_pos.le
    linarith [htri.trans htot]
  -- Union bound over the `nx * ny` grid points
  have hunion : (P N).real (⋃ p : Fin nx × Fin ny, badGrid p) ≤
      ∑ p : Fin nx × Fin ny, (P N).real (badGrid p) := by
    simp_rw [measureReal_def]
    rw [← ENNReal.toReal_sum fun p _ ↦ measure_ne_top (P N) (badGrid p)]
    exact ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun p _ ↦ measure_lt_top _ _).ne
      (measure_iUnion_fintype_le (P N) badGrid)
  have hsum_le : ∑ p : Fin nx × Fin ny, (P N).real (badGrid p) ≤ (N : ℝ) ^ (-D) := by
    calc ∑ p : Fin nx × Fin ny, (P N).real (badGrid p)
        ≤ ∑ _p : Fin nx × Fin ny, (N : ℝ) ^ (-(D + 7)) :=
          Finset.sum_le_sum fun p _ ↦ hN₁ N hN₁_le (zg p) (hzg_mem p)
      _ = ((nx * ny : ℕ) : ℝ) * (N : ℝ) ^ (-(D + 7)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ (7 : ℝ) * (N : ℝ) ^ (-(D + 7)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hN3_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN_ge1
          have hnx : (nx : ℝ) ≤ 9 * (N : ℝ) ^ 3 := by
            dsimp only [nx]; push_cast; linarith
          have hny : (ny : ℝ) ≤ 15 * (N : ℝ) ^ 3 := by
            dsimp only [ny]; push_cast; linarith
          have hprod : ((nx * ny : ℕ) : ℝ) ≤ 135 * (N : ℝ) ^ 6 := by
            rw [Nat.cast_mul]
            nlinarith [Nat.cast_nonneg (α := ℝ) nx, Nat.cast_nonneg (α := ℝ) ny]
          have hpow7 : (N : ℝ) ^ (7 : ℝ) = (N : ℝ) * (N : ℝ) ^ 6 := by
            rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]; ring
          rw [hpow7]
          nlinarith
      _ = (N : ℝ) ^ (-D) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
  exact ((measureReal_mono hsub).trans hunion).trans hsum_le

/-- **Optimal Kolmogorov--Smirnov bound**: for every `ε > 0` and `D > 0`, eventually
`P(semicircleKolmogorovDist (H N ω) > N^(-1 + ε)) ≤ N^(-D)`. -/
theorem exists_N0_kolmogorov_bound
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ (hN1 : 1 ≤ N),
      (P N).real {ω | (N : ℝ) ^ (-1 + ε) <
        @semicircleKolmogorovDist N ⟨by omega⟩ (H N ω) ((hW N hN1).isHermitian ω)} ≤
        (N : ℝ) ^ (-D) := by
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨N₁, hN₁⟩ := exists_N0_uniform_averaged_rect hW hmom hδ hδ1 (show 0 < D + 1 by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_N0_spectral_edge_bound hW hmom (show 0 < (1 : ℝ) / 6 by norm_num)
    (show 0 < D + 1 by positivity)
  obtain ⟨N₃, hN₃⟩ := exists_nat_mul_rpow_neg_le (C := 93 + 104 / ε) (a := ε / 4) (b := 1)
    (by positivity) zero_lt_one
  refine ⟨max 16 (max (max N₁ N₂) N₃), fun N hN hN1 ↦ ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hN₁_le : N₁ ≤ N :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN₂_le : N₂ ≤ N :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN₃_le : N₃ ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_ge16 : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  let S_avg : Set (Ω N) := {ω | ∃ x ∈ Set.Icc (-4 : ℝ) 4,
    ∃ y ∈ Set.Icc ((N : ℝ) ^ (-1 + δ)) 14,
      (N : ℝ) ^ (-1 + δ / 2) / y <
        ‖(N : ℂ)⁻¹ * (H N ω - ((x : ℂ) + (y : ℂ) * Complex.I) •
            (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) ((x : ℂ) + (y : ℂ) * Complex.I)‖}
  let S_edge : Set (Ω N) := {ω | ∃ k : Fin (Fintype.card (Fin N)),
    2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 6) < |((hW N hN1).isHermitian ω).eigenvalues₀ k|}
  have hsub : {ω | (N : ℝ) ^ (-1 + ε) <
      @semicircleKolmogorovDist N ⟨by omega⟩ (H N ω) ((hW N hN1).isHermitian ω)} ⊆
      S_avg ∪ S_edge := by
    intro ω hω
    by_contra hgood
    rw [Set.mem_union, not_or] at hgood
    have havg : ∀ x ∈ Set.Icc (-4 : ℝ) 4, ∀ y ∈ Set.Icc ((N : ℝ) ^ (-1 + δ)) 14,
        ‖(N : ℂ)⁻¹ * (H N ω - ((x : ℂ) + (y : ℂ) * Complex.I) •
            (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (N : ℝ) ^ (-1 + δ / 2) / y := by
      intro x hx y hy
      by_contra hlt; push Not at hlt
      exact hgood.1 ⟨x, hx, y, hy, hlt⟩
    have hedge : ∀ k : Fin (Fintype.card (Fin N)),
        |((hW N hN1).isHermitian ω).eigenvalues₀ k| ≤ 3 := by
      intro k
      have hk : |((hW N hN1).isHermitian ω).eigenvalues₀ k| ≤
          2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 6) := by
        by_contra hlt; push Not at hlt
        exact hgood.2 ⟨k, hlt⟩
      have hpow : (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 6) ≤ 1 := by
        calc (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 6) ≤ (N : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
          _ = 1 := Real.rpow_zero _
      linarith
    let η : ℝ := (N : ℝ) ^ (-1 + δ)
    let M : ℝ := (N : ℝ) ^ (-1 + δ / 2)
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
    have hη1 : η ≤ 1 := by
      calc η ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hM_le : M ≤ η := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    let K : ℕ := Nat.clog 2 (Nat.ceil (6 / η))
    have hceil_ge6 : (6 : ℝ) ≤ (Nat.ceil (6 / η) : ℝ) := by
      have : (6 : ℝ) ≤ 6 / η := by rw [le_div_iff₀ hη_pos]; nlinarith
      exact this.trans (Nat.le_ceil _)
    have hK_lo : 6 ≤ (2 : ℝ) ^ K * η := by
      have hpow : (Nat.ceil (6 / η) : ℝ) ≤ (2 : ℝ) ^ K := by
        exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (6 / η))
      have h1 : 6 / η ≤ (2 : ℝ) ^ K := (Nat.le_ceil _).trans hpow
      rwa [div_le_iff₀ hη_pos] at h1
    have hK_hi : (2 : ℝ) ^ K * η ≤ 14 := by
      have hgt : 1 < Nat.ceil (6 / η) := by
        exact_mod_cast (by linarith : (1 : ℝ) < (Nat.ceil (6 / η) : ℝ))
      have hK_pos : 1 ≤ K := Nat.clog_pos (by norm_num) hgt
      have hlt : 2 ^ (K - 1) < Nat.ceil (6 / η) :=
        Nat.pow_pred_clog_lt_self 2 hgt
      have hltR : (2 : ℝ) ^ (K - 1) < (Nat.ceil (6 / η) : ℝ) := by exact_mod_cast hlt
      have hceil_lt : (Nat.ceil (6 / η) : ℝ) < 6 / η + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2K : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hK_pos]
      rw [h2K, mul_assoc]
      have hbd : (2 : ℝ) ^ (K - 1) * η ≤ 7 := by
        have : (2 : ℝ) ^ (K - 1) * η ≤ (6 / η + 1) * η :=
          mul_le_mul_of_nonneg_right (hltR.trans hceil_lt).le hη_pos.le
        rw [add_mul, div_mul_cancel₀ _ hη_pos.ne', one_mul] at this
        linarith
      linarith
    have hkd := @semicircleKolmogorovDist_le_of_resolvent_bound N ⟨by omega⟩
      (H N ω) ((hW N hN1).isHermitian ω) hedge η M hη_pos hη1 (by positivity) hM_le
      K hK_lo hK_hi havg
    have hlog_nn : 0 ≤ Real.log η⁻¹ := Real.log_nonneg ((one_le_inv₀ hη_pos).mpr hη1)
    have hlog_le : Real.log η⁻¹ ≤ (4 / ε) * (N : ℝ) ^ (ε / 4) := by
      have hinv_le : η⁻¹ ≤ (N : ℝ) := by
        have : (N : ℝ)⁻¹ ≤ η := by
          rw [← Real.rpow_neg_one (N : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        calc η⁻¹ ≤ ((N : ℝ)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hN_pos) this
          _ = N := inv_inv _
      have h1 : Real.log η⁻¹ ≤ Real.log N := Real.log_le_log (inv_pos.mpr hη_pos) hinv_le
      have h2 : Real.log N = (4 / ε) * Real.log ((N : ℝ) ^ (ε / 4)) := by
        rw [Real.log_rpow hN_pos]; field_simp [hε.ne']
      have h3 : Real.log ((N : ℝ) ^ (ε / 4)) ≤ (N : ℝ) ^ (ε / 4) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos _)).trans (by linarith)
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hK_le : (K : ℝ) ≤ 6 + 2 * Real.log η⁻¹ := by
      have h2K : (2 : ℝ) ^ K ≤ 14 * η⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hη_pos]; exact hK_hi
      have hlog2K : (K : ℝ) * Real.log 2 ≤ Real.log 14 + Real.log η⁻¹ := by
        have h := Real.log_le_log (by positivity) h2K
        rw [Real.log_pow, Real.log_mul (by norm_num) (inv_pos.mpr hη_pos).ne'] at h
        exact h
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog14 : Real.log 14 ≤ 3 := by
        have h1 : Real.log 14 ≤ Real.log ((2 : ℝ) ^ 4) :=
          Real.log_le_log (by norm_num) (by norm_num)
        rw [Real.log_pow] at h1
        push_cast at h1; linarith [Real.log_two_lt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    have hpi_inv : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have hkd1 :
        Real.pi⁻¹ * (7 + 2 * Real.log η⁻¹) * M + (12 * (K : ℝ) + 14) * η ≤
          (93 + 26 * Real.log η⁻¹) * η := by
      have h1 : Real.pi⁻¹ * (7 + 2 * Real.log η⁻¹) * M ≤ (7 + 2 * Real.log η⁻¹) * η := by
        have ha : Real.pi⁻¹ * (7 + 2 * Real.log η⁻¹) ≤ 7 + 2 * Real.log η⁻¹ := by
          nlinarith [hpi_inv, hlog_nn]
        exact mul_le_mul ha hM_le (by positivity) (by positivity)
      nlinarith
    have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (ε / 4) := Real.one_le_rpow hN_ge1 (by positivity)
    have hC_le : 93 + 104 / ε ≤ (N : ℝ) ^ (ε / 4) := by
      have h := hN₃ N hN₃_le
      rw [Real.rpow_neg hN_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hN_pos _), one_mul] at h
      exact h
    have hkd2 : (93 + 26 * Real.log η⁻¹) * η ≤ (N : ℝ) ^ (-1 + ε) := by
      have hcoef : 93 + 26 * Real.log η⁻¹ ≤ (N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 4) := by
        have h1 : 93 + 26 * Real.log η⁻¹ ≤ (93 + 104 / ε) * (N : ℝ) ^ (ε / 4) := by
          have : 26 * Real.log η⁻¹ ≤ (104 / ε) * (N : ℝ) ^ (ε / 4) := by
            have := mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 26)
            linarith [show (26 : ℝ) * (4 / ε * (N : ℝ) ^ (ε / 4)) =
              104 / ε * (N : ℝ) ^ (ε / 4) by ring]
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
      calc (93 + 26 * Real.log η⁻¹) * η
          ≤ ((N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 4)) * (N : ℝ) ^ (-1 + δ) :=
            mul_le_mul_of_nonneg_right hcoef hη_pos.le
        _ = (N : ℝ) ^ (-1 + δ + ε / 2) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (-1 + ε) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [min_le_left (ε / 2) (1 / 4 : ℝ)])
    have hkd_tot : @semicircleKolmogorovDist N ⟨by omega⟩ (H N ω) ((hW N hN1).isHermitian ω) ≤
        (N : ℝ) ^ (-1 + ε) := hkd.trans (hkd1.trans hkd2)
    rw [Set.mem_ofPred_eq] at hω
    linarith
  have hcomb : (N : ℝ) ^ (-(D + 1)) + (N : ℝ) ^ (-(D + 1)) ≤ (N : ℝ) ^ (-D) := by
    rw [show (N : ℝ) ^ (-(D + 1)) + (N : ℝ) ^ (-(D + 1)) = 2 * (N : ℝ) ^ (-(D + 1)) by ring,
      show -(D + 1) = -1 + -D by ring, Real.rpow_add hN_pos, ← mul_assoc]
    have h2 : 2 * (N : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg_one, mul_inv_le_iff₀ hN_pos, one_mul]; linarith
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (by rw [one_mul])
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add (hN₁ N hN₁_le hN1) (hN₂ N hN₂_le hN1)).trans hcomb)

end UniformKolmogorov


end ProbabilityTheory
