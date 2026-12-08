module

public import PaperLib.NumberTheory.ExponentialSum.FresnelIntegral
public import PaperLib.NumberTheory.Analytic.VaalerApproximation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Truncated Poisson Summation, Van der Corput Integral Bounds, and Stationary Points

Continuous-phase analytic tools for exponential sums in `CircleMethod` under standard Lean axioms:
- Existence and uniqueness of interior stationary points for strictly convex `C^2` phases;
- Van der Corput first- and second-derivative oscillatory integral bounds (including sharp
  `4 / √(π λ₂)` and concave conjugate variants);
- Truncated Poisson summation via Euler--Maclaurin and Vaaler trigonometric approximation for
  convex and concave `C^2` phases on integer and natural-number intervals.

## Main declarations

- `CircleMethod.existsUnique_deriv_eq_Ioo`
- `CircleMethod.norm_integral_stdExp_le_of_first_deriv`
- `CircleMethod.norm_integral_stdExp_le_of_second_deriv_sharp`
- `CircleMethod.norm_integral_stdExp_le_of_second_deriv`
- `CircleMethod.norm_integral_stdExp_le_of_second_deriv_neg`
- `CircleMethod.norm_sum_Ioc_int_stdExp_sub_sum_integral_le`
- `CircleMethod.norm_sum_Ioc_stdExp_sub_sum_integral_le`
- `CircleMethod.norm_sum_Ioc_stdExp_sub_sum_integral_le_of_neg`
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace CircleMethod

/-! ### 1. Calculus Helpers on Closed Intervals -/

section CalculusHelpers

private lemma derivWithin_Icc_eq_deriv_of_mem_Ioo {φ : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Set.Ioo a b) : derivWithin φ (Set.Icc a b) x = deriv φ x :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

private lemma hasDerivAt_of_contDiffOn_Ioo {φ : ℝ → ℝ} {a b x : ℝ}
    (hcd : ContDiffOn ℝ 1 φ (Set.Icc a b)) (hx : x ∈ Set.Ioo a b) :
    HasDerivAt φ (deriv φ x) x :=
  (((hcd x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt one_ne_zero).differentiableAt
    (Icc_mem_nhds hx.1 hx.2)).hasDerivAt

private lemma deriv_eq_derivWithin_Icc_of_deriv_ne_zero {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcd : ContDiffOn ℝ 2 φ (Set.Icc a b)) (hne : ∀ t ∈ Set.Icc a b, deriv φ t ≠ 0) :
    ∀ t ∈ Set.Icc a b, deriv φ t = derivWithin φ (Set.Icc a b) t := fun t ht ↦
  (uniqueDiffOn_Icc hab t ht).eq_deriv (Set.Icc a b)
    (differentiableAt_of_deriv_ne_zero (hne t ht)).hasDerivAt.hasDerivWithinAt
    ((hcd t ht).differentiableWithinAt (by norm_num)).hasDerivWithinAt

private lemma deriv_eq_derivWithin_Icc_of_second_deriv_ne_zero {φ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcd : ContDiffOn ℝ 2 φ (Set.Icc a b))
    (hne : ∀ t ∈ Set.Icc a b, iteratedDeriv 2 φ t ≠ 0) :
    (∀ t ∈ Set.Icc a b, deriv φ t = derivWithin φ (Set.Icc a b) t) ∧
      ContinuousOn (deriv φ) (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, HasDerivAt (deriv φ) (iteratedDeriv 2 φ t) t) ∧
      ∀ t ∈ Set.Icc a b,
        iteratedDeriv 2 φ t = iteratedDerivWithin 2 φ (Set.Icc a b) t := by
  have hc_w := hcd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (deriv φ) t := fun t ht ↦
    differentiableAt_of_deriv_ne_zero
      (by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hne t ht)
  have heq1 : ∀ t ∈ Set.Icc a b, deriv φ t = derivWithin φ (Set.Icc a b) t := fun t ht ↦ by
    have h2 : Tendsto (deriv φ) (𝓝[Set.Ioo a b] t) (𝓝 (derivWithin φ (Set.Icc a b) t)) := by
      refine ((hc_w t ht).tendsto.mono_left (nhdsWithin_mono t Set.Ioo_subset_Icc_self)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact derivWithin_Icc_eq_deriv_of_mem_Ioo hx
    have hne_bot : (𝓝[Set.Ioo a b] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]; exact ht
    exact tendsto_nhds_unique
      ((hdiff t ht).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioo a b))) h2
  have hhas : ∀ t ∈ Set.Icc a b, HasDerivAt (deriv φ) (iteratedDeriv 2 φ t) t := fun t ht ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hdiff t ht).hasDerivAt
  have heq2 : ∀ t ∈ Set.Icc a b,
      iteratedDeriv 2 φ t = iteratedDerivWithin 2 φ (Set.Icc a b) t := fun t ht ↦ by
    have hdw2 : HasDerivWithinAt (derivWithin φ (Set.Icc a b))
        (iteratedDerivWithin 2 φ (Set.Icc a b) t) (Set.Icc a b) t := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact (((hcd.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)) t
        ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
    exact (uniqueDiffOn_Icc hab t ht).eq_deriv (Set.Icc a b)
      ((hhas t ht).hasDerivWithinAt.congr (fun x hx ↦ (heq1 x hx).symm) (heq1 t ht).symm) hdw2
  exact ⟨heq1, hc_w.congr fun t ht ↦ heq1 t ht, hhas, heq2⟩

private lemma lam_mul_sub_le_deriv_sub {φ : ℝ → ℝ} {a b lam₂ : ℝ} (hab : a < b)
    (hcd : ContDiffOn ℝ 2 φ (Set.Icc a b)) (hlam₂ : 0 < lam₂)
    (h2 : ∀ t ∈ Set.Icc a b, lam₂ ≤ iteratedDeriv 2 φ t) :
    ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      lam₂ * (y - x) ≤ deriv φ y - deriv φ x := by
  obtain ⟨_, hcont_d, hhas_d, _⟩ := deriv_eq_derivWithin_Icc_of_second_deriv_ne_zero hab hcd
    fun t ht ↦ (lt_of_lt_of_le hlam₂ (h2 t ht)).ne'
  intro x y hx hy hxy; rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have hsub := Set.Icc_subset_Icc hx.1 hy.2
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv φ) (iteratedDeriv 2 φ) hlt
      (hcont_d.mono hsub) (fun t ht ↦ hhas_d t (hsub ⟨ht.1.le, ht.2.le⟩))
    have hyx : 0 < y - x := sub_pos.mpr hlt; rw [eq_div_iff hyx.ne'] at hslope; rw [← hslope]
    exact mul_le_mul_of_nonneg_right (h2 ξ (hsub ⟨hξ.1.le, hξ.2.le⟩)) hyx.le

private lemma strictMonoOn_deriv_of_second_deriv_pos {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcd : ContDiffOn ℝ 2 φ (Set.Icc a b)) (h2 : ∀ t ∈ Set.Icc a b, 0 < iteratedDeriv 2 φ t) :
    StrictMonoOn (deriv φ) (Set.Icc a b) := by
  obtain ⟨_, hcont_d, hhas_d, _⟩ := deriv_eq_derivWithin_Icc_of_second_deriv_ne_zero hab hcd
    fun t ht ↦ (h2 t ht).ne'
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont_d fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hhas_d x ⟨hx.1.le, hx.2.le⟩).deriv]; exact h2 x ⟨hx.1.le, hx.2.le⟩

/-- Uniqueness and existence of the stationary point `x_m ∈ Set.Ioo a b` satisfying
`deriv φ x_m = m` when `0 < iteratedDeriv 2 φ` on `Set.Icc a b` and `deriv φ a < m < deriv φ b`. -/
theorem existsUnique_deriv_eq_Ioo {φ : ℝ → ℝ} {a b m : ℝ} (hab : a < b)
    (hcd : ContDiffOn ℝ 2 φ (Set.Icc a b)) (h2 : ∀ t ∈ Set.Icc a b, 0 < iteratedDeriv 2 φ t)
    (hma : deriv φ a < m) (hmb : m < deriv φ b) : ∃! x : ℝ, x ∈ Set.Ioo a b ∧ deriv φ x = m := by
  obtain ⟨_, hcont_d, _, _⟩ := deriv_eq_derivWithin_Icc_of_second_deriv_ne_zero hab hcd
    fun t ht ↦ (h2 t ht).ne'
  have hmono := strictMonoOn_deriv_of_second_deriv_pos hab hcd h2
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hab.le hcont_d ⟨hma.le, hmb.le⟩
  refine ⟨x, ⟨⟨lt_of_le_of_ne hx_mem.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hx_mem.2 (by rintro rfl; linarith)⟩, hx_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · exact absurd (hmono ⟨hy_mem.1.le, hy_mem.2.le⟩ hx_mem hlt) (by linarith)
  · rfl
  · exact absurd (hmono hx_mem ⟨hy_mem.1.le, hy_mem.2.le⟩ hgt) (by linarith)

end CalculusHelpers

/-! ### 2. Van der Corput First- and Second-Derivative Integral Bounds -/

section VanDerCorputIntegrals

private lemma stdExp_intervalIntegrable_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) : IntervalIntegrable (fun t ↦ stdExp (f t)) volume a b :=
  (continuous_stdExp.comp_continuousOn hf).intervalIntegrable_of_Icc hab

private lemma abs_add_abs_add_abs_sub_le_of_same_sign {x y L : ℝ}
    (hsign : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) (hx : |x| ≤ L) (hy : |y| ≤ L) :
    |x| + |y| + |x - y| ≤ 2 * L := by
  rcases hsign with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩
  · rw [abs_of_pos hx0] at hx ⊢; rw [abs_of_pos hy0] at hy ⊢
    rcases le_total x y with h | h <;>
      [rw [abs_of_nonpos (sub_nonpos.mpr h)]; rw [abs_of_nonneg (sub_nonneg.mpr h)]] <;> linarith
  · rw [abs_of_neg hx0] at hx ⊢; rw [abs_of_neg hy0] at hy ⊢
    rcases le_total x y with h | h <;>
      [rw [abs_of_nonpos (sub_nonpos.mpr h)]; rw [abs_of_nonneg (sub_nonneg.mpr h)]] <;> linarith

private lemma norm_integral_stdExp_le_of_first_deriv_within {a b lam₁ : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hlam₁ : 0 < lam₁) (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (hbd : ∀ t ∈ Set.Icc a b, lam₁ ≤ |derivWithin f (Set.Icc a b) t|)
    (hmono : MonotoneOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) ∨
      AntitoneOn (derivWithin f (Set.Icc a b)) (Set.Icc a b)) :
    ‖∫ t in a..b, stdExp (f t)‖ ≤ 1 / (Real.pi * lam₁) := by
  let f' := derivWithin f (Set.Icc a b); let f'' := iteratedDerivWithin 2 f (Set.Icc a b)
  have hf'_cont := hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hf''_cont :=
    hf.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) (uniqueDiffOn_Icc hab)
  have hf'_ne : ∀ t ∈ Set.Icc a b, f' t ≠ 0 := fun t ht heq ↦ by
    have h1 := hbd t ht; dsimp only [f'] at heq; rw [heq, abs_zero] at h1; linarith
  have hf'_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f' (f'' t) t := fun t ht ↦ by
    have hd := hasDerivAt_of_contDiffOn_Ioo (hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)) ht
    refine hd.congr_deriv ?_
    rw [← derivWithin_Icc_eq_deriv_of_mem_Ioo ht]
    simp only [f'', iteratedDerivWithin_succ, iteratedDerivWithin_zero]
  let u : ℝ → ℝ := fun t ↦ (f' t)⁻¹; let u' : ℝ → ℝ := fun t ↦ -f'' t / f' t ^ 2
  let v : ℝ → ℂ := fun t ↦ stdExp (f t)
  let v' : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I * (f' t : ℂ) * stdExp (f t)
  have hu_cont : ContinuousOn u (Set.Icc a b) := hf'_cont.inv₀ hf'_ne
  have hu'_cont : ContinuousOn u' (Set.Icc a b) :=
    hf''_cont.neg.div (hf'_cont.pow 2) fun t ht ↦ pow_ne_zero 2 (hf'_ne t ht)
  have hv_cont : ContinuousOn v (Set.Icc a b) := continuous_stdExp.comp_continuousOn hf.continuousOn
  have hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t := fun t ht ↦
    (hf'_deriv t ht).inv (hf'_ne t ⟨ht.1.le, ht.2.le⟩)
  have hv_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt v (v' t) t := fun t ht ↦ by
    have hf_d : HasDerivAt f (f' t) t := by
      rw [show f' t = deriv f t from derivWithin_Icc_eq_deriv_of_mem_Ioo ht]
      exact hasDerivAt_of_contDiffOn_Ioo (hf.of_le (by norm_num)) ht
    exact ((hasDerivAt_stdExp (f t)).scomp t hf_d).congr_deriv
      (by dsimp only [v']; rw [Complex.real_smul]; ring)
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (u := u) (v := v) (u' := u') (v' := v') (a := a) (b := b)
    (by simpa [uIcc_of_le hab.le] using hu_cont) (by simpa [uIcc_of_le hab.le] using hv_cont)
    (by simpa [min_eq_left hab.le, max_eq_right hab.le] using hu_deriv)
    (by simpa [min_eq_left hab.le, max_eq_right hab.le] using hv_deriv)
    (hu'_cont.intervalIntegrable_of_Icc hab.le)
    ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hf'_cont) |>.mul
      hv_cont).intervalIntegrable_of_Icc hab.le)
  have hlhs_eq :
      ∫ t in a..b, u t • v' t = (2 * Real.pi * Complex.I) * ∫ t in a..b, stdExp (f t) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab.le]; filter_upwards with t ht
    have hne : (f' t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hf'_ne t ⟨ht.1.le, ht.2⟩)
    dsimp only [u, v']; rw [Complex.real_smul, Complex.ofReal_inv]; field_simp [hne]
  have hsign : (∀ t ∈ Set.Icc a b, 0 < f' t) ∨ (∀ t ∈ Set.Icc a b, f' t < 0) := by
    rcases lt_or_gt_of_ne (hf'_ne a ⟨le_rfl, hab.le⟩) with ha_neg | ha_pos
    · refine Or.inr fun t ht ↦ ?_; by_contra! ht_ge
      obtain ⟨c, hc, hce⟩ := intermediate_value_Icc ht.1
        (hf'_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨ha_neg.le, ht_ge⟩
      exact hf'_ne c ⟨hc.1, hc.2.trans ht.2⟩ hce
    · refine Or.inl fun t ht ↦ ?_; by_contra! ht_le
      obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' ht.1
        (hf'_cont.mono (Set.Icc_subset_Icc_right ht.2)) ⟨ht_le, ha_pos.le⟩
      exact hf'_ne c ⟨hc.1, hc.2.trans ht.2⟩ hce
  have humono : AntitoneOn u (Set.Icc a b) ∨ MonotoneOn u (Set.Icc a b) := by
    rcases hmono with hf_inc | hf_dec
    · refine Or.inl fun x hx y hy hxy ↦ ?_; rcases hsign with hpos | hneg
      · exact inv_anti₀ (hpos x hx) (hf_inc hx hy hxy)
      · simpa only [u, inv_neg, neg_le_neg_iff] using
          inv_anti₀ (neg_pos.mpr (hneg y hy)) (neg_le_neg (hf_inc hx hy hxy))
    · refine Or.inr fun x hx y hy hxy ↦ ?_; rcases hsign with hpos | hneg
      · exact inv_anti₀ (hpos y hy) (hf_dec hx hy hxy)
      · simpa only [u, inv_neg, neg_le_neg_iff] using
          inv_anti₀ (neg_pos.mpr (hneg x hx)) (neg_le_neg (hf_dec hx hy hxy))
  have hu'_int_abs : ∫ t in a..b, |u' t| = |u b - u a| := by
    rcases humono with hu_anti | hu_mono
    · rw [intervalIntegral.integral_congr_Ioo_of_le hab.le fun t ht ↦ abs_of_nonpos <| by
          rw [← (hu_deriv t ht).deriv, ← derivWithin_Icc_eq_deriv_of_mem_Ioo ht]
          exact hu_anti.derivWithin_nonpos,
        intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
          hu_cont hu_deriv (hu'_cont.intervalIntegrable_of_Icc hab.le),
        abs_of_nonpos (sub_nonpos.mpr (hu_anti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le)), neg_sub]
    · rw [intervalIntegral.integral_congr_Ioo_of_le hab.le fun t ht ↦ abs_of_nonneg <| by
          rw [← (hu_deriv t ht).deriv, ← derivWithin_Icc_eq_deriv_of_mem_Ioo ht]
          exact hu_mono.derivWithin_nonneg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hu_cont hu_deriv
          (hu'_cont.intervalIntegrable_of_Icc hab.le),
        abs_of_nonneg (sub_nonneg.mpr (hu_mono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le))]
  have hint_u'_norm : ‖∫ t in a..b, u' t • v t‖ ≤ |u b - u a| :=
    (intervalIntegral.norm_integral_le_integral_norm hab.le).trans_eq <|
      (intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by
        dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, norm_stdExp, mul_one])).trans hu'_int_abs
  have hu_le (t : ℝ) (ht : t ∈ Set.Icc a b) : |u t| ≤ 1 / lam₁ := by
    dsimp only [u]; rw [abs_inv, ← one_div]; exact one_div_le_one_div_of_le hlam₁ (hbd t ht)
  have husign : (0 < u b ∧ 0 < u a) ∨ (u b < 0 ∧ u a < 0) :=
    hsign.imp (fun hp ↦ ⟨inv_pos.mpr (hp b ⟨hab.le, le_rfl⟩), inv_pos.mpr (hp a ⟨le_rfl, hab.le⟩)⟩)
      (fun hn ↦ ⟨inv_lt_zero.mpr (hn b ⟨hab.le, le_rfl⟩), inv_lt_zero.mpr (hn a ⟨le_rfl, hab.le⟩)⟩)
  have hnorm_rhs : ‖u b • v b - u a • v a - ∫ t in a..b, u' t • v t‖ ≤ 2 / lam₁ := by
    have htri := (norm_sub_le (u b • v b - u a • v a) (∫ t in a..b, u' t • v t)).trans
      (add_le_add (norm_sub_le (u b • v b) (u a • v a)) le_rfl)
    have hvb : ‖u b • v b‖ = |u b| := by
      dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, norm_stdExp, mul_one]
    have hva : ‖u a • v a‖ = |u a| := by
      dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, norm_stdExp, mul_one]
    have habs := abs_add_abs_add_abs_sub_le_of_same_sign husign
      (hu_le b ⟨hab.le, le_rfl⟩) (hu_le a ⟨le_rfl, hab.le⟩)
    rw [mul_one_div] at habs; linarith
  rw [hlhs_eq] at hibp; have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hnorm_lhs : ‖(2 * Real.pi * Complex.I) * ∫ t in a..b, stdExp (f t)‖ =
      2 * Real.pi * ‖∫ t in a..b, stdExp (f t)‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  calc ‖∫ t in a..b, stdExp (f t)‖
      = ‖(2 * Real.pi * Complex.I) * ∫ t in a..b, stdExp (f t)‖ / (2 * Real.pi) := by
          rw [hnorm_lhs]; field_simp [h2pi_pos.ne']
    _ ≤ (2 / lam₁) / (2 * Real.pi) := by
          rw [hibp]; exact div_le_div_of_nonneg_right hnorm_rhs h2pi_pos.le
    _ = 1 / (Real.pi * lam₁) := by field_simp [Real.pi_ne_zero, hlam₁.ne']

/-- First-derivative van der Corput oscillatory integral bound via integration by parts. -/
theorem norm_integral_stdExp_le_of_first_deriv {a b lam₁ : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hlam₁ : 0 < lam₁) (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (hbd : ∀ t ∈ Set.Icc a b, lam₁ ≤ |deriv f t|)
    (hmono : MonotoneOn (deriv f) (Set.Icc a b) ∨ AntitoneOn (deriv f) (Set.Icc a b)) :
    ‖∫ t in a..b, stdExp (f t)‖ ≤ 1 / (Real.pi * lam₁) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [intervalIntegral.integral_same, norm_zero]; positivity
  have heq := deriv_eq_derivWithin_Icc_of_deriv_ne_zero hlt hf fun t ht heq ↦ by
    have h1 := hbd t ht; rw [heq, abs_zero] at h1; linarith
  exact norm_integral_stdExp_le_of_first_deriv_within hlt hlam₁ hf
    (fun t ht ↦ by rw [← heq t ht]; exact hbd t ht)
    (hmono.imp (fun hm x hx y hy hxy ↦ by rw [← heq x hx, ← heq y hy]; exact hm hx hy hxy)
      (fun ha x hx y hy hxy ↦ by rw [← heq x hx, ← heq y hy]; exact ha hx hy hxy))

/-- Sharp second-derivative van der Corput oscillatory integral bound (`4 / √(π λ₂)`). -/
theorem norm_integral_stdExp_le_of_second_deriv_sharp {a b lam₂ : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hlam₂ : 0 < lam₂) (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (h2 : ∀ t ∈ Set.Icc a b, lam₂ ≤ iteratedDeriv 2 f t) :
    ‖∫ t in a..b, stdExp (f t)‖ ≤ 4 / Real.sqrt (Real.pi * lam₂) := by
  set δ : ℝ := 1 / Real.sqrt (Real.pi * lam₂); have hδ_pos : 0 < δ := by positivity
  rcases hab.eq_or_lt with rfl | hlt
  · rw [intervalIntegral.integral_same, norm_zero]; positivity
  obtain ⟨_, hcont_d, _, _⟩ := deriv_eq_derivWithin_Icc_of_second_deriv_ne_zero hlt hf
    fun t ht ↦ (lt_of_lt_of_le hlam₂ (h2 t ht)).ne'
  have hmono_d : MonotoneOn (deriv f) (Set.Icc a b) :=
    (strictMonoOn_deriv_of_second_deriv_pos hlt hf fun t ht ↦
      lt_of_lt_of_le hlam₂ (h2 t ht)).monotoneOn
  have hslope := lam_mul_sub_le_deriv_sub hlt hf hlam₂ h2
  have hδ_ibp : 1 / (Real.pi * (lam₂ * δ)) = δ := by
    have hs : 0 < Real.sqrt (Real.pi * lam₂) := by positivity
    dsimp only [δ]; field_simp [Real.pi_ne_zero, hlam₂.ne', hs.ne']
    rw [Real.sq_sqrt (by positivity)]
  have hsplit_bound {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
      (hx₀_l : x₀ = a ∨ ∀ t ∈ Set.Icc a x₀, deriv f t ≤ 0)
      (hx₀_r : x₀ = b ∨ ∀ t ∈ Set.Icc x₀ b, 0 ≤ deriv f t) :
      ‖∫ t in a..b, stdExp (f t)‖ ≤ 4 * δ := by
    set a₁ : ℝ := max a (x₀ - δ); set b₁ : ℝ := min b (x₀ + δ)
    have haa₁ : a ≤ a₁ := le_max_left _ _; have ha₁x₀ : a₁ ≤ x₀ := max_le hx₀.1 (by linarith)
    have hx₀b₁ : x₀ ≤ b₁ := le_min hx₀.2 (by linarith); have hb₁b : b₁ ≤ b := min_le_left _ _
    have ha₁b₁ : a₁ ≤ b₁ := ha₁x₀.trans hx₀b₁
    have hint (x y : ℝ) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
        IntervalIntegrable (fun t ↦ stdExp (f t)) volume x y := by
      rcases le_total x y with hxy | hyx
      · exact stdExp_intervalIntegrable_of_continuousOn hxy
          (hf.continuousOn.mono (Set.Icc_subset_Icc hx.1 hy.2))
      · exact (stdExp_intervalIntegrable_of_continuousOn hyx
          (hf.continuousOn.mono (Set.Icc_subset_Icc hy.1 hx.2))).symm
    have ha_m : a ∈ Set.Icc a b := ⟨le_rfl, hlt.le⟩
    have ha₁_m : a₁ ∈ Set.Icc a b := ⟨haa₁, ha₁b₁.trans hb₁b⟩
    have hb₁_m : b₁ ∈ Set.Icc a b := ⟨haa₁.trans ha₁b₁, hb₁b⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a b₁ ha_m hb₁_m)
        (hint b₁ b hb₁_m ⟨hlt.le, le_rfl⟩),
      ← intervalIntegral.integral_add_adjacent_intervals (hint a a₁ ha_m ha₁_m)
        (hint a₁ b₁ ha₁_m hb₁_m)]
    have hleft : ‖∫ t in a..a₁, stdExp (f t)‖ ≤ δ := by
      rcases haa₁.eq_or_lt with heq | hlt_l
      · rw [← heq, intervalIntegral.integral_same, norm_zero]; exact hδ_pos.le
      · have hx₀_sign := hx₀_l.resolve_left fun hxa ↦ by
          have hc : a < max a (a - δ) := by simpa [a₁, hxa] using hlt_l
          rw [max_eq_left (by linarith)] at hc; exact lt_irrefl a hc
        have ha₁_eq : a₁ = x₀ - δ := max_eq_right
          (by by_contra! hle; have : a₁ = a := max_eq_left hle.le; linarith)
        have hsub : Set.Icc a a₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ha₁_m.2
        refine (norm_integral_stdExp_le_of_first_deriv haa₁ (mul_pos hlam₂ hδ_pos)
          (hf.mono hsub) (fun t ht ↦ ?_) (Or.inl (hmono_d.mono hsub))).trans_eq hδ_ibp
        rw [abs_of_nonpos (hx₀_sign t ⟨ht.1, ht.2.trans ha₁x₀⟩)]
        linarith [hslope (hsub ht) hx₀ (ht.2.trans ha₁x₀), hx₀_sign x₀ ⟨hx₀.1, le_rfl⟩,
          mul_le_mul_of_nonneg_left (by linarith [ht.2, ha₁_eq] : δ ≤ x₀ - t) hlam₂.le]
    have hmid : ‖∫ t in a₁..b₁, stdExp (f t)‖ ≤ 2 * δ := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₁) (b := b₁)
        (C := (1 : ℝ)) (f := fun t ↦ stdExp (f t)) fun t _ ↦ (norm_stdExp _).le
      rw [abs_of_nonneg (sub_nonneg.mpr ha₁b₁), one_mul] at h
      linarith [le_max_right a (x₀ - δ), min_le_right b (x₀ + δ)]
    have hright : ‖∫ t in b₁..b, stdExp (f t)‖ ≤ δ := by
      rcases hb₁b.eq_or_lt with heq | hlt_r
      · rw [heq, intervalIntegral.integral_same, norm_zero]; exact hδ_pos.le
      · have hx₀_sign := hx₀_r.resolve_left fun hxb ↦ by
          have hc : min b (b + δ) < b := by simpa [b₁, hxb] using hlt_r
          rw [min_eq_left (by linarith)] at hc; exact lt_irrefl b hc
        have hb₁_eq : b₁ = x₀ + δ := min_eq_right
          (by by_contra! hle; have : b₁ = b := min_eq_left hle.le; linarith)
        have hsub : Set.Icc b₁ b ⊆ Set.Icc a b := Set.Icc_subset_Icc hb₁_m.1 le_rfl
        refine (norm_integral_stdExp_le_of_first_deriv hb₁b (mul_pos hlam₂ hδ_pos)
          (hf.mono hsub) (fun t ht ↦ ?_) (Or.inl (hmono_d.mono hsub))).trans_eq hδ_ibp
        rw [abs_of_nonneg (hx₀_sign t ⟨hx₀b₁.trans ht.1, ht.2⟩)]
        linarith [hslope hx₀ (hsub ht) (hx₀b₁.trans ht.1), hx₀_sign x₀ ⟨le_rfl, hx₀.2⟩,
          mul_le_mul_of_nonneg_left (by linarith [ht.1, hb₁_eq] : δ ≤ t - x₀) hlam₂.le]
    have htri := (norm_add_le ((∫ t in a..a₁, stdExp (f t)) + ∫ t in a₁..b₁, stdExp (f t))
      (∫ t in b₁..b, stdExp (f t))).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hmain : ‖∫ t in a..b, stdExp (f t)‖ ≤ 4 * δ := by
    rcases le_or_gt 0 (deriv f a) with ha0 | ha0
    · exact hsplit_bound ⟨le_rfl, hlt.le⟩ (Or.inl rfl)
        (Or.inr fun t ht ↦ ha0.trans (hmono_d ⟨le_rfl, hlt.le⟩ ht ht.1))
    · rcases le_or_gt (deriv f b) 0 with hb0 | hb0
      · exact hsplit_bound ⟨hlt.le, le_rfl⟩
          (Or.inr fun t ht ↦ (hmono_d ht ⟨hlt.le, le_rfl⟩ ht.2).trans hb0) (Or.inl rfl)
      · obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hlt.le hcont_d ⟨ha0.le, hb0.le⟩
        exact hsplit_bound hx₀_mem
          (Or.inr fun t ht ↦ (hmono_d ⟨ht.1, ht.2.trans hx₀_mem.2⟩ hx₀_mem ht.2).trans_eq hx₀_eq)
          (Or.inr fun t ht ↦ hx₀_eq.symm.trans_le
            (hmono_d hx₀_mem ⟨hx₀_mem.1.trans ht.1, ht.2⟩ ht.1))
  simpa only [δ, mul_one_div] using hmain

/-- Van der Corput second-derivative oscillatory integral bound (`4 / √λ₂`). -/
theorem norm_integral_stdExp_le_of_second_deriv {a b lam₂ : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hlam₂ : 0 < lam₂) (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (h2 : ∀ t ∈ Set.Icc a b, lam₂ ≤ iteratedDeriv 2 f t) :
    ‖∫ t in a..b, stdExp (f t)‖ ≤ 4 / Real.sqrt lam₂ :=
  (norm_integral_stdExp_le_of_second_deriv_sharp hab hlam₂ hf h2).trans
    (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hlam₂)
      (Real.sqrt_le_sqrt (le_mul_of_one_le_left hlam₂.le (by linarith [Real.two_le_pi]))))

/-- Conjugate van der Corput second-derivative oscillatory integral bound for concave phases. -/
theorem norm_integral_stdExp_le_of_second_deriv_neg {a b lam₂ : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hlam₂ : 0 < lam₂) (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (h2 : ∀ t ∈ Set.Icc a b, lam₂ ≤ -iteratedDeriv 2 f t) :
    ‖∫ t in a..b, stdExp (f t)‖ ≤ 4 / Real.sqrt lam₂ := by
  have hint := stdExp_intervalIntegrable_of_continuousOn hab hf.neg.continuousOn
  have hstar : star (∫ t in a..b, stdExp (-f t)) = ∫ t in a..b, stdExp (f t) := by
    have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint
    change Complex.conjCLE.toContinuousLinearMap (∫ t in a..b, stdExp (-f t)) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
    change star (stdExp (-f t)) = stdExp (f t); rw [star_stdExp, neg_neg]
  rw [← hstar, norm_star]
  refine norm_integral_stdExp_le_of_second_deriv hab hlam₂ hf.neg fun t ht ↦ ?_
  rw [show (fun s ↦ -f s) = -f from rfl, iteratedDeriv_neg]; exact h2 t ht

end VanDerCorputIntegrals

/-! ### 3. Truncated Poisson Summation via Euler--Maclaurin and Vaaler -/

section TruncatedPoisson

private lemma sin_sub_mul_cos_le_cube_div_three {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.sin θ - θ * Real.cos θ ≤ θ ^ 3 / 3 := by
  let h : ℝ → ℝ := fun x ↦ x ^ 3 / 3 - (Real.sin x - x * Real.cos x)
  have hd : ∀ x : ℝ, HasDerivAt h (x * (x - Real.sin x)) x := fun x ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x :=
      ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sin t - t * Real.cos t) (x * Real.sin x) x :=
      ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))).congr_deriv
        (by dsimp; ring)
    exact (hd1.sub hd2).congr_deriv (by ring)
  have h0 := (monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hd x).deriv]
      exact mul_nonneg hx.le (sub_nonneg.mpr (Real.sin_le hx.le)))
    (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hθ hθ
  dsimp only [h] at h0; norm_num at h0; linarith

private lemma one_sub_vaalerWeight_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    0 ≤ 1 - vaalerWeight t ∧ 1 - vaalerWeight t ≤ 6 * t ^ 2 := by
  refine ⟨sub_nonneg.mpr (vaalerWeight_le_one (by linarith)), ?_⟩
  by_cases ht0 : t = 0
  · simp [ht0]
  set u : ℝ := |t|; set θ : ℝ := Real.pi * u
  have hu_pos : 0 < u := abs_pos.mpr ht0; have hθ_pos : 0 < θ := mul_pos Real.pi_pos hu_pos
  have hθ_half : θ ≤ Real.pi / 2 := by
    dsimp only [θ]; linarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hnum_nn : 0 ≤ Real.sin θ - θ * Real.cos θ := by
    let g : ℝ → ℝ := fun x ↦ Real.sin x - x * Real.cos x
    have hd : ∀ x : ℝ, HasDerivAt g (x * Real.sin x) x := fun x ↦
      ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))).congr_deriv
        (by dsimp; ring)
    simpa [g] using (monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) (by fun_prop)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hd x).deriv]
        exact mul_nonneg hx.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le))
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ hθ_pos.le
  have heq : 1 - vaalerWeight t = (1 - u) * (Real.sin θ - θ * Real.cos θ) / Real.sin θ := by
    rw [vaalerWeight_of_ne_zero ht0 (by linarith), Real.cot_eq_cos_div_sin]
    change 1 - (θ * (1 - u) * (Real.cos θ / Real.sin θ) + u) = _; field_simp [hsin_pos.ne']; ring
  have hpi3 : Real.pi ^ 3 / 6 ≤ 6 := by
    have hlt := Real.pi_lt_d2; have hsq : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith [Real.pi_pos]
    nlinarith [Real.pi_pos]
  rw [heq]
  calc (1 - u) * (Real.sin θ - θ * Real.cos θ) / Real.sin θ
      ≤ 1 * (θ ^ 3 / 3) / ((2 / Real.pi) * θ) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (by linarith : 1 - u ≤ 1) (sin_sub_mul_cos_le_cube_div_three hθ_pos.le)
            hnum_nn (by norm_num)) (by positivity) (Real.mul_le_sin hθ_pos.le hθ_half)
    _ = (Real.pi ^ 3 / 6) * u ^ 2 := by
        dsimp only [θ]; field_simp [Real.pi_ne_zero, hu_pos.ne']; ring
    _ ≤ 6 * t ^ 2 := by rw [← sq_abs t]; exact mul_le_mul_of_nonneg_right hpi3 (sq_nonneg u)

private lemma integral_vaalerError_intCast (J : ℕ) {M N : ℤ} :
    ∫ t in (M : ℝ)..(N : ℝ), vaalerError J t = ((N - M : ℤ) : ℝ) / (2 * ((J : ℝ) + 1)) := by
  have hcos_int : ∀ h ∈ Finset.Icc 1 J,
      ∫ t in (M : ℝ)..(N : ℝ), Real.cos (2 * Real.pi * (h : ℝ) * t) = 0 := fun h hh ↦ by
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (Finset.mem_Icc.mp hh).1
    have hd : ∀ t ∈ uIcc (M : ℝ) (N : ℝ),
        HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * (h : ℝ) * x) / (2 * Real.pi * (h : ℝ)))
          (Real.cos (2 * Real.pi * (h : ℝ) * t)) t := fun t _ ↦ by
      refine (((Real.hasDerivAt_sin (2 * Real.pi * (h : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * Real.pi * (h : ℝ)))).div_const _).congr_deriv ?_
      have hden : 2 * Real.pi * (h : ℝ) ≠ 0 := by positivity
      field_simp [hden]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hZ (z : ℤ) : Real.sin (2 * Real.pi * (h : ℝ) * (z : ℝ)) = 0 := by
      rw [show 2 * Real.pi * (h : ℝ) * (z : ℝ) = 0 + ((h : ℤ) * z : ℤ) * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    rw [hZ M, hZ N, zero_div, sub_self]
  simp_rw [vaalerError_def]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _),
    Finset.sum_eq_zero fun h hh ↦ by
      rw [intervalIntegral.integral_const_mul, hcos_int h hh, mul_zero],
    mul_zero, add_zero]; push_cast; ring

private lemma sum_Icc_two_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, (1 / (k : ℝ)) ≤ Real.log n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h1 | hm
    · have hm0 : m = 0 := by omega
      subst hm0; simp
    have hm1 : 1 ≤ m := by omega
    rw [show Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) from by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hlog := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / m)
    rw [Real.log_div (by positivity) hm_pos.ne'] at hlog
    have hid : 1 - (((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ = 1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hm_pos.ne']; ring
    linarith [ih hm1]

private lemma sum_Icc_one_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ≤ 1 + Real.log n := by
  rw [show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) from by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  simpa using add_le_add (le_refl (1 : ℝ)) (sum_Icc_two_div_le n hn)

private lemma sum_Icc_inv_sq_le (A B : ℕ) (hA : 1 ≤ A) :
    ∑ m ∈ Finset.Icc (A + 1) B, (1 / (m : ℝ) ^ 2) ≤ 1 / (A : ℝ) := by
  have hsub_le : ∀ n : ℕ, A ≤ n →
      ∑ m ∈ Finset.Icc (A + 1) n, (1 / (m : ℝ) ^ 2) ≤ 1 / (A : ℝ) - 1 / (n : ℝ) := by
    intro n hn; induction n with
    | zero => omega
    | succ r ihr =>
      rcases eq_or_lt_of_le hn with rfl | hr
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
      rw [show Finset.Icc (A + 1) (r + 1) = insert (r + 1) (Finset.Icc (A + 1) r) from by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      have hstep : 1 / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
        rw [show 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) by
          push_cast; field_simp [hr_pos.ne']; ring]
        exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
      linarith [ihr (by omega)]
  rcases le_or_gt B A with hle | hgt
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · linarith [hsub_le B hgt.le, show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity]

private lemma sum_Icc_inv_sub_inv_le_right {A B : ℤ} {α β : ℝ} (hαβ : α < β) (hβA : ⌈β⌉ + 2 ≤ A) :
    ∑ m ∈ Finset.Icc A B, (1 / ((m : ℝ) - β) - 1 / ((m : ℝ) - α)) ≤
      Real.log ((⌈β - α⌉₊ : ℝ) + 1) := by
  set p : ℕ := ⌈β - α⌉₊; have hp_pos : 1 ≤ p := Nat.ceil_pos.mpr (sub_pos.mpr hαβ)
  have hβα_le : β - α ≤ p := Nat.le_ceil (β - α); let g : ℤ → ℝ := fun m ↦ 1 / ((m : ℝ) - β)
  have hg_pos : ∀ m : ℤ, ⌈β⌉ + 2 ≤ m → 0 < g m := fun m hm ↦ by
    have h1 : (⌈β⌉ : ℝ) + 2 ≤ m := by exact_mod_cast hm
    have hpos : (0 : ℝ) < (m : ℝ) - β := by linarith [Int.le_ceil β]
    dsimp only [g]; positivity
  have hterm_le : ∀ m ∈ Finset.Icc A B,
      1 / ((m : ℝ) - β) - 1 / ((m : ℝ) - α) ≤ g m - g (m + (p : ℤ)) := fun m hm ↦ by
    have h1 : (⌈β⌉ : ℝ) + 2 ≤ m := by exact_mod_cast hβA.trans (Finset.mem_Icc.mp hm).1
    have hmα : 0 < (m : ℝ) - α := by linarith [Int.le_ceil β]
    have hinv := one_div_le_one_div_of_le hmα (by push_cast; linarith :
      (m : ℝ) - α ≤ ((m + (p : ℤ) : ℤ) : ℝ) - β)
    dsimp only [g]; linarith
  have hshift : ∑ m ∈ Finset.Icc A B, (g m - g (m + (p : ℤ))) =
      ∑ m ∈ Finset.Icc A B, g m - ∑ m ∈ Finset.Icc (A + p) (B + p), g m := by
    rw [Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_nbij (fun m ↦ m + (p : ℤ))
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega) (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun k hk ↦ ⟨k - p, Finset.mem_Icc.mpr
        (by have := Finset.mem_Icc.mp (Finset.mem_coe.mp hk); omega), sub_add_cancel k p⟩)
      (fun _ _ ↦ rfl)
  set s₁ := Finset.Icc A B ∩ Finset.Icc (A + p) (B + p)
  set s₂ := Finset.Icc A B \ Finset.Icc (A + p) (B + p)
  set s₃ := Finset.Icc (A + p) (B + p) \ Finset.Icc A B
  have hs1 : ∑ m ∈ s₂, g m + ∑ m ∈ s₁, g m = ∑ m ∈ Finset.Icc A B, g m := by
    have h := Finset.sum_sdiff (f := g) (Finset.inter_subset_left : s₁ ⊆ Finset.Icc A B)
    rwa [Finset.sdiff_inter_self_left] at h
  have hs2 : ∑ m ∈ s₃, g m + ∑ m ∈ s₁, g m = ∑ m ∈ Finset.Icc (A + p) (B + p), g m := by
    have h := Finset.sum_sdiff (f := g)
      (Finset.inter_subset_right : s₁ ⊆ Finset.Icc (A + p) (B + p))
    rwa [Finset.sdiff_inter_self_right] at h
  have hs₃_nn : 0 ≤ ∑ m ∈ s₃, g m := Finset.sum_nonneg fun m hm ↦ by
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hm; exact (hg_pos m (by omega)).le
  have hs₂_sub : s₂ ⊆ Finset.Icc A (A + p - 1) := fun m hm ↦ by
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hm; rw [Finset.mem_Icc]; omega
  have hhead_le :
      ∑ m ∈ Finset.Icc A (A + p - 1), g m ≤ ∑ k ∈ Finset.Icc 2 (p + 1), (1 / (k : ℝ)) := by
    rw [show ∑ m ∈ Finset.Icc A (A + p - 1), g m = ∑ k ∈ Finset.Icc 2 (p + 1), g (A + k - 2) from
      Finset.sum_nbij (fun m ↦ (m - A + 2).toNat)
        (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
        (fun a ha b hb hab ↦ by
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega)
        (fun k hk ↦ by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          exact ⟨A + (k : ℤ) - 2, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega,
            by dsimp only; omega⟩)
        (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; congr 1; omega)]
    refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
    have h1 : (⌈β⌉ : ℝ) + 2 ≤ A := by exact_mod_cast hβA
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
      (by push_cast; linarith [Int.le_ceil β])
  calc ∑ m ∈ Finset.Icc A B, (1 / ((m : ℝ) - β) - 1 / ((m : ℝ) - α))
      ≤ ∑ m ∈ Finset.Icc A B, (g m - g (m + (p : ℤ))) := Finset.sum_le_sum hterm_le
    _ = ∑ m ∈ s₂, g m - ∑ m ∈ s₃, g m := by linarith [hshift, hs1, hs2]
    _ ≤ ∑ m ∈ Finset.Icc A (A + p - 1), g m :=
        (sub_le_self _ hs₃_nn).trans (Finset.sum_le_sum_of_subset_of_nonneg hs₂_sub fun m hm _ ↦
          (hg_pos m (by rw [Finset.mem_Icc] at hm; omega)).le)
    _ ≤ ∑ k ∈ Finset.Icc 2 (p + 1), (1 / (k : ℝ)) := hhead_le
    _ ≤ Real.log ((p + 1 : ℕ) : ℝ) := sum_Icc_two_div_le (p + 1) (by omega)
    _ = Real.log ((p : ℝ) + 1) := by push_cast; rfl

private lemma sum_Icc_inv_sub_inv_le_left {C D : ℤ} {α β : ℝ} (hαβ : α < β) (hDα : D ≤ ⌊α⌋ - 2) :
    ∑ m ∈ Finset.Icc C D, (1 / (α - (m : ℝ)) - 1 / (β - (m : ℝ))) ≤
      Real.log ((⌈β - α⌉₊ : ℝ) + 1) := by
  rw [show ∑ m ∈ Finset.Icc C D, (1 / (α - (m : ℝ)) - 1 / (β - (m : ℝ))) =
      ∑ k ∈ Finset.Icc (-D) (-C), (1 / ((k : ℝ) - (-α)) - 1 / ((k : ℝ) - (-β))) from
    Finset.sum_nbij (fun m ↦ -m) (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun k hk ↦ ⟨-k, by simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega, neg_neg k⟩)
      (fun _ _ ↦ by push_cast; ring_nf), show β - α = -α - -β by ring]
  exact sum_Icc_inv_sub_inv_le_right (neg_lt_neg hαβ) (by rw [Int.ceil_neg]; omega)

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp zero_lt_two]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma log_four_lt_two : Real.log 4 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  calc (4 : ℝ) = 2 * 2 := by norm_num
    _ < Real.exp 1 * Real.exp 1 := mul_lt_mul hexp hexp.le zero_lt_two (Real.exp_pos 1).le
    _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num

private lemma intervalIntegrable_periodicBernoulli_mul_deriv {f : ℝ → ℝ} {M N : ℤ} (hMN : M < N)
    (hf : ContDiffOn ℝ 1 f (Set.Icc (M : ℝ) (N : ℝ))) :
    IntervalIntegrable (fun t ↦ Asymptotics.periodicBernoulli 1 t * deriv f t)
      volume (M : ℝ) (N : ℝ) := by
  have hMNr : (M : ℝ) < (N : ℝ) := by exact_mod_cast hMN
  have h0 := (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hMNr) le_rfl).intervalIntegrable_of_Icc
    (μ := volume) hMNr.le
  have hbdd (μ : Measure ℝ) : ∀ᵐ t ∂μ, ‖Asymptotics.periodicBernoulli 1 t‖ ≤ 1 / 2 :=
    Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]; exact Asymptotics.abs_periodicBernoulli_one_le t
  have h1 : IntervalIntegrable (fun t ↦ Asymptotics.periodicBernoulli 1 t *
      derivWithin f (Set.Icc (M : ℝ) (N : ℝ)) t) volume (M : ℝ) (N : ℝ) :=
    ⟨h0.1.bdd_mul (Asymptotics.measurable_periodicBernoulli 1).aestronglyMeasurable (hbdd _),
      h0.2.bdd_mul (Asymptotics.measurable_periodicBernoulli 1).aestronglyMeasurable (hbdd _)⟩
  refine h1.congr_uIoo fun t ht ↦ ?_
  rw [uIoo_of_le hMNr.le] at ht
  dsimp only
  rw [derivWithin_Icc_eq_deriv_of_mem_Ioo ht]

private lemma stdExp_sum_eulerMaclaurin_int {φ : ℝ → ℝ} {M N : ℤ} (hMN : M < N)
    (hcd : ContDiffOn ℝ 2 φ (Set.Icc (M : ℝ) (N : ℝ))) :
    ∑ n ∈ Finset.Ioc M N, stdExp (φ n) =
      (∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t)) + (stdExp (φ N) - stdExp (φ M)) / 2 +
      ∫ t in (M : ℝ)..(N : ℝ), (Asymptotics.periodicBernoulli 1 t : ℂ) *
        (2 * Real.pi * Complex.I * ((deriv φ t : ℝ) : ℂ) * stdExp (φ t)) := by
  have hMNr : (M : ℝ) < (N : ℝ) := by exact_mod_cast hMN
  let f_re : ℝ → ℝ := fun t ↦ Real.cos (2 * Real.pi * φ t)
  let f_im : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * φ t)
  have hre_cd : ContDiffOn ℝ 1 f_re (Set.Icc (M : ℝ) (N : ℝ)) :=
    Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul (hcd.of_le (by norm_num)))
  have him_cd : ContDiffOn ℝ 1 f_im (Set.Icc (M : ℝ) (N : ℝ)) :=
    Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul (hcd.of_le (by norm_num)))
  have hem_re :=
    Asymptotics.sum_Ioc_floor_eq_integral_sub_periodicBernoulli_add_integral hMNr.le hre_cd
  have hem_im :=
    Asymptotics.sum_Ioc_floor_eq_integral_sub_periodicBernoulli_add_integral hMNr.le him_cd
  have hpb (z : ℤ) : Asymptotics.periodicBernoulli 1 (z : ℝ) = -1 / 2 := by
    rw [Asymptotics.periodicBernoulli_one_eq, Int.fract_intCast]; norm_num
  rw [Int.floor_intCast, Int.floor_intCast, hpb M, hpb N] at hem_re hem_im
  have hstd_split : ∀ t : ℝ, stdExp (φ t) = (f_re t : ℂ) + Complex.I * (f_im t : ℂ) := fun t ↦ by
    rw [stdExp_def, show 2 * Real.pi * Complex.I * (φ t : ℂ) =
        ((2 * Real.pi * φ t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hcont_re := hre_cd.continuousOn.intervalIntegrable_of_Icc (μ := volume) hMNr.le
  have hcont_im := him_cd.continuousOn.intervalIntegrable_of_Icc (μ := volume) hMNr.le
  have hint_re := intervalIntegrable_periodicBernoulli_mul_deriv hMN hre_cd
  have hint_im := intervalIntegrable_periodicBernoulli_mul_deriv hMN him_cd
  have hofReal_int {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (M : ℝ) (N : ℝ)) :
      IntervalIntegrable (fun t ↦ Complex.ofRealCLM (g t)) volume (M : ℝ) (N : ℝ) :=
    ⟨Complex.ofRealCLM.integrable_comp hg.1, Complex.ofRealCLM.integrable_comp hg.2⟩
  have hderiv_comb : ∀ t ∈ Set.Ioo (M : ℝ) (N : ℝ),
      ((deriv f_re t : ℝ) : ℂ) + Complex.I * ((deriv f_im t : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ((deriv φ t : ℝ) : ℂ) * stdExp (φ t) := fun t ht ↦ by
    have hφ_d := hasDerivAt_of_contDiffOn_Ioo (hcd.of_le (by norm_num)) ht
    have hd_re : HasDerivAt f_re (-Real.sin (2 * Real.pi * φ t) * (2 * Real.pi * deriv φ t)) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_cos (2 * Real.pi * φ t)).comp t (hφ_d.const_mul (2 * Real.pi))
    have hd_im : HasDerivAt f_im (Real.cos (2 * Real.pi * φ t) * (2 * Real.pi * deriv φ t)) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sin (2 * Real.pi * φ t)).comp t (hφ_d.const_mul (2 * Real.pi))
    rw [hd_re.deriv, hd_im.deriv, hstd_split]; dsimp only [f_re, f_im]; push_cast
    ring_nf; rw [Complex.I_sq]; ring
  have hsum_comb : ∑ n ∈ Finset.Ioc M N, stdExp (φ n) =
      ((∑ n ∈ Finset.Ioc M N, f_re n : ℝ) : ℂ) +
        Complex.I * ((∑ n ∈ Finset.Ioc M N, f_im n : ℝ) : ℂ) := by
    simp_rw [hstd_split, Finset.sum_add_distrib, ← Finset.mul_sum]; push_cast; rfl
  have h1 : ((∫ t in (M : ℝ)..(N : ℝ), f_re t : ℝ) : ℂ) +
        Complex.I * ((∫ t in (M : ℝ)..(N : ℝ), f_im t : ℝ) : ℂ) =
      ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t) := by
    change Complex.ofRealCLM (∫ t in (M : ℝ)..(N : ℝ), f_re t) +
        Complex.I * Complex.ofRealCLM (∫ t in (M : ℝ)..(N : ℝ), f_im t) = _
    rw [← Complex.ofRealCLM.intervalIntegral_comp_comm hcont_re,
      ← Complex.ofRealCLM.intervalIntegral_comp_comm hcont_im,
      ← intervalIntegral.integral_const_mul Complex.I,
      ← intervalIntegral.integral_add (hofReal_int hcont_re)
        ((hofReal_int hcont_im).const_mul Complex.I)]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by
      simp only [Complex.ofRealCLM_apply]; exact (hstd_split t).symm)
  have h2 : ((∫ t in (M : ℝ)..(N : ℝ), Asymptotics.periodicBernoulli 1 t * deriv f_re t : ℝ) : ℂ) +
        Complex.I * ((∫ t in (M : ℝ)..(N : ℝ),
          Asymptotics.periodicBernoulli 1 t * deriv f_im t : ℝ) : ℂ) =
      ∫ t in (M : ℝ)..(N : ℝ), (Asymptotics.periodicBernoulli 1 t : ℂ) *
        (2 * Real.pi * Complex.I * ((deriv φ t : ℝ) : ℂ) * stdExp (φ t)) := by
    change Complex.ofRealCLM (∫ t in (M : ℝ)..(N : ℝ),
        Asymptotics.periodicBernoulli 1 t * deriv f_re t) +
      Complex.I * Complex.ofRealCLM (∫ t in (M : ℝ)..(N : ℝ),
        Asymptotics.periodicBernoulli 1 t * deriv f_im t) = _
    rw [← Complex.ofRealCLM.intervalIntegral_comp_comm hint_re,
      ← Complex.ofRealCLM.intervalIntegral_comp_comm hint_im,
      ← intervalIntegral.integral_const_mul Complex.I,
      ← intervalIntegral.integral_add (hofReal_int hint_re)
        ((hofReal_int hint_im).const_mul Complex.I)]
    exact intervalIntegral.integral_congr_Ioo_of_le hMNr.le fun t ht ↦ by
      simp only [Complex.ofRealCLM_apply]; push_cast; rw [← hderiv_comb t ht]; ring
  have hre_c : ((∑ n ∈ Finset.Ioc M N, f_re n : ℝ) : ℂ) =
      ((∫ x in (M : ℝ)..(N : ℝ), f_re x : ℝ) : ℂ) - (-1 / 2 : ℂ) * (f_re N : ℂ) +
      (-1 / 2 : ℂ) * (f_re M : ℂ) + ((∫ x in (M : ℝ)..(N : ℝ),
        Asymptotics.periodicBernoulli 1 x * deriv f_re x : ℝ) : ℂ) := by exact_mod_cast hem_re
  have him_c : Complex.I * ((∑ n ∈ Finset.Ioc M N, f_im n : ℝ) : ℂ) =
      Complex.I * (((∫ x in (M : ℝ)..(N : ℝ), f_im x : ℝ) : ℂ) - (-1 / 2 : ℂ) * (f_im N : ℂ) +
      (-1 / 2 : ℂ) * (f_im M : ℂ) + ((∫ x in (M : ℝ)..(N : ℝ),
        Asymptotics.periodicBernoulli 1 x * deriv f_im x : ℝ) : ℂ)) :=
    congrArg (Complex.I * ·) (by exact_mod_cast hem_im)
  have hdiff_split : (stdExp (φ N) - stdExp (φ M)) / 2 =
      (-(-1 / 2 : ℂ) * (f_re N : ℂ) + (-1 / 2 : ℂ) * (f_re M : ℂ)) +
      Complex.I * (-(-1 / 2 : ℂ) * (f_im N : ℂ) + (-1 / 2 : ℂ) * (f_im M : ℂ)) := by
    rw [hstd_split N, hstd_split M]; ring
  linear_combination hsum_comb + hre_c + him_c + h1 + h2 - hdiff_split

private lemma poisson_vaaler_expansion {φ : ℝ → ℝ} {M N : ℤ} {J : ℕ} {K : ℝ} (hMN : M < N)
    (hcd : ContDiffOn ℝ 2 φ (Set.Icc (M : ℝ) (N : ℝ)))
    (hcont_d : ContinuousOn (deriv φ) (Set.Icc (M : ℝ) (N : ℝ)))
    (hderiv_bd : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), |deriv φ t| ≤ K)
    (hJ : 4 * K * ((N : ℝ) - (M : ℝ)) ≤ (J : ℝ) + 1) :
    ‖(∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t)) +
        (∫ t in (M : ℝ)..(N : ℝ), (Asymptotics.periodicBernoulli 1 t : ℂ) *
          (2 * Real.pi * Complex.I * ((deriv φ t : ℝ) : ℂ) * stdExp (φ t))) -
        ∑ m ∈ Finset.Icc (-(J : ℤ)) J, (vaalerWeight ((m : ℝ) / ((J : ℝ) + 1)) : ℂ) *
          ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t)‖ ≤ 1 := by
  have hMNr : (M : ℝ) < (N : ℝ) := by exact_mod_cast hMN
  let G : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I * ((deriv φ t : ℝ) : ℂ) * stdExp (φ t)
  have hG_cont : ContinuousOn G (Set.Icc (M : ℝ) (N : ℝ)) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcont_d)).mul
      (continuous_stdExp.comp_continuousOn hcd.continuousOn)
  have hint_B1G : IntervalIntegrable (fun t ↦ (Asymptotics.periodicBernoulli 1 t : ℂ) * G t)
      volume (M : ℝ) (N : ℝ) := by
    have h0 := hG_cont.intervalIntegrable_of_Icc (μ := volume) hMNr.le
    have hbdd (μ : Measure ℝ) : ∀ᵐ t ∂μ, ‖(Asymptotics.periodicBernoulli 1 t : ℂ)‖ ≤ 1 / 2 :=
      Eventually.of_forall fun t ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Asymptotics.abs_periodicBernoulli_one_le t
    exact ⟨h0.1.bdd_mul (Complex.continuous_ofReal.measurable.comp
        (Asymptotics.measurable_periodicBernoulli 1)).aestronglyMeasurable (hbdd _),
      h0.2.bdd_mul (Complex.continuous_ofReal.measurable.comp
        (Asymptotics.measurable_periodicBernoulli 1)).aestronglyMeasurable (hbdd _)⟩
  have hint_sawG : IntervalIntegrable (fun t ↦ (vaalerSawtooth J t : ℂ) * G t)
      volume (M : ℝ) (N : ℝ) :=
    ((Complex.continuous_ofReal.comp (continuous_vaalerSawtooth J)).continuousOn.mul
      hG_cont).intervalIntegrable_of_Icc hMNr.le
  have hI_saw_eq : (∫ t in (M : ℝ)..(N : ℝ), (vaalerSawtooth J t : ℂ) * G t) =
      ∑ m ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, (vaalerWeight ((m : ℝ) / ((J : ℝ) + 1)) : ℂ) *
        ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t) := by
    have hexp : ∀ t : ℝ, (vaalerSawtooth J t : ℂ) * G t =
        ∑ ν ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, vaalerCoeff J ν * (2 * Real.pi * Complex.I *
          ((deriv φ t : ℝ) : ℂ) * stdExp (φ t + (ν : ℝ) * t)) := fun t ↦ by
      rw [vaalerSawtooth_eq_sum_stdExp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ν _ ↦ by dsimp only [G]; rw [stdExp_add]; ring
    have hint_nu : ∀ ν ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, IntervalIntegrable
        (fun t ↦ vaalerCoeff J ν * (2 * Real.pi * Complex.I * ((deriv φ t : ℝ) : ℂ) *
          stdExp (φ t + (ν : ℝ) * t))) volume (M : ℝ) (N : ℝ) := fun ν _ ↦
      (continuousOn_const.mul ((continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn hcont_d)).mul
        (continuous_stdExp.comp_continuousOn (hcd.continuousOn.add
          (continuousOn_const.mul continuousOn_id))))).intervalIntegrable_of_Icc hMNr.le
    simp_rw [hexp]; rw [intervalIntegral.integral_finsetSum hint_nu]
    have hterm_ibp : ∀ ν ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
        (∫ t in (M : ℝ)..(N : ℝ), vaalerCoeff J ν * (2 * Real.pi * Complex.I *
          ((deriv φ t : ℝ) : ℂ) * stdExp (φ t + (ν : ℝ) * t))) =
        vaalerCoeff J ν * (stdExp (φ N) - stdExp (φ M)) +
          (vaalerWeight ((ν : ℝ) / ((J : ℝ) + 1)) : ℂ) *
            ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t + (ν : ℝ) * t) := fun ν hν ↦ by
      rw [Finset.mem_erase, Finset.mem_Icc] at hν
      let Fν : ℝ → ℂ := fun t ↦ stdExp (φ t + (ν : ℝ) * t)
      let Fν' : ℝ → ℂ :=
        fun t ↦ 2 * Real.pi * Complex.I * ((deriv φ t + (ν : ℝ) : ℝ) : ℂ) * Fν t
      have hFν_cont : ContinuousOn Fν (Set.Icc (M : ℝ) (N : ℝ)) :=
        continuous_stdExp.comp_continuousOn (hcd.continuousOn.add
          (continuousOn_const.mul continuousOn_id))
      have hFν'_cont : ContinuousOn Fν' (Set.Icc (M : ℝ) (N : ℝ)) :=
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (hcont_d.add continuousOn_const))).mul hFν_cont
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hMNr.le hFν_cont
        (fun t ht ↦ by
          have hlin := (hasDerivAt_of_contDiffOn_Ioo (hcd.of_le (by norm_num)) ht).add
            (by simpa using (hasDerivAt_id t).const_mul (ν : ℝ))
          exact ((hasDerivAt_stdExp (φ t + (ν : ℝ) * t)).scomp t hlin).congr_deriv (by
            dsimp only [Fν', Fν]; rw [Complex.real_smul]; push_cast; ring))
        (hFν'_cont.intervalIntegrable_of_Icc hMNr.le)
      rw [show Fν N = stdExp (φ N) from by
          dsimp only [Fν]; rw [show (ν : ℝ) * N = ((ν * N : ℤ) : ℝ) by push_cast; ring,
            stdExp_add_intCast],
        show Fν M = stdExp (φ M) from by
          dsimp only [Fν]; rw [show (ν : ℝ) * M = ((ν * M : ℤ) : ℝ) by push_cast; ring,
            stdExp_add_intCast]] at hftc
      have hint_main : ∫ t in (M : ℝ)..(N : ℝ), (2 * Real.pi * Complex.I * ((deriv φ t : ℝ) : ℂ) *
          Fν t) = (stdExp (φ N) - stdExp (φ M)) -
            (2 * Real.pi * Complex.I * (ν : ℂ)) * ∫ t in (M : ℝ)..(N : ℝ), Fν t := by
        simp_rw [show ∀ t : ℝ, 2 * Real.pi * Complex.I * ((deriv φ t : ℝ) : ℂ) * Fν t =
          Fν' t - (2 * Real.pi * Complex.I * (ν : ℂ)) * Fν t from
          fun t ↦ by dsimp only [Fν', Fν]; push_cast; ring]
        rw [intervalIntegral.integral_sub (hFν'_cont.intervalIntegrable_of_Icc hMNr.le)
          ((hFν_cont.const_mul (2 * Real.pi * Complex.I * (ν : ℂ))).intervalIntegrable_of_Icc
            hMNr.le), hftc, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_const_mul, hint_main, mul_sub]
      have hcoeff : -(vaalerCoeff J ν * (2 * Real.pi * Complex.I * (ν : ℂ))) =
          (vaalerWeight ((ν : ℝ) / ((J : ℝ) + 1)) : ℂ) := by
        rw [vaalerCoeff_def]; split_ifs with hc
        · exact (hc.elim hν.1 fun hgt ↦ by linarith [abs_le.mpr hν.2]).elim
        · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          field_simp [hpi, Complex.I_ne_zero, Int.cast_ne_zero.mpr hν.1]
      linear_combination hcoeff * ∫ t in (M : ℝ)..(N : ℝ), Fν t
    rw [Finset.sum_congr rfl hterm_ibp, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hcoeff_sum0 : ∑ ν ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, vaalerCoeff J ν = 0 := by
      have hneg_eq : ∑ ν ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, vaalerCoeff J ν =
          ∑ ν ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, vaalerCoeff J (-ν) :=
        Finset.sum_nbij (fun ν ↦ -ν)
          (fun ν hν ↦ by simp only [Finset.mem_erase, Finset.mem_Icc] at hν ⊢; omega)
          (fun _ _ _ _ h ↦ neg_inj.mp h) (fun ν hν ↦ ⟨-ν, by
            have h1 := Finset.mem_erase.mp (Finset.mem_coe.mp hν)
            have h2 := Finset.mem_Icc.mp h1.2
            exact Finset.mem_erase.mpr
              ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, neg_neg ν⟩)
          (fun ν _ ↦ congrArg (vaalerCoeff J) (neg_neg ν).symm)
      simp_rw [vaalerCoeff_neg, Finset.sum_neg_distrib] at hneg_eq
      linear_combination (1 / 2 : ℂ) * hneg_eq
    rw [hcoeff_sum0, zero_mul, zero_add]
    refine Finset.sum_nbij (fun ν ↦ -ν)
      (fun ν hν ↦ by simp only [Finset.mem_erase, Finset.mem_Icc] at hν ⊢; omega)
      (fun _ _ _ _ h ↦ neg_inj.mp h) (fun m hm ↦ ⟨-m, by
        have h1 := Finset.mem_erase.mp (Finset.mem_coe.mp hm)
        have h2 := Finset.mem_Icc.mp h1.2
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, neg_neg m⟩)
      (fun ν _ ↦ by simp only [Int.cast_neg, neg_div, vaalerWeight_neg]; ring_nf)
  have hI_all_eq : (∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t)) +
        (∫ t in (M : ℝ)..(N : ℝ), (vaalerSawtooth J t : ℂ) * G t) =
      ∑ m ∈ Finset.Icc (-(J : ℤ)) J, (vaalerWeight ((m : ℝ) / ((J : ℝ) + 1)) : ℂ) *
        ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t) := by
    rw [hI_saw_eq, ← Finset.add_sum_erase (Finset.Icc (-(J : ℤ)) J) _
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : (0 : ℤ) ∈ Finset.Icc (-(J : ℤ)) J)]
    simp only [Int.cast_zero, zero_div, vaalerWeight_zero, Complex.ofReal_one, one_mul, zero_mul,
      sub_zero]
  have hdiff : (∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t)) +
        (∫ t in (M : ℝ)..(N : ℝ), (Asymptotics.periodicBernoulli 1 t : ℂ) * G t) -
        ∑ m ∈ Finset.Icc (-(J : ℤ)) J, (vaalerWeight ((m : ℝ) / ((J : ℝ) + 1)) : ℂ) *
          ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t) =
      ∫ t in (M : ℝ)..(N : ℝ),
        ((Asymptotics.periodicBernoulli 1 t - vaalerSawtooth J t : ℝ) : ℂ) * G t := by
    have hsub_eq : (∫ t in (M : ℝ)..(N : ℝ),
        ((Asymptotics.periodicBernoulli 1 t - vaalerSawtooth J t : ℝ) : ℂ) * G t) =
        (∫ t in (M : ℝ)..(N : ℝ), (Asymptotics.periodicBernoulli 1 t : ℂ) * G t) -
        (∫ t in (M : ℝ)..(N : ℝ), (vaalerSawtooth J t : ℂ) * G t) := by
      rw [← intervalIntegral.integral_sub hint_B1G hint_sawG]
      exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by push_cast; ring)
    linear_combination hI_all_eq - hsub_eq
  rw [hdiff]
  have hK_nn : 0 ≤ K := (abs_nonneg _).trans (hderiv_bd M ⟨le_rfl, hMNr.le⟩)
  have hnorm_le : ‖∫ t in (M : ℝ)..(N : ℝ),
      ((Asymptotics.periodicBernoulli 1 t - vaalerSawtooth J t : ℝ) : ℂ) * G t‖ ≤
      ∫ t in (M : ℝ)..(N : ℝ), (2 * Real.pi * K) * vaalerError J t := by
    refine intervalIntegral.norm_integral_le_of_norm_le hMNr.le ?_
      ((continuousOn_const.mul (continuous_vaalerError J).continuousOn).intervalIntegrable_of_Icc
        hMNr.le)
    filter_upwards with t ht
    have hG_bd : ‖G t‖ ≤ 2 * Real.pi * K := by
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, norm_stdExp, mul_one]
      exact mul_le_mul_of_nonneg_left (hderiv_bd t ⟨ht.1.le, ht.2⟩) (by positivity)
    rw [norm_mul, mul_comm, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul hG_bd (abs_vaalerSawtooth_sub_periodicBernoulli_le J t)
      (abs_nonneg _) (by positivity)
  rw [intervalIntegral.integral_const_mul, integral_vaalerError_intCast J] at hnorm_le
  have hJ1_pos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  refine hnorm_le.trans ?_
  calc 2 * Real.pi * K * (((N - M : ℤ) : ℝ) / (2 * ((J : ℝ) + 1)))
      = Real.pi * K * ((N : ℝ) - (M : ℝ)) / ((J : ℝ) + 1) := by
        push_cast; field_simp [hJ1_pos.ne']
    _ ≤ 4 * K * ((N : ℝ) - (M : ℝ)) / ((J : ℝ) + 1) := by gcongr; exact Real.pi_lt_four.le
    _ ≤ ((J : ℝ) + 1) / ((J : ℝ) + 1) := div_le_div_of_nonneg_right hJ hJ1_pos.le
    _ = 1 := div_self hJ1_pos.ne'

private lemma poisson_small_side_bound {S : Finset ℤ} {w : ℤ → ℝ} {γ β : ℝ} {K : ℝ} {K_nat : ℕ}
    (hγβ : γ ≤ β) (hK_nat : (K_nat : ℝ) < K + 1) (hβ_lo : -(K_nat : ℝ) ≤ β)
    (hw : ∀ m ∈ S, 0 ≤ w m ∧ w m ≤ 1)
    (hS : ∀ m ∈ S, ⌈β⌉ + 2 ≤ m ∧ m ≤ (2 * K_nat + 4 : ℤ)) :
    |∑ m ∈ S, w m * (γ - m)⁻¹| ≤ 3 * (1 + Real.log (K + 2)) := by
  let M_hi : ℕ := 3 * K_nat + 4
  have hle : |∑ m ∈ S, w m * (γ - m)⁻¹| ≤ ∑ m ∈ S, (1 / ((m : ℝ) - β)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm_ge : (⌈β⌉ : ℝ) + 2 ≤ m := by exact_mod_cast (hS m hm).1
    have hce : β ≤ ⌈β⌉ := Int.le_ceil β
    have hmβ : 0 < (m : ℝ) - β := by linarith
    have hmγ : 0 < (m : ℝ) - γ := by linarith
    rw [abs_mul, abs_of_nonneg (hw m hm).1, abs_inv, abs_of_neg (by linarith), neg_sub, ← one_div]
    exact (mul_le_of_le_one_left (div_nonneg zero_le_one hmγ.le) (hw m hm).2).trans
      (one_div_le_one_div_of_le hmβ (by linarith))
  have hce_lo : -(K_nat : ℤ) ≤ ⌈β⌉ := by
    exact_mod_cast (by push_cast; exact hβ_lo.trans (Int.le_ceil β) :
      ((-(K_nat : ℤ) : ℤ) : ℝ) ≤ (⌈β⌉ : ℝ))
  have hsub : S ⊆ (Finset.Icc 1 M_hi).image (fun k : ℕ ↦ ⌈β⌉ + 1 + (k : ℤ)) := fun m hm ↦ by
    have hm_s := hS m hm; rw [Finset.mem_image]
    exact ⟨(m - (⌈β⌉ + 1)).toNat, Finset.mem_Icc.mpr ⟨by omega, by dsimp [M_hi]; omega⟩, by omega⟩
  have hsum_img : ∑ m ∈ S, (1 / ((m : ℝ) - β)) ≤ ∑ k ∈ Finset.Icc 1 M_hi, (1 / (k : ℝ)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ ?_).trans ?_
    · rw [Finset.mem_image] at hm; rcases hm with ⟨k, hk, rfl⟩; rw [Finset.mem_Icc] at hk
      have hpos : (0 : ℝ) < ((⌈β⌉ + 1 + (k : ℤ) : ℤ) : ℝ) - β := by
        push_cast; linarith [Int.le_ceil β, show (1 : ℝ) ≤ k by exact_mod_cast hk.1]
      positivity
    · rw [Finset.sum_image (fun a _ b _ h ↦ by exact_mod_cast (by omega : (a : ℤ) = b))]
      refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hk.1)
        (by push_cast; linarith [Int.le_ceil β])
  have hK2 : 1 ≤ K + 2 := by linarith [show (0 : ℝ) ≤ K_nat by positivity]
  have hlog1 : Real.log (M_hi : ℝ) ≤ Real.log (4 * (K + 2)) :=
    Real.log_le_log (Nat.cast_pos.mpr (by dsimp [M_hi]; omega))
      (by dsimp only [M_hi]; push_cast; linarith [hK_nat])
  rw [Real.log_mul (by norm_num) (by linarith : K + 2 ≠ 0)] at hlog1
  calc |∑ m ∈ S, w m * (γ - m)⁻¹|
      ≤ ∑ k ∈ Finset.Icc 1 M_hi, (1 / (k : ℝ)) := hle.trans hsum_img
    _ ≤ 1 + Real.log (M_hi : ℝ) := sum_Icc_one_div_le M_hi (by dsimp [M_hi]; omega)
    _ ≤ 3 * (1 + Real.log (K + 2)) := by linarith [log_four_lt_two, Real.log_nonneg hK2]

/-- **Truncated Poisson summation** (integer endpoints) via Euler--Maclaurin and Vaaler
approximation for convex `C^2` phases on `[M, N]`. -/
theorem norm_sum_Ioc_int_stdExp_sub_sum_integral_le {M N : ℤ} {φ : ℝ → ℝ} (hMN : M < N)
    (hcd : ContDiffOn ℝ 2 φ (Set.Icc (M : ℝ) (N : ℝ)))
    (hφ'' : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 < iteratedDeriv 2 φ x) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n) -
        ∑ m ∈ Finset.Icc (⌊deriv φ M⌋ - 1) (⌈deriv φ N⌉ + 1),
          ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t)‖ ≤
      8 * (1 + Real.log (max |deriv φ M| |deriv φ N| + 2)) := by
  have hMNr : (M : ℝ) < (N : ℝ) := by exact_mod_cast hMN
  obtain ⟨_, hcont_d, hhas_d, heq2⟩ := deriv_eq_derivWithin_Icc_of_second_deriv_ne_zero hMNr hcd
    fun t ht ↦ (hφ'' t ht).ne'
  have hmono_d := strictMonoOn_deriv_of_second_deriv_pos hMNr hcd hφ''
  let α : ℝ := deriv φ M; let β : ℝ := deriv φ N; let K : ℝ := max |α| |β|
  have hαβ : α < β := hmono_d ⟨le_rfl, hMNr.le⟩ ⟨hMNr.le, le_rfl⟩ hMNr
  have hK_nn : 0 ≤ K := (abs_nonneg α).trans (le_max_left _ _)
  have hderiv_bd : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ),
      α ≤ deriv φ t ∧ deriv φ t ≤ β ∧ |deriv φ t| ≤ K := fun t ht ↦ by
    have hlo : α ≤ deriv φ t := hmono_d.monotoneOn ⟨le_rfl, hMNr.le⟩ ht ht.1
    have hhi : deriv φ t ≤ β := hmono_d.monotoneOn ht ⟨hMNr.le, le_rfl⟩ ht.2
    exact ⟨hlo, hhi, abs_le.mpr ⟨by linarith [neg_abs_le α, le_max_left |α| |β|],
      by linarith [le_abs_self β, le_max_right |α| |β|]⟩⟩
  have hcont_2 : ContinuousOn (iteratedDeriv 2 φ) (Set.Icc (M : ℝ) (N : ℝ)) :=
    (hcd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hMNr)).congr fun t ht ↦ heq2 t ht
  let K_nat : ℕ := ⌈K⌉₊; let K_sym : ℕ := 2 * K_nat + 4; let D_nat : ℕ := (N - M).toNat
  have hD_pos : 1 ≤ D_nat := by omega
  have hD_cast : (D_nat : ℝ) = (N : ℝ) - (M : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ N - M)
  let J : ℕ := 16 * (K_nat + 3) ^ 2 * (D_nat + 1)
  have hK_le : K ≤ K_nat := Nat.le_ceil K
  have hKnat_lt : (K_nat : ℝ) < K + 1 := Nat.ceil_lt_add_one hK_nn
  have hKsym_lt_J : K_sym + 1 ≤ J := by
    dsimp only [K_sym, J]; have : 2 * K_nat + 5 ≤ 16 * (K_nat + 3) ^ 2 * 2 := by nlinarith
    nlinarith [hD_pos]
  let S_in : Finset ℤ := Finset.Icc (⌊α⌋ - 1) (⌈β⌉ + 1)
  let S_all : Finset ℤ := Finset.Icc (-(J : ℤ)) J; let S_out : Finset ℤ := S_all \ S_in
  have hfl_ge : -(K_nat : ℤ) ≤ ⌊α⌋ := Int.le_floor.mpr (by exact_mod_cast
    (by linarith [neg_abs_le α, le_max_left |α| |β|, hK_le] : -(K_nat : ℝ) ≤ α))
  have hce_le : ⌈β⌉ ≤ (K_nat : ℤ) := Int.ceil_le.mpr (by exact_mod_cast
    (by linarith [le_abs_self β, le_max_right |α| |β|, hK_le] : β ≤ K_nat))
  have hSin_sub_Ksym : S_in ⊆ Finset.Icc (-(K_sym : ℤ)) K_sym := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm ⊢; omega
  have hSin_sub_all : S_in ⊆ S_all := fun m hm ↦ by
    have hm1 := hSin_sub_Ksym hm; rw [Finset.mem_Icc] at hm1 ⊢; omega
  have hlog_ge1 : 1 ≤ 1 + Real.log (K + 2) := by
    linarith [Real.log_nonneg (by linarith : 1 ≤ K + 2)]
  have hem := stdExp_sum_eulerMaclaurin_int hMN hcd
  have hJ_vaaler : 4 * K * ((N : ℝ) - (M : ℝ)) ≤ (J : ℝ) + 1 := by
    have h3 : (4 * (K_nat + 3) * (D_nat + 1) : ℝ) ≤ J := by
      exact_mod_cast (show 4 * (K_nat + 3) * (D_nat + 1) ≤ J by
        dsimp only [J]
        exact Nat.mul_le_mul_right (D_nat + 1) (by nlinarith))
    calc 4 * K * ((N : ℝ) - (M : ℝ)) ≤ 4 * (K_nat + 3 : ℝ) * (D_nat + 1 : ℝ) := by
          gcongr
          · linarith
          · linarith [hD_cast]
      _ ≤ J := h3
      _ ≤ (J : ℝ) + 1 := by linarith
  have hR_vaaler_norm := poisson_vaaler_expansion hMN hcd hcont_d
    (fun t ht ↦ (hderiv_bd t ht).2.2) hJ_vaaler
  set R_comb : ℂ := (∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t)) +
    (∫ t in (M : ℝ)..(N : ℝ), (Asymptotics.periodicBernoulli 1 t : ℂ) *
      (2 * Real.pi * Complex.I * ((deriv φ t : ℝ) : ℂ) * stdExp (φ t))) -
    ∑ m ∈ S_all, (vaalerWeight ((m : ℝ) / ((J : ℝ) + 1)) : ℂ) *
      ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t)
  let W_err : ℂ := ∑ m ∈ S_in, (vaalerWeight ((m : ℝ) / ((J : ℝ) + 1)) - 1 : ℂ) *
    ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t)
  let T_out : ℂ := ∑ m ∈ S_out, (vaalerWeight ((m : ℝ) / ((J : ℝ) + 1)) : ℂ) *
    ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t)
  have htotal_eq : ∑ n ∈ Finset.Ioc M N, stdExp (φ n) -
      ∑ m ∈ S_in, ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t) =
      (stdExp (φ N) - stdExp (φ M)) / 2 + R_comb + W_err + T_out := by
    have hsp := (Finset.sum_sdiff hSin_sub_all (f := fun m : ℤ ↦
      (vaalerWeight ((m : ℝ) / ((J : ℝ) + 1)) : ℂ) *
        ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t))).symm
    have hW_eq : (∑ m ∈ S_in, (vaalerWeight ((m : ℝ) / ((J : ℝ) + 1)) : ℂ) *
          ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t)) -
        (∑ m ∈ S_in, ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t)) = W_err := by
      dsimp only [W_err]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linear_combination hem + hsp + hW_eq
  have hW_err_norm : ‖W_err‖ ≤ 1 := by
    have hJ1_pos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    have hterm_le : ∀ m ∈ S_in,
        ‖(vaalerWeight ((m : ℝ) / ((J : ℝ) + 1)) - 1 : ℂ) *
          ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t)‖ ≤
        6 * ((K_nat : ℝ) + 3) ^ 2 / ((J : ℝ) + 1) ^ 2 * (D_nat : ℝ) := fun m hm ↦ by
      have hm' := Finset.mem_Icc.mp hm
      have hm_le : |(m : ℝ)| ≤ (K_nat : ℝ) + 3 := by
        have hlo : ((-(K_nat : ℤ) - 3 : ℤ) : ℝ) ≤ m := by
          exact_mod_cast (by omega : -(K_nat : ℤ) - 3 ≤ m)
        have hhi : (m : ℝ) ≤ ((K_nat : ℤ) + 3 : ℤ) := by
          exact_mod_cast (by omega : m ≤ (K_nat : ℤ) + 3)
        rw [abs_le]; push_cast at hlo hhi; exact ⟨by linarith, by linarith⟩
      have ht_half : |(m : ℝ) / ((J : ℝ) + 1)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hJ1_pos, div_le_iff₀ hJ1_pos]
        have hJ_big : 2 * ((K_nat : ℝ) + 3) ≤ (J : ℝ) + 1 := by
          dsimp only [J]; push_cast; nlinarith [show (1 : ℝ) ≤ D_nat by exact_mod_cast hD_pos]
        linarith
      have hwt := one_sub_vaalerWeight_le ht_half
      have hwt_abs : ‖(vaalerWeight ((m : ℝ) / ((J : ℝ) + 1)) - 1 : ℂ)‖ ≤
          6 * ((K_nat : ℝ) + 3) ^ 2 / ((J : ℝ) + 1) ^ 2 := by
        rw [show (vaalerWeight ((m : ℝ) / ((J : ℝ) + 1)) - 1 : ℂ) =
            ((vaalerWeight ((m : ℝ) / ((J : ℝ) + 1)) - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hwt.1]
        refine hwt.2.trans ?_; rw [div_pow, ← mul_div_assoc]
        have hsq : (m : ℝ) ^ 2 ≤ ((K_nat : ℝ) + 3) ^ 2 := by
          rw [← sq_abs (m : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) hm_le 2
        gcongr
      have hint_len : ‖∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t)‖ ≤ (D_nat : ℝ) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (M : ℝ)) (b := (N : ℝ))
          (C := (1 : ℝ)) (f := fun t ↦ stdExp (φ t - (m : ℝ) * t)) fun t _ ↦ (norm_stdExp _).le
        simpa [hD_cast, abs_of_nonneg (sub_nonneg.mpr hMNr.le)] using h
      rw [norm_mul]; exact mul_le_mul hwt_abs hint_len (norm_nonneg _) (by positivity)
    have hcard : (S_in.card : ℝ) ≤ 2 * ((K_nat : ℝ) + 3) := by
      have hc : (S_in.card : ℝ) ≤ (2 * K_nat + 3 : ℕ) := by
        exact_mod_cast (Finset.card_le_card (fun m hm ↦ by
          rw [Finset.mem_Icc] at hm ⊢; omega :
          S_in ⊆ Finset.Icc (-(K_nat : ℤ) - 1) ((K_nat : ℤ) + 1))).trans_eq
          (by rw [Int.card_Icc]; omega)
      push_cast at hc ⊢; linarith
    have hJ_ge : 16 * ((K_nat : ℝ) + 3) ^ 2 * ((D_nat : ℝ) + 1) ≤ (J : ℝ) + 1 := by
      dsimp only [J]; push_cast; linarith
    have hk3 : (1 : ℝ) ≤ (K_nat : ℝ) + 3 := by linarith
    have hd1 : (D_nat : ℝ) ≤ ((D_nat : ℝ) + 1) ^ 2 := by nlinarith
    calc ‖W_err‖
        ≤ ∑ _m ∈ S_in, (6 * ((K_nat : ℝ) + 3) ^ 2 / ((J : ℝ) + 1) ^ 2 * (D_nat : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
      _ = (S_in.card : ℝ) * (6 * ((K_nat : ℝ) + 3) ^ 2 / ((J : ℝ) + 1) ^ 2 * (D_nat : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * ((K_nat : ℝ) + 3)) *
            (6 * ((K_nat : ℝ) + 3) ^ 2 / ((J : ℝ) + 1) ^ 2 * (D_nat : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 12 * ((K_nat : ℝ) + 3) ^ 3 * (D_nat : ℝ) / ((J : ℝ) + 1) ^ 2 := by ring
      _ ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hJ1_pos)]
          calc 12 * ((K_nat : ℝ) + 3) ^ 3 * (D_nat : ℝ)
              ≤ 256 * ((K_nat : ℝ) + 3) ^ 3 * (((K_nat : ℝ) + 3) * ((D_nat : ℝ) + 1) ^ 2) := by
                gcongr
                · norm_num
                · exact hd1.trans (le_mul_of_one_le_left (by positivity) hk3)
            _ = (16 * ((K_nat : ℝ) + 3) ^ 2 * ((D_nat : ℝ) + 1)) ^ 2 := by ring
            _ ≤ ((J : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hJ_ge 2
  have hm_out_sep : ∀ m ∈ S_out, ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ),
      2 ≤ |deriv φ t - (m : ℝ)| ∧ deriv φ t - (m : ℝ) ≠ 0 := fun m hm t ht ↦ by
    simp only [S_out, S_all, S_in, Finset.mem_sdiff, Finset.mem_Icc] at hm
    have hbd_t := hderiv_bd t ht
    have h2 : 2 ≤ |deriv φ t - (m : ℝ)| := by
      rcases (by omega : m ≤ ⌊α⌋ - 2 ∨ ⌈β⌉ + 2 ≤ m) with hle | hge
      · have : (m : ℝ) ≤ (⌊α⌋ : ℝ) - 2 := by exact_mod_cast hle
        rw [abs_of_pos (by linarith [Int.floor_le α])]; linarith [Int.floor_le α]
      · have : (⌈β⌉ : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hge
        rw [abs_of_neg (by linarith [Int.le_ceil β])]; linarith [Int.le_ceil β]
    exact ⟨h2, abs_pos.mp (by linarith)⟩
  let u_m : ℤ → ℝ → ℝ := fun m t ↦ (deriv φ t - (m : ℝ))⁻¹
  let u_m' : ℤ → ℝ → ℝ := fun m t ↦ -iteratedDeriv 2 φ t / (deriv φ t - (m : ℝ)) ^ 2
  have hm_ibp : ∀ m ∈ S_out,
      ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t) =
        (1 / (2 * Real.pi * Complex.I)) *
          ((u_m m N : ℂ) * stdExp (φ N) - (u_m m M : ℂ) * stdExp (φ M) -
            ∫ t in (M : ℝ)..(N : ℝ), (u_m' m t : ℂ) * stdExp (φ t - (m : ℝ) * t)) := fun m hm ↦ by
    let v : ℝ → ℂ := fun t ↦ stdExp (φ t - (m : ℝ) * t)
    let v' : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I * ((deriv φ t - (m : ℝ) : ℝ) : ℂ) * v t
    have hu_cont : ContinuousOn (u_m m) (Set.Icc (M : ℝ) (N : ℝ)) :=
      (hcont_d.sub continuousOn_const).inv₀ fun t ht ↦ (hm_out_sep m hm t ht).2
    have hu'_cont : ContinuousOn (u_m' m) (Set.Icc (M : ℝ) (N : ℝ)) :=
      hcont_2.neg.div ((hcont_d.sub continuousOn_const).pow 2) fun t ht ↦
        pow_ne_zero 2 (hm_out_sep m hm t ht).2
    have hv_cont : ContinuousOn v (Set.Icc (M : ℝ) (N : ℝ)) :=
      continuous_stdExp.comp_continuousOn (hcd.continuousOn.sub
        (continuousOn_const.mul continuousOn_id))
    have hu_deriv : ∀ t ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt (u_m m) (u_m' m t) t := fun t ht ↦
      (((hhas_d t ⟨ht.1.le, ht.2.le⟩).sub_const (m : ℝ)).inv
        (hm_out_sep m hm t ⟨ht.1.le, ht.2.le⟩).2).congr_deriv (by dsimp [u_m'])
    have hv_deriv : ∀ t ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt v (v' t) t := fun t ht ↦ by
      have hlin := (hasDerivAt_of_contDiffOn_Ioo (hcd.of_le (by norm_num)) ht).sub
        (by simpa using (hasDerivAt_id t).const_mul (m : ℝ))
      exact ((hasDerivAt_stdExp (φ t - (m : ℝ) * t)).scomp t hlin).congr_deriv (by
        dsimp only [v', v]; rw [Complex.real_smul]; push_cast; ring)
    have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
      (u := u_m m) (v := v) (u' := u_m' m) (v' := v') (a := (M : ℝ)) (b := (N : ℝ))
      (by simpa [uIcc_of_le hMNr.le] using hu_cont) (by simpa [uIcc_of_le hMNr.le] using hv_cont)
      (by simpa [min_eq_left hMNr.le, max_eq_right hMNr.le] using hu_deriv)
      (by simpa [min_eq_left hMNr.le, max_eq_right hMNr.le] using hv_deriv)
      (hu'_cont.intervalIntegrable_of_Icc hMNr.le)
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (hcont_d.sub continuousOn_const)) |>.mul hv_cont).intervalIntegrable_of_Icc hMNr.le)
    have hlhs : ∫ t in (M : ℝ)..(N : ℝ), u_m m t • v' t =
        (2 * Real.pi * Complex.I) * ∫ t in (M : ℝ)..(N : ℝ), v t := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hMNr.le]; filter_upwards with t ht
      have hne_c : ((deriv φ t - (m : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hm_out_sep m hm t ⟨ht.1.le, ht.2⟩).2
      dsimp only [u_m, v']; rw [Complex.real_smul, Complex.ofReal_inv]; field_simp [hne_c]
    rw [hlhs,
      show v N = stdExp (φ N) from by
        dsimp only [v]; rw [show (m : ℝ) * N = ((m * N : ℤ) : ℝ) by push_cast; ring,
          stdExp_sub_intCast],
      show v M = stdExp (φ M) from by
        dsimp only [v]; rw [show (m : ℝ) * M = ((m * M : ℤ) : ℝ) by push_cast; ring,
          stdExp_sub_intCast]] at hibp
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ h2piI
    calc (2 * Real.pi * Complex.I) * ∫ t in (M : ℝ)..(N : ℝ), v t
        = u_m m N • stdExp (φ N) - u_m m M • stdExp (φ M) -
            ∫ t in (M : ℝ)..(N : ℝ), u_m' m t • v t := hibp
      _ = _ := by simp_rw [Complex.real_smul]; dsimp only [v]; field_simp [h2piI]
  let w_m : ℤ → ℝ := fun m ↦ vaalerWeight ((m : ℝ) / ((J : ℝ) + 1))
  have hw_bd : ∀ m ∈ S_all, 0 ≤ w_m m ∧ w_m m ≤ 1 := fun m hm ↦ by
    have hm' := Finset.mem_Icc.mp hm; have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    have ht1 : |(m : ℝ) / ((J : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hJ1, div_le_one hJ1]
      linarith [show |(m : ℝ)| ≤ J by exact_mod_cast abs_le.mpr hm']
    exact ⟨vaalerWeight_nonneg ht1, vaalerWeight_le_one ht1⟩
  let B_end : ℝ → ℝ := fun γ ↦ ∑ m ∈ S_out, w_m m * (γ - m)⁻¹
  let I_rem : ℂ := ∑ m ∈ S_out, (w_m m : ℂ) *
    ∫ t in (M : ℝ)..(N : ℝ), (u_m' m t : ℂ) * stdExp (φ t - (m : ℝ) * t)
  have hT_out_eq : T_out = (1 / (2 * Real.pi * Complex.I)) *
      ((B_end β : ℂ) * stdExp (φ N) - (B_end α : ℂ) * stdExp (φ M) - I_rem) := by
    dsimp only [T_out]
    rw [Finset.sum_congr rfl fun m hm ↦ congrArg ((vaalerWeight _ : ℂ) * ·) (hm_ibp m hm)]
    simp_rw [mul_left_comm (_ : ℂ) (1 / (2 * Real.pi * Complex.I)), ← Finset.mul_sum]
    congr 1
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    dsimp only [B_end, I_rem, w_m, u_m, α, β]; push_cast; rfl
  have hB_end_bound : ∀ γ : ℝ, α ≤ γ → γ ≤ β → |γ| ≤ K →
      |B_end γ| ≤ 8 * (1 + Real.log (K + 2)) := fun γ hαγ hγβ hγK ↦ by
    let S_small := S_out.filter (fun m ↦ |m| ≤ (K_sym : ℤ))
    let S_large := S_out.filter (fun m ↦ (K_sym : ℤ) < |m|)
    let S_sm_pos := S_small.filter (fun m ↦ ⌈β⌉ + 2 ≤ m)
    let S_sm_neg := S_small.filter (fun m ↦ m ≤ ⌊α⌋ - 2)
    have hsm_disj : Disjoint S_sm_pos S_sm_neg := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [S_sm_pos, S_sm_neg, Finset.mem_filter] at hm1 hm2
      linarith [Int.floor_le α, Int.le_ceil β, hαβ,
        show (⌈β⌉ + 2 : ℝ) ≤ m by exact_mod_cast hm1.2,
        show (m : ℝ) ≤ ⌊α⌋ - 2 by exact_mod_cast hm2.2]
    have hsm_union : S_small = S_sm_pos ∪ S_sm_neg := by
      ext m; simp only [S_small, S_sm_pos, S_sm_neg, Finset.mem_union, Finset.mem_filter,
        S_out, S_all, S_in, Finset.mem_sdiff, Finset.mem_Icc]; omega
    have hsm_pos_bd : |∑ m ∈ S_sm_pos, w_m m * (γ - m)⁻¹| ≤ 3 * (1 + Real.log (K + 2)) :=
      poisson_small_side_bound hγβ hKnat_lt
        (by linarith [neg_le_abs β, le_max_right |α| |β|, hK_le])
        (fun m hm ↦ hw_bd m (Finset.sdiff_subset (Finset.filter_subset _ _
          (Finset.filter_subset _ _ hm))))
        fun m hm ↦ by
          simp only [S_sm_pos, S_small, Finset.mem_filter] at hm; exact ⟨hm.2, (abs_le.mp hm.1.2).2⟩
    have hsm_neg_bd : |∑ m ∈ S_sm_neg, w_m m * (γ - m)⁻¹| ≤ 3 * (1 + Real.log (K + 2)) := by
      rw [show ∑ m ∈ S_sm_neg, w_m m * (γ - m)⁻¹ =
          -(∑ k ∈ S_sm_neg.image (fun m ↦ -m), w_m k * (-γ - k)⁻¹) from by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [w_m]; push_cast
        rw [neg_div, vaalerWeight_neg, ← neg_sub (m : ℝ) γ, inv_neg]; ring, abs_neg]
      refine poisson_small_side_bound (neg_le_neg hαγ) hKnat_lt
        (by linarith [le_abs_self α, le_max_left |α| |β|, hK_le])
        (fun k hk ↦ by
          rw [Finset.mem_image] at hk; rcases hk with ⟨m, hm, rfl⟩
          have ha := Finset.sdiff_subset (Finset.filter_subset _ _ (Finset.filter_subset _ _ hm))
          rw [Finset.mem_Icc] at ha; exact hw_bd (-m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        fun k hk ↦ by
          rw [Finset.mem_image] at hk; rcases hk with ⟨m, hm, rfl⟩
          simp only [S_sm_neg, S_small, Finset.mem_filter] at hm
          rw [Int.ceil_neg]; exact ⟨by omega, by have := (abs_le.mp hm.1.2).1; omega⟩
    have hlg_bd : |∑ m ∈ S_large, w_m m * (γ - m)⁻¹| ≤ 2 := by
      let S_pos := (Finset.Icc (K_sym + 1) J).image (fun m : ℕ ↦ (m : ℤ))
      let S_neg := (Finset.Icc (K_sym + 1) J).image (fun m : ℕ ↦ -(m : ℤ))
      have hU : S_large = S_pos ∪ S_neg := by
        ext z; simp only [S_large, S_pos, S_neg, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, S_out, S_all, S_in, Finset.mem_sdiff, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hzJ, _⟩, hzSym⟩; rcases le_or_gt 0 z with hz0 | hz0
          · exact Or.inl ⟨z.toNat, ⟨by rw [abs_of_nonneg hz0] at hzSym; omega, by omega⟩, by omega⟩
          · exact Or.inr ⟨(-z).toNat, ⟨by rw [abs_of_neg hz0] at hzSym; omega, by omega⟩, by omega⟩
        · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
          · refine ⟨⟨⟨by omega, by omega⟩, fun hmem ↦ ?_⟩,
              by rw [abs_of_nonneg (Int.natCast_nonneg m)]; omega⟩
            have := Finset.mem_Icc.mp (hSin_sub_Ksym (Finset.mem_Icc.mpr hmem)); omega
          · refine ⟨⟨⟨by omega, by omega⟩, fun hmem ↦ ?_⟩,
              by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg m)]; omega⟩
            have := Finset.mem_Icc.mp (hSin_sub_Ksym (Finset.mem_Icc.mpr hmem)); omega
      have hdisj : Disjoint S_pos S_neg := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [S_pos, S_neg, Finset.mem_image, Finset.mem_Icc] at hz1 hz2
        rcases hz1 with ⟨_, _, rfl⟩; rcases hz2 with ⟨_, _, hab⟩; omega
      rw [show ∑ m ∈ S_large, w_m m * (γ - m)⁻¹ =
          ∑ m ∈ Finset.Icc (K_sym + 1) J, w_m m * (2 * γ / (γ ^ 2 - (m : ℝ) ^ 2)) from by
        rw [hU, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ by exact_mod_cast h),
          Finset.sum_image (fun _ _ _ _ h ↦ by exact_mod_cast neg_inj.mp h),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hKm : (2 * K_nat + 5 : ℝ) ≤ m := by
          exact_mod_cast (by dsimp only [K_sym] at hm; exact (Finset.mem_Icc.mp hm).1)
        have hgm1 : γ - (m : ℝ) ≠ 0 := by linarith [abs_le.mp hγK, hK_le]
        have hgm2 : γ + (m : ℝ) ≠ 0 := by linarith [abs_le.mp hγK, hK_le]
        have hid : (γ - (m : ℝ))⁻¹ + (γ - -(m : ℝ))⁻¹ = 2 * γ / (γ ^ 2 - (m : ℝ) ^ 2) := by
          have hsq : γ ^ 2 - (m : ℝ) ^ 2 ≠ 0 := by
            rw [show γ ^ 2 - (m : ℝ) ^ 2 = (γ - m) * (γ + m) by ring]
            exact mul_ne_zero hgm1 hgm2
          rw [sub_neg_eq_add]; field_simp [hgm1, hgm2, hsq]; ring
        dsimp only [w_m]; push_cast; rw [neg_div, vaalerWeight_neg, ← mul_add, hid]]
      have hle : |∑ m ∈ Finset.Icc (K_sym + 1) J, w_m m * (2 * γ / (γ ^ 2 - (m : ℝ) ^ 2))| ≤
          ∑ m ∈ Finset.Icc (K_sym + 1) J, (4 * K / (m : ℝ) ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
        rw [Finset.mem_Icc] at hm; have hwt := hw_bd m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hKm : (2 * K_nat + 5 : ℝ) ≤ m := by
          exact_mod_cast (by dsimp only [K_sym] at hm; exact hm.1)
        have hm_pos : (0 : ℝ) < m := by linarith
        have hm_ge : (2 : ℝ) * K < m := by linarith [hK_le]
        have hγ2 : γ ^ 2 ≤ K ^ 2 := by rw [← sq_abs γ]; exact pow_le_pow_left₀ (abs_nonneg γ) hγK 2
        have hden : (m : ℝ) ^ 2 / 2 ≤ (m : ℝ) ^ 2 - γ ^ 2 := by nlinarith [sq_nonneg K]
        have hden_pos : 0 < (m : ℝ) ^ 2 - γ ^ 2 := by nlinarith
        rw [abs_mul, abs_of_nonneg hwt.1, abs_div, abs_mul, abs_of_pos two_pos,
          abs_of_neg (by nlinarith : γ ^ 2 - (m : ℝ) ^ 2 < 0), neg_sub]
        refine (mul_le_of_le_one_left (by positivity) hwt.2).trans ?_
        calc 2 * |γ| / ((m : ℝ) ^ 2 - γ ^ 2) ≤ 2 * K / ((m : ℝ) ^ 2 / 2) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hγK two_pos.le)
                (by positivity) hden
          _ = 4 * K / (m : ℝ) ^ 2 := by ring
      refine hle.trans ?_; simp_rw [div_eq_mul_inv (4 * K), ← one_div]; rw [← Finset.mul_sum]
      calc 4 * K * ∑ m ∈ Finset.Icc (K_sym + 1) J, (1 / (m : ℝ) ^ 2)
          ≤ 4 * K * (1 / (K_sym : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le K_sym J (by dsimp [K_sym]; omega))
              (by positivity)
        _ = 4 * K / (K_sym : ℝ) := by ring
        _ ≤ 2 := by
            rw [div_le_iff₀ (by dsimp only [K_sym]; positivity)]
            dsimp only [K_sym]; push_cast; linarith [hK_le]
    have hB_sp : B_end γ = (∑ m ∈ S_small, w_m m * (γ - m)⁻¹) +
        (∑ m ∈ S_large, w_m m * (γ - m)⁻¹) :=
      (Finset.sum_filter_add_sum_filter_not S_out (fun m ↦ |m| ≤ (K_sym : ℤ)) _).symm.trans
        (by congr 2; ext m; simp only [S_large, Finset.mem_filter, not_le])
    have htri : |B_end γ| ≤ |∑ m ∈ S_sm_pos, w_m m * (γ - m)⁻¹| +
        |∑ m ∈ S_sm_neg, w_m m * (γ - m)⁻¹| + |∑ m ∈ S_large, w_m m * (γ - m)⁻¹| := by
      rw [hB_sp, hsm_union, Finset.sum_union hsm_disj]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [htri, hsm_pos_bd, hsm_neg_bd, hlg_bd]
  have hI_rem_norm : ‖I_rem‖ ≤ 2 * (1 + Real.log (K + 2)) := by
    have hterm_int : ∀ m ∈ S_out,
        ‖(w_m m : ℂ) * ∫ t in (M : ℝ)..(N : ℝ), (u_m' m t : ℂ) * stdExp (φ t - (m : ℝ) * t)‖ ≤
        1 / (α - (m : ℝ)) - 1 / (β - (m : ℝ)) := fun m hm ↦ by
      have hwt := hw_bd m (Finset.sdiff_subset hm)
      have hw_norm : ‖(w_m m : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwt.1]; exact hwt.2
      have hint_neg : IntervalIntegrable (fun t ↦ -u_m' m t) volume (M : ℝ) (N : ℝ) :=
        ((hcont_2.neg.div ((hcont_d.sub continuousOn_const).pow 2)
          fun t ht ↦ pow_ne_zero 2 (hm_out_sep m hm t ht).2).neg).intervalIntegrable_of_Icc
          hMNr.le
      have hnorm_int : ‖∫ t in (M : ℝ)..(N : ℝ), (u_m' m t : ℂ) * stdExp (φ t - (m : ℝ) * t)‖ ≤
          ∫ t in (M : ℝ)..(N : ℝ), (-u_m' m t) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hMNr.le ?_ hint_neg
        filter_upwards with t ht
        have hu'_le : u_m' m t ≤ 0 := by
          dsimp only [u_m']; rw [neg_div, neg_nonpos]
          exact div_nonneg (hφ'' t ⟨ht.1.le, ht.2⟩).le (sq_nonneg _)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_stdExp, mul_one,
          abs_of_nonpos hu'_le]
      have hint_eval : ∫ t in (M : ℝ)..(N : ℝ), (-u_m' m t) =
          1 / (α - (m : ℝ)) - 1 / (β - (m : ℝ)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hMNr.le
          ((hcont_d.sub continuousOn_const).inv₀ (fun t ht ↦ (hm_out_sep m hm t ht).2)).neg
          (fun t ht ↦ (((hhas_d t ⟨ht.1.le, ht.2.le⟩).sub_const (m : ℝ)).inv
            (hm_out_sep m hm t ⟨ht.1.le, ht.2.le⟩).2).neg.congr_deriv (by dsimp [u_m']))
          hint_neg]
        dsimp only [Pi.neg_apply, Pi.inv_apply, Pi.sub_apply, α, β]; simp only [one_div]; ring
      rw [norm_mul]
      exact (mul_le_mul hw_norm (hnorm_int.trans_eq hint_eval) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have hp_bd : Real.log ((⌈β - α⌉₊ : ℝ) + 1) ≤ 1 + Real.log (K + 2) := by
      have harg : (⌈β - α⌉₊ : ℝ) + 1 ≤ 2 * (K + 2) := by
        linarith [Nat.ceil_lt_add_one (sub_pos.mpr hαβ).le, le_abs_self β, neg_le_abs α,
          le_max_left |α| |β|, le_max_right |α| |β|]
      have hlog1 := Real.log_le_log (by positivity) harg
      rw [Real.log_mul (by norm_num) (by linarith : K + 2 ≠ 0)] at hlog1; linarith [log_two_lt_one]
    let S_out_pos := S_out.filter (fun m ↦ ⌈β⌉ + 2 ≤ m)
    let S_out_neg := S_out.filter (fun m ↦ m ≤ ⌊α⌋ - 2)
    have hout_disj : Disjoint S_out_pos S_out_neg := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [S_out_pos, S_out_neg, Finset.mem_filter] at hm1 hm2
      linarith [Int.floor_le α, Int.le_ceil β, hαβ,
        show (⌈β⌉ + 2 : ℝ) ≤ m by exact_mod_cast hm1.2,
        show (m : ℝ) ≤ ⌊α⌋ - 2 by exact_mod_cast hm2.2]
    have hout_union : S_out = S_out_pos ∪ S_out_neg := by
      ext m; simp only [S_out, S_out_pos, S_out_neg, S_all, S_in, Finset.mem_union,
        Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]; omega
    have hpos_sum_bd : ∑ m ∈ S_out_pos, (1 / (α - (m : ℝ)) - 1 / (β - (m : ℝ))) ≤
        1 + Real.log (K + 2) := by
      have heq : ∑ m ∈ S_out_pos, (1 / (α - (m : ℝ)) - 1 / (β - (m : ℝ))) =
          ∑ m ∈ S_out_pos, (1 / ((m : ℝ) - β) - 1 / ((m : ℝ) - α)) :=
        Finset.sum_congr rfl fun m _ ↦ by
          simp only [one_div]; rw [← neg_sub (m : ℝ) α, inv_neg, ← neg_sub (m : ℝ) β, inv_neg]; ring
      rw [heq]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc (⌈β⌉ + 2) J) (fun m hm ↦ by
        simp only [S_out_pos, S_out, S_all, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_Icc] at hm ⊢; omega) fun m hm _ ↦ ?_).trans
        ((sum_Icc_inv_sub_inv_le_right hαβ le_rfl).trans hp_bd)
      have hm_ge : (⌈β⌉ : ℝ) + 2 ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hmβ : 0 < (m : ℝ) - β := by linarith [Int.le_ceil β]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hmβ (by linarith))
    have hneg_sum_bd : ∑ m ∈ S_out_neg, (1 / (α - (m : ℝ)) - 1 / (β - (m : ℝ))) ≤
        1 + Real.log (K + 2) := by
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun m : ℤ ↦ 1 / (α - (m : ℝ)) - 1 / (β - (m : ℝ)))
        (s := S_out_neg) (t := Finset.Icc (-(J : ℤ)) (⌊α⌋ - 2))
        (fun m hm ↦ by simp only [S_out_neg, S_out, S_all, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_Icc] at hm ⊢; omega)
        (fun m hm _ ↦ by
          have hm_le : (m : ℝ) ≤ ⌊α⌋ - 2 := by exact_mod_cast (Finset.mem_Icc.mp hm).2
          have hmα : 0 < α - (m : ℝ) := by linarith [Int.floor_le α]
          exact sub_nonneg.mpr (one_div_le_one_div_of_le hmα (by linarith)))
      exact hsub_le.trans ((sum_Icc_inv_sub_inv_le_left hαβ le_rfl).trans hp_bd)
    calc ‖I_rem‖
        ≤ ∑ m ∈ S_out, (1 / (α - (m : ℝ)) - 1 / (β - (m : ℝ))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_int)
      _ = (∑ m ∈ S_out_pos, (1 / (α - (m : ℝ)) - 1 / (β - (m : ℝ)))) +
            (∑ m ∈ S_out_neg, (1 / (α - (m : ℝ)) - 1 / (β - (m : ℝ)))) := by
          rw [hout_union, Finset.sum_union hout_disj]
      _ ≤ 2 * (1 + Real.log (K + 2)) := by linarith
  have hT_out_norm : ‖T_out‖ ≤ 3 * (1 + Real.log (K + 2)) := by
    rw [hT_out_eq, norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have hB (γ : ℝ) (h1 : α ≤ γ) (h2 : γ ≤ β) (h3 : |γ| ≤ K) (t : ℝ) :
        ‖(B_end γ : ℂ) * stdExp t‖ ≤ 8 * (1 + Real.log (K + 2)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_stdExp, mul_one]
      exact hB_end_bound γ h1 h2 h3
    have hnum : ‖(B_end β : ℂ) * stdExp (φ N) - (B_end α : ℂ) * stdExp (φ M) - I_rem‖ ≤
        18 * (1 + Real.log (K + 2)) :=
      ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
        (by linarith [hB β hαβ.le le_rfl (le_max_right |α| |β|) (φ N),
          hB α le_rfl hαβ.le (le_max_left |α| |β|) (φ M)])
    calc 1 / (2 * Real.pi) *
          ‖(B_end β : ℂ) * stdExp (φ N) - (B_end α : ℂ) * stdExp (φ M) - I_rem‖
        ≤ (1 / 6) * (18 * (1 + Real.log (K + 2))) :=
          mul_le_mul (one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_gt_three]))
            hnum (norm_nonneg _) (by positivity)
      _ = 3 * (1 + Real.log (K + 2)) := by ring
  have hbd_end : ‖(stdExp (φ N) - stdExp (φ M)) / 2‖ ≤ 1 := by
    rw [norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos two_pos]
    linarith [(norm_sub_le (stdExp (φ N)) (stdExp (φ M))).trans_eq
      (by rw [norm_stdExp, norm_stdExp])]
  have htri := (norm_add_le ((stdExp (φ N) - stdExp (φ M)) / 2 + R_comb + W_err) T_out).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  rw [htotal_eq]; linarith [htri, hbd_end, hR_vaaler_norm, hW_err_norm, hT_out_norm, hlog_ge1]

/-- **Truncated Poisson summation** (natural-number endpoints) for convex `C^2` phases on
`[M, N]`. -/
theorem norm_sum_Ioc_stdExp_sub_sum_integral_le {M N : ℕ} {φ : ℝ → ℝ} (hMN : M < N)
    (hcd : ContDiffOn ℝ 2 φ (Set.Icc (M : ℝ) (N : ℝ)))
    (hφ'' : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 < iteratedDeriv 2 φ x) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n) -
        ∑ m ∈ Finset.Icc (⌊deriv φ M⌋ - 1) (⌈deriv φ N⌉ + 1),
          ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t)‖ ≤
      8 * (1 + Real.log (max |deriv φ M| |deriv φ N| + 2)) := by
  rw [show ∑ n ∈ Finset.Ioc M N, stdExp (φ n) = ∑ n ∈ Finset.Ioc (M : ℤ) (N : ℤ), stdExp (φ n) from
    Finset.sum_nbij (fun n : ℕ ↦ (n : ℤ))
      (fun n hn ↦ by simp only [Finset.mem_Ioc] at hn ⊢; omega)
      (fun _ _ _ _ h ↦ Nat.cast_injective h)
      (fun n hn ↦ ⟨n.toNat, Finset.mem_Ioc.mpr (by have := Finset.mem_Ioc.mp hn; omega),
        Int.toNat_of_nonneg (by have := Finset.mem_Ioc.mp hn; omega)⟩) (fun _ _ ↦ rfl)]
  exact norm_sum_Ioc_int_stdExp_sub_sum_integral_le (by exact_mod_cast hMN)
    (by exact_mod_cast hcd) (by exact_mod_cast hφ'')

/-- Conjugate **truncated Poisson summation** for concave `C^2` phases (`iteratedDeriv 2 φ < 0`). -/
theorem norm_sum_Ioc_stdExp_sub_sum_integral_le_of_neg {M N : ℕ} {φ : ℝ → ℝ} (hMN : M < N)
    (hcd : ContDiffOn ℝ 2 φ (Set.Icc (M : ℝ) (N : ℝ)))
    (hφ'' : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), iteratedDeriv 2 φ x < 0) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n) -
        ∑ m ∈ Finset.Icc (⌊deriv φ N⌋ - 1) (⌈deriv φ M⌉ + 1),
          ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t)‖ ≤
      8 * (1 + Real.log (max |deriv φ M| |deriv φ N| + 2)) := by
  have hMNr : (M : ℝ) < (N : ℝ) := by exact_mod_cast hMN
  have hcd_neg : ContDiffOn ℝ 2 (-φ) (Set.Icc (M : ℝ) (N : ℝ)) := hcd.neg
  have hne : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), iteratedDeriv 2 φ t ≠ 0 := fun t ht ↦ (hφ'' t ht).ne
  have hne_neg : ∀ s ∈ Set.Icc (M : ℝ) (N : ℝ), iteratedDeriv 2 (-φ) s ≠ 0 := fun s hs ↦ by
    rw [iteratedDeriv_neg]; exact neg_ne_zero.mpr (hne s hs)
  have hd_neg : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), deriv (-φ) t = -deriv φ t := fun t ht ↦ by
    rw [(deriv_eq_derivWithin_Icc_of_second_deriv_ne_zero hMNr hcd hne).1 t ht,
      (deriv_eq_derivWithin_Icc_of_second_deriv_ne_zero hMNr hcd_neg hne_neg).1 t ht]
    exact (((hcd t ht).differentiableWithinAt (by norm_num)).hasDerivWithinAt.neg).derivWithin
      (uniqueDiffOn_Icc hMNr t ht)
  have hmain := norm_sum_Ioc_stdExp_sub_sum_integral_le (M := M) (N := N) (φ := -φ) hMN hcd_neg
    fun x hx ↦ by rw [iteratedDeriv_neg]; exact neg_pos.mpr (hφ'' x hx)
  have hstar_eq : star (∑ n ∈ Finset.Ioc M N, stdExp ((-φ) n) -
        ∑ m ∈ Finset.Icc (⌊deriv (-φ) M⌋ - 1) (⌈deriv (-φ) N⌉ + 1),
          ∫ t in (M : ℝ)..(N : ℝ), stdExp ((-φ) t - (m : ℝ) * t)) =
      ∑ n ∈ Finset.Ioc M N, stdExp (φ n) -
        ∑ m ∈ Finset.Icc (⌊deriv φ N⌋ - 1) (⌈deriv φ M⌉ + 1),
          ∫ t in (M : ℝ)..(N : ℝ), stdExp (φ t - (m : ℝ) * t) := by
    rw [star_sub, star_sum, star_sum]; congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      change star (stdExp (-φ n)) = stdExp (φ n); rw [star_stdExp, neg_neg]
    · rw [hd_neg M ⟨le_rfl, hMNr.le⟩, hd_neg N ⟨hMNr.le, le_rfl⟩, Int.floor_neg, Int.ceil_neg]
      refine Finset.sum_nbij (fun m ↦ -m) (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
        (fun _ _ _ _ h ↦ neg_inj.mp h) (fun k hk ↦ ⟨-k, Finset.mem_Icc.mpr
          (by have := Finset.mem_Icc.mp (Finset.mem_coe.mp hk); omega), neg_neg k⟩) fun m _ ↦ ?_
      have hint :
          IntervalIntegrable (fun t ↦ stdExp ((-φ) t - (m : ℝ) * t)) volume (M : ℝ) (N : ℝ) :=
        stdExp_intervalIntegrable_of_continuousOn hMNr.le
          (hcd_neg.continuousOn.sub (continuousOn_const.mul continuousOn_id))
      change Complex.conjCLE.toContinuousLinearMap
        (∫ t in (M : ℝ)..(N : ℝ), stdExp ((-φ) t - (m : ℝ) * t)) = _
      rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
      change star (stdExp (-φ t - (m : ℝ) * t)) = stdExp (φ t - ((-m : ℤ) : ℝ) * t)
      rw [star_stdExp]; congr 1; push_cast; ring
  rw [← hstar_eq, norm_star]
  refine hmain.trans_eq ?_
  rw [hd_neg M ⟨le_rfl, hMNr.le⟩, hd_neg N ⟨hMNr.le, le_rfl⟩, abs_neg, abs_neg]

end TruncatedPoisson

end CircleMethod
