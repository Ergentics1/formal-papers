module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Derivative Bounds, Quotient Monotonicity, and Radical Lower Bounds for the Modified Bessel Ratio

Asymptotic-free Riccati barrier comparison, strict anti-monotonicity of the desingularized
quotient `A_ν(x) / x`, uniform first- and second-derivative estimates for `A_ν(x)` and
`x * A_ν(x)`, and origin sharpness witnesses for the modified Bessel ratio
`A_ν(x) = I_{ν + 1}(x) / I_ν(x)` on `(0, ∞)`.

## Main declarations

* `Real.div_add_sqrt_lt_besselIRatio`, `Real.div_add_sqrt_le_besselIRatio`: radical lower bound
  `x / ((ν + 1) + √((ν + 1) ^ 2 + x ^ 2)) < A_ν(x)` for `0 ≤ ν` and `0 < x`.
* `Real.deriv_besselIRatio_lt_div`: strict sub-secant slope bound `A_ν'(x) < A_ν(x) / x` for
  `0 ≤ ν` and `0 < x`.
* `Real.hasDerivAt_besselIRatioDiv`, `Real.deriv_besselIRatioDiv`,
  `Real.hasDerivAt_besselIRatioDiv_zero`, `Real.deriv_besselIRatioDiv_zero`,
  `Real.deriv_besselIRatioDiv_neg`, `Real.deriv_besselIRatioDiv_pos_of_neg`,
  `Real.strictAntiOn_besselIRatioDiv_Ioi`, `Real.strictAntiOn_besselIRatioDiv_Ici`: derivative
  formulas for `A_ν(x) / x`, vanishing at `x = 0`, and strict anti-monotonicity on `(0, ∞)` and
  `[0, ∞)` for `0 ≤ ν`.
* `Real.besselIRatioDiv_lt_inv`, `Real.besselIRatio_div_lt_inv`,
  `Real.besselIRatioDiv_lt_two_mul_add_one_inv`, `Real.besselIRatio_div_lt_two_mul_add_one_inv`,
  `Real.deriv_besselIRatio_lt_two_mul_add_one_inv`, `Real.deriv_besselIRatio_lt_one`,
  `Real.deriv_besselIRatio_le_one`: uniform upper bounds on `A_ν(x) / x` and `A_ν'(x)`.
* `Real.hasDerivAt_deriv_besselIRatio`, `Real.deriv_deriv_besselIRatio`,
  `Real.deriv_deriv_mul_besselIRatio`, `Real.abs_deriv_deriv_mul_besselIRatio_lt_six`,
  `Real.neg_five_div_lt_deriv_besselIRatioDiv`: second derivative of `A_ν`, the uniform bound
  `|(x * A_ν(x))''| < 6`, and the lower bound `-5 / (2 * ν + 1) < (A_ν(x) / x)'`.
* `Real.div_add_sqrt_lt_besselIRatio_zero_one`,
  `Real.div_add_sqrt_lt_besselIRatio_one_half_one`, `Real.besselIRatioDiv_zero_one_mem_Ioo`,
  `Real.deriv_besselIRatioDiv_zero_one_mem_Ioo`,
  `Real.abs_deriv_deriv_mul_besselIRatio_zero_one_lt_six`,
  `Real.not_deriv_besselIRatioDiv_neg_at_zero`, `Real.not_div_add_sqrt_lt_besselIRatio_zero`,
  `Real.not_besselIRatioDiv_lt_inv_zero`: concrete witnesses at `ν = 0` and `ν = 1 / 2` and
  sharpness witnesses at `x = 0`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology Real

namespace Real

/-! ### Riccati barrier comparison and radical lower bound -/

private lemma exists_eq_zero_and_deriv_nonneg_of_neg_of_nonneg {g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn g (Icc a b)) (hga : g a < 0) (hgb : 0 ≤ g b)
    (hd : ∀ x ∈ Ioc a b, HasDerivAt g (g' x) x) :
    ∃ c ∈ Ioc a b, g c = 0 ∧ 0 ≤ g' c := by
  let S : Set ℝ := Icc a b ∩ g ⁻¹' Ici 0
  have hS_bdd : BddBelow S := ⟨a, fun _ hx ↦ hx.1.1⟩
  let c : ℝ := sInf S
  have hc_mem : c ∈ S :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨b, ⟨hab, le_rfl⟩, hgb⟩ hS_bdd
  have hac : a < c := lt_of_le_of_ne hc_mem.1.1 fun h ↦ by
    have hgc0 : 0 ≤ g c := hc_mem.2; rw [← h] at hgc0; linarith
  have hc_ioc : c ∈ Ioc a b := ⟨hac, hc_mem.1.2⟩
  have hlt : ∀ y ∈ Ico a c, g y < 0 := fun y hy ↦ by
    by_contra! hgy
    linarith [hy.2, csInf_le hS_bdd ⟨⟨hy.1, hy.2.le.trans hc_mem.1.2⟩, hgy⟩]
  have hgc : g c = 0 := by
    have htend : Tendsto g (𝓝[<] c) (𝓝 (g c)) :=
      (hd c hc_ioc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_antisymm (le_of_tendsto htend ?_) hc_mem.2
    filter_upwards [Ico_mem_nhdsLT hac] with y hy using (hlt y hy).le
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (c + t) - g c)) (𝓝[<] 0) (𝓝 (g' c)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp (hd c hc_ioc)).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)
  refine ⟨c, hc_ioc, hgc, ge_of_tendsto hslope ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hac)] with t ht
  rw [hgc, sub_zero, ← div_eq_inv_mul]
  exact div_nonneg_of_nonpos (hlt (c + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le ht.2.le

/-- **Radical lower bound for `Real.besselIRatio`**: for `0 ≤ ν` and `0 < x`,
`x / ((ν + 1) + √((ν + 1) ^ 2 + x ^ 2)) < besselIRatio ν x`. -/
theorem div_add_sqrt_lt_besselIRatio {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    x / ((ν + 1) + √((ν + 1) ^ 2 + x ^ 2)) < besselIRatio ν x := by
  have hν1 : -1 < ν := by linarith
  let w : ℝ → ℝ := fun z ↦ ν + z * besselIRatio ν z
  let B : ℝ → ℝ := fun z ↦ √(z ^ 2 + (ν + 1) ^ 2) - 1
  let g : ℝ → ℝ := fun z ↦ w z - B z
  let g' : ℝ → ℝ := fun z ↦ (z ^ 2 + ν ^ 2 - w z ^ 2) / z - z / √(z ^ 2 + (ν + 1) ^ 2)
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_id.mul (continuous_besselIRatio hν1))).sub
      (((continuous_pow 2).add continuous_const).sqrt.sub continuous_const)
  have hg0 : g 0 = 0 := by
    dsimp [g, w, B]
    rw [zero_mul, add_zero, zero_pow two_ne_zero, zero_add, sqrt_sq (by linarith : 0 ≤ ν + 1)]
    ring
  have hgd : ∀ z > 0, HasDerivAt g (g' z) z := fun z hz ↦ by
    have hdw : HasDerivAt w ((z ^ 2 + ν ^ 2 - w z ^ 2) / z) z := by
      refine (((hasDerivAt_id' z).mul (hasDerivAt_besselIRatio hν1 hz.ne')).const_add ν)
        |>.congr_deriv ?_
      dsimp [w]; field_simp [hz.ne']; ring
    have hdS : HasDerivAt (fun t : ℝ ↦ √(t ^ 2 + (ν + 1) ^ 2)) (z / √(z ^ 2 + (ν + 1) ^ 2)) z := by
      refine (((hasDerivAt_pow 2 z).add_const ((ν + 1) ^ 2)).sqrt (by positivity)).congr_deriv ?_
      field_simp [ne_of_gt (sqrt_pos.mpr (by positivity : 0 < z ^ 2 + (ν + 1) ^ 2))]; ring
    exact hdw.sub (hdS.sub_const 1)
  have hg'_pos : ∀ z > 0, g z ≤ 0 → 0 < g' z := fun z hz hgz ↦ by
    set S : ℝ := √(z ^ 2 + (ν + 1) ^ 2)
    have hS_pos : 0 < S := sqrt_pos.mpr (by positivity)
    have hS_gt : ν + 1 < S :=
      (sqrt_sq (by linarith : 0 ≤ ν + 1)).symm.trans_lt
        (sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hz]))
    have hB_ge : ν ≤ B z := by dsimp [B]; linarith
    have hw_gt : ν < w z := by
      dsimp [w]; linarith [mul_pos hz (besselIRatio_pos hν1 hz)]
    have hsum_pos : 0 < B z + w z := by linarith
    have hR_pos : 0 < (S - (ν + 1)) ^ 2 / S := div_pos (sq_pos_of_pos (sub_pos.mpr hS_gt)) hS_pos
    have hS_sq : S ^ 2 = z ^ 2 + (ν + 1) ^ 2 := sq_sqrt (by positivity)
    have hident : z * g' z = (S - (ν + 1)) ^ 2 / S - g z * (B z + w z) := by
      have hw_eq : w z = B z + g z := by dsimp [g]; ring
      have h1 : z * g' z = (z ^ 2 + ν ^ 2 - w z ^ 2) - z ^ 2 / S := by
        dsimp [g']; field_simp [hz.ne']; ring
      have h2 : z ^ 2 + ν ^ 2 - B z ^ 2 = 2 * (S - (ν + 1)) := by
        dsimp [B]; linear_combination -sq_sqrt (by positivity : 0 ≤ z ^ 2 + (ν + 1) ^ 2)
      have h3 : 2 * (S - (ν + 1)) - z ^ 2 / S = (S - (ν + 1)) ^ 2 / S := by
        field_simp [hS_pos.ne']; linear_combination hS_sq
      rw [h1, hw_eq]
      linear_combination h2 + h3
    have hzg' : 0 < z * g' z := by nlinarith
    exact pos_of_mul_pos_right hzg' hz.le
  have hgx_pos : 0 < g x := by
    by_contra! hgx_le
    by_cases hall : ∀ z ∈ Ioc 0 x, g z ≤ 0
    · have hmono : StrictMonoOn g (Icc 0 x) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hg_cont.continuousOn fun z hz ↦ ?_
        rw [interior_Icc] at hz
        rw [(hgd z hz.1).deriv]
        exact hg'_pos z hz.1 (hall z ⟨hz.1, hz.2.le⟩)
      have h0x : g 0 < g x := hmono ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
      linarith
    · push Not at hall
      obtain ⟨z₁, hz₁_mem, hgz₁⟩ := hall
      obtain ⟨c, hc_ioc, hgc, hgc'⟩ :=
        exists_eq_zero_and_deriv_nonneg_of_neg_of_nonneg (g := -g) (g' := -g') hz₁_mem.2
          (fun z hz ↦ (hgd z (hz₁_mem.1.trans_le hz.1)).neg.continuousAt.continuousWithinAt)
          (neg_neg_of_pos hgz₁) (neg_nonneg.mpr hgx_le)
          (fun z hz ↦ (hgd z (hz₁_mem.1.trans hz.1)).neg)
      have hc_pos : 0 < c := hz₁_mem.1.trans hc_ioc.1
      have hgc0 : g c = 0 := neg_eq_zero.mp hgc
      have hgc'_pos : 0 < g' c := hg'_pos c hc_pos hgc0.le
      linarith [neg_nonneg.mp hgc']
  have hrat : (√(x ^ 2 + (ν + 1) ^ 2) - (ν + 1)) / x = x / ((ν + 1) + √((ν + 1) ^ 2 + x ^ 2)) := by
    rw [div_eq_div_iff hx.ne' (by positivity),
      show (ν + 1) ^ 2 + x ^ 2 = x ^ 2 + (ν + 1) ^ 2 by ring]
    linear_combination sq_sqrt (by positivity : 0 ≤ x ^ 2 + (ν + 1) ^ 2)
  rw [← hrat, div_lt_iff₀ hx]
  dsimp [g, w, B] at hgx_pos
  linarith

/-- Non-strict radical lower bound for `0 ≤ ν` and `0 ≤ x`. -/
theorem div_add_sqrt_le_besselIRatio {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) :
    x / ((ν + 1) + √((ν + 1) ^ 2 + x ^ 2)) ≤ besselIRatio ν x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact (div_add_sqrt_lt_besselIRatio hν hpos).le

/-- **Strict sub-secant slope bound**: for `0 ≤ ν` and `0 < x`,
`deriv (besselIRatio ν) x < besselIRatio ν x / x`. -/
theorem deriv_besselIRatio_lt_div {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    deriv (besselIRatio ν) x < besselIRatio ν x / x := by
  have hν1 : -1 < ν := by linarith
  rw [(hasDerivAt_besselIRatio hν1 hx.ne').deriv]
  set f : ℝ := besselIRatio ν x
  set S : ℝ := √((ν + 1) ^ 2 + x ^ 2)
  set t₀ : ℝ := x / ((ν + 1) + S)
  have ht₀_lt : t₀ < f := div_add_sqrt_lt_besselIRatio hν hx
  have ht₀_nn : 0 ≤ t₀ := by dsimp [t₀]; positivity
  have hS_pos : 0 < S := sqrt_pos.mpr (by positivity)
  have ht₀_root : x * t₀ ^ 2 + 2 * (ν + 1) * t₀ = x := by
    dsimp [t₀]
    field_simp [(by positivity : (ν + 1) + S ≠ 0)]
    linear_combination -sq_sqrt (by positivity : 0 ≤ (ν + 1) ^ 2 + x ^ 2)
  have hquad : x < x * f ^ 2 + 2 * (ν + 1) * f := by
    have hsq_lt : t₀ ^ 2 < f ^ 2 := sq_lt_sq₀ ht₀_nn (ht₀_nn.trans ht₀_lt.le) |>.mpr ht₀_lt
    nlinarith
  rw [← mul_lt_mul_iff_of_pos_right hx, div_mul_cancel₀ _ hx.ne']
  have hid : (1 - (2 * ν + 1) / x * f - f ^ 2) * x + (x * f ^ 2 + 2 * (ν + 1) * f - x) = f := by
    field_simp [hx.ne']; ring
  linarith

/-! ### Derivative and strict anti-monotonicity of `besselIRatioDiv` -/

/-- Derivative of `besselIRatioDiv ν` away from `0`: for `-1 < ν` and `x ≠ 0`,
`HasDerivAt (besselIRatioDiv ν) ((deriv (besselIRatio ν) x - besselIRatio ν x / x) / x) x`. -/
theorem hasDerivAt_besselIRatioDiv {ν x : ℝ} (hν : -1 < ν) (hx : x ≠ 0) :
    HasDerivAt (besselIRatioDiv ν)
      ((deriv (besselIRatio ν) x - besselIRatio ν x / x) / x) x := by
  have hd_div : HasDerivAt (fun t : ℝ ↦ besselIRatio ν t / t)
      ((deriv (besselIRatio ν) x * x - besselIRatio ν x * 1) / x ^ 2) x :=
    ((analyticAt_besselIRatio hν x).differentiableAt.hasDerivAt).div (hasDerivAt_id' x) hx
  have hev : (fun t : ℝ ↦ besselIRatio ν t / t) =ᶠ[𝓝 x] besselIRatioDiv ν := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact (besselIRatioDiv_eq_div ν ht).symm
  refine (hd_div.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  field_simp [hx]

/-- Value of the derivative of `besselIRatioDiv ν` away from `0`. -/
theorem deriv_besselIRatioDiv {ν x : ℝ} (hν : -1 < ν) (hx : x ≠ 0) :
    deriv (besselIRatioDiv ν) x =
      (deriv (besselIRatio ν) x - besselIRatio ν x / x) / x :=
  (hasDerivAt_besselIRatioDiv hν hx).deriv

/-- Derivative of `besselIRatioDiv ν` at `0`: for `-1 < ν`,
`HasDerivAt (besselIRatioDiv ν) 0 0`. -/
theorem hasDerivAt_besselIRatioDiv_zero {ν : ℝ} (hν : -1 < ν) :
    HasDerivAt (besselIRatioDiv ν) 0 0 := by
  have hd := (analyticAt_besselIRatioDiv hν 0).differentiableAt.hasDerivAt
  have hd0 : HasDerivAt (besselIRatioDiv ν) (deriv (besselIRatioDiv ν) 0) (-(0 : ℝ)) := by
    simpa using hd
  have hd_neg := hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have heq : (besselIRatioDiv ν ∘ Neg.neg) = besselIRatioDiv ν :=
    funext fun x ↦ besselIRatioDiv_neg ν x
  rw [heq] at hd_neg
  have huniq : deriv (besselIRatioDiv ν) 0 * (-1) = deriv (besselIRatioDiv ν) 0 :=
    hd_neg.unique hd
  have hzero : deriv (besselIRatioDiv ν) 0 = 0 := by linarith
  simpa [hzero] using hd

/-- Value of the derivative of `besselIRatioDiv ν` at `0`: for `-1 < ν`,
`deriv (besselIRatioDiv ν) 0 = 0`. -/
theorem deriv_besselIRatioDiv_zero {ν : ℝ} (hν : -1 < ν) :
    deriv (besselIRatioDiv ν) 0 = 0 :=
  (hasDerivAt_besselIRatioDiv_zero hν).deriv

/-- Strict negativity of `deriv (besselIRatioDiv ν)` on `(0, ∞)`: for `0 ≤ ν` and `0 < x`,
`deriv (besselIRatioDiv ν) x < 0`. -/
theorem deriv_besselIRatioDiv_neg {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    deriv (besselIRatioDiv ν) x < 0 := by
  rw [deriv_besselIRatioDiv (by linarith) hx.ne']
  exact div_neg_of_neg_of_pos (sub_neg.mpr (deriv_besselIRatio_lt_div hν hx)) hx

/-- Strict positivity of `deriv (besselIRatioDiv ν)` on `(-∞, 0)`: for `0 ≤ ν` and `x < 0`,
`0 < deriv (besselIRatioDiv ν) x`. -/
theorem deriv_besselIRatioDiv_pos_of_neg {ν x : ℝ} (hν : 0 ≤ ν) (hx : x < 0) :
    0 < deriv (besselIRatioDiv ν) x := by
  have hν1 : -1 < ν := by linarith
  have hd := ((analyticAt_besselIRatioDiv hν1 (-x)).differentiableAt.hasDerivAt).comp x
    (hasDerivAt_neg x)
  have heq : (besselIRatioDiv ν ∘ Neg.neg) = besselIRatioDiv ν :=
    funext fun t ↦ besselIRatioDiv_neg ν t
  rw [heq] at hd
  rw [hd.deriv]
  have hneg := deriv_besselIRatioDiv_neg hν (neg_pos.mpr hx)
  linarith

/-- **Strict anti-monotonicity of `besselIRatioDiv ν` on `(0, ∞)`**: for `0 ≤ ν`,
`StrictAntiOn (besselIRatioDiv ν) (Ioi 0)`. -/
theorem strictAntiOn_besselIRatioDiv_Ioi {ν : ℝ} (hν : 0 ≤ ν) :
    StrictAntiOn (besselIRatioDiv ν) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuous_besselIRatioDiv (by linarith)).continuousOn
    fun x hx ↦ by
      rw [interior_Ioi] at hx
      exact deriv_besselIRatioDiv_neg hν hx

/-- **Strict anti-monotonicity of `besselIRatioDiv ν` on `[0, ∞)`**: for `0 ≤ ν`,
`StrictAntiOn (besselIRatioDiv ν) (Ici 0)`. -/
theorem strictAntiOn_besselIRatioDiv_Ici {ν : ℝ} (hν : 0 ≤ ν) :
    StrictAntiOn (besselIRatioDiv ν) (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) (continuous_besselIRatioDiv (by linarith)).continuousOn
    fun x hx ↦ by
      rw [interior_Ici] at hx
      exact deriv_besselIRatioDiv_neg hν hx

/-! ### Uniform upper bounds on `besselIRatioDiv`, `besselIRatio / x`, and `deriv besselIRatio` -/

/-- Strict origin upper bound for `besselIRatioDiv`: for `0 ≤ ν` and `0 < x`,
`besselIRatioDiv ν x < (2 * (ν + 1))⁻¹`. -/
theorem besselIRatioDiv_lt_inv {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    besselIRatioDiv ν x < (2 * (ν + 1))⁻¹ := by
  rw [← besselIRatioDiv_zero (by linarith : -1 < ν)]
  exact strictAntiOn_besselIRatioDiv_Ici hν le_rfl hx.le hx

/-- Strict origin slope upper bound for `besselIRatio`: for `0 ≤ ν` and `0 < x`,
`besselIRatio ν x / x < (2 * (ν + 1))⁻¹`. -/
theorem besselIRatio_div_lt_inv {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    besselIRatio ν x / x < (2 * (ν + 1))⁻¹ := by
  rw [← besselIRatioDiv_eq_div ν hx.ne']
  exact besselIRatioDiv_lt_inv hν hx

/-- Strict `(2 * ν + 1)⁻¹` upper bound on `besselIRatioDiv` for `0 < ν` and `0 < x`. -/
theorem besselIRatioDiv_lt_two_mul_add_one_inv {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    besselIRatioDiv ν x < (2 * ν + 1)⁻¹ :=
  (besselIRatioDiv_lt_inv hν.le hx).trans
    (inv_strictAnti₀ (by linarith) (by linarith))

/-- Strict `(2 * ν + 1)⁻¹` upper bound on `besselIRatio ν x / x` for `0 < ν` and `0 < x`. -/
theorem besselIRatio_div_lt_two_mul_add_one_inv {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    besselIRatio ν x / x < (2 * ν + 1)⁻¹ := by
  rw [← besselIRatioDiv_eq_div ν hx.ne']
  exact besselIRatioDiv_lt_two_mul_add_one_inv hν hx

/-- Strict `(2 * ν + 1)⁻¹` upper bound on `deriv (besselIRatio ν) x` for `0 < ν` and `0 < x`. -/
theorem deriv_besselIRatio_lt_two_mul_add_one_inv {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    deriv (besselIRatio ν) x < (2 * ν + 1)⁻¹ :=
  (deriv_besselIRatio_lt_div hν.le hx).trans (besselIRatio_div_lt_two_mul_add_one_inv hν hx)

/-- Global strict upper bound `deriv (besselIRatio ν) x < 1` for `0 ≤ ν` and every `x : ℝ`. -/
theorem deriv_besselIRatio_lt_one {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) :
    deriv (besselIRatio ν) x < 1 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hν1 : -1 < ν := by linarith
    have hd := ((analyticAt_besselIRatio hν1 (-x)).differentiableAt.hasDerivAt).comp x
      (hasDerivAt_neg x)
    have hd' : HasDerivAt (besselIRatio ν) (deriv (besselIRatio ν) (-x)) x := by
      refine (hd.neg.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      simp [besselIRatio_neg]
    rw [hd'.deriv]
    exact (deriv_besselIRatio_lt_div hν (neg_pos.mpr hneg)).trans
      ((besselIRatio_div_lt_inv hν (neg_pos.mpr hneg)).trans
        (inv_lt_one_of_one_lt₀ (by linarith)))
  · rw [deriv_besselIRatio_zero (by linarith)]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  · exact (deriv_besselIRatio_lt_div hν hpos).trans
      ((besselIRatio_div_lt_inv hν hpos).trans (inv_lt_one_of_one_lt₀ (by linarith)))

/-- Global upper bound `deriv (besselIRatio ν) x ≤ 1` for `0 ≤ ν` and every `x : ℝ`. -/
theorem deriv_besselIRatio_le_one {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) :
    deriv (besselIRatio ν) x ≤ 1 :=
  (deriv_besselIRatio_lt_one hν x).le

/-! ### Second derivative of `besselIRatio` and uniform bounds -/

/-- Second derivative of `besselIRatio ν` away from `0`: for `-1 < ν` and `x ≠ 0`,
`HasDerivAt (deriv (besselIRatio ν))` holds with derivative
`-deriv (besselIRatio ν) x * ((2 * ν + 1) / x + 2 * besselIRatio ν x) +`
`(2 * ν + 1) / x ^ 2 * besselIRatio ν x`. -/
theorem hasDerivAt_deriv_besselIRatio {ν x : ℝ} (hν : -1 < ν) (hx : x ≠ 0) :
    HasDerivAt (deriv (besselIRatio ν))
      (-deriv (besselIRatio ν) x * ((2 * ν + 1) / x + 2 * besselIRatio ν x) +
        (2 * ν + 1) / x ^ 2 * besselIRatio ν x) x := by
  have hf : HasDerivAt (besselIRatio ν) (deriv (besselIRatio ν) x) x :=
    (analyticAt_besselIRatio hν x).differentiableAt.hasDerivAt
  have hinv : HasDerivAt (fun t : ℝ ↦ (2 * ν + 1) / t) (-(2 * ν + 1) / x ^ 2) x := by
    refine ((hasDerivAt_const x (2 * ν + 1)).div (hasDerivAt_id' x) hx).congr_deriv ?_
    field_simp [hx]; ring
  have hterm1 : HasDerivAt (fun t : ℝ ↦ (2 * ν + 1) / t * besselIRatio ν t)
      ((-(2 * ν + 1) / x ^ 2) * besselIRatio ν x +
        ((2 * ν + 1) / x) * deriv (besselIRatio ν) x) x :=
    hinv.mul hf
  have hterm2 : HasDerivAt (fun t : ℝ ↦ besselIRatio ν t ^ 2)
      (2 * besselIRatio ν x ^ (2 - 1) * deriv (besselIRatio ν) x) x :=
    hf.pow 2
  have hrhs : HasDerivAt
      (fun t : ℝ ↦ 1 - (2 * ν + 1) / t * besselIRatio ν t - besselIRatio ν t ^ 2)
      (0 - ((-(2 * ν + 1) / x ^ 2) * besselIRatio ν x +
        ((2 * ν + 1) / x) * deriv (besselIRatio ν) x) -
        2 * besselIRatio ν x ^ (2 - 1) * deriv (besselIRatio ν) x) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub hterm1).sub hterm2
  have hev : (fun t : ℝ ↦ 1 - (2 * ν + 1) / t * besselIRatio ν t - besselIRatio ν t ^ 2) =ᶠ[𝓝 x]
      deriv (besselIRatio ν) := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact (hasDerivAt_besselIRatio hν ht).deriv.symm
  refine (hrhs.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  ring

/-- Value of the second derivative of `besselIRatio ν` away from `0`. -/
theorem deriv_deriv_besselIRatio {ν x : ℝ} (hν : -1 < ν) (hx : x ≠ 0) :
    deriv (deriv (besselIRatio ν)) x =
      -deriv (besselIRatio ν) x * ((2 * ν + 1) / x + 2 * besselIRatio ν x) +
        (2 * ν + 1) / x ^ 2 * besselIRatio ν x :=
  (hasDerivAt_deriv_besselIRatio hν hx).deriv

/-- Second derivative of `t ↦ t * besselIRatio ν t` away from `0`. -/
theorem deriv_deriv_mul_besselIRatio {ν x : ℝ} (hν : -1 < ν) (hx : x ≠ 0) :
    deriv (deriv (fun t : ℝ ↦ t * besselIRatio ν t)) x =
      2 * deriv (besselIRatio ν) x + x * deriv (deriv (besselIRatio ν)) x := by
  have heq : deriv (fun t : ℝ ↦ t * besselIRatio ν t) =
      fun t : ℝ ↦ besselIRatio ν t + t * deriv (besselIRatio ν) t := by
    ext t
    have hf : HasDerivAt (besselIRatio ν) (deriv (besselIRatio ν) t) t :=
      (analyticAt_besselIRatio hν t).differentiableAt.hasDerivAt
    exact (((hasDerivAt_id' t).mul hf).congr_deriv (by ring)).deriv
  rw [heq]
  have hf : HasDerivAt (besselIRatio ν) (deriv (besselIRatio ν) x) x :=
    (analyticAt_besselIRatio hν x).differentiableAt.hasDerivAt
  have hf' : HasDerivAt (deriv (besselIRatio ν)) (deriv (deriv (besselIRatio ν)) x) x :=
    (hasDerivAt_deriv_besselIRatio hν hx).differentiableAt.hasDerivAt
  have hd := hf.add ((hasDerivAt_id' x).mul hf')
  refine hd.deriv.trans ?_
  ring

/-- **Uniform second-derivative bound for `x * A_ν(x)`**: for `0 ≤ ν` and `0 < x`,
`|deriv (deriv (fun t ↦ t * besselIRatio ν t)) x| < 6`. -/
theorem abs_deriv_deriv_mul_besselIRatio_lt_six {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    |deriv (deriv (fun t : ℝ ↦ t * besselIRatio ν t)) x| < 6 := by
  have hν1 : -1 < ν := by linarith
  rw [deriv_deriv_mul_besselIRatio hν1 hx.ne', deriv_deriv_besselIRatio hν1 hx.ne']
  set f : ℝ := besselIRatio ν x
  set f' : ℝ := deriv (besselIRatio ν) x
  have hf_pos : 0 < f := besselIRatio_pos hν1 hx
  have hf_lt1 : f < 1 := besselIRatio_lt_one (by linarith) x
  have hf'_pos : 0 < f' := deriv_besselIRatio_pos (by linarith) x
  have hf'_lt_div : f' < f / x := deriv_besselIRatio_lt_div hν hx
  have hdiv_lt_inv : f / x < (2 * (ν + 1))⁻¹ := besselIRatio_div_lt_inv hν hx
  have hinv_lt : (2 * (ν + 1))⁻¹ < (2 * ν + 1)⁻¹ :=
    inv_strictAnti₀ (by linarith) (by linarith)
  have hdiv_lt_odd : f / x < (2 * ν + 1)⁻¹ := hdiv_lt_inv.trans hinv_lt
  have hf'_lt_odd : f' < (2 * ν + 1)⁻¹ := hf'_lt_div.trans hdiv_lt_odd
  have hodd_le1 : (2 * ν + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsplit : 2 * f' + x * (-f' * ((2 * ν + 1) / x + 2 * f) + (2 * ν + 1) / x ^ 2 * f) =
      (2 * f' + (2 * ν + 1) * (f / x)) - ((2 * ν + 1) * f' + 2 * x * f * f') := by
    field_simp [hx.ne']; ring
  rw [hsplit, abs_lt]
  have hodd_pos : 0 < 2 * ν + 1 := by linarith
  have ht1 : 2 * f' < 2 := by linarith [hf'_lt_odd.trans_le hodd_le1]
  have ht2 : (2 * ν + 1) * (f / x) < 1 := by
    have h := mul_lt_mul_of_pos_left hdiv_lt_odd hodd_pos
    rwa [mul_inv_cancel₀ hodd_pos.ne'] at h
  have ht3 : (2 * ν + 1) * f' < 1 := by
    have h := mul_lt_mul_of_pos_left hf'_lt_odd hodd_pos
    rwa [mul_inv_cancel₀ hodd_pos.ne'] at h
  have ht4 : 2 * x * f * f' < 2 := by
    have h1 : 2 * x * f * f' < 2 * x * f * (f / x) :=
      mul_lt_mul_of_pos_left hf'_lt_div (by positivity)
    have h2 : 2 * x * f * (f / x) = 2 * f ^ 2 := by field_simp [hx.ne']
    have h3 : f ^ 2 < 1 := by nlinarith
    linarith
  have hpos_a : 0 < 2 * f' + (2 * ν + 1) * (f / x) := by positivity
  have hpos_b : 0 < (2 * ν + 1) * f' + 2 * x * f * f' := by positivity
  constructor <;> linarith

/-- **Uniform derivative lower bound for `besselIRatioDiv`**: for `0 ≤ ν` and `0 < x`,
`-5 / (2 * ν + 1) < deriv (besselIRatioDiv ν) x`. -/
theorem neg_five_div_lt_deriv_besselIRatioDiv {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    -5 / (2 * ν + 1) < deriv (besselIRatioDiv ν) x := by
  have hν1 : -1 < ν := by linarith
  rw [deriv_besselIRatioDiv hν1 hx.ne', (hasDerivAt_besselIRatio hν1 hx.ne').deriv]
  set f : ℝ := besselIRatio ν x
  have hf_pos : 0 < f := besselIRatio_pos hν1 hx
  have hf_lt1 : f < 1 := besselIRatio_lt_one (by linarith) x
  have hdiv_pos : 0 < f / x := div_pos hf_pos hx
  have hdiv_lt_inv : f / x < (2 * (ν + 1))⁻¹ := besselIRatio_div_lt_inv hν hx
  have hinv_lt : (2 * (ν + 1))⁻¹ < (2 * ν + 1)⁻¹ :=
    inv_strictAnti₀ (by linarith) (by linarith)
  have hdiv_lt_odd : f / x < (2 * ν + 1)⁻¹ := hdiv_lt_inv.trans hinv_lt
  have hsplit : ((1 - (2 * ν + 1) / x * f - f ^ 2) - f / x) / x =
      (1 - 2 * (ν + 1) * (f / x)) / x - f * (f / x) := by
    field_simp [hx.ne']; ring
  rw [hsplit]
  have hodd_pos : 0 < 2 * ν + 1 := by linarith
  have hfirst_pos : 0 < (1 - 2 * (ν + 1) * (f / x)) / x := by
    refine div_pos ?_ hx
    have h := mul_lt_mul_of_pos_left hdiv_lt_inv (by linarith : 0 < 2 * (ν + 1))
    rw [mul_inv_cancel₀ (by linarith : 2 * (ν + 1) ≠ 0)] at h
    linarith
  have hfirst : -4 / (2 * ν + 1) < (1 - 2 * (ν + 1) * (f / x)) / x :=
    (div_neg_of_neg_of_pos (by norm_num) hodd_pos).trans hfirst_pos
  have hprod : f * (f / x) < 1 / (2 * ν + 1) := by
    calc f * (f / x) < 1 * (2 * ν + 1)⁻¹ :=
          mul_lt_mul'' hf_lt1 hdiv_lt_odd hf_pos.le hdiv_pos.le
      _ = 1 / (2 * ν + 1) := by ring
  have h5 : -5 / (2 * ν + 1) = -4 / (2 * ν + 1) - 1 / (2 * ν + 1) := by ring
  linarith

/-! ### Concrete and sharpness witnesses -/

/-- Concrete witness at `ν = 0` and `x = 1`: `1 / (1 + √2) < besselIRatio 0 1`. -/
theorem div_add_sqrt_lt_besselIRatio_zero_one :
    1 / (1 + √2) < besselIRatio 0 1 := by
  have h := div_add_sqrt_lt_besselIRatio le_rfl zero_lt_one
  convert h using 1
  norm_num

/-- Concrete witness at `ν = 1 / 2` and `x = 1`:
`1 / (3 / 2 + √(13 / 4)) < besselIRatio (1 / 2) 1`. -/
theorem div_add_sqrt_lt_besselIRatio_one_half_one :
    1 / (3 / 2 + √(13 / 4)) < besselIRatio (1 / 2) 1 := by
  have h := div_add_sqrt_lt_besselIRatio (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_lt_one
  convert h using 1
  norm_num

/-- Concrete witness at `ν = 0` and `x = 1`: `besselIRatioDiv 0 1 ∈ (0, 1 / 2)`. -/
theorem besselIRatioDiv_zero_one_mem_Ioo :
    0 < besselIRatioDiv 0 1 ∧ besselIRatioDiv 0 1 < 1 / 2 := by
  refine ⟨besselIRatioDiv_pos (by norm_num) 1, ?_⟩
  have h := besselIRatioDiv_lt_inv le_rfl zero_lt_one
  norm_num at h
  exact h

/-- Concrete derivative bracket at `ν = 0` and `x = 1`:
`deriv (besselIRatioDiv 0) 1 ∈ (-5, 0)`. -/
theorem deriv_besselIRatioDiv_zero_one_mem_Ioo :
    -5 < deriv (besselIRatioDiv 0) 1 ∧ deriv (besselIRatioDiv 0) 1 < 0 := by
  refine ⟨?_, deriv_besselIRatioDiv_neg le_rfl zero_lt_one⟩
  have h := neg_five_div_lt_deriv_besselIRatioDiv le_rfl zero_lt_one
  norm_num at h
  exact h

/-- Concrete second-derivative witness at `ν = 0` and `x = 1`. -/
theorem abs_deriv_deriv_mul_besselIRatio_zero_one_lt_six :
    |deriv (deriv (fun t : ℝ ↦ t * besselIRatio 0 t)) 1| < 6 :=
  abs_deriv_deriv_mul_besselIRatio_lt_six le_rfl zero_lt_one

/-- Sharpness witness at `x = 0`: `deriv (besselIRatioDiv ν) 0 < 0` fails at `x = 0` for
`-1 < ν` because `deriv (besselIRatioDiv ν) 0 = 0`. -/
theorem not_deriv_besselIRatioDiv_neg_at_zero {ν : ℝ} (hν : -1 < ν) :
    ¬ deriv (besselIRatioDiv ν) 0 < 0 := by
  rw [deriv_besselIRatioDiv_zero hν]
  exact lt_irrefl 0

/-- Sharpness witness at `x = 0`: strict inequality in `div_add_sqrt_lt_besselIRatio` fails at
`x = 0` because both sides vanish. -/
theorem not_div_add_sqrt_lt_besselIRatio_zero (ν : ℝ) :
    ¬ (0 : ℝ) / ((ν + 1) + √((ν + 1) ^ 2 + (0 : ℝ) ^ 2)) < besselIRatio ν 0 := by
  simp

/-- Sharpness witness at `x = 0`: strict inequality in `besselIRatioDiv_lt_inv` fails at
`x = 0` for `-1 < ν` because `besselIRatioDiv ν 0 = (2 * (ν + 1))⁻¹`. -/
theorem not_besselIRatioDiv_lt_inv_zero {ν : ℝ} (hν : -1 < ν) :
    ¬ besselIRatioDiv ν 0 < (2 * (ν + 1))⁻¹ := by
  rw [besselIRatioDiv_zero hν]
  exact lt_irrefl _

end Real

end
