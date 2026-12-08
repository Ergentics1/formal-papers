module

public import PaperLib.Analysis.Asymptotics.KaramataInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Composition and Primitive Asymptotics for Regularly Varying Functions

This module extends Karamata's regular variation theory in
`PaperLib.Analysis.Asymptotics.RegularVariation`,
`PaperLib.Analysis.Asymptotics.Karamata`, and
`PaperLib.Analysis.Asymptotics.KaramataInverse` to composition and primitive integration across all
index regimes, supplying the analytic primitives used by
`PaperLib.Probability.MarkovBranching.ConvolutionAsymptotics` (unparameterized Karamata convolution
asymptotics and Euler's Beta reflection identity) and
`PaperLib.Probability.MarkovBranching.ParameterizedConvolutions` (parameterized convolution
asymptotics).

## Main declarations

- **Composition and tail limits**:
  `Asymptotics.IsRegularlyVarying.tendsto_atTop_of_pos`,
  `Asymptotics.IsRegularlyVarying.tendsto_nhds_zero_of_neg`,
  `Asymptotics.IsRegularlyVarying.comp`,
  `Asymptotics.IsSlowlyVarying.comp_isRegularlyVarying`,
  `Asymptotics.IsRegularlyVarying.tendsto_comp_div_atTop_zero`.
- **Primitive asymptotics for $R(t) = \int_0^t r(u)\,\mathrm{d}u$**:
  `Asymptotics.integral_pos_of_pos`, `Asymptotics.eventually_pos_integral_of_rpow_mul`,
  `Asymptotics.integrableOn_Ioi_of_gt_one`, `Asymptotics.tendsto_integral_atTop_of_gt_one`,
  `Asymptotics.isSlowlyVarying_integral_of_ge_one`,
  `Asymptotics.tendsto_mul_div_integral_atTop_of_ge_one`,
  `Asymptotics.isEquivalent_integral_of_lt_one`,
  `Asymptotics.isRegularlyVarying_integral_of_lt_one`,
  `Asymptotics.tendsto_integral_atTop_of_lt_one`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Composition and Tail Limits of Regularly Varying Functions -/

/-- A Borel measurable regularly varying function of strictly positive index $\rho > 0$ tends to
$+\infty$ at $+\infty$. -/
theorem IsRegularlyVarying.tendsto_atTop_of_pos {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) (hρ : 0 < ρ) :
    Tendsto f atTop atTop := by
  let L : ℝ → ℝ := fun x ↦ x ^ (-ρ) * f x
  have hL : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hf
  have hL_meas : Measurable L := (measurable_id.pow_const (-ρ)).mul hmeas
  refine (hL.tendsto_rpow_mul_atTop hL_meas hρ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [L]
  rw [← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]

/-- A Borel measurable regularly varying function of strictly negative index $\rho < 0$ tends to
$0$ at $+\infty$. -/
theorem IsRegularlyVarying.tendsto_nhds_zero_of_neg {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) (hρ : ρ < 0) :
    Tendsto f atTop (𝓝 0) := by
  have hinv := hf.inv.tendsto_atTop_of_pos hmeas.inv (neg_pos.mpr hρ)
  exact (tendsto_inv_atTop_zero.comp hinv).congr fun x ↦ inv_inv (f x)

/-- Composition of Borel measurable regularly varying functions: if $f$ is regularly varying of
index $\rho_1$ and $g$ is regularly varying of index $\rho_2 > 0$, then $f \circ g$ is regularly
varying of index $\rho_1 \rho_2$. -/
theorem IsRegularlyVarying.comp {f g : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hf : IsRegularlyVarying f ρ₁) (hf_meas : Measurable f)
    (hg : IsRegularlyVarying g ρ₂) (hg_meas : Measurable g) (hρ₂ : 0 < ρ₂) :
    IsRegularlyVarying (f ∘ g) (ρ₁ * ρ₂) := by
  have hg_top : Tendsto g atTop atTop := hg.tendsto_atTop_of_pos hg_meas hρ₂
  refine ⟨hg_top.eventually hf.1, fun c hc ↦ ?_⟩
  let u₀ : ℝ := c ^ ρ₂
  have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos hc ρ₂
  have h_unif := hf.tendstoUniformlyOn_div hf_meas (half_pos hu₀_pos) (b := 2 * u₀)
  have h_cont : ContinuousAt (fun u : ℝ ↦ u ^ ρ₁) u₀ :=
    Real.continuousAt_rpow_const u₀ ρ₁ (Or.inl hu₀_pos.ne')
  have h_g_lim : Tendsto (fun x ↦ g (c * x) / g x) atTop (𝓝 u₀) := hg.tendsto_div hc
  have h_comp_lim : Tendsto (fun x ↦ f ((g (c * x) / g x) * g x) / f (g x))
      atTop (𝓝 (u₀ ^ ρ₁)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp h_cont (ε / 2) (half_pos hε)
    obtain ⟨Y, hY⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp h_unif (ε / 2) (half_pos hε))
    obtain ⟨X, hX⟩ := eventually_atTop.mp <|
      (hg_top.eventually (eventually_ge_atTop Y)).and <|
      (h_g_lim.eventually (Icc_mem_nhds (half_lt_self hu₀_pos)
        (lt_two_mul_self hu₀_pos))).and <|
      (h_g_lim.eventually (Metric.ball_mem_nhds u₀ hδ_pos))
    refine ⟨X, fun x hx ↦ ?_⟩
    obtain ⟨hgx_Y, hmem, hball⟩ := hX x hx
    have h1 := hY (g x) hgx_Y (g (c * x) / g x) hmem
    have h2 := hδ hball
    rw [Real.dist_eq, abs_sub_comm] at h1
    rw [Real.dist_eq] at h2 ⊢
    calc |f ((g (c * x) / g x) * g x) / f (g x) - u₀ ^ ρ₁|
        ≤ |f ((g (c * x) / g x) * g x) / f (g x) - (g (c * x) / g x) ^ ρ₁| +
          |(g (c * x) / g x) ^ ρ₁ - u₀ ^ ρ₁| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have h_pow_eq : u₀ ^ ρ₁ = c ^ (ρ₁ * ρ₂) := by
    dsimp only [u₀]; rw [← Real.rpow_mul hc.le, mul_comm ρ₂ ρ₁]
  rw [h_pow_eq] at h_comp_lim
  refine h_comp_lim.congr' ?_
  filter_upwards [hg_top.eventually (eventually_gt_atTop (0 : ℝ))] with x hgx
  dsimp only [Function.comp_apply]
  rw [div_mul_cancel₀ _ hgx.ne']

/-- Composition of a Borel measurable slowly varying function with a Borel measurable regularly
varying function of strictly positive index $\rho > 0$ is slowly varying. -/
theorem IsSlowlyVarying.comp_isRegularlyVarying {L g : ℝ → ℝ} {ρ : ℝ}
    (hL : IsSlowlyVarying L) (hL_meas : Measurable L)
    (hg : IsRegularlyVarying g ρ) (hg_meas : Measurable g) (hρ : 0 < ρ) :
    IsSlowlyVarying (L ∘ g) := by
  rw [← isRegularlyVarying_zero_iff, ← zero_mul ρ]
  exact hL.isRegularlyVarying.comp hL_meas hg hg_meas hρ

/-- Potter-bound ratio decay along diverging arguments $a(t) / b(t) \to 0$ for a Borel measurable
regularly varying function of index $\rho > 0$. -/
theorem IsRegularlyVarying.tendsto_comp_div_atTop_zero {f a b : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) (hρ : 0 < ρ)
    (ha : Tendsto a atTop atTop) (hb : ∀ᶠ t in atTop, 0 < b t)
    (hab : Tendsto (fun t ↦ a t / b t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ f (a t) / f (b t)) atTop (𝓝 0) := by
  have hb_top : Tendsto b atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    obtain ⟨T, hT⟩ := eventually_atTop.mp <|
      (ha.eventually (eventually_ge_atTop (max M 1))).and <|
      hb.and (hab.eventually (Iio_mem_nhds zero_lt_one))
    refine ⟨T, fun t ht ↦ ?_⟩
    obtain ⟨hat, hbt, hdiv⟩ := hT t ht
    have ha_pos : 0 < a t := zero_lt_one.trans_le ((le_max_right M 1).trans hat)
    have hdiv_pos : 0 < a t / b t := div_pos ha_pos hbt
    have hle : a t ≤ b t := (div_le_one hbt).mp hdiv.le
    exact (le_max_left M 1).trans (hat.trans hle)
  have hδ : 0 < ρ / 2 := half_pos hρ
  obtain ⟨A, hA, T, hT, hpos, hpot⟩ := hf.hasPotterBound hmeas (ρ / 2) hδ
  have h_pow_zero : Tendsto (fun t ↦ A * (a t / b t) ^ (ρ / 2)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (ρ / 2)) 0 :=
      Real.continuousAt_rpow_const 0 (ρ / 2) (Or.inr hδ.le)
    have h := (hc.tendsto.comp hab).const_mul A
    simpa [Real.zero_rpow hδ.ne'] using h
  refine squeeze_zero' ?_ ?_ h_pow_zero
  · filter_upwards [ha.eventually (eventually_ge_atTop T),
      hb_top.eventually (eventually_ge_atTop T)] with t hat hbt
    exact (div_pos (hpos (a t) hat) (hpos (b t) hbt)).le
  · filter_upwards [ha.eventually (eventually_ge_atTop T),
      hb_top.eventually (eventually_ge_atTop T),
      hab.eventually (Iio_mem_nhds zero_lt_one)] with t hat hbt hdiv
    have ha_pos : 0 < a t := hT.trans_le hat
    have hb_pos : 0 < b t := hT.trans_le hbt
    have hstep := hpot (b t) hbt (a t) hat
    rw [max_rpow_eq_of_le_one (div_pos ha_pos hb_pos) hdiv.le hδ, mul_assoc,
      ← Real.rpow_add (div_pos ha_pos hb_pos), show ρ + -(ρ / 2) = ρ / 2 by ring] at hstep
    exact hstep

/-! ### 2. Primitive Asymptotics for Integrated Regularly Varying Functions -/

private lemma quasiMeasurePreserving_exp :
    QuasiMeasurePreserving Real.exp volume (volume.restrict (Ioi (0 : ℝ))) := by
  refine ⟨Real.measurable_exp.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
  rw [Measure.restrict_apply hs] at hzero
  rw [Measure.map_apply Real.measurable_exp hs]
  have h_sub : Real.exp ⁻¹' s ⊆ Real.log '' (s ∩ Ioi 0) :=
    fun u hu ↦ ⟨Real.exp u, ⟨hu, Real.exp_pos u⟩, Real.log_exp u⟩
  have h_diff : DifferentiableOn ℝ Real.log (s ∩ Ioi 0) :=
    fun x hx ↦ (Real.differentiableAt_log hx.2.ne').differentiableWithinAt
  exact measure_mono_null h_sub
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume) h_diff hzero)

private lemma tendstoUniformlyOn_sub_of_aemeasurable {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g volume)
    (hlim : ∀ s : ℝ, Tendsto (fun u ↦ g (u + s) - g u) atTop (𝓝 0)) (B : ℝ) :
    TendstoUniformlyOn (fun u s ↦ g (u + s) - g u) (fun _ ↦ 0) atTop (Icc (-B) B) := by
  by_contra h_not
  rw [Metric.tendstoUniformlyOn_iff] at h_not; push Not at h_not
  obtain ⟨ε, hε, h_bad⟩ := h_not
  have h_seq : ∀ n : ℕ, ∃ p : ℝ × ℝ, (n : ℝ) ≤ p.1 ∧ p.2 ∈ Icc (-B) B ∧
      ε ≤ |g (p.1 + p.2) - g p.1| := fun n ↦ by
    obtain ⟨u, hu, s, hs, hd⟩ := Filter.frequently_atTop.mp h_bad n
    exact ⟨(u, s), hu, hs, by simpa [Real.dist_eq, abs_sub_comm] using hd⟩
  choose p hp_ge hp_mem hp_dist using h_seq
  let u : ℕ → ℝ := fun n ↦ (p n).1
  let s : ℕ → ℝ := fun n ↦ (p n).2
  let g₀ : ℝ → ℝ := hg.mk g
  have hg₀_sm : StronglyMeasurable g₀ := hg.stronglyMeasurable_mk
  have hg₀_ae : g =ᵐ[volume] g₀ := hg.ae_eq_mk
  have hu_top : Tendsto u atTop atTop := tendsto_atTop_mono hp_ge tendsto_natCast_atTop_atTop
  have hus_top : Tendsto (fun n ↦ u n + s n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp only [u, s]; linarith [(hp_mem n).1])
      (hu_top.atTop_add (tendsto_const_nhds (x := -B)))
  have h_ae1 : ∀ᵐ y ∂volume, ∀ n : ℕ, g₀ (u n + y) = g (u n + y) :=
    ae_all_iff.mpr fun n ↦
      (measurePreserving_add_left volume (u n)).quasiMeasurePreserving.ae_eq_comp hg₀_ae.symm
  have h_ae2 : ∀ᵐ z ∂volume, ∀ n : ℕ, g₀ (u n + s n + z) = g (u n + s n + z) :=
    ae_all_iff.mpr fun n ↦
      (measurePreserving_add_left volume (u n + s n)).quasiMeasurePreserving.ae_eq_comp
        hg₀_ae.symm
  let F₁ : ℕ → ℝ → ℝ := fun n y ↦ g₀ (u n + y) - g (u n)
  let F₂ : ℕ → ℝ → ℝ := fun n z ↦ g₀ (u n + s n + z) - g (u n + s n)
  have hF₁_sm : ∀ n, StronglyMeasurable (F₁ n) := fun n ↦
    (hg₀_sm.comp_measurable (measurable_const.add measurable_id)).sub stronglyMeasurable_const
  have hF₂_sm : ∀ n, StronglyMeasurable (F₂ n) := fun n ↦
    (hg₀_sm.comp_measurable (measurable_const.add measurable_id)).sub stronglyMeasurable_const
  have hδ : (0 : ENNReal) < ENNReal.ofReal (1 / 3) := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨t₁, _, _, ht₁_le, ht₁_unif⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    hF₁_sm stronglyMeasurable_const (s := Icc (-B) (B + 1)) measurableSet_Icc
    measure_Icc_lt_top.ne
    (by
      filter_upwards [h_ae1] with y hy _
      exact (hlim y).comp hu_top |>.congr fun n ↦ by
        dsimp only [F₁, Function.comp_apply]; rw [hy n])
    hδ
  obtain ⟨t₂, _, _, ht₂_le, ht₂_unif⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    hF₂_sm stronglyMeasurable_const (s := Icc (0 : ℝ) 1) measurableSet_Icc
    measure_Icc_lt_top.ne
    (by
      filter_upwards [h_ae2] with z hz _
      exact (hlim z).comp hus_top |>.congr fun n ↦ by
        dsimp only [F₂, Function.comp_apply]; rw [hz n])
    hδ
  let N₁_set : Set ℝ := {y | ¬ ∀ n : ℕ, g₀ (u n + y) = g (u n + y)}
  let N₂_set : Set ℝ := {z | ¬ ∀ n : ℕ, g₀ (u n + s n + z) = g (u n + s n + z)}
  have hN₁_zero : volume N₁_set = 0 := ae_iff.mp h_ae1
  have hN₂_zero : volume N₂_set = 0 := ae_iff.mp h_ae2
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp ht₁_unif (ε / 2) (half_pos hε))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp ht₂_unif (ε / 2) (half_pos hε))
  let n : ℕ := max M₁ M₂
  let F : Set ℝ := Icc (0 : ℝ) 1 \ (t₂ ∪ N₂_set)
  let K : Set ℝ := (fun z ↦ s n + z) '' F
  have ht₂'_le : volume (t₂ ∪ N₂_set) ≤ ENNReal.ofReal (1 / 3) := by
    calc volume (t₂ ∪ N₂_set) ≤ volume t₂ + volume N₂_set := measure_union_le _ _
      _ = volume t₂ := by rw [hN₂_zero, add_zero]
      _ ≤ ENNReal.ofReal (1 / 3) := ht₂_le
  have ht₁'_le : volume (t₁ ∪ N₁_set) ≤ ENNReal.ofReal (1 / 3) := by
    calc volume (t₁ ∪ N₁_set) ≤ volume t₁ + volume N₁_set := measure_union_le _ _
      _ = volume t₁ := by rw [hN₁_zero, add_zero]
      _ ≤ ENNReal.ofReal (1 / 3) := ht₁_le
  have hF_vol : ENNReal.ofReal (2 / 3) ≤ volume F := by
    have h_union : ENNReal.ofReal 1 ≤ volume F + volume (t₂ ∪ N₂_set) :=
      (by simp [Real.volume_Icc] : volume (Icc (0 : ℝ) 1) = ENNReal.ofReal 1).symm.trans_le
        ((measure_mono fun x hx ↦
          (em (x ∈ t₂ ∪ N₂_set)).elim Or.inr fun h ↦ Or.inl ⟨hx, h⟩).trans
          (measure_union_le F (t₂ ∪ N₂_set)))
    have h23 : ENNReal.ofReal (2 / 3) + ENNReal.ofReal (1 / 3) = ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
      (h23.trans_le (h_union.trans (add_le_add_right ht₂'_le (volume F))))
  have hK_vol : volume K = volume F := by simp only [K, Set.image_add_left, measure_preimage_add]
  have hK_sub : K ⊆ Icc (-B) (B + 1) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨by linarith [(hp_mem n).1, hz.1.1], by linarith [(hp_mem n).2, hz.1.2]⟩
  have hKE : (K ∩ (Icc (-B) (B + 1) \ (t₁ ∪ N₁_set))).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hK_t₁ : K ⊆ t₁ ∪ N₁_set := fun y hyK ↦ by
      by_contra hyt₁; exact h_empty.subset ⟨hyK, hK_sub hyK, hyt₁⟩
    have h_real := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      (hF_vol.trans (hK_vol.symm.trans_le ((measure_mono hK_t₁).trans ht₁'_le)))
    norm_num at h_real
  obtain ⟨_, ⟨z, hzF, rfl⟩, hyE⟩ := hKE
  have hy_eq : g₀ (u n + (s n + z)) = g (u n + (s n + z)) :=
    by_contradiction fun hne ↦ hyE.2 (Or.inr fun h ↦ hne (h n))
  have hz_eq : g₀ (u n + s n + z) = g (u n + s n + z) :=
    by_contradiction fun hne ↦ hzF.2 (Or.inr fun h ↦ hne (h n))
  have h1 : |g (u n + (s n + z)) - g (u n)| < ε / 2 := by
    have hd := hM₁ n (le_max_left _ _) (s n + z) ⟨hyE.1, fun h ↦ hyE.2 (Or.inl h)⟩
    dsimp only [F₁] at hd
    rw [Real.dist_eq, zero_sub, abs_neg, hy_eq] at hd
    exact hd
  have h2 : |g (u n + s n + z) - g (u n + s n)| < ε / 2 := by
    have hd := hM₂ n (le_max_right _ _) z ⟨hzF.1, fun h ↦ hzF.2 (Or.inl h)⟩
    dsimp only [F₂] at hd
    rw [Real.dist_eq, zero_sub, abs_neg, hz_eq] at hd
    exact hd
  have h_eq : g (u n + s n) - g (u n) =
      (g (u n + (s n + z)) - g (u n)) - (g (u n + s n + z) - g (u n + s n)) := by
    rw [add_assoc]; ring
  exact lt_irrefl ε ((hp_dist n).trans_lt (h_eq ▸ (abs_sub _ _).trans_lt (by linarith)))

private lemma exists_potter_bound_of_aemeasurable {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : AEStronglyMeasurable L (volume.restrict (Ioi 0)))
    {A : ℝ} (hA : 1 < A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T > 0, (∀ x ≥ T, 0 < L x) ∧
      ∀ x ≥ T, ∀ y ≥ T, L y / L x ≤ A * max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (L (Real.exp u))
  have hg_ae : AEStronglyMeasurable g volume :=
    (Real.measurable_log.comp_aemeasurable
      (hmeas.aemeasurable.comp_quasiMeasurePreserving
        quasiMeasurePreserving_exp)).aestronglyMeasurable
  have hlim : ∀ s : ℝ, Tendsto (fun u ↦ g (u + s) - g u) atTop (𝓝 0) := fun s ↦ by
    have h_log := (Real.continuousAt_log one_ne_zero).tendsto.comp (hL.tendsto_div (Real.exp_pos s))
    rw [Function.comp_def, Real.log_one] at h_log
    refine (h_log.comp Real.tendsto_exp_atTop).congr' ?_
    have h_pos_s : ∀ᶠ x in atTop, 0 < L (Real.exp s * x) :=
      (tendsto_id.const_mul_atTop (Real.exp_pos s)).eventually hL.1
    filter_upwards [Real.tendsto_exp_atTop.eventually hL.1,
      Real.tendsto_exp_atTop.eventually h_pos_s] with u hu hus
    dsimp only [Function.comp_apply, g]
    rw [add_comm u s, Real.exp_add, Real.log_div hus.ne' hu.ne']
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_sub_of_aemeasurable hg_ae hlim 1)
    (min δ (Real.log A)) (lt_min hδ (Real.log_pos hA)))
  have h_unit : ∀ w ≥ U₁, ∀ s ∈ Icc (0 : ℝ) 1, |g (w + s) - g w| ≤ min δ (Real.log A) := by
    intro w hw s hs
    have hd := hU₁ w hw s ⟨by linarith [hs.1], hs.2⟩
    rw [Real.dist_eq, zero_sub, abs_neg] at hd; exact hd.le
  have h_pair : ∀ u ≥ U₁, ∀ v ≥ u, |g v - g u| ≤ δ * (v - u) + Real.log A := fun u hu v huv ↦ by
    have hstep := abs_sub_le_nat_add_of_unit_bound
      (fun w hw ↦ (h_unit w hw 1 ⟨zero_le_one, le_rfl⟩).trans (min_le_left _ _))
      (fun w hw r hr ↦ (h_unit w hw r hr).trans (min_le_right _ _)) hu huv
    have hk_le : (⌊v - u⌋₊ : ℝ) ≤ v - u := Nat.floor_le (sub_nonneg.mpr huv)
    nlinarith
  have h_symm : ∀ u ≥ U₁, ∀ v ≥ U₁, |g v - g u| ≤ δ * |v - u| + Real.log A := fun u hu v hv ↦ by
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]; exact h_pair u hu v huv
    · rw [abs_sub_comm, abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact h_pair v hv u hvu
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hL.1
  let T : ℝ := max 1 (max T₀ (Real.exp U₁))
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hpos_T : ∀ x ≥ T, 0 < L x :=
    fun x hx ↦ hT₀ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  refine ⟨T, hT_pos, hpos_T, fun x hx y hy ↦ ?_⟩
  have hx_pos : 0 < x := hT_pos.trans_le hx
  have hy_pos : 0 < y := hT_pos.trans_le hy
  have hlog_x : U₁ ≤ Real.log x := by
    rw [← Real.log_exp U₁]
    exact Real.log_le_log (Real.exp_pos U₁)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
  have hlog_y : U₁ ≤ Real.log y := by
    rw [← Real.log_exp U₁]
    exact Real.log_le_log (Real.exp_pos U₁)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hy)
  have h_bound := (le_abs_self _).trans (h_symm (Real.log x) hlog_x (Real.log y) hlog_y)
  dsimp only [g] at h_bound
  rw [Real.exp_log hx_pos, Real.exp_log hy_pos, ← Real.log_div hy_pos.ne' hx_pos.ne'] at h_bound
  have hyx_pos : 0 < y / x := div_pos hy_pos hx_pos
  have h_max : Real.exp (δ * |Real.log (y / x)|) ≤ max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by
    rcases le_total 0 (Real.log (y / x)) with hlog | hlog
    · rw [abs_of_nonneg hlog, mul_comm, ← Real.rpow_def_of_pos hyx_pos]; exact le_max_left _ _
    · rw [abs_of_nonpos hlog, mul_neg, ← neg_mul, mul_comm (-δ), ← Real.rpow_def_of_pos hyx_pos]
      exact le_max_right _ _
  calc L y / L x
      = Real.exp (Real.log (L y) - Real.log (L x)) := by
        rw [Real.exp_sub, Real.exp_log (hpos_T y hy), Real.exp_log (hpos_T x hx)]
    _ ≤ Real.exp (δ * |Real.log (y / x)| + Real.log A) := Real.exp_le_exp.mpr h_bound
    _ = A * Real.exp (δ * |Real.log (y / x)|) := by
        rw [Real.exp_add, Real.exp_log (zero_lt_one.trans hA), mul_comm]
    _ ≤ A * max ((y / x) ^ δ) ((y / x) ^ (-δ)) :=
        mul_le_mul_of_nonneg_left h_max (zero_lt_one.trans hA).le

private lemma tendsto_rpow_mul_atTop_of_aemeasurable {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : AEStronglyMeasurable L (volume.restrict (Ioi 0))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ x ^ ε * L x) atTop atTop := by
  obtain ⟨T, hT_pos, hpos, hpot⟩ :=
    exists_potter_bound_of_aemeasurable hL hmeas one_lt_two (half_pos hε)
  let c : ℝ := L T * T ^ (ε / 2) / 2
  have hc_pos : 0 < c :=
    div_pos (mul_pos (hpos T le_rfl) (Real.rpow_pos_of_pos hT_pos _)) two_pos
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (half_pos hε)).const_mul_atTop hc_pos)
  filter_upwards [eventually_ge_atTop T] with x hx
  have hx_pos : 0 < x := hT_pos.trans_le hx
  have hLx_pos : 0 < L x := hpos x hx
  have h_up := hpot x hx T le_rfl
  have hTx_pos : 0 < T / x := div_pos hT_pos hx_pos
  rw [max_rpow_eq_of_le_one hTx_pos ((div_le_one hx_pos).mpr hx) (half_pos hε),
    Real.rpow_neg hTx_pos.le, ← Real.inv_rpow hTx_pos.le, inv_div,
    Real.div_rpow hx_pos.le hT_pos.le] at h_up
  have h_low : L T * T ^ (ε / 2) / (2 * x ^ (ε / 2)) ≤ L x := by
    rw [div_le_iff₀ (mul_pos two_pos (Real.rpow_pos_of_pos hx_pos _))]
    have hTε_pos : 0 < T ^ (ε / 2) := Real.rpow_pos_of_pos hT_pos (ε / 2)
    have h_mul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hLx_pos).mp h_up) hTε_pos.le
    have h_cancel : 2 * (x ^ (ε / 2) / T ^ (ε / 2)) * L x * T ^ (ε / 2) =
        L x * (2 * x ^ (ε / 2)) := by field_simp [hTε_pos.ne']
    linarith
  calc c * x ^ (ε / 2)
      = x ^ ε * (L T * T ^ (ε / 2) / (2 * x ^ (ε / 2))) := by
        dsimp only [c]
        rw [show x ^ ε = x ^ (ε / 2) * x ^ (ε / 2) by rw [← Real.rpow_add hx_pos, add_halves]]
        field_simp [(Real.rpow_pos_of_pos hx_pos (ε / 2)).ne']
    _ ≤ x ^ ε * L x := mul_le_mul_of_nonneg_left h_low (Real.rpow_nonneg hx_pos.le ε)

/-- Strict positivity of $\int_0^t r(u)\,\mathrm{d}u$ for every $t > 0$ when $r$ is locally
integrable on $[0, \infty)$ and strictly positive on $(0, \infty)$. -/
theorem integral_pos_of_pos {r : ℝ → ℝ}
    (hloc : LocallyIntegrableOn r (Ici 0) volume) (hr_pos : ∀ t > 0, 0 < r t)
    {t : ℝ} (ht : 0 < t) :
    0 < ∫ u in (0 : ℝ)..t, r u := by
  rw [intervalIntegral.integral_of_le ht.le]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ (hr_pos u hu.1).le)
    ((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc |>.mono_set
      Ioc_subset_Icc_self)).mpr ?_
  have h_supp : Function.support r ∩ Ioc 0 t = Ioc 0 t :=
    inter_eq_right.mpr fun u hu ↦ (hr_pos u hu.1).ne'
  rw [h_supp, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)

/-- Eventual strict positivity of $\int_0^t r(u)\,\mathrm{d}u$ as $t \to +\infty$ when $r \ge 0$
on $[0, \infty)$, $r$ is locally integrable on $[0, \infty)$, and $r(t) = t^{-\theta} L(t)$ on
$(0, \infty)$ with $L$ slowly varying. -/
theorem eventually_pos_integral_of_rpow_mul {r L : ℝ → ℝ} {θ : ℝ}
    (hL : IsSlowlyVarying L) (hloc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr_eq : ∀ t > 0, r t = t ^ (-θ) * L t) :
    ∀ᶠ t in atTop, 0 < ∫ u in (0 : ℝ)..t, r u := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and hL.1)
  have hT₀_pos : 0 < T₀ := (hT₀ T₀ le_rfl).1
  refine eventually_atTop.mpr ⟨T₀ + 1, fun t ht ↦ ?_⟩
  have ht_T₀ : T₀ ≤ t := by linarith
  have hint1 : IntervalIntegrable r volume 0 T₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT₀_pos.le).mpr
      ((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
  have hint2 : IntervalIntegrable r volume T₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht_T₀).mpr
      ((hloc.mono_set (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr hT₀_pos.le))).integrableOn_isCompact isCompact_Icc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h_nonneg : 0 ≤ ∫ u in (0 : ℝ)..T₀, r u :=
    intervalIntegral.integral_nonneg hT₀_pos.le fun u hu ↦ hr_nn u hu.1
  have h_pos : 0 < ∫ u in T₀..t, r u := by
    rw [intervalIntegral.integral_of_le ht_T₀]
    have hr_pos_Ioc : ∀ u ∈ Ioc T₀ t, 0 < r u := fun u hu ↦ by
      have hu_pos : 0 < u := hT₀_pos.trans hu.1
      rw [hr_eq u hu_pos]
      exact mul_pos (Real.rpow_pos_of_pos hu_pos _) (hT₀ u hu.1.le).2
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ (hr_pos_Ioc u hu).le)
      hint2.1).mpr ?_
    have h_supp : Function.support r ∩ Ioc T₀ t = Ioc T₀ t :=
      inter_eq_right.mpr fun u hu ↦ (hr_pos_Ioc u hu).ne'
    rw [h_supp, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  linarith

private lemma isSlowlyVarying_pos_mul {r L : ℝ → ℝ} {θ : ℝ}
    (hL : IsSlowlyVarying L) (hr_eq : ∀ t > 0, r t = t ^ (-θ) * L t) :
    IsSlowlyVarying (fun t ↦ if 0 < t then t ^ θ * r t else 0) := by
  refine hL.congr ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  change L t = if 0 < t then t ^ θ * r t else 0
  rw [ite_eq_left ht, hr_eq t ht, ← mul_assoc, ← Real.rpow_add ht, add_neg_cancel,
    Real.rpow_zero, one_mul]

/-- Global integrability on $(0, \infty)$ in the integrable decay regime $\theta > 1$. -/
theorem integrableOn_Ioi_of_gt_one {r L : ℝ → ℝ} {θ : ℝ}
    (hθ : 1 < θ) (hL : IsSlowlyVarying L) (hmeas : Measurable r)
    (hloc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_eq : ∀ t > 0, r t = t ^ (-θ) * L t) :
    IntegrableOn r (Ioi 0) volume := by
  let L₁ : ℝ → ℝ := fun t ↦ if 0 < t then t ^ θ * r t else 0
  have hL₁_meas : Measurable L₁ :=
    Measurable.ite measurableSet_Ioi ((measurable_id.pow_const θ).mul hmeas) measurable_const
  have hL₁_sv : IsSlowlyVarying L₁ := isSlowlyVarying_pos_mul hL hr_eq
  obtain ⟨x, hx_pos, hx_int⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hL₁_sv.eventually_integrableOn_Ioi_rpow_mul hL₁_meas (neg_lt_neg hθ))).exists
  have h_tail : IntegrableOn r (Ioi x) volume := by
    refine hx_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := hx_pos.trans ht
    dsimp only [L₁]
    rw [ite_eq_left ht_pos, hr_eq t ht_pos, ← mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel,
      Real.rpow_zero, one_mul]
  have h_head : IntegrableOn r (Ioc 0 x) volume :=
    ((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  rw [← Ioc_union_Ioi_eq_Ioi hx_pos.le]
  exact h_head.union h_tail

/-- Convergence of $\int_0^t r(u)\,\mathrm{d}u$ to $\int_{(0, \infty)} r(u)\,\mathrm{d}u$ as
$t \to +\infty$ when $\theta > 1$. -/
theorem tendsto_integral_atTop_of_gt_one {r L : ℝ → ℝ} {θ : ℝ}
    (hθ : 1 < θ) (hL : IsSlowlyVarying L) (hmeas : Measurable r)
    (hloc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_eq : ∀ t > 0, r t = t ^ (-θ) * L t) :
    Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, r u) atTop (𝓝 (∫ u in Ioi (0 : ℝ), r u)) :=
  intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
    (integrableOn_Ioi_of_gt_one hθ hL hmeas hloc hr_eq) tendsto_id

private lemma tendsto_atTop_integral_of_nonneg_of_not_integrableOn {r : ℝ → ℝ}
    (hloc : LocallyIntegrableOn r (Ici 0) volume) (hr_nn : ∀ t ≥ 0, 0 ≤ r t)
    (hnot : ¬ IntegrableOn r (Ioi 0) volume) :
    Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, r u) atTop atTop := by
  let R : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, r u
  have hR_mono : MonotoneOn R (Ici 0) := fun a ha b hb hab ↦ by
    have hint : IntervalIntegrable r volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((hloc.mono_set (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr ha))).integrableOn_isCompact isCompact_Icc)
    have h0a : IntervalIntegrable r volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
        ((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    dsimp only [R]
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hint
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hab fun u hu ↦
      hr_nn u (ha.trans hu.1)
    linarith
  by_contra h_not_top
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t ≥ 0, R t ≤ M := by
    by_contra h_unbdd; push Not at h_unbdd
    rw [tendsto_atTop_atTop] at h_not_top; push Not at h_not_top
    obtain ⟨B, hB⟩ := h_not_top
    obtain ⟨t₀, ht₀_nn, ht₀_gt⟩ := h_unbdd (max B 0)
    obtain ⟨t₁, ht₁_t₀, ht₁_lt⟩ := hB t₀
    exact (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left B 0) ht₀_gt)
      (hR_mono ht₀_nn (ht₀_nn.trans ht₁_t₀) ht₁_t₀)).not_gt ht₁_lt
  have h_ae_meas : AEStronglyMeasurable r (volume.restrict (Ioi 0)) :=
    hloc.aestronglyMeasurable.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  have h_finite : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (r u) < ⊤ := by
    let r₀ : ℝ → ℝ := h_ae_meas.aemeasurable.mk r
    let F_ind : ℕ → ℝ → ENNReal :=
      fun n ↦ (Ioc (0 : ℝ) (n + 1 : ℕ)).indicator (fun u ↦ ENNReal.ofReal (r₀ u))
    have h_mono : Monotone F_ind := fun m n hmn u ↦ by
      dsimp only [F_ind]
      exact indicator_le_indicator_of_subset
        (Ioc_subset_Ioc_right (Nat.cast_le.mpr (Nat.add_le_add_right hmn 1)))
        (fun _ ↦ zero_le) u
    have h_meas : ∀ n, Measurable (F_ind n) := fun n ↦
      (ENNReal.measurable_ofReal.comp h_ae_meas.aemeasurable.measurable_mk).indicator
        measurableSet_Ioc
    have h_eq_sup : (fun u ↦ ENNReal.ofReal (r u)) =ᵐ[volume.restrict (Ioi 0)]
        (fun u ↦ ⨆ n, F_ind n u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, h_ae_meas.aemeasurable.ae_eq_mk]
        with u hu hu_mk
      obtain ⟨n, hn⟩ := exists_nat_gt u
      have h_mem : u ∈ Ioc (0 : ℝ) (n + 1 : ℕ) :=
        ⟨hu, hn.le.trans (by exact_mod_cast Nat.le_succ n)⟩
      refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
      · have h_val : ENNReal.ofReal (r u) = F_ind n u := by
          dsimp only [F_ind]; rw [indicator_of_mem h_mem, hu_mk]
        rw [h_val]
        exact le_iSup (fun k ↦ F_ind k u) n
      · dsimp only [F_ind]
        rw [hu_mk]
        exact indicator_le_self (Ioc (0 : ℝ) (k + 1 : ℕ)) (fun x ↦ ENNReal.ofReal (r₀ x)) u
    rw [lintegral_congr_ae h_eq_sup, lintegral_iSup h_meas h_mono]
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := M))
    have hn_pos : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
    have hint_n : IntegrableOn r (Ioc (0 : ℝ) (n + 1 : ℕ)) volume :=
      ((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have h_congr_n : ∫⁻ u in Ioi (0 : ℝ), F_ind n u =
        ∫⁻ u in Ioc (0 : ℝ) (n + 1 : ℕ), ENNReal.ofReal (r u) := by
      dsimp only [F_ind]
      rw [lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Ioi_self]
      exact lintegral_congr_ae
        ((ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
          h_ae_meas.aemeasurable.ae_eq_mk).mono fun u hu ↦ by dsimp only [r₀]; rw [← hu])
    rw [h_congr_n, ← ofReal_integral_eq_lintegral_ofReal hint_n
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ hr_nn u hu.1.le),
      ← intervalIntegral.integral_of_le hn_pos]
    exact ENNReal.ofReal_le_ofReal (hM _ hn_pos)
  exact hnot ⟨h_ae_meas, (hasFiniteIntegral_iff_ofReal
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hr_nn u hu.le)).mpr h_finite⟩

private lemma isSlowlyVarying_and_tendsto_mul_div_integral_of_ge_one {r L : ℝ → ℝ} {θ : ℝ}
    (hθ : 1 ≤ θ) (hL : IsSlowlyVarying L) (hmeas : Measurable r)
    (hloc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr_eq : ∀ t > 0, r t = t ^ (-θ) * L t) :
    IsSlowlyVarying (fun t ↦ ∫ u in (0 : ℝ)..t, r u) ∧
      Tendsto (fun t ↦ t * r t / ∫ u in (0 : ℝ)..t, r u) atTop (𝓝 0) := by
  let R : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, r u
  have hR_pos := eventually_pos_integral_of_rpow_mul hL hloc hr_nn hr_eq
  let L₁ : ℝ → ℝ := fun t ↦ if 0 < t then t ^ θ * r t else 0
  have hL₁_meas : Measurable L₁ :=
    Measurable.ite measurableSet_Ioi ((measurable_id.pow_const θ).mul hmeas) measurable_const
  have hL₁_sv : IsSlowlyVarying L₁ := isSlowlyVarying_pos_mul hL hr_eq
  have hL₁_eq : ∀ t > 0, r t = t ^ (-θ) * L₁ t := fun t ht ↦ by
    dsimp only [L₁]
    rw [ite_eq_left ht, ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]
  have h_finite_case : IntegrableOn r (Ioi 0) volume →
      Tendsto (fun t ↦ t * r t) atTop (𝓝 0) →
      IsSlowlyVarying R ∧ Tendsto (fun t ↦ t * r t / R t) atTop (𝓝 0) := fun hint htr ↦ by
    have hR_lim : Tendsto R atTop (𝓝 (∫ u in Ioi (0 : ℝ), r u)) :=
      intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint tendsto_id
    have hR_mono : MonotoneOn R (Ici 0) := fun a ha b hb hab ↦ by
      have hint_ab : IntervalIntegrable r volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          ((hloc.mono_set (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr ha))).integrableOn_isCompact isCompact_Icc)
      have h0a : IntervalIntegrable r volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
          ((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
      dsimp only [R]
      have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hint_ab
      have hnn := intervalIntegral.integral_nonneg (μ := volume) hab fun u hu ↦
        hr_nn u (ha.trans hu.1)
      linarith
    obtain ⟨T₀, hT₀_nn, hT₀_pos⟩ := ((eventually_ge_atTop (0 : ℝ)).and hR_pos).exists
    have hR_inf_pos : 0 < ∫ u in Ioi (0 : ℝ), r u := by
      refine lt_of_lt_of_le hT₀_pos (ge_of_tendsto hR_lim ?_)
      filter_upwards [eventually_ge_atTop T₀] with t ht
      exact hR_mono hT₀_nn (hT₀_nn.trans ht) ht
    refine ⟨IsSlowlyVarying.of_tendsto_nhds hR_inf_pos hR_lim, ?_⟩
    have hdiv := htr.div hR_lim hR_inf_pos.ne'
    rw [zero_div] at hdiv
    exact hdiv
  rcases eq_or_lt_of_le hθ with rfl | hθ_gt
  · by_cases hint : IntegrableOn r (Ioi 0) volume
    · refine h_finite_case hint ?_
      have hint₁ : IntegrableOn (fun t ↦ L₁ t / t) (Ioi (1 : ℝ)) volume := by
        refine (hint.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t ht ↦ ?_)
          measurableSet_Ioi
        rw [hL₁_eq t (zero_lt_one.trans ht), Real.rpow_neg_one, div_eq_inv_mul]
      have h_div := (hL₁_sv.tendsto_div_setIntegral_Ioi_div_and_isSlowlyVarying
        hL₁_meas zero_lt_one hint₁).1
      have h_tail : Tendsto (fun x : ℝ ↦ ∫ t in Ioi x, L₁ t / t) atTop (𝓝 0) := by
        have h_lim := intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) hint₁ tendsto_id
        have h_sub : Tendsto (fun x : ℝ ↦ (∫ t in Ioi (1 : ℝ), L₁ t / t) -
            ∫ t in (1 : ℝ)..x, L₁ t / t) atTop (𝓝 0) := by
          have hs := (tendsto_const_nhds (x := ∫ t in Ioi (1 : ℝ), L₁ t / t)).sub h_lim
          simpa only [sub_self, Function.comp_def, id_eq] using hs
        refine h_sub.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
        have hx' : (1 : ℝ) ≤ x := hx
        have h_union := setIntegral_union (Ioc_disjoint_Ioi (a := 1) le_rfl)
          measurableSet_Ioi (hint₁.mono_set (Ioc_subset_Ioi_self))
          (hint₁.mono_set (Ioi_subset_Ioi hx'))
        rw [Ioc_union_Ioi_eq_Ioi (a := 1) (b := x) hx', ← intervalIntegral.integral_of_le hx']
          at h_union
        linarith
      have hL₁_zero : Tendsto L₁ atTop (𝓝 0) := by
        have h_prod := h_div.mul h_tail
        rw [mul_zero] at h_prod
        refine h_prod.congr' ?_
        obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hL₁_sv.1
        filter_upwards [eventually_ge_atTop (max 1 T₁)] with x hx
        have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
        have hxT₁ : T₁ ≤ x := (le_max_right _ _).trans hx
        have hint_x : IntegrableOn (fun t ↦ L₁ t / t) (Ioi x) volume :=
          hint₁.mono_set (Ioi_subset_Ioi hx1)
        have h_pos_tail : 0 < ∫ t in Ioi x, L₁ t / t := by
          refine (setIntegral_pos_iff_support_of_nonneg_ae
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
              div_nonneg (hT₁ t (hxT₁.trans ht.le)).le
                (zero_lt_one.trans (hx1.trans_lt ht)).le)
            hint_x).mpr ?_
          have hsub : Ioo x (x + 1) ⊆ Function.support (fun t ↦ L₁ t / t) ∩ Ioi x := fun t ht ↦
            ⟨div_ne_zero (hT₁ t (hxT₁.trans ht.1.le)).ne'
              (zero_lt_one.trans (hx1.trans_lt ht.1)).ne', ht.1⟩
          refine lt_of_lt_of_le ?_ (measure_mono hsub)
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_pos.mpr (by linarith)
        exact div_mul_cancel₀ _ h_pos_tail.ne'
      refine hL₁_zero.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      dsimp only
      rw [hL₁_eq t ht, Real.rpow_neg_one, mul_inv_cancel_left₀ ht.ne']
    · have hR_top : Tendsto R atTop atTop :=
        tendsto_atTop_integral_of_nonneg_of_not_integrableOn hloc hr_nn hint
      let J : ℝ → ℝ := fun x ↦ ∫ t in (1 : ℝ)..x, L₁ t / t
      have hloc₁ : LocallyIntegrableOn (fun t ↦ L₁ t / t) (Ici (1 : ℝ)) volume := by
        intro x hx
        have h_on : IntegrableOn (fun t ↦ L₁ t / t) (Icc 1 (x + 1)) volume :=
          ((hloc.mono_set (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr zero_le_one))).integrableOn_isCompact isCompact_Icc).congr_fun
            (fun t ht ↦ by
              rw [hL₁_eq t (zero_lt_one.trans_le ht.1), Real.rpow_neg_one, div_eq_inv_mul])
            measurableSet_Icc
        exact ⟨Icc 1 (x + 1), (mem_nhdsWithin (t := Icc 1 (x + 1))).mpr
          ⟨Ioo (x - 1) (x + 1), isOpen_Ioo, ⟨by linarith, by linarith⟩,
            fun y hy ↦ ⟨hy.2, hy.1.2.le⟩⟩, h_on⟩
      have h_split : ∀ x ≥ (1 : ℝ), R x = R 1 + J x := fun x hx ↦ by
        have h01 : IntervalIntegrable r volume 0 1 :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
            ((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
        have h1x : IntervalIntegrable r volume 1 x :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
            ((hloc.mono_set (Icc_subset_Ici_self.trans
              (Ici_subset_Ici.mpr zero_le_one))).integrableOn_isCompact isCompact_Icc)
        have h_congr : (∫ t in (1 : ℝ)..x, r t) = J x := by
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
          rw [uIoc_of_le hx] at ht
          rw [hL₁_eq t (zero_lt_one.trans ht.1), Real.rpow_neg_one, div_eq_inv_mul]
        dsimp only [R]
        rw [← intervalIntegral.integral_add_adjacent_intervals h01 h1x, h_congr]
      have hJ_top : Tendsto J atTop atTop := by
        refine (hR_top.atTop_add (tendsto_const_nhds (x := -R 1))).congr'
          ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
        linarith [h_split x hx]
      have hJ_sv : IsSlowlyVarying J :=
        hL₁_sv.isSlowlyVarying_integral_div hL₁_meas zero_lt_one hloc₁ hJ_top
      have hJ_div : Tendsto (fun x ↦ L₁ x / J x) atTop (𝓝 0) :=
        hL₁_sv.tendsto_div_integral_div hL₁_meas zero_lt_one hloc₁ hJ_top
      have hRJ_eq : R ~[atTop] J := by
        refine isEquivalent_of_tendsto_one ?_
        have hlim : Tendsto (fun x ↦ R 1 / J x + 1) atTop (𝓝 (0 + 1)) :=
          (tendsto_const_nhds.div_atTop hJ_top).add tendsto_const_nhds
        rw [zero_add] at hlim
        refine hlim.congr' ((eventually_ge_atTop (1 : ℝ)).and
          (hJ_top.eventually_gt_atTop 0) |>.mono fun x ⟨hx1, hJx⟩ ↦ ?_)
        dsimp only [Pi.div_apply]
        rw [h_split x hx1, add_div, div_self hJx.ne']
      refine ⟨hJ_sv.of_isEquivalent hRJ_eq, ?_⟩
      have h_prod : Tendsto (fun t ↦ (L₁ t / J t) * (J t / R t)) atTop (𝓝 (0 * 1)) :=
        hJ_div.mul ((isEquivalent_iff_tendsto_one
          (hR_pos.mono fun _ ht ↦ ht.ne')).mp hRJ_eq.symm)
      rw [zero_mul] at h_prod
      refine h_prod.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), hJ_top.eventually_gt_atTop 0] with t ht1 hJt
      dsimp only [R]
      rw [hL₁_eq t (zero_lt_one.trans_le ht1), Real.rpow_neg_one,
        mul_inv_cancel_left₀ (zero_lt_one.trans_le ht1).ne']
      field_simp [hJt.ne']
  · refine h_finite_case (integrableOn_Ioi_of_gt_one hθ_gt hL hmeas hloc hr_eq) ?_
    have h_neg_lim : Tendsto (fun t : ℝ ↦ t ^ (-(θ - 1)) * L₁ t) atTop (𝓝 0) :=
      hL₁_sv.tendsto_rpow_neg_mul_nhds_zero hL₁_meas (sub_pos.mpr hθ_gt)
    refine h_neg_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only
    rw [hL₁_eq t ht, ← mul_assoc]
    congr 1
    rw [← Real.rpow_one_add' ht.le (by linarith : (1 : ℝ) + (-θ) ≠ 0)]
    congr 1; ring

/-- Slow variation of the primitive $R(t) = \int_0^t r(u)\,\mathrm{d}u$ when
$r(t) = t^{-\theta} L(t)$ on $(0, \infty)$ with $\theta \ge 1$ and $L$ slowly varying. -/
theorem isSlowlyVarying_integral_of_ge_one {r L : ℝ → ℝ} {θ : ℝ}
    (hθ : 1 ≤ θ) (hL : IsSlowlyVarying L) (hmeas : Measurable r)
    (hloc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr_eq : ∀ t > 0, r t = t ^ (-θ) * L t) :
    IsSlowlyVarying (fun t ↦ ∫ u in (0 : ℝ)..t, r u) :=
  (isSlowlyVarying_and_tendsto_mul_div_integral_of_ge_one hθ hL hmeas hloc hr_nn hr_eq).1

/-- Ratio decay $t r(t) / \int_0^t r(u)\,\mathrm{d}u \to 0$ as $t \to +\infty$ when
$r(t) = t^{-\theta} L(t)$ on $(0, \infty)$ with $\theta \ge 1$ and $L$ slowly varying. -/
theorem tendsto_mul_div_integral_atTop_of_ge_one {r L : ℝ → ℝ} {θ : ℝ}
    (hθ : 1 ≤ θ) (hL : IsSlowlyVarying L) (hmeas : Measurable r)
    (hloc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t) (hr_eq : ∀ t > 0, r t = t ^ (-θ) * L t) :
    Tendsto (fun t ↦ t * r t / ∫ u in (0 : ℝ)..t, r u) atTop (𝓝 0) :=
  (isSlowlyVarying_and_tendsto_mul_div_integral_of_ge_one hθ hL hmeas hloc hr_nn hr_eq).2

/-- Karamata primitive asymptotic $\int_0^t r(u)\,\mathrm{d}u \sim \frac{t r(t)}{1 - \theta}$ as
$t \to +\infty$ when $r(t) = t^{-\theta} L(t)$ on $(0, \infty)$ with $\theta < 1$ and $L$ slowly
varying. -/
theorem isEquivalent_integral_of_lt_one {r L : ℝ → ℝ} {θ : ℝ}
    (hθ : θ < 1) (hL : IsSlowlyVarying L)
    (hloc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_eq : ∀ t > 0, r t = t ^ (-θ) * L t) :
    (fun t ↦ ∫ u in (0 : ℝ)..t, r u) ~[atTop] (fun t ↦ t * r t / (1 - θ)) := by
  have hθ1 : 0 < 1 - θ := sub_pos.mpr hθ
  let L₁ : ℝ → ℝ := fun t ↦ if 0 < t then t ^ θ * r t else 0
  have hL₁_ae : AEStronglyMeasurable L₁ (volume.restrict (Ioi 0)) := by
    have hr_ae : AEStronglyMeasurable r (volume.restrict (Ioi 0)) :=
      hloc.aestronglyMeasurable.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
    refine ((measurable_id.pow_const θ).aestronglyMeasurable.mul hr_ae).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (ite_eq_left ht).symm
  have hL₁_sv : IsSlowlyVarying L₁ := isSlowlyVarying_pos_mul hL hr_eq
  have hL₁_eq : ∀ t > 0, r t = t ^ (-θ) * L₁ t := fun t ht ↦ by
    dsimp only [L₁]
    rw [ite_eq_left ht, ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]
  let δ : ℝ := (1 - θ) / 2
  have hδ : 0 < δ := half_pos hθ1
  obtain ⟨T, hT_pos, hpos_T, hpot_T⟩ :=
    exists_potter_bound_of_aemeasurable hL₁_sv hL₁_ae one_lt_two hδ
  have h_top : Tendsto (fun t : ℝ ↦ t ^ (1 - θ) * L₁ t) atTop atTop :=
    tendsto_rpow_mul_atTop_of_aemeasurable hL₁_sv hL₁_ae hθ1
  have h_tail : Tendsto (fun t ↦ (∫ u in T..t, r u) / (t ^ (1 - θ) * L₁ t))
      atTop (𝓝 (1 / (1 - θ))) := by
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let F : ℝ → ℝ → ℝ := fun t v ↦
      (Ioc (T / t) 1).indicator (fun v ↦ v ^ (-θ) * (L₁ (t * v) / L₁ t)) v
    let bound : ℝ → ℝ := fun v ↦ 2 * v ^ (-θ - δ)
    have h_bound_int : Integrable bound μ :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by dsimp only [δ]; linarith))).const_mul 2
    have hF_meas : ∀ᶠ t in atTop, AEStronglyMeasurable (F t) μ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h_mul_qmp : QuasiMeasurePreserving (fun v : ℝ ↦ t * v) μ
          (volume.restrict (Ioi 0)) := by
        refine ⟨(measurable_id.const_mul t).aemeasurable,
          Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
        rw [Measure.restrict_apply hs] at h0
        have h_sub : (fun v : ℝ ↦ t * v) ⁻¹' s ∩ Ioc 0 1 ⊆
            (fun v : ℝ ↦ t * v) ⁻¹' (s ∩ Ioi 0) :=
          fun v ⟨hvs, hv0, _⟩ ↦ ⟨hvs, mul_pos ht hv0⟩
        have hm : Measurable (fun v : ℝ ↦ t * v) := measurable_id.const_mul t
        rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
        refine measure_mono_null h_sub ?_
        have h_smul : (fun v : ℝ ↦ t * v) ⁻¹' (s ∩ Ioi 0) =
            (t • ·) ⁻¹' (s ∩ Ioi 0) := rfl
        rw [h_smul, Measure.addHaar_preimage_smul volume ht.ne' (s ∩ Ioi 0), h0, mul_zero]
      have hL_comp_ae : AEStronglyMeasurable (fun v ↦ L₁ (t * v)) μ :=
        (hL₁_ae.aemeasurable.comp_quasiMeasurePreserving h_mul_qmp).aestronglyMeasurable
      exact (((measurable_id.pow_const (-θ)).aestronglyMeasurable.mul
        ((hL_comp_ae.aemeasurable.div_const (L₁ t)).aestronglyMeasurable))).indicator
        measurableSet_Ioc
    have hF_le : ∀ᶠ t in atTop, ∀ᵐ v ∂μ, ‖F t v‖ ≤ bound v := by
      filter_upwards [eventually_ge_atTop T] with t ht
      have ht_pos : 0 < t := hT_pos.trans_le ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      dsimp only [F, bound]
      by_cases h_mem : v ∈ Ioc (T / t) 1
      · rw [indicator_of_mem h_mem]
        have htv_T : T ≤ t * v := by
          have := (div_lt_iff₀ ht_pos).mp h_mem.1; linarith
        have hstep := hpot_T t ht (t * v) htv_T
        rw [mul_div_cancel_left₀ v ht_pos.ne', max_rpow_eq_of_le_one hv.1 h_mem.2 hδ] at hstep
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le (-θ))
          (div_pos (hpos_T _ htv_T) (hpos_T t ht)).le)]
        calc v ^ (-θ) * (L₁ (t * v) / L₁ t) ≤ v ^ (-θ) * (2 * v ^ (-δ)) :=
              mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hv.1.le (-θ))
          _ = 2 * v ^ (-θ - δ) := by
              rw [show v ^ (-θ) * (2 * v ^ (-δ)) = 2 * (v ^ (-θ) * v ^ (-δ)) by ring,
                ← Real.rpow_add hv.1, sub_eq_add_neg]
      · rw [indicator_of_notMem h_mem, norm_zero]
        exact mul_nonneg two_pos.le (Real.rpow_nonneg hv.1.le _)
    have hF_lim : ∀ᵐ v ∂μ, Tendsto (fun t ↦ F t v) atTop (𝓝 (v ^ (-θ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have h_prod : Tendsto (fun t ↦ v ^ (-θ) * (L₁ (t * v) / L₁ t)) atTop (𝓝 (v ^ (-θ))) := by
        simpa only [mul_one] using tendsto_const_nhds.mul (hL₁_sv.tendsto_div_mul_right hv.1)
      refine h_prod.congr' ?_
      filter_upwards [(tendsto_const_nhds.div_atTop tendsto_id).eventually
        (gt_mem_nhds hv.1)] with t ht_lt
      exact (indicator_of_mem (s := Ioc (T / t) 1)
        (f := fun v ↦ v ^ (-θ) * (L₁ (t * v) / L₁ t)) (Set.mem_Ioc.mpr ⟨ht_lt, hv.2⟩)).symm
    have h_dct :=
      tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_le h_bound_int hF_lim
    have h_int_eval : ∫ v, v ^ (-θ) ∂μ = 1 / (1 - θ) := by
      change ∫ v in Ioc (0 : ℝ) 1, v ^ (-θ) = 1 / (1 - θ)
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
        Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, show -θ + 1 = 1 - θ by ring]
    rw [h_int_eval] at h_dct
    refine h_dct.congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have hLt_ne : L₁ t ≠ 0 := (hpos_T t ht).ne'
    change ∫ v in Ioc (0 : ℝ) 1, F t v = (∫ u in T..t, r u) / (t ^ (1 - θ) * L₁ t)
    symm
    have hcomp := intervalIntegral.smul_integral_comp_mul_left
      (f := r) (a := T / t) (b := 1) t
    rw [mul_div_cancel₀ T ht_pos.ne', mul_one] at hcomp
    rw [← hcomp, smul_eq_mul, intervalIntegral.integral_of_le ((div_le_one ht_pos).mpr ht)]
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_left (div_pos hT_pos ht_pos).le)]
    have h_eq : ∫ v in Ioc (T / t) 1, r (t * v) =
        ∫ v in Ioc (T / t) 1, (t ^ (-θ) * L₁ t) * (v ^ (-θ) * (L₁ (t * v) / L₁ t)) :=
      setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
        have hv_pos : 0 < v := (div_pos hT_pos ht_pos).trans hv.1
        rw [hL₁_eq (t * v) (mul_pos ht_pos hv_pos), Real.mul_rpow ht_pos.le hv_pos.le]
        field_simp [hLt_ne]
    rw [h_eq, MeasureTheory.integral_const_mul, ← mul_assoc, ← mul_assoc t (t ^ (-θ)) (L₁ t),
      ← Real.rpow_one_add' ht_pos.le (by linarith : (1 : ℝ) + (-θ) ≠ 0),
      show (1 : ℝ) + (-θ) = 1 - θ by ring]
    exact mul_div_cancel_left₀ _ (mul_ne_zero (Real.rpow_pos_of_pos ht_pos _).ne' hLt_ne)
  have h_sum : Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, r u) / (t ^ (1 - θ) * L₁ t))
      atTop (𝓝 (1 / (1 - θ))) := by
    have h0 : Tendsto (fun t ↦ (∫ u in (0 : ℝ)..T, r u) / (t ^ (1 - θ) * L₁ t) +
        (∫ u in T..t, r u) / (t ^ (1 - θ) * L₁ t)) atTop (𝓝 (0 + 1 / (1 - θ))) :=
      (tendsto_const_nhds.div_atTop h_top).add h_tail
    rw [zero_add] at h0
    refine h0.congr' ((eventually_ge_atTop T).mono fun t ht ↦ ?_)
    have hint_head : IntervalIntegrable r volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT_pos.le).mpr
        ((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    have hint_tail : IntervalIntegrable r volume T t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        ((hloc.mono_set (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr hT_pos.le))).integrableOn_isCompact isCompact_Icc)
    rw [← add_div, intervalIntegral.integral_add_adjacent_intervals hint_head hint_tail]
  have h_eq1 : (fun t ↦ ∫ u in (0 : ℝ)..t, r u) ~[atTop]
      (fun t ↦ t ^ (1 - θ) * L₁ t / (1 - θ)) := by
    refine isEquivalent_of_tendsto_one ?_
    have h1 := h_sum.mul_const (1 - θ)
    rw [one_div_mul_cancel hθ1.ne'] at h1
    exact h1.congr fun t ↦ by
      change (∫ u in (0 : ℝ)..t, r u) / (t ^ (1 - θ) * L₁ t) * (1 - θ) =
        (∫ u in (0 : ℝ)..t, r u) / (t ^ (1 - θ) * L₁ t / (1 - θ))
      rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  refine h_eq1.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h_rpow : t ^ (1 - θ) = t ^ (-θ) * t := by
    rw [← Real.rpow_add_one ht.ne' (-θ), neg_add_eq_sub]
  rw [hL₁_eq t ht, h_rpow]
  ring

/-- Regular variation of index $1 - \theta > 0$ for $R(t) = \int_0^t r(u)\,\mathrm{d}u$ when
$r(t) = t^{-\theta} L(t)$ on $(0, \infty)$ with $\theta < 1$ and $L$ slowly varying. -/
theorem isRegularlyVarying_integral_of_lt_one {r L : ℝ → ℝ} {θ : ℝ}
    (hθ : θ < 1) (hL : IsSlowlyVarying L)
    (hloc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_eq : ∀ t > 0, r t = t ^ (-θ) * L t) :
    IsRegularlyVarying (fun t ↦ ∫ u in (0 : ℝ)..t, r u) (1 - θ) := by
  have h_eq := isEquivalent_integral_of_lt_one hθ hL hloc hr_eq
  have h_rhs : IsRegularlyVarying (fun t ↦ t * r t / (1 - θ)) (1 - θ) := by
    have h_base : IsRegularlyVarying (fun t ↦ (1 - θ)⁻¹ * (t ^ (1 - θ) * L t)) (1 - θ) := by
      have h_sv : IsSlowlyVarying (fun t ↦ (1 - θ)⁻¹ * L t) :=
        hL.const_mul (inv_pos.mpr (sub_pos.mpr hθ))
      refine (h_sv.rpow_mul (1 - θ)).congr (Eventually.of_forall fun t ↦ ?_)
      dsimp only; ring
    refine h_base.congr ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only
    have h_rpow : t ^ (1 - θ) = t ^ (-θ) * t := by
      rw [← Real.rpow_add_one ht.ne' (-θ), neg_add_eq_sub]
    rw [hr_eq t ht, h_rpow]
    ring
  exact h_rhs.of_isEquivalent h_eq

/-- Divergence of $\int_0^t r(u)\,\mathrm{d}u \to +\infty$ as $t \to +\infty$ when
$r(t) = t^{-\theta} L(t)$ on $(0, \infty)$ with $\theta < 1$ and $L$ slowly varying. -/
theorem tendsto_integral_atTop_of_lt_one {r L : ℝ → ℝ} {θ : ℝ}
    (hθ : θ < 1) (hL : IsSlowlyVarying L)
    (hloc : LocallyIntegrableOn r (Ici 0) volume)
    (hr_eq : ∀ t > 0, r t = t ^ (-θ) * L t) :
    Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, r u) atTop atTop := by
  have hθ1 : 0 < 1 - θ := sub_pos.mpr hθ
  let L₁ : ℝ → ℝ := fun t ↦ if 0 < t then t ^ θ * r t else 0
  have hL₁_ae : AEStronglyMeasurable L₁ (volume.restrict (Ioi 0)) := by
    have hr_ae : AEStronglyMeasurable r (volume.restrict (Ioi 0)) :=
      hloc.aestronglyMeasurable.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
    refine ((measurable_id.pow_const θ).aestronglyMeasurable.mul hr_ae).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (ite_eq_left ht).symm
  have hL₁_sv : IsSlowlyVarying L₁ := isSlowlyVarying_pos_mul hL hr_eq
  have h_rhs_top : Tendsto (fun t ↦ t * r t / (1 - θ)) atTop atTop := by
    have h_top := (tendsto_rpow_mul_atTop_of_aemeasurable hL₁_sv hL₁_ae hθ1).atTop_div_const hθ1
    refine h_top.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only [L₁]
    have h_rpow : t ^ (1 - θ) = t ^ (-θ) * t := by
      rw [← Real.rpow_add_one ht.ne' (-θ), neg_add_eq_sub]
    rw [ite_eq_left ht, hr_eq t ht, ← mul_assoc (t ^ θ), ← Real.rpow_add ht, add_neg_cancel,
      Real.rpow_zero, one_mul, h_rpow]
    ring
  have h_eq := isEquivalent_integral_of_lt_one hθ hL hloc hr_eq
  have h_half : ∀ᶠ t in atTop, (1 / 2 : ℝ) * (t * r t / (1 - θ)) ≤ ∫ u in (0 : ℝ)..t, r u := by
    have h_pos_rhs : ∀ᶠ t in atTop, 0 < t * r t / (1 - θ) :=
      h_rhs_top.eventually (eventually_gt_atTop 0)
    have h_ratio := (isEquivalent_iff_tendsto_one (h_pos_rhs.mono fun _ ht ↦ ht.ne')).mp h_eq
    filter_upwards [h_pos_rhs, h_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with t ht_pos h_gt
    exact (le_div_iff₀ ht_pos).mp h_gt.le
  exact tendsto_atTop_mono' atTop h_half (h_rhs_top.const_mul_atTop (by norm_num))

end Asymptotics
