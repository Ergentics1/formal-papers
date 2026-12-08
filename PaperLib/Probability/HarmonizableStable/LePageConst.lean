module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# LePage Series Constants, Log-Pareto Sampling, Complex Gaussians, and Growth Bounds

Layer 3 foundations for harmonizable $\alpha$-stable LePage series representations:
1. LePage constant $a_\alpha$ (`ProbabilityTheory.lepageConst`) and oscillatory integral.
2. Symmetric log-Pareto density (`ProbabilityTheory.logParetoPDF`) and measure.
3. Normalized isotropic complex Gaussian measure (`ProbabilityTheory.complexGaussianMeasure`).
4. Almost-sure growth envelopes and centered independent Bernoulli moment bounds.

## Main declarations

- `ProbabilityTheory.lepageIntegralDenom`, `ProbabilityTheory.integrableOn_one_sub_cos_rpow_neg`,
  `ProbabilityTheory.lepageIntegralDenom_pos`,
  `ProbabilityTheory.tendsto_intervalIntegral_rpow_neg_mul_sin`, `ProbabilityTheory.lepageConst`,
  `ProbabilityTheory.lepageConst_pos`, `ProbabilityTheory.lepageConst_rpow_mul_denom`
- `ProbabilityTheory.logParetoPDF`, `ProbabilityTheory.logParetoMeasure` and density/measure API
- `ProbabilityTheory.complexGaussianMeasure`, `ProbabilityTheory.isotropicGaussianScale`,
  `ProbabilityTheory.integral_abs_re_rpow_complexGaussian`
- `ProbabilityTheory.exists_ae_abs_le_sqrt_log_of_gaussian`,
  `ProbabilityTheory.exists_ae_le_log_of_exp`,
  `ProbabilityTheory.exists_ae_bounds_exp_partial_sum`,
  `ProbabilityTheory.bernoulli_centered_even_moment_le`

## Source correspondence

- LePage constant and isotropic complex Gaussian scaling (`prop:lepage`)
- Log-Pareto sampling density $\varphi_\varepsilon$ (`eq:vp`)
- Almost-sure Gaussian, exponential, and arrival-time envelopes (`rem:gau`, `rem:ga`, `rem:epo`)
- Centered Bernoulli even-moment bound (`lem:sumBin:eq14`)
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. The LePage normalization constant -/

section LePageConst

/-- Denominator $\alpha \int_0^\infty (1 - \cos x) x^{-(\alpha + 1)}\,dx$ of the LePage
normalization constant for $\alpha \in (0, 2)$. -/
def lepageIntegralDenom (α : ℝ) : ℝ :=
  α * ∫ x in Ioi (0 : ℝ), (1 - Real.cos x) * x ^ (-(α + 1))

theorem lepageIntegralDenom_def (α : ℝ) :
    lepageIntegralDenom α = α * ∫ x in Ioi (0 : ℝ), (1 - Real.cos x) * x ^ (-(α + 1)) := by rfl

private lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)

private lemma one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hc := Real.cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at hc
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (x / 2)), Real.abs_sin_le_abs (x := x / 2)])
      Real.abs_sin_le_abs
  linarith

private lemma integrableOn_rpow_Ioc_dom {p R : ℝ} (hp : -1 < p) (hR : 0 ≤ R) :
    IntegrableOn (fun x : ℝ ↦ x ^ p) (Ioc 0 R) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
    (intervalIntegral.intervalIntegrable_rpow' hp)

private lemma aestronglyMeasurable_mul_rpow_on {s : Set ℝ} (hs : MeasurableSet s)
    (hs0 : ∀ x ∈ s, x ≠ 0) {g : ℝ → ℝ} (hg : Continuous g) (p : ℝ) :
    AEStronglyMeasurable (fun x : ℝ ↦ g x * x ^ p) (volume.restrict s) :=
  (hg.continuousOn.mul (ContinuousOn.rpow_const (fun _ _ ↦ continuousWithinAt_id)
    fun x hx ↦ Or.inl (hs0 x hx))).aestronglyMeasurable hs

private lemma integrableOn_one_sub_cos_rpow_Ioc {α R : ℝ} (hα : α ∈ Ioo 0 2) (hR : 0 ≤ R) :
    IntegrableOn (fun x : ℝ ↦ (1 - Real.cos x) * x ^ (-(α + 1))) (Ioc 0 R) := by
  refine ((integrableOn_rpow_Ioc_dom (by linarith [hα.2] : -1 < 1 - α) hR).const_mul (1 / 2)).mono'
    (aestronglyMeasurable_mul_rpow_on measurableSet_Ioc (fun _ hx ↦ hx.1.ne')
      (continuous_const.sub Real.continuous_cos) _)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx ↦ ?_))
  rw [Real.norm_of_nonneg (mul_nonneg (one_sub_cos_nonneg x) (Real.rpow_nonneg hx.1.le _))]
  calc (1 - Real.cos x) * x ^ (-(α + 1)) ≤ (x ^ 2 / 2) * x ^ (-(α + 1)) :=
        mul_le_mul_of_nonneg_right (one_sub_cos_le_sq_div_two x) (Real.rpow_nonneg hx.1.le _)
    _ = (1 / 2) * (x ^ (2 : ℝ) * x ^ (-(α + 1))) := by rw [Real.rpow_two]; ring
    _ = (1 / 2) * x ^ (1 - α) := by rw [← Real.rpow_add hx.1]; congr 2; ring

/-- For $\alpha \in (0, 2)$, $(1 - \cos x) x^{-(\alpha + 1)}$ is integrable on $(0, \infty)$. -/
theorem integrableOn_one_sub_cos_rpow_neg {α : ℝ} (hα : α ∈ Ioo 0 2) :
    IntegrableOn (fun x : ℝ ↦ (1 - Real.cos x) * x ^ (-(α + 1))) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine (integrableOn_one_sub_cos_rpow_Ioc hα zero_le_one).union ?_
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith [hα.1] : -(α + 1) < -1) zero_lt_one).const_mul
      2).mono'
    (aestronglyMeasurable_mul_rpow_on measurableSet_Ioi (fun _ hx ↦ (zero_lt_one.trans hx).ne')
      (continuous_const.sub Real.continuous_cos) _)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_))
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [Real.norm_of_nonneg (mul_nonneg (one_sub_cos_nonneg x) (Real.rpow_nonneg hx0.le _))]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos x]) (Real.rpow_nonneg hx0.le _)

/-- For $\alpha \in (0, 2)$, the LePage integral denominator is strictly positive. -/
theorem lepageIntegralDenom_pos {α : ℝ} (hα : α ∈ Ioo 0 2) : 0 < lepageIntegralDenom α := by
  rw [lepageIntegralDenom_def]; refine mul_pos hα.1 ?_
  have hint := integrableOn_one_sub_cos_rpow_neg hα
  have hsub : Icc (Real.pi / 2) Real.pi ⊆ Ioi (0 : ℝ) :=
    fun _ hx ↦ lt_of_lt_of_le (by positivity) hx.1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x ↦ (1 - Real.cos x) * x ^ (-(α + 1)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : 0 < x) ↦
      mul_nonneg (one_sub_cos_nonneg x) (Real.rpow_nonneg hx.le _))
  have hconst_le : ∫ _ in Icc (Real.pi / 2) Real.pi, Real.pi ^ (-(α + 1)) ≤
      ∫ x in Icc (Real.pi / 2) Real.pi, (1 - Real.cos x) * x ^ (-(α + 1)) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Icc fun x hx ↦ ?_
    have hcos := Real.cos_nonpos_of_pi_div_two_le_of_le hx.1
      (hx.2.trans (by linarith [Real.pi_pos]))
    have hpow := Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by positivity) hx.1) hx.2
      (by linarith [hα.1] : -(α + 1) ≤ 0)
    simpa [one_mul] using mul_le_mul (by linarith : 1 ≤ 1 - Real.cos x) hpow
      (Real.rpow_nonneg Real.pi_pos.le _) (by linarith)
  have hpos : 0 < ∫ _ in Icc (Real.pi / 2) Real.pi, Real.pi ^ (-(α + 1)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    exact mul_pos (by linarith [Real.pi_pos]) (Real.rpow_pos_of_pos Real.pi_pos _)
  exact hpos.trans_le (hconst_le.trans (setIntegral_mono_set hint hnn hsub.eventuallySubset))

private lemma integrableOn_rpow_neg_mul_sin_Ioc {α R : ℝ} (hα : α ∈ Ioo 0 2) (hR : 0 ≤ R) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-α) * Real.sin x) (Ioc 0 R) := by
  have hm := aestronglyMeasurable_mul_rpow_on (s := Ioc 0 R) measurableSet_Ioc
    (fun _ hx ↦ hx.1.ne') Real.continuous_sin (-α)
  refine (integrableOn_rpow_Ioc_dom (by linarith [hα.2] : -1 < 1 - α) hR).mono'
    (by simpa [mul_comm] using hm)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
  calc x ^ (-α) * |Real.sin x| ≤ x ^ (-α) * |x| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.rpow_nonneg hx.1.le _)
    _ = x ^ (1 - α) := by
        rw [abs_of_pos hx.1, ← Real.rpow_add_one hx.1.ne']; congr 1; ring

private lemma tendsto_intervalIntegral_left_zero {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : IntegrableOn f (Ioc 0 R)) :
    Tendsto (fun ε : ℝ ↦ ∫ x in ε..R, f x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..R, f x)) := by
  have hu : IntegrableOn f (uIcc 0 R) := by
    rwa [uIcc_of_le hR.le, integrableOn_Icc_iff_integrableOn_Ioc]
  exact (((intervalIntegral.continuousOn_primitive_interval_left hu) 0 left_mem_uIcc).mono
    fun _ hx ↦ by rw [uIcc_of_le hR.le]; exact ⟨hx.1.le, hx.2.le⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hR))

private lemma intervalIntegral_rpow_neg_mul_sin_eq {α R : ℝ} (hα : α ∈ Ioo 0 2) (hR : 0 < R) :
    ∫ x in (0 : ℝ)..R, x ^ (-α) * Real.sin x =
      R ^ (-α) * (1 - Real.cos R) + α * ∫ x in (0 : ℝ)..R, (1 - Real.cos x) * x ^ (-(α + 1)) := by
  have hIBP : ∀ ε ∈ Ioo (0 : ℝ) R, ∫ x in ε..R, x ^ (-α) * Real.sin x = R ^ (-α) * (1 - Real.cos R)
      - ε ^ (-α) * (1 - Real.cos ε) + α * ∫ x in ε..R, (1 - Real.cos x) * x ^ (-(α + 1)) := by
    intro ε hε
    have hu : ∀ x ∈ uIcc ε R, HasDerivAt (fun t : ℝ ↦ t ^ (-α)) (-α * x ^ (-(α + 1))) x :=
      fun x hx ↦ by
        rw [uIcc_of_le hε.2.le] at hx
        convert Real.hasDerivAt_rpow_const (p := -α)
          (Or.inl (lt_of_lt_of_le hε.1 hx.1).ne') using 1; ring_nf
    have hu' : IntervalIntegrable (fun x : ℝ ↦ -α * x ^ (-(α + 1))) volume ε R := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hε.2.le]
      exact continuousOn_const.mul (ContinuousOn.rpow_const (fun _ _ ↦ continuousWithinAt_id)
        fun _ hx ↦ Or.inl (lt_of_lt_of_le hε.1 hx.1).ne')
    have hmain := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
      (fun x _ ↦ by simpa using (Real.hasDerivAt_cos x).const_sub (1 : ℝ)) hu'
      (Real.continuous_sin.intervalIntegrable ε R)
    have hrew : ∫ x in ε..R, (-α * x ^ (-(α + 1))) * (1 - Real.cos x) =
        -(α * ∫ x in ε..R, (1 - Real.cos x) * x ^ (-(α + 1))) := by
      rw [show (fun x : ℝ ↦ (-α * x ^ (-(α + 1))) * (1 - Real.cos x)) =
          fun x : ℝ ↦ (-α) * ((1 - Real.cos x) * x ^ (-(α + 1))) by ext x; ring,
        intervalIntegral.integral_const_mul, neg_mul]
    rw [hmain, hrew]; ring
  have hbdry : Tendsto (fun ε : ℝ ↦ ε ^ (-α) * (1 - Real.cos ε)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
        mul_nonneg (Real.rpow_nonneg hε.le _) (one_sub_cos_nonneg ε))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
        calc ε ^ (-α) * (1 - Real.cos ε) ≤ ε ^ (-α) * (ε ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (one_sub_cos_le_sq_div_two ε) (Real.rpow_nonneg hε.le _)
          _ = (2⁻¹ : ℝ) * (ε ^ (-α) * ε ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
          _ = (2⁻¹ : ℝ) * ε ^ (2 - α) := by rw [← Real.rpow_add hε]; congr 2; ring)
      (by simpa [Real.zero_rpow (by linarith [hα.2] : 2 - α ≠ 0)] using
        (((tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul ((Real.continuous_rpow_const
          (by linarith [hα.2] : 0 ≤ 2 - α)).continuousAt (x := 0)).tendsto).mono_left
          nhdsWithin_le_nhds))
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_intervalIntegral_left_zero hR (integrableOn_rpow_neg_mul_sin_Ioc hα hR.le)) ?_
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hR) hIBP)
  simpa using (tendsto_const_nhds.sub hbdry).add (tendsto_const_nhds.mul
    (tendsto_intervalIntegral_left_zero hR (integrableOn_one_sub_cos_rpow_Ioc hα hR.le)))

/-- Integration-by-parts identification of the LePage denominator as the improper oscillatory
integral $\lim_{R \to \infty} \int_0^R x^{-\alpha} \sin x\,dx$ for $\alpha \in (0, 2)$. -/
theorem tendsto_intervalIntegral_rpow_neg_mul_sin {α : ℝ} (hα : α ∈ Ioo 0 2) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, x ^ (-α) * Real.sin x)
      atTop (𝓝 (lepageIntegralDenom α)) := by
  have hbdry : Tendsto (fun R : ℝ ↦ R ^ (-α) * (1 - Real.cos R)) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦
        mul_nonneg (Real.rpow_nonneg hR.le _) (one_sub_cos_nonneg R))
      ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ (mul_le_mul_of_nonneg_left
        (by linarith [Real.neg_one_le_cos R] : 1 - Real.cos R ≤ 2)
        (Real.rpow_nonneg hR.le _)).trans_eq (mul_comm _ _))
      (by simpa using (tendsto_rpow_neg_atTop hα.1).const_mul (2 : ℝ))
  have hRHS : Tendsto (fun R : ℝ ↦ R ^ (-α) * (1 - Real.cos R) +
      α * ∫ x in (0 : ℝ)..R, (1 - Real.cos x) * x ^ (-(α + 1)))
      atTop (𝓝 (lepageIntegralDenom α)) := by
    rw [lepageIntegralDenom_def]
    simpa using hbdry.add ((intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_one_sub_cos_rpow_neg hα) tendsto_id).const_mul α)
  exact hRHS.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦
    (intervalIntegral_rpow_neg_mul_sin_eq hα hR).symm)

/-- The LePage normalization constant
$a_\alpha = \left(\alpha \int_0^\infty (1 - \cos x) x^{-(\alpha + 1)}\,dx\right)^{-1 / \alpha}$. -/
def lepageConst (α : ℝ) : ℝ := (lepageIntegralDenom α) ^ (-1 / α)

theorem lepageConst_def (α : ℝ) : lepageConst α = (lepageIntegralDenom α) ^ (-1 / α) := by rfl

/-- For $\alpha \in (0, 2)$, the LePage constant $a_\alpha$ is strictly positive. -/
theorem lepageConst_pos {α : ℝ} (hα : α ∈ Ioo 0 2) : 0 < lepageConst α :=
  Real.rpow_pos_of_pos (lepageIntegralDenom_pos hα) _

/-- Defining normalization identity $a_\alpha^\alpha \cdot \mathrm{lepageIntegralDenom}(\alpha) = 1$
for $\alpha \in (0, 2)$. -/
theorem lepageConst_rpow_mul_denom {α : ℝ} (hα : α ∈ Ioo 0 2) :
    (lepageConst α) ^ α * lepageIntegralDenom α = 1 := by
  have hpos := lepageIntegralDenom_pos hα
  rw [lepageConst_def, ← Real.rpow_mul hpos.le,
    show (-1 / α) * α = (-1 : ℝ) by field_simp [hα.1.ne'], Real.rpow_neg_one,
    inv_mul_cancel₀ hpos.ne']

end LePageConst

/-! ### 2. Log-Pareto sampling density and measure -/

section LogPareto

/-- Symmetric log-Pareto sampling density $\varphi_\varepsilon(\xi)$. -/
def logParetoPDF (ε ξ : ℝ) : ℝ :=
  if ξ = 0 then 0 else (ε / 4) * |ξ|⁻¹ * (1 + |Real.log (|ξ|)|) ^ (-1 - ε)

theorem logParetoPDF_def (ε ξ : ℝ) :
    logParetoPDF ε ξ =
      if ξ = 0 then 0 else (ε / 4) * |ξ|⁻¹ * (1 + |Real.log (|ξ|)|) ^ (-1 - ε) := by rfl

@[simp, grind =]
theorem logParetoPDF_zero (ε : ℝ) : logParetoPDF ε 0 = 0 := by
  rw [logParetoPDF_def, ite_eq_left rfl]

theorem logParetoPDF_of_ne_zero {ε ξ : ℝ} (hξ : ξ ≠ 0) :
    logParetoPDF ε ξ = (ε / 4) * |ξ|⁻¹ * (1 + |Real.log (|ξ|)|) ^ (-1 - ε) := by
  rw [logParetoPDF_def, ite_eq_right hξ]

/-- For $\varepsilon \ge 0$, `ProbabilityTheory.logParetoPDF` is everywhere nonnegative. -/
theorem logParetoPDF_nonneg {ε : ℝ} (hε : 0 ≤ ε) (ξ : ℝ) : 0 ≤ logParetoPDF ε ξ := by
  rw [logParetoPDF_def]; split_ifs <;> positivity

/-- For $\varepsilon > 0$ and $\xi \ne 0$, `ProbabilityTheory.logParetoPDF` is strictly positive. -/
theorem logParetoPDF_pos {ε ξ : ℝ} (hε : 0 < ε) (hξ : ξ ≠ 0) : 0 < logParetoPDF ε ξ := by
  rw [logParetoPDF_of_ne_zero hξ]
  have h1 : 0 < |ξ| := abs_pos.mpr hξ; have h2 : 0 < 1 + |Real.log (|ξ|)| := by positivity
  positivity

@[simp, grind =]
theorem logParetoPDF_even (ε ξ : ℝ) : logParetoPDF ε (-ξ) = logParetoPDF ε ξ := by
  simp only [logParetoPDF_def, neg_eq_zero, abs_neg]

/-- `ProbabilityTheory.logParetoPDF ε` is Borel measurable for every $\varepsilon$. -/
@[fun_prop]
theorem measurable_logParetoPDF (ε : ℝ) : Measurable (logParetoPDF ε) := by
  rw [show logParetoPDF ε = fun ξ : ℝ ↦ if ξ ∈ ({0} : Set ℝ) then 0
      else (ε / 4) * |ξ|⁻¹ * (1 + |Real.log (|ξ|)|) ^ (-1 - ε) by ext ξ; simp [logParetoPDF_def]]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_const.mul continuous_abs.measurable.inv).mul
      ((measurable_const.add (continuous_abs.measurable.comp
        (Real.measurable_log.comp continuous_abs.measurable))).pow_const (-1 - ε)))

private lemma lintegral_even_eq_two_mul_Ioi {g : ℝ → ℝ≥0∞} (hg : ∀ x, g (-x) = g x) :
    ∫⁻ x : ℝ, g x = 2 * ∫⁻ x in Ioi (0 : ℝ), g x := by
  have hIio : ∫⁻ x in Iio (0 : ℝ), g x = ∫⁻ x in Ioi (0 : ℝ), g x := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding g (Ioi 0),
      show (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) by ext x; simp]
    exact setLIntegral_congr_fun measurableSet_Iio fun x _ ↦ (hg x).symm
  have huniv : (univ : Set ℝ) = (Iio 0 ∪ {0}) ∪ Ioi 0 := by
    ext x; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr h
  rw [← setLIntegral_univ, huniv, lintegral_union measurableSet_Ioi,
    lintegral_union (measurableSet_singleton 0),
    setLIntegral_measure_zero _ _ Real.volume_singleton, add_zero, hIio, two_mul]
  · simp [Set.disjoint_singleton_right]
  · rw [Set.disjoint_iff]; rintro x ⟨(hx | rfl), hx0⟩
    · simp only [mem_Iio, mem_Ioi] at hx hx0; linarith
    · exact lt_irrefl 0 hx0

/-- For $\varepsilon > 0$, the log-Pareto density integrates to $1$ on $\mathbb{R}$. -/
theorem lintegral_logParetoPDF_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ ξ : ℝ, ENNReal.ofReal (logParetoPDF ε ξ) = 1 := by
  rw [lintegral_even_eq_two_mul_Ioi fun ξ ↦ by rw [logParetoPDF_even]]
  have hIoi : ∫⁻ ξ in Ioi (0 : ℝ), ENNReal.ofReal (logParetoPDF ε ξ) =
      ∫⁻ u : ℝ, ENNReal.ofReal ((ε / 4) * (1 + |u|) ^ (-1 - ε)) := by
    rw [← (by rw [image_univ, Real.range_exp] : Real.exp '' (univ : Set ℝ) = Ioi 0),
      lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
      setLIntegral_univ]
    refine lintegral_congr fun u ↦ ?_
    rw [abs_of_pos (Real.exp_pos u), ← ENNReal.ofReal_mul (Real.exp_pos u).le,
      logParetoPDF_of_ne_zero (Real.exp_pos u).ne', abs_of_pos (Real.exp_pos u), Real.log_exp]
    congr 1; field_simp [(Real.exp_pos u).ne']
  have hshift : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((ε / 4) * (1 + |u|) ^ (-1 - ε)) =
      ENNReal.ofReal (1 / 4) := by
    have himg : (fun u : ℝ ↦ u + 1) '' Ioi (0 : ℝ) = Ioi 1 := by
      ext t; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨u, hu, hut⟩ ↦ by linarith, fun ht ↦ ⟨t - 1, by linarith, by ring⟩⟩
    have hsub : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((ε / 4) * (1 + |u|) ^ (-1 - ε)) =
        ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((ε / 4) * t ^ (-1 - ε)) := by
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
        (fun u _ ↦ ((hasDerivAt_id' u).add_const (1 : ℝ)).hasDerivWithinAt)
        (add_left_injective 1).injOn]
      exact setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
        simp [abs_of_pos hu, add_comm]
    rw [hsub, ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (ε / 4))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 1 < t) ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht; positivity)),
      integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -1 - ε < -1) zero_lt_one,
      Real.one_rpow]
    congr 1; rw [show (-1 - ε + 1 : ℝ) = -ε by ring]; field_simp [hε.ne']
  rw [hIoi, lintegral_even_eq_two_mul_Ioi fun u ↦ by simp, hshift, ← mul_assoc,
    show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The log-Pareto probability measure on $\mathbb{R}$ with parameter $\varepsilon > 0$. -/
def logParetoMeasure (ε : ℝ) : Measure ℝ :=
  volume.withDensity (fun ξ ↦ ENNReal.ofReal (logParetoPDF ε ξ))

theorem logParetoMeasure_def (ε : ℝ) :
    logParetoMeasure ε = volume.withDensity (fun ξ ↦ ENNReal.ofReal (logParetoPDF ε ξ)) := by rfl

/-- For $\varepsilon > 0$, `ProbabilityTheory.logParetoMeasure ε` is a probability measure. -/
theorem isProbabilityMeasure_logParetoMeasure {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (logParetoMeasure ε) :=
  ⟨by rw [logParetoMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_logParetoPDF_eq_one hε]⟩

/-- The log-Pareto measure assigns zero mass to $\{0\}$. -/
@[simp, grind =]
theorem logParetoMeasure_singleton_zero (ε : ℝ) : logParetoMeasure ε {0} = 0 :=
  (withDensity_apply _ (measurableSet_singleton 0)).trans
    (setLIntegral_measure_zero _ _ Real.volume_singleton)

/-- Bochner integration against `ProbabilityTheory.logParetoMeasure ε` for $\varepsilon \ge 0$. -/
theorem integral_logParetoMeasure_eq {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ} :
    ∫ ξ, f ξ ∂(logParetoMeasure ε) = ∫ ξ, logParetoPDF ε ξ * f ξ := by
  rw [logParetoMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_logParetoPDF ε).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (logParetoPDF_nonneg hε ξ), smul_eq_mul])

/-- Lebesgue integration against `ProbabilityTheory.logParetoMeasure ε`. -/
theorem lintegral_logParetoMeasure_eq {ε : ℝ} {f : ℝ → ℝ≥0∞} :
    ∫⁻ ξ, f ξ ∂(logParetoMeasure ε) = ∫⁻ ξ, ENNReal.ofReal (logParetoPDF ε ξ) * f ξ :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable volume
    (measurable_logParetoPDF ε).ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    f

end LogPareto

/-! ### 3. Isotropic complex Gaussian measure and normalization -/

section ComplexGaussian

/-- The isotropic complex Gaussian measure on $\mathbb{C}$ with independent
$\mathcal{N}(0, \sigma^2)$ real and imaginary parts. -/
def complexGaussianMeasure (σ : ℝ≥0) : Measure ℂ :=
  ((gaussianReal 0 (σ ^ 2)).prod (gaussianReal 0 (σ ^ 2))).map
    (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

theorem complexGaussianMeasure_def (σ : ℝ≥0) :
    complexGaussianMeasure σ = ((gaussianReal 0 (σ ^ 2)).prod (gaussianReal 0 (σ ^ 2))).map
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by rfl

private lemma measurable_prodToComplex :
    Measurable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop

/-- `ProbabilityTheory.complexGaussianMeasure σ` is a probability measure on $\mathbb{C}$. -/
instance isProbabilityMeasure_complexGaussianMeasure (σ : ℝ≥0) :
    IsProbabilityMeasure (complexGaussianMeasure σ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_prodToComplex.aemeasurable).mpr inferInstance

private lemma hasLaw_coord_complexGaussian (σ : ℝ≥0) {f : ℂ → ℝ} (hf : Continuous f)
    (g : ℝ × ℝ → ℝ) (hcomp : f ∘ (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = g)
    (hmap : ((gaussianReal 0 (σ ^ 2)).prod (gaussianReal 0 (σ ^ 2))).map g =
      gaussianReal 0 (σ ^ 2)) : HasLaw f (gaussianReal 0 (σ ^ 2)) (complexGaussianMeasure σ) :=
  ⟨hf.measurable.aemeasurable, by
    rw [complexGaussianMeasure_def, Measure.map_map hf.measurable measurable_prodToComplex, hcomp,
      hmap]⟩

/-- The real part of an isotropic complex Gaussian has law $\mathcal{N}(0, \sigma^2)$. -/
theorem hasLaw_re_complexGaussianMeasure (σ : ℝ≥0) :
    HasLaw Complex.re (gaussianReal 0 (σ ^ 2)) (complexGaussianMeasure σ) :=
  hasLaw_coord_complexGaussian σ Complex.continuous_re Prod.fst (by ext; simp)
    (by rw [Measure.map_fst_prod, measure_univ, one_smul])

/-- The imaginary part of an isotropic complex Gaussian has law $\mathcal{N}(0, \sigma^2)$. -/
theorem hasLaw_im_complexGaussianMeasure (σ : ℝ≥0) :
    HasLaw Complex.im (gaussianReal 0 (σ ^ 2)) (complexGaussianMeasure σ) :=
  hasLaw_coord_complexGaussian σ Complex.continuous_im Prod.snd (by ext; simp)
    (by rw [Measure.map_snd_prod, measure_univ, one_smul])

/-- The real and imaginary parts of an isotropic complex Gaussian are independent. -/
theorem indepFun_re_im_complexGaussianMeasure (σ : ℝ≥0) :
    IndepFun Complex.re Complex.im (complexGaussianMeasure σ) := by
  rw [indepFun_iff_hasLaw_prodMk_prod (hasLaw_re_complexGaussianMeasure σ)
    (hasLaw_im_complexGaussianMeasure σ)]
  refine ⟨by fun_prop, ?_⟩
  rw [complexGaussianMeasure_def,
    Measure.map_map (Complex.continuous_re.measurable.prodMk Complex.continuous_im.measurable)
      measurable_prodToComplex,
    show (fun g : ℂ ↦ (g.re, g.im)) ∘
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = id by ext p <;> simp, Measure.map_id]

/-- For every $z \in \mathbb{C}$, the projection $g \mapsto \mathrm{Re}(z g)$ under
`ProbabilityTheory.complexGaussianMeasure σ` has law $\mathcal{N}(0, |z|^2 \sigma^2)$. -/
theorem hasLaw_mul_re_complexGaussianMeasure (σ : ℝ≥0) (z : ℂ) :
    HasLaw (fun g : ℂ ↦ (z * g).re) (gaussianReal 0 (‖z‖₊ ^ 2 * σ ^ 2))
      (complexGaussianMeasure σ) := by
  have hsum := gaussianReal_add_gaussianReal_of_indepFun
    ((indepFun_re_im_complexGaussianMeasure σ).comp (measurable_const_mul z.re)
      (measurable_const_mul (-z.im)))
    (gaussianReal_const_mul (hasLaw_re_complexGaussianMeasure σ) z.re)
    (gaussianReal_const_mul (hasLaw_im_complexGaussianMeasure σ) (-z.im))
  have hfn : (fun x ↦ z.re * x) ∘ Complex.re + (fun x ↦ -z.im * x) ∘ Complex.im =
      fun g : ℂ ↦ (z * g).re := by ext g; simp [Complex.mul_re]; ring
  have hvar : NNReal.mk (z.re ^ 2) (sq_nonneg _) * σ ^ 2 +
      NNReal.mk ((-z.im) ^ 2) (sq_nonneg _) * σ ^ 2 = ‖z‖₊ ^ 2 * σ ^ 2 := by
    rw [← NNReal.coe_inj]; push_cast
    rw [← add_mul, neg_sq, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hfn, mul_zero, mul_zero, add_zero, hvar] at hsum; exact ⟨by fun_prop, hsum⟩

/-- Isotropic complex Gaussian standard deviation $\sigma_\alpha$ with
$\mathbb{E}[|\mathrm{Re}(g)|^\alpha] = 1$. -/
def isotropicGaussianScale (α : ℝ) : ℝ≥0 := Real.toNNReal ((stdGaussianAbsMoment α) ^ (-1 / α))

theorem isotropicGaussianScale_def (α : ℝ) :
    isotropicGaussianScale α = Real.toNNReal ((stdGaussianAbsMoment α) ^ (-1 / α)) := by rfl

/-- For every $\alpha > 0$, `ProbabilityTheory.isotropicGaussianScale α` is strictly positive. -/
theorem isotropicGaussianScale_pos {α : ℝ} (hα : 0 < α) : 0 < (isotropicGaussianScale α : ℝ) := by
  have hpos := Real.rpow_pos_of_pos (stdGaussianAbsMoment_pos (by linarith)) (-1 / α)
  rw [isotropicGaussianScale_def, Real.coe_toNNReal _ hpos.le]; exact hpos

/-- For every $\alpha > 0$ and $z \in \mathbb{C}$, the normalized isotropic complex Gaussian
satisfies $\mathbb{E}[|\mathrm{Re}(z g)|^\alpha] = |z|^\alpha$. -/
theorem integral_abs_mul_re_rpow_complexGaussian {α : ℝ} (hα : 0 < α) (z : ℂ) :
    ∫ g : ℂ, |(z * g).re| ^ α ∂(complexGaussianMeasure (isotropicGaussianScale α)) = ‖z‖ ^ α := by
  set σ : ℝ≥0 := isotropicGaussianScale α
  have h1 : ∫ g : ℂ, |(z * g).re| ^ α ∂(complexGaussianMeasure σ) =
      ∫ x : ℝ, |x| ^ α ∂(gaussianReal 0 (‖z‖₊ ^ 2 * σ ^ 2)) := by
    simpa [Function.comp_def] using (hasLaw_mul_re_complexGaussianMeasure σ z).integral_comp
      (f := fun x : ℝ ↦ |x| ^ α)
      (continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).aestronglyMeasurable
  have hmap : gaussianReal 0 (‖z‖₊ ^ 2 * σ ^ 2) =
      (gaussianReal 0 1).map ((‖z‖ * (σ : ℝ)) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; ext; simp [mul_pow]
  rw [h1, hmap, integral_map (by fun_prop)
    (continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).aestronglyMeasurable]
  simp_rw [fun x : ℝ ↦ show |‖z‖ * (σ : ℝ) * x| ^ α = (‖z‖ ^ α * (σ : ℝ) ^ α) * |x| ^ α by
    rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg z), abs_of_nonneg σ.coe_nonneg,
      Real.mul_rpow (mul_nonneg (norm_nonneg z) σ.coe_nonneg) (abs_nonneg x),
      Real.mul_rpow (norm_nonneg z) σ.coe_nonneg]]
  rw [integral_const_mul, ← stdGaussianAbsMoment_def]
  have hmom := stdGaussianAbsMoment_pos (by linarith : -1 < α)
  have hnorm : (σ : ℝ) ^ α * stdGaussianAbsMoment α = 1 := by
    rw [show (σ : ℝ) = (stdGaussianAbsMoment α) ^ (-1 / α) by
      dsimp only [σ]
      rw [isotropicGaussianScale_def, Real.coe_toNNReal _ (Real.rpow_nonneg hmom.le _)],
      ← Real.rpow_mul hmom.le, show (-1 / α) * α = (-1 : ℝ) by field_simp [hα.ne'],
      Real.rpow_neg_one, inv_mul_cancel₀ hmom.ne']
  rw [mul_assoc, hnorm, mul_one]

/-- For every $\alpha > 0$, the normalized isotropic complex Gaussian satisfies
$\mathbb{E}[|\mathrm{Re}(g)|^\alpha] = 1$. -/
theorem integral_abs_re_rpow_complexGaussian {α : ℝ} (hα : 0 < α) :
    ∫ g : ℂ, |g.re| ^ α ∂(complexGaussianMeasure (isotropicGaussianScale α)) = 1 := by
  simpa using integral_abs_mul_re_rpow_complexGaussian hα 1

end ComplexGaussian

/-! ### 4. Almost-sure growth envelopes and centered Bernoulli moment bounds -/

section GrowthAndMoments

private lemma tsum_ofReal_div_add_two_sq_ne_top {c : ℝ} (hc : 0 ≤ c) :
    (∑' n : ℕ, ENNReal.ofReal (c / ((n + 2 : ℕ) : ℝ) ^ 2)) ≠ ⊤ := by
  have hsumm : Summable (fun n : ℕ ↦ c / ((n + 2 : ℕ) : ℝ) ^ 2) :=
    (((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      (add_left_injective 2)).mul_left c).congr fun n ↦ by simp [div_eq_mul_inv]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]; exact ENNReal.ofReal_ne_top

private lemma exists_measurable_ae_le_mul_of_eventually {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ} {a : ℕ → ℝ} (hmeas : ∀ n, AEMeasurable (f n) P)
    (ha : ∀ m, 1 ≤ m → 0 < a m)
    (hevent : ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ᶠ n in atTop, f n ω ≤ K * a (n + 1)) :
    ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 < C ω) ∧
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → f (m - 1) ω ≤ C ω * a m := by
  let f' : ℕ → Ω → ℝ := fun n ↦ (hmeas n).mk (f n)
  let S : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (f' n ω / a (n + 1))
  let C : Ω → ℝ := fun ω ↦ 1 + (S ω).toReal
  refine ⟨C, measurable_const.add (Measurable.iSup fun n ↦
    (((hmeas n).measurable_mk).div_const (a (n + 1))).ennreal_ofReal).ennreal_toReal,
    fun ω ↦ by linarith [ENNReal.toReal_nonneg (a := S ω)], ?_⟩
  filter_upwards [hevent, ae_all_iff.mpr fun n ↦ (hmeas n).ae_eq_mk] with ω ⟨K, hK⟩ hEq
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hK
  set B : ℝ := max (max K 0) (∑ k ∈ Finset.range N, |f' k ω / a (k + 1)|)
  have hS_ne_top : S ω ≠ ⊤ := ne_top_of_le_ne_top (b := ENNReal.ofReal B) ENNReal.ofReal_ne_top
    (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal <| if hn : n < N then
      (le_abs_self _).trans ((Finset.single_le_sum (f := fun k ↦ |f' k ω / a (k + 1)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn)).trans (le_max_right _ _))
    else ((div_le_iff₀ (ha _ (Nat.succ_pos n))).mpr
      (by simpa [f', ← hEq n] using hN n (not_lt.mp hn) : f' n ω ≤ K * a (n + 1))).trans
      ((le_max_left K 0).trans (le_max_left _ _)))
  intro m hm; rw [hEq (m - 1), ← Nat.sub_add_cancel hm]
  have hle_real : f' (m - 1) ω / a (m - 1 + 1) ≤ (S ω).toReal := by
    by_cases hneg : f' (m - 1) ω / a (m - 1 + 1) ≤ 0
    · exact hneg.trans ENNReal.toReal_nonneg
    · push Not at hneg; rw [← ENNReal.toReal_ofReal hneg.le]
      exact ENNReal.toReal_mono hS_ne_top (le_iSup (fun n ↦ ENNReal.ofReal (f' n ω / a (n + 1))) _)
  exact (div_le_iff₀ (ha _ (Nat.succ_pos _))).mp (by dsimp [C]; linarith)

private lemma gaussian_upper_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hv : (0 : ℝ) < v)
    (hX : HasLaw X (gaussianReal 0 v) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ X ω} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  set lam : ℝ := t / (v : ℝ)
  have h1 := measure_ge_le_exp_mul_mgf t (div_nonneg ht hv.le)
    (hX.integrable_fun_comp (integrable_exp_mul_gaussianReal lam))
  rw [mgf_gaussianReal hX lam, zero_mul, zero_add, ← Real.exp_add] at h1
  convert h1 using 2; dsimp only [lam]; field_simp [hv.ne']; ring

/-- Almost-sure logarithmic growth bound for a sequence of centered real Gaussian variables with
common variance $v$. -/
theorem exists_ae_abs_le_sqrt_log_of_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : ℕ → Ω → ℝ} {v : ℝ≥0}
    (hg : ∀ n, HasLaw (g n) (gaussianReal 0 v) P) :
    ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 < C ω) ∧
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → |g (m - 1) ω| ≤ C ω * Real.sqrt (Real.log (1 + (m : ℝ))) := by
  have ha_pos : ∀ m : ℕ, 1 ≤ m → 0 < Real.sqrt (Real.log (1 + (m : ℝ))) := fun m hm ↦
    Real.sqrt_pos.mpr (Real.log_pos (by have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith))
  refine exists_measurable_ae_le_mul_of_eventually
    (fun n ↦ continuous_abs.measurable.comp_aemeasurable (hg n).aemeasurable) ha_pos ?_
  by_cases hv : v = 0
  · have hzero : ∀ᵐ ω ∂P, ∀ n, g n ω = 0 := ae_all_iff.mpr fun n ↦ by
      have hlaw := hg n; rw [hv, gaussianReal_zero_var] at hlaw; exact hlaw.ae_eq_of_dirac
    filter_upwards [hzero] with ω hω
    exact ⟨1, Eventually.of_forall fun n ↦ by
      dsimp only [Function.comp_apply]; rw [hω n, abs_zero, one_mul]
      exact (ha_pos _ (Nat.succ_pos n)).le⟩
  · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    let K : ℝ := Real.sqrt (4 * (v : ℝ))
    let s : ℕ → Set Ω := fun n ↦
      {ω | K * Real.sqrt (Real.log (1 + ((n + 1 : ℕ) : ℝ))) ≤ |g n ω|}
    have htail : ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
        P {ω | t ≤ |g n ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (v : ℝ)))) := by
      intro n t ht
      have hneg_t := gaussian_upper_tail_le hv_pos (by simpa using gaussianReal_neg (hg n)) ht
      simp only [Pi.neg_apply] at hneg_t
      have hsub : {ω | t ≤ |g n ω|} ⊆ {ω | t ≤ g n ω} ∪ {ω | t ≤ -g n ω} := fun ω hω ↦
        (le_or_gt 0 (g n ω)).elim (fun h0 ↦ Or.inl (by simpa [abs_of_nonneg h0] using hω))
          fun h0 ↦ Or.inr (by simpa [abs_of_neg h0] using hω)
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal
        (((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
          (by linarith [gaussian_upper_tail_le hv_pos (hg n) ht, hneg_t]))
    have hbound_s : ∀ n : ℕ, P (s n) ≤ ENNReal.ofReal (2 / ((n + 2 : ℕ) : ℝ) ^ 2) := fun n ↦ by
      have hlog_pos := Real.log_pos (by push_cast; linarith : 1 < 1 + ((n + 1 : ℕ) : ℝ))
      refine (htail n _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      have hsq : (K * Real.sqrt (Real.log (1 + ((n + 1 : ℕ) : ℝ)))) ^ 2 =
          4 * (v : ℝ) * Real.log (1 + ((n + 1 : ℕ) : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlog_pos.le]
      rw [hsq, show -(4 * (v : ℝ) * Real.log (1 + ((n + 1 : ℕ) : ℝ))) / (2 * (v : ℝ)) =
          Real.log ((((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) by
        rw [show (1 : ℝ) + ((n + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
          Real.log_inv, Real.log_pow]; push_cast; field_simp [hv_pos.ne']; ring,
        Real.exp_log (inv_pos.mpr (sq_pos_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)))),
        div_eq_mul_inv]
    have hsum : (∑' n : ℕ, P (s n)) ≠ ⊤ :=
      ne_top_of_le_ne_top (tsum_ofReal_div_add_two_sq_ne_top zero_le_two) (tsum_le_tsum hbound_s)
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    exact ⟨K, hω.mono fun n hn ↦ le_of_not_ge hn⟩

/-- Almost-sure logarithmic growth bound for a sequence of $\mathrm{Exp}(r)$ random variables. -/
theorem exists_ae_le_log_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hE : ∀ n, HasLaw (E n) (expMeasure r) P) :
    ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 < C ω) ∧
      ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → E (n - 1) ω ≤ C ω * Real.log (1 + (n : ℝ)) := by
  have ha_pos : ∀ m : ℕ, 1 ≤ m → 0 < Real.log (1 + (m : ℝ)) := fun m hm ↦
    Real.log_pos (by have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith)
  refine exists_measurable_ae_le_mul_of_eventually (fun n ↦ (hE n).aemeasurable) ha_pos ?_
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let K : ℝ := 2 / r
  let s : ℕ → Set Ω := fun n ↦ {ω | K * Real.log (1 + ((n + 1 : ℕ) : ℝ)) < E n ω}
  have htail : ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      P {ω | t < E n ω} = ENNReal.ofReal (Real.exp (-(r * t))) := fun n t ht ↦ by
    rw [(hE n).measure_eq measurableSet_Ioi]
    have hIic : expMeasure r (Iic t) = ENNReal.ofReal (1 - Real.exp (-(r * t))) := by
      rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
      change ∫⁻ y in Iic t, exponentialPDF r y = _
      rw [lintegral_exponentialPDF_eq_antiDeriv hr t, ite_eq_left ht]
    change expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-(r * t)))
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, hIic,
      ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
    congr 1; ring
  have hbound_s : ∀ n : ℕ, P (s n) = ENNReal.ofReal (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := fun n ↦ by
    rw [show s n = {ω | K * Real.log (1 + ((n + 1 : ℕ) : ℝ)) < E n ω} from rfl,
      htail n _ (mul_nonneg (div_nonneg zero_le_two hr.le) (ha_pos _ (Nat.succ_pos n)).le)]
    congr 1
    rw [show (1 : ℝ) + ((n + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
      show -(r * (K * Real.log ((n + 2 : ℕ) : ℝ))) = Real.log ((((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) by
        dsimp only [K]; rw [Real.log_inv, Real.log_pow]; push_cast; field_simp [hr.ne'],
      Real.exp_log (inv_pos.mpr (sq_pos_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)))),
      one_div]
  have hsum : (∑' n : ℕ, P (s n)) ≠ ⊤ := by
    simp_rw [hbound_s]; exact tsum_ofReal_div_add_two_sq_ne_top zero_le_one
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  exact ⟨K, hω.mono fun n hn ↦ not_lt.mp hn⟩

private lemma integral_id_expMeasure_one : ∫ x : ℝ, x ∂(expMeasure 1) = 1 := by
  have hm : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [expMeasure, gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [fun x : ℝ ↦ show (gammaPDF 1 1 x).toReal • x =
      (Ici (0 : ℝ)).indicator (fun t : ℝ ↦ t ^ (2 - 1 : ℝ) * Real.exp (-((1 : ℝ) * t))) x by
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg zero_lt_one zero_lt_one x),
      smul_eq_mul, gammaPDFReal]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx)]
      simp [show (2 : ℝ) - 1 = 1 by norm_num, mul_comm]
    · rw [ite_eq_right hx, Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx), zero_mul]]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) zero_lt_one]; norm_num

private lemma integrable_id_expMeasure_one : Integrable (id : ℝ → ℝ) (expMeasure 1) :=
  by_contra fun h ↦ one_ne_zero (by rw [← integral_id_expMeasure_one]; exact integral_undef h)

/-- Two-sided linear almost-sure bounds for partial sums of an i.i.d. $\mathrm{Exp}(1)$ sequence. -/
theorem exists_ae_bounds_exp_partial_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Ω → ℝ} (hind : iIndepFun E P)
    (hE : ∀ n, HasLaw (E n) (expMeasure 1) P) :
    ∃ C₁ C₂ : Ω → ℝ, Measurable C₁ ∧ Measurable C₂ ∧ (∀ ω, 0 < C₁ ω ∧ C₁ ω < C₂ ω) ∧
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
        C₁ ω * (m : ℝ) ≤ (∑ n ∈ Finset.range m, E n ω) ∧
        (∑ n ∈ Finset.range m, E n ω) ≤ C₂ ω * (m : ℝ) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hslln : ∀ᵐ ω ∂P,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * (∑ n ∈ Finset.range m, E n ω)) atTop (𝓝 1) := by
    have hmean0 : ∫ ω, E 0 ω ∂P = 1 := by rw [(hE 0).integral_eq, integral_id_expMeasure_one]
    simpa [smul_eq_mul, hmean0] using strong_law_ae E
      ((hE 0).integrable integrable_id_expMeasure_one) (fun _ _ h ↦ hind.indepFun h)
      fun n ↦ ⟨(hE n).aemeasurable, (hE 0).aemeasurable, by rw [(hE n).map_eq, (hE 0).map_eq]⟩
  have hpos_ae : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < E n ω := ae_all_iff.mpr fun n ↦ by
    rw [ae_iff, show {ω | ¬0 < E n ω} = {ω | E n ω ≤ 0} by ext; simp,
      (hE n).measure_eq measurableSet_Iic]
    change expMeasure 1 (Iic 0) = 0
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
    change ∫⁻ y in Iic 0, exponentialPDF 1 y = 0
    rw [lintegral_exponentialPDF_eq_antiDeriv zero_lt_one 0]; simp
  let E' : ℕ → Ω → ℝ := fun n ↦ (hE n).aemeasurable.mk (E n)
  let A : ℕ → Ω → ℝ := fun k ω ↦ (((k + 1 : ℕ) : ℝ))⁻¹ * ∑ n ∈ Finset.range (k + 1), E' n ω
  have hA_meas : ∀ k, Measurable (A k) := fun k ↦
    measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ (hE n).aemeasurable.measurable_mk)
  let I : Ω → ℝ≥0∞ := fun ω ↦ ⨅ k : ℕ, ENNReal.ofReal (A k ω)
  let U : Ω → ℝ≥0∞ := fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal (A k ω)
  let C₁ : Ω → ℝ := fun ω ↦ if 0 < (I ω).toReal then min (I ω).toReal 1 else 1
  let C₂ : Ω → ℝ := fun ω ↦ 2 + (U ω).toReal
  have hI_meas : Measurable I := Measurable.iInf fun k ↦ (hA_meas k).ennreal_ofReal
  have hU_meas : Measurable U := Measurable.iSup fun k ↦ (hA_meas k).ennreal_ofReal
  refine ⟨C₁, C₂, Measurable.ite (measurableSet_lt measurable_const hI_meas.ennreal_toReal)
    (hI_meas.ennreal_toReal.min measurable_const) measurable_const,
    measurable_const.add hU_meas.ennreal_toReal, fun ω ↦ ?_, ?_⟩
  · have hU_nn : 0 ≤ (U ω).toReal := ENNReal.toReal_nonneg; dsimp only [C₁, C₂]; split_ifs with h
    · exact ⟨lt_min h zero_lt_one, (min_le_right _ _).trans_lt (by linarith)⟩
    · exact ⟨zero_lt_one, by linarith⟩
  · filter_upwards [hslln, hpos_ae,
      ae_all_iff.mpr fun n ↦ (hE n).aemeasurable.ae_eq_mk] with ω hlim hpos hEq
    have hA_eq : ∀ k : ℕ, A k ω = (((k + 1 : ℕ) : ℝ))⁻¹ * ∑ n ∈ Finset.range (k + 1), E n ω :=
      fun k ↦ by dsimp only [A]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ (hEq n).symm
    have hA_pos : ∀ k : ℕ, 0 < A k ω := fun k ↦ by
      rw [hA_eq k]; exact mul_pos (inv_pos.mpr (by positivity))
        (Finset.sum_pos (fun n _ ↦ hpos n) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (((hlim.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ (hA_eq k).symm).eventually
        (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))
    let sN : Finset ℕ := Finset.range (N + 1)
    have hsN : sN.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    have hδ_pos : 0 < min (1 / 2) (sN.inf' hsN fun k ↦ A k ω) :=
      lt_min (by norm_num) ((Finset.lt_inf'_iff hsN).mpr fun k _ ↦ hA_pos k)
    have hI_pos : 0 < (I ω).toReal := by
      have hI_lt : I ω < ⊤ :=
        (iInf_le (fun k ↦ ENNReal.ofReal (A k ω)) 0).trans_lt ENNReal.ofReal_lt_top
      rw [← ENNReal.toReal_ofReal hδ_pos.le] at hδ_pos
      refine hδ_pos.trans_le (ENNReal.toReal_mono hI_lt.ne (le_iInf fun k ↦
        ENNReal.ofReal_le_ofReal <| if hk : k < N + 1 then
          (min_le_right _ _).trans (Finset.inf'_le (fun j ↦ A j ω) (Finset.mem_range.mpr hk))
        else (min_le_left _ _).trans (hN k (by omega)).1.le))
    have hU_ne_top : U ω ≠ ⊤ := by
      set B : ℝ := max 2 (∑ k ∈ Finset.range (N + 1), A k ω)
      exact ne_top_of_le_ne_top (b := ENNReal.ofReal B) ENNReal.ofReal_ne_top (iSup_le fun k ↦
        ENNReal.ofReal_le_ofReal <| if hk : k < N + 1 then
          (Finset.single_le_sum (f := fun j ↦ A j ω) (fun j _ ↦ (hA_pos j).le)
            (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
        else (hN k (by omega)).2.le.trans (le_max_left _ _))
    intro m hm; set k : ℕ := m - 1; have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hAk : A k ω = (m : ℝ)⁻¹ * ∑ n ∈ Finset.range m, E n ω := by
      rw [hA_eq k, Nat.sub_add_cancel hm]
    have hlow_A : C₁ ω ≤ A k ω := by
      rw [← ENNReal.toReal_ofReal (hA_pos k).le]
      exact (by dsimp only [C₁]; rw [ite_eq_left hI_pos]; exact min_le_left _ _ :
        C₁ ω ≤ (I ω).toReal).trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (iInf_le (fun j ↦ ENNReal.ofReal (A j ω)) k))
    have hhigh_A : A k ω ≤ C₂ ω := by
      have h1 : A k ω ≤ (U ω).toReal := by
        rw [← ENNReal.toReal_ofReal (hA_pos k).le]
        exact ENNReal.toReal_mono hU_ne_top (le_iSup (fun j ↦ ENNReal.ofReal (A j ω)) k)
      dsimp only [C₂]; linarith
    refine ⟨?_, ?_⟩ <;> [have := mul_le_mul_of_nonneg_right hlow_A hm_pos.le;
      have := mul_le_mul_of_nonneg_right hhigh_A hm_pos.le] <;>
      rwa [hAk, mul_comm ((m : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hm_pos.ne', mul_one] at this

private lemma card_maps_card_image_le {r q m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun f : Fin r → Fin m ↦
      (Finset.univ.image f).card ≤ q).card ≤ q ^ r * m ^ q := by
  classical
  let T := Finset.univ.filter fun f : Fin r → Fin m ↦ (Finset.univ.image f).card ≤ q
  let Φ : (Fin r → Fin q) × (Fin q → Fin m) → (Fin r → Fin m) := fun p j ↦ p.2 (p.1 j)
  have hsub : T ⊆ Finset.univ.image Φ := fun f hf ↦ by
    let S := Finset.univ.image f; let e : S ≃ Fin S.card := S.equivFin
    refine Finset.mem_image.mpr ⟨(fun j ↦ ⟨(e ⟨f j, Finset.mem_image_of_mem f
      (Finset.mem_univ j)⟩).1, lt_of_lt_of_le (e _).2 (Finset.mem_filter.mp hf).2⟩,
      fun i ↦ if hi : i.1 < S.card then (e.symm ⟨i.1, hi⟩).1 else ⟨0, hm⟩), Finset.mem_univ _, ?_⟩
    ext j; simp only [Φ, dite_eq_left (e _).2, Fin.eta, Equiv.symm_apply_apply]
  calc T.card ≤ (Finset.univ.image Φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((Fin r → Fin q) × (Fin q → Fin m))).card := Finset.card_image_le
    _ = q ^ r * m ^ q := by simp [Fintype.card_prod]

private lemma centered_bernoulli_pow_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmeas : Measurable β) (h01 : ∀ᵐ ω ∂P, β ω = 0 ∨ β ω = 1) (hmean : ∫ ω, β ω ∂P = p)
    {k : ℕ} (hk : 2 ≤ k) : |∫ ω, (β ω - p) ^ k ∂P| ≤ p := by
  let X : Ω → ℝ := fun ω ↦ β ω - p
  have hX_bd : ∀ᵐ ω ∂P, |X ω| ≤ 1 := h01.mono fun ω hω ↦ by
    rcases hω with h | h <;> simp only [X, h] <;> rw [abs_le] <;> constructor <;> linarith
  have hβ_int : Integrable β P := Integrable.of_bound hmeas.aestronglyMeasurable 1
    (h01.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h])
  have hsq_eq : ∫ ω, (X ω) ^ 2 ∂P = p * (1 - p) := by
    have hEq : (fun ω ↦ (X ω) ^ 2) =ᵐ[P] fun ω ↦ (1 - 2 * p) * β ω + p ^ 2 :=
      h01.mono fun ω hω ↦ by rcases hω with h | h <;> simp [X, h]; ring
    rw [integral_congr_ae hEq, integral_add (hβ_int.const_mul _) (integrable_const _),
      integral_const_mul, hmean, integral_const, probReal_univ, one_smul]; ring
  have hpow_le : ∀ᵐ ω ∂P, ‖(X ω) ^ k‖ ≤ (X ω) ^ 2 := hX_bd.mono fun ω hω ↦ by
    rw [Real.norm_eq_abs, abs_pow, ← sq_abs]; exact pow_le_pow_of_le_one (abs_nonneg _) hω hk
  have hsq_int : Integrable (fun ω ↦ (X ω) ^ 2) P :=
    Integrable.of_bound ((hmeas.sub_const p).pow_const 2).aestronglyMeasurable 1
      (hX_bd.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) hω)
  calc |∫ ω, (X ω) ^ k ∂P| = ‖∫ ω, (X ω) ^ k ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖(X ω) ^ k‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (X ω) ^ 2 ∂P := integral_mono_ae (hsq_int.mono'
        ((hmeas.sub_const p).pow_const k).aestronglyMeasurable hpow_le).norm hsq_int hpow_le
    _ = p * (1 - p) := hsq_eq
    _ ≤ p := by nlinarith

/-- Even-moment bound for centered independent Bernoulli sums: for independent $\{0, 1\}$-valued
random variables with common mean $p \in [0, 1]$ and $q \ge 1$,
$\mathbb{E}[(\sum_{n < m} (\beta_n - p))^{2q}] \le c m^q p$ for every $m \ge 1$. -/
theorem bernoulli_centered_even_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hind : iIndepFun β P) (hmeas : ∀ n, Measurable (β n))
    (h01 : ∀ n, ∀ᵐ ω ∂P, β n ω = 0 ∨ β n ω = 1) (hmean : ∀ n, ∫ ω, β n ω ∂P = p)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      ∫ ω, (∑ n ∈ Finset.range m, (β n ω - p)) ^ (2 * q) ∂P ≤ c * (m : ℝ) ^ q * p := by
  classical
  refine ⟨(q : ℝ) ^ (2 * q), by positivity, fun m hm ↦ ?_⟩
  let X : ℕ → Ω → ℝ := fun n ω ↦ β n ω - p
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦ (hmeas n).sub_const p
  have hX_ind : iIndepFun X P := hind.comp (fun _ x ↦ x - p) (fun _ ↦ measurable_id.sub_const p)
  have hX_bd : ∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ 1 := fun n ↦ (h01 n).mono fun ω hω ↦ by
    rcases hω with h | h <;> simp only [X, h] <;> rw [abs_le] <;> constructor <;> linarith
  have hX_mean : ∀ n, ∫ ω, X n ω ∂P = 0 := fun n ↦ by
    have hβ_int : Integrable (β n) P := Integrable.of_bound (hmeas n).aestronglyMeasurable 1
      ((h01 n).mono fun ω hω ↦ by rcases hω with h | h <;> simp [h])
    dsimp only [X]; rw [integral_sub hβ_int (integrable_const p), hmean n, integral_const,
      probReal_univ, one_smul, sub_self]
  have hsum_eq : ∫ ω, (∑ n ∈ Finset.range m, X n ω) ^ (2 * q) ∂P =
      ∑ f : Fin (2 * q) → Fin m, ∫ ω, ∏ j : Fin (2 * q), X (f j).1 ω ∂P := by
    simp_rw [fun ω : Ω ↦ show (∑ n ∈ Finset.range m, X n ω) ^ (2 * q) =
        ∑ f : Fin (2 * q) → Fin m, ∏ j : Fin (2 * q), X (f j).1 ω by
      rw [← Fin.sum_univ_eq_sum_range (fun n ↦ X n ω) m,
        Fintype.sum_pow (fun k : Fin m ↦ X k.1 ω) (2 * q)]]
    refine integral_finsetSum _ fun f _ ↦ Integrable.of_bound
      (Finset.measurable_prod _ fun j _ ↦ hX_meas (f j).1).aestronglyMeasurable 1 ?_
    filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun j _ ↦ hX_bd (f j).1]
      with ω hω
    exact (Real.norm_eq_abs _).trans_le ((Finset.abs_prod _ _).trans_le
      (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hω j (Finset.mem_univ j)))
  let cnt : (Fin (2 * q) → Fin m) → Fin m → ℕ :=
    fun f k ↦ (Finset.univ.filter fun j : Fin (2 * q) ↦ f j = k).card
  let T := Finset.univ.filter fun f : Fin (2 * q) → Fin m ↦ (Finset.univ.image f).card ≤ q
  have hterm_le : ∀ f : Fin (2 * q) → Fin m,
      ∫ ω, ∏ j : Fin (2 * q), X (f j).1 ω ∂P ≤ if f ∈ T then p else 0 := fun f ↦ by
    have hprod_factor : ∫ ω, ∏ j : Fin (2 * q), X (f j).1 ω ∂P =
        ∏ k : Fin m, ∫ ω, (X k.1 ω) ^ (cnt f k) ∂P := by
      simp_rw [fun ω ↦ show ∏ j : Fin (2 * q), X (f j).1 ω = ∏ k : Fin m, (X k.1 ω) ^ (cnt f k) by
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        exact Finset.prod_congr rfl fun k _ ↦ by
          rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
            Finset.prod_const]]
      exact (hX_ind.precomp Fin.val_injective).integral_fun_prod_comp
        (f := fun k x ↦ x ^ (cnt f k)) (fun k ↦ (hX_meas k.1).aemeasurable)
        (fun k ↦ (continuous_pow (cnt f k)).aestronglyMeasurable)
    rw [hprod_factor]
    by_cases h1 : ∃ k : Fin m, cnt f k = 1
    · obtain ⟨k₀, hk₀⟩ := h1
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀, hX_mean k₀.1])]
      split_ifs <;> linarith
    · push Not at h1
      have hge2 : ∀ k ∈ Finset.univ.image f, 2 ≤ cnt f k := fun k hk ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
        have hpos : 0 < cnt f (f j) :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        have hne1 : cnt f (f j) ≠ 1 := h1 (f j); omega
      have hsum_cnt : ∑ k ∈ Finset.univ.image f, cnt f k = 2 * q := by
        have h := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
          (t := Finset.univ.image f) (g := f)
        rw [show (Finset.univ.filter fun j : Fin (2 * q) ↦ f j ∈ Finset.univ.image f) =
          Finset.univ by ext j; simp] at h; simpa [cnt] using h
      have hcard_le : (Finset.univ.image f).card ≤ q := by
        have h2 : 2 * (Finset.univ.image f).card ≤ ∑ k ∈ Finset.univ.image f, cnt f k :=
          (by simp [mul_comm] : 2 * (Finset.univ.image f).card =
            ∑ _k ∈ Finset.univ.image f, 2).trans_le (Finset.sum_le_sum hge2)
        omega
      rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hcard_le⟩),
        ← (Finset.prod_subset (Finset.subset_univ (Finset.univ.image f)) fun k _ hk ↦ by
          have hcnt0 : cnt f k = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
            fun j _ hfj ↦ hk (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hfj⟩))
          simp [hcnt0])]
      calc ∏ k ∈ Finset.univ.image f, ∫ ω, (X k.1 ω) ^ (cnt f k) ∂P
          ≤ ∏ k ∈ Finset.univ.image f, |∫ ω, (X k.1 ω) ^ (cnt f k) ∂P| :=
            (le_abs_self _).trans_eq (Finset.abs_prod _ _)
        _ ≤ ∏ _k ∈ Finset.univ.image f, p := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            fun k hk ↦ centered_bernoulli_pow_integral_le hp0 hp1 (hmeas k.1) (h01 k.1) (hmean k.1)
              (hge2 k hk)
        _ = p ^ (Finset.univ.image f).card := Finset.prod_const p
        _ ≤ p := (pow_le_pow_of_le_one hp0 hp1 (Finset.card_pos.mpr
            ⟨f ⟨0, by omega⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩)).trans_eq (pow_one p)
  calc ∫ ω, (∑ n ∈ Finset.range m, (β n ω - p)) ^ (2 * q) ∂P
      = ∑ f : Fin (2 * q) → Fin m, ∫ ω, ∏ j : Fin (2 * q), X (f j).1 ω ∂P := hsum_eq
    _ ≤ ∑ f : Fin (2 * q) → Fin m, (if f ∈ T then p else 0) :=
        Finset.sum_le_sum fun f _ ↦ hterm_le f
    _ = (T.card : ℝ) * p := by simp
    _ ≤ ((q ^ (2 * q) * m ^ q : ℕ) : ℝ) * p := by
        gcongr; exact_mod_cast card_maps_card_image_le (r := 2 * q) (q := q) hm
    _ = (q : ℝ) ^ (2 * q) * (m : ℝ) ^ q * p := by push_cast; rfl

end GrowthAndMoments

end ProbabilityTheory
