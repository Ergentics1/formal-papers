module

public import PaperLib.Probability.RandomMatrixUniversality.AiryContourDecay
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Airy Transform $L^2$ Isometry

This module proves that the shifted Airy integral transform
`f ↦ (x ↦ ∫ y in (0, ∞), Real.airyAi (x + y + s) * f y)` is an $L^2$ isometry from
`L²((0, ∞), volume; ℝ)` into `L²(ℝ, volume; ℝ)`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform ContDiff

namespace ProbabilityTheory

/-! ### Airy transform $L^2$ isometry -/

private lemma ibp_exp_complex_mul {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g)
    (w : ℂ) :
    I * w * ∫ y : ℝ, Complex.exp (I * w * (y : ℂ)) * g y =
      -(∫ y : ℝ, Complex.exp (I * w * (y : ℂ)) * deriv g y) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (I * w * (t : ℂ)) * g t)
      (I * w * (Complex.exp (I * w * (y : ℂ)) * g y) +
        Complex.exp (I * w * (y : ℂ)) * deriv g y) y := fun y ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (I * w * (t : ℂ)))
        (Complex.exp (I * w * (y : ℂ)) * (I * w)) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ I * w * (t : ℂ)) (I * w * 1) y :=
        ((hasDerivAt_id y).ofReal_comp).const_mul (I * w)
      simpa using hlin.cexp
    exact (hexp.mul (hg.differentiable one_ne_zero y).hasDerivAt).congr_deriv (by ring)
  have h1 : Integrable (fun y : ℝ ↦ Complex.exp (I * w * (y : ℂ)) * g y) :=
    (Continuous.mul (by fun_prop) hg.continuous).integrable_of_hasCompactSupport
      (hsupp.mul_left)
  have hsupp' : HasCompactSupport (deriv g) := hsupp.deriv
  have h2 : Integrable (fun y : ℝ ↦ Complex.exp (I * w * (y : ℂ)) * deriv g y) :=
    (Continuous.mul (by fun_prop) (hg.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hsupp'.mul_left
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hd ((h1.const_mul (I * w)).add h2) h1
  rw [integral_add (h1.const_mul (I * w)) h2, integral_const_mul] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

private lemma airyTransform_smooth_eq_fourier {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) (x : ℝ) :
    ((∫ y : ℝ, Real.airyAi (x + y) * g y : ℝ) : ℂ) =
      𝓕 (fun ξ : ℝ ↦ Complex.exp (-I * ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 3 / 3) *
        𝓕 (fun y : ℝ ↦ (g y : ℂ)) ξ) x := by
  let gC : ℝ → ℂ := fun y ↦ (g y : ℂ)
  have hgC_cd : ContDiff ℝ ∞ gC := Complex.ofRealCLM.contDiff.comp hg
  have hgC_supp : HasCompactSupport gC := hsupp.comp_left Complex.ofReal_zero
  obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, g y ≠ 0 → |y| ≤ M := by
    obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max R 1, by positivity, fun y hy ↦ ?_⟩
    have hmem : y ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport g hy)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left R 1)
  have hFub (c : ℝ) (hc : 0 < c) :
      ((∫ y : ℝ, Real.airyAi (x + y) * g y : ℝ) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ lam : ℝ,
          Complex.exp (I * ((lam : ℂ) + I * c) ^ 3 / 3 + I * ((lam : ℂ) + I * c) * (x : ℂ)) *
            ∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y := by
    have hcast : ((∫ y : ℝ, Real.airyAi (x + y) * g y : ℝ) : ℂ) =
        ∫ y : ℝ, TauCeti.airyAi ((x + y : ℝ) : ℂ) * gC y := by
      have hint_rg : Integrable (fun y : ℝ ↦ Real.airyAi (x + y) * g y) :=
        ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
          hg.continuous).integrable_of_hasCompactSupport hsupp.mul_left
      rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_rg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [Complex.ofRealCLM_apply, gC, TauCeti.airyAi_ofReal, Complex.ofReal_mul]
    rw [hcast]
    have hprod_int : Integrable (Function.uncurry fun y lam : ℝ ↦
        airyContourIntegrand c ((x + y : ℝ) : ℂ) lam * gC y) (volume.prod volume) := by
      rw [integrable_prod_iff (by
        simp_rw [Function.uncurry_def, airyContourIntegrand_def, airyContourExponent_def]
        dsimp only [gC]; fun_prop)]
      have hg_int : Integrable (fun y : ℝ ↦ ‖gC y‖) :=
        (hgC_cd.continuous.integrable_of_hasCompactSupport hgC_supp).norm
      refine ⟨Eventually.of_forall fun y ↦ by
        dsimp only [Function.uncurry]
        exact (integrable_airyContourIntegrand hc _).mul_const _, ?_⟩
      set K := Real.exp (c ^ 3 / 3 - c * x + c * M) * ∫ lam : ℝ, Real.exp (-(c / 2) * lam ^ 2)
      refine (hg_int.const_mul K).mono' (by
        have hm : AEStronglyMeasurable (Function.uncurry fun y lam : ℝ ↦
            airyContourIntegrand c ((x + y : ℝ) : ℂ) lam * gC y) (volume.prod volume) := by
          simp_rw [Function.uncurry_def, airyContourIntegrand_def, airyContourExponent_def]
          dsimp only [gC]; fun_prop
        exact hm.norm.integral_prod_right') (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      by_cases hy0 : g y = 0
      · simp [gC, hy0]
      · have hyM : |y| ≤ M := hM y hy0
        have hdom_lam : ∀ lam : ℝ, ‖airyContourIntegrand c ((x + y : ℝ) : ℂ) lam * gC y‖ ≤
            (Real.exp (c ^ 3 / 3 - c * x + c * M) * ‖gC y‖) * Real.exp (-(c / 2) * lam ^ 2) := by
          intro lam
          rw [norm_mul]
          have h1 := norm_airyContourIntegrand_strip_le hc ((x + y : ℝ) : ℂ) lam
          simp only [Complex.ofReal_re, Complex.ofReal_im, zero_pow two_ne_zero, zero_div,
            add_zero] at h1
          have h2 : c ^ 3 / 3 - c * (x + y) ≤ c ^ 3 / 3 - c * x + c * M := by
            have := neg_le_of_abs_le hyM; nlinarith
          calc ‖airyContourIntegrand c ((x + y : ℝ) : ℂ) lam‖ * ‖gC y‖
              ≤ (Real.exp (c ^ 3 / 3 - c * (x + y)) * Real.exp (-(c / 2) * lam ^ 2)) * ‖gC y‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ (Real.exp (c ^ 3 / 3 - c * x + c * M) * Real.exp (-(c / 2) * lam ^ 2)) *
                  ‖gC y‖ := by gcongr
            _ = (Real.exp (c ^ 3 / 3 - c * x + c * M) * ‖gC y‖) *
                  Real.exp (-(c / 2) * lam ^ 2) := by ring
        calc ∫ lam : ℝ, ‖airyContourIntegrand c ((x + y : ℝ) : ℂ) lam * gC y‖
            ≤ ∫ lam : ℝ, (Real.exp (c ^ 3 / 3 - c * x + c * M) * ‖gC y‖) *
                Real.exp (-(c / 2) * lam ^ 2) :=
              integral_mono ((integrable_airyContourIntegrand hc _).mul_const _).norm
                ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul _) hdom_lam
          _ = K * ‖gC y‖ := by rw [integral_const_mul]; dsimp [K]; ring
    have hrew1 : (∫ y : ℝ, TauCeti.airyAi ((x + y : ℝ) : ℂ) * gC y) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, ∫ lam : ℝ,
          airyContourIntegrand c ((x + y : ℝ) : ℂ) lam * gC y := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [← airyContour_eq_airyAi hc, airyContour_eq_integral_integrand, mul_assoc,
        ← integral_mul_const]
    rw [hrew1, integral_integral_swap hprod_int]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [airyContourIntegrand_def, airyContourExponent_def]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  -- Dominated convergence as c → 0⁺
  have hgC'_cd : ContDiff ℝ 2 (deriv gC) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp (hgC_cd.of_le (by simp))).2.2
  have hgC''_cd : ContDiff ℝ 1 (deriv (deriv gC)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hgC'_cd).2.2
  set I0 := ∫ y : ℝ, ‖gC y‖
  set I2 := ∫ y : ℝ, ‖deriv (deriv gC) y‖
  have hgC_int : Integrable gC := hgC_cd.continuous.integrable_of_hasCompactSupport hgC_supp
  have hgC''_int : Integrable (deriv (deriv gC)) :=
    hgC''_cd.continuous.integrable_of_hasCompactSupport hgC_supp.deriv.deriv
  have hinner_bound (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (lam : ℝ) :
      ‖∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y‖ ≤
        Real.exp M * (I0 + I2) / (1 + lam ^ 2) := by
    have hexp_norm (y : ℝ) (hy : |y| ≤ M) :
        ‖Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ))‖ ≤ Real.exp M := by
      rw [Complex.norm_exp]
      have hre : (I * ((lam : ℂ) + I * c) * (y : ℂ)).re = -c * y := by
        simp [mul_add, ← mul_assoc, I_mul_I]
      rw [hre]
      exact Real.exp_le_exp.mpr (by nlinarith [neg_le_of_abs_le hy])
    have hb0 : ‖∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y‖ ≤
        Real.exp M * I0 := by
      calc ‖∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y‖
          ≤ ∫ y : ℝ, ‖Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, Real.exp M * ‖gC y‖ := by
            refine integral_mono
              ((Continuous.mul (by fun_prop) hgC_cd.continuous).integrable_of_hasCompactSupport
                hgC_supp.mul_left).norm (hgC_int.norm.const_mul _) fun y ↦ ?_
            by_cases hy0 : g y = 0
            · simp [gC, hy0]
            · rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hexp_norm y (hM y hy0)) (norm_nonneg _)
        _ = Real.exp M * I0 := integral_const_mul _ _
    have hb2 : lam ^ 2 * ‖∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y‖ ≤
        Real.exp M * I2 := by
      have hibp1 := ibp_exp_complex_mul (hgC_cd.of_le (by simp)) hgC_supp ((lam : ℂ) + I * c)
      have hibp2 := ibp_exp_complex_mul
        (hgC'_cd.of_le (by simp)) hgC_supp.deriv ((lam : ℂ) + I * c)
      have hcomb : (I * ((lam : ℂ) + I * c)) ^ 2 *
          ∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y =
          ∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * deriv (deriv gC) y := by
        rw [sq, mul_assoc, hibp1, mul_neg, hibp2, neg_neg]
      have hnorm_sq : lam ^ 2 ≤ ‖(I * ((lam : ℂ) + I * c)) ^ 2‖ := by
        rw [norm_pow, norm_mul, norm_I, one_mul, Complex.sq_norm, Complex.normSq_apply]
        simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
          sub_self, add_zero, add_im, mul_im, one_mul, zero_add]
        nlinarith [sq_nonneg c]
      have hbd'' : ‖∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) *
          deriv (deriv gC) y‖ ≤ Real.exp M * I2 := by
        calc ‖∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * deriv (deriv gC) y‖
            ≤ ∫ y : ℝ, ‖Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * deriv (deriv gC) y‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ y : ℝ, Real.exp M * ‖deriv (deriv gC) y‖ := by
              refine integral_mono ((Continuous.mul (by fun_prop)
                hgC''_cd.continuous).integrable_of_hasCompactSupport
                hgC_supp.deriv.deriv.mul_left).norm (hgC''_int.norm.const_mul _) fun y ↦ ?_
              by_cases hy0 : deriv (deriv gC) y = 0
              · simp [hy0]
              · have hyM : |y| ≤ M := by
                  have hsub : tsupport (deriv (deriv gC)) ⊆ tsupport gC :=
                    tsupport_deriv_subset.trans tsupport_deriv_subset
                  have hmem : y ∈ tsupport gC := hsub (subset_tsupport _ hy0)
                  have hcl : tsupport gC ⊆ Metric.closedBall (0 : ℝ) M := by
                    refine closure_minimal (fun u hu ↦ ?_) Metric.isClosed_closedBall
                    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
                    exact hM u (fun hgu ↦ hu (by simp [gC, hgu]))
                  have := hcl hmem
                  rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hexp_norm y hyM) (norm_nonneg _)
          _ = Real.exp M * I2 := integral_const_mul _ _
      calc lam ^ 2 * ‖∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y‖
          ≤ ‖(I * ((lam : ℂ) + I * c)) ^ 2‖ *
              ‖∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y‖ :=
            mul_le_mul_of_nonneg_right hnorm_sq (norm_nonneg _)
        _ = ‖(I * ((lam : ℂ) + I * c)) ^ 2 *
              ∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y‖ :=
            (norm_mul _ _).symm
        _ = ‖∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * deriv (deriv gC) y‖ := by
            rw [hcomb]
        _ ≤ Real.exp M * I2 := hbd''
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + lam ^ 2)]
    linarith
  have hlim_c : Tendsto (fun c : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ lam : ℝ,
      Complex.exp (I * ((lam : ℂ) + I * c) ^ 3 / 3 + I * ((lam : ℂ) + I * c) * (x : ℂ)) *
        ∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y)
      (𝓝[>] 0)
      (nhds ((2 * Real.pi : ℂ)⁻¹ * ∫ lam : ℝ,
        Complex.exp (I * (lam : ℂ) ^ 3 / 3 + I * (lam : ℂ) * (x : ℂ)) *
          ∫ y : ℝ, Complex.exp (I * (lam : ℂ) * (y : ℂ)) * gC y)) := by
    refine Tendsto.const_mul _ ?_
    have hdom_int : Integrable (fun lam : ℝ ↦
        Real.exp (1 / 3 + |x|) * (Real.exp M * (I0 + I2)) / (1 + lam ^ 2)) := by
      have h1 : Integrable (fun lam : ℝ ↦ (1 + lam ^ 2)⁻¹) := by
        simpa [add_comm] using integrable_inv_one_add_sq
      exact (h1.const_mul (Real.exp (1 / 3 + |x|) * (Real.exp M * (I0 + I2)))).congr
        (Eventually.of_forall fun lam ↦ by ring)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun lam : ℝ ↦ Real.exp (1 / 3 + |x|) * (Real.exp M * (I0 + I2)) / (1 + lam ^ 2))
      (Eventually.of_forall fun c ↦ ?_) ?_ hdom_int ?_
    · refine Continuous.aestronglyMeasurable (Continuous.mul (by fun_prop) ?_)
      refine continuous_of_dominated (bound := fun y : ℝ ↦ Real.exp (|c| * M) * ‖gC y‖)
        (fun lam ↦ (Continuous.mul (by fun_prop) hgC_cd.continuous).aestronglyMeasurable)
        (fun lam ↦ Eventually.of_forall fun y ↦ ?_)
        (hgC_int.norm.const_mul _) (Eventually.of_forall fun _ ↦ by fun_prop)
      by_cases hy0 : g y = 0
      · simp [gC, hy0]
      · rw [norm_mul, Complex.norm_exp]
        have hre : (I * ((lam : ℂ) + I * c) * (y : ℂ)).re = -c * y := by
          simp [mul_add, ← mul_assoc, I_mul_I]
        rw [hre]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        have := neg_le_abs (c * y)
        rw [abs_mul] at this
        have h1 : |c| * |y| ≤ |c| * M := mul_le_mul_of_nonneg_left (hM y hy0) (abs_nonneg c)
        linarith
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with c hc
      refine Eventually.of_forall fun lam ↦ ?_
      rw [norm_mul, Complex.norm_exp]
      have hre : (I * ((lam : ℂ) + I * c) ^ 3 / 3 + I * ((lam : ℂ) + I * c) * (x : ℂ)).re =
          c ^ 3 / 3 - c * x - c * lam ^ 2 := by
        simpa [airyContourExponent_def] using airyContourExponent_re c (x : ℂ) lam
      rw [hre]
      have hexp1 : Real.exp (c ^ 3 / 3 - c * x - c * lam ^ 2) ≤ Real.exp (1 / 3 + |x|) := by
        apply Real.exp_le_exp.mpr
        have hc3 : c ^ 3 ≤ 1 := pow_le_one₀ hc.1.le hc.2.le
        have hcx : -c * x ≤ |x| := by nlinarith [hc.1, hc.2, neg_le_abs x, le_abs_self x]
        have hcl : 0 ≤ c * lam ^ 2 := mul_nonneg hc.1.le (sq_nonneg lam)
        linarith
      calc Real.exp (c ^ 3 / 3 - c * x - c * lam ^ 2) *
            ‖∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y‖
          ≤ Real.exp (1 / 3 + |x|) * (Real.exp M * (I0 + I2) / (1 + lam ^ 2)) :=
            mul_le_mul hexp1 (hinner_bound c hc.1.le hc.2.le lam) (norm_nonneg _) (by positivity)
        _ = Real.exp (1 / 3 + |x|) * (Real.exp M * (I0 + I2)) / (1 + lam ^ 2) := by ring
    · refine Eventually.of_forall fun lam ↦ ?_
      have houter : Tendsto (fun c : ℝ ↦
          Complex.exp (I * ((lam : ℂ) + I * c) ^ 3 / 3 + I * ((lam : ℂ) + I * c) * (x : ℂ)))
          (𝓝[>] 0)
          (nhds (Complex.exp (I * (lam : ℂ) ^ 3 / 3 + I * (lam : ℂ) * (x : ℂ)))) := by
        have hc : Continuous fun c : ℝ ↦
            Complex.exp (I * ((lam : ℂ) + I * c) ^ 3 / 3 + I * ((lam : ℂ) + I * c) * (x : ℂ)) :=
          by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hinner : Tendsto (fun c : ℝ ↦
          ∫ y : ℝ, Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y)
          (𝓝[>] 0)
          (nhds (∫ y : ℝ, Complex.exp (I * (lam : ℂ) * (y : ℂ)) * gC y)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun y : ℝ ↦ Real.exp M * ‖gC y‖)
          (Eventually.of_forall fun _ ↦
            (Continuous.mul (by fun_prop) hgC_cd.continuous).aestronglyMeasurable)
          ?_ (hgC_int.norm.const_mul _) ?_
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with c hc
          refine Eventually.of_forall fun y ↦ ?_
          by_cases hy0 : g y = 0
          · simp [gC, hy0]
          · rw [norm_mul, Complex.norm_exp]
            have hre : (I * ((lam : ℂ) + I * c) * (y : ℂ)).re = -c * y := by
              simp [mul_add, ← mul_assoc, I_mul_I]
            rw [hre]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
            nlinarith [hc.1, hc.2, neg_le_of_abs_le (hM y hy0)]
        · refine Eventually.of_forall fun y ↦ ?_
          have hc : Continuous fun c : ℝ ↦
              Complex.exp (I * ((lam : ℂ) + I * c) * (y : ℂ)) * gC y := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact houter.mul hinner
  have heq0 : ((∫ y : ℝ, Real.airyAi (x + y) * g y : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ lam : ℝ,
        Complex.exp (I * (lam : ℂ) ^ 3 / 3 + I * (lam : ℂ) * (x : ℂ)) *
          ∫ y : ℝ, Complex.exp (I * (lam : ℂ) * (y : ℂ)) * gC y :=
    tendsto_nhds_unique
      (tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with c hc; exact hFub c hc))
      hlim_c
  rw [heq0]
  -- Change of variables lam = -2π ξ
  have hsub' : (2 * Real.pi : ℂ)⁻¹ * ∫ lam : ℝ,
      Complex.exp (I * (lam : ℂ) ^ 3 / 3 + I * (lam : ℂ) * (x : ℂ)) *
        ∫ y : ℝ, Complex.exp (I * (lam : ℂ) * (y : ℂ)) * gC y =
      ∫ ξ : ℝ, Complex.exp (I * ((-(2 * Real.pi) * ξ : ℝ) : ℂ) ^ 3 / 3 +
        I * ((-(2 * Real.pi) * ξ : ℝ) : ℂ) * (x : ℂ)) *
        ∫ y : ℝ, Complex.exp (I * ((-(2 * Real.pi) * ξ : ℝ) : ℂ) * (y : ℂ)) * gC y := by
    have h1 := MeasureTheory.Measure.integral_comp_mul_left
      (fun lam : ℝ ↦ Complex.exp (I * (lam : ℂ) ^ 3 / 3 + I * (lam : ℂ) * (x : ℂ)) *
        ∫ y : ℝ, Complex.exp (I * (lam : ℂ) * (y : ℂ)) * gC y) (-(2 * Real.pi))
    rw [abs_inv, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi), Complex.real_smul] at h1
    simpa [ofReal_inv, ofReal_mul, ofReal_ofNat] using h1.symm
  rw [hsub', Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Real.fourier_eq' (fun y : ℝ ↦ (g y : ℂ)) ξ]
  have hinner_eq : (∫ y : ℝ, Complex.exp (I * ((-(2 * Real.pi) * ξ : ℝ) : ℂ) * (y : ℂ)) * gC y) =
      ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ y ξ) * I) • (g y : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [gC, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  rw [hinner_eq, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast; ring

private lemma eLpNorm_airyTransform_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) :
    eLpNorm (fun x : ℝ ↦ ∫ y : ℝ, Real.airyAi (x + y) * g y) 2 volume = eLpNorm g 2 volume := by
  let gC : ℝ → ℂ := fun y ↦ (g y : ℂ)
  let h : ℝ → ℂ := fun ξ ↦
    Complex.exp (-I * ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 3 / 3) * 𝓕 gC ξ
  have hgC_cd : ContDiff ℝ ∞ gC := Complex.ofRealCLM.contDiff.comp hg
  have hgC_supp : HasCompactSupport gC := hsupp.comp_left Complex.ofReal_zero
  have hgC_int : Integrable gC := hgC_cd.continuous.integrable_of_hasCompactSupport hgC_supp
  have hgC_L2 : MemLp gC 2 volume := hgC_cd.continuous.memLp_of_hasCompactSupport hgC_supp
  have hphase_norm (ξ : ℝ) : ‖Complex.exp (-I * ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 3 / 3)‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-I * ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 3 / 3).re = 0 := by
      rw [show -I * ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 3 / 3 =
          (((-(2 * Real.pi * ξ) ^ 3 / 3 : ℝ) : ℂ) * I) by push_cast; ring,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [hre, Real.exp_zero]
  have hh_cont : Continuous h :=
    (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (-I * ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 3 / 3)).mul hgC_int.continuous_fourier
  have hh_int : Integrable h := by
    have hdecay := Real.one_add_sq_mul_norm_fourier_le (f := gC) (hgC_cd.of_le (by simp))
      (fun k hk ↦ (hgC_cd.continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport
        (by
          induction k with
          | zero => simpa using hgC_supp
          | succ n ih =>
            simpa [iteratedDeriv_succ] using (ih (by omega)).deriv))
    set C := (∫ x : ℝ, ‖gC x‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv 2 gC x‖
    have h1_int : Integrable (fun ξ : ℝ ↦ (1 + ξ ^ 2)⁻¹) := by
      simpa [add_comm] using integrable_inv_one_add_sq
    have hdom : Integrable (fun ξ : ℝ ↦ C * (1 + ξ ^ 2)⁻¹) := h1_int.const_mul C
    refine hdom.mono' hh_cont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, hphase_norm, one_mul]
    have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hdecay ξ
  have hh_L2 : MemLp h 2 volume := by
    have hF : MemLp (𝓕 gC) 2 volume := hgC_int.memLp_fourier_two hgC_L2
    refine hF.mono hh_cont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, hphase_norm, one_mul]
  have heq_h : eLpNorm h 2 volume = eLpNorm (𝓕 gC) 2 volume :=
    eLpNorm_congr_norm_ae hh_cont.aestronglyMeasurable
      hgC_int.continuous_fourier.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by rw [norm_mul, hphase_norm, one_mul])
  have hT_eq : (fun x : ℝ ↦ ((∫ y : ℝ, Real.airyAi (x + y) * g y : ℝ) : ℂ)) = 𝓕 h :=
    funext fun x ↦ airyTransform_smooth_eq_fourier hg hsupp x
  have hT_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ ∫ y : ℝ, Real.airyAi (x + y) * g y) volume := by
    have hC_meas : AEStronglyMeasurable
        (fun x : ℝ ↦ ((∫ y : ℝ, Real.airyAi (x + y) * g y : ℝ) : ℂ)) volume := by
      rw [hT_eq]
      exact hh_int.continuous_fourier.aestronglyMeasurable
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.comp_aestronglyMeasurable hC_meas
  calc eLpNorm (fun x : ℝ ↦ ∫ y : ℝ, Real.airyAi (x + y) * g y) 2 volume
      = eLpNorm (fun x : ℝ ↦ ((∫ y : ℝ, Real.airyAi (x + y) * g y : ℝ) : ℂ)) 2 volume :=
        eLpNorm_congr_norm_ae hT_meas
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hT_meas)
          (Eventually.of_forall fun x ↦ (Complex.norm_real _).symm)
    _ = eLpNorm (𝓕 h) 2 volume := by rw [hT_eq]
    _ = eLpNorm h 2 volume := hh_int.eLpNorm_fourier_two_eq hh_L2
    _ = eLpNorm (𝓕 gC) 2 volume := heq_h
    _ = eLpNorm gC 2 volume := hgC_int.eLpNorm_fourier_two_eq hgC_L2
    _ = eLpNorm g 2 volume :=
        eLpNorm_congr_norm_ae hgC_cd.continuous.aestronglyMeasurable
          hg.continuous.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ Complex.norm_real (g y))

private lemma exists_smooth_Ioi_approx {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioi (0 : ℝ)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ (∀ y ≤ 0, g y = 0) ∧
      eLpNorm (f - g) 2 (volume.restrict (Set.Ioi (0 : ℝ))) ≤ ENNReal.ofReal ε := by
  have hmeas_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  -- Step 1: truncate f to Ioo δ R with 0 < δ < R
  have htrunc : Tendsto (fun n : ℕ ↦
      eLpNorm (f - (Set.Ioo ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)).indicator f) 2
        (volume.restrict (Set.Ioi (0 : ℝ)))) atTop (nhds 0) := by
    let μp : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let r : ℕ → ℝ → ℝ := fun n ↦ f - (Set.Ioo ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)).indicator f
    have hr_meas (n : ℕ) : AEStronglyMeasurable (r n) μp :=
      hf.aestronglyMeasurable.sub (hf.aestronglyMeasurable.indicator measurableSet_Ioo)
    have hsub (n : ℕ) : ∀ x : ℝ, ‖r n x‖ₑ ^ (2 : ℝ) ≤ ‖f x‖ₑ ^ (2 : ℝ) := fun x ↦ by
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      simp only [r, Pi.sub_apply]
      by_cases hx : x ∈ Set.Ioo ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have hae : ∀ᵐ x ∂μp, Tendsto (fun n : ℕ ↦ ‖r n x‖ₑ ^ (2 : ℝ)) atTop (nhds 0) := by
      filter_upwards [ae_restrict_mem hmeas_Ioi] with x hx
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hx
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt x
      filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
      have hn1 : (n + 1 : ℝ)⁻¹ < x := by
        have hle : (N₁ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (le_of_max_le_left hn) 1
        calc (n + 1 : ℝ)⁻¹ ≤ (N₁ + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) hle
          _ = 1 / ((N₁ : ℝ) + 1) := (one_div _).symm
          _ < x := hN₁
      have hn2 : x < (n : ℝ) + 1 := by
        have hle : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
        linarith
      simp [r, Set.indicator_of_mem (show x ∈ Set.Ioo ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) from ⟨hn1, hn2⟩)]
    have hbound_fin : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μp ≠ ⊤ := by
      have hlt := hf.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hf.aestronglyMeasurable] at hlt
      simp only [ENNReal.toReal_ofNat] at hlt
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
      exact lt_irrefl _ hlt
    have hlim_lint : Tendsto (fun n : ℕ ↦ ∫⁻ x, ‖r n x‖ₑ ^ (2 : ℝ) ∂μp) atTop (nhds 0) := by
      simpa using tendsto_lintegral_of_dominated_convergence' (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ))
        (fun n ↦ (hr_meas n).eNorm.pow_const 2)
        (fun n ↦ Eventually.of_forall (hsub n)) hbound_fin hae
    have hpow : Tendsto (fun n : ℕ ↦ (∫⁻ x, ‖r n x‖ₑ ^ (2 : ℝ) ∂μp) ^ (1 / 2 : ℝ)) atTop
        (nhds 0) := by
      simpa only [Function.comp_def,
        ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)] using
        (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hlim_lint
    refine hpow.congr fun n ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hr_meas n)]
    simp [ENNReal.toReal_ofNat, r]
  obtain ⟨N, hN⟩ := (tendsto_order.mp htrunc).2 (ENNReal.ofReal (ε / 2)) (by positivity) |>
    eventually_atTop.mp
  let δ : ℝ := (N + 1 : ℝ)⁻¹
  let R : ℝ := (N + 1 : ℝ)
  have hδ : 0 < δ := by positivity
  let f₁ : ℝ → ℝ := (Set.Ioo δ R).indicator f
  have hf₁_mem : MemLp f₁ 2 volume := by
    have hsub_mem : MemLp f₁ 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
      hf.indicator measurableSet_Ioo.nullMeasurableSet
    rw [← memLp_indicator_iff_restrict hmeas_Ioi.nullMeasurableSet] at hsub_mem
    refine hsub_mem.ae_eq (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Ioo δ R
    · have hx0 : x ∈ Set.Ioi (0 : ℝ) := lt_trans hδ hx.1
      simp [f₁, Set.indicator_of_mem hx, Set.indicator_of_mem hx0]
    · simp [f₁, Set.indicator_of_notMem hx]
  -- Step 2: approximate f₁ on ℝ by smooth compactly supported g₀
  obtain ⟨g₀, hg₀_supp, hg₀_cd, hg₀_err⟩ :=
    hf₁_mem.exist_eLpNorm_sub_le (by simp) (by norm_num) (half_pos hε)
  -- Step 3: multiply by smooth cutoff χ(y) = smoothTransition (y / δ)
  let χ : ℝ → ℝ := fun y ↦ Real.smoothTransition (y / δ)
  let g : ℝ → ℝ := fun y ↦ χ y * g₀ y
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)
  have hg_supp : HasCompactSupport g := hg₀_supp.mul_left
  have hg_cd : ContDiff ℝ ∞ g := hχ_cd.mul hg₀_cd
  have hg_zero : ∀ y ≤ 0, g y = 0 := fun y hy ↦ by
    have hyδ : y / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy hδ.le
    simp [g, χ, Real.smoothTransition.zero_of_nonpos hyδ]
  have hpt (y : ℝ) : ‖f₁ y - g y‖ ≤ ‖f₁ y - g₀ y‖ := by
    have hχ_f1 : χ y * f₁ y = f₁ y := by
      by_cases hy : y ∈ Set.Ioo δ R
      · have h1 : 1 ≤ y / δ := (one_le_div hδ).mpr hy.1.le
        simp [χ, Real.smoothTransition.one_of_one_le h1]
      · simp [f₁, Set.indicator_of_notMem hy]
    calc ‖f₁ y - g y‖ = ‖χ y * (f₁ y - g₀ y)‖ := by rw [mul_sub, hχ_f1]
      _ = |χ y| * ‖f₁ y - g₀ y‖ := by rw [norm_mul, Real.norm_eq_abs]
      _ ≤ 1 * ‖f₁ y - g₀ y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      _ = ‖f₁ y - g₀ y‖ := one_mul _
  have herr2 : eLpNorm (f₁ - g) 2 (volume.restrict (Set.Ioi (0 : ℝ))) ≤ ENNReal.ofReal (ε / 2) := by
    calc eLpNorm (f₁ - g) 2 (volume.restrict (Set.Ioi (0 : ℝ)))
        ≤ eLpNorm (f₁ - g) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm (f₁ - g₀) 2 volume :=
        eLpNorm_mono (hf₁_mem.aestronglyMeasurable.sub hg_cd.continuous.aestronglyMeasurable) hpt
      _ ≤ ENNReal.ofReal (ε / 2) := hg₀_err
  refine ⟨g, hg_supp, hg_cd, hg_zero, ?_⟩
  have htri : f - g = (f - f₁) + (f₁ - g) := by ext y; simp
  rw [htri]
  calc eLpNorm ((f - f₁) + (f₁ - g)) 2 (volume.restrict (Set.Ioi (0 : ℝ)))
      ≤ eLpNorm (f - f₁) 2 (volume.restrict (Set.Ioi (0 : ℝ))) +
          eLpNorm (f₁ - g) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
        eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add (hN N le_rfl).le herr2
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

private lemma airy_memLp_Ioi (x : ℝ) :
    MemLp (fun y : ℝ ↦ Real.airyAi (x + y)) 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
  obtain ⟨C, hC, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  have hdom : MemLp (fun y : ℝ ↦ (C * Real.exp (-x)) * Real.exp (-y)) 2
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine MemLp.const_mul ?_ _
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have hsq : (fun y : ℝ ↦ Real.exp (-y) ^ 2) = fun y : ℝ ↦ Real.exp (-2 * y) :=
      funext fun y ↦ by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]
    exact integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
  rw [Real.norm_eq_abs]
  calc |Real.airyAi (x + y)| ≤ C * Real.exp (-1 * (x + y)) := hAi (x + y)
    _ = (C * Real.exp (-x)) * Real.exp (-y) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma airyTransform_Ioi_zero_memLp_and_eLpNorm {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    MemLp (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * f y) 2 volume ∧
      eLpNorm (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * f y) 2 volume =
        eLpNorm f 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hex (n : ℕ) := exists_smooth_Ioi_approx hf (ε := (n + 1 : ℝ)⁻¹) (by positivity)
  choose g hg_supp hg_cd hg_zero hg_err using hex
  let μp : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let T : (ℝ → ℝ) → (ℝ → ℝ) := fun u x ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * u y
  have hTg_eq (n : ℕ) (x : ℝ) : T (g n) x = ∫ y : ℝ, Real.airyAi (x + y) * g n y := by
    dsimp [T]
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : 0 < y
    · simp [Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy)]
    · dsimp only
      rw [Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy),
        hg_zero n y (le_of_not_gt hy), mul_zero]
  have hgn_norm (n : ℕ) : eLpNorm (g n) 2 volume = eLpNorm (g n) 2 μp := by
    have hind : g n = (Set.Ioi (0 : ℝ)).indicator (g n) := funext fun y ↦ by
      by_cases hy : 0 < y
      · simp [Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy)]
      · simp [Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy),
          hg_zero n y (le_of_not_gt hy)]
    conv_lhs => rw [hind]
    exact eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet
  have hTgn_norm (n : ℕ) : eLpNorm (T (g n)) 2 volume = eLpNorm (g n) 2 μp := by
    rw [funext (hTg_eq n), eLpNorm_airyTransform_smooth (hg_cd n) (hg_supp n), hgn_norm n]
  have hTgn_mem (n : ℕ) : MemLp (T (g n)) 2 volume := by
    rw [memLp_iff, hTgn_norm n]
    exact (((hg_cd n).continuous.memLp_of_hasCompactSupport (hg_supp n)).restrict _).eLpNorm_lt_top
  have hTdiff_norm (m n : ℕ) :
      eLpNorm (T (g m) - T (g n)) 2 volume = eLpNorm (g m - g n) 2 μp := by
    have hdiff_eq : T (g m) - T (g n) = fun x ↦ ∫ y : ℝ, Real.airyAi (x + y) * (g m - g n) y := by
      ext x
      simp only [Pi.sub_apply, hTg_eq m x, hTg_eq n x]
      have hm_int : Integrable (fun y : ℝ ↦ Real.airyAi (x + y) * g m y) :=
        ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
          (hg_cd m).continuous).integrable_of_hasCompactSupport (hg_supp m).mul_left
      have hn_int : Integrable (fun y : ℝ ↦ Real.airyAi (x + y) * g n y) :=
        ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
          (hg_cd n).continuous).integrable_of_hasCompactSupport (hg_supp n).mul_left
      rw [← integral_sub hm_int hn_int]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [mul_sub])
    have hind_diff : g m - g n = (Set.Ioi (0 : ℝ)).indicator (g m - g n) := funext fun y ↦ by
      by_cases hy : 0 < y
      · simp [Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy)]
      · simp [Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy),
          hg_zero m y (le_of_not_gt hy), hg_zero n y (le_of_not_gt hy)]
    rw [hdiff_eq,
      eLpNorm_airyTransform_smooth (g := g m - g n) ((hg_cd m).sub (hg_cd n))
        ((hg_supp m).sub (hg_supp n))]
    conv_lhs => rw [hind_diff]
    exact eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet
  -- Lift to Lp spaces and take Cauchy limit
  let F_lp : Lp ℝ 2 μp := hf.toLp f
  let G_lp : ℕ → Lp ℝ 2 μp := fun n ↦
    (((hg_cd n).continuous.memLp_of_hasCompactSupport (hg_supp n)).restrict _).toLp (g n)
  let H_lp : ℕ → Lp ℝ 2 volume := fun n ↦ (hTgn_mem n).toLp (T (g n))
  have hG_tendsto : Tendsto G_lp atTop (nhds F_lp) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm, Lp.dist_def]
    have heq : eLpNorm (⇑F_lp - ⇑(G_lp n)) 2 μp = eLpNorm (f - g n) 2 μp :=
      eLpNorm_congr_ae ((hf.coeFn_toLp).sub (MemLp.coeFn_toLp _))
    rw [heq]
    have hle : (eLpNorm (f - g n) 2 μp).toReal ≤ (n + 1 : ℝ)⁻¹ :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hg_err n)
    have hlt : (n + 1 : ℝ)⁻¹ < ε := by
      calc (n + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
        _ < ε := hN
    exact hle.trans_lt hlt
  have hH_dist (m n : ℕ) : dist (H_lp m) (H_lp n) = dist (G_lp m) (G_lp n) := by
    rw [Lp.dist_def, Lp.dist_def]
    have h1 : eLpNorm (⇑(H_lp m) - ⇑(H_lp n)) 2 volume = eLpNorm (T (g m) - T (g n)) 2 volume :=
      eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub (MemLp.coeFn_toLp _))
    have h2 : eLpNorm (⇑(G_lp m) - ⇑(G_lp n)) 2 μp = eLpNorm (g m - g n) 2 μp :=
      eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub (MemLp.coeFn_toLp _))
    rw [h1, h2, hTdiff_norm m n]
  have hH_cauchy : CauchySeq H_lp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hG_tendsto.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ by rw [hH_dist m n]; exact hN m hm n hn⟩
  obtain ⟨H_lim, hH_tendsto⟩ := cauchySeq_tendsto_of_complete hH_cauchy
  have hH_norm : ‖H_lim‖ = ‖F_lp‖ := by
    have h1 : Tendsto (fun n ↦ ‖H_lp n‖) atTop (nhds ‖H_lim‖) := hH_tendsto.norm
    have h2 : Tendsto (fun n ↦ ‖G_lp n‖) atTop (nhds ‖F_lp‖) := hG_tendsto.norm
    have heq_n : ∀ n, ‖H_lp n‖ = ‖G_lp n‖ := fun n ↦ by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _),
        eLpNorm_congr_ae (MemLp.coeFn_toLp _), hTgn_norm n]
    simp_rw [heq_n] at h1
    exact tendsto_nhds_unique h1 h2
  -- Extract a.e. convergent subsequence of H_lp n → H_lim
  have hinM : TendstoInMeasure volume (fun n ↦ (T (g n) : ℝ → ℝ)) atTop (⇑H_lim) := by
    have hlim_lp : Tendsto (fun n ↦ eLpNorm (T (g n) - ⇑H_lim) 2 volume) atTop (nhds 0) := by
      have hd : Tendsto (fun n ↦ ENNReal.ofReal (dist (H_lp n) H_lim)) atTop (nhds 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_dist_tendsto_zero.mp hH_tendsto)
      refine hd.congr fun n ↦ ?_
      rw [Lp.dist_def,
        ENNReal.ofReal_toReal ((Lp.memLp (H_lp n)).sub (Lp.memLp H_lim)).eLpNorm_ne_top]
      exact eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub EventuallyEq.rfl)
    exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim_lp
  obtain ⟨ns, hns_mono, hns_ae⟩ := hinM.exists_seq_tendsto_ae
  -- Pointwise convergence T(g n)(x) → T(f)(x) for every x : ℝ
  have hpt_conv (x : ℝ) : Tendsto (fun n ↦ T (g n) x) atTop (nhds (T f x)) := by
    have hAi_L2 := airy_memLp_Ioi x
    have hcs (n : ℕ) : |T (g n) x - T f x| ≤
        (eLpNorm (fun y : ℝ ↦ Real.airyAi (x + y)) 2 μp).toReal *
          (eLpNorm (f - g n) 2 μp).toReal := by
      have hgn_L2 : MemLp (g n) 2 μp :=
        ((hg_cd n).continuous.memLp_of_hasCompactSupport (hg_supp n)).restrict _
      have hsub_L2 : MemLp (f - g n) 2 μp := hf.sub hgn_L2
      have hAi_g : Integrable (fun y : ℝ ↦ Real.airyAi (x + y) * g n y) μp :=
        hAi_L2.integrable_mul hgn_L2
      have hAi_f : Integrable (fun y : ℝ ↦ Real.airyAi (x + y) * f y) μp :=
        hAi_L2.integrable_mul hf
      have hsub_eq : T (g n) x - T f x = -∫ y, Real.airyAi (x + y) * (f - g n) y ∂μp := by
        dsimp [T]
        rw [← integral_sub hAi_g hAi_f, ← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp; ring)
      rw [hsub_eq, abs_neg]
      have hinner : ∫ y, Real.airyAi (x + y) * (f - g n) y ∂μp =
          inner ℝ (hAi_L2.toLp (fun y : ℝ ↦ Real.airyAi (x + y))) (hsub_L2.toLp (f - g n)) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hAi_L2.coeFn_toLp, hsub_L2.coeFn_toLp] with y hy1 hy2
        rw [hy1, hy2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hinner]
      calc |inner ℝ (hAi_L2.toLp _) (hsub_L2.toLp _)|
          ≤ ‖hAi_L2.toLp (fun y : ℝ ↦ Real.airyAi (x + y))‖ * ‖hsub_L2.toLp (f - g n)‖ :=
            abs_real_inner_le_norm _ _
        _ = (eLpNorm (fun y : ℝ ↦ Real.airyAi (x + y)) 2 μp).toReal *
              (eLpNorm (f - g n) 2 μp).toReal := by
            rw [Lp.norm_toLp, Lp.norm_toLp]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n ↦
        (eLpNorm (fun y : ℝ ↦ Real.airyAi (x + y)) 2 μp).toReal *
          (eLpNorm (f - g n) 2 μp).toReal)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs]; exact hcs n
    · have herr0 : Tendsto (fun n ↦ (eLpNorm (f - g n) 2 μp).toReal) atTop (nhds 0) := by
        refine squeeze_zero (g := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)
          (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
          (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hg_err n)
      simpa using herr0.const_mul (eLpNorm (fun y : ℝ ↦ Real.airyAi (x + y)) 2 μp).toReal
  have hae_eq : (⇑H_lim : ℝ → ℝ) =ᵐ[volume] T f := by
    filter_upwards [hns_ae] with x hx
    exact tendsto_nhds_unique hx ((hpt_conv x).comp hns_mono.tendsto_atTop)
  refine ⟨(Lp.memLp H_lim).ae_eq hae_eq, ?_⟩
  rw [← eLpNorm_congr_ae hae_eq,
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top H_lim), ← Lp.norm_def, hH_norm, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F_lp), eLpNorm_congr_ae hf.coeFn_toLp]

/-- For every `s : ℝ` and `f ∈ L²((0, ∞))`, the shifted Airy transform
`x ↦ ∫ y in (0, ∞), Ai(x + y + s) * f y` belongs to `L²(ℝ)`. -/
theorem memLp_airyTransform_Ioi (s : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    MemLp (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y + s) * f y) 2 volume := by
  have h0 := (airyTransform_Ioi_zero_memLp_and_eLpNorm hf).1
  have hshift := h0.comp_measurePreserving (measurePreserving_add_right volume s)
  refine hshift.ae_eq (Eventually.of_forall fun x ↦ ?_)
  dsimp [Function.comp]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring_nf

/-- **Airy transform $L^2$ isometry**: for every `s : ℝ` and `f ∈ L²((0, ∞))`,
`‖x ↦ ∫_{y > 0} Ai(x + y + s) f(y) dy‖_{L²(ℝ)} = ‖f‖_{L²(0, ∞)}`. -/
theorem eLpNorm_airyTransform_Ioi (s : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    eLpNorm (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y + s) * f y) 2 volume =
      eLpNorm f 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have h0 := (airyTransform_Ioi_zero_memLp_and_eLpNorm hf).2
  have hmp := eLpNorm_comp_measurePreserving (p := 2)
    (airyTransform_Ioi_zero_memLp_and_eLpNorm hf).1.aestronglyMeasurable
    (measurePreserving_add_right (volume : Measure ℝ) s)
  rw [← h0, ← hmp]
  refine eLpNorm_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp [Function.comp]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring_nf

end ProbabilityTheory
