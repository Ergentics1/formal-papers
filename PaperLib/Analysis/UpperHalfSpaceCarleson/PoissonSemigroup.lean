module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.HarmonicScaling
public import PaperLib.Probability.JumpDirichletHeatKernel.CauchySubordination
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Probability.Distributions.Levy.Transforms

/-!
# Poisson Semigroup, Fourier Transform, and Derivative Bounds

This module develops the analytic theory of the Euclidean Poisson kernel `poissonKernel` on
finite-dimensional real inner product spaces:

1. Exact bridge to `ProbabilityTheory.cauchyPoissonHeatKernel` and Bochner subordination,
   Fourier transform `𝓕 P_t(ξ) = exp(-2π t ‖ξ‖)`, and Chapman–Kolmogorov semigroup law
   `P_t ⋆ P_s = P_{t + s}`.
2. Smoothness and harmonicity on the upper half-space, first- and second-derivative decay bounds
   `(‖x‖ + t)^{-(n + 1)}` and `(‖x‖ + t)^{-(n + 2)}`, and zero integral of all first derivatives.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff Convolution ENNReal FourierTransform NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma withLp_ext {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

private lemma finrank_withLp_prod_real (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    finrank ℝ (WithLp 2 (E × ℝ)) = finrank ℝ E + 1 := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Module.finrank_self]

/-! ### 1. Bochner subordination bridge, Fourier transform, and semigroup law -/

section SemigroupAndFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `t > 0`, `poissonKernel t x` coincides with `ProbabilityTheory.cauchyPoissonHeatKernel`. -/
theorem poissonKernel_eq_cauchyPoissonHeatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    poissonKernel t x = ProbabilityTheory.cauchyPoissonHeatKernel t x := by
  rw [poissonKernel_def, ProbabilityTheory.cauchyPoissonHeatKernel_of_pos ht,
    ProbabilityTheory.cauchyPoissonConst_def, add_comm (t ^ 2),
    Real.rpow_neg Real.pi_pos.le, Real.rpow_neg (by positivity)]
  ring

/-- For `t > 0`, `poissonKernel t x` is the `1/2`-stable Bochner subordination of the heat
kernel. -/
theorem poissonKernel_eq_bochnerSubordinatedHeatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    poissonKernel t x =
      ∫ s in Ioi (0 : ℝ),
        TauCeti.heatKernel s x * TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s := by
  rw [poissonKernel_eq_cauchyPoissonHeatKernel ht,
    ← ProbabilityTheory.bochnerSubordinatedHeatKernel_eq_cauchyPoissonHeatKernel,
    ProbabilityTheory.bochnerSubordinatedHeatKernel_of_pos ht]

/-- Continuity of `x ↦ poissonKernel t x` for `t > 0`. -/
theorem continuous_poissonKernel {t : ℝ} (ht : 0 < t) :
    Continuous (poissonKernel t : E → ℝ) := by
  rw [show (poissonKernel t : E → ℝ) = ProbabilityTheory.cauchyPoissonHeatKernel t from
    funext (poissonKernel_eq_cauchyPoissonHeatKernel ht)]
  exact ProbabilityTheory.continuous_cauchyPoissonHeatKernel t

/-- Pointwise on-diagonal upper bound `poissonKernel t x ≤ c_n t^{-n}` for `t > 0`. -/
theorem poissonKernel_le_onDiag {t : ℝ} (ht : 0 < t) (x : E) :
    poissonKernel t x ≤
      ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) * t ^ (-(finrank ℝ E : ℝ)) := by
  rw [poissonKernel_eq_cauchyPoissonHeatKernel ht]
  exact ProbabilityTheory.cauchyPoissonHeatKernel_le_onDiag ht x

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integrability of `ξ ↦ exp(-c ‖ξ‖)` for `c > 0`. -/
theorem integrable_exp_neg_mul_norm {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : E ↦ Real.exp (-(c * ‖ξ‖))) volume := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set m : ℕ := finrank ℝ E + 1
  have hjp : Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-(n + 1) / 2)) volume := by
    simpa only [one_pow] using
      TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure E) one_ne_zero (lt_add_one n)
  set K : ℝ := (1 + c⁻¹) ^ m * (Real.exp 1 * (m.factorial : ℝ))
  refine (hjp.const_mul K).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm).neg).aestronglyMeasurable
    (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsq : (1 + ‖ξ‖ ^ 2) ^ ((n + 1) / 2) ≤ (1 + ‖ξ‖) ^ m := by
    calc (1 + ‖ξ‖ ^ 2) ^ ((n + 1) / 2)
      _ ≤ ((1 + ‖ξ‖) ^ 2) ^ ((n + 1) / 2) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg ξ]) (by positivity)
      _ = (1 + ‖ξ‖) ^ m := by
          rw [← Real.rpow_natCast (1 + ‖ξ‖) 2, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast (1 + ‖ξ‖) m]; congr 1; simp [m, n]; ring
  have h1 : 1 + ‖ξ‖ ≤ (1 + c⁻¹) * (1 + c * ‖ξ‖) := by
    have : c⁻¹ * (c * ‖ξ‖) = ‖ξ‖ := by field_simp
    nlinarith [show 0 ≤ c⁻¹ + c * ‖ξ‖ by positivity]
  have h2 : (1 + ‖ξ‖) ^ m ≤ (1 + c⁻¹) ^ m * (1 + c * ‖ξ‖) ^ m :=
    mul_pow (1 + c⁻¹) (1 + c * ‖ξ‖) m ▸ pow_le_pow_left₀ (by positivity) h1 m
  have h4 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
    (Real.pow_div_factorial_le_exp (1 + c * ‖ξ‖) (by positivity) m)
  have h3 : (1 + c * ‖ξ‖) ^ m * Real.exp (-(c * ‖ξ‖)) ≤ Real.exp 1 * (m.factorial : ℝ) := by
    have hexp : Real.exp (1 + c * ‖ξ‖) * Real.exp (-(c * ‖ξ‖)) = Real.exp 1 := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(c * ‖ξ‖))).le]
  have hinv : (1 + ‖ξ‖ ^ 2) ^ (-(n + 1) / 2) = ((1 + ‖ξ‖ ^ 2) ^ ((n + 1) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity)]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
  calc Real.exp (-(c * ‖ξ‖)) * (1 + ‖ξ‖ ^ 2) ^ ((n + 1) / 2)
    _ ≤ (1 + ‖ξ‖) ^ m * Real.exp (-(c * ‖ξ‖)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ ≤ (1 + c⁻¹) ^ m * ((1 + c * ‖ξ‖) ^ m * Real.exp (-(c * ‖ξ‖))) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ ≤ K := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Fourier transform of the Poisson kernel**: for `t > 0` and `ξ : E`,
`𝓕 P_t(ξ) = exp(-2π t ‖ξ‖)`. -/
theorem fourier_poissonKernel {t : ℝ} (ht : 0 < t) (ξ : E) :
    𝓕 (fun x : E ↦ (poissonKernel t x : ℂ)) ξ =
      ((Real.exp (-(2 * Real.pi * t * ‖ξ‖))) : ℂ) := by
  have hc : 0 < t ^ 2 / 2 := by positivity
  set μs : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hmeas_hk : Measurable fun p : E × ℝ ↦ TauCeti.heatKernel p.2 p.1 := by
    rw [show (fun p : E × ℝ ↦ TauCeti.heatKernel p.2 p.1) = fun p ↦
        (4 * Real.pi * p.2) ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) from
      funext fun p ↦ TauCeti.heatKernel_apply p.2 p.1]
    exact (((measurable_const.mul measurable_snd).pow_const _).mul
      (((measurable_norm.comp measurable_fst).pow_const 2).neg.div
        (measurable_const.mul measurable_snd)).exp)
  let F : E → ℝ → ℂ := fun x s ↦
    Real.fourierChar (-(⟪x, ξ⟫_ℝ)) •
      ((TauCeti.heatKernel s x * TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s : ℝ) : ℂ)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) ((volume : Measure E).prod μs) := by
    have hch : Continuous fun p : E × ℝ ↦ (Real.fourierChar (-(⟪p.1, ξ⟫_ℝ)) : ℂ) :=
      (continuous_subtype_val.comp Real.continuous_fourierChar).comp
        (continuous_inner.comp (continuous_fst.prodMk continuous_const)).neg
    have hker : Measurable fun p : E × ℝ ↦ ((TauCeti.heatKernel p.2 p.1 *
        TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) p.2 : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (hmeas_hk.mul
        ((TauCeti.Probability.measurable_levyPDFReal 0 (t ^ 2 / 2)).comp measurable_snd))
    rw [show Function.uncurry F = fun p : E × ℝ ↦ (Real.fourierChar (-(⟪p.1, ξ⟫_ℝ)) : ℂ) *
        ((TauCeti.heatKernel p.2 p.1 *
          TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) p.2 : ℝ) : ℂ) from
      funext fun ⟨x, s⟩ ↦ by simp [F, Circle.smul_def]]
    exact (hch.measurable.mul hker).aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) ((volume : Measure E).prod μs) := by
    refine ⟨hF_meas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [show ∀ p : E × ℝ, ENNReal.ofReal ‖Function.uncurry F p‖ =
        ENNReal.ofReal |TauCeti.heatKernel p.2 p.1 *
          TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) p.2| from fun p ↦ by
      simp only [Function.uncurry, F, Circle.smul_def, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Circle.norm_coe, one_mul, abs_mul]]
    have hmeas_abs : Measurable fun p : E × ℝ ↦
        ENNReal.ofReal |TauCeti.heatKernel p.2 p.1 *
          TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) p.2| :=
      (continuous_abs.measurable.comp (hmeas_hk.mul
        ((TauCeti.Probability.measurable_levyPDFReal 0 (t ^ 2 / 2)).comp measurable_snd)))
        |>.ennreal_ofReal
    rw [lintegral_prod _ hmeas_abs.aemeasurable]
    have hpt (x : E) : ∫⁻ s, ENNReal.ofReal |TauCeti.heatKernel s x *
          TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s| ∂μs =
        ENNReal.ofReal (ProbabilityTheory.cauchyPoissonHeatKernel t x) := by
      have hnn : ∀ᵐ s ∂μs, 0 ≤ TauCeti.heatKernel s x *
          TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact mul_nonneg (TauCeti.heatKernel_pos hs x).le
          (TauCeti.Probability.levyPDFReal_nonneg 0 (t ^ 2 / 2) s)
      rw [lintegral_congr_ae (hnn.mono fun s hs ↦ by rw [abs_of_nonneg hs]),
        ← ofReal_integral_eq_lintegral_ofReal
          (ProbabilityTheory.integrableOn_heatKernel_mul_levyPDFReal ht x) hnn,
        ← ProbabilityTheory.bochnerSubordinatedHeatKernel_of_pos ht,
        ProbabilityTheory.bochnerSubordinatedHeatKernel_eq_cauchyPoissonHeatKernel]
    simp_rw [hpt, ProbabilityTheory.lintegral_ofReal_cauchyPoissonHeatKernel ht]
    exact ENNReal.one_lt_top
  rw [Real.fourier_eq]
  have hrewrite : (fun x : E ↦ Real.fourierChar (-(⟪x, ξ⟫_ℝ)) • (poissonKernel t x : ℂ)) =
      fun x ↦ ∫ s, F x s ∂μs := by
    ext x
    rw [poissonKernel_eq_bochnerSubordinatedHeatKernel ht x, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm
        (ProbabilityTheory.integrableOn_heatKernel_mul_levyPDFReal ht x),
      Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    rfl
  rw [hrewrite, integral_integral_swap hF_int]
  have hinner : ∀ᵐ s ∂μs, (∫ x : E, F x s) =
      Complex.ofRealCLM (Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * s) *
        TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [show (fun x : E ↦ F x s) = fun x ↦ (TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s : ℂ) *
        (Real.fourierChar (-(⟪x, ξ⟫_ℝ)) • (TauCeti.heatKernel s x : ℂ)) from
      funext fun x ↦ by simp only [F, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul]; ring,
      integral_const_mul, ← Real.fourier_eq, TauCeti.fourier_heatKernel hs ξ,
      Complex.ofRealCLM_apply, ← Complex.ofReal_mul]
    congr 1; ring_nf
  have hint_s : Integrable (fun s : ℝ ↦ Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * s) *
      TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s) μs := by
    have hint_levy : Integrable (fun s : ℝ ↦ TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s) μs :=
      ⟨(TauCeti.Probability.measurable_levyPDFReal 0 (t ^ 2 / 2)).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal
          (.of_forall (TauCeti.Probability.levyPDFReal_nonneg 0 (t ^ 2 / 2)))]
        calc ∫⁻ s, ENNReal.ofReal (TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s) ∂μs
          _ ≤ ∫⁻ s : ℝ, TauCeti.Probability.levyPDF 0 (t ^ 2 / 2) s := by
              simp_rw [← TauCeti.Probability.levyPDF_eq_ofReal]; exact setLIntegral_le_lintegral _ _
          _ = 1 := TauCeti.Probability.lintegral_levyPDF_eq_one hc 0
          _ < ⊤ := ENNReal.one_lt_top⟩
    refine hint_levy.mono' ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        (TauCeti.Probability.measurable_levyPDFReal 0 (t ^ 2 / 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (TauCeti.Probability.levyPDFReal_nonneg 0 (t ^ 2 / 2) s))]
    exact mul_le_of_le_one_left (TauCeti.Probability.levyPDFReal_nonneg 0 (t ^ 2 / 2) s)
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs.out.le))
  rw [integral_congr_ae hinner, Complex.ofRealCLM.integral_comp_comm hint_s,
    Complex.ofRealCLM_apply]
  congr 1
  have hmgf := TauCeti.Probability.mgf_id_levyMeasure hc 0
    (neg_nonpos.mpr (show 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by positivity))
  rw [ProbabilityTheory.mgf, TauCeti.Probability.levyMeasure_eq_withDensity,
    funext (TauCeti.Probability.levyPDF_eq_ofReal 0 (t ^ 2 / 2)),
    integral_withDensity_eq_integral_toReal_smul
      ((TauCeti.Probability.measurable_levyPDFReal 0 (t ^ 2 / 2)).ennreal_ofReal)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hmgf
  have hset : ∫ s, Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * s) *
        TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s ∂μs =
      ∫ s : ℝ, (ENNReal.ofReal (TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s)).toReal •
        Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * id s) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
      rw [TauCeti.Probability.levyPDFReal_of_le (not_lt.mp hs), mul_zero]]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (TauCeti.Probability.levyPDFReal_nonneg 0 (t ^ 2 / 2) s),
      smul_eq_mul, id_eq, mul_comm]
  rw [hset, hmgf]
  congr 1
  rw [zero_mul, zero_sub,
    show -2 * (t ^ 2 / 2) * -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) = (2 * Real.pi * t * ‖ξ‖) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- Integrability of the Poisson convolution integrand `y ↦ P_t(x - y) P_s(y)`. -/
theorem integrable_poissonKernel_mul_poissonKernel {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : E) :
    Integrable (fun y : E ↦ poissonKernel t (x - y) * poissonKernel s y) volume := by
  refine ((integrable_poissonKernel hs).const_mul
    (ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) * t ^ (-(finrank ℝ E : ℝ)))).mono'
    (((continuous_poissonKernel ht).comp (continuous_const.sub continuous_id)).mul
      (continuous_poissonKernel hs)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (poissonKernel_pos ht _).le (poissonKernel_pos hs _).le)]
  exact mul_le_mul_of_nonneg_right (poissonKernel_le_onDiag ht (x - y)) (poissonKernel_pos hs y).le

/-- **Chapman–Kolmogorov semigroup law for the Poisson kernel**: for `t, s > 0` and `x : E`,
`∫ y, P_t(x - y) P_s(y) dy = P_{t + s}(x)`. -/
theorem integral_poissonKernel_mul_poissonKernel {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : E) :
    ∫ y : E, poissonKernel t (x - y) * poissonKernel s y = poissonKernel (t + s) x := by
  have hpt_int : Integrable (fun y : E ↦ (poissonKernel t y : ℂ)) volume :=
    (integrable_poissonKernel ht).ofReal
  have hps_int : Integrable (fun y : E ↦ (poissonKernel s y : ℂ)) volume :=
    (integrable_poissonKernel hs).ofReal
  have hpts_int : Integrable (fun y : E ↦ (poissonKernel (t + s) y : ℂ)) volume :=
    (integrable_poissonKernel (add_pos ht hs)).ofReal
  set L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  have hconv_int : Integrable (convolution (fun y : E ↦ (poissonKernel t y : ℂ))
      (fun y : E ↦ (poissonKernel s y : ℂ)) L volume) volume :=
    hpt_int.integrable_convolution L hps_int
  have hconv_cont : Continuous (convolution (fun y : E ↦ (poissonKernel t y : ℂ))
      (fun y : E ↦ (poissonKernel s y : ℂ)) L volume) := by
    refine BddAbove.continuous_convolution_right_of_integrable L
      ⟨ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) * s ^ (-(finrank ℝ E : ℝ)),
        forall_mem_range.2 fun y ↦ ?_⟩
      hpt_int (Complex.continuous_ofReal.comp (continuous_poissonKernel hs))
    simpa [Complex.norm_real, Real.norm_of_nonneg (poissonKernel_pos hs y).le] using
      poissonKernel_le_onDiag hs y
  have hconv_eq : convolution (fun y : E ↦ (poissonKernel t y : ℂ))
      (fun y : E ↦ (poissonKernel s y : ℂ)) L volume =
      convolution (fun y : E ↦ (poissonKernel t y : ℂ))
        (fun y : E ↦ (poissonKernel s y : ℂ)) (ContinuousLinearMap.lsmul ℂ ℂ) volume := by
    ext z; simp [convolution_def, L]
  have hf_eq : 𝓕 (convolution (fun y : E ↦ (poissonKernel t y : ℂ))
      (fun y : E ↦ (poissonKernel s y : ℂ)) L volume) =
      𝓕 (fun y : E ↦ (poissonKernel (t + s) y : ℂ)) := by
    rw [hconv_eq]
    ext ξ
    rw [Real.fourier_smul_convolution_eq hpt_int hps_int]
    simp only [smul_eq_mul, fourier_poissonKernel ht,
      fourier_poissonKernel hs, fourier_poissonKernel (add_pos ht hs),
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hf_int : Integrable (𝓕 (fun y : E ↦ (poissonKernel (t + s) y : ℂ))) volume := by
    rw [show 𝓕 (fun y : E ↦ (poissonKernel (t + s) y : ℂ)) =
        fun ξ : E ↦ ((Real.exp (-(2 * Real.pi * (t + s) * ‖ξ‖))) : ℂ) from
      funext (fourier_poissonKernel (add_pos ht hs))]
    exact (integrable_exp_neg_mul_norm (c := 2 * Real.pi * (t + s)) (by positivity)).ofReal
  have hpt_eq : convolution (fun y : E ↦ (poissonKernel t y : ℂ))
      (fun y : E ↦ (poissonKernel s y : ℂ)) L volume x = (poissonKernel (t + s) x : ℂ) := by
    have h1 := hconv_cont.fourierInv_fourier_eq hconv_int (hf_eq ▸ hf_int)
    have h2 : 𝓕⁻ (𝓕 (fun y : E ↦ (poissonKernel (t + s) y : ℂ))) =
        fun y : E ↦ (poissonKernel (t + s) y : ℂ) :=
      (Complex.continuous_ofReal.comp (continuous_poissonKernel (add_pos ht hs)))
        |>.fourierInv_fourier_eq hpts_int hf_int
    rw [← congrFun h1 x, hf_eq, congrFun h2 x]
  have hconv_re : (convolution (fun y : E ↦ (poissonKernel t y : ℂ))
      (fun y : E ↦ (poissonKernel s y : ℂ)) L volume x).re =
      ∫ y : E, poissonKernel t (x - y) * poissonKernel s y := by
    rw [hconv_eq, convolution_lsmul_swap]
    have h1 : (fun y : E ↦ (poissonKernel t (x - y) : ℂ) • (poissonKernel s y : ℂ)) =
        fun y : E ↦ Complex.ofRealCLM (poissonKernel t (x - y) * poissonKernel s y) := by
      ext y; simp [smul_eq_mul]
    rw [h1, Complex.ofRealCLM.integral_comp_comm
      (integrable_poissonKernel_mul_poissonKernel ht hs x), Complex.ofRealCLM_apply,
      Complex.ofReal_re]
  simpa [hconv_re] using congrArg Complex.re hpt_eq

end SemigroupAndFourier

/-! ### 2. Smoothness, harmonicity, derivative decay bounds, and zero integral of derivatives -/

section KernelDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `poissonKernel` is `C^∞` on the open upper half-space. -/
theorem contDiffOn_poissonKernel :
    ContDiffOn ℝ ⊤ (toUpperHalfSpace (fun (x : E) (t : ℝ) ↦ poissonKernel t x))
      (upperHalfSpaceSet E) := by
  intro z hz
  have hne : z ≠ 0 := fun h0 ↦ by
    have : (0 : ℝ) < z.snd := hz; rw [h0] at this; exact lt_irrefl 0 this
  have hfun : toUpperHalfSpace (fun (x : E) (t : ℝ) ↦ poissonKernel t x) =
      fun w : WithLp 2 (E × ℝ) ↦
        (Real.Gamma (((finrank ℝ E : ℝ) + 1) / 2) *
          Real.pi ^ (-(((finrank ℝ E : ℝ) + 1) / 2))) *
          (WithLp.sndL 2 ℝ E ℝ w * (‖w‖ ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2))) := by
    ext w
    rw [toUpperHalfSpace_apply, poissonKernel_def, WithLp.prod_norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs]
    simp [mul_assoc]
  rw [hfun]
  exact (contDiffAt_const.mul ((WithLp.sndL 2 ℝ E ℝ).contDiff.contDiffAt.mul
    ((contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (by positivity)))).contDiffWithinAt

private lemma spatialFDeriv_poissonKernel_eq (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (fun y : E ↦ poissonKernel t y) x =
      (fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))
        (WithLp.toLp 2 (x, t))).comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inl ℝ E ℝ)) := by
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  have hslice : HasFDerivAt (fun y : E ↦ WithLp.toLp 2 (y, t)) jx x := by
    have h1 := (jx.hasFDerivAt (x := x)).fun_add (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), t)) x)
    rw [show (fun y : E ↦ jx y + WithLp.toLp 2 ((0 : E), t)) = fun y ↦ WithLp.toLp 2 (y, t) from
      funext fun y ↦ withLp_ext (by simp [jx]) (by simp [jx])] at h1
    simpa using h1
  have hdiff := (contDiffOn_poissonKernel.contDiffAt
    ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (x, t) ∈ _ from ht))).differentiableAt (by simp)
  exact (hdiff.hasFDerivAt.comp x hslice).fderiv

private lemma timeDeriv_poissonKernel_eq (x : E) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ poissonKernel s x) t =
      fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))
        (WithLp.toLp 2 (x, t)) (WithLp.toLp 2 ((0 : E), (1 : ℝ))) := by
  let jt : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E ℝ)
  have hslice : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (x, s)) (WithLp.toLp 2 ((0 : E), 1)) t := by
    have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (x, (0 : ℝ))) t).fun_add
      (jt.hasFDerivAt (x := t))).hasDerivAt
    rw [show (fun s : ℝ ↦ WithLp.toLp 2 (x, (0 : ℝ)) + jt s) = fun s ↦ WithLp.toLp 2 (x, s) from
      funext fun s ↦ withLp_ext (by simp [jt]) (by simp [jt])] at h1
    simpa [jt] using h1
  have hdiff := (contDiffOn_poissonKernel.contDiffAt
    ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (x, t) ∈ _ from ht))).differentiableAt (by simp)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t hslice).deriv

omit [InnerProductSpace ℝ E] in
private lemma norm_rpow_le_add_rpow {k : ℝ} (hk : 0 ≤ k) (x : E) {t : ℝ} (ht : 0 < t) :
    ‖WithLp.toLp 2 (x, t)‖ ^ (-k) ≤ (2 : ℝ) ^ (k / 2) * (‖x‖ + t) ^ (-k) := by
  have hsq : (‖x‖ + t) ^ 2 ≤ (Real.sqrt 2 * ‖WithLp.toLp 2 (x, t)‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_of_nonneg ht.le]
    nlinarith [sq_nonneg (‖x‖ - t)]
  have h1 : (Real.sqrt 2)⁻¹ * (‖x‖ + t) ≤ ‖WithLp.toLp 2 (x, t)‖ := by
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr two_pos)]
    exact le_of_sq_le_sq hsq (by positivity)
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), neg_neg, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
  congr 2; ring

variable [FiniteDimensional ℝ E]

private lemma toUpperHalfSpace_poissonKernel_eq (z : WithLp 2 (E × ℝ)) :
    toUpperHalfSpace (fun (x : E) (t : ℝ) ↦ poissonKernel t x) z =
      ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) *
        (⟪WithLp.toLp 2 ((0 : E), (1 : ℝ)), z⟫_ℝ *
          ‖z‖ ^ (-(finrank ℝ (WithLp 2 (E × ℝ)) : ℝ))) := by
  rw [toUpperHalfSpace_apply, poissonKernel_def, finrank_withLp_prod_real,
    ProbabilityTheory.cauchyPoissonConst_def, Real.rpow_neg Real.pi_pos.le, div_eq_mul_inv]
  have hinner : ⟪WithLp.toLp 2 ((0 : E), (1 : ℝ)), z⟫_ℝ = z.snd := by
    rw [WithLp.prod_inner_apply]; simp
  have hnorm_sq : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + z.snd ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hrpow : ‖z‖ ^ (-((finrank ℝ E + 1 : ℕ) : ℝ)) =
      (‖z.fst‖ ^ 2 + z.snd ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) := by
    rw [← hnorm_sq, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
    congr 1; push_cast; ring
  rw [hinner, hrpow]
  ring_nf

/-- `poissonKernel` is harmonic on the punctured space `WithLp 2 (E × ℝ) \ {0}`. -/
theorem harmonicOnNhd_poissonKernel_punctured :
    HarmonicOnNhd (toUpperHalfSpace (fun (x : E) (t : ℝ) ↦ poissonKernel t x))
      {z : WithLp 2 (E × ℝ) | z ≠ 0} := by
  intro z hz
  rw [show toUpperHalfSpace (fun (x : E) (t : ℝ) ↦ poissonKernel t x) =
      ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) • fun w : WithLp 2 (E × ℝ) ↦
        ⟪WithLp.toLp 2 ((0 : E), (1 : ℝ)), w⟫_ℝ * ‖w‖ ^ (-(finrank ℝ (WithLp 2 (E × ℝ)) : ℝ)) from
    funext toUpperHalfSpace_poissonKernel_eq]
  exact (TauCeti.harmonicAt_inner_mul_norm_rpow_neg_finrank (WithLp.toLp 2 ((0 : E), (1 : ℝ))) hz)
    |>.const_smul

/-- `poissonKernel` is harmonic on the open upper half-space. -/
theorem isHarmonicOnUpperHalfSpace_poissonKernel :
    IsHarmonicOnUpperHalfSpace (fun (x : E) (t : ℝ) ↦ poissonKernel t x) :=
  harmonicOnNhd_poissonKernel_punctured.mono fun z hz h0 ↦ by
    have : (0 : ℝ) < z.snd := hz; rw [h0] at this; exact lt_irrefl 0 this

/-- Generic punctured-space harmonic derivative decay: if `u` is harmonic on `{z | z ≠ 0}` with
`‖u z‖ ≤ A ‖z‖^{-k}`, then `‖fderiv ℝ u z‖ ≤ C(E, k) A ‖z‖^{-(k + 1)}`. -/
private lemma norm_fderiv_le_of_harmonic_punctured {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {u : WithLp 2 (E × ℝ) → F} {A k : ℝ}
    (hu : HarmonicOnNhd u {z | z ≠ 0}) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (hbd : ∀ z : WithLp 2 (E × ℝ), z ≠ 0 → ‖u z‖ ≤ A * ‖z‖ ^ (-k))
    {z : WithLp 2 (E × ℝ)} (hz : z ≠ 0) :
    ‖fderiv ℝ u z‖ ≤
      (2 ^ (finrank ℝ E + 1) * ((finrank ℝ E : ℝ) + 1) * 4 * (2 : ℝ) ^ k * A) *
        ‖z‖ ^ (-(k + 1)) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set ρ : ℝ := ‖z‖ / 4
  have hsub : ball z (2 * ρ) ⊆ {w : WithLp 2 (E × ℝ) | w ≠ 0} := fun w hw h0 ↦ by
    rw [mem_ball, dist_eq_norm, h0, zero_sub, norm_neg] at hw; dsimp [ρ] at hw; linarith
  have hM : ∀ w ∈ ball z (2 * ρ), ‖u w‖ ≤ A * ((2 : ℝ) ^ k * ‖z‖ ^ (-k)) := fun w hw ↦ by
    have hw_norm : ‖z‖ / 2 ≤ ‖w‖ := by
      rw [mem_ball, dist_eq_norm] at hw
      have := norm_le_norm_sub_add z w; rw [norm_sub_rev] at this; dsimp [ρ] at hw; linarith
    refine (hbd w (hsub hw)).trans (mul_le_mul_of_nonneg_left ?_ hA)
    calc ‖w‖ ^ (-k) ≤ (‖z‖ / 2) ^ (-k) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hw_norm (by linarith)
      _ = (2 : ℝ) ^ k * ‖z‖ ^ (-k) := by
          rw [div_eq_mul_inv, Real.mul_rpow hz0.le (by positivity), Real.inv_rpow zero_le_two,
            ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
  have h := (hu.mono hsub).norm_fderiv_le_of_norm_le hM (by positivity : 0 < ρ)
  rw [finrank_withLp_prod_real] at h
  refine h.trans_eq ?_
  have hpow : ‖z‖ ^ (-k) / ‖z‖ = ‖z‖ ^ (-(k + 1)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hz0]; congr 1; ring
  dsimp only [ρ]; push_cast
  calc 2 ^ (finrank ℝ E + 1) * ((finrank ℝ E : ℝ) + 1) / (‖z‖ / 4) *
        (A * ((2 : ℝ) ^ k * ‖z‖ ^ (-k)))
    _ = 2 ^ (finrank ℝ E + 1) * ((finrank ℝ E : ℝ) + 1) * 4 * (2 : ℝ) ^ k * A *
          (‖z‖ ^ (-k) / ‖z‖) := by ring
    _ = _ := by rw [hpow]

private lemma norm_poissonKernel_le_norm_rpow (z : WithLp 2 (E × ℝ)) (hz : z ≠ 0) :
    ‖toUpperHalfSpace (fun (x : E) (t : ℝ) ↦ poissonKernel t x) z‖ ≤
      ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) * ‖z‖ ^ (-(finrank ℝ E : ℝ)) := by
  rw [toUpperHalfSpace_poissonKernel_eq, finrank_withLp_prod_real, norm_mul, norm_mul,
    Real.norm_of_nonneg (ProbabilityTheory.cauchyPoissonConst_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  have hinner : ‖⟪WithLp.toLp 2 ((0 : E), (1 : ℝ)), z⟫_ℝ‖ ≤ ‖z‖ := by
    simpa [WithLp.prod_norm_eq_of_L2] using
      abs_real_inner_le_norm (WithLp.toLp 2 ((0 : E), (1 : ℝ))) z
  have hpow : ‖z‖ * ‖z‖ ^ (-((finrank ℝ E + 1 : ℕ) : ℝ)) = ‖z‖ ^ (-(finrank ℝ E : ℝ)) := by
    rw [mul_comm, ← Real.rpow_add_one (norm_pos_iff.mpr hz).ne']; congr 1; push_cast; ring
  rw [← hpow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hinner (Real.rpow_nonneg (norm_nonneg z) _))
    (ProbabilityTheory.cauchyPoissonConst_nonneg _)

/-- **First-derivative bound in `(‖x‖ + t)`**: `‖∇_{x, t} P_t(x)‖ ≤ C (‖x‖ + t)^{-(n + 1)}`. -/
theorem exists_norm_fderiv_poissonKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E) {t : ℝ}, 0 < t →
      ‖fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))
        (WithLp.toLp 2 (x, t))‖ ≤ C * (‖x‖ + t) ^ (-((finrank ℝ E : ℝ) + 1)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set C₁ : ℝ := 2 ^ (finrank ℝ E + 1) * (n + 1) * 4 * (2 : ℝ) ^ n *
    ProbabilityTheory.cauchyPoissonConst (finrank ℝ E)
  have hC₁ : 0 < C₁ := by
    dsimp [C₁]; have := ProbabilityTheory.cauchyPoissonConst_pos (finrank ℝ E); positivity
  refine ⟨C₁ * (2 : ℝ) ^ ((n + 1) / 2), by positivity, fun x {t} ht ↦ ?_⟩
  have hz : WithLp.toLp 2 (x, t) ≠ 0 := fun h ↦ ht.ne' (congrArg Prod.snd (congrArg WithLp.ofLp h))
  exact (norm_fderiv_le_of_harmonic_punctured harmonicOnNhd_poissonKernel_punctured
    (ProbabilityTheory.cauchyPoissonConst_nonneg _) (Nat.cast_nonneg _)
    norm_poissonKernel_le_norm_rpow hz).trans
      ((mul_le_mul_of_nonneg_left (norm_rpow_le_add_rpow (by positivity) x ht) hC₁.le).trans_eq
        (by ring))

/-- **Second-derivative bound in `(‖x‖ + t)`**: `‖D²_{x, t} P_t(x)‖ ≤ C (‖x‖ + t)^{-(n + 2)}`. -/
theorem exists_norm_fderiv_fderiv_poissonKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E) {t : ℝ}, 0 < t →
      ‖fderiv ℝ (fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y)))
        (WithLp.toLp 2 (x, t))‖ ≤ C * (‖x‖ + t) ^ (-((finrank ℝ E : ℝ) + 2)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set C₁ : ℝ := 2 ^ (finrank ℝ E + 1) * (n + 1) * 4 * (2 : ℝ) ^ n *
    ProbabilityTheory.cauchyPoissonConst (finrank ℝ E)
  have hC₁ : 0 < C₁ := by
    dsimp [C₁]; have := ProbabilityTheory.cauchyPoissonConst_pos (finrank ℝ E); positivity
  set C₂ : ℝ := 2 ^ (finrank ℝ E + 1) * (n + 1) * 4 * (2 : ℝ) ^ (n + 1) * C₁
  refine ⟨C₂ * (2 : ℝ) ^ ((n + 2) / 2), by positivity, fun x {t} ht ↦ ?_⟩
  set z : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, t)
  have hz : z ≠ 0 := fun h ↦ ht.ne' (congrArg Prod.snd (congrArg WithLp.ofLp h))
  have hgrad_bd : ∀ w : WithLp 2 (E × ℝ), w ≠ 0 →
      ‖gradient (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y)) w‖ ≤
        C₁ * ‖w‖ ^ (-(n + 1)) := fun w hw ↦ by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_harmonic_punctured harmonicOnNhd_poissonKernel_punctured
      (ProbabilityTheory.cauchyPoissonConst_nonneg _) (Nat.cast_nonneg _)
      norm_poissonKernel_le_norm_rpow hw
  have hnorm_eq :
      ‖fderiv ℝ (fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))) z‖ =
        ‖fderiv ℝ (gradient (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))) z‖ := by
    let e := InnerProductSpace.toDual ℝ (WithLp 2 (E × ℝ))
    have hcomp : fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y)) =
        e.toContinuousLinearMap ∘
          gradient (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y)) := by
      ext w v; simp [e, gradient]
    have hdiff : DifferentiableAt ℝ
        (gradient (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))) z :=
      ((harmonicOnNhd_poissonKernel_punctured.gradient z hz).1.differentiableAt (by norm_num))
    rw [hcomp, (e.toContinuousLinearMap.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv]
    refine ContinuousLinearMap.opNorm_eq_of_bounds (norm_nonneg _) (fun v ↦ ?_) (fun N hN h ↦ ?_)
    · simpa [e, LinearIsometryEquiv.norm_map] using
        (fderiv ℝ (gradient (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))) z)
          |>.le_opNorm v
    · exact ContinuousLinearMap.opNorm_le_bound _ hN fun v ↦ by
        simpa [e, LinearIsometryEquiv.norm_map] using h v
  rw [hnorm_eq]
  have hstep := norm_fderiv_le_of_harmonic_punctured harmonicOnNhd_poissonKernel_punctured.gradient
    hC₁.le (by positivity : 0 ≤ n + 1) hgrad_bd hz
  rw [show n + 1 + 1 = n + 2 by ring] at hstep
  exact hstep.trans ((mul_le_mul_of_nonneg_left (norm_rpow_le_add_rpow (by positivity) x ht)
    (by positivity)).trans_eq (by ring))

variable [MeasurableSpace E] [BorelSpace E]

/-- Integrability of `x ↦ (‖x‖ + t)^{-(n + 1)}` for `t > 0`. -/
theorem integrable_norm_add_rpow_neg {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ (‖x‖ + t) ^ (-((finrank ℝ E : ℝ) + 1))) volume := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hjp := TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure E) ht.ne' (lt_add_one n)
  refine hjp.mono'
    (((continuous_norm.add continuous_const).rpow_const fun x ↦
      Or.inl (by positivity : ‖x‖ + t ≠ 0)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    show (‖x‖ + t) ^ (-(n + 1)) = ((‖x‖ + t) ^ 2) ^ (-(n + 1) / 2) by
      rw [← Real.rpow_natCast (‖x‖ + t) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg x]) (by linarith)

/-- Integrability of the full space-time derivative of `poissonKernel` at fixed height `t > 0`. -/
theorem integrable_fderiv_poissonKernel {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦
      fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))
        (WithLp.toLp 2 (x, t))) volume := by
  obtain ⟨C, _, hbd⟩ := exists_norm_fderiv_poissonKernel_le (E := E)
  have hcont : Continuous (fun x : E ↦
      fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))
        (WithLp.toLp 2 (x, t))) :=
    (contDiffOn_poissonKernel.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
      (by simp)).comp_continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)) fun _ ↦ ht
  exact ((integrable_norm_add_rpow_neg ht).const_mul C).mono' hcont.aestronglyMeasurable
    (.of_forall fun x ↦ hbd x ht)

/-- Integrability of the spatial derivative `x ↦ fderiv ℝ (poissonKernel t) x` for `t > 0`. -/
theorem integrable_spatialFDeriv_poissonKernel {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ fderiv ℝ (fun y : E ↦ poissonKernel t y) x) volume := by
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  rw [show (fun x : E ↦ fderiv ℝ (fun y : E ↦ poissonKernel t y) x) =
      fun x ↦ (ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip jx
        (fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))
          (WithLp.toLp 2 (x, t))) from funext fun x ↦ spatialFDeriv_poissonKernel_eq x ht]
  exact ((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip jx).integrable_comp
    (integrable_fderiv_poissonKernel ht)

/-- Integrability of the time derivative `x ↦ ∂_t P_t(x)` for `t > 0`. -/
theorem integrable_timeDeriv_poissonKernel {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ deriv (fun s : ℝ ↦ poissonKernel s x) t) volume := by
  rw [show (fun x : E ↦ deriv (fun s : ℝ ↦ poissonKernel s x) t) =
      fun x ↦ ContinuousLinearMap.apply ℝ ℝ (WithLp.toLp 2 ((0 : E), (1 : ℝ)))
        (fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))
          (WithLp.toLp 2 (x, t))) from funext fun x ↦ timeDeriv_poissonKernel_eq x ht]
  exact (ContinuousLinearMap.apply ℝ ℝ (WithLp.toLp 2 ((0 : E), (1 : ℝ)))).integrable_comp
    (integrable_fderiv_poissonKernel ht)

/-- **Zero integral of the spatial derivative of the Poisson kernel**: `∫ ∇_x P_t(x) dx = 0`. -/
theorem integral_spatialFDeriv_poissonKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : E, fderiv ℝ (fun y : E ↦ poissonKernel t y) x = 0 := by
  have hodd : ∀ x : E, fderiv ℝ (fun y : E ↦ poissonKernel t y) (-x) =
      -fderiv ℝ (fun y : E ↦ poissonKernel t y) x := fun x ↦ by
    have hdiff : DifferentiableAt ℝ (fun y : E ↦ poissonKernel t y) (-x) :=
      show DifferentiableAt ℝ
          (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y) ∘
            fun y : E ↦ WithLp.toLp 2 (y, t)) (-x) from
        ((contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
          (show WithLp.toLp 2 (-x, t) ∈ _ from ht))).differentiableAt (by simp)).comp (-x)
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.differentiableAt.comp
            (-x) (differentiableAt_id.prodMk (differentiableAt_const t)))
    have hcomp := (hdiff.hasFDerivAt.comp x (-ContinuousLinearMap.id ℝ E).hasFDerivAt).fderiv
    rw [show (fun y : E ↦ poissonKernel t y) ∘ (fun y : E ↦ -y) =
        fun y : E ↦ poissonKernel t y from funext (poissonKernel_neg t)] at hcomp
    ext v; simpa using (congrArg (fun L ↦ -(L v)) hcomp).symm
  have hneg : ∫ x : E, fderiv ℝ (fun y : E ↦ poissonKernel t y) x =
      -(∫ x : E, fderiv ℝ (fun y : E ↦ poissonKernel t y) x) := by
    calc ∫ x : E, fderiv ℝ (fun y : E ↦ poissonKernel t y) x
      _ = ∫ x : E, fderiv ℝ (fun y : E ↦ poissonKernel t y) (-x) := (integral_neg_eq_self _ _).symm
      _ = ∫ x : E, -fderiv ℝ (fun y : E ↦ poissonKernel t y) x := by simp_rw [hodd]
      _ = -(∫ x : E, fderiv ℝ (fun y : E ↦ poissonKernel t y) x) := integral_neg _
  ext v
  have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hneg
  simp only [neg_apply, zero_apply] at hv ⊢
  linarith

/-- **Zero integral of the time derivative of the Poisson kernel**: `∫ ∂_t P_t(x) dx = 0`. -/
theorem integral_timeDeriv_poissonKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : E, deriv (fun s : ℝ ↦ poissonKernel s x) t = 0 := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_fderiv_poissonKernel_le (E := E)
  have hderiv : HasDerivAt (fun s : ℝ ↦ ∫ x : E, poissonKernel s x)
      (∫ x : E, deriv (fun τ : ℝ ↦ poissonKernel τ x) t) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x ↦ poissonKernel s x) (F' := fun s x ↦ deriv (fun τ ↦ poissonKernel τ x) s)
      (Metric.ball_mem_nhds t (half_pos ht)) ?_ (integrable_poissonKernel ht)
      (integrable_timeDeriv_poissonKernel ht).aestronglyMeasurable ?_
      ((integrable_norm_add_rpow_neg (half_pos ht)).const_mul C) ?_).2
    · exact eventually_of_mem (Metric.ball_mem_nhds t (half_pos ht)) fun s hs ↦
        (continuous_poissonKernel
          (by rw [mem_ball, Real.dist_eq] at hs; linarith [(abs_lt.mp hs).1])).aestronglyMeasurable
    · refine .of_forall fun x s hs ↦ ?_
      have hs0 : t / 2 < s := by rw [mem_ball, Real.dist_eq] at hs; linarith [(abs_lt.mp hs).1]
      have hs_pos : 0 < s := (half_pos ht).trans hs0
      rw [timeDeriv_poissonKernel_eq x hs_pos]
      have h1 := (fderiv ℝ (toUpperHalfSpace (fun (y : E) (τ : ℝ) ↦ poissonKernel τ y))
        (WithLp.toLp 2 (x, s))).le_opNorm (WithLp.toLp 2 ((0 : E), (1 : ℝ)))
      rw [show ‖WithLp.toLp 2 ((0 : E), (1 : ℝ))‖ = 1 by simp, mul_one] at h1
      exact h1.trans ((hbd x hs_pos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
          (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])) hC.le))
    · refine .of_forall fun x s hs ↦ ?_
      have hs0 : 0 < s := by rw [mem_ball, Real.dist_eq] at hs; linarith [(abs_lt.mp hs).1]
      exact (show DifferentiableAt ℝ (toUpperHalfSpace (fun (y : E) (τ : ℝ) ↦ poissonKernel τ y) ∘
          fun τ : ℝ ↦ WithLp.toLp 2 (x, τ)) s from
        ((contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
          (show WithLp.toLp 2 (x, s) ∈ _ from hs0))).differentiableAt (by simp)).comp s
            ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.differentiableAt.comp s
              ((differentiableAt_const x).prodMk differentiableAt_id))).hasDerivAt
  have hconst : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 t] fun s : ℝ ↦ ∫ x : E, poissonKernel s x :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (integral_poissonKernel hs).symm
  exact (hderiv.congr_of_eventuallyEq hconst).unique (hasDerivAt_const t (1 : ℝ))

/-- **Zero integral of the full space-time derivative of `poissonKernel`**:
`∫ x, D_{x, t} P_t(x) dx = 0`. -/
theorem integral_fderiv_poissonKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : E, fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))
      (WithLp.toLp 2 (x, t)) = 0 := by
  ext v
  rw [ContinuousLinearMap.integral_apply (integrable_fderiv_poissonKernel ht) v, zero_apply]
  have hv : v = WithLp.toLp 2 (v.fst, (0 : ℝ)) + v.snd • WithLp.toLp 2 ((0 : E), (1 : ℝ)) :=
    withLp_ext (by simp) (by simp)
  have hsplit : (fun x : E ↦ fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))
        (WithLp.toLp 2 (x, t)) v) =
      fun x : E ↦ fderiv ℝ (fun y : E ↦ poissonKernel t y) x v.fst +
        v.snd * deriv (fun s : ℝ ↦ poissonKernel s x) t := by
    ext x
    conv_lhs => rw [hv]
    rw [map_add, map_smul, smul_eq_mul, ← timeDeriv_poissonKernel_eq x ht,
      spatialFDeriv_poissonKernel_eq x ht]
    rfl
  have h1 : Integrable (fun x : E ↦ fderiv ℝ (fun y : E ↦ poissonKernel t y) x v.fst) volume :=
    (ContinuousLinearMap.apply ℝ ℝ v.fst).integrable_comp
      (integrable_spatialFDeriv_poissonKernel ht)
  rw [hsplit, integral_add h1 ((integrable_timeDeriv_poissonKernel ht).const_mul v.snd),
    ← ContinuousLinearMap.integral_apply (integrable_spatialFDeriv_poissonKernel ht) v.fst,
    integral_spatialFDeriv_poissonKernel ht, integral_const_mul,
    integral_timeDeriv_poissonKernel ht, zero_apply, mul_zero, add_zero]

end KernelDerivatives

end MeasureTheory
