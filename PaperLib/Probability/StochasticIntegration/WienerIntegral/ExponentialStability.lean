module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian

import TauCeti.Probability.Independence.CondExp

/-!
# Exponential Doléans–Dade Moments, Stability, and Orthogonal Conditional Projection

This module develops `L^q` moment formulas, exponential Doléans–Dade integrability and moment
identities, Hölder-based `L^q` stability bounds, and an orthogonal conditional-expectation
projection identity for the deterministic Paley–Wiener–Zygmund integral
`IsPreBrownianReal.wienerIntegralL2`:

1. **Standard Gaussian `L^q` constants and Wiener-integral `L^q` norms**:
   `stdGaussianLpConst q = (stdGaussianAbsMoment q) ^ (1 / q)`, its Gamma-function formula,
   positivity, specialization `stdGaussianLpConst 2 = 1`, finite `L^q` membership
   `IsPreBrownianReal.memLp_wienerIntegralL2` (`q ≠ ⊤`), and exact norm identity
   `IsPreBrownianReal.eLpNorm_toReal_wienerIntegralL2_eq`.
2. **Exponential Doléans–Dade moments**: for every `c : ℝ` and `f : Lp ℝ 2 (timeMeasure T)`,
   `ω ↦ exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)` belongs to `L^q(P)` for all
   `q ≠ ⊤`, satisfies the exact real-power moment identity
   `∫ ω, (exp (c * I(f) ω - c ^ 2 * ‖f‖ ^ 2 / 2)) ^ r ∂P = exp ((r ^ 2 - r) * c ^ 2 * ‖f‖ ^ 2 / 2)`,
   has `L^q(P)` norm `exp ((q - 1) * c ^ 2 * ‖f‖ ^ 2 / 2)` for `q > 0`, and has expectation `1`.
3. **Exponential stability estimates**: using the mean-value bound for `Real.exp`, Hölder's
   inequality for `HolderTriple (ENNReal.ofReal q₁) (ENNReal.ofReal q₂) (ENNReal.ofReal q)`, and
   the triangle inequality, `IsPreBrownianReal.eLpNorm_exp_wienerIntegralL2_sub_exp_le` and its
   bounded-integrand specialization
   `IsPreBrownianReal.eLpNorm_exp_wienerIntegralL2_sub_exp_le_of_bdd` establish quantitative local
   Lipschitz continuity of the exponential Doléans–Dade map in `‖f - g‖`.
4. **Orthogonal conditional expectation and witness**: when `⟪f, g⟫_ℝ = 0`,
   `IsPreBrownianReal.condExp_exp_wienerIntegralL2_sub_half_norm_sq` computes the conditional
   expectation of the exponential of `f + g` given `hB.wienerIntegralL2 T f`, and
   `exists_wienerIntegralL2_exp_stability_and_condExp_witness` exhibits a nontrivial witness on
   `stdWienerInfinitePi`.

## Main declarations

* `ProbabilityTheory.stdGaussianLpConst`, `ProbabilityTheory.stdGaussianLpConst_def`,
  `ProbabilityTheory.stdGaussianLpConst_eq_sqrt_two_mul_gamma`,
  `ProbabilityTheory.stdGaussianLpConst_nonneg`, `ProbabilityTheory.stdGaussianLpConst_pos`,
  `ProbabilityTheory.stdGaussianLpConst_two`, `ProbabilityTheory.memLp_timeMeasure_of_bdd`,
  `ProbabilityTheory.norm_lp_le_sqrt_time_mul_of_ae_le`.
* `ProbabilityTheory.IsPreBrownianReal.memLp_wienerIntegralL2`,
  `ProbabilityTheory.IsPreBrownianReal.eLpNorm_toReal_wienerIntegralL2_eq`.
* `ProbabilityTheory.IsPreBrownianReal.memLp_exp_wienerIntegralL2_sub_half_norm_sq`,
  `ProbabilityTheory.IsPreBrownianReal.integral_rpow_exp_wienerIntegralL2_sub_half_norm_sq`,
  `ProbabilityTheory.IsPreBrownianReal.eLpNorm_toReal_exp_wienerIntegralL2_sub_half_norm_sq`,
  `ProbabilityTheory.IsPreBrownianReal.integral_exp_wienerIntegralL2_sub_half_norm_sq`.
* `ProbabilityTheory.IsPreBrownianReal.eLpNorm_exp_wienerIntegralL2_sub_exp_le`,
  `ProbabilityTheory.IsPreBrownianReal.eLpNorm_exp_wienerIntegralL2_sub_exp_le_of_bdd`.
* `ProbabilityTheory.IsPreBrownianReal.condExp_exp_wienerIntegralL2_sub_half_norm_sq`,
  `ProbabilityTheory.exists_wienerIntegralL2_exp_stability_and_condExp_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Standard Gaussian `L^q` constants and elementary bounds -/

section ConstantsAndHelpers

/-- The `q`-th root of the `q`-th absolute moment of a standard normal random variable:
`(𝔼 |Z|^q)^(1 / q)` for `Z ∼ N(0, 1)`. -/
def stdGaussianLpConst (q : ℝ) : ℝ :=
  (stdGaussianAbsMoment q) ^ (1 / q)

/-- Unfolding formula for `stdGaussianLpConst`. -/
theorem stdGaussianLpConst_def (q : ℝ) :
    stdGaussianLpConst q = (stdGaussianAbsMoment q) ^ (1 / q) := by
  rfl

/-- Closed-form Gamma representation of `stdGaussianLpConst q` for `q > 0`:
`stdGaussianLpConst q = √2 * (Γ((q + 1) / 2) / √π) ^ (1 / q)`. -/
theorem stdGaussianLpConst_eq_sqrt_two_mul_gamma {q : ℝ} (hq : 0 < q) :
    stdGaussianLpConst q = √2 * (Real.Gamma ((q + 1) / 2) / √Real.pi) ^ (1 / q) := by
  rw [stdGaussianLpConst_def, stdGaussianAbsMoment_eq_gamma (by linarith)]
  have hmul : (2 : ℝ) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / √Real.pi =
      (2 : ℝ) ^ (q / 2) * (Real.Gamma ((q + 1) / 2) / √Real.pi) := by
    ring
  rw [hmul, Real.mul_rpow (by positivity)
    (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.sqrt_nonneg _)),
    ← Real.rpow_mul zero_le_two]
  have hpow : (q / 2) * (1 / q) = 1 / 2 := by
    field_simp [hq.ne']
  rw [hpow, ← Real.sqrt_eq_rpow]

/-- `stdGaussianLpConst q` is nonnegative for every `q : ℝ`. -/
theorem stdGaussianLpConst_nonneg (q : ℝ) : 0 ≤ stdGaussianLpConst q :=
  Real.rpow_nonneg (stdGaussianAbsMoment_nonneg q) (1 / q)

/-- `stdGaussianLpConst q` is strictly positive for every `q > 0`. -/
theorem stdGaussianLpConst_pos {q : ℝ} (hq : 0 < q) : 0 < stdGaussianLpConst q :=
  Real.rpow_pos_of_pos (stdGaussianAbsMoment_pos (by linarith)) (1 / q)

/-- At `q = 2`, `stdGaussianLpConst 2 = 1`. -/
@[simp]
theorem stdGaussianLpConst_two : stdGaussianLpConst 2 = 1 := by
  rw [stdGaussianLpConst_def, stdGaussianAbsMoment_two, Real.one_rpow]

/-- Pointwise mean-value difference bound for the real exponential function:
`|exp a - exp b| ≤ (exp a + exp b) * |a - b|`. -/
private theorem abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ (Real.exp a + Real.exp b) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp a), add_comm (Real.exp a), abs_sub_comm a]
    exact this b a (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
    Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
  have hdiff : Real.exp b - Real.exp a = Real.exp ξ * (b - a) := by
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hξ_slope
    exact hξ_slope.symm
  rw [abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
    abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hlt.le), hdiff]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hlt.le)
  exact (Real.exp_le_exp.mpr hξ_mem.2.le).trans (le_add_of_nonneg_left (Real.exp_pos a).le)

/-- Any `timeMeasure T`-a.e. strongly measurable function bounded a.e. in absolute value by `M`
belongs to `L^p(timeMeasure T)` for every `p : ℝ≥0∞`. -/
theorem memLp_timeMeasure_of_bdd (T : ℝ≥0) {φ : ℝ≥0 → ℝ}
    (hφ : AEStronglyMeasurable φ (timeMeasure T)) {M : ℝ}
    (hM : ∀ᵐ s ∂timeMeasure T, |φ s| ≤ M) {p : ℝ≥0∞} :
    MemLp φ p (timeMeasure T) :=
  MemLp.of_bound hφ M (by simpa only [Real.norm_eq_abs] using hM)

/-- If `f ∈ L^2(timeMeasure T)` satisfies `|f s| ≤ M` `timeMeasure T`-a.e., then
`‖f‖ ≤ √T * M`. -/
theorem norm_lp_le_sqrt_time_mul_of_ae_le (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T))
    {M : ℝ} (hM : ∀ᵐ s ∂timeMeasure T, |f s| ≤ M) :
    ‖f‖ ≤ √(T : ℝ) * M := by
  rcases eq_or_ne T 0 with rfl | hT
  · have h0 : eLpNorm (⇑f) 2 (timeMeasure 0) = 0 := by simp [timeMeasure_zero]
    rw [Lp.norm_def, h0, ENNReal.toReal_zero, NNReal.coe_zero, Real.sqrt_zero, zero_mul]
  · have hne : timeMeasure T ≠ 0 := by
      intro h0
      have hu := timeMeasure_univ T
      rw [h0, FunLike.coe_zero, Pi.zero_apply] at hu
      exact hT (NNReal.coe_injective (by simpa using hu.symm))
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨s, hs⟩ := (ae_neBot.mpr hne).nonempty_of_mem hM
      exact (abs_nonneg _).trans hs
    rw [Lp.norm_def]
    have hle := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable f)
      (by simpa only [Real.norm_eq_abs] using hM)
    have hrhs : (timeMeasure T Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M =
        ENNReal.ofReal (√(T : ℝ) * M) := by
      rw [timeMeasure_univ, ENNReal.toReal_ofNat, ← one_div,
        ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg T.coe_nonneg (by positivity),
        ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    rw [hrhs] at hle
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.sqrt_nonneg _) hM_nonneg) hle

end ConstantsAndHelpers

namespace IsPreBrownianReal

/-! ### `L^q` norms and exponential Doléans–Dade moments of `wienerIntegralL2` -/

section ExponentialMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Every deterministic Wiener integral `hB.wienerIntegralL2 T f` belongs to `L^q(P)` for every
finite exponent `q ≠ ⊤`. -/
theorem memLp_wienerIntegralL2 (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    MemLp (hB.wienerIntegralL2 T f) q P :=
  (hB.hasLaw_wienerIntegralL2 T f).memLp (memLp_id_gaussianReal' q hq)

/-- Exact `L^q(P)` norm of a deterministic Wiener integral for `q > 0`:
`(eLpNorm (hB.wienerIntegralL2 T f) (ENNReal.ofReal q) P).toReal = stdGaussianLpConst q * ‖f‖`. -/
theorem eLpNorm_toReal_wienerIntegralL2_eq (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) {q : ℝ} (hq : 0 < q) :
    (eLpNorm (hB.wienerIntegralL2 T f) (ENNReal.ofReal q) P).toReal =
      stdGaussianLpConst q * ‖f‖ := by
  have hX := hB.hasLaw_wienerIntegralL2 T f
  have hmap : gaussianReal 0 (‖f‖₊ ^ 2) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ ‖f‖ * z) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      simp
  have hscaled : eLpNorm (hB.wienerIntegralL2 T f) (ENNReal.ofReal q) P =
      ‖‖f‖‖ₑ * eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal q) (gaussianReal 0 1) := by
    rw [← Function.id_comp (⇑(hB.wienerIntegralL2 T f)),
      ← eLpNorm_map_measure aestronglyMeasurable_id hX.aemeasurable,
      hX.map_eq, hmap, eLpNorm_map_measure aestronglyMeasurable_id (by fun_prop),
      show (id : ℝ → ℝ) ∘ (fun z : ℝ ↦ ‖f‖ * z) = ‖f‖ • (id : ℝ → ℝ) from rfl,
      eLpNorm_const_smul]
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hstd : (eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal q) (gaussianReal 0 1)).toReal =
      stdGaussianLpConst q := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top aestronglyMeasurable_id,
      ENNReal.toReal_ofReal hq.le]
    have hint : Integrable (fun z : ℝ ↦ |z| ^ q) (gaussianReal 0 1) :=
      integrable_abs_rpow_gaussianReal 1 hq.le
    have hlint := ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun z ↦ Real.rpow_nonneg (abs_nonneg z) q)
    have hcongr : (∫⁻ z : ℝ, ‖(id : ℝ → ℝ) z‖ₑ ^ q ∂gaussianReal 0 1) =
        ENNReal.ofReal (∫ z : ℝ, |z| ^ q ∂gaussianReal 0 1) := by
      rw [hlint]
      refine lintegral_congr fun z ↦ ?_
      rw [id_eq, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg z) hq.le]
    rw [hcongr,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun z ↦ by positivity) (by positivity),
      ENNReal.toReal_ofReal (by positivity), stdGaussianLpConst_def, stdGaussianAbsMoment_def]
  rw [hscaled, ENNReal.toReal_mul, toReal_eNorm, norm_norm, hstd, mul_comm]

/-- For every `c : ℝ`, `f : Lp ℝ 2 (timeMeasure T)`, and finite exponent `q ≠ ⊤`, the Doléans–Dade
exponential `ω ↦ exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)` belongs to
`L^q(P)`. -/
theorem memLp_exp_wienerIntegralL2_sub_half_norm_sq (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (c : ℝ) (f : Lp ℝ 2 (timeMeasure T)) {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    MemLp (fun ω ↦ Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)) q P := by
  have hX := hB.hasLaw_wienerIntegralL2 T f
  have hcont : Continuous fun x : ℝ ↦ Real.exp (c * x - c ^ 2 * ‖f‖ ^ 2 / 2) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)) P :=
    hcont.aestronglyMeasurable.comp_aemeasurable hX.aemeasurable
  rcases eq_or_ne q 0 with rfl | hq0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr hmeas
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hq hmeas]
  have hint_exp : Integrable (fun ω ↦ Real.exp ((q.toReal * c) * hB.wienerIntegralL2 T f ω)) P :=
    hX.integrable_comp (integrable_exp_mul_gaussianReal (q.toReal * c))
  have hint_pow : Integrable
      (fun ω ↦ (Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)) ^ q.toReal) P := by
    have heq : (fun ω ↦
        (Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)) ^ q.toReal) =
        fun ω ↦ Real.exp (-(q.toReal * c ^ 2 * ‖f‖ ^ 2 / 2)) *
          Real.exp ((q.toReal * c) * hB.wienerIntegralL2 T f ω) := by
      ext ω
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact hint_exp.const_mul _
  have hlint := ofReal_integral_eq_lintegral_ofReal hint_pow
    (.of_forall fun ω ↦ Real.rpow_nonneg (Real.exp_pos _).le _)
  have hcongr : (∫⁻ ω,
      ‖Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)‖ₑ ^ q.toReal ∂P) =
      ENNReal.ofReal
        (∫ ω, (Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)) ^ q.toReal ∂P) := by
    rw [hlint]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq_pos.le]
  rw [hcongr]
  exact ENNReal.ofReal_lt_top

/-- Exact real-power exponential moment identity for `hB.wienerIntegralL2 T f`: for all `c r : ℝ`,
`∫ ω, (exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)) ^ r ∂P` equals
`exp ((r ^ 2 - r) * c ^ 2 * ‖f‖ ^ 2 / 2)`. -/
theorem integral_rpow_exp_wienerIntegralL2_sub_half_norm_sq (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) (c r : ℝ) (f : Lp ℝ 2 (timeMeasure T)) :
    ∫ ω, (Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)) ^ r ∂P =
      Real.exp ((r ^ 2 - r) * c ^ 2 * ‖f‖ ^ 2 / 2) := by
  have hX := hB.hasLaw_wienerIntegralL2 T f
  have heq : (fun ω ↦
      (Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)) ^ r) =
      fun ω ↦ Real.exp (-(r * c ^ 2 * ‖f‖ ^ 2 / 2)) *
        Real.exp ((r * c) * hB.wienerIntegralL2 T f ω) := by
    ext ω
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_const_mul]
  change Real.exp (-(r * c ^ 2 * ‖f‖ ^ 2 / 2)) * mgf (hB.wienerIntegralL2 T f) P (r * c) = _
  rw [mgf_gaussianReal hX (r * c), ← Real.exp_add]
  congr 1
  simp only [NNReal.coe_pow, coe_nnNorm]
  ring

/-- Exact `L^q(P)` norm of the Doléans–Dade exponential for `q > 0`:
`(eLpNorm (fun ω ↦ exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2))`
`  (ENNReal.ofReal q) P).toReal = exp ((q - 1) * c ^ 2 * ‖f‖ ^ 2 / 2)`. -/
theorem eLpNorm_toReal_exp_wienerIntegralL2_sub_half_norm_sq (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) (c : ℝ) (f : Lp ℝ 2 (timeMeasure T)) {q : ℝ} (hq : 0 < q) :
    (eLpNorm (fun ω ↦ Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2))
        (ENNReal.ofReal q) P).toReal =
      Real.exp ((q - 1) * c ^ 2 * ‖f‖ ^ 2 / 2) := by
  have hX := hB.hasLaw_wienerIntegralL2 T f
  have hcont : Continuous fun x : ℝ ↦ Real.exp (c * x - c ^ 2 * ‖f‖ ^ 2 / 2) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)) P :=
    hcont.aestronglyMeasurable.comp_aemeasurable hX.aemeasurable
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmeas, ENNReal.toReal_ofReal hq.le]
  have hint_pow : Integrable
      (fun ω ↦ (Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)) ^ q) P := by
    have heq : (fun ω ↦
        (Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)) ^ q) =
        fun ω ↦ Real.exp (-(q * c ^ 2 * ‖f‖ ^ 2 / 2)) *
          Real.exp ((q * c) * hB.wienerIntegralL2 T f ω) := by
      ext ω
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact (hX.integrable_comp (integrable_exp_mul_gaussianReal (q * c))).const_mul _
  have hlint := ofReal_integral_eq_lintegral_ofReal hint_pow
    (.of_forall fun ω ↦ Real.rpow_nonneg (Real.exp_pos _).le _)
  have hcongr : (∫⁻ ω,
      ‖Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)‖ₑ ^ q ∂P) =
      ENNReal.ofReal
        (∫ ω, (Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)) ^ q ∂P) := by
    rw [hlint]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le]
  rw [hcongr, hB.integral_rpow_exp_wienerIntegralL2_sub_half_norm_sq T c q f,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← Real.exp_mul]
  congr 1
  field_simp [hq.ne']

/-- The Doléans–Dade exponential `ω ↦ exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)`
has expectation `1` under `P`. -/
theorem integral_exp_wienerIntegralL2_sub_half_norm_sq (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (c : ℝ) (f : Lp ℝ 2 (timeMeasure T)) :
    ∫ ω, Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2) ∂P = 1 := by
  have h := hB.integral_rpow_exp_wienerIntegralL2_sub_half_norm_sq T c 1 f
  simpa using h

end ExponentialMoments

/-! ### Exponential stability estimates in `L^q(P)` -/

section ExponentialStability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **`L^q(P)` stability of exponential Doléans–Dade martingales**:
under Hölder exponents `q, q₁, q₂ > 0` with `1 ≤ q` and `1 / q₁ + 1 / q₂ = 1 / q`, the `L^q(P)`
norm of the difference of exponential Doléans–Dade functionals is controlled linearly by
`‖f - g‖`. -/
theorem eLpNorm_exp_wienerIntegralL2_sub_exp_le (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (c : ℝ) (f g : Lp ℝ 2 (timeMeasure T)) {q q₁ q₂ : ℝ}
    (hq : 1 ≤ q) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hholder : 1 / q₁ + 1 / q₂ = 1 / q) :
    (eLpNorm (fun ω ↦ Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2) -
        Real.exp (c * hB.wienerIntegralL2 T g ω - c ^ 2 * ‖g‖ ^ 2 / 2))
        (ENNReal.ofReal q) P).toReal ≤
      (Real.exp ((q₁ - 1) * c ^ 2 * ‖f‖ ^ 2 / 2) +
          Real.exp ((q₁ - 1) * c ^ 2 * ‖g‖ ^ 2 / 2)) *
        (|c| * stdGaussianLpConst q₂ + c ^ 2 / 2 * (‖f‖ + ‖g‖)) * ‖f - g‖ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hq₁_gt_one : 1 < q₁ := by
    have hinv : 1 / q₁ < 1 / q := by
      have hpos : 0 < 1 / q₂ := one_div_pos.mpr hq₂
      linarith
    have hq_inv : 1 / q ≤ 1 := div_le_one_of_le₀ hq hq_pos.le
    exact (div_lt_one hq₁).mp (hinv.trans_le hq_inv)
  have hq₂_gt_one : 1 < q₂ := by
    have hinv : 1 / q₂ < 1 / q := by
      have hpos : 0 < 1 / q₁ := one_div_pos.mpr hq₁
      linarith
    have hq_inv : 1 / q ≤ 1 := div_le_one_of_le₀ hq hq_pos.le
    exact (div_lt_one hq₂).mp (hinv.trans_le hq_inv)
  let Ef : Ω → ℝ := fun ω ↦ Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2)
  let Eg : Ω → ℝ := fun ω ↦ Real.exp (c * hB.wienerIntegralL2 T g ω - c ^ 2 * ‖g‖ ^ 2 / 2)
  let Af : Ω → ℝ := fun ω ↦ c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2
  let Ag : Ω → ℝ := fun ω ↦ c * hB.wienerIntegralL2 T g ω - c ^ 2 * ‖g‖ ^ 2 / 2
  have hEf_mem : MemLp Ef (ENNReal.ofReal q₁) P :=
    hB.memLp_exp_wienerIntegralL2_sub_half_norm_sq T c f ENNReal.ofReal_ne_top
  have hEg_mem : MemLp Eg (ENNReal.ofReal q₁) P :=
    hB.memLp_exp_wienerIntegralL2_sub_half_norm_sq T c g ENNReal.ofReal_ne_top
  have hAf_meas : AEStronglyMeasurable Af P :=
    (((Lp.stronglyMeasurable (hB.wienerIntegralL2 T f)).aestronglyMeasurable.const_mul c).sub
      aestronglyMeasurable_const)
  have hAg_meas : AEStronglyMeasurable Ag P :=
    (((Lp.stronglyMeasurable (hB.wienerIntegralL2 T g)).aestronglyMeasurable.const_mul c).sub
      aestronglyMeasurable_const)
  have hdiff_meas : AEStronglyMeasurable (fun ω ↦ Ef ω - Eg ω) P :=
    (hEf_mem.aestronglyMeasurable.sub hEg_mem.aestronglyMeasurable)
  have hmono : eLpNorm (fun ω ↦ Ef ω - Eg ω) (ENNReal.ofReal q) P ≤
      eLpNorm (fun ω ↦ (Ef ω + Eg ω) * (Af ω - Ag ω)) (ENNReal.ofReal q) P := by
    refine eLpNorm_mono_ae hdiff_meas (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (add_pos (Real.exp_pos _) (Real.exp_pos _)).le]
    exact abs_exp_sub_exp_le (Af ω) (Ag ω)
  have hpqr : ENNReal.HolderTriple (ENNReal.ofReal q₁) (ENNReal.ofReal q₂) (ENNReal.ofReal q) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos hq₁, ← ENNReal.ofReal_inv_of_pos hq₂,
      ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_add (inv_nonneg.mpr hq₁.le)
        (inv_nonneg.mpr hq₂.le)]
    congr 1
    simpa only [one_div] using hholder
  have hholder_ineq :
      eLpNorm (fun ω ↦ (Ef ω + Eg ω) * (Af ω - Ag ω)) (ENNReal.ofReal q) P ≤
        (1 : ℝ≥0) * eLpNorm (fun ω ↦ Ef ω + Eg ω) (ENNReal.ofReal q₁) P *
          eLpNorm (fun ω ↦ Af ω - Ag ω) (ENNReal.ofReal q₂) P :=
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun x y : ℝ ↦ x * y) 1 continuous_mul
      (hEf_mem.aestronglyMeasurable.add hEg_mem.aestronglyMeasurable)
      (hAf_meas.sub hAg_meas)
      (.of_forall fun ω ↦ by simp [norm_mul])
  have hsum_exp_mem : MemLp (fun ω ↦ Ef ω + Eg ω) (ENNReal.ofReal q₁) P :=
    hEf_mem.add hEg_mem
  have hAdiff_eq : (fun ω ↦ Af ω - Ag ω) =ᵐ[P]
      fun ω ↦ c * hB.wienerIntegralL2 T (f - g) ω - c ^ 2 * (‖f‖ ^ 2 - ‖g‖ ^ 2) / 2 := by
    have hsub := Lp.coeFn_sub (hB.wienerIntegralL2 T f) (hB.wienerIntegralL2 T g)
    have hlin : hB.wienerIntegralL2 T (f - g) =
        hB.wienerIntegralL2 T f - hB.wienerIntegralL2 T g := map_sub _ f g
    filter_upwards [hsub] with ω hω
    dsimp only [Af, Ag]
    rw [hlin, hω, Pi.sub_apply]
    ring
  have hI_fg_mem : MemLp (fun ω ↦ c * hB.wienerIntegralL2 T (f - g) ω) (ENNReal.ofReal q₂) P :=
    (hB.memLp_wienerIntegralL2 T (f - g) ENNReal.ofReal_ne_top).const_mul c
  have hconst_mem : MemLp (fun _ : Ω ↦ c ^ 2 * (‖f‖ ^ 2 - ‖g‖ ^ 2) / 2) (ENNReal.ofReal q₂) P :=
    memLp_const _
  have hAdiff_mem : MemLp (fun ω ↦ Af ω - Ag ω) (ENNReal.ofReal q₂) P :=
    (hI_fg_mem.sub hconst_mem).ae_eq hAdiff_eq.symm
  have htoReal_prod : (eLpNorm (fun ω ↦ Ef ω - Eg ω) (ENNReal.ofReal q) P).toReal ≤
      (eLpNorm (fun ω ↦ Ef ω + Eg ω) (ENNReal.ofReal q₁) P).toReal *
        (eLpNorm (fun ω ↦ Af ω - Ag ω) (ENNReal.ofReal q₂) P).toReal := by
    have hcomb := hmono.trans hholder_ineq
    simp only [ENNReal.coe_one, one_mul] at hcomb
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hsum_exp_mem.ne hAdiff_mem.ne) hcomb
    rwa [ENNReal.toReal_mul] at hle
  have h1 : (eLpNorm (fun ω ↦ Ef ω + Eg ω) (ENNReal.ofReal q₁) P).toReal ≤
      Real.exp ((q₁ - 1) * c ^ 2 * ‖f‖ ^ 2 / 2) +
        Real.exp ((q₁ - 1) * c ^ 2 * ‖g‖ ^ 2 / 2) := by
    have htri := eLpNorm_add_le (f := Ef) (g := Eg) (μ := P)
      (ENNReal.one_le_ofReal.mpr hq₁_gt_one.le)
    have htri' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hEf_mem.ne, hEg_mem.ne⟩) htri
    rw [ENNReal.toReal_add hEf_mem.ne hEg_mem.ne,
      hB.eLpNorm_toReal_exp_wienerIntegralL2_sub_half_norm_sq T c f hq₁,
      hB.eLpNorm_toReal_exp_wienerIntegralL2_sub_half_norm_sq T c g hq₁] at htri'
    exact htri'
  have h2 : (eLpNorm (fun ω ↦ Af ω - Ag ω) (ENNReal.ofReal q₂) P).toReal ≤
      (|c| * stdGaussianLpConst q₂ + c ^ 2 / 2 * (‖f‖ + ‖g‖)) * ‖f - g‖ := by
    rw [eLpNorm_congr_ae hAdiff_eq]
    have htri := eLpNorm_sub_le (f := fun ω ↦ c * hB.wienerIntegralL2 T (f - g) ω)
      (g := fun _ : Ω ↦ c ^ 2 * (‖f‖ ^ 2 - ‖g‖ ^ 2) / 2) (μ := P)
      (ENNReal.one_le_ofReal.mpr hq₂_gt_one.le)
    have htri' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hI_fg_mem.ne, hconst_mem.ne⟩) htri
    rw [ENNReal.toReal_add hI_fg_mem.ne hconst_mem.ne] at htri'
    have heq_sub : ((fun ω ↦ c * hB.wienerIntegralL2 T (f - g) ω) -
        fun _ : Ω ↦ c ^ 2 * (‖f‖ ^ 2 - ‖g‖ ^ 2) / 2) =
        fun ω ↦ c * hB.wienerIntegralL2 T (f - g) ω - c ^ 2 * (‖f‖ ^ 2 - ‖g‖ ^ 2) / 2 := rfl
    rw [heq_sub] at htri'
    have hterm1 : (eLpNorm (fun ω ↦ c * hB.wienerIntegralL2 T (f - g) ω)
        (ENNReal.ofReal q₂) P).toReal = |c| * stdGaussianLpConst q₂ * ‖f - g‖ := by
      have hsmul : eLpNorm (fun ω ↦ c * hB.wienerIntegralL2 T (f - g) ω) (ENNReal.ofReal q₂) P =
          ‖c‖ₑ * eLpNorm (hB.wienerIntegralL2 T (f - g)) (ENNReal.ofReal q₂) P := by
        rw [show (fun ω ↦ c * hB.wienerIntegralL2 T (f - g) ω) =
          c • ⇑(hB.wienerIntegralL2 T (f - g)) from rfl, eLpNorm_const_smul]
      rw [hsmul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs,
        hB.eLpNorm_toReal_wienerIntegralL2_eq T (f - g) hq₂, mul_assoc]
    have hterm2 : (eLpNorm (fun _ : Ω ↦ c ^ 2 * (‖f‖ ^ 2 - ‖g‖ ^ 2) / 2)
        (ENNReal.ofReal q₂) P).toReal ≤ c ^ 2 / 2 * (‖f‖ + ‖g‖) * ‖f - g‖ := by
      have hq₂_ne0 : ENNReal.ofReal q₂ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq₂
      rw [eLpNorm_const _ hq₂_ne0 (IsProbabilityMeasure.ne_zero P), measure_univ,
        ENNReal.one_rpow, mul_one, toReal_eNorm, Real.norm_eq_abs]
      have habs_eq : |c ^ 2 * (‖f‖ ^ 2 - ‖g‖ ^ 2) / 2| =
          c ^ 2 / 2 * ((‖f‖ + ‖g‖) * |‖f‖ - ‖g‖|) := by
        have hsq : ‖f‖ ^ 2 - ‖g‖ ^ 2 = (‖f‖ + ‖g‖) * (‖f‖ - ‖g‖) := by ring
        rw [show c ^ 2 * (‖f‖ ^ 2 - ‖g‖ ^ 2) / 2 = c ^ 2 / 2 * (‖f‖ ^ 2 - ‖g‖ ^ 2) by ring,
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ 2 / 2), hsq, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg f) (norm_nonneg g))]
      rw [habs_eq]
      calc c ^ 2 / 2 * ((‖f‖ + ‖g‖) * |‖f‖ - ‖g‖|)
        _ ≤ c ^ 2 / 2 * ((‖f‖ + ‖g‖) * ‖f - g‖) := by
          gcongr
          exact abs_norm_sub_norm_le f g
        _ = c ^ 2 / 2 * (‖f‖ + ‖g‖) * ‖f - g‖ := by ring
    rw [hterm1] at htri'
    linarith
  calc (eLpNorm (fun ω ↦ Ef ω - Eg ω) (ENNReal.ofReal q) P).toReal
    _ ≤ (eLpNorm (fun ω ↦ Ef ω + Eg ω) (ENNReal.ofReal q₁) P).toReal *
          (eLpNorm (fun ω ↦ Af ω - Ag ω) (ENNReal.ofReal q₂) P).toReal := htoReal_prod
    _ ≤ (Real.exp ((q₁ - 1) * c ^ 2 * ‖f‖ ^ 2 / 2) +
            Real.exp ((q₁ - 1) * c ^ 2 * ‖g‖ ^ 2 / 2)) *
          ((|c| * stdGaussianLpConst q₂ + c ^ 2 / 2 * (‖f‖ + ‖g‖)) * ‖f - g‖) :=
        mul_le_mul h1 h2 ENNReal.toReal_nonneg (by positivity)
    _ = _ := by ring

/-- Bounded-integrand specialization of `eLpNorm_exp_wienerIntegralL2_sub_exp_le`:
when `|f s| ≤ M` and `|g s| ≤ M` `timeMeasure T`-almost everywhere, both `‖f‖` and `‖g‖` are bounded
by `√T * M`, giving a uniform `‖f - g‖`-Lipschitz bound in `L^q(P)`. -/
theorem eLpNorm_exp_wienerIntegralL2_sub_exp_le_of_bdd (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (c : ℝ) (f g : Lp ℝ 2 (timeMeasure T)) {M : ℝ}
    (hfM : ∀ᵐ s ∂timeMeasure T, |f s| ≤ M) (hgM : ∀ᵐ s ∂timeMeasure T, |g s| ≤ M)
    {q q₁ q₂ : ℝ} (hq : 1 ≤ q) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hholder : 1 / q₁ + 1 / q₂ = 1 / q) :
    (eLpNorm (fun ω ↦ Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2) -
        Real.exp (c * hB.wienerIntegralL2 T g ω - c ^ 2 * ‖g‖ ^ 2 / 2))
        (ENNReal.ofReal q) P).toReal ≤
      2 * Real.exp ((q₁ - 1) * c ^ 2 * (T : ℝ) * M ^ 2 / 2) *
        (|c| * stdGaussianLpConst q₂ + c ^ 2 * √(T : ℝ) * M) * ‖f - g‖ := by
  have hf_le : ‖f‖ ≤ √(T : ℝ) * M := norm_lp_le_sqrt_time_mul_of_ae_le T f hfM
  have hg_le : ‖g‖ ≤ √(T : ℝ) * M := norm_lp_le_sqrt_time_mul_of_ae_le T g hgM
  have hf_sq : ‖f‖ ^ 2 ≤ (T : ℝ) * M ^ 2 := by
    calc ‖f‖ ^ 2 ≤ (√(T : ℝ) * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg f) hf_le 2
      _ = (T : ℝ) * M ^ 2 := by rw [mul_pow, Real.sq_sqrt T.coe_nonneg]
  have hg_sq : ‖g‖ ^ 2 ≤ (T : ℝ) * M ^ 2 := by
    calc ‖g‖ ^ 2 ≤ (√(T : ℝ) * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg g) hg_le 2
      _ = (T : ℝ) * M ^ 2 := by rw [mul_pow, Real.sq_sqrt T.coe_nonneg]
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hq₁_gt_one : 1 < q₁ := by
    have hinv : 1 / q₁ < 1 / q := by
      have hpos : 0 < 1 / q₂ := one_div_pos.mpr hq₂
      linarith
    have hq_inv : 1 / q ≤ 1 := div_le_one_of_le₀ hq hq_pos.le
    exact (div_lt_one hq₁).mp (hinv.trans_le hq_inv)
  have hcoeff_nn : 0 ≤ (q₁ - 1) * c ^ 2 / 2 := by
    have hq₁_sub : 0 ≤ q₁ - 1 := sub_nonneg.mpr hq₁_gt_one.le
    positivity
  have hexp_f : Real.exp ((q₁ - 1) * c ^ 2 * ‖f‖ ^ 2 / 2) ≤
      Real.exp ((q₁ - 1) * c ^ 2 * (T : ℝ) * M ^ 2 / 2) := by
    refine Real.exp_le_exp.mpr ?_
    calc (q₁ - 1) * c ^ 2 * ‖f‖ ^ 2 / 2
      _ = ((q₁ - 1) * c ^ 2 / 2) * ‖f‖ ^ 2 := by ring
      _ ≤ ((q₁ - 1) * c ^ 2 / 2) * ((T : ℝ) * M ^ 2) :=
        mul_le_mul_of_nonneg_left hf_sq hcoeff_nn
      _ = (q₁ - 1) * c ^ 2 * (T : ℝ) * M ^ 2 / 2 := by ring
  have hexp_g : Real.exp ((q₁ - 1) * c ^ 2 * ‖g‖ ^ 2 / 2) ≤
      Real.exp ((q₁ - 1) * c ^ 2 * (T : ℝ) * M ^ 2 / 2) := by
    refine Real.exp_le_exp.mpr ?_
    calc (q₁ - 1) * c ^ 2 * ‖g‖ ^ 2 / 2
      _ = ((q₁ - 1) * c ^ 2 / 2) * ‖g‖ ^ 2 := by ring
      _ ≤ ((q₁ - 1) * c ^ 2 / 2) * ((T : ℝ) * M ^ 2) :=
        mul_le_mul_of_nonneg_left hg_sq hcoeff_nn
      _ = (q₁ - 1) * c ^ 2 * (T : ℝ) * M ^ 2 / 2 := by ring
  have hlin_bound : |c| * stdGaussianLpConst q₂ + c ^ 2 / 2 * (‖f‖ + ‖g‖) ≤
      |c| * stdGaussianLpConst q₂ + c ^ 2 * √(T : ℝ) * M := by
    have hfg : ‖f‖ + ‖g‖ ≤ 2 * (√(T : ℝ) * M) := by linarith
    calc |c| * stdGaussianLpConst q₂ + c ^ 2 / 2 * (‖f‖ + ‖g‖)
      _ ≤ |c| * stdGaussianLpConst q₂ + c ^ 2 / 2 * (2 * (√(T : ℝ) * M)) := by gcongr
      _ = |c| * stdGaussianLpConst q₂ + c ^ 2 * √(T : ℝ) * M := by ring
  have hsum_exp : Real.exp ((q₁ - 1) * c ^ 2 * ‖f‖ ^ 2 / 2) +
      Real.exp ((q₁ - 1) * c ^ 2 * ‖g‖ ^ 2 / 2) ≤
      2 * Real.exp ((q₁ - 1) * c ^ 2 * (T : ℝ) * M ^ 2 / 2) := by linarith
  have hbase := hB.eLpNorm_exp_wienerIntegralL2_sub_exp_le T c f g hq hq₁ hq₂ hholder
  refine hbase.trans ?_
  have hprod1 :
      (Real.exp ((q₁ - 1) * c ^ 2 * ‖f‖ ^ 2 / 2) +
          Real.exp ((q₁ - 1) * c ^ 2 * ‖g‖ ^ 2 / 2)) *
        (|c| * stdGaussianLpConst q₂ + c ^ 2 / 2 * (‖f‖ + ‖g‖)) ≤
      2 * Real.exp ((q₁ - 1) * c ^ 2 * (T : ℝ) * M ^ 2 / 2) *
        (|c| * stdGaussianLpConst q₂ + c ^ 2 * √(T : ℝ) * M) :=
    mul_le_mul hsum_exp hlin_bound
      (add_nonneg (mul_nonneg (abs_nonneg c) (stdGaussianLpConst_nonneg q₂))
        (mul_nonneg (by positivity) (add_nonneg (norm_nonneg f) (norm_nonneg g))))
      (by positivity)
  exact mul_le_mul_of_nonneg_right hprod1 (norm_nonneg (f - g))

end ExponentialStability

/-! ### Orthogonal Wiener conditional expectation identity -/

section ConditionalExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Orthogonal Wiener conditional expectation identity**:
if `f` and `g` are orthogonal in `L²(timeMeasure T)` (`⟪f, g⟫_ℝ = 0`), then conditioning the
Doléans–Dade exponential of `f + g` on `σ(hB.wienerIntegralL2 T f)` recovers the Doléans–Dade
exponential of `f` almost surely. -/
theorem condExp_exp_wienerIntegralL2_sub_half_norm_sq (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (c : ℝ) (f g : Lp ℝ 2 (timeMeasure T)) (hfg : ⟪f, g⟫_ℝ = 0) :
    P[fun ω ↦ Real.exp (c * hB.wienerIntegralL2 T (f + g) ω - c ^ 2 * ‖f + g‖ ^ 2 / 2) |
        MeasurableSpace.comap (hB.wienerIntegralL2 T f) inferInstance] =ᵐ[P]
      fun ω ↦ Real.exp (c * hB.wienerIntegralL2 T f ω - c ^ 2 * ‖f‖ ^ 2 / 2) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let If : Lp ℝ 2 P := hB.wienerIntegralL2 T f
  let Ig : Lp ℝ 2 P := hB.wienerIntegralL2 T g
  have hm : MeasurableSpace.comap (⇑If) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (Lp.stronglyMeasurable If).measurable.comap_le
  have hIf_meas : Measurable[MeasurableSpace.comap (⇑If) inferInstance] (⇑If) :=
    comap_measurable (⇑If)
  have hIg_meas : Measurable (⇑Ig) := (Lp.stronglyMeasurable Ig).measurable
  have hindep : Indep (MeasurableSpace.comap (⇑Ig) inferInstance)
      (MeasurableSpace.comap (⇑If) inferInstance) P :=
    (IndepFun_iff_Indep _ _ _).mp ((hB.indepFun_wienerIntegralL2_iff T f g).mpr hfg).symm
  let F : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (c * p.1 - c ^ 2 * ‖f‖ ^ 2 / 2) * Real.exp (c * p.2 - c ^ 2 * ‖g‖ ^ 2 / 2)
  have hF_meas : StronglyMeasurable F := by
    refine Continuous.stronglyMeasurable ?_
    fun_prop
  have hnorm_sq : ‖f + g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, hfg, mul_zero, add_zero]
  have hae_eq :
      (fun ω ↦ Real.exp (c * hB.wienerIntegralL2 T (f + g) ω - c ^ 2 * ‖f + g‖ ^ 2 / 2)) =ᵐ[P]
        fun ω ↦ F (If ω, Ig ω) := by
    have hadd_lp : hB.wienerIntegralL2 T (f + g) = If + Ig := map_add _ f g
    filter_upwards [Lp.coeFn_add If Ig] with ω hω
    dsimp only [F]
    rw [hadd_lp, hω, Pi.add_apply, hnorm_sq, ← Real.exp_add]
    congr 1
    ring
  have hint_fg : Integrable
      (fun ω ↦ Real.exp (c * hB.wienerIntegralL2 T (f + g) ω - c ^ 2 * ‖f + g‖ ^ 2 / 2)) P :=
    (hB.memLp_exp_wienerIntegralL2_sub_half_norm_sq T c (f + g) ENNReal.one_ne_top).integrable
      le_rfl
  have hint_F : Integrable (fun ω ↦ F (If ω, Ig ω)) P :=
    hint_fg.congr hae_eq
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hIf_meas hIg_meas hindep hF_meas hint_F
  refine (condExp_congr_ae hae_eq).trans (hcond.trans (.of_forall fun ω ↦ ?_))
  have hint_map : ∫ y, F (If ω, y) ∂(P.map (⇑Ig)) =
      Real.exp (c * If ω - c ^ 2 * ‖f‖ ^ 2 / 2) *
        ∫ y, Real.exp (c * y - c ^ 2 * ‖g‖ ^ 2 / 2) ∂(P.map (⇑Ig)) := by
    dsimp only [F]
    exact integral_const_mul _ _
  have hint_g : ∫ y, Real.exp (c * y - c ^ 2 * ‖g‖ ^ 2 / 2) ∂(P.map (⇑Ig)) = 1 := by
    have hcont_g : Continuous fun x : ℝ ↦ Real.exp (c * x - c ^ 2 * ‖g‖ ^ 2 / 2) := by fun_prop
    rw [integral_map hIg_meas.aemeasurable hcont_g.aestronglyMeasurable]
    exact hB.integral_exp_wienerIntegralL2_sub_half_norm_sq T c g
  dsimp only
  rw [hint_map, hint_g, mul_one]

end ConditionalExpectation

end IsPreBrownianReal

/-! ### `[Nontrivial]` witness for exponential stability and conditional expectation -/

section Witness

/-- **Active `[Nontrivial]` witness on `stdWienerInfinitePi` over `[0, 2]`**:
on the nontrivial canonical path-sequence space `ℕ → C(unitInterval, ℝ)` carrying standard Brownian
motion `gluedWienerProcess`, the disjoint indicator integrands `f = 1_{(0, 1]}` and
`g = 1_{(1, 2]}` in `Lp ℝ 2 (timeMeasure 2)` satisfy:
1. `0 < ‖f‖`, `0 < ‖g‖`, and `⟪f, g⟫_ℝ = 0`;
2. unit exponential expectation `∫ ω, exp (I(f) ω - ‖f‖ ^ 2 / 2) = 1` and
   `∫ ω, exp (I(f + g) ω - ‖f + g‖ ^ 2 / 2) = 1`;
3. strict positivity `0 < ‖exp (I(f) - ‖f‖^2/2) - exp (I(g) - ‖g‖^2/2)‖_{L^2}` together with
   the explicit `L^2` bounded-integrand stability bound (`q = 2, q₁ = 4, q₂ = 4, M = 1`);
4. the orthogonal conditional expectation identity
   `P[exp (I(f + g) - ‖f + g‖^2/2) | σ(I(f))] =ᵐ exp (I(f) - ‖f‖^2/2)`. -/
theorem exists_wienerIntegralL2_exp_stability_and_condExp_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      ∃ f g : Lp ℝ 2 (timeMeasure 2),
        0 < ‖f‖ ∧ 0 < ‖g‖ ∧ ⟪f, g⟫_ℝ = 0 ∧
        (∫ ω, Real.exp (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 f ω -
            ‖f‖ ^ 2 / 2) ∂stdWienerInfinitePi = 1) ∧
        (∫ ω, Real.exp (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 (f + g) ω -
            ‖f + g‖ ^ 2 / 2) ∂stdWienerInfinitePi = 1) ∧
        0 < (eLpNorm (fun ω ↦
            Real.exp (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 f ω - ‖f‖ ^ 2 / 2) -
            Real.exp (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 g ω - ‖g‖ ^ 2 / 2))
            (ENNReal.ofReal 2) stdWienerInfinitePi).toReal ∧
        (eLpNorm (fun ω ↦
            Real.exp (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 f ω - ‖f‖ ^ 2 / 2) -
            Real.exp (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 g ω - ‖g‖ ^ 2 / 2))
            (ENNReal.ofReal 2) stdWienerInfinitePi).toReal ≤
          2 * Real.exp ((4 - 1) * 1 ^ 2 * (2 : ℝ) * 1 ^ 2 / 2) *
            (|(1 : ℝ)| * stdGaussianLpConst 4 + 1 ^ 2 * √(2 : ℝ) * 1) * ‖f - g‖ ∧
        stdWienerInfinitePi[fun ω ↦
            Real.exp (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 (f + g) ω -
              ‖f + g‖ ^ 2 / 2) |
            MeasurableSpace.comap
              (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 f) inferInstance] =ᵐ[
            stdWienerInfinitePi]
          fun ω ↦ Real.exp (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 f ω -
            ‖f‖ ^ 2 / 2) := by
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) := by
    refine ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1, fun heq ↦ ?_⟩
    have heval := congrFun heq 0
    exact zero_ne_one (DFunLike.congr_fun heval 0)
  refine ⟨hnt, ?_⟩
  have hbdd1 : ∀ᵐ s ∂timeMeasure 2, |(Ioc (0 : ℝ≥0) 1).indicator (fun _ ↦ (1 : ℝ)) s| ≤ 1 := by
    filter_upwards with s
    by_cases hs : s ∈ Ioc (0 : ℝ≥0) 1 <;> simp [hs]
  have hbdd2 : ∀ᵐ s ∂timeMeasure 2, |(Ioc (1 : ℝ≥0) 2).indicator (fun _ ↦ (1 : ℝ)) s| ≤ 1 := by
    filter_upwards with s
    by_cases hs : s ∈ Ioc (1 : ℝ≥0) 2 <;> simp [hs]
  have hmem1 : MemLp ((Ioc (0 : ℝ≥0) 1).indicator (fun _ ↦ (1 : ℝ))) 2 (timeMeasure 2) :=
    memLp_timeMeasure_of_bdd 2
      (aestronglyMeasurable_const.indicator measurableSet_Ioc) hbdd1
  have hmem2 : MemLp ((Ioc (1 : ℝ≥0) 2).indicator (fun _ ↦ (1 : ℝ))) 2 (timeMeasure 2) :=
    memLp_timeMeasure_of_bdd 2
      (aestronglyMeasurable_const.indicator measurableSet_Ioc) hbdd2
  let f : Lp ℝ 2 (timeMeasure 2) := hmem1.toLp _
  let g : Lp ℝ 2 (timeMeasure 2) := hmem2.toLp _
  have hf_ind :
      f = indicatorConstLp 2 (s := Ioc 0 1) measurableSet_Ioc (measure_ne_top _ _) 1 := rfl
  have hg_ind :
      g = indicatorConstLp 2 (s := Ioc 1 2) measurableSet_Ioc (measure_ne_top _ _) 1 := rfl
  have hf_norm : ‖f‖ = 1 := by
    rw [hf_ind, norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [measureReal_def, timeMeasure_Ioc]
  have hg_norm : ‖g‖ = 1 := by
    rw [hg_ind, norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [measureReal_def, timeMeasure_Ioc]
    norm_num
  have hfg_orth : ⟪f, g⟫_ℝ = 0 := by
    have hdisj : Disjoint (Ioc (0 : ℝ≥0) 1) (Ioc 1 2) :=
      Set.disjoint_left.mpr fun s hs1 hs2 ↦ hs2.1.not_ge hs1.2
    rw [hf_ind, hg_ind,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc,
      hdisj.inter_eq, measureReal_empty]
  have hf_ae_bdd : ∀ᵐ s ∂timeMeasure 2, |f s| ≤ 1 := by
    filter_upwards [hmem1.coeFn_toLp, hbdd1] with s hs1 hs2
    rw [hs1]
    exact hs2
  have hg_ae_bdd : ∀ᵐ s ∂timeMeasure 2, |g s| ≤ 1 := by
    filter_upwards [hmem2.coeFn_toLp, hbdd2] with s hs1 hs2
    rw [hs1]
    exact hs2
  let hB := isPreBrownianReal_gluedWienerProcess
  have hstab := hB.eLpNorm_exp_wienerIntegralL2_sub_exp_le_of_bdd 2 1 f g hf_ae_bdd hg_ae_bdd
    (q := 2) (q₁ := 4) (q₂ := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hstab_pos : 0 < (eLpNorm (fun ω ↦
      Real.exp (hB.wienerIntegralL2 2 f ω - ‖f‖ ^ 2 / 2) -
      Real.exp (hB.wienerIntegralL2 2 g ω - ‖g‖ ^ 2 / 2))
      (ENNReal.ofReal 2) stdWienerInfinitePi).toReal := by
    let D : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦
      Real.exp (hB.wienerIntegralL2 2 f ω - ‖f‖ ^ 2 / 2) -
      Real.exp (hB.wienerIntegralL2 2 g ω - ‖g‖ ^ 2 / 2)
    have hmemD : MemLp D (ENNReal.ofReal 2) stdWienerInfinitePi := by
      have hf_exp := hB.memLp_exp_wienerIntegralL2_sub_half_norm_sq 2 1 f
        (q := ENNReal.ofReal 2) ENNReal.ofReal_ne_top
      have hg_exp := hB.memLp_exp_wienerIntegralL2_sub_half_norm_sq 2 1 g
        (q := ENNReal.ofReal 2) ENNReal.ofReal_ne_top
      have hf_exp' : MemLp (fun ω ↦ Real.exp (hB.wienerIntegralL2 2 f ω - ‖f‖ ^ 2 / 2))
          (ENNReal.ofReal 2) stdWienerInfinitePi := by
        simpa only [one_mul, one_pow] using hf_exp
      have hg_exp' : MemLp (fun ω ↦ Real.exp (hB.wienerIntegralL2 2 g ω - ‖g‖ ^ 2 / 2))
          (ENNReal.ofReal 2) stdWienerInfinitePi := by
        simpa only [one_mul, one_pow] using hg_exp
      exact hf_exp'.sub hg_exp'
    refine lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm fun hzero ↦ ?_)
    have heLp0 : eLpNorm D (ENNReal.ofReal 2) stdWienerInfinitePi = 0 := by
      exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right hmemD.ne
    have hD_ae0 : D =ᵐ[stdWienerInfinitePi] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num))).mp heLp0
    have hIf_eq_Ig : hB.wienerIntegralL2 2 f = hB.wienerIntegralL2 2 g := by
      refine Lp.ext ?_
      filter_upwards [hD_ae0] with ω hω
      have hsub0 : Real.exp (hB.wienerIntegralL2 2 f ω - ‖f‖ ^ 2 / 2) =
          Real.exp (hB.wienerIntegralL2 2 g ω - ‖g‖ ^ 2 / 2) := sub_eq_zero.mp hω
      have hlog := Real.exp_injective hsub0
      rw [hf_norm, hg_norm] at hlog
      linarith
    have hfg_eq : f = g := (hB.wienerIntegralL2 2).injective hIf_eq_Ig
    have hinner : ⟪f, f⟫_ℝ = 0 := by
      conv_rhs => rw [← hfg_orth, ← hfg_eq]
    rw [real_inner_self_eq_norm_sq, hf_norm] at hinner
    norm_num at hinner
  refine ⟨f, g, by rw [hf_norm]; norm_num, by rw [hg_norm]; norm_num, hfg_orth, ?_, ?_, hstab_pos,
    ?_, ?_⟩
  · simpa only [one_mul, one_pow] using hB.integral_exp_wienerIntegralL2_sub_half_norm_sq 2 1 f
  · simpa only [one_mul, one_pow] using
      hB.integral_exp_wienerIntegralL2_sub_half_norm_sq 2 1 (f + g)
  · simpa only [one_mul, one_pow, NNReal.coe_ofNat] using hstab
  · simpa only [one_mul, one_pow] using
      hB.condExp_exp_wienerIntegralL2_sub_half_norm_sq 2 1 f g hfg_orth

end Witness

end ProbabilityTheory
