module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Moment Convergence, Continuous Growth Characterization, and $W_2$-Lipschitz Bounds

This module builds on `TauCeti.HasFiniteMoment`, `TauCeti.wassersteinEDist`,
`TauCeti.WassersteinSpace`, and `TauCeti.exists_setLIntegral_edist_rpow_le_of_tendsto_lintegral`:

1. **Integrability and tail bounds under $p$-growth**: monotonicity of `TauCeti.HasFiniteMoment` in
   the exponent, Bochner integrability of functions with polynomial growth
   $\lVert f(y) \rVert \le C (1 + \mathrm{dist}(y, x_0)^q)$ ($0 \le q \le p$), and tail bounds.
2. **Bochner uniform-integrability moment tails**: lifting `TauCeti`'s extended-integral moment tail
   lemmas to real Bochner set integrals under weak plus moment convergence and under $W_p$.
3. **Villani's two-way continuous $p$-growth characterization without `ProperSpace X`**: forward
   convergence $\int f \, d\mu_i \to \int f \, d\mu$ for continuous $f : X \to F$ into any
   finite-dimensional real normed space via continuous radial cutoffs, and the converse inferring
   $W_p(\mu_i, \mu) \to 0$ from convergence on all continuous $p$-growth test functions.
4. **Coupling Cauchy--Schwarz and $W_2$-Lipschitz stability**: quantitative integral difference
   bounds for maps satisfying
   $\lVert f(x) - f(y) \rVert \le L (a + \lVert x \rVert + \lVert y \rVert) \lVert x - y \rVert$ on
   arbitrary second-countable normed spaces.
5. **Non-vacuity and sharpness witnesses on $\mathbb{R}$**: weak plus $W_1$ convergence failing
   $W_2$ and quadratic integral convergence, together with an active $W_2$-Lipschitz witness.

## Main declarations

- `MeasureTheory.hasFiniteMoment_mono_exponent`,
  `MeasureTheory.integrable_dist_rpow_of_hasFiniteMoment`,
  `MeasureTheory.integrable_dist_of_hasFiniteMoment`,
  `MeasureTheory.integrable_of_norm_le_one_add_dist_rpow`,
  `MeasureTheory.integrable_of_lintegral_edist_rpow_ne_top`,
  `MeasureTheory.integrableOn_dist_rpow_of_setLIntegral_ne_top`,
  `MeasureTheory.setIntegral_dist_rpow_eq_toReal_setLIntegral`,
  `MeasureTheory.integral_dist_rpow_eq_toReal_lintegral`,
  `MeasureTheory.norm_integral_le_const_mul_add_integral_dist_rpow`,
  `MeasureTheory.setIntegral_norm_le_two_mul_const_mul_dist_rpow`,
  `MeasureTheory.setIntegral_norm_le_two_mul_const_mul_toReal_setLIntegral`.
- `MeasureTheory.exists_setIntegral_dist_rpow_le_of_tendsto_lintegral`,
  `MeasureTheory.exists_setIntegral_one_add_dist_rpow_le_of_tendsto_lintegral`,
  `MeasureTheory.exists_setIntegral_dist_rpow_le_of_tendsto_wassersteinSpace`,
  `MeasureTheory.exists_setIntegral_one_add_dist_rpow_le_of_tendsto_wassersteinSpace`.
- `PaperLib.OptimalTransport.radialCutoff`,
  `MeasureTheory.tendsto_integral_of_continuous_norm_le_of_tendsto_lintegral`,
  `MeasureTheory.tendsto_lintegral_edist_rpow_of_tendsto_integral_dist_rpow`,
  `MeasureTheory.tendsto_integral_of_continuous_norm_le_of_tendsto_integral_dist_rpow`,
  `MeasureTheory.tendsto_integral_of_tendsto_wassersteinSpace`,
  `MeasureTheory.tendsto_integral_of_tendsto_wassersteinEDist`,
  `MeasureTheory.tendsto_integral_of_tendsto_wassersteinEDist_toReal`,
  `MeasureTheory.tendsto_wassersteinEDist_of_tendsto_integral_dist_rpow`,
  `MeasureTheory.tendsto_wassersteinEDist_of_forall_tendsto_integral_p_growth`,
  `MeasureTheory.tendsto_wassersteinEDist_two_of_forall_tendsto_integral_quad_growth`,
  `MeasureTheory.tendsto_wassersteinSpace_iff_forall_tendsto_integral_p_growth`.
- `MeasureTheory.norm_integral_sub_integral_le_of_isCoupling`,
  `MeasureTheory.norm_integral_sub_integral_le_wassersteinEDist_toReal`,
  `MeasureTheory.norm_integral_sub_integral_le_wassersteinSpace_dist`.
- `MeasureTheory.escapingSqrtProba`, `MeasureTheory.halfSplitInvProba`,
  `MeasureTheory.exists_tendsto_probabilityMeasure_first_moment_not_tendsto_wasserstein_two`,
  `MeasureTheory.exists_tendsto_wassersteinSpace_two_integral_sq_witness`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Integrability and tail bounds under $p$-growth -/

section MomentIntegrability

private theorem ofReal_le_of_le_toReal {p : ℝ≥0∞} {q : ℝ} (hq0 : 0 < q) (hqp : q ≤ p.toReal) :
    ENNReal.ofReal q ≤ p := by
  have hp_top : p ≠ ∞ := fun h ↦ by simp [h] at hqp; linarith
  calc ENNReal.ofReal q ≤ ENNReal.ofReal p.toReal := ENNReal.ofReal_le_ofReal hqp
    _ = p := ENNReal.ofReal_toReal hp_top

/-- A finite measure with finite `p`-moment also has finite `q`-moment for every exponent
`q ≤ p`. -/
theorem hasFiniteMoment_mono_exponent {X : Type*} [MeasurableSpace X] [EDist X] {p q : ℝ≥0∞}
    {μ : Measure X} [IsFiniteMeasure μ] (hq : q ≤ p) (hμ : TauCeti.HasFiniteMoment p μ) :
    TauCeti.HasFiniteMoment q μ := by
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 hμ
  exact TauCeti.hasFiniteMoment_def.2 ⟨x₀, hx₀.mono_exponent hq⟩

variable {X : Type*} [PseudoMetricSpace X]

private theorem set_dist_ge_eq_nndist (x₀ : X) (R : ℝ≥0) :
    {y : X | (R : ℝ) ≤ dist y x₀} = {y : X | R ≤ nndist x₀ y} := by
  ext y
  rw [mem_ofPred_eq, mem_ofPred_eq, dist_comm, dist_nndist, NNReal.coe_le_coe]

private theorem enorm_dist_rpow_eq_edist_rpow {q : ℝ} (hq0 : 0 ≤ q) (x₀ y : X) :
    ‖dist y x₀ ^ q‖ₑ = edist x₀ y ^ q := by
  rw [Real.eNorm_eq_ofReal (by positivity), edist_dist, dist_comm,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq0]

variable [MeasurableSpace X] [OpensMeasurableSpace X]

private theorem measurable_dist_rpow_right (x₀ : X) (q : ℝ) :
    Measurable fun y : X ↦ dist y x₀ ^ q :=
  (continuous_id.dist continuous_const).measurable.pow_const q

/-- If a finite measure `μ` has finite `p`-moment, then `y ↦ dist y x₀ ^ q` is integrable for every
basepoint `x₀` and every exponent `0 ≤ q ≤ p.toReal`. -/
theorem integrable_dist_rpow_of_hasFiniteMoment {p : ℝ≥0∞} {q : ℝ} {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment p μ) (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal)
    (x₀ : X) : Integrable (fun y ↦ dist y x₀ ^ q) μ := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · simpa only [Real.rpow_zero] using integrable_const (1 : ℝ)
  have hmem : MemLp (fun y ↦ dist y x₀) (ENNReal.ofReal q) μ :=
    memLp_dist_iff_memLp_edist.2
      ((hasFiniteMoment_mono_exponent (ofReal_le_of_le_toReal hq_pos hqp) hμ).memLp
        measurable_edist_right.aestronglyMeasurable)
  simpa only [Real.norm_eq_abs, abs_dist, ENNReal.toReal_ofReal hq_pos.le] using
    hmem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq_pos).ne' (by simp)

/-- If a finite measure `μ` has finite `p`-moment with `1 ≤ p`, then `y ↦ dist y x₀` is integrable
for every basepoint `x₀`. -/
theorem integrable_dist_of_hasFiniteMoment {p : ℝ≥0∞} {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) (hp : 1 ≤ p) (x₀ : X) :
    Integrable (fun y ↦ dist y x₀) μ :=
  memLp_one_iff_integrable.1 <| memLp_dist_iff_memLp_edist.2 <|
    (hasFiniteMoment_mono_exponent hp hμ).memLp measurable_edist_right.aestronglyMeasurable

/-- Any `AEStronglyMeasurable` function `f : X → F` satisfying a polynomial bound
`‖f y‖ ≤ C * (1 + dist y x₀ ^ q)` with `0 ≤ q ≤ p.toReal` is Bochner integrable against every
finite measure of finite `p`-moment. -/
theorem integrable_of_norm_le_one_add_dist_rpow {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} {q C : ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal) {x₀ : X}
    {f : X → F} (hf : AEStronglyMeasurable f μ)
    (hbound : ∀ y, ‖f y‖ ≤ C * (1 + dist y x₀ ^ q)) : Integrable f μ :=
  (((integrable_const (1 : ℝ)).add
    (integrable_dist_rpow_of_hasFiniteMoment hμ hq0 hqp x₀)).const_mul C).mono' hf
    (ae_of_all μ hbound)

private theorem integrable_one_add_dist_rpow_of_lintegral_ne_top {p : ℝ≥0∞} {q : ℝ}
    {μ : Measure X} [IsFiniteMeasure μ] {x₀ : X} (hμ : ∫⁻ y, edist x₀ y ^ p.toReal ∂μ ≠ ∞)
    (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal) : Integrable (fun y ↦ 1 + dist y x₀ ^ q) μ := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · simpa only [Real.rpow_zero] using integrable_const ((1 : ℝ) + 1)
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hqp; linarith
  have hp : p ≠ ∞ := fun h ↦ by simp [h] at hqp; linarith
  have hmom := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp x₀ μ).2 hμ
  exact (integrable_const (1 : ℝ)).add
    (integrable_dist_rpow_of_hasFiniteMoment hmom hq_pos.le hqp x₀)

/-- Any `AEStronglyMeasurable` function `f : X → F` with `‖f y‖ ≤ C * (1 + dist y x₀ ^ q)` and
`0 ≤ q ≤ p.toReal` is Bochner integrable against any finite measure satisfying
`∫⁻ y, edist x₀ y ^ p.toReal ∂μ ≠ ∞` (covering `q = 0` even when `p = 0` or `p = ∞`). -/
theorem integrable_of_lintegral_edist_rpow_ne_top {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} {q C : ℝ} {μ : Measure X} [IsFiniteMeasure μ] {x₀ : X}
    (hμ : ∫⁻ y, edist x₀ y ^ p.toReal ∂μ ≠ ∞) (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal)
    {f : X → F} (hf : AEStronglyMeasurable f μ)
    (hbound : ∀ y, ‖f y‖ ≤ C * (1 + dist y x₀ ^ q)) : Integrable f μ :=
  ((integrable_one_add_dist_rpow_of_lintegral_ne_top hμ hq0 hqp).const_mul C).mono' hf
    (ae_of_all μ hbound)

/-- If the extended set integral `∫⁻ y in s, edist x₀ y ^ q ∂μ` is finite for `0 ≤ q`, then
`y ↦ dist y x₀ ^ q` is integrable on `s`. -/
theorem integrableOn_dist_rpow_of_setLIntegral_ne_top {q : ℝ} (hq0 : 0 ≤ q) {μ : Measure X}
    {s : Set X} {x₀ : X} (hs : ∫⁻ y in s, edist x₀ y ^ q ∂μ ≠ ∞) :
    IntegrableOn (fun y ↦ dist y x₀ ^ q) s μ := by
  refine ⟨(measurable_dist_rpow_right x₀ q).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr fun y ↦ enorm_dist_rpow_eq_edist_rpow hq0 x₀ y]
  exact hs.lt_top

/-- On any set `s` with `∫⁻ y in s, edist x₀ y ^ q ∂μ ≠ ∞` and `0 ≤ q`, the real set integral
`∫ y in s, dist y x₀ ^ q ∂μ` equals `(∫⁻ y in s, edist x₀ y ^ q ∂μ).toReal`. -/
theorem setIntegral_dist_rpow_eq_toReal_setLIntegral {q : ℝ} (hq0 : 0 ≤ q) {μ : Measure X}
    {s : Set X} {x₀ : X} (hs : ∫⁻ y in s, edist x₀ y ^ q ∂μ ≠ ∞) :
    ∫ y in s, dist y x₀ ^ q ∂μ = (∫⁻ y in s, edist x₀ y ^ q ∂μ).toReal := by
  have hint := integrableOn_dist_rpow_of_setLIntegral_ne_top hq0 hs
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
    hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq0, edist_dist, dist_comm]

/-- Under `TauCeti.HasFiniteMoment p μ` and `0 ≤ q ≤ p.toReal`, the real `q`-moment
`∫ y, dist y x₀ ^ q ∂μ` equals `(∫⁻ y, edist x₀ y ^ q ∂μ).toReal`. -/
theorem integral_dist_rpow_eq_toReal_lintegral {p : ℝ≥0∞} {q : ℝ} {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment p μ) (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal)
    (x₀ : X) : ∫ y, dist y x₀ ^ q ∂μ = (∫⁻ y, edist x₀ y ^ q ∂μ).toReal := by
  have hint := integrable_dist_rpow_of_hasFiniteMoment hμ hq0 hqp x₀
  have hne : ∫⁻ y, edist x₀ y ^ q ∂μ ≠ ∞ := by
    rw [lintegral_congr fun y ↦ (enorm_dist_rpow_eq_edist_rpow hq0 x₀ y).symm]
    exact hint.hasFiniteIntegral.ne
  simpa only [Measure.restrict_univ] using
    setIntegral_dist_rpow_eq_toReal_setLIntegral hq0 (s := univ)
      (by simpa only [Measure.restrict_univ] using hne)

/-- Quantitative Bochner norm bound for functions of `q`-growth (`0 ≤ q ≤ p.toReal`) against a
finite measure with finite `p`-moment. -/
theorem norm_integral_le_const_mul_add_integral_dist_rpow {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : ℝ≥0∞} {q C : ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal) {x₀ : X}
    {f : X → F} (hf : AEStronglyMeasurable f μ)
    (hbound : ∀ y, ‖f y‖ ≤ C * (1 + dist y x₀ ^ q)) :
    ‖∫ y, f y ∂μ‖ ≤ C * (μ.real univ + ∫ y, dist y x₀ ^ q ∂μ) := by
  have hfi := integrable_of_norm_le_one_add_dist_rpow hμ hq0 hqp hf hbound
  have hdi := integrable_dist_rpow_of_hasFiniteMoment hμ hq0 hqp x₀
  calc ‖∫ y, f y ∂μ‖ ≤ ∫ y, ‖f y‖ ∂μ := norm_integral_le_integral_norm f
    _ ≤ ∫ y, C * (1 + dist y x₀ ^ q) ∂μ :=
        integral_mono hfi.norm (((integrable_const (1 : ℝ)).add hdi).const_mul C) hbound
    _ = C * (μ.real univ + ∫ y, dist y x₀ ^ q ∂μ) := by
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hdi,
          integral_const, smul_eq_mul, mul_one]

/-- Tail set-integral bound on `{y | R ≤ dist y x₀}` for `1 ≤ R` under polynomial `q`-growth. -/
theorem setIntegral_norm_le_two_mul_const_mul_dist_rpow {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} {q C R : ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal) (hR : 1 ≤ R)
    {x₀ : X} {f : X → F} (hf : AEStronglyMeasurable f μ)
    (hbound : ∀ y, ‖f y‖ ≤ C * (1 + dist y x₀ ^ q)) :
    ∫ y in {y | R ≤ dist y x₀}, ‖f y‖ ∂μ ≤
      2 * C * ∫ y in {y | R ≤ dist y x₀}, dist y x₀ ^ q ∂μ := by
  have hfi := integrable_of_norm_le_one_add_dist_rpow hμ hq0 hqp hf hbound
  have hdi := integrable_dist_rpow_of_hasFiniteMoment hμ hq0 hqp x₀
  calc ∫ y in {y | R ≤ dist y x₀}, ‖f y‖ ∂μ
      ≤ ∫ y in {y | R ≤ dist y x₀}, (2 * C) * dist y x₀ ^ q ∂μ := by
        refine setIntegral_mono_on hfi.norm.integrableOn (hdi.integrableOn.const_mul (2 * C))
          (measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable)
          fun y hy ↦ ?_
        have h1 : 1 ≤ dist y x₀ ^ q := by
          simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one (hR.trans hy) hq0
        have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg (f y)).trans (hbound y))
          (by positivity)
        calc ‖f y‖ ≤ C * (1 + dist y x₀ ^ q) := hbound y
          _ ≤ C * (dist y x₀ ^ q + dist y x₀ ^ q) := by gcongr
          _ = 2 * C * dist y x₀ ^ q := by ring
    _ = 2 * C * ∫ y in {y | R ≤ dist y x₀}, dist y x₀ ^ q ∂μ := integral_const_mul _ _

/-- Tail set-integral bound expressed in terms of the extended-valued `edist` tail integral. -/
theorem setIntegral_norm_le_two_mul_const_mul_toReal_setLIntegral {F : Type*}
    [NormedAddCommGroup F] {p : ℝ≥0∞} {q C : ℝ} {R : ℝ≥0} {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal) (hR : 1 ≤ R)
    {x₀ : X} {f : X → F} (hf : AEStronglyMeasurable f μ)
    (hbound : ∀ y, ‖f y‖ ≤ C * (1 + dist y x₀ ^ q)) :
    ∫ y in {y | (R : ℝ) ≤ dist y x₀}, ‖f y‖ ∂μ ≤
      2 * C * (∫⁻ y in {y | R ≤ nndist x₀ y}, edist x₀ y ^ q ∂μ).toReal := by
  have hdi := integrable_dist_rpow_of_hasFiniteMoment hμ hq0 hqp x₀
  have hlt : ∫⁻ y in {y | R ≤ nndist x₀ y}, edist x₀ y ^ q ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hdi.hasFiniteIntegral.ne <| (setLIntegral_le_lintegral _ _).trans_eq
      (lintegral_congr fun y ↦ (enorm_dist_rpow_eq_edist_rpow hq0 x₀ y).symm)
  refine (setIntegral_norm_le_two_mul_const_mul_dist_rpow hμ hq0 hqp
    (show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR) hf hbound).trans_eq ?_
  rw [set_dist_ge_eq_nndist, setIntegral_dist_rpow_eq_toReal_setLIntegral hq0 hlt]

end MomentIntegrability

/-! ### 2. Bochner uniform-integrability tail bounds -/

section BochnerTails

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {p : ℝ≥0∞} {γ : Type*} {L : Filter γ}

/-- Along a weakly convergent family of probability measures whose `p`-moments converge to the
finite `p`-moment of the limit, the real Bochner `p`-moment tails beyond radius `R ≥ 1` are
uniformly small. -/
theorem exists_setIntegral_dist_rpow_le_of_tendsto_lintegral {μs : γ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (h : Tendsto μs L (𝓝 μ)) (x₀ : X)
    (hμ : ∫⁻ y, edist x₀ y ^ p.toReal ∂(μ : Measure X) ≠ ∞)
    (hlim : Tendsto (fun i ↦ ∫⁻ y, edist x₀ y ^ p.toReal ∂(μs i : Measure X)) L
      (𝓝 (∫⁻ y, edist x₀ y ^ p.toReal ∂(μ : Measure X)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ≥0, 1 ≤ R ∧
      ∀ᶠ i in L,
        ∫ y in {y | (R : ℝ) ≤ dist y x₀}, dist y x₀ ^ p.toReal ∂(μs i : Measure X) ≤ ε := by
  obtain ⟨R', hR'⟩ := TauCeti.exists_setLIntegral_edist_rpow_le_of_tendsto_lintegral h x₀ hμ hlim
    (ENNReal.ofReal_pos.2 hε)
  refine ⟨max R' 1, le_max_right _ _, hR'.mono fun i hi ↦ ?_⟩
  have hle : ∫⁻ y in {y | max R' 1 ≤ nndist x₀ y}, edist x₀ y ^ p.toReal ∂(μs i : Measure X) ≤
      ENNReal.ofReal ε :=
    (lintegral_mono_set fun y hy ↦ (le_max_left R' 1).trans hy).trans hi
  rw [set_dist_ge_eq_nndist, setIntegral_dist_rpow_eq_toReal_setLIntegral ENNReal.toReal_nonneg
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)]
  exact ENNReal.toReal_le_of_le_ofReal hε.le hle

/-- Uniformly small Bochner tails for `1 + dist y x₀ ^ q` (`q ≤ p.toReal`) along a weakly
convergent family of probability measures with converging finite `p`-moments. -/
theorem exists_setIntegral_one_add_dist_rpow_le_of_tendsto_lintegral
    {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (h : Tendsto μs L (𝓝 μ)) (x₀ : X)
    (hμ : ∫⁻ y, edist x₀ y ^ p.toReal ∂(μ : Measure X) ≠ ∞)
    (hlim : Tendsto (fun i ↦ ∫⁻ y, edist x₀ y ^ p.toReal ∂(μs i : Measure X)) L
      (𝓝 (∫⁻ y, edist x₀ y ^ p.toReal ∂(μ : Measure X))))
    {q ε : ℝ} (hqp : q ≤ p.toReal) (hε : 0 < ε) :
    ∃ R : ℝ≥0, 1 ≤ R ∧
      ∀ᶠ i in L,
        ∫ y in {y | (R : ℝ) ≤ dist y x₀}, (1 + dist y x₀ ^ q) ∂(μs i : Measure X) ≤ ε := by
  obtain ⟨R', hR'⟩ := TauCeti.exists_setLIntegral_edist_rpow_le_of_tendsto_lintegral h x₀ hμ hlim
    (ENNReal.ofReal_pos.2 (half_pos hε))
  refine ⟨max R' 1, le_max_right _ _, hR'.mono fun i hi ↦ ?_⟩
  set s : Set X := {y : X | ((max R' 1 : ℝ≥0) : ℝ) ≤ dist y x₀}
  have hs_meas : MeasurableSet s :=
    measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable
  have hle : ∫⁻ y in s, edist x₀ y ^ p.toReal ∂(μs i : Measure X) ≤ ENNReal.ofReal (ε / 2) := by
    rw [show s = {y | max R' 1 ≤ nndist x₀ y} from set_dist_ge_eq_nndist x₀ (max R' 1)]
    exact (lintegral_mono_set fun y hy ↦ (le_max_left R' 1).trans hy).trans hi
  have hint_2p : IntegrableOn (fun y ↦ 2 * dist y x₀ ^ p.toReal) s (μs i : Measure X) :=
    (integrableOn_dist_rpow_of_setLIntegral_ne_top ENNReal.toReal_nonneg
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)).const_mul 2
  have hpt : ∀ y ∈ s, 1 + dist y x₀ ^ q ≤ 2 * dist y x₀ ^ p.toReal := fun y hy ↦ by
    have hy1 : 1 ≤ dist y x₀ :=
      (show (1 : ℝ) ≤ (max R' 1 : ℝ≥0) by exact_mod_cast le_max_right R' 1).trans hy
    have h1 : (1 : ℝ) ≤ dist y x₀ ^ p.toReal := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hy1 ENNReal.toReal_nonneg
    have hq : dist y x₀ ^ q ≤ dist y x₀ ^ p.toReal := Real.rpow_le_rpow_of_exponent_le hy1 hqp
    linarith
  have hbound_s : IntegrableOn (fun y ↦ 1 + dist y x₀ ^ q) s (μs i : Measure X) :=
    hint_2p.mono' ((integrable_const (1 : ℝ)).aestronglyMeasurable.add
      (measurable_dist_rpow_right x₀ q).aestronglyMeasurable) <|
      ae_restrict_of_forall_mem hs_meas fun y hy ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hpt y hy
  calc ∫ y in s, (1 + dist y x₀ ^ q) ∂(μs i : Measure X)
      ≤ ∫ y in s, 2 * dist y x₀ ^ p.toReal ∂(μs i : Measure X) :=
        setIntegral_mono_on hbound_s hint_2p hs_meas hpt
    _ = 2 * ∫ y in s, dist y x₀ ^ p.toReal ∂(μs i : Measure X) := integral_const_mul _ _
    _ = 2 * (∫⁻ y in s, edist x₀ y ^ p.toReal ∂(μs i : Measure X)).toReal := by
        rw [setIntegral_dist_rpow_eq_toReal_setLIntegral ENNReal.toReal_nonneg
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)]
    _ ≤ 2 * (ε / 2) := by gcongr; exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hle
    _ = ε := by ring

private theorem lintegral_edist_rpow_ne_top_of_hasFiniteMoment {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) (x₀ : X) :
    ∫⁻ y, edist x₀ y ^ p.toReal ∂μ ≠ ∞ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne p ∞ with rfl | hp
  · simp
  exact (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp x₀ μ).1 hμ

section WassersteinSpaceTails

variable [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] [Fact (1 ≤ p)]

/-- Uniformly small real Bochner `p`-moment tails along a `W_p`-convergent family in
`TauCeti.WassersteinSpace p X`. -/
theorem exists_setIntegral_dist_rpow_le_of_tendsto_wassersteinSpace
    {μs : γ → TauCeti.WassersteinSpace p X} {μ : TauCeti.WassersteinSpace p X}
    (h : Tendsto μs L (𝓝 μ)) (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ≥0, 1 ≤ R ∧
      ∀ᶠ i in L,
        ∫ y in {y | (R : ℝ) ≤ dist y x₀}, dist y x₀ ^ p.toReal
          ∂((μs i : ProbabilityMeasure X) : Measure X) ≤ ε :=
  exists_setIntegral_dist_rpow_le_of_tendsto_lintegral
    ((TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp h) x₀
    (lintegral_edist_rpow_ne_top_of_hasFiniteMoment μ.hasFiniteMoment x₀)
    (((TauCeti.WassersteinSpace.continuous_lintegral_edist_rpow x₀).tendsto μ).comp h) hε

/-- Uniformly small Bochner tails for `1 + dist y x₀ ^ q` (`q ≤ p.toReal`) along a
`W_p`-convergent family in `TauCeti.WassersteinSpace p X`. -/
theorem exists_setIntegral_one_add_dist_rpow_le_of_tendsto_wassersteinSpace
    {μs : γ → TauCeti.WassersteinSpace p X} {μ : TauCeti.WassersteinSpace p X}
    (h : Tendsto μs L (𝓝 μ)) (x₀ : X) {q ε : ℝ} (hqp : q ≤ p.toReal) (hε : 0 < ε) :
    ∃ R : ℝ≥0, 1 ≤ R ∧
      ∀ᶠ i in L,
        ∫ y in {y | (R : ℝ) ≤ dist y x₀}, (1 + dist y x₀ ^ q)
          ∂((μs i : ProbabilityMeasure X) : Measure X) ≤ ε :=
  exists_setIntegral_one_add_dist_rpow_le_of_tendsto_lintegral
    ((TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp h) x₀
    (lintegral_edist_rpow_ne_top_of_hasFiniteMoment μ.hasFiniteMoment x₀)
    (((TauCeti.WassersteinSpace.continuous_lintegral_edist_rpow x₀).tendsto μ).comp h) hqp hε

end WassersteinSpaceTails

end BochnerTails

/-! ### 3. Radial tent cutoff and two-way Villani $p$-growth characterization -/

end MeasureTheory

namespace PaperLib.OptimalTransport

open MeasureTheory

section RadialCutoff

variable {X : Type*} [PseudoMetricSpace X]

/-- Continuous radial tent cutoff `y ↦ max 0 (min 1 (R + 1 - dist y x₀))`, equal to `1` on the
closed ball of radius `R` around `x₀` and `0` outside the open ball of radius `R + 1`. -/
def radialCutoff (x₀ : X) (R : ℝ) (y : X) : ℝ :=
  max 0 (min 1 (R + 1 - dist y x₀))

/-- Definitional equation for `PaperLib.OptimalTransport.radialCutoff`. -/
theorem radialCutoff_def (x₀ : X) (R : ℝ) (y : X) :
    radialCutoff x₀ R y = max 0 (min 1 (R + 1 - dist y x₀)) := by
  rw [radialCutoff]

/-- The radial cutoff `y ↦ radialCutoff x₀ R y` is continuous in `y`. -/
@[fun_prop]
theorem continuous_radialCutoff (x₀ : X) (R : ℝ) : Continuous (radialCutoff x₀ R) := by
  unfold radialCutoff
  exact continuous_const.max (continuous_const.min (continuous_const.sub
    (continuous_id.dist continuous_const)))

/-- The radial cutoff is everywhere nonnegative. -/
theorem radialCutoff_nonneg (x₀ : X) (R : ℝ) (y : X) : 0 ≤ radialCutoff x₀ R y :=
  le_max_left _ _

@[simp, grind =]
theorem radialCutoff_abs (x₀ : X) (R : ℝ) (y : X) :
    |radialCutoff x₀ R y| = radialCutoff x₀ R y :=
  abs_of_nonneg (radialCutoff_nonneg x₀ R y)

/-- The radial cutoff is everywhere at most `1`. -/
theorem radialCutoff_le_one (x₀ : X) (R : ℝ) (y : X) : radialCutoff x₀ R y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- Inside the closed ball of radius `R`, the radial cutoff equals `1`. -/
theorem radialCutoff_eq_one_of_dist_le {x₀ : X} {R : ℝ} {y : X} (hy : dist y x₀ ≤ R) :
    radialCutoff x₀ R y = 1 := by
  rw [radialCutoff_def, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Outside the open ball of radius `R + 1`, the radial cutoff vanishes. -/
theorem radialCutoff_eq_zero_of_le_dist {x₀ : X} {R : ℝ} {y : X} (hy : R + 1 ≤ dist y x₀) :
    radialCutoff x₀ R y = 0 := by
  have hle : min 1 (R + 1 - dist y x₀) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [radialCutoff_def, max_eq_left hle]

/-- At `x₀` with `0 ≤ R`, the radial cutoff equals `1`. -/
@[simp, grind =]
theorem radialCutoff_self_of_nonneg {x₀ : X} {R : ℝ} (hR : 0 ≤ R) :
    radialCutoff x₀ R x₀ = 1 :=
  radialCutoff_eq_one_of_dist_le (by simpa only [dist_self] using hR)

/-- Pointwise remainder estimate for the radial cutoff approximation of `f : X → F`. -/
theorem norm_sub_radialCutoff_smul_le_indicator {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x₀ : X) (R : ℝ) (f : X → F) (y : X) :
    ‖f y - radialCutoff x₀ R y • f y‖ ≤
      {y : X | R ≤ dist y x₀}.indicator (fun y ↦ ‖f y‖) y := by
  by_cases hy : R ≤ dist y x₀
  · have hsub : f y - radialCutoff x₀ R y • f y = (1 - radialCutoff x₀ R y) • f y := by
      rw [sub_smul, one_smul]
    rw [indicator_of_mem (by simpa only [mem_ofPred_eq] using hy), hsub]
    calc ‖(1 - radialCutoff x₀ R y) • f y‖
        = |1 - radialCutoff x₀ R y| * ‖f y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖f y‖ := by
          gcongr
          rw [abs_of_nonneg (sub_nonneg.2 (radialCutoff_le_one x₀ R y))]
          linarith [radialCutoff_nonneg x₀ R y]
      _ = ‖f y‖ := one_mul _
  · rw [indicator_of_notMem (by simpa only [mem_ofPred_eq] using hy)]
    rw [radialCutoff_eq_one_of_dist_le (le_of_not_ge hy), one_smul, sub_self, norm_zero]

/-- Integral error bound between `∫ y, f y ∂μ` and `∫ y, radialCutoff x₀ R y • f y ∂μ`. -/
theorem norm_integral_sub_integral_radialCutoff_smul_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    (x₀ : X) (R : ℝ) {f : X → F} (hfi : Integrable f μ) :
    ‖∫ y, f y ∂μ - ∫ y, radialCutoff x₀ R y • f y ∂μ‖ ≤
      ∫ y in {y | R ≤ dist y x₀}, ‖f y‖ ∂μ := by
  have hcut : Integrable (fun y ↦ radialCutoff x₀ R y • f y) μ := by
    refine hfi.norm.mono' ((continuous_radialCutoff x₀ R).aestronglyMeasurable.smul
      hfi.aestronglyMeasurable) (ae_of_all μ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, radialCutoff_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one x₀ R y)
  have hS : MeasurableSet {y : X | R ≤ dist y x₀} :=
    measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable
  calc ‖∫ y, f y ∂μ - ∫ y, radialCutoff x₀ R y • f y ∂μ‖
      = ‖∫ y, (f y - radialCutoff x₀ R y • f y) ∂μ‖ := by rw [← integral_sub hfi hcut]
    _ ≤ ∫ y, ‖f y - radialCutoff x₀ R y • f y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, {y : X | R ≤ dist y x₀}.indicator (fun y ↦ ‖f y‖) y ∂μ :=
        integral_mono (hfi.sub hcut).norm (hfi.norm.indicator hS)
          (norm_sub_radialCutoff_smul_le_indicator x₀ R f)
    _ = ∫ y in {y | R ≤ dist y x₀}, ‖f y‖ ∂μ := integral_indicator hS

end RadialCutoff

end PaperLib.OptimalTransport

namespace MeasureTheory

section ContinuousGrowthConvergence

section VillaniTheorem

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {p : ℝ≥0∞} {γ : Type*} {L : Filter γ}

private theorem setIntegral_norm_le_of_setIntegral_one_add_le {ν : Measure X}
    [IsFiniteMeasure ν] {x₀ : X} (hν : ∫⁻ y, edist x₀ y ^ p.toReal ∂ν ≠ ∞)
    {q C' R' R δ : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal) (hC' : 0 < C') (hR' : R' ≤ R)
    {f : X → ℝ} (hfi : Integrable f ν) (hbound : ∀ y, ‖f y‖ ≤ C' * (1 + dist y x₀ ^ q))
    (htail : ∫ y in {y | R' ≤ dist y x₀}, (1 + dist y x₀ ^ q) ∂ν ≤ δ) :
    ∫ y in {y | R ≤ dist y x₀}, ‖f y‖ ∂ν ≤ C' * δ := by
  have h1_int : IntegrableOn (fun y ↦ 1 + dist y x₀ ^ q) {y | R' ≤ dist y x₀} ν :=
    (integrable_one_add_dist_rpow_of_lintegral_ne_top hν hq0 hqp).integrableOn
  have hsub : {y : X | R ≤ dist y x₀} ⊆ {y : X | R' ≤ dist y x₀} := fun _ hy ↦ hR'.trans hy
  calc ∫ y in {y | R ≤ dist y x₀}, ‖f y‖ ∂ν
      ≤ ∫ y in {y | R' ≤ dist y x₀}, ‖f y‖ ∂ν :=
        setIntegral_mono_set hfi.norm.integrableOn (ae_of_all _ fun _ ↦ norm_nonneg _)
          hsub.eventuallySubset
    _ ≤ ∫ y in {y | R' ≤ dist y x₀}, C' * (1 + dist y x₀ ^ q) ∂ν :=
        setIntegral_mono_on hfi.norm.integrableOn (h1_int.const_mul C')
          (measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable)
          fun y _ ↦ hbound y
    _ = C' * ∫ y in {y | R' ≤ dist y x₀}, (1 + dist y x₀ ^ q) ∂ν := integral_const_mul _ _
    _ ≤ C' * δ := mul_le_mul_of_nonneg_left htail hC'.le

private theorem tendsto_finset_sum_nhds {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {L : Filter γ} (s : Finset ι) {f : ι → γ → α} {a : ι → α}
    (h : ∀ j ∈ s, Tendsto (f j) L (𝓝 (a j))) :
    Tendsto (fun i ↦ ∑ j ∈ s, f j i) L (𝓝 (∑ j ∈ s, a j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (h j (Finset.mem_insert_self j s)).add
        (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

open PaperLib.OptimalTransport in
private theorem tendsto_integral_of_continuous_norm_le_of_tendsto_lintegral_real
    {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto μs L (𝓝 μ)) (x₀ : X)
    (hμ : ∫⁻ y, edist x₀ y ^ p.toReal ∂(μ : Measure X) ≠ ∞)
    (hlim : Tendsto (fun i ↦ ∫⁻ y, edist x₀ y ^ p.toReal ∂(μs i : Measure X)) L
      (𝓝 (∫⁻ y, edist x₀ y ^ p.toReal ∂(μ : Measure X))))
    {q C : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal) {f : X → ℝ} (hfc : Continuous f)
    (hbound : ∀ y, ‖f y‖ ≤ C * (1 + dist y x₀ ^ q)) :
    Tendsto (fun i ↦ ∫ y, f y ∂(μs i : Measure X)) L (𝓝 (∫ y, f y ∂(μ : Measure X))) := by
  let C' : ℝ := max C 1
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_right C 1)
  have hbound' (y : X) : ‖f y‖ ≤ C' * (1 + dist y x₀ ^ q) :=
    (hbound y).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
  have hfμ := integrable_of_lintegral_edist_rpow_ne_top hμ hq0 hqp hfc.aestronglyMeasurable hbound'
  have hlt_i : ∀ᶠ i in L, ∫⁻ y, edist x₀ y ^ p.toReal ∂(μs i : Measure X) < ∞ :=
    hlim.eventually (gt_mem_nhds hμ.lt_top)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have htol : 0 < ε / (4 * C') := div_pos hε (by positivity)
  have hmul_div : C' * (ε / (4 * C')) = ε / 4 := by field_simp [hC'.ne']
  obtain ⟨R₁, -, hR₁⟩ := exists_setIntegral_one_add_dist_rpow_le_of_tendsto_lintegral
    h x₀ hμ hlim hqp htol
  obtain ⟨R₂, -, hR₂⟩ := exists_setIntegral_one_add_dist_rpow_le_of_tendsto_lintegral
    (L := (⊤ : Filter Unit)) (μs := fun _ ↦ μ) tendsto_const_nhds x₀ hμ tendsto_const_nhds
    hqp htol
  let R : ℝ := max (R₁ : ℝ) (R₂ : ℝ)
  let g : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ radialCutoff x₀ R y * f y)
    ((continuous_radialCutoff x₀ R).mul hfc) (C' * (1 + (R + 1) ^ q)) fun y ↦ by
      by_cases hy : R + 1 ≤ dist y x₀
      · rw [radialCutoff_eq_zero_of_le_dist hy, zero_mul, norm_zero]
        positivity
      · rw [norm_mul, Real.norm_eq_abs, radialCutoff_abs]
        have hlt : dist y x₀ ≤ R + 1 := (lt_of_not_ge hy).le
        calc radialCutoff x₀ R y * ‖f y‖
            ≤ 1 * (C' * (1 + dist y x₀ ^ q)) :=
              mul_le_mul (radialCutoff_le_one x₀ R y) (hbound' y) (norm_nonneg _) zero_le_one
          _ ≤ C' * (1 + (R + 1) ^ q) := by rw [one_mul]; gcongr
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h g).eventually
    (Metric.ball_mem_nhds _ (div_pos hε (by norm_num : (0 : ℝ) < 3)))
  have herr_μ : ‖∫ y, f y ∂(μ : Measure X) - ∫ y, g y ∂(μ : Measure X)‖ ≤ ε / 4 := by
    refine (norm_integral_sub_integral_radialCutoff_smul_le x₀ R hfμ).trans ?_
    have ht := setIntegral_norm_le_of_setIntegral_one_add_le hμ hq0 hqp hC'
      (R' := (R₂ : ℝ)) (R := R) (le_max_right _ _) hfμ hbound' (eventually_top.1 hR₂ ())
    exact ht.trans_eq hmul_div
  filter_upwards [hlt_i, hR₁, hweak] with i hi hR₁_i hweak_i
  have hfi_i := integrable_of_lintegral_edist_rpow_ne_top hi.ne hq0 hqp
    hfc.aestronglyMeasurable hbound'
  have herr_i : ‖∫ y, f y ∂(μs i : Measure X) - ∫ y, g y ∂(μs i : Measure X)‖ ≤ ε / 4 := by
    refine (norm_integral_sub_integral_radialCutoff_smul_le x₀ R hfi_i).trans ?_
    have ht := setIntegral_norm_le_of_setIntegral_one_add_le hi.ne hq0 hqp hC'
      (R' := (R₁ : ℝ)) (R := R) (le_max_left _ _) hfi_i hbound' hR₁_i
    exact ht.trans_eq hmul_div
  have hweak_abs : |∫ y, g y ∂(μs i : Measure X) - ∫ y, g y ∂(μ : Measure X)| < ε / 3 := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hweak_i
  rw [Real.dist_eq]
  have htri : |∫ y, f y ∂(μs i : Measure X) - ∫ y, f y ∂(μ : Measure X)| ≤
      |∫ y, f y ∂(μs i : Measure X) - ∫ y, g y ∂(μs i : Measure X)| +
        |∫ y, g y ∂(μs i : Measure X) - ∫ y, g y ∂(μ : Measure X)| +
        |∫ y, f y ∂(μ : Measure X) - ∫ y, g y ∂(μ : Measure X)| := by
    have hsplit : ∫ y, f y ∂(μs i : Measure X) - ∫ y, f y ∂(μ : Measure X) =
        (∫ y, f y ∂(μs i : Measure X) - ∫ y, g y ∂(μs i : Measure X)) +
          (∫ y, g y ∂(μs i : Measure X) - ∫ y, g y ∂(μ : Measure X)) -
          (∫ y, f y ∂(μ : Measure X) - ∫ y, g y ∂(μ : Measure X)) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [Real.norm_eq_abs] at herr_i herr_μ
  linarith

/-- **Continuous $p$-growth convergence without `ProperSpace X`.** For any finite-dimensional
real normed space `F`, weak convergence `μs → μ` together with finite `p`-moment convergence implies
`∫ y, f y ∂μs i → ∫ y, f y ∂μ` for every continuous `f : X → F` satisfying
`‖f y‖ ≤ C * (1 + dist y x₀ ^ q)` with `0 ≤ q ≤ p.toReal`. -/
theorem tendsto_integral_of_continuous_norm_le_of_tendsto_lintegral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto μs L (𝓝 μ)) (x₀ : X)
    (hμ : ∫⁻ y, edist x₀ y ^ p.toReal ∂(μ : Measure X) ≠ ∞)
    (hlim : Tendsto (fun i ↦ ∫⁻ y, edist x₀ y ^ p.toReal ∂(μs i : Measure X)) L
      (𝓝 (∫⁻ y, edist x₀ y ^ p.toReal ∂(μ : Measure X))))
    {q C : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal) {f : X → F} (hfc : Continuous f)
    (hbound : ∀ y, ‖f y‖ ≤ C * (1 + dist y x₀ ^ q)) :
    Tendsto (fun i ↦ ∫ y, f y ∂(μs i : Measure X)) L (𝓝 (∫ y, f y ∂(μ : Measure X))) := by
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let _ : ProperSpace F := FiniteDimensional.proper ℝ F
  let B := Module.finBasis ℝ F
  let φ : Fin (Module.finrank ℝ F) → F →L[ℝ] ℝ :=
    fun j ↦ (ContinuousLinearMap.proj j).comp B.equivFunL.toContinuousLinearMap
  have hdecomp (y : X) : f y = ∑ j, (φ j (f y)) • B j := by
    simpa only [φ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.proj_apply, Module.Basis.equivFunL_apply] using (B.sum_repr (f y)).symm
  have hcoord (j : Fin (Module.finrank ℝ F)) :
      Tendsto (fun i ↦ ∫ y, φ j (f y) ∂(μs i : Measure X)) L
        (𝓝 (∫ y, φ j (f y) ∂(μ : Measure X))) := by
    refine tendsto_integral_of_continuous_norm_le_of_tendsto_lintegral_real h x₀ hμ hlim hq0 hqp
      (C := ‖φ j‖ * C) ((φ j).continuous.comp hfc) fun y ↦ ?_
    calc ‖φ j (f y)‖ ≤ ‖φ j‖ * ‖f y‖ := (φ j).le_opNorm (f y)
      _ ≤ ‖φ j‖ * (C * (1 + dist y x₀ ^ q)) := mul_le_mul_of_nonneg_left (hbound y) (norm_nonneg _)
      _ = (‖φ j‖ * C) * (1 + dist y x₀ ^ q) := by ring
  have hint_eq (ν : Measure X) [IsFiniteMeasure ν] (hν : ∫⁻ y, edist x₀ y ^ p.toReal ∂ν ≠ ∞) :
      ∫ y, f y ∂ν = ∑ j, (∫ y, φ j (f y) ∂ν) • B j := by
    calc ∫ y, f y ∂ν = ∫ y, ∑ j, φ j (f y) • B j ∂ν := by simp_rw [← hdecomp]
      _ = ∑ j, ∫ y, φ j (f y) • B j ∂ν := integral_finsetSum Finset.univ fun j _ ↦
          integrable_of_lintegral_edist_rpow_ne_top hν hq0 hqp
            (((φ j).continuous.comp hfc).smul continuous_const).aestronglyMeasurable fun y ↦ by
              rw [norm_smul]
              calc ‖φ j (f y)‖ * ‖B j‖ ≤ (‖φ j‖ * ‖f y‖) * ‖B j‖ :=
                    mul_le_mul_of_nonneg_right ((φ j).le_opNorm _) (norm_nonneg _)
                _ ≤ (‖φ j‖ * (C * (1 + dist y x₀ ^ q))) * ‖B j‖ := by gcongr; exact hbound y
                _ = (‖φ j‖ * C * ‖B j‖) * (1 + dist y x₀ ^ q) := by ring
      _ = ∑ j, (∫ y, φ j (f y) ∂ν) • B j :=
          Finset.sum_congr rfl fun j _ ↦ integral_smul_const (fun y ↦ φ j (f y)) (B j)
  have hev : (fun i ↦ ∫ y, f y ∂(μs i : Measure X)) =ᶠ[L]
      (fun i ↦ ∑ j, (∫ y, φ j (f y) ∂(μs i : Measure X)) • B j) :=
    (hlim.eventually (gt_mem_nhds hμ.lt_top)).mono fun i hi ↦ hint_eq _ hi.ne
  rw [hint_eq _ hμ]
  exact (tendsto_finset_sum_nhds Finset.univ fun j _ ↦ (hcoord j).smul_const (B j)).congr' hev.symm

/-- Real-integral convergence of finite `p`-moments along a family of finite-moment laws implies
extended-valued `lintegral` moment convergence. -/
theorem tendsto_lintegral_edist_rpow_of_tendsto_integral_dist_rpow
    {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : TauCeti.HasFiniteMoment p (μ : Measure X))
    (hμs : ∀ᶠ i in L, TauCeti.HasFiniteMoment p (μs i : Measure X)) (x₀ : X)
    (hlim : Tendsto (fun i ↦ ∫ y, dist y x₀ ^ p.toReal ∂(μs i : Measure X)) L
      (𝓝 (∫ y, dist y x₀ ^ p.toReal ∂(μ : Measure X)))) :
    Tendsto (fun i ↦ ∫⁻ y, edist x₀ y ^ p.toReal ∂(μs i : Measure X)) L
      (𝓝 (∫⁻ y, edist x₀ y ^ p.toReal ∂(μ : Measure X))) := by
  have heq_μ : ∫⁻ y, edist x₀ y ^ p.toReal ∂(μ : Measure X) =
      ENNReal.ofReal (∫ y, dist y x₀ ^ p.toReal ∂(μ : Measure X)) := by
    rw [integral_dist_rpow_eq_toReal_lintegral hμ ENNReal.toReal_nonneg le_rfl x₀,
      ENNReal.ofReal_toReal (lintegral_edist_rpow_ne_top_of_hasFiniteMoment hμ x₀)]
  have hev : (fun i ↦ ENNReal.ofReal (∫ y, dist y x₀ ^ p.toReal ∂(μs i : Measure X))) =ᶠ[L]
      (fun i ↦ ∫⁻ y, edist x₀ y ^ p.toReal ∂(μs i : Measure X)) := by
    refine hμs.mono fun i hi ↦ ?_
    dsimp only
    rw [integral_dist_rpow_eq_toReal_lintegral hi ENNReal.toReal_nonneg le_rfl x₀,
      ENNReal.ofReal_toReal (lintegral_edist_rpow_ne_top_of_hasFiniteMoment hi x₀)]
  rw [heq_μ]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hlim).congr' hev

/-- Real-moment version of continuous $p$-growth convergence, guarded by `TauCeti.HasFiniteMoment`
so totalized zero integrals cannot mask infinite moments. -/
theorem tendsto_integral_of_continuous_norm_le_of_tendsto_integral_dist_rpow
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto μs L (𝓝 μ)) (x₀ : X)
    (hμ : TauCeti.HasFiniteMoment p (μ : Measure X))
    (hμs : ∀ᶠ i in L, TauCeti.HasFiniteMoment p (μs i : Measure X))
    (hlim : Tendsto (fun i ↦ ∫ y, dist y x₀ ^ p.toReal ∂(μs i : Measure X)) L
      (𝓝 (∫ y, dist y x₀ ^ p.toReal ∂(μ : Measure X))))
    {q C : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal) {f : X → F} (hfc : Continuous f)
    (hbound : ∀ y, ‖f y‖ ≤ C * (1 + dist y x₀ ^ q)) :
    Tendsto (fun i ↦ ∫ y, f y ∂(μs i : Measure X)) L (𝓝 (∫ y, f y ∂(μ : Measure X))) :=
  tendsto_integral_of_continuous_norm_le_of_tendsto_lintegral h x₀
    (lintegral_edist_rpow_ne_top_of_hasFiniteMoment hμ x₀)
    (tendsto_lintegral_edist_rpow_of_tendsto_integral_dist_rpow hμ hμs x₀ hlim)
    hq0 hqp hfc hbound

section WassersteinConvergence

variable [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]

/-- **Continuous $p$-growth convergence in `TauCeti.WassersteinSpace p X`.** -/
theorem tendsto_integral_of_tendsto_wassersteinSpace
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {μs : γ → TauCeti.WassersteinSpace p X}
    {μ : TauCeti.WassersteinSpace p X} (h : Tendsto μs L (𝓝 μ)) (x₀ : X) {q C : ℝ}
    (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : X → F} (hfc : Continuous f)
    (hbound : ∀ y, ‖f y‖ ≤ C * (1 + dist y x₀ ^ q)) :
    Tendsto (fun i ↦ ∫ y, f y ∂((μs i : ProbabilityMeasure X) : Measure X)) L
      (𝓝 (∫ y, f y ∂((μ : ProbabilityMeasure X) : Measure X))) := by
  have hsplit := (TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
    hp x₀).1 h
  exact tendsto_integral_of_continuous_norm_le_of_tendsto_lintegral hsplit.1 x₀
    (lintegral_edist_rpow_ne_top_of_hasFiniteMoment μ.hasFiniteMoment x₀) hsplit.2
    hq0 hqp hfc hbound

/-- **Continuous $p$-growth convergence under `TauCeti.wassersteinEDist` convergence.** -/
theorem tendsto_integral_of_tendsto_wassersteinEDist (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {μs : γ → Measure X} {μ : Measure X} (hprob : ∀ᶠ i in L, IsProbabilityMeasure (μs i))
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment p μ)
    (hW : Tendsto (fun i ↦ TauCeti.wassersteinEDist p (μs i) μ) L (𝓝 0))
    (x₀ : X) {q C : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : X → F} (hfc : Continuous f)
    (hbound : ∀ y, ‖f y‖ ≤ C * (1 + dist y x₀ ^ q)) :
    Tendsto (fun i ↦ ∫ y, f y ∂μs i) L (𝓝 (∫ y, f y ∂μ)) := by
  classical
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  let μ₀ : TauCeti.WassersteinSpace p X := TauCeti.WassersteinSpace.mk ⟨μ, inferInstance⟩ hμ
  have hμ₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) = μ := by
    rw [show (μ₀ : ProbabilityMeasure X) = ⟨μ, inferInstance⟩ from
      TauCeti.WassersteinSpace.coe_mk _ _]
    rfl
  have hfin : ∀ᶠ i in L, TauCeti.wassersteinEDist p (μs i) μ < ∞ :=
    hW.eventually (gt_mem_nhds (by simp))
  let ws : γ → TauCeti.WassersteinSpace p X := fun i ↦
    if h : IsProbabilityMeasure (μs i) ∧ TauCeti.HasFiniteMoment p (μs i)
    then TauCeti.WassersteinSpace.mk ⟨μs i, h.1⟩ h.2 else μ₀
  have hcoe : (fun i ↦ ((ws i : ProbabilityMeasure X) : Measure X)) =ᶠ[L] μs := by
    filter_upwards [hprob, hfin] with i hpi hfi
    have hmom : TauCeti.HasFiniteMoment p (μs i) := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist] at hfi
      exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hμ).2 hfi.ne
    have hws_i : ws i = TauCeti.WassersteinSpace.mk ⟨μs i, hpi⟩ hmom := by
      dsimp only [ws]
      exact dite_eq_left ⟨hpi, hmom⟩
    rw [hws_i, show (TauCeti.WassersteinSpace.mk ⟨μs i, hpi⟩ hmom : ProbabilityMeasure X) =
      ⟨μs i, hpi⟩ from TauCeti.WassersteinSpace.coe_mk _ _]
    rfl
  have hws : Tendsto ws L (𝓝 μ₀) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine hW.congr' (hcoe.mono fun i hi ↦ ?_)
    dsimp only at hi ⊢
    rw [TauCeti.WassersteinSpace.edist_def, hi, hμ₀]
  have hmain := tendsto_integral_of_tendsto_wassersteinSpace hp hws x₀ hq0 hqp hfc hbound
  rw [hμ₀] at hmain
  exact hmain.congr' (hcoe.mono fun i hi ↦ by dsimp only at hi ⊢; rw [hi])

/-- Real-valued `(TauCeti.wassersteinEDist p (μs i) μ).toReal → 0` specialization, guarded by
eventual finite `p`-moment on `μs i` so totalized zero values at `⊤` are excluded. -/
theorem tendsto_integral_of_tendsto_wassersteinEDist_toReal (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {μs : γ → Measure X} {μ : Measure X} (hprob : ∀ᶠ i in L, IsProbabilityMeasure (μs i))
    (hμs : ∀ᶠ i in L, TauCeti.HasFiniteMoment p (μs i)) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ)
    (hW : Tendsto (fun i ↦ (TauCeti.wassersteinEDist p (μs i) μ).toReal) L (𝓝 0))
    (x₀ : X) {q C : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p.toReal) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : X → F} (hfc : Continuous f)
    (hbound : ∀ y, ‖f y‖ ≤ C * (1 + dist y x₀ ^ q)) :
    Tendsto (fun i ↦ ∫ y, f y ∂μs i) L (𝓝 (∫ y, f y ∂μ)) := by
  have hev : (fun i ↦ ENNReal.ofReal (TauCeti.wassersteinEDist p (μs i) μ).toReal) =ᶠ[L]
      (fun i ↦ TauCeti.wassersteinEDist p (μs i) μ) := by
    filter_upwards [hprob, hμs] with i hpi hmi
    have hne : TauCeti.wassersteinEDist p (μs i) μ ≠ ∞ := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist]
      exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hμ).1 hmi
    exact ENNReal.ofReal_toReal hne
  have hW0 : Tendsto (fun i ↦ ENNReal.ofReal (TauCeti.wassersteinEDist p (μs i) μ).toReal) L
      (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hW
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  exact tendsto_integral_of_tendsto_wassersteinEDist hp1 hp hprob hμ (hW0.congr' hev) x₀ hq0 hqp
    hfc hbound

end WassersteinConvergence

section ConverseVillani

/-- On a separable pseudometric space, weak convergence of probability measures with finite
`p`-moments together with real `p`-moment convergence implies
`TauCeti.wassersteinEDist p (μs i) μ → 0`. -/
theorem tendsto_wassersteinEDist_of_tendsto_integral_dist_rpow
    [TopologicalSpace.SeparableSpace X] (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto μs L (𝓝 μ)) (x₀ : X)
    (hμ : TauCeti.HasFiniteMoment p (μ : Measure X))
    (hμs : ∀ᶠ i in L, TauCeti.HasFiniteMoment p (μs i : Measure X))
    (hlim : Tendsto (fun i ↦ ∫ y, dist y x₀ ^ p.toReal ∂(μs i : Measure X)) L
      (𝓝 (∫ y, dist y x₀ ^ p.toReal ∂(μ : Measure X)))) :
    Tendsto (fun i ↦ TauCeti.wassersteinEDist p (μs i : Measure X) (μ : Measure X)) L (𝓝 0) :=
  TauCeti.tendsto_wassersteinEDist_of_tendsto_probabilityMeasure_of_tendsto_lintegral hp0 hp h x₀
    (lintegral_edist_rpow_ne_top_of_hasFiniteMoment hμ x₀)
    (tendsto_lintegral_edist_rpow_of_tendsto_integral_dist_rpow hμ hμs x₀ hlim)

/-- **Converse Villani characterization.** On a separable pseudometric space, if `μ` has finite
`p`-moment (`0 < p < ∞`) and `∫ f dμs i → ∫ f dμ` for every continuous `f : X → ℝ` with
`p`-growth about `x₀`, then `μs i` automatically eventually have finite `p`-moment and
`TauCeti.wassersteinEDist p (μs i) μ → 0`. -/
theorem tendsto_wassersteinEDist_of_forall_tendsto_integral_p_growth
    [TopologicalSpace.SeparableSpace X] (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : TauCeti.HasFiniteMoment p (μ : Measure X)) (x₀ : X)
    (hf : ∀ f : X → ℝ, Continuous f →
      (∃ C : ℝ, ∀ y, |f y| ≤ C * (1 + dist y x₀ ^ p.toReal)) →
      Tendsto (fun i ↦ ∫ y, f y ∂(μs i : Measure X)) L (𝓝 (∫ y, f y ∂(μ : Measure X)))) :
    Tendsto (fun i ↦ TauCeti.wassersteinEDist p (μs i : Measure X) (μ : Measure X)) L (𝓝 0) := by
  have hweak : Tendsto μs L (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    refine hf g g.continuous ⟨‖g‖, fun y ↦ ?_⟩
    have h1 : 1 ≤ 1 + dist y x₀ ^ p.toReal := by
      have : 0 ≤ dist y x₀ ^ p.toReal := by positivity
      linarith
    calc |g y| = ‖g y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g‖ := g.norm_coe_le_norm y
      _ ≤ ‖g‖ * (1 + dist y x₀ ^ p.toReal) := le_mul_of_one_le_right (norm_nonneg _) h1
  have hlim : Tendsto (fun i ↦ ∫ y, dist y x₀ ^ p.toReal ∂(μs i : Measure X)) L
      (𝓝 (∫ y, dist y x₀ ^ p.toReal ∂(μ : Measure X))) :=
    hf (fun y ↦ dist y x₀ ^ p.toReal) ((continuous_id.dist continuous_const).rpow_const fun _ ↦
      Or.inr ENNReal.toReal_nonneg) ⟨1, fun y ↦ by
        rw [abs_of_nonneg (by positivity), one_mul]
        linarith⟩
  have h1c : Continuous (fun y : X ↦ (1 : ℝ) + dist y x₀ ^ p.toReal) :=
    continuous_const.add ((continuous_id.dist continuous_const).rpow_const fun _ ↦
      Or.inr ENNReal.toReal_nonneg)
  have hlim1 : Tendsto (fun i ↦ ∫ y, (1 + dist y x₀ ^ p.toReal) ∂(μs i : Measure X)) L
      (𝓝 (∫ y, (1 + dist y x₀ ^ p.toReal) ∂(μ : Measure X))) :=
    hf _ h1c ⟨1, fun y ↦ by rw [abs_of_nonneg (by positivity), one_mul]⟩
  have hμ1_int : Integrable (fun y : X ↦ 1 + dist y x₀ ^ p.toReal) (μ : Measure X) :=
    (integrable_const (1 : ℝ)).add
      (integrable_dist_rpow_of_hasFiniteMoment hμ ENNReal.toReal_nonneg le_rfl x₀)
  have hμ1_pos : 0 < ∫ y, (1 + dist y x₀ ^ p.toReal) ∂(μ : Measure X) := by
    have h1le : (1 : ℝ) ≤ ∫ y, (1 + dist y x₀ ^ p.toReal) ∂(μ : Measure X) := by
      have hmono := integral_mono (integrable_const (1 : ℝ)) hμ1_int fun y ↦
        le_add_of_nonneg_right (Real.rpow_nonneg dist_nonneg p.toReal)
      rw [integral_const, probReal_univ, smul_eq_mul, mul_one] at hmono
      exact hmono
    linarith
  have hμs : ∀ᶠ i in L, TauCeti.HasFiniteMoment p (μs i : Measure X) := by
    filter_upwards [hlim1.eventually (lt_mem_nhds hμ1_pos)] with i hi
    have hint1 : Integrable (fun y ↦ 1 + dist y x₀ ^ p.toReal) (μs i : Measure X) := by
      by_contra hnot
      rw [integral_undef hnot] at hi
      exact hi.false
    have hint : Integrable (fun y ↦ dist y x₀ ^ p.toReal) (μs i : Measure X) := by
      have hsub := hint1.sub (integrable_const (1 : ℝ))
      exact hsub.congr (ae_of_all _ fun y ↦ by simp)
    refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp x₀
      (μs i : Measure X)).2 ?_
    rw [lintegral_congr fun y ↦ (enorm_dist_rpow_eq_edist_rpow ENNReal.toReal_nonneg x₀ y).symm]
    exact hint.hasFiniteIntegral.ne
  exact tendsto_wassersteinEDist_of_tendsto_integral_dist_rpow hp0 hp hweak x₀ hμ hμs hlim

/-- Quadratic (`p = 2`) specialization of the converse Villani characterization. -/
theorem tendsto_wassersteinEDist_two_of_forall_tendsto_integral_quad_growth
    [TopologicalSpace.SeparableSpace X] {μs : γ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (hμ : TauCeti.HasFiniteMoment 2 (μ : Measure X)) (x₀ : X)
    (hf : ∀ f : X → ℝ, Continuous f → (∃ C : ℝ, ∀ y, |f y| ≤ C * (1 + dist y x₀ ^ 2)) →
      Tendsto (fun i ↦ ∫ y, f y ∂(μs i : Measure X)) L (𝓝 (∫ y, f y ∂(μ : Measure X)))) :
    Tendsto (fun i ↦ TauCeti.wassersteinEDist 2 (μs i : Measure X) (μ : Measure X)) L (𝓝 0) :=
  tendsto_wassersteinEDist_of_forall_tendsto_integral_p_growth two_ne_zero ENNReal.ofNat_ne_top
    hμ x₀ fun f hfc hbound ↦ hf f hfc (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two]
      using hbound)

/-- **Two-way Villani continuous $p$-growth characterization on `TauCeti.WassersteinSpace p X`.** -/
theorem tendsto_wassersteinSpace_iff_forall_tendsto_integral_p_growth
    [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {μs : γ → TauCeti.WassersteinSpace p X} {μ : TauCeti.WassersteinSpace p X}
    (x₀ : X) :
    Tendsto μs L (𝓝 μ) ↔
      ∀ f : X → ℝ, Continuous f → (∃ C : ℝ, ∀ y, |f y| ≤ C * (1 + dist y x₀ ^ p.toReal)) →
        Tendsto (fun i ↦ ∫ y, f y ∂((μs i : ProbabilityMeasure X) : Measure X)) L
          (𝓝 (∫ y, f y ∂((μ : ProbabilityMeasure X) : Measure X))) := by
  refine ⟨fun h f hfc ⟨C, hbound⟩ ↦
    tendsto_integral_of_tendsto_wassersteinSpace hp h x₀ ENNReal.toReal_nonneg le_rfl hfc
      fun y ↦ by simpa only [Real.norm_eq_abs] using hbound y, fun hf ↦ ?_⟩
  rw [tendsto_iff_edist_tendsto_0]
  simpa only [TauCeti.WassersteinSpace.edist_def] using
    tendsto_wassersteinEDist_of_forall_tendsto_integral_p_growth
      (zero_lt_one.trans_le Fact.out).ne' hp μ.hasFiniteMoment x₀ hf

end ConverseVillani

end VillaniTheorem

end ContinuousGrowthConvergence

/-! ### 4. Coupling Cauchy--Schwarz and $W_2$-Lipschitz bounds -/

section QuadraticLipschitz

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

private theorem continuous_of_norm_sub_le_linear_growth {f : E → F} {L a : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * (a + ‖x‖ + ‖y‖) * ‖x - y‖) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  let M : ℝ := |L| * (|a| + 2 * ‖x₀‖ + 1) + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun x hx ↦ ?_⟩
  have hdist1 : ‖x - x₀‖ < 1 := by
    simpa only [dist_eq_norm] using hx.trans_le (min_le_left _ _)
  have hdist2 : ‖x - x₀‖ < ε / M := by
    simpa only [dist_eq_norm] using hx.trans_le (min_le_right _ _)
  have hnx : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have := norm_add_le (x - x₀) x₀
    rw [sub_add_cancel] at this
    linarith
  have hcoef : L * (a + ‖x‖ + ‖x₀‖) ≤ M := by
    have ha1 : |a + ‖x‖ + ‖x₀‖| ≤ |a| + 2 * ‖x₀‖ + 1 := by
      calc |a + ‖x‖ + ‖x₀‖| ≤ |a| + |‖x‖ + ‖x₀‖| := by
            simpa only [add_assoc] using abs_add_le a (‖x‖ + ‖x₀‖)
        _ = |a| + (‖x‖ + ‖x₀‖) := by
            rw [abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg x₀))]
        _ ≤ |a| + 2 * ‖x₀‖ + 1 := by linarith
    calc L * (a + ‖x‖ + ‖x₀‖) ≤ |L * (a + ‖x‖ + ‖x₀‖)| := le_abs_self _
      _ = |L| * |a + ‖x‖ + ‖x₀‖| := abs_mul _ _
      _ ≤ |L| * (|a| + 2 * ‖x₀‖ + 1) := mul_le_mul_of_nonneg_left ha1 (abs_nonneg _)
      _ ≤ M := by linarith
  calc dist (f x) (f x₀) = ‖f x - f x₀‖ := dist_eq_norm _ _
    _ ≤ L * (a + ‖x‖ + ‖x₀‖) * ‖x - x₀‖ := hf x x₀
    _ ≤ M * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist2 hM
    _ = ε := mul_div_cancel₀ _ hM.ne'

variable [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

private theorem integrable_of_norm_sub_le_linear_growth {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {f : E → F} {L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * (a + ‖x‖ + ‖y‖) * ‖x - y‖) : Integrable f μ := by
  have hfc := continuous_of_norm_sub_le_linear_growth hf
  refine integrable_of_norm_le_one_add_dist_rpow hμ zero_le_two (by simp)
    hfc.aestronglyMeasurable (x₀ := 0) (C := ‖f 0‖ + L * (a + 1)) fun y ↦ ?_
  have hy1 : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1 / 2)]
  calc ‖f y‖ = ‖(f y - f 0) + f 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖f y - f 0‖ + ‖f 0‖ := norm_add_le _ _
    _ ≤ L * (a + ‖y‖ + ‖(0 : E)‖) * ‖y - 0‖ + ‖f 0‖ := by gcongr; exact hf y 0
    _ = ‖f 0‖ + L * (a * ‖y‖ + ‖y‖ ^ 2) := by simp; ring
    _ ≤ ‖f 0‖ + L * (a * (1 + ‖y‖ ^ 2) + (1 + ‖y‖ ^ 2)) := by
        have hpos : a * ‖y‖ + ‖y‖ ^ 2 ≤ a * (1 + ‖y‖ ^ 2) + (1 + ‖y‖ ^ 2) := by
          gcongr
          exact le_add_of_nonneg_left zero_le_one
        gcongr
    _ ≤ (‖f 0‖ + L * (a + 1)) * (1 + dist y 0 ^ (2 : ℝ)) := by
        rw [dist_zero_right, Real.rpow_two]
        nlinarith [norm_nonneg (f 0), sq_nonneg ‖y‖]

variable [NormedSpace ℝ F]

/-- **Coupling Cauchy--Schwarz bound for quadratic-Lipschitz maps.** On any second-countable
real normed space `E`, if `f : E → F` satisfies
`‖f x - f y‖ ≤ L * (a + ‖x‖ + ‖y‖) * ‖x - y‖` with `0 ≤ L` and `0 ≤ a`, then along any coupling
`π` of probability measures `μ, ν` with finite second moments,
`‖∫ x, f x ∂μ - ∫ y, f y ∂ν‖ ≤`
`L * (a + √(∫ x, ‖x‖^2 ∂μ) + √(∫ y, ‖y‖^2 ∂ν)) * √(∫ z, ‖z.1 - z.2‖^2 ∂π)`. -/
theorem norm_integral_sub_integral_le_of_isCoupling {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) {π : Measure (E × E)} (hπ : TauCeti.IsCoupling π μ ν)
    {f : E → F} {L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * (a + ‖x‖ + ‖y‖) * ‖x - y‖) :
    ‖∫ x, f x ∂μ - ∫ y, f y ∂ν‖ ≤
      L * (a + Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) + Real.sqrt (∫ y, ‖y‖ ^ 2 ∂ν)) *
        Real.sqrt (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
  have hprob_π : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hfi_μ := integrable_of_norm_sub_le_linear_growth hμ hL ha hf
  have hfi_ν := integrable_of_norm_sub_le_linear_growth hν hL ha hf
  have hfi_1 : Integrable (fun z : E × E ↦ f z.1) π := hπ.integrable_comp_fst hfi_μ
  have hfi_2 : Integrable (fun z : E × E ↦ f z.2) π := hπ.integrable_comp_snd hfi_ν
  have hg₀ : MemLp (fun _ : E × E ↦ a) 2 π := memLp_const a
  have hg₁ : MemLp (fun z : E × E ↦ ‖z.1‖) 2 π :=
    (hμ.memLp_id.comp_measurePreserving hπ.measurePreserving_fst).norm
  have hg₂ : MemLp (fun z : E × E ↦ ‖z.2‖) 2 π :=
    (hν.memLp_id.comp_measurePreserving hπ.measurePreserving_snd).norm
  have hu : MemLp (fun z : E × E ↦ a + ‖z.1‖ + ‖z.2‖) 2 π := (hg₀.add hg₁).add hg₂
  have hv : MemLp (fun z : E × E ↦ ‖z.1 - z.2‖) 2 π :=
    ((hμ.memLp_id.comp_measurePreserving hπ.measurePreserving_fst).sub
      (hν.memLp_id.comp_measurePreserving hπ.measurePreserving_snd)).norm
  have hdiff_eq : ∫ x, f x ∂μ - ∫ y, f y ∂ν = ∫ z, (f z.1 - f z.2) ∂π := by
    rw [← hπ.integral_comp_fst hfi_μ.aestronglyMeasurable,
      ← hπ.integral_comp_snd hfi_ν.aestronglyMeasurable, integral_sub hfi_1 hfi_2]
  have hcs : ∫ z, (a + ‖z.1‖ + ‖z.2‖) * ‖z.1 - z.2‖ ∂π ≤
      Real.sqrt (∫ z, (a + ‖z.1‖ + ‖z.2‖) ^ 2 ∂π) * Real.sqrt (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
    have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all π fun z ↦ by positivity) (ae_of_all π fun z ↦ by positivity)
      (h2 ▸ hu) (h2 ▸ hv)
    simpa only [Real.sqrt_eq_rpow, one_div, Real.rpow_two] using hhold
  have hel_eq {h : E × E → ℝ} (hh : MemLp h 2 π) (hnn : ∀ z, 0 ≤ h z) :
      (eLpNorm h 2 π).toReal = Real.sqrt (∫ z, h z ^ 2 ∂π) := by
    rw [hh.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
    congr 1
    refine integral_congr_ae (ae_of_all π fun z ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hnn z), Real.rpow_two]
  have hm_u : Real.sqrt (∫ z, (a + ‖z.1‖ + ‖z.2‖) ^ 2 ∂π) ≤
      a + Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) + Real.sqrt (∫ y, ‖y‖ ^ 2 ∂ν) := by
    have hsum : eLpNorm (fun z : E × E ↦ a + ‖z.1‖ + ‖z.2‖) 2 π ≤
        (eLpNorm (fun _ : E × E ↦ a) 2 π + eLpNorm (fun z : E × E ↦ ‖z.1‖) 2 π) +
          eLpNorm (fun z : E × E ↦ ‖z.2‖) 2 π :=
      (eLpNorm_add_le (by norm_num)).trans (add_le_add (eLpNorm_add_le (by norm_num)) le_rfl)
    have htri : (eLpNorm (fun z : E × E ↦ a + ‖z.1‖ + ‖z.2‖) 2 π).toReal ≤
        (eLpNorm (fun _ : E × E ↦ a) 2 π).toReal + (eLpNorm (fun z : E × E ↦ ‖z.1‖) 2 π).toReal +
          (eLpNorm (fun z : E × E ↦ ‖z.2‖) 2 π).toReal := by
      have hne01 := ENNReal.add_ne_top.2 ⟨hg₀.eLpNorm_ne_top, hg₁.eLpNorm_ne_top⟩
      calc (eLpNorm (fun z : E × E ↦ a + ‖z.1‖ + ‖z.2‖) 2 π).toReal
          ≤ ((eLpNorm (fun _ : E × E ↦ a) 2 π + eLpNorm (fun z : E × E ↦ ‖z.1‖) 2 π) +
              eLpNorm (fun z : E × E ↦ ‖z.2‖) 2 π).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne01, hg₂.eLpNorm_ne_top⟩) hsum
        _ = (eLpNorm (fun _ : E × E ↦ a) 2 π).toReal +
              (eLpNorm (fun z : E × E ↦ ‖z.1‖) 2 π).toReal +
              (eLpNorm (fun z : E × E ↦ ‖z.2‖) 2 π).toReal := by
            rw [ENNReal.toReal_add hne01 hg₂.eLpNorm_ne_top,
              ENNReal.toReal_add hg₀.eLpNorm_ne_top hg₁.eLpNorm_ne_top]
    rw [hel_eq hu (fun _ ↦ by positivity), hel_eq hg₀ (fun _ ↦ ha),
      hel_eq hg₁ (fun _ ↦ norm_nonneg _), hel_eq hg₂ (fun _ ↦ norm_nonneg _)] at htri
    have h0 : Real.sqrt (∫ _ : E × E, a ^ 2 ∂π) = a := by simp [Real.sqrt_sq ha]
    have h1 : ∫ z : E × E, ‖z.1‖ ^ 2 ∂π = ∫ x, ‖x‖ ^ 2 ∂μ :=
      hπ.integral_comp_fst (continuous_norm.pow 2).aestronglyMeasurable
    have h2 : ∫ z : E × E, ‖z.2‖ ^ 2 ∂π = ∫ y, ‖y‖ ^ 2 ∂ν :=
      hπ.integral_comp_snd (continuous_norm.pow 2).aestronglyMeasurable
    rwa [h0, h1, h2] at htri
  calc ‖∫ x, f x ∂μ - ∫ y, f y ∂ν‖ = ‖∫ z, (f z.1 - f z.2) ∂π‖ := by rw [hdiff_eq]
    _ ≤ ∫ z, ‖f z.1 - f z.2‖ ∂π := norm_integral_le_integral_norm _
    _ ≤ ∫ z, L * ((a + ‖z.1‖ + ‖z.2‖) * ‖z.1 - z.2‖) ∂π := by
        refine integral_mono (hfi_1.sub hfi_2).norm ((hu.integrable_mul hv).const_mul L) fun z ↦ ?_
        simpa only [mul_assoc] using hf z.1 z.2
    _ = L * ∫ z, (a + ‖z.1‖ + ‖z.2‖) * ‖z.1 - z.2‖ ∂π := integral_const_mul _ _
    _ ≤ L * (Real.sqrt (∫ z, (a + ‖z.1‖ + ‖z.2‖) ^ 2 ∂π) *
          Real.sqrt (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π)) := mul_le_mul_of_nonneg_left hcs hL
    _ ≤ L * ((a + Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) + Real.sqrt (∫ y, ‖y‖ ^ 2 ∂ν)) *
          Real.sqrt (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π)) := by gcongr
    _ = L * (a + Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) + Real.sqrt (∫ y, ‖y‖ ^ 2 ∂ν)) *
          Real.sqrt (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by ring

/-- **$W_2$-Lipschitz bound for quadratic-Lipschitz maps.** Infimizing the coupling Cauchy--Schwarz
bound over couplings gives the sharp bound in terms of `(TauCeti.wassersteinEDist 2 μ ν).toReal`. -/
theorem norm_integral_sub_integral_le_wassersteinEDist_toReal {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) {f : E → F} {L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * (a + ‖x‖ + ‖y‖) * ‖x - y‖) :
    ‖∫ x, f x ∂μ - ∫ y, f y ∂ν‖ ≤
      L * (a + Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) + Real.sqrt (∫ y, ‖y‖ ^ 2 ∂ν)) *
        (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  let D : ℝ := ‖∫ x, f x ∂μ - ∫ y, f y ∂ν‖
  let M : ℝ := L * (a + Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) + Real.sqrt (∫ y, ‖y‖ ^ 2 ∂ν))
  have hM : 0 ≤ M := by positivity
  rcases eq_or_lt_of_le hM with hM0 | hMpos
  · have hprod := norm_integral_sub_integral_le_of_isCoupling hμ hν
      (TauCeti.isCoupling_prod μ ν) hL ha hf
    dsimp only [M] at hM0
    rw [← hM0, zero_mul] at hprod ⊢
    exact hprod
  have hW_ne : TauCeti.wassersteinEDist 2 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ).1 hν
  have hcost_bound : ENNReal.ofReal ((D / M) ^ 2) ≤
      TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν := by
    refine TauCeti.le_transportCost fun π hπ ↦ ?_
    have hprob_π : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hi_π : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π :=
      TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (hπ.fst_eq ▸ hμ) (hπ.snd_eq ▸ hν)
    have hD_le := norm_integral_sub_integral_le_of_isCoupling hμ hν hπ hL ha hf
    have hdiv : D / M ≤ Real.sqrt (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
      refine (div_le_iff₀ hMpos).2 ?_
      simpa only [D, M, mul_comm M] using hD_le
    have hsq : (D / M) ^ 2 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
      calc (D / M) ^ 2 ≤ Real.sqrt (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdiv 2
        _ = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)
    have h2eq : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π =
        ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
      simpa only [ENNReal.rpow_two] using TauCeti.lintegral_edist_sq_eq_ofReal_integral hi_π
    rw [h2eq]
    exact ENNReal.ofReal_le_ofReal hsq
  have hW_rpow : TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν =
      ENNReal.ofReal ((TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2) := by
    have hbridge := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist
      two_ne_zero ENNReal.ofNat_ne_top μ ν
    simp only [ENNReal.toReal_ofNat] at hbridge
    rw [← hbridge, ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hW_ne]
  rw [hW_rpow, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcost_bound
  exact (div_le_iff₀ hMpos).1 (le_of_sq_le_sq hcost_bound ENNReal.toReal_nonneg) |>.trans_eq
    (mul_comm _ _)

/-- Specialization of `MeasureTheory.norm_integral_sub_integral_le_wassersteinEDist_toReal` to
elements of `TauCeti.WassersteinSpace 2 E`. -/
theorem norm_integral_sub_integral_le_wassersteinSpace_dist [BorelSpace E] [StandardBorelSpace E]
    (μ ν : TauCeti.WassersteinSpace 2 E) {f : E → F} {L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * (a + ‖x‖ + ‖y‖) * ‖x - y‖) :
    ‖∫ x, f x ∂((μ : ProbabilityMeasure E) : Measure E) -
        ∫ y, f y ∂((ν : ProbabilityMeasure E) : Measure E)‖ ≤
      L * (a + Real.sqrt (∫ x, ‖x‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E)) +
          Real.sqrt (∫ y, ‖y‖ ^ 2 ∂((ν : ProbabilityMeasure E) : Measure E))) * dist μ ν := by
  simpa only [TauCeti.WassersteinSpace.dist_def] using
    norm_integral_sub_integral_le_wassersteinEDist_toReal μ.hasFiniteMoment ν.hasFiniteMoment
      hL ha hf

end QuadraticLipschitz

/-! ### 5. Non-vacuity and sharpness witnesses on $\mathbb{R}$ -/

section Witnesses

private theorem one_sub_inv_nat_add_inv_nat (n : ℕ) :
    (1 - ((n : ℝ≥0∞) + 1)⁻¹) + ((n : ℝ≥0∞) + 1)⁻¹ = 1 :=
  tsub_add_cancel_of_le (ENNReal.inv_le_one.2 le_add_self)

private theorem toReal_inv_nat_add_one (n : ℕ) :
    ((n : ℝ≥0∞) + 1)⁻¹.toReal = ((n : ℝ) + 1)⁻¹ := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast,
    ENNReal.toReal_one]

private theorem tendsto_inv_nat_add_one_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

private theorem two_inv_add_two_inv : ((2 : ℝ≥0∞)⁻¹) + ((2 : ℝ≥0∞)⁻¹) = 1 := by
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

/-- Escaping-energy probability measure `(1 - 1/(n+1)) δ₀ + (1/(n+1)) δ_{√(n+1)}` on `ℝ`, whose
first moments tend to `0` while its second moment remains identically `1`. -/
def escapingSqrtProba (n : ℕ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.convexComb (one_sub_inv_nat_add_inv_nat n) (diracProba (0 : ℝ))
    (diracProba (Real.sqrt ((n : ℝ) + 1)))

@[simp, grind =]
theorem escapingSqrtProba_toMeasure (n : ℕ) :
    ((escapingSqrtProba n : ProbabilityMeasure ℝ) : Measure ℝ) =
      (1 - ((n : ℝ≥0∞) + 1)⁻¹) • Measure.dirac (0 : ℝ) +
        ((n : ℝ≥0∞) + 1)⁻¹ • Measure.dirac (Real.sqrt ((n : ℝ) + 1)) := by
  unfold escapingSqrtProba
  rw [ProbabilityMeasure.toMeasure_convexComb]
  rfl

/-- Nontrivial convergent mixture `(1/2) δ₀ + (1/2) δ_{1/(n+1)}` on `ℝ`. -/
def halfSplitInvProba (n : ℕ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.convexComb two_inv_add_two_inv
    (diracProba (0 : ℝ)) (diracProba ((n : ℝ) + 1)⁻¹)

@[simp, grind =]
theorem halfSplitInvProba_toMeasure (n : ℕ) :
    ((halfSplitInvProba n : ProbabilityMeasure ℝ) : Measure ℝ) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac ((n : ℝ) + 1)⁻¹ := by
  unfold halfSplitInvProba
  rw [ProbabilityMeasure.toMeasure_convexComb]
  rfl

private theorem integral_convexComb_dirac {f : ℝ → ℝ} {a b : ℝ≥0∞} (hab : a + b = 1)
    (x y : ℝ) :
    ∫ z, f z ∂((a • Measure.dirac x + b • Measure.dirac y) : Measure ℝ) =
      a.toReal * f x + b.toReal * f y := by
  have ha : a ≠ ∞ := (ENNReal.add_ne_top.1 (hab ▸ ENNReal.one_ne_top)).1
  have hb : b ≠ ∞ := (ENNReal.add_ne_top.1 (hab ▸ ENNReal.one_ne_top)).2
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ha)
    ((integrable_dirac (by simp)).smul_measure hb), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]

private theorem hasFiniteMoment_convexComb_dirac {a b : ℝ≥0∞} (hab : a + b = 1) (x y : ℝ) :
    TauCeti.HasFiniteMoment 2 (a • Measure.dirac x + b • Measure.dirac y) := by
  have ha : a ≠ ∞ := (ENNReal.add_ne_top.1 (hab ▸ ENNReal.one_ne_top)).1
  have hb : b ≠ ∞ := (ENNReal.add_ne_top.1 (hab ▸ ENNReal.one_ne_top)).2
  let _ : IsFiniteMeasure (b • Measure.dirac y) := Measure.smul_finite _ hb
  exact ((TauCeti.hasFiniteMoment_dirac 2 x).smul_measure ha).add_measure
    ((TauCeti.hasFiniteMoment_dirac 2 y).smul_measure hb)

private theorem eLpNorm_edist_zero_toReal_eq_sqrt {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    (eLpNorm (fun x : ℝ ↦ edist x 0) 2 μ).toReal = Real.sqrt (∫ x : ℝ, x ^ 2 ∂μ) := by
  have hmem : MemLp (fun x : ℝ ↦ edist x 0) 2 μ :=
    (hμ.memLp (x := 0) measurable_edist_right.aestronglyMeasurable).ae_eq
      (ae_of_all μ fun x ↦ edist_comm 0 x)
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    simpa only [dist_zero_right, Real.norm_eq_abs, Real.rpow_two, sq_abs] using
      integrable_dist_rpow_of_hasFiniteMoment hμ zero_le_two (by simp) (0 : ℝ)
  have hpow : (eLpNorm (fun x : ℝ ↦ edist x 0) 2 μ) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂μ) := by
    have hr := TauCeti.eLpNorm_rpow_eq_lintegral (μ := μ) (f := fun x : ℝ ↦ edist x 0)
      two_ne_zero ENNReal.ofNat_ne_top (measurable_id.edist measurable_const).aemeasurable
    simp only [ENNReal.toReal_ofNat] at hr
    rw [hr, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [edist_dist, Real.dist_eq, sub_zero, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg x),
      sq_abs]
  have hsq : (eLpNorm (fun x : ℝ ↦ edist x 0) 2 μ).toReal ^ 2 = ∫ x : ℝ, x ^ 2 ∂μ := by
    have hto := congrArg ENNReal.toReal hpow
    rw [ENNReal.rpow_two, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hto
    exact hto
  rw [← hsq, Real.sqrt_sq ENNReal.toReal_nonneg]

/-- **Sharpness witness on `ℝ`.** The sequence `escapingSqrtProba` converges weakly to `δ₀` with
first moments bounded by `1` and converging to `0`, yet neither its second moments nor its
`W₂`-distances to `δ₀` converge. -/
theorem exists_tendsto_probabilityMeasure_first_moment_not_tendsto_wasserstein_two :
    ∃ μs : ℕ → TauCeti.WassersteinSpace 2 ℝ,
      let δ₀ : TauCeti.WassersteinSpace 2 ℝ :=
        TauCeti.WassersteinSpace.mk (diracProba 0)
          (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using
            TauCeti.hasFiniteMoment_dirac 2 (0 : ℝ))
      Tendsto (fun n ↦ (μs n : ProbabilityMeasure ℝ)) atTop (𝓝 (diracProba 0)) ∧
      (∀ n, ∫ x : ℝ, |x| ∂((μs n : ProbabilityMeasure ℝ) : Measure ℝ) ≤ 1) ∧
      Tendsto (fun n ↦ ∫ x : ℝ, |x| ∂((μs n : ProbabilityMeasure ℝ) : Measure ℝ)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ ∫ x : ℝ, x ^ 2 ∂((μs n : ProbabilityMeasure ℝ) : Measure ℝ)) atTop
          (𝓝 (∫ x : ℝ, x ^ 2 ∂(Measure.dirac (0 : ℝ)))) ∧
      ¬ Tendsto (fun n ↦ dist (μs n) δ₀) atTop (𝓝 0) := by
  have hmom (n : ℕ) : TauCeti.HasFiniteMoment 2 ((escapingSqrtProba n : ProbabilityMeasure ℝ) :
      Measure ℝ) := by
    rw [escapingSqrtProba_toMeasure]
    exact hasFiniteMoment_convexComb_dirac (one_sub_inv_nat_add_inv_nat n) _ _
  let μs : ℕ → TauCeti.WassersteinSpace 2 ℝ :=
    fun n ↦ TauCeti.WassersteinSpace.mk (escapingSqrtProba n) (hmom n)
  let δ₀ : TauCeti.WassersteinSpace 2 ℝ :=
    TauCeti.WassersteinSpace.mk (diracProba 0)
      (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using
        TauCeti.hasFiniteMoment_dirac 2 (0 : ℝ))
  have habs_int (n : ℕ) :
      ∫ x : ℝ, |x| ∂((μs n : ProbabilityMeasure ℝ) : Measure ℝ) =
        ((n : ℝ) + 1)⁻¹ * Real.sqrt ((n : ℝ) + 1) := by
    rw [TauCeti.WassersteinSpace.coe_mk, escapingSqrtProba_toMeasure,
      integral_convexComb_dirac (one_sub_inv_nat_add_inv_nat n), abs_zero, mul_zero, zero_add,
      toReal_inv_nat_add_one, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq_int (n : ℕ) :
      ∫ x : ℝ, x ^ 2 ∂((μs n : ProbabilityMeasure ℝ) : Measure ℝ) = 1 := by
    rw [TauCeti.WassersteinSpace.coe_mk, escapingSqrtProba_toMeasure,
      integral_convexComb_dirac (one_sub_inv_nat_add_inv_nat n), zero_pow two_ne_zero, mul_zero,
      zero_add, toReal_inv_nat_add_one, Real.sq_sqrt (by positivity),
      inv_mul_cancel₀ (by positivity)]
  refine ⟨μs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have hint (n : ℕ) :
        ∫ x, g x ∂((μs n : ProbabilityMeasure ℝ) : Measure ℝ) =
          (1 - ((n : ℝ) + 1)⁻¹) * g 0 + ((n : ℝ) + 1)⁻¹ * g (Real.sqrt ((n : ℝ) + 1)) := by
      rw [TauCeti.WassersteinSpace.coe_mk, escapingSqrtProba_toMeasure,
        integral_convexComb_dirac (one_sub_inv_nat_add_inv_nat n),
        ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.2 le_add_self) ENNReal.one_ne_top,
        ENNReal.toReal_one, toReal_inv_nat_add_one]
    simp_rw [hint]
    have h1_lim : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 1)⁻¹) * g 0) atTop (𝓝 (g 0)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_nat_add_one_zero).mul_const
        (g 0)
    have h2_lim :
        Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * g (Real.sqrt ((n : ℝ) + 1))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using tendsto_inv_nat_add_one_zero.abs.mul_const ‖g‖)
      rw [norm_mul, Real.norm_eq_abs, abs_inv]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (by positivity)
    have hdir : ∫ x, g x ∂((diracProba (0 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) = g 0 := by
      simp [diracProba]
    simpa [hdir] using h1_lim.add h2_lim
  · intro n
    rw [habs_int, inv_mul_le_iff₀ (by positivity), mul_one]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity),
      show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n]]
  · simp_rw [habs_int]
    have hsqrt (n : ℕ) :
        ((n : ℝ) + 1)⁻¹ * Real.sqrt ((n : ℝ) + 1) = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
      have hp : 0 < (n : ℝ) + 1 := by positivity
      have hsp : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 hp
      field_simp [hp.ne', hsp.ne']
      exact Real.sq_sqrt hp.le
    simp_rw [hsqrt]
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_atTop.2 fun b ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (max b 0 ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' : max b 0 ^ 2 < (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
    exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hn'.le)
  · simp_rw [hsq_int, integral_dirac, zero_pow two_ne_zero]
    intro hc
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hc
    norm_num at h10
  · have hdist (n : ℕ) : dist (μs n) δ₀ = 1 := by
      have hdir : ((δ₀ : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac 0 := by
        rw [show (δ₀ : ProbabilityMeasure ℝ) = diracProba 0 from
          TauCeti.WassersteinSpace.coe_mk _ _]
        rfl
      rw [TauCeti.WassersteinSpace.dist_def, hdir, TauCeti.WassersteinSpace.coe_mk,
        TauCeti.wassersteinEDist_dirac_right measurable_edist,
        eLpNorm_edist_zero_toReal_eq_sqrt (hmom n)]
      have hsq' :
          ∫ x : ℝ, x ^ 2 ∂((escapingSqrtProba n : ProbabilityMeasure ℝ) : Measure ℝ) = 1 := by
        simpa only [μs, TauCeti.WassersteinSpace.coe_mk] using hsq_int n
      rw [hsq', Real.sqrt_one]
    intro hc
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds (hc.congr hdist)
    norm_num at h10

/-- **Active positive witness in `TauCeti.WassersteinSpace 2 ℝ`.** The non-Dirac sequence
`halfSplitInvProba n` converges to `δ₀` in `TauCeti.WassersteinSpace 2 ℝ`, its second moments
converge to `0` by continuous quadratic-growth convergence, and the `W₂`-Lipschitz bound for
`x ↦ x^2` is actively satisfied. -/
theorem exists_tendsto_wassersteinSpace_two_integral_sq_witness :
    ∃ νs : ℕ → TauCeti.WassersteinSpace 2 ℝ,
      let ν₀ : TauCeti.WassersteinSpace 2 ℝ :=
        TauCeti.WassersteinSpace.mk (diracProba 0)
          (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using
            TauCeti.hasFiniteMoment_dirac 2 (0 : ℝ))
      (∀ n, (νs n : ProbabilityMeasure ℝ) ≠ diracProba 0) ∧
      Tendsto νs atTop (𝓝 ν₀) ∧
      Tendsto (fun n ↦ ∫ x : ℝ, x ^ 2 ∂((νs n : ProbabilityMeasure ℝ) : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, x ^ 2 ∂((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ))) ∧
      (∀ n, ‖∫ x : ℝ, x ^ 2 ∂((νs n : ProbabilityMeasure ℝ) : Measure ℝ) -
          ∫ y : ℝ, y ^ 2 ∂((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ)‖ ≤
        1 * (0 + Real.sqrt (∫ x : ℝ, ‖x‖ ^ 2 ∂((νs n : ProbabilityMeasure ℝ) : Measure ℝ)) +
            Real.sqrt (∫ y : ℝ, ‖y‖ ^ 2 ∂((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ))) *
          dist (νs n) ν₀) := by
  have hmom (n : ℕ) : TauCeti.HasFiniteMoment 2 ((halfSplitInvProba n : ProbabilityMeasure ℝ) :
      Measure ℝ) := by
    rw [halfSplitInvProba_toMeasure]
    exact hasFiniteMoment_convexComb_dirac two_inv_add_two_inv _ _
  let νs : ℕ → TauCeti.WassersteinSpace 2 ℝ :=
    fun n ↦ TauCeti.WassersteinSpace.mk (halfSplitInvProba n) (hmom n)
  let ν₀ : TauCeti.WassersteinSpace 2 ℝ :=
    TauCeti.WassersteinSpace.mk (diracProba 0)
      (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using
        TauCeti.hasFiniteMoment_dirac 2 (0 : ℝ))
  have hdir : ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac 0 := by
    rw [show (ν₀ : ProbabilityMeasure ℝ) = diracProba 0 from TauCeti.WassersteinSpace.coe_mk _ _]
    rfl
  have hconv : Tendsto νs atTop (𝓝 ν₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hle (n : ℕ) : dist (νs n) ν₀ ≤ ((n : ℝ) + 1)⁻¹ := by
      rw [TauCeti.WassersteinSpace.dist_def, hdir, TauCeti.WassersteinSpace.coe_mk,
        TauCeti.wassersteinEDist_dirac_right measurable_edist,
        eLpNorm_edist_zero_toReal_eq_sqrt (hmom n), halfSplitInvProba_toMeasure,
        integral_convexComb_dirac two_inv_add_two_inv]
      have hval : ((2 : ℝ≥0∞)⁻¹).toReal * 0 ^ 2 + ((2 : ℝ≥0∞)⁻¹).toReal * ((n : ℝ) + 1)⁻¹ ^ 2 =
          (2 : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹ ^ 2 := by norm_num
      rw [hval]
      calc Real.sqrt ((2 : ℝ)⁻¹ * (((n : ℝ) + 1)⁻¹) ^ 2)
          ≤ Real.sqrt (1 * (((n : ℝ) + 1)⁻¹) ^ 2) := by gcongr; norm_num
        _ = ((n : ℝ) + 1)⁻¹ := by rw [one_mul, Real.sqrt_sq (by positivity)]
    exact squeeze_zero (fun _ ↦ dist_nonneg) hle tendsto_inv_nat_add_one_zero
  refine ⟨νs, ?_, hconv, ?_, fun n ↦ ?_⟩
  · intro n heq
    have hmeas := congrArg (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ) {((n : ℝ) + 1)⁻¹}) heq
    have hne : ((n : ℝ) + 1)⁻¹ ≠ (0 : ℝ) := inv_ne_zero (by positivity)
    have hdir0 : ((diracProba (0 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac 0 := by
      simp [diracProba]
    rw [TauCeti.WassersteinSpace.coe_mk, halfSplitInvProba_toMeasure, hdir0] at hmeas
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), mem_singleton_iff, hne.symm,
      indicator_of_notMem, not_false_eq_true, mul_zero, zero_add, indicator_of_mem, mul_one,
      Pi.one_apply] at hmeas
    norm_num at hmeas
  · exact tendsto_integral_of_tendsto_wassersteinSpace ENNReal.ofNat_ne_top hconv (0 : ℝ)
      zero_le_two (by simp) (C := 1) (by fun_prop) fun y ↦ by
        simp only [Real.norm_eq_abs, abs_pow, sq_abs, dist_zero_right, Real.rpow_two, one_mul]
        linarith
  · exact norm_integral_sub_integral_le_wassersteinSpace_dist (νs n) ν₀ zero_le_one le_rfl
      fun x y ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, zero_add]
        calc |x ^ 2 - y ^ 2| = |x + y| * |x - y| := by rw [← abs_mul]; ring_nf
          _ ≤ 1 * (|x| + |y|) * |x - y| := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right (abs_add_le x y) (abs_nonneg _)

end Witnesses

end MeasureTheory
