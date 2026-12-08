module

public import PaperLib.NumericalAnalysis.Quadrature.Dunford
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.Contour.Cycle.Fubini
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Contour.Curve.Distance
import TauCeti.Analysis.Contour.Curve.IntegralBound

/-!
# Cauchy Transforms, Dual Contour Representations, and Rational Quadrature Bounds

For an arc $\gamma \colon [a, b] \to \mathbb{C}$ with integrable weighted velocity
$w(\gamma(t)) \gamma'(t)$, the Cauchy (Stieltjes) transform
\[
  C_{\gamma, w}(s) = \int_a^b \frac{w(\gamma(t))\,\gamma'(t)}{s - \gamma(t)}\,dt
\]
is holomorphic off the compact trace $\gamma([a, b])$ and vanishes at infinity. When $f$ is
holomorphic on an open neighbourhood $U$ of $\gamma([a, b])$ and a null-homologous cycle $\Gamma$
in $U$ avoids $\gamma([a, b])$ and winds once around it, Fubini's theorem and Cauchy's integral
formula yield the dual contour representation
\[
  \int_a^b f(\gamma(t))\,w(\gamma(t))\,\gamma'(t)\,dt
    = \frac{1}{2\pi i} \oint_{\Gamma} f(s)\,C_{\gamma, w}(s)\,ds.
\]
Approximating $C_{\gamma, w}$ on $\Gamma$ by a simple-pole rational function
$r(s) = C_0 + \sum_{k=0}^{n-1} w_k / (s - z_k)$ converts this contour integral into the quadrature
sum $\sum_{k=0}^{n-1} w_k f(z_k)$ with explicit uniform and $L^1$ contour error bounds. For a closed
contour cycle $\gamma$, the Cauchy jump identity and a nested contour pair $(\Gamma_{\mathrm{in}},
\Gamma_{\mathrm{out}})$ yield the corresponding two-contour annular representation and error bound.

## Main declarations

* `Quadrature.arcWeightedIntegral`, `Quadrature.intervalWeightedIntegral`,
  `Quadrature.cauchyTransformArc`, `Quadrature.cauchyTransformInterval`,
  `Quadrature.cauchyTransformInterval_eq_cauchyTransformArc`: weighted arc/interval integrals and
  their Cauchy transforms.
* `Quadrature.hasDerivAt_cauchyTransformArc`, `Quadrature.differentiableOn_cauchyTransformArc`,
  `Quadrature.differentiableOn_cauchyTransformInterval`,
  `Quadrature.tendsto_cauchyTransformArc_cobounded`: holomorphicity off the trace and decay at
  infinity.
* `Quadrature.arcWeightedIntegral_eq_inv_two_pi_I_mul_cycleIntegral`,
  `Quadrature.intervalWeightedIntegral_eq_inv_two_pi_I_mul_cycleIntegral`: dual contour integral
  representations.
* `Quadrature.simplePoleRat`, `Quadrature.quadratureSum`, `Quadrature.cycleL1Norm`,
  `Quadrature.inv_two_pi_I_mul_cycleIntegral_simplePoleRat_eq_quadratureSum`,
  `Quadrature.arcWeightedIntegral_sub_quadratureSum_eq`,
  `Quadrature.norm_arcWeightedIntegral_sub_quadratureSum_le`,
  `Quadrature.norm_intervalWeightedIntegral_sub_quadratureSum_le`,
  `Quadrature.norm_arcWeightedIntegral_sub_quadratureSum_le_cycleL1_left`,
  `Quadrature.norm_arcWeightedIntegral_sub_quadratureSum_le_cycleL1_right`: rational quadrature
  residue formula and uniform/$L^1$ error bounds.
* `Quadrature.cauchyTransformCycle`,
  `Quadrature.cauchyTransformCycle_inv_two_pi_I_eq_neg_windingNumber`,
  `Quadrature.cycleIntegral_mul_eq_inv_two_pi_I_mul_cycleIntegral_sub`,
  `Quadrature.norm_cycleIntegral_mul_sub_quadratureSum_le`: closed-contour Cauchy jump and
  two-contour annular quadrature bounds.
* `Quadrature.witnessIntervalWeightedIntegral_id`,
  `Quadrature.witnessIntervalWeightedIntegral_eq_cycleIntegral`,
  `Quadrature.witnessNorm_intervalWeightedIntegral_sub_quadratureSum_le`: concrete witness on
  $[-1, 1]$ with $w \equiv 1$ and $\Gamma = C(0, 2)$.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TauCeti.Contour
open scoped BigOperators Interval Real

namespace Quadrature

/-! ### 1. Weighted arc and interval integrals and Cauchy transforms -/

section Definitions

/-- Weighted contour integral $\int_a^b f(\gamma(t)) w(\gamma(t)) \gamma'(t)\,dt$ along an arc
`γ : ℝ → ℂ`. -/
def arcWeightedIntegral (γ : ℝ → ℂ) (a b : ℝ) (w f : ℂ → ℂ) : ℂ :=
  ∫ t in a..b, f (γ t) * w (γ t) * deriv γ t

/-- Explicit integral definition of `Quadrature.arcWeightedIntegral`. -/
theorem arcWeightedIntegral_def (γ : ℝ → ℂ) (a b : ℝ) (w f : ℂ → ℂ) :
    arcWeightedIntegral γ a b w f = ∫ t in a..b, f (γ t) * w (γ t) * deriv γ t := rfl

@[simp, grind =] theorem arcWeightedIntegral_self (γ : ℝ → ℂ) (a : ℝ) (w f : ℂ → ℂ) :
    arcWeightedIntegral γ a a w f = 0 := by simp [arcWeightedIntegral]

@[simp, grind =] theorem arcWeightedIntegral_zero_left (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) :
    arcWeightedIntegral γ a b 0 f = 0 := by simp [arcWeightedIntegral]

@[simp, grind =] theorem arcWeightedIntegral_zero_right (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ → ℂ) :
    arcWeightedIntegral γ a b w 0 = 0 := by simp [arcWeightedIntegral]

@[simp, grind =] theorem arcWeightedIntegral_neg_right (γ : ℝ → ℂ) (a b : ℝ) (w f : ℂ → ℂ) :
    arcWeightedIntegral γ a b w (-f) = -arcWeightedIntegral γ a b w f := by
  simp [arcWeightedIntegral, intervalIntegral.integral_neg]

/-- Weighted integral $\int_a^b f(t) w(t)\,dt$ of complex-valued functions on a real interval. -/
def intervalWeightedIntegral (a b : ℝ) (w f : ℝ → ℂ) : ℂ :=
  ∫ t in a..b, f t * w t

/-- Explicit integral definition of `Quadrature.intervalWeightedIntegral`. -/
theorem intervalWeightedIntegral_def (a b : ℝ) (w f : ℝ → ℂ) :
    intervalWeightedIntegral a b w f = ∫ t in a..b, f t * w t := rfl

@[simp, grind =] theorem intervalWeightedIntegral_self (a : ℝ) (w f : ℝ → ℂ) :
    intervalWeightedIntegral a a w f = 0 := by simp [intervalWeightedIntegral]

@[simp, grind =] theorem intervalWeightedIntegral_zero_left (a b : ℝ) (f : ℝ → ℂ) :
    intervalWeightedIntegral a b 0 f = 0 := by simp [intervalWeightedIntegral]

@[simp, grind =] theorem intervalWeightedIntegral_zero_right (a b : ℝ) (w : ℝ → ℂ) :
    intervalWeightedIntegral a b w 0 = 0 := by simp [intervalWeightedIntegral]

@[simp, grind =] theorem intervalWeightedIntegral_neg_right (a b : ℝ) (w f : ℝ → ℂ) :
    intervalWeightedIntegral a b w (-f) = -intervalWeightedIntegral a b w f := by
  simp [intervalWeightedIntegral, intervalIntegral.integral_neg]

/-- Cauchy (Stieltjes) transform $\int_a^b \frac{w(\gamma(t)) \gamma'(t)}{s - \gamma(t)}\,dt$ of
a weighted arc `γ : ℝ → ℂ`. -/
def cauchyTransformArc (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in a..b, w (γ t) * deriv γ t / (s - γ t)

/-- Explicit integral definition of `Quadrature.cauchyTransformArc`. -/
theorem cauchyTransformArc_def (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ → ℂ) (s : ℂ) :
    cauchyTransformArc γ a b w s = ∫ t in a..b, w (γ t) * deriv γ t / (s - γ t) := rfl

@[simp, grind =] theorem cauchyTransformArc_self (γ : ℝ → ℂ) (a : ℝ) (w : ℂ → ℂ) (s : ℂ) :
    cauchyTransformArc γ a a w s = 0 := by simp [cauchyTransformArc]

@[simp, grind =] theorem cauchyTransformArc_zero (γ : ℝ → ℂ) (a b : ℝ) (s : ℂ) :
    cauchyTransformArc γ a b 0 s = 0 := by simp [cauchyTransformArc]

@[simp, grind =] theorem cauchyTransformArc_neg (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ → ℂ) (s : ℂ) :
    cauchyTransformArc γ a b (-w) s = -cauchyTransformArc γ a b w s := by
  simp [cauchyTransformArc, neg_div, intervalIntegral.integral_neg]

/-- Cauchy (Stieltjes) transform $\int_a^b \frac{w(t)}{s - t}\,dt$ of a real-interval weight. -/
def cauchyTransformInterval (a b : ℝ) (w : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in a..b, w t / (s - (t : ℂ))

/-- Explicit integral definition of `Quadrature.cauchyTransformInterval`. -/
theorem cauchyTransformInterval_def (a b : ℝ) (w : ℝ → ℂ) (s : ℂ) :
    cauchyTransformInterval a b w s = ∫ t in a..b, w t / (s - (t : ℂ)) := rfl

@[simp, grind =] theorem cauchyTransformInterval_self (a : ℝ) (w : ℝ → ℂ) (s : ℂ) :
    cauchyTransformInterval a a w s = 0 := by simp [cauchyTransformInterval]

@[simp, grind =] theorem cauchyTransformInterval_zero (a b : ℝ) (s : ℂ) :
    cauchyTransformInterval a b 0 s = 0 := by simp [cauchyTransformInterval]

@[simp, grind =] theorem cauchyTransformInterval_neg (a b : ℝ) (w : ℝ → ℂ) (s : ℂ) :
    cauchyTransformInterval a b (-w) s = -cauchyTransformInterval a b w s := by
  simp [cauchyTransformInterval, neg_div, intervalIntegral.integral_neg]

private theorem deriv_ofReal (t : ℝ) : deriv (fun x : ℝ ↦ (x : ℂ)) t = 1 := by
  simpa using ((hasDerivAt_id' t).ofReal_comp).deriv

/-- Specialization of `Quadrature.cauchyTransformArc` along `t ↦ (t : ℂ)` recovers
`Quadrature.cauchyTransformInterval` whenever `w_ext` extends `w`. -/
theorem cauchyTransformInterval_eq_cauchyTransformArc (a b : ℝ) {w : ℝ → ℂ} {w_ext : ℂ → ℂ}
    (hw : ∀ t : ℝ, w_ext t = w t) (s : ℂ) :
    cauchyTransformInterval a b w s = cauchyTransformArc (fun t : ℝ ↦ (t : ℂ)) a b w_ext s := by
  rw [cauchyTransformInterval_def, cauchyTransformArc_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [hw t, deriv_ofReal, mul_one]

/-- Specialization of `Quadrature.arcWeightedIntegral` along `t ↦ (t : ℂ)` recovers
`Quadrature.intervalWeightedIntegral` whenever `w_ext` and `f_ext` extend `w` and `f`. -/
theorem intervalWeightedIntegral_eq_arcWeightedIntegral (a b : ℝ) {w f : ℝ → ℂ}
    {w_ext f_ext : ℂ → ℂ} (hw : ∀ t : ℝ, w_ext t = w t) (hf : ∀ t : ℝ, f_ext t = f t) :
    intervalWeightedIntegral a b w f =
      arcWeightedIntegral (fun t : ℝ ↦ (t : ℂ)) a b w_ext f_ext := by
  rw [intervalWeightedIntegral_def, arcWeightedIntegral_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [hf t, hw t, deriv_ofReal, mul_one]

end Definitions

/-! ### 2. Holomorphicity off the trace and decay at infinity -/

section Analyticity

private theorem cauchy_kernel_hasDerivAt (c z s : ℂ) (hne : s - z ≠ 0) :
    HasDerivAt (fun s' ↦ (s' - z)⁻¹ * c) (-(s - z)⁻¹ ^ 2 * c) s := by
  have hd : HasDerivAt (fun s' ↦ s' - z) 1 s := (hasDerivAt_id' s).sub_const z
  have hinv := (hd.inv hne).congr_deriv (by rw [neg_div, one_div, ← inv_pow])
  exact hinv.mul_const c

/-- Complex derivative of `Quadrature.cauchyTransformArc γ a b w` at every point `s` outside
the compact trace `γ '' Set.uIcc a b`. -/
theorem hasDerivAt_cauchyTransformArc {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ} {s : ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b)
    (hs : s ∉ γ '' Set.uIcc a b) :
    HasDerivAt (cauchyTransformArc γ a b w)
      (-∫ t in a..b, w (γ t) * deriv γ t / (s - γ t) ^ 2) s := by
  have hoff : ∀ t ∈ Set.uIcc a b, γ t ≠ s := fun t ht h ↦ hs ⟨t, ht, h⟩
  obtain ⟨ε, hε_pos, h_dist_lb⟩ := TauCeti.Contour.exists_ball_dist_curve_lower_bound hγ hoff
  have avoid : ∀ s' ∈ Metric.ball s ε, ∀ t ∈ Set.uIcc a b, s' - γ t ≠ 0 := fun s' hs' t ht ↦
    sub_ne_zero.mpr
      (sub_ne_zero.mp (norm_pos_iff.mp (hε_pos.trans_le (h_dist_lb s' hs' t ht)))).symm
  have hnum := (intervalIntegrable_iff.mp hw).aestronglyMeasurable
  have hkern : ∀ s' ∈ Metric.ball s ε, ContinuousOn (fun t ↦ (s' - γ t)⁻¹) (Set.uIcc a b) :=
    fun s' hs' ↦ (continuousOn_const.sub hγ).inv₀ fun t ht ↦ avoid s' hs' t ht
  have hmeas : ∀ g : ℝ → ℂ, ContinuousOn g (Set.uIcc a b) →
      AEStronglyMeasurable (fun t ↦ g t * (w (γ t) * deriv γ t)) (volume.restrict (Ι a b)) :=
    fun g hg ↦ ((hg.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).mul hnum
  have h_eq : cauchyTransformArc γ a b w =
      fun s' ↦ ∫ t in a..b, (s' - γ t)⁻¹ * (w (γ t) * deriv γ t) := by
    funext s'; rw [cauchyTransformArc_def]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [div_eq_mul_inv, mul_comm]
  have h_deriv : (-∫ t in a..b, w (γ t) * deriv γ t / (s - γ t) ^ 2) =
      ∫ t in a..b, -(s - γ t)⁻¹ ^ 2 * (w (γ t) * deriv γ t) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [div_eq_mul_inv, ← inv_pow]; ring
  rw [h_eq, h_deriv]
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F := fun s' t ↦ (s' - γ t)⁻¹ * (w (γ t) * deriv γ t))
    (F' := fun s' t ↦ -(s' - γ t)⁻¹ ^ 2 * (w (γ t) * deriv γ t))
    (bound := fun t ↦ ε⁻¹ ^ 2 * ‖w (γ t) * deriv γ t‖)
    (Metric.ball_mem_nhds s hε_pos) ?_
    (hw.continuousOn_mul (hkern s (Metric.mem_ball_self hε_pos)))
    (hmeas _ (((hkern s (Metric.mem_ball_self hε_pos)).pow 2).neg))
    (Filter.Eventually.of_forall fun t ht s' hs' ↦ by
      rw [norm_mul, norm_neg, norm_pow, norm_inv, norm_sub_rev]
      gcongr
      exact h_dist_lb s' hs' t (uIoc_subset_uIcc ht))
    (hw.norm.const_mul (ε⁻¹ ^ 2))
    (Filter.Eventually.of_forall fun t ht s' hs' ↦
      cauchy_kernel_hasDerivAt (w (γ t) * deriv γ t) (γ t) s'
        (avoid s' hs' t (uIoc_subset_uIcc ht)))).2
  filter_upwards [Metric.ball_mem_nhds s hε_pos] with s' hs'
  exact hmeas _ (hkern s' hs')

/-- **Holomorphicity of the arc Cauchy transform off the trace.** If `γ` is continuous on
`Set.uIcc a b` and `t ↦ w (γ t) * deriv γ t` is interval-integrable on `a..b`, then
`Quadrature.cauchyTransformArc γ a b w` is complex-differentiable on `(γ '' Set.uIcc a b)ᶜ`. -/
theorem differentiableOn_cauchyTransformArc {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b) :
    DifferentiableOn ℂ (cauchyTransformArc γ a b w) (γ '' Set.uIcc a b)ᶜ :=
  fun _ hs ↦ (hasDerivAt_cauchyTransformArc hγ hw hs).differentiableAt.differentiableWithinAt

/-- **Holomorphicity of the interval Cauchy transform off the interval.** If `w : ℝ → ℂ` is
interval-integrable on `a..b`, then `Quadrature.cauchyTransformInterval a b w` is holomorphic on
`(((↑) : ℝ → ℂ) '' Set.uIcc a b)ᶜ`. -/
theorem differentiableOn_cauchyTransformInterval {a b : ℝ} {w : ℝ → ℂ}
    (hw : IntervalIntegrable w MeasureTheory.volume a b) :
    DifferentiableOn ℂ (cauchyTransformInterval a b w) ((((↑) : ℝ → ℂ) '' Set.uIcc a b)ᶜ) := by
  let w_ext : ℂ → ℂ := fun z ↦ w z.re
  have heq : cauchyTransformInterval a b w =
      cauchyTransformArc (fun t : ℝ ↦ (t : ℂ)) a b w_ext := by
    funext s
    exact cauchyTransformInterval_eq_cauchyTransformArc a b (w := w) (w_ext := w_ext)
      (fun t ↦ rfl) s
  have hw_ext : IntervalIntegrable (fun t : ℝ ↦ w_ext (t : ℂ) * deriv (fun x : ℝ ↦ (x : ℂ)) t)
      MeasureTheory.volume a b := by
    simpa [w_ext, deriv_ofReal] using hw
  rw [heq]
  exact differentiableOn_cauchyTransformArc Complex.continuous_ofReal.continuousOn hw_ext

/-- **Decay at infinity of the arc Cauchy transform.** When `γ` is continuous on `Set.uIcc a b`
and `t ↦ w (γ t) * deriv γ t` is interval-integrable on `a..b`, `cauchyTransformArc γ a b w s → 0`
along `Bornology.cobounded ℂ`. -/
theorem tendsto_cauchyTransformArc_cobounded {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b) :
    Filter.Tendsto (cauchyTransformArc γ a b w) (Bornology.cobounded ℂ) (nhds 0) := by
  obtain ⟨R, hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn hγ
  let C : ℝ := ∫ t in Ι a b, ‖w (γ t) * deriv γ t‖
  have hbound : ∀ s : ℂ, R < ‖s‖ → ‖cauchyTransformArc γ a b w s‖ ≤ C / (‖s‖ - R) := by
    intro s hs
    have hcongr : cauchyTransformArc γ a b w s =
        -(∫ t in a..b, (γ t - s)⁻¹ • (w (γ t) * deriv γ t)) := by
      rw [cauchyTransformArc_def, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [smul_eq_mul, ← neg_sub (γ t) s, div_neg, div_eq_mul_inv]; ring
    rw [hcongr, norm_neg]
    exact TauCeti.Contour.norm_integral_inv_sub_smul_le hw
      (fun t ht ↦ hR t (uIoc_subset_uIcc ht)) hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp only [dist_zero_right]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually
    (Filter.eventually_gt_atTop (max R (R + C / ε)))] with s hs
  have hRs : R < ‖s‖ := lt_of_le_of_lt (le_max_left _ _) hs
  have hpos : 0 < ‖s‖ - R := sub_pos.mpr hRs
  calc ‖cauchyTransformArc γ a b w s‖ ≤ C / (‖s‖ - R) := hbound s hRs
    _ < ε := by
        rw [div_lt_iff₀ hpos]
        have h2 : C / ε < ‖s‖ - R := lt_sub_iff_add_lt'.mpr (lt_of_le_of_lt (le_max_right _ _) hs)
        rw [div_lt_iff₀ hε] at h2
        linarith [mul_comm ε (‖s‖ - R)]

end Analyticity

/-! ### 3. Dual contour integral representation via Cauchy's formula and Fubini -/

section DualRepresentation

private theorem integrableOn_arc_cycle_kernel {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b)
    {U : Set ℂ} {f : ℂ → ℂ} (hf : ContinuousOn f U) {Γ : Cycle} (hΓU : Γ.IsIn U)
    (hγ_sub : ∀ t ∈ Set.uIcc a b, γ t ∈ U \ Cycle.trace Γ)
    {η : PiecewiseC1ClosedCurve} (hη : η ∈ FreeAbelianGroup.support Γ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ deriv η p.1 * f (η p.1) * (w (γ p.2) * deriv γ p.2) /
      (η p.1 - γ p.2)) (Ι η.a η.b ×ˢ Ι a b) := by
  have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (uIcc η.a η.b ×ˢ uIcc a b) :=
    continuous_fst.continuousOn
  have hsnd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (uIcc η.a η.b ×ˢ uIcc a b) :=
    continuous_snd.continuousOn
  have hcont_f : ContinuousOn (fun p : ℝ × ℝ ↦ f (η p.1)) (uIcc η.a η.b ×ˢ uIcc a b) :=
    (hf.mono (Cycle.isIn_iff.mp hΓU)).comp
      (η.continuousOn.comp hfst fun _ hp ↦ hp.1)
      fun p hp ↦ Cycle.mem_trace_iff.mpr ⟨η, hη, p.1, hp.1, rfl⟩
  have hcont_den : ContinuousOn (fun p : ℝ × ℝ ↦ η p.1 - γ p.2) (uIcc η.a η.b ×ˢ uIcc a b) :=
    (η.continuousOn.comp hfst fun _ hp ↦ hp.1).sub
      (hγ.comp hsnd fun _ hp ↦ hp.2)
  have hne : ∀ p ∈ uIcc η.a η.b ×ˢ uIcc a b, η p.1 - γ p.2 ≠ 0 := fun p hp h0 ↦ by
    have hη_mem : η p.1 ∈ Cycle.trace Γ := Cycle.mem_trace_iff.mpr ⟨η, hη, p.1, hp.1, rfl⟩
    have hγ_mem : γ p.2 ∉ Cycle.trace Γ := (hγ_sub p.2 hp.2).2
    exact hγ_mem (sub_eq_zero.mp h0 ▸ hη_mem)
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ f (η p.1) / (η p.1 - γ p.2))
      (uIcc η.a η.b ×ˢ uIcc a b) := hcont_f.div hcont_den hne
  have hderiv : IntegrableOn (fun p : ℝ × ℝ ↦ deriv η p.1 * (w (γ p.2) * deriv γ p.2))
      (Ι η.a η.b ×ˢ Ι a b) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact η.intervalIntegrable_deriv.def'.mul_prod hw.def'
  have heq : (fun p : ℝ × ℝ ↦ deriv η p.1 * f (η p.1) * (w (γ p.2) * deriv γ p.2) /
      (η p.1 - γ p.2)) =
      fun p : ℝ × ℝ ↦ (deriv η p.1 * (w (γ p.2) * deriv γ p.2)) •
        (f (η p.1) / (η p.1 - γ p.2)) := by
    funext p; rw [smul_eq_mul]; ring
  rw [heq]
  exact hderiv.smul_continuousOn_of_subset hcont
    (measurableSet_uIoc.prod measurableSet_uIoc) (isCompact_uIcc.prod isCompact_uIcc)
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private theorem intervalIntegrable_arc_cycle_inner {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b)
    {U : Set ℂ} {f : ℂ → ℂ} (hf : ContinuousOn f U) {Γ : Cycle} (hΓU : Γ.IsIn U)
    (hγ_sub : ∀ t ∈ Set.uIcc a b, γ t ∈ U \ Cycle.trace Γ)
    {η : PiecewiseC1ClosedCurve} (hη : η ∈ FreeAbelianGroup.support Γ) :
    IntervalIntegrable (fun t ↦ (w (γ t) * deriv γ t) *
      ∫ r in η.a..η.b, deriv η r * (f (η r) / (η r - γ t))) MeasureTheory.volume a b := by
  have h := integrableOn_arc_cycle_kernel hγ hw hf hΓU hγ_sub hη
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  rw [intervalIntegrable_iff]
  refine (h.integral_prod_right.smul (if η.a ≤ η.b then (1 : ℝ) else -1)).congr
    (ae_of_all _ fun t ↦ ?_)
  dsimp only [Pi.smul_apply]
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, Complex.real_smul, Complex.real_smul]
  have hI :
      (∫ x in Ι η.a η.b,
        deriv (Function.extend Subtype.val η.toFun 0) x *
          f (Function.extend Subtype.val η.toFun 0 x) *
          (w (γ t) * deriv γ t) / (Function.extend Subtype.val η.toFun 0 x - γ t)) =
      (w (γ t) * deriv γ t) *
        ∫ x in Ι η.a η.b,
          deriv (Function.extend Subtype.val η.toFun 0) x *
            (f (Function.extend Subtype.val η.toFun 0 x) /
              (Function.extend Subtype.val η.toFun 0 x - γ t)) := by
    rw [← MeasureTheory.integral_const_mul (w (γ t) * deriv γ t)]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    ring
  rw [hI]
  ring

/-- **Dual contour integral representation of a weighted arc integral.** Let `γ` be continuous on
`Set.uIcc a b` with `t ↦ w (γ t) * deriv γ t` interval-integrable on `a..b`, `f` holomorphic on an
open set `U`, and `Γ` a null-homologous cycle in `U` avoiding `γ '' Set.uIcc a b` with winding
number `1` around every `γ t`. Then `arcWeightedIntegral γ a b w f` equals
`(2πi)⁻¹ * Cycle.integral (fun s ↦ f s * cauchyTransformArc γ a b w s) Γ`. -/
theorem arcWeightedIntegral_eq_inv_two_pi_I_mul_cycleIntegral {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {Γ : Cycle} (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U)
    (hγ_sub : ∀ t ∈ Set.uIcc a b, γ t ∈ U \ Cycle.trace Γ)
    (hγ_wind : ∀ t ∈ Set.uIcc a b, Cycle.windingNumber (γ t) Γ = 1) :
    arcWeightedIntegral γ a b w f =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ f s * cauchyTransformArc γ a b w s) Γ := by
  have hswap : ∀ η ∈ FreeAbelianGroup.support Γ,
      (∫ r in η.a..η.b, deriv η r • (f (η r) * cauchyTransformArc γ a b w (η r))) =
        ∫ t in a..b, (w (γ t) * deriv γ t) *
          ∫ r in η.a..η.b, deriv η r * (f (η r) / (η r - γ t)) := by
    intro η hη
    have hint : IntegrableOn (Function.uncurry fun r t : ℝ ↦
        deriv η r * f (η r) * (w (γ t) * deriv γ t) / (η r - γ t)) (Ι η.a η.b ×ˢ Ι a b) :=
      integrableOn_arc_cycle_kernel hγ hw hf.continuousOn hΓU hγ_sub hη
    have h1 : (∫ r in η.a..η.b, deriv η r • (f (η r) * cauchyTransformArc γ a b w (η r))) =
        ∫ r in η.a..η.b, ∫ t in a..b,
          deriv η r * f (η r) * (w (γ t) * deriv γ t) / (η r - γ t) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [cauchyTransformArc_def, smul_eq_mul, ← mul_assoc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [h1, MeasureTheory.intervalIntegral_intervalIntegral_swap hint]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  have hsum_int :
      Cycle.integral (fun s ↦ f s * cauchyTransformArc γ a b w s) Γ =
        ∫ t in a..b, (w (γ t) * deriv γ t) * Cycle.integral (fun s ↦ f s / (s - γ t)) Γ := by
    rw [Cycle.integral_eq_sum_support]
    calc ∑ η ∈ FreeAbelianGroup.support Γ,
          FreeAbelianGroup.coeff η Γ •
            ∫ r in η.a..η.b, deriv η r • (f (η r) * cauchyTransformArc γ a b w (η r))
        = ∑ η ∈ FreeAbelianGroup.support Γ,
            ∫ t in a..b, (FreeAbelianGroup.coeff η Γ : ℂ) • ((w (γ t) * deriv γ t) *
              ∫ r in η.a..η.b, deriv η r * (f (η r) / (η r - γ t))) := by
          refine Finset.sum_congr rfl fun η hη ↦ ?_
          rw [hswap η hη, ← Int.cast_smul_eq_zsmul ℂ, intervalIntegral.integral_smul]
      _ = ∫ t in a..b, ∑ η ∈ FreeAbelianGroup.support Γ,
            (FreeAbelianGroup.coeff η Γ : ℂ) • ((w (γ t) * deriv γ t) *
              ∫ r in η.a..η.b, deriv η r * (f (η r) / (η r - γ t))) := by
          symm
          exact intervalIntegral.integral_finsetSum fun η hη ↦
            (intervalIntegrable_arc_cycle_inner hγ hw hf.continuousOn hΓU hγ_sub hη).smul
              (FreeAbelianGroup.coeff η Γ : ℂ)
      _ = ∫ t in a..b, (w (γ t) * deriv γ t) * Cycle.integral (fun s ↦ f s / (s - γ t)) Γ := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [Cycle.integral_eq_sum_support, Finset.mul_sum]
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          simp only [← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]; ring
  rw [hsum_int, ← intervalIntegral.integral_const_mul, arcWeightedIntegral_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hcif := Cycle.cauchyIntegralFormula_nullHomologous hU hf hΓU hnull (hγ_sub t ht).2
  rw [hcif, hγ_wind t ht, mul_one]
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp [hne]

/-- **Dual contour integral representation on a real interval `[a, b]`.** Specialization of
`Quadrature.arcWeightedIntegral_eq_inv_two_pi_I_mul_cycleIntegral` to `γ(t) = (t : ℂ)` on
`Set.Icc a b` for `a ≤ b`. -/
theorem intervalWeightedIntegral_eq_inv_two_pi_I_mul_cycleIntegral {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℂ} (hw : IntervalIntegrable w MeasureTheory.volume a b) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {Γ : Cycle} (hΓU : Γ.IsIn U)
    (hnull : Γ.IsNullHomologous U)
    (hIcc_sub : ∀ t ∈ Set.Icc a b, (t : ℂ) ∈ U \ Cycle.trace Γ)
    (hIcc_wind : ∀ t ∈ Set.Icc a b, Cycle.windingNumber (t : ℂ) Γ = 1) :
    intervalWeightedIntegral a b w (fun t : ℝ ↦ f (t : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ f s * cauchyTransformInterval a b w s) Γ := by
  let w_ext : ℂ → ℂ := fun z ↦ w z.re
  have hw_ext : IntervalIntegrable (fun t : ℝ ↦ w_ext (t : ℂ) * deriv (fun x : ℝ ↦ (x : ℂ)) t)
      MeasureTheory.volume a b := by
    simpa [w_ext, deriv_ofReal] using hw
  have heq := arcWeightedIntegral_eq_inv_two_pi_I_mul_cycleIntegral
    (γ := fun t : ℝ ↦ (t : ℂ)) (a := a) (b := b) (w := w_ext)
    Complex.continuous_ofReal.continuousOn hw_ext hU hf hΓU hnull
    (fun t ht ↦ hIcc_sub t (Set.uIcc_of_le hab ▸ ht))
    (fun t ht ↦ hIcc_wind t (Set.uIcc_of_le hab ▸ ht))
  rw [intervalWeightedIntegral_eq_arcWeightedIntegral a b
    (w := w) (f := fun t : ℝ ↦ f (t : ℂ)) (w_ext := w_ext) (f_ext := f)
    (fun _ ↦ rfl) (fun _ ↦ rfl)]
  have hc : (fun s ↦ f s * cauchyTransformInterval a b w s) =
      fun s ↦ f s * cauchyTransformArc (fun t : ℝ ↦ (t : ℂ)) a b w_ext s := by
    funext s
    rw [cauchyTransformInterval_eq_cauchyTransformArc a b (w := w) (w_ext := w_ext) (fun _ ↦ rfl)]
  rw [hc]
  exact heq

end DualRepresentation

/-! ### 4. Simple-pole rational quadrature formula and uniform / $L^1$ error bounds -/

section RationalQuadrature

/-- Simple-pole rational approximation $r(s) = C_0 + \sum_{k=0}^{n-1} \frac{w_k}{s - z_k}$ with
constant part `C₀`, poles `poles`, and residues `res`. -/
def simplePoleRat {n : ℕ} (C₀ : ℂ) (poles res : Fin n → ℂ) (s : ℂ) : ℂ :=
  C₀ + ∑ k : Fin n, res k / (s - poles k)

/-- Explicit sum expansion of `Quadrature.simplePoleRat`. -/
theorem simplePoleRat_def {n : ℕ} (C₀ : ℂ) (poles res : Fin n → ℂ) (s : ℂ) :
    simplePoleRat C₀ poles res s = C₀ + ∑ k : Fin n, res k / (s - poles k) := rfl

@[simp, grind =]
theorem simplePoleRat_fin_zero (C₀ : ℂ) (poles res : Fin 0 → ℂ) (s : ℂ) :
    simplePoleRat C₀ poles res s = C₀ := by simp [simplePoleRat]

@[simp, grind =]
theorem simplePoleRat_res_zero {n : ℕ} (C₀ : ℂ) (poles : Fin n → ℂ) (s : ℂ) :
    simplePoleRat C₀ poles 0 s = C₀ := by simp [simplePoleRat]

@[simp, grind =]
theorem simplePoleRat_fin_one (C₀ : ℂ) (poles res : Fin 1 → ℂ) (s : ℂ) :
    simplePoleRat C₀ poles res s = C₀ + res 0 / (s - poles 0) := by simp [simplePoleRat]

/-- Finite rational quadrature rule $Q_n(f) = \sum_{k=0}^{n-1} w_k f(z_k)$. -/
def quadratureSum {n : ℕ} (f : ℂ → ℂ) (poles res : Fin n → ℂ) : ℂ :=
  ∑ k : Fin n, res k * f (poles k)

/-- Explicit sum expansion of `Quadrature.quadratureSum`. -/
theorem quadratureSum_def {n : ℕ} (f : ℂ → ℂ) (poles res : Fin n → ℂ) :
    quadratureSum f poles res = ∑ k : Fin n, res k * f (poles k) := rfl

@[simp, grind =]
theorem quadratureSum_zero {n : ℕ} (poles res : Fin n → ℂ) :
    quadratureSum 0 poles res = 0 := by simp [quadratureSum]

@[simp, grind =]
theorem quadratureSum_fin_zero (f : ℂ → ℂ) (poles res : Fin 0 → ℂ) :
    quadratureSum f poles res = 0 := by simp [quadratureSum]

@[simp, grind =]
theorem quadratureSum_res_zero {n : ℕ} (f : ℂ → ℂ) (poles : Fin n → ℂ) :
    quadratureSum f poles 0 = 0 := by simp [quadratureSum]

@[simp, grind =]
theorem quadratureSum_fin_one (f : ℂ → ℂ) (poles res : Fin 1 → ℂ) :
    quadratureSum f poles res = res 0 * f (poles 0) := by simp [quadratureSum]

/-- `Quadrature.quadratureSum` depends on `f` only through its values at `poles`. -/
theorem quadratureSum_congr {n : ℕ} {f g : ℂ → ℂ} {poles res : Fin n → ℂ}
    (hfg : ∀ k : Fin n, f (poles k) = g (poles k)) :
    quadratureSum f poles res = quadratureSum g poles res :=
  Finset.sum_congr rfl fun k _ ↦ by rw [hfg k]

/-- Multiplicity-weighted contour $L^1$ norm
$\sum_\eta |\mathrm{coeff}(\eta, \Gamma)| \int_{\mathcal{I}(\eta.a, \eta.b)}
\|g(\eta(t))\| \|\eta'(t)\|\,dt$ of `g` along a cycle `Γ`. -/
def cycleL1Norm (g : ℂ → ℂ) (Γ : Cycle) : ℝ :=
  ∑ η ∈ FreeAbelianGroup.support Γ,
    |(FreeAbelianGroup.coeff η Γ : ℝ)| * ∫ t in Ι η.a η.b, ‖g (η t)‖ * ‖deriv η t‖

/-- Explicit support-sum formula for `Quadrature.cycleL1Norm`. -/
theorem cycleL1Norm_def (g : ℂ → ℂ) (Γ : Cycle) :
    cycleL1Norm g Γ = ∑ η ∈ FreeAbelianGroup.support Γ,
      |(FreeAbelianGroup.coeff η Γ : ℝ)| * ∫ t in Ι η.a η.b, ‖g (η t)‖ * ‖deriv η t‖ := rfl

@[simp, grind =]
theorem cycleL1Norm_zero (g : ℂ → ℂ) : cycleL1Norm g (0 : Cycle) = 0 := by simp [cycleL1Norm]

@[simp, grind =]
theorem cycleL1Norm_neg (g : ℂ → ℂ) (Γ : Cycle) :
    cycleL1Norm g (-Γ) = cycleL1Norm g Γ := by simp [cycleL1Norm]

@[simp, grind =]
theorem cycleL1Norm_zero_fun (Γ : Cycle) : cycleL1Norm 0 Γ = 0 := by simp [cycleL1Norm]

/-- The cycle $L^1$ norm is nonnegative. -/
theorem cycleL1Norm_nonneg (g : ℂ → ℂ) (Γ : Cycle) : 0 ≤ cycleL1Norm g Γ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ by positivity)

@[simp, grind =]
theorem cycleL1Norm_const_one (Γ : Cycle) :
    cycleL1Norm (fun _ ↦ 1) Γ = cycleLength Γ := by
  rw [cycleL1Norm_def, cycleLength_def]; simp

/-- **Simple-pole residue evaluation of rational quadrature.** When `Γ` is null-homologous in `U`,
avoids every pole `poles k`, and satisfies `windingNumber (poles k) Γ = 1`, the normalized cycle
integral `(2πi)⁻¹ * Cycle.integral (fun s ↦ f s * simplePoleRat C₀ poles res s) Γ` equals
`Quadrature.quadratureSum f poles res`. -/
theorem inv_two_pi_I_mul_cycleIntegral_simplePoleRat_eq_quadratureSum {n : ℕ} {U : Set ℂ}
    (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {Γ : Cycle} (hΓU : Γ.IsIn U)
    (hnull : Γ.IsNullHomologous U) {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ f s * simplePoleRat C₀ poles res s) Γ =
      quadratureSum f poles res := by
  have hcongr : EqOn (fun s ↦ f s * simplePoleRat C₀ poles res s)
      (fun s ↦ simplePoleRat C₀ poles res s • f s) (Cycle.trace Γ) := fun s _ ↦ by
    dsimp only; rw [smul_eq_mul, mul_comm]
  rw [Cycle.integral_congr hcongr]
  simpa only [smul_eq_mul, quadratureSum] using
    inv_two_pi_I_smul_cycleIntegral_simplePole_eq_sum hU hf hΓU hnull hpoles hwind
      (r := simplePoleRat C₀ poles res) (C₀ := C₀) (fun _ _ ↦ rfl)

private theorem continuousOn_simplePoleRat {n : ℕ} {S : Set ℂ} (C₀ : ℂ) {poles res : Fin n → ℂ}
    (hp : ∀ k : Fin n, poles k ∉ S) : ContinuousOn (simplePoleRat C₀ poles res) S := by
  classical
  have hsum : ContinuousOn (fun s ↦ ∑ k : Fin n, res k / (s - poles k)) S := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert k T hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun s hs ↦
        sub_ne_zero.mpr fun h : s = poles k ↦ hp k (h ▸ hs)).add ih
  exact (continuousOn_const.add hsum).congr fun s _ ↦ (simplePoleRat_def C₀ poles res s).symm

private theorem norm_inv_two_pi_I' : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

private theorem norm_cycleIntegral_mul_le_cycleL1Norm_mul {g h : ℂ → ℂ} {Γ : Cycle} {M : ℝ}
    (hg : ContinuousOn g (Cycle.trace Γ)) (hM : ∀ s ∈ Cycle.trace Γ, ‖h s‖ ≤ M) :
    ‖Cycle.integral (fun s ↦ h s * g s) Γ‖ ≤ cycleL1Norm g Γ * M := by
  have hgen : ∀ η ∈ FreeAbelianGroup.support Γ,
      ‖∫ t in η.a..η.b, deriv η t • (h (η t) * g (η t))‖ ≤
        (∫ t in Ι η.a η.b, ‖g (η t)‖ * ‖deriv η t‖) * M := by
    intro η hη
    have hint_g : IntervalIntegrable (fun t ↦ ‖g (η t)‖ * ‖deriv η t‖) MeasureTheory.volume
        η.a η.b := by
      have hn := (Cycle.intervalIntegrable_of_mem_support hg hη).norm
      convert hn using 2 with t
      rw [norm_smul, mul_comm]
    have hbound : ∀ᵐ t ∂volume.restrict (Ι η.a η.b),
        ‖deriv η t • (h (η t) * g (η t))‖ ≤ (‖g (η t)‖ * ‖deriv η t‖) * M :=
      ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ by
        rw [smul_eq_mul, norm_mul, norm_mul]
        calc ‖deriv η t‖ * (‖h (η t)‖ * ‖g (η t)‖)
            = (‖g (η t)‖ * ‖deriv η t‖) * ‖h (η t)‖ := by ring
          _ ≤ (‖g (η t)‖ * ‖deriv η t‖) * M := by
              gcongr; exact hM _ (Cycle.mem_trace_iff.mpr ⟨η, hη, t, uIoc_subset_uIcc ht, rfl⟩)
    calc ‖∫ t in η.a..η.b, deriv η t • (h (η t) * g (η t))‖
        ≤ ∫ t in Ι η.a η.b, ‖deriv η t • (h (η t) * g (η t))‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ t in Ι η.a η.b, (‖g (η t)‖ * ‖deriv η t‖) * M :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hint_g.mul_const M).def'
            hbound
      _ = (∫ t in Ι η.a η.b, ‖g (η t)‖ * ‖deriv η t‖) * M := integral_mul_const M _
  rw [Cycle.integral_eq_sum_support, cycleL1Norm_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun η hη ↦ ?_)
  rw [norm_zsmul ℝ, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hgen η hη) (abs_nonneg _)

/-- **Exact contour remainder identity for rational quadrature of a weighted arc integral.** -/
theorem arcWeightedIntegral_sub_quadratureSum_eq {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {Γ : Cycle} (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U)
    (hγ_sub : ∀ t ∈ Set.uIcc a b, γ t ∈ U \ Cycle.trace Γ)
    (hγ_wind : ∀ t ∈ Set.uIcc a b, Cycle.windingNumber (γ t) Γ = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) :
    arcWeightedIntegral γ a b w f - quadratureSum f poles res =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ f s * (cauchyTransformArc γ a b w s -
          simplePoleRat C₀ poles res s)) Γ := by
  have htrace_sub : Cycle.trace Γ ⊆ (γ '' Set.uIcc a b)ᶜ := fun s hs ⟨t, ht, hst⟩ ↦
    (hγ_sub t ht).2 (hst ▸ hs)
  have hf_cont : ContinuousOn f (Cycle.trace Γ) := hf.continuousOn.mono (Cycle.isIn_iff.mp hΓU)
  have hc_cont : ContinuousOn (cauchyTransformArc γ a b w) (Cycle.trace Γ) :=
    (differentiableOn_cauchyTransformArc hγ hw).continuousOn.mono htrace_sub
  have hr_cont : ContinuousOn (simplePoleRat C₀ poles res) (Cycle.trace Γ) :=
    continuousOn_simplePoleRat C₀ hpoles
  rw [arcWeightedIntegral_eq_inv_two_pi_I_mul_cycleIntegral hγ hw hU hf hΓU hnull hγ_sub hγ_wind,
    ← inv_two_pi_I_mul_cycleIntegral_simplePoleRat_eq_quadratureSum hU hf hΓU hnull hpoles hwind
      (C₀ := C₀),
    ← mul_sub,
    ← Cycle.integral_sub (f := fun s ↦ f s * cauchyTransformArc γ a b w s)
      (g := fun s ↦ f s * simplePoleRat C₀ poles res s) (hf_cont.mul hc_cont) (hf_cont.mul hr_cont)]
  congr 1
  exact Cycle.integral_congr fun s _ ↦ (mul_sub (f s) _ _).symm

/-- **Uniform contour error bound for rational quadrature of a weighted arc integral.** -/
theorem norm_arcWeightedIntegral_sub_quadratureSum_le {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {Γ : Cycle} (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U)
    (hγ_sub : ∀ t ∈ Set.uIcc a b, γ t ∈ U \ Cycle.trace Γ)
    (hγ_wind : ∀ t ∈ Set.uIcc a b, Cycle.windingNumber (γ t) Γ = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) {ε M : ℝ}
    (hε : ∀ s ∈ Cycle.trace Γ,
      ‖cauchyTransformArc γ a b w s - simplePoleRat C₀ poles res s‖ ≤ ε)
    (hM : ∀ s ∈ Cycle.trace Γ, ‖f s‖ ≤ M) :
    ‖arcWeightedIntegral γ a b w f - quadratureSum f poles res‖ ≤
      (ε / (2 * Real.pi)) * cycleLength Γ * M := by
  rw [arcWeightedIntegral_sub_quadratureSum_eq hγ hw hU hf hΓU hnull hγ_sub hγ_wind hpoles hwind
      (C₀ := C₀),
    norm_mul, norm_inv_two_pi_I']
  have hbound := norm_cycleIntegral_le_cycleLength_mul (Γ := Γ) (M := M * ε)
    (f := fun s ↦ f s * (cauchyTransformArc γ a b w s - simplePoleRat C₀ poles res s))
    fun s hs ↦ by
      rw [norm_mul]
      exact mul_le_mul (hM s hs) (hε s hs) (norm_nonneg _) ((norm_nonneg _).trans (hM s hs))
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)

/-- **Uniform contour error bound for rational quadrature on a real interval `[a, b]`.** -/
theorem norm_intervalWeightedIntegral_sub_quadratureSum_le {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℂ} (hw : IntervalIntegrable w MeasureTheory.volume a b) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {Γ : Cycle} (hΓU : Γ.IsIn U)
    (hnull : Γ.IsNullHomologous U)
    (hIcc_sub : ∀ t ∈ Set.Icc a b, (t : ℂ) ∈ U \ Cycle.trace Γ)
    (hIcc_wind : ∀ t ∈ Set.Icc a b, Cycle.windingNumber (t : ℂ) Γ = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) {ε M : ℝ}
    (hε : ∀ s ∈ Cycle.trace Γ,
      ‖cauchyTransformInterval a b w s - simplePoleRat C₀ poles res s‖ ≤ ε)
    (hM : ∀ s ∈ Cycle.trace Γ, ‖f s‖ ≤ M) :
    ‖intervalWeightedIntegral a b w (fun t : ℝ ↦ f (t : ℂ)) - quadratureSum f poles res‖ ≤
      (ε / (2 * Real.pi)) * cycleLength Γ * M := by
  let w_ext : ℂ → ℂ := fun z ↦ w z.re
  have hw_ext : IntervalIntegrable (fun t : ℝ ↦ w_ext (t : ℂ) * deriv (fun x : ℝ ↦ (x : ℂ)) t)
      MeasureTheory.volume a b := by
    simpa [w_ext, deriv_ofReal] using hw
  have hbd := norm_arcWeightedIntegral_sub_quadratureSum_le
    (γ := fun t : ℝ ↦ (t : ℂ)) (a := a) (b := b) (w := w_ext)
    Complex.continuous_ofReal.continuousOn hw_ext hU hf hΓU hnull
    (fun t ht ↦ hIcc_sub t (Set.uIcc_of_le hab ▸ ht))
    (fun t ht ↦ hIcc_wind t (Set.uIcc_of_le hab ▸ ht))
    hpoles hwind (C₀ := C₀) (poles := poles) (res := res) (ε := ε) (M := M)
    (fun s hs ↦ by
      rw [← cauchyTransformInterval_eq_cauchyTransformArc a b (w := w) (w_ext := w_ext)
        (fun t ↦ rfl)]
      exact hε s hs) hM
  rwa [← intervalWeightedIntegral_eq_arcWeightedIntegral a b (fun t ↦ rfl) (fun t ↦ rfl)] at hbd

/-- **Left-$L^1$ contour error bound for rational quadrature.** Bounds the quadrature error by the
contour $L^1$ norm of `cauchyTransformArc γ a b w - simplePoleRat C₀ poles res` times the uniform
bound `M` of `f` on `Cycle.trace Γ`. -/
theorem norm_arcWeightedIntegral_sub_quadratureSum_le_cycleL1_left {γ : ℝ → ℂ} {a b : ℝ}
    {w : ℂ → ℂ} (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {Γ : Cycle} (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U)
    (hγ_sub : ∀ t ∈ Set.uIcc a b, γ t ∈ U \ Cycle.trace Γ)
    (hγ_wind : ∀ t ∈ Set.uIcc a b, Cycle.windingNumber (γ t) Γ = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) {M : ℝ}
    (hM : ∀ s ∈ Cycle.trace Γ, ‖f s‖ ≤ M) :
    ‖arcWeightedIntegral γ a b w f - quadratureSum f poles res‖ ≤
      (2 * Real.pi)⁻¹ *
        cycleL1Norm (fun s ↦ cauchyTransformArc γ a b w s - simplePoleRat C₀ poles res s) Γ *
          M := by
  have htrace_sub : Cycle.trace Γ ⊆ (γ '' Set.uIcc a b)ᶜ := fun s hs ⟨t, ht, hst⟩ ↦
    (hγ_sub t ht).2 (hst ▸ hs)
  have hg_cont : ContinuousOn
      (fun s ↦ cauchyTransformArc γ a b w s - simplePoleRat C₀ poles res s) (Cycle.trace Γ) :=
    ((differentiableOn_cauchyTransformArc hγ hw).continuousOn.mono htrace_sub).sub
      (continuousOn_simplePoleRat C₀ hpoles)
  rw [arcWeightedIntegral_sub_quadratureSum_eq hγ hw hU hf hΓU hnull hγ_sub hγ_wind hpoles hwind
      (C₀ := C₀),
    norm_mul, norm_inv_two_pi_I', mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_cycleIntegral_mul_le_cycleL1Norm_mul hg_cont hM)
    (by positivity)

/-- **Right-$L^1$ contour error bound for rational quadrature.** Bounds the quadrature error by the
uniform rational approximation error `ε` on `Cycle.trace Γ` times the contour $L^1$ norm of `f` on
`Γ`. -/
theorem norm_arcWeightedIntegral_sub_quadratureSum_le_cycleL1_right {γ : ℝ → ℂ} {a b : ℝ}
    {w : ℂ → ℂ} (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {Γ : Cycle} (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U)
    (hγ_sub : ∀ t ∈ Set.uIcc a b, γ t ∈ U \ Cycle.trace Γ)
    (hγ_wind : ∀ t ∈ Set.uIcc a b, Cycle.windingNumber (γ t) Γ = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) {ε : ℝ}
    (hε : ∀ s ∈ Cycle.trace Γ,
      ‖cauchyTransformArc γ a b w s - simplePoleRat C₀ poles res s‖ ≤ ε) :
    ‖arcWeightedIntegral γ a b w f - quadratureSum f poles res‖ ≤
      (2 * Real.pi)⁻¹ * ε * cycleL1Norm f Γ := by
  have hf_cont : ContinuousOn f (Cycle.trace Γ) := hf.continuousOn.mono (Cycle.isIn_iff.mp hΓU)
  rw [arcWeightedIntegral_sub_quadratureSum_eq hγ hw hU hf hΓU hnull hγ_sub hγ_wind hpoles hwind
      (C₀ := C₀)]
  have hcomm : Cycle.integral (fun s ↦ f s * (cauchyTransformArc γ a b w s -
      simplePoleRat C₀ poles res s)) Γ =
      Cycle.integral (fun s ↦ (cauchyTransformArc γ a b w s -
        simplePoleRat C₀ poles res s) * f s) Γ :=
    Cycle.integral_congr fun s _ ↦ mul_comm _ _
  rw [hcomm, norm_mul, norm_inv_two_pi_I']
  refine (mul_le_mul_of_nonneg_left (norm_cycleIntegral_mul_le_cycleL1Norm_mul hf_cont hε)
    (by positivity)).trans_eq (by ring)

end RationalQuadrature

/-! ### 5. Closed-contour Cauchy jump and two-contour annular quadrature -/

section CycleCauchyTransform

/-- Cauchy transform $\oint_{\gamma} \frac{w(z)}{s - z}\,dz$ of a closed contour cycle `γ` with
weight `w`. -/
def cauchyTransformCycle (γ : Cycle) (w : ℂ → ℂ) (s : ℂ) : ℂ :=
  Cycle.integral (fun z ↦ w z / (s - z)) γ

/-- Explicit cycle-integral definition of `Quadrature.cauchyTransformCycle`. -/
theorem cauchyTransformCycle_def (γ : Cycle) (w : ℂ → ℂ) (s : ℂ) :
    cauchyTransformCycle γ w s = Cycle.integral (fun z ↦ w z / (s - z)) γ := rfl

@[simp, grind =]
theorem cauchyTransformCycle_zero_cycle (w : ℂ → ℂ) (s : ℂ) :
    cauchyTransformCycle (0 : Cycle) w s = 0 := by simp [cauchyTransformCycle]

@[simp, grind =]
theorem cauchyTransformCycle_zero_weight (γ : Cycle) (s : ℂ) :
    cauchyTransformCycle γ 0 s = 0 := by
  simpa [cauchyTransformCycle_def] using Cycle.integral_smul (0 : ℂ) (fun _ ↦ (0 : ℂ)) γ

@[simp, grind =]
theorem cauchyTransformCycle_neg_cycle (γ : Cycle) (w : ℂ → ℂ) (s : ℂ) :
    cauchyTransformCycle (-γ) w s = -cauchyTransformCycle γ w s := by
  simp [cauchyTransformCycle]

@[simp, grind =]
theorem cauchyTransformCycle_neg_weight (γ : Cycle) (w : ℂ → ℂ) (s : ℂ) :
    cauchyTransformCycle γ (-w) s = -cauchyTransformCycle γ w s := by
  rw [cauchyTransformCycle_def, cauchyTransformCycle_def]
  have hsmul := Cycle.integral_smul (-1 : ℂ) (fun z ↦ w z / (s - z)) γ
  simp only [smul_eq_mul, neg_one_mul] at hsmul
  rw [← hsmul]
  exact Cycle.integral_congr fun z _ ↦ neg_div (s - z) (w z)

/-- **Cauchy jump identity for a cycle.** For every point `s ∉ Cycle.trace γ`, the normalized cycle
Cauchy transform with constant weight `(2πi)⁻¹` equals minus the winding number of `γ` around
`s`. -/
theorem cauchyTransformCycle_inv_two_pi_I_eq_neg_windingNumber (γ : Cycle) {s : ℂ}
    (hs : s ∉ Cycle.trace γ) :
    cauchyTransformCycle γ (fun _ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹) s =
      -Cycle.windingNumber s γ := by
  rw [Cycle.windingNumber_eq_integral_of_not_mem_trace γ hs, cauchyTransformCycle_def]
  have hsmul := Cycle.integral_smul (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹)
    (fun z ↦ (z - s)⁻¹) γ
  simp only [smul_eq_mul] at hsmul
  rw [← neg_mul, ← hsmul]
  exact Cycle.integral_congr fun z _ ↦ by
    have hsub_eq : s - z = -z + s := by ring
    have hneg_inv : (-z + s)⁻¹ = -(z - s)⁻¹ := by
      rw [show -z + s = -(z - s) by ring, inv_neg]
    rw [hsub_eq, div_eq_mul_inv, hneg_inv]; ring

private theorem trace_sub_subset_union' (Γ_in Γ_out : Cycle) :
    Cycle.trace (Γ_out - Γ_in) ⊆ Cycle.trace Γ_in ∪ Cycle.trace Γ_out := by
  rw [sub_eq_add_neg]
  exact (Cycle.trace_add_subset Γ_out (-Γ_in)).trans (by rw [Cycle.trace_neg, Set.union_comm])

private theorem isIn_sub_of_isIn {U : Set ℂ} {Γ_in Γ_out : Cycle} (h_in : Γ_in.IsIn U)
    (h_out : Γ_out.IsIn U) : (Γ_out - Γ_in).IsIn U := by
  rw [sub_eq_add_neg]; exact h_out.add (Cycle.isIn_neg_iff.mpr h_in)

/-- Continuity of `cauchyTransformCycle γ w` on any set disjoint from `Cycle.trace γ`. -/
private theorem continuousOn_cauchyTransformCycle {γ : Cycle} {w : ℂ → ℂ}
    (hw : ContinuousOn w (Cycle.trace γ)) {S : Set ℂ}
    (hdisj : ∀ s ∈ S, s ∉ Cycle.trace γ) : ContinuousOn (cauchyTransformCycle γ w) S := by
  have hdiff : DifferentiableOn ℂ (cauchyTransformCycle γ w) (Cycle.trace γ)ᶜ := by
    intro s hs
    have hsum_eq : cauchyTransformCycle γ w = fun s' ↦ ∑ η ∈ FreeAbelianGroup.support γ,
        (FreeAbelianGroup.coeff η γ : ℂ) * cauchyTransformArc η η.a η.b w s' := by
      funext s'
      rw [cauchyTransformCycle_def, Cycle.integral_eq_sum_support]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [cauchyTransformArc_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
      congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by rw [smul_eq_mul]; ring
    rw [hsum_eq]
    refine (DifferentiableAt.fun_sum fun η hη ↦ ?_).differentiableWithinAt
    have hsη : s ∉ η '' Set.uIcc η.a η.b := fun hmem ↦
      hs (Cycle.mem_trace_iff.mpr ⟨η, hη, hmem⟩)
    have hwη : IntervalIntegrable (fun t ↦ w (η t) * deriv η t) MeasureTheory.volume η.a η.b := by
      simpa only [smul_eq_mul, mul_comm] using Cycle.intervalIntegrable_of_mem_support hw hη
    exact (hasDerivAt_cauchyTransformArc η.continuousOn hwη hsη).differentiableAt.const_mul _
  exact hdiff.continuousOn.mono fun s hs ↦ hdisj s hs

/-- **Two-contour representation of a weighted closed-cycle integral.** If `f` is holomorphic on an
open set `U`, `w` is continuous on `Cycle.trace γ`, `Γ_in, Γ_out` are cycles in `U` avoiding
`Cycle.trace γ` such that `Γ_out - Γ_in` is null-homologous in `U`, and
`Cycle.windingNumber z Γ_in = 0`, `Cycle.windingNumber z Γ_out = 1` for all `z ∈ Cycle.trace γ`,
then `Cycle.integral (fun z ↦ f z * w z) γ` equals
`(2πi)⁻¹ * Cycle.integral (fun s ↦ f s * cauchyTransformCycle γ w s) (Γ_out - Γ_in)`. -/
theorem cycleIntegral_mul_eq_inv_two_pi_I_mul_cycleIntegral_sub {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : Cycle} {w : ℂ → ℂ}
    (hw : ContinuousOn w (Cycle.trace γ)) {Γ_in Γ_out : Cycle}
    (h_in : Γ_in.IsIn U) (h_out : Γ_out.IsIn U)
    (hnull : (Γ_out - Γ_in).IsNullHomologous U)
    (hdisj : ∀ z ∈ Cycle.trace γ, z ∉ Cycle.trace Γ_in ∧ z ∉ Cycle.trace Γ_out)
    (hwind : ∀ z ∈ Cycle.trace γ,
      Cycle.windingNumber z Γ_in = 0 ∧ Cycle.windingNumber z Γ_out = 1) :
    Cycle.integral (fun z ↦ f z * w z) γ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ f s * cauchyTransformCycle γ w s) (Γ_out - Γ_in) := by
  let Γ := Γ_out - Γ_in
  have hΓU : Γ.IsIn U := isIn_sub_of_isIn h_in h_out
  have hF_cont : ContinuousOn (Function.uncurry fun s z : ℂ ↦ f s * (w z / (s - z)))
      (Cycle.trace Γ ×ˢ Cycle.trace γ) := by
    have hf_prod : ContinuousOn (fun p : ℂ × ℂ ↦ f p.1) (Cycle.trace Γ ×ˢ Cycle.trace γ) :=
      (hf.continuousOn.mono (Cycle.isIn_iff.mp hΓU)).comp continuousOn_fst fun _ hp ↦ hp.1
    have hw_prod : ContinuousOn (fun p : ℂ × ℂ ↦ w p.2) (Cycle.trace Γ ×ˢ Cycle.trace γ) :=
      hw.comp continuousOn_snd fun _ hp ↦ hp.2
    have hne : ∀ p ∈ Cycle.trace Γ ×ˢ Cycle.trace γ, p.1 - p.2 ≠ 0 := fun p hp h0 ↦ by
      have hsub := trace_sub_subset_union' Γ_in Γ_out hp.1
      rw [sub_eq_zero.mp h0] at hsub
      exact hsub.elim (hdisj p.2 hp.2).1 (hdisj p.2 hp.2).2
    exact hf_prod.mul (hw_prod.div (continuousOn_fst.sub continuousOn_snd) hne)
  have hswap := Cycle.integral_integral_swap hF_cont
  have hcongr_lhs : Cycle.integral (fun s ↦ f s * cauchyTransformCycle γ w s) Γ =
      Cycle.integral (fun s ↦ Cycle.integral (fun z ↦ f s * (w z / (s - z))) γ) Γ := by
    refine Cycle.integral_congr fun s _ ↦ ?_
    have hsmul := Cycle.integral_smul (f s) (fun z ↦ w z / (s - z)) γ
    simp only [smul_eq_mul] at hsmul
    rw [cauchyTransformCycle_def, hsmul]
  have hsmul_out := Cycle.integral_smul (2 * (Real.pi : ℂ) * Complex.I)
    (fun z ↦ f z * w z) γ
  simp only [smul_eq_mul] at hsmul_out
  rw [hcongr_lhs, hswap]
  have h_inner : Cycle.integral (fun z ↦ Cycle.integral (fun s ↦ f s * (w z / (s - z))) Γ) γ =
      (2 * (Real.pi : ℂ) * Complex.I) * Cycle.integral (fun z ↦ f z * w z) γ := by
    rw [← hsmul_out]
    refine Cycle.integral_congr fun z hz ↦ ?_
    have hcongr_in : Cycle.integral (fun s ↦ f s * (w z / (s - z))) Γ =
        w z * Cycle.integral (fun s ↦ f s / (s - z)) Γ := by
      have hsmul := Cycle.integral_smul (w z) (fun s ↦ f s / (s - z)) Γ
      simp only [smul_eq_mul] at hsmul
      rw [← hsmul]
      exact Cycle.integral_congr fun s _ ↦ by ring
    have hz_not_mem : z ∉ Cycle.trace Γ := fun hmem ↦
      (trace_sub_subset_union' Γ_in Γ_out hmem).elim (hdisj z hz).1 (hdisj z hz).2
    have hcif := Cycle.cauchyIntegralFormula_nullHomologous hU hf hΓU hnull hz_not_mem
    have hwind_z : Cycle.windingNumber z Γ = 1 := by
      rw [map_sub, (hwind z hz).2, (hwind z hz).1, sub_zero]
    rw [hcongr_in, hcif, hwind_z, mul_one]; ring
  rw [h_inner]
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp [hne]

/-- **Exact two-contour remainder identity for rational quadrature of a closed-cycle integral.** -/
theorem cycleIntegral_mul_sub_quadratureSum_eq {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {γ : Cycle} {w : ℂ → ℂ}
    (hw : ContinuousOn w (Cycle.trace γ)) {Γ_in Γ_out : Cycle}
    (h_in : Γ_in.IsIn U) (h_out : Γ_out.IsIn U)
    (hnull : (Γ_out - Γ_in).IsNullHomologous U)
    (hdisj : ∀ z ∈ Cycle.trace γ, z ∉ Cycle.trace Γ_in ∧ z ∉ Cycle.trace Γ_out)
    (hwind : ∀ z ∈ Cycle.trace γ,
      Cycle.windingNumber z Γ_in = 0 ∧ Cycle.windingNumber z Γ_out = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hp_in : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_in)
    (hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_out)
    (hwp : ∀ k : Fin n, Cycle.windingNumber (poles k) (Γ_out - Γ_in) = 1) :
    Cycle.integral (fun z ↦ f z * w z) γ - quadratureSum f poles res =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Cycle.integral (fun s ↦ f s * (cauchyTransformCycle γ w s -
            simplePoleRat C₀ poles res s)) Γ_out -
          Cycle.integral (fun s ↦ f s * (cauchyTransformCycle γ w s -
            simplePoleRat C₀ poles res s)) Γ_in) := by
  have hp_sub : ∀ k : Fin n, poles k ∉ Cycle.trace (Γ_out - Γ_in) := fun k hk ↦
    (trace_sub_subset_union' Γ_in Γ_out hk).elim (hp_in k) (hp_out k)
  rw [cycleIntegral_mul_eq_inv_two_pi_I_mul_cycleIntegral_sub hU hf hw h_in h_out hnull
      hdisj hwind,
    ← inv_two_pi_I_mul_cycleIntegral_simplePoleRat_eq_quadratureSum hU hf
      (isIn_sub_of_isIn h_in h_out) hnull hp_sub hwp (C₀ := C₀),
    ← mul_sub]
  congr 1
  have hsub_eq : ∀ {Γ : Cycle}, Γ.IsIn U → (∀ z ∈ Cycle.trace γ, z ∉ Cycle.trace Γ) →
      (∀ k : Fin n, poles k ∉ Cycle.trace Γ) →
      Cycle.integral (fun s ↦ f s * cauchyTransformCycle γ w s) Γ -
        Cycle.integral (fun s ↦ f s * simplePoleRat C₀ poles res s) Γ =
      Cycle.integral (fun s ↦ f s * (cauchyTransformCycle γ w s -
        simplePoleRat C₀ poles res s)) Γ := by
    intro Γ hΓU hγΓ hpΓ
    have hfΓ : ContinuousOn f (Cycle.trace Γ) := hf.continuousOn.mono (Cycle.isIn_iff.mp hΓU)
    have hcΓ : ContinuousOn (cauchyTransformCycle γ w) (Cycle.trace Γ) :=
      continuousOn_cauchyTransformCycle hw fun s hs hmem ↦ hγΓ s hmem hs
    have hrΓ : ContinuousOn (simplePoleRat C₀ poles res) (Cycle.trace Γ) :=
      continuousOn_simplePoleRat C₀ hpΓ
    rw [← Cycle.integral_sub (f := fun s ↦ f s * cauchyTransformCycle γ w s)
      (g := fun s ↦ f s * simplePoleRat C₀ poles res s) (hfΓ.mul hcΓ) (hfΓ.mul hrΓ)]
    exact Cycle.integral_congr fun s _ ↦ (mul_sub (f s) _ _).symm
  rw [map_sub, map_sub, sub_sub_sub_comm,
    hsub_eq h_out (fun z hz ↦ (hdisj z hz).2) hp_out,
    hsub_eq h_in (fun z hz ↦ (hdisj z hz).1) hp_in]

/-- **Two-contour rational quadrature error bound for a closed cycle.** -/
theorem norm_cycleIntegral_mul_sub_quadratureSum_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {γ : Cycle} {w : ℂ → ℂ}
    (hw : ContinuousOn w (Cycle.trace γ)) {Γ_in Γ_out : Cycle}
    (h_in : Γ_in.IsIn U) (h_out : Γ_out.IsIn U)
    (hnull : (Γ_out - Γ_in).IsNullHomologous U)
    (hdisj : ∀ z ∈ Cycle.trace γ, z ∉ Cycle.trace Γ_in ∧ z ∉ Cycle.trace Γ_out)
    (hwind : ∀ z ∈ Cycle.trace γ,
      Cycle.windingNumber z Γ_in = 0 ∧ Cycle.windingNumber z Γ_out = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hp_in : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_in)
    (hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_out)
    (hwp : ∀ k : Fin n, Cycle.windingNumber (poles k) (Γ_out - Γ_in) = 1)
    {ε_in M_in ε_out M_out : ℝ}
    (hε_in : ∀ s ∈ Cycle.trace Γ_in,
      ‖cauchyTransformCycle γ w s - simplePoleRat C₀ poles res s‖ ≤ ε_in)
    (hM_in : ∀ s ∈ Cycle.trace Γ_in, ‖f s‖ ≤ M_in)
    (hε_out : ∀ s ∈ Cycle.trace Γ_out,
      ‖cauchyTransformCycle γ w s - simplePoleRat C₀ poles res s‖ ≤ ε_out)
    (hM_out : ∀ s ∈ Cycle.trace Γ_out, ‖f s‖ ≤ M_out) :
    ‖Cycle.integral (fun z ↦ f z * w z) γ - quadratureSum f poles res‖ ≤
      (2 * Real.pi)⁻¹ *
        (ε_in * cycleLength Γ_in * M_in + ε_out * cycleLength Γ_out * M_out) := by
  rw [cycleIntegral_mul_sub_quadratureSum_eq hU hf hw h_in h_out hnull hdisj hwind hp_in
      hp_out hwp (C₀ := C₀),
    norm_mul, norm_inv_two_pi_I']
  have hbd : ∀ {Γ : Cycle} {ε M : ℝ},
      (∀ s ∈ Cycle.trace Γ,
        ‖cauchyTransformCycle γ w s - simplePoleRat C₀ poles res s‖ ≤ ε) →
      (∀ s ∈ Cycle.trace Γ, ‖f s‖ ≤ M) →
      ‖Cycle.integral (fun s ↦ f s * (cauchyTransformCycle γ w s -
        simplePoleRat C₀ poles res s)) Γ‖ ≤ ε * cycleLength Γ * M := by
    intro Γ ε M hε hM
    refine (norm_cycleIntegral_le_cycleLength_mul (M := M * ε) fun s hs ↦ by
      rw [norm_mul]
      exact mul_le_mul (hM s hs) (hε s hs) (norm_nonneg _)
        ((norm_nonneg _).trans (hM s hs))).trans_eq (by ring)
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [add_comm (ε_in * cycleLength Γ_in * M_in)]
  exact add_le_add (hbd hε_out hM_out) (hbd hε_in hM_in)

end CycleCauchyTransform

/-! ### 6. Concrete non-vacuity witness on $[-1, 1]$ -/

section Witness

/-- Weighted integral of `id` on `[-1, 1]` with constant weight `1`. -/
theorem witnessIntervalWeightedIntegral_id :
    intervalWeightedIntegral (-1) 1 (fun _ ↦ 1) (fun t : ℝ ↦ (t : ℂ)) = 0 := by
  rw [intervalWeightedIntegral_def]
  have hmul : (fun t : ℝ ↦ (t : ℂ) * 1) = fun t : ℝ ↦ (t : ℂ) := by funext t; ring
  have hid_int : (∫ t in (-1 : ℝ)..1, t) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
      (f := fun x : ℝ ↦ x ^ 2 / 2)
      (fun x _ ↦ by simpa using ((hasDerivAt_pow 2 x).div_const 2))
      (continuous_id.intervalIntegrable (-1) 1)
    change (∫ t in (-1 : ℝ)..1, id t) = 0
    rw [hftc]; norm_num
  rw [hmul, intervalIntegral.integral_ofReal, hid_int, Complex.ofReal_zero]

/-- One-point midpoint quadrature sum for `id` with pole `0` and residue `2`. -/
theorem witnessQuadratureSum_id : quadratureSum id ![0] ![2] = 0 := by simp

/-- Exact agreement for `f = 1` on `[-1, 1]` with `poles = ![0]` and `res = ![2]`. -/
theorem witnessIntervalWeightedIntegral_one :
    intervalWeightedIntegral (-1) 1 (fun _ ↦ 1) (fun _ ↦ 1) = 2 := by
  rw [intervalWeightedIntegral_def]; norm_num

/-- One-point quadrature sum for `f = 1` with pole `0` and residue `2`. -/
theorem witnessQuadratureSum_one : quadratureSum (fun _ ↦ 1) ![0] ![2] = 2 := by simp

private theorem witness_Icc_sub :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, (t : ℂ) ∈ Set.univ \ Cycle.trace (circleCycle 0 2) := by
  intro t ht
  refine ⟨trivial, fun hmem ↦ ?_⟩
  rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hmem
  linarith [abs_le.mpr ht]

private theorem witness_Icc_wind :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, Cycle.windingNumber (t : ℂ) (circleCycle 0 2) = 1 := fun t ht ↦
  Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt (by norm_num))

/-- Concrete dual contour identity witness on `[-1, 1]` with `w = 1`, `Γ = circleCycle 0 2`, and
`f = id`. -/
theorem witnessIntervalWeightedIntegral_eq_cycleIntegral :
    intervalWeightedIntegral (-1) 1 (fun _ ↦ 1) (fun t : ℝ ↦ (t : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ id s * cauchyTransformInterval (-1) 1 (fun _ ↦ 1) s)
          (circleCycle 0 2) :=
  intervalWeightedIntegral_eq_inv_two_pi_I_mul_cycleIntegral (by norm_num)
    intervalIntegrable_const isOpen_univ differentiableOn_id
    (Cycle.isIn_iff.mpr (subset_univ _)) (Cycle.isNullHomologous_univ _)
    witness_Icc_sub witness_Icc_wind

/-- Explicit rational approximation bound `‖cauchyTransformInterval (-1) 1 1 s - 2 / s‖ ≤ 1` on
the circle `‖s‖ = 2`. -/
theorem witnessCauchyTransformInterval_sub_simplePoleRat_le :
    ∀ s ∈ Cycle.trace (circleCycle 0 2),
      ‖cauchyTransformInterval (-1) 1 (fun _ ↦ 1) s - simplePoleRat 0 ![0] ![2] s‖ ≤ 1 := by
  intro s hs
  rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  have hs0 : s ≠ 0 := by intro h; rw [h, norm_zero] at hs; norm_num at hs
  have h_eq : cauchyTransformInterval (-1) 1 (fun _ ↦ 1) s - simplePoleRat 0 ![0] ![2] s =
      ∫ t in (-1 : ℝ)..1, (t : ℂ) / (s * (s - (t : ℂ))) := by
    rw [cauchyTransformInterval_def, simplePoleRat_fin_one, zero_add]
    simp only [Matrix.cons_val_zero, sub_zero]
    have h2s : (2 : ℂ) / s = ∫ _t in (-1 : ℝ)..1, (1 : ℂ) / s := by
      rw [intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
    have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (1 : ℂ) / (s - (t : ℂ)))
        MeasureTheory.volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      exact continuousOn_const.div (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)
        fun t ht hst ↦ by
          have hle : ‖(t : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht
          have hsub : 1 ≤ ‖s - (t : ℂ)‖ := by linarith [norm_sub_norm_le s (t : ℂ)]
          rw [hst, norm_zero] at hsub; norm_num at hsub
    rw [h2s, ← intervalIntegral.integral_sub hint_rhs intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := by rwa [Set.uIcc_of_le (by norm_num)] at ht
    have hst : s - (t : ℂ) ≠ 0 := fun h0 ↦ by
      have hle : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr htIcc
      have hsub : 1 ≤ ‖s - (t : ℂ)‖ := by linarith [norm_sub_norm_le s (t : ℂ)]
      rw [h0, norm_zero] at hsub; norm_num at hsub
    field_simp [hs0, hst]; ring
  rw [h_eq]
  have hpt : ∀ t ∈ Set.uIoc (-1 : ℝ) 1, ‖(t : ℂ) / (s * (s - (t : ℂ)))‖ ≤ (1 / 2 : ℝ) := by
    intro t ht
    have ht' : t ∈ Set.Icc (-1 : ℝ) 1 :=
      Set.Ioc_subset_Icc_self (Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ ht)
    have hle : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht'
    have hsub : 1 ≤ ‖s - (t : ℂ)‖ := by linarith [norm_sub_norm_le s (t : ℂ)]
    rw [norm_div, norm_mul, hs]
    exact div_le_div₀ (by positivity) hle (by positivity) (by linarith)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq (by norm_num)

/-- Exact arc length `4π` of the one-generator circle cycle `FreeAbelianGroup.of (circleCurve 0 2)`.
-/
theorem witnessCycleLength_circleCurve_zero_two :
    cycleLength (FreeAbelianGroup.of (circleCurve 0 2)) = 4 * Real.pi := by
  have heq : EqOn (circleCurve 0 2) (circleMap 0 2) (Set.uIoo 0 (2 * Real.pi)) :=
    fun _ ht ↦ circleCurve_apply (Set.uIoo_subset_uIcc_self ht)
  have hlen : ∫ t in Ι 0 (2 * Real.pi), ‖deriv (circleCurve 0 2) t‖ = 4 * Real.pi := by
    have hderiv : ∀ t ∈ Set.uIoo 0 (2 * Real.pi), ‖deriv (circleCurve 0 2) t‖ = 2 := by
      intro t ht
      rw [heq.deriv isOpen_Ioo ht, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
        norm_circleMap_zero, abs_of_pos (by norm_num)]
    rw [Set.uIoc_of_le Real.two_pi_pos.le, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_congr_uIoo hderiv, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [cycleLength_def, FreeAbelianGroup.support_of, Finset.sum_singleton,
    FreeAbelianGroup.coeff_of_self]
  simp [hlen]

/-- Concrete non-vacuity witness for `Quadrature.norm_intervalWeightedIntegral_sub_quadratureSum_le`
on `[-1, 1]` with `w = 1`, `Γ = circleCycle 0 2`, `f = id`, `poles = ![0]`, `res = ![2]`, `C₀ = 0`,
`ε = 1`, and `M = 2`. -/
theorem witnessNorm_intervalWeightedIntegral_sub_quadratureSum_le :
    ‖intervalWeightedIntegral (-1) 1 (fun _ ↦ 1) (fun t : ℝ ↦ (t : ℂ)) -
        quadratureSum id ![0] ![2]‖ ≤
      (1 / (2 * Real.pi)) * cycleLength (circleCycle 0 2) * 2 :=
  norm_intervalWeightedIntegral_sub_quadratureSum_le (by norm_num) intervalIntegrable_const
    isOpen_univ differentiableOn_id (Cycle.isIn_iff.mpr (subset_univ _))
    (Cycle.isNullHomologous_univ _) witness_Icc_sub witness_Icc_wind
    (fun k ↦ by fin_cases k; rw [Cycle.trace_circleCycle, mem_sphere_iff_norm]; norm_num)
    (fun k ↦ by
      fin_cases k
      exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num [Complex.dist_eq]))
    witnessCauchyTransformInterval_sub_simplePoleRat_le
    (fun s hs ↦ by
      rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
      simpa [id] using hs.le)

/-- On the genuine annulus `{z : ℂ | 1 / 4 < ‖z‖ ∧ ‖z‖ < 4}`, the inner contour
`circleCycle 0 (1 / 2)` is not individually null-homologous. -/
theorem witnessAnnular_not_isNullHomologous_in :
    ¬ (circleCycle 0 (1 / 2)).IsNullHomologous {z : ℂ | (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} := by
  intro hnull
  have h0 : (0 : ℂ) ∉ {z : ℂ | (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} := by
    simp only [mem_ofPred_eq, norm_zero]; norm_num
  have hw0 := Cycle.isNullHomologous_iff.mp hnull 0 h0
  have hw1 : Cycle.windingNumber (0 : ℂ) (circleCycle 0 (1 / 2)) = 1 :=
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num [Complex.dist_eq])
  rw [hw1] at hw0
  exact one_ne_zero hw0

/-- On the genuine annulus `{z : ℂ | 1 / 4 < ‖z‖ ∧ ‖z‖ < 4}`, the outer contour
`circleCycle 0 2` is not individually null-homologous. -/
theorem witnessAnnular_not_isNullHomologous_out :
    ¬ (circleCycle 0 2).IsNullHomologous {z : ℂ | (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} := by
  intro hnull
  have h0 : (0 : ℂ) ∉ {z : ℂ | (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} := by
    simp only [mem_ofPred_eq, norm_zero]; norm_num
  have hw0 := Cycle.isNullHomologous_iff.mp hnull 0 h0
  have hw1 : Cycle.windingNumber (0 : ℂ) (circleCycle 0 2) = 1 :=
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num [Complex.dist_eq])
  rw [hw1] at hw0
  exact one_ne_zero hw0

/-- On the genuine annulus `{z : ℂ | 1 / 4 < ‖z‖ ∧ ‖z‖ < 4}`, the difference cycle
`circleCycle 0 2 - circleCycle 0 (1 / 2)` is null-homologous. -/
theorem witnessAnnular_isNullHomologous_sub :
    (circleCycle 0 2 - circleCycle 0 (1 / 2)).IsNullHomologous
      {z : ℂ | (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} := by
  rw [Cycle.isNullHomologous_iff]
  intro z hz
  rw [map_sub]
  simp only [mem_ofPred_eq, not_and_or, not_lt] at hz
  rcases hz with hle | hge
  · rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by
        rw [dist_zero_right]; linarith),
      Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by
        rw [dist_zero_right]; linarith),
      sub_self]
  · rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (by norm_num) (by
        rw [dist_zero_right]; linarith),
      Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (by norm_num) (by
        rw [dist_zero_right]; linarith),
      sub_self]

/-- Concrete annular non-vacuity witness for
`Quadrature.cycleIntegral_mul_eq_inv_two_pi_I_mul_cycleIntegral_sub` on the genuine annulus
`{z : ℂ | 1 / 4 < ‖z‖ ∧ ‖z‖ < 4}` with `f(z) = z⁻¹`, `w ≡ 1`, `γ = circleCycle 0 1`,
`Γ_in = circleCycle 0 (1 / 2)`, and `Γ_out = circleCycle 0 2`. -/
theorem witnessAnnular_cycleIntegral_mul_eq :
    Cycle.integral (fun z : ℂ ↦ z⁻¹ * (1 : ℂ)) (circleCycle 0 1) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ s⁻¹ * cauchyTransformCycle (circleCycle 0 1) (fun _ ↦ 1) s)
          (circleCycle 0 2 - circleCycle 0 (1 / 2)) := by
  let U : Set ℂ := {z : ℂ | (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hf : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) U :=
    differentiableOn_inv.mono fun z hz ↦ norm_pos_iff.mp (lt_trans (by norm_num) hz.1)
  have h_in : (circleCycle 0 (1 / 2)).IsIn U := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle]
    intro z hz
    rw [mem_sphere_iff_norm, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hz
    exact ⟨by linarith, by linarith⟩
  have h_out : (circleCycle 0 2).IsIn U := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle]
    intro z hz
    rw [mem_sphere_iff_norm, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hz
    exact ⟨by linarith, by linarith⟩
  have hdisj : ∀ z ∈ Cycle.trace (circleCycle 0 1),
      z ∉ Cycle.trace (circleCycle 0 (1 / 2)) ∧ z ∉ Cycle.trace (circleCycle 0 2) := by
    intro z hz
    rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 1)] at hz
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith
    · rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      linarith
  have hwind : ∀ z ∈ Cycle.trace (circleCycle 0 1),
      Cycle.windingNumber z (circleCycle 0 (1 / 2)) = 0 ∧
        Cycle.windingNumber z (circleCycle 0 2) = 1 := by
    intro z hz
    rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 1)] at hz
    refine ⟨Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (by norm_num) ?_,
      Cycle.windingNumber_circleCycle_eq_one_of_dist_lt ?_⟩
    · rw [dist_zero_right]; linarith
    · rw [dist_zero_right]; linarith
  exact cycleIntegral_mul_eq_inv_two_pi_I_mul_cycleIntegral_sub hU hf continuousOn_const
    h_in h_out witnessAnnular_isNullHomologous_sub hdisj hwind

end Witness

end Quadrature

end
