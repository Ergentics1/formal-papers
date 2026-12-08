module

public import PaperLib.Probability.LevyProcess.LevyKhintchine
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Probability.Process.Stopping

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Unit-Ball Lévy–Khintchine Exponents, Hunt's Hypothesis (H), and Potential Principles

Potential-theoretic foundations for Hunt's hypothesis (H) on Lévy processes, built directly on
`IsLevyMeasure`, `IsLevyProcess`, `LevyTriplet`, and `IsLevyTripletProcess`:

1. **Unit-ball Lévy–Khintchine exponent & `LevyTriplet` bridge**: `ballLevyIntegrand`,
   `ballLevyExponent`, `LevyTriplet.ofBallTriplet`, `levyKhintchineExponent_ofBallTriplet`,
   `HasCharExponent`, `IsLevyTripletProcess.hasCharExponent_neg`, `shiftedProcess`.
2. **Hitting times, polar/thin/semipolar sets & Hunt's (H)**: `strictFirstHittingTime`,
   `IsPolarSet`, `IsThinSet`, `IsSemipolarSet`, `SatisfiesHuntHypothesis`, `List.TFAE` equivalence
   under (H), and the nonzero deterministic drift counterexample on $\mathbb{R}^d$.
3. **Resolvent potentials & the four potential principles**: `levyResolventPotential`,
   `measureResolventPotential`, `signedMeasureResolventPotential`, `IsExcessiveFunction`,
   `processAugmentedNaturalFiltration`, `processRightContFiltration`, `IsRegularPotential`,
   `SatisfiesBoundedMaximumPrinciple`, `SatisfiesBoundedEnergyPrinciple`,
   `SatisfiesBoundedRegularityPrinciple`, `SatisfiesBoundedPositivityPrinciple`,
   `SatisfiesFourPotentialPrinciples`, `HasLowerSemicontinuousExcessive`, `HasResolventDensities`.
4. **Glover–Rao subordination, Getoor's conjecture & independent-sum stability**:
   `subordinatedProcess`, `IndepProcesses`, `SatisfiesGloverRaoSubordination`,
   `GetoorHuntConjecture`, `IndependentLevySumPreservesHunt`, with unconditional base-case and
   sharpness witnesses (including the $d = 1$ resolvent-density drift counterexample).

## Main declarations

* `ballLevyIntegrand`, `ballLevyExponent`, `LevyTriplet.ofBallTriplet`,
  `levyKhintchineExponent_ofBallTriplet`, `HasCharExponent`,
  `IsLevyTripletProcess.hasCharExponent_neg`, `shiftedProcess`.
* `strictFirstHittingTime`, `IsPolarSet`, `IsThinSet`, `IsSemipolarSet`, `SatisfiesHuntHypothesis`,
  `tfae_isPolarSet_isThinSet_isSemipolarSet_of_satisfiesHuntHypothesis`,
  `not_satisfiesHuntHypothesis_smul_drift`.
* `levyResolventPotential`, `measureResolventPotential`, `signedMeasureResolventPotential`,
  `IsExcessiveFunction`, `processAugmentedNaturalFiltration`, `processRightContFiltration`,
  `IsRegularPotential`, `SatisfiesBoundedMaximumPrinciple`, `SatisfiesBoundedEnergyPrinciple`,
  `SatisfiesBoundedRegularityPrinciple`, `SatisfiesBoundedPositivityPrinciple`,
  `SatisfiesFourPotentialPrinciples`, `HasLowerSemicontinuousExcessive`, `HasResolventDensities`.
* `subordinatedProcess`, `IndepProcesses`, `SatisfiesGloverRaoSubordination`,
  `GetoorHuntConjecture`, `IndependentLevySumPreservesHunt`, `getoorHuntConjecture_zero`,
  `exists_isLevyProcess_not_satisfiesHuntHypothesis`,
  `exists_isLevyProcess_hasResolventDensities_not_satisfiesHuntHypothesis_oneDim`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Unit-ball indicator-truncation Lévy–Khintchine exponent and `LevyTriplet` bridge -/

section BallLevyExponent

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- The unit-ball indicator-truncated Lévy–Khintchine jump integrand
$1 - e^{i \langle z, x \rangle} + i \langle z, x \rangle \mathbf{1}_{\{\|x\| < 1\}}$. -/
def ballLevyIntegrand (z x : Ed) : ℂ :=
  1 - Complex.exp (Complex.I * (⟪z, x⟫ : ℂ)) +
    (Metric.ball (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪z, y⟫ : ℂ)) x

theorem ballLevyIntegrand_def (z x : Ed) : ballLevyIntegrand z x =
    1 - Complex.exp (Complex.I * (⟪z, x⟫ : ℂ)) +
      (Metric.ball (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪z, y⟫ : ℂ)) x := rfl

@[simp, grind =] theorem ballLevyIntegrand_zero_left (x : Ed) : ballLevyIntegrand 0 x = 0 := by
  simp [ballLevyIntegrand_def]

@[simp, grind =] theorem ballLevyIntegrand_zero_right (z : Ed) : ballLevyIntegrand z 0 = 0 := by
  simp [ballLevyIntegrand_def]

/-- Real part of `ballLevyIntegrand`: $1 - \cos\langle z, x\rangle$. -/
theorem re_ballLevyIntegrand (z x : Ed) : (ballLevyIntegrand z x).re = 1 - Real.cos ⟪z, x⟫ := by
  have hexp : (Complex.exp (Complex.I * (⟪z, x⟫ : ℂ))).re = Real.cos ⟪z, x⟫ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  by_cases hx : x ∈ Metric.ball (0 : Ed) 1 <;> simp [ballLevyIntegrand_def, hx, hexp]

/-- Imaginary part of `ballLevyIntegrand`:
$-\sin\langle z, x\rangle + \langle z, x\rangle \mathbf{1}_{\{\|x\| < 1\}}$. -/
theorem im_ballLevyIntegrand (z x : Ed) : (ballLevyIntegrand z x).im =
    -Real.sin ⟪z, x⟫ + (Metric.ball (0 : Ed) 1).indicator (fun y ↦ ⟪z, y⟫) x := by
  have hexp : (Complex.exp (Complex.I * (⟪z, x⟫ : ℂ))).im = Real.sin ⟪z, x⟫ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  by_cases hx : x ∈ Metric.ball (0 : Ed) 1 <;> simp [ballLevyIntegrand_def, hx, hexp]

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have hc := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  nlinarith [Real.abs_sin_le_abs (x := θ / 2), sq_abs (Real.sin (θ / 2)), sq_abs (θ / 2),
    abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2)]

private lemma abs_sin_sub_le_half_sq (θ : ℝ) : |θ - Real.sin θ| ≤ θ ^ 2 / 2 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 2 / 2 := by
    intro t ht; refine ⟨sub_nonneg.mpr (Real.sin_le ht), ?_⟩
    let g : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - (s - Real.sin s)
    have hderiv (s : ℝ) : HasDerivAt g (s - (1 - Real.cos s)) s :=
      (by simpa using (hasDerivAt_pow 2 s).div_const (2 : ℝ) :
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s).sub ((hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
    have hmono : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous g).continuousOn
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hderiv s).deriv]; have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
        have h2 : 1 - Real.cos s = 2 * Real.sin (s / 2) ^ 2 := by
          have hc := Real.cos_two_mul' (s / 2)
          rw [show 2 * (s / 2) = s by ring] at hc; linarith [Real.sin_sq_add_cos_sq (s / 2)]
        have hsin2 : |Real.sin (s / 2)| ≤ s / 2 :=
          Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by linarith))
        nlinarith [Real.abs_sin_le_one (s / 2), sq_abs (Real.sin (s / 2)),
          abs_nonneg (Real.sin (s / 2))]
    have hg0 := hmono (mem_Ici.mpr le_rfl) ht ht
    simp only [g, zero_pow two_ne_zero, zero_div, Real.sin_zero, sub_zero] at hg0; linarith
  rcases le_total 0 θ with hθ | hθ
  · obtain ⟨h1, h2⟩ := hnonneg θ hθ; rwa [abs_of_nonneg h1]
  · obtain ⟨h1, h2⟩ := hnonneg (-θ) (neg_nonneg.mpr hθ)
    rw [show |θ - Real.sin θ| = |-θ - Real.sin (-θ)| by rw [Real.sin_neg, ← abs_neg]; ring_nf,
      abs_of_nonneg h1]; simpa using h2

private lemma norm_ballLevyIntegrand_le (z x : Ed) :
    ‖ballLevyIntegrand z x‖ ≤ (2 + ‖z‖ ^ 2) * min (1 : ℝ) (‖x‖ ^ 2) := by
  have hsq : ⟪z, x⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← sq_abs ⟪z, x⟫]
    nlinarith [abs_real_inner_le_norm z x, abs_nonneg ⟪z, x⟫, norm_nonneg z, norm_nonneg x]
  by_cases hx : ‖x‖ < 1
  · have hmem : x ∈ Metric.ball (0 : Ed) 1 := by simpa [Metric.mem_ball] using hx
    have hnorm_le := Complex.norm_le_abs_re_add_abs_im (ballLevyIntegrand z x)
    rw [re_ballLevyIntegrand, im_ballLevyIntegrand,
      abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)), Set.indicator_of_mem hmem] at hnorm_le
    rw [min_eq_right (by nlinarith [norm_nonneg x])]
    have him : |-Real.sin ⟪z, x⟫ + ⟪z, x⟫| ≤ ⟪z, x⟫ ^ 2 / 2 := by
      simpa [add_comm, sub_eq_add_neg] using abs_sin_sub_le_half_sq ⟪z, x⟫
    nlinarith [one_sub_cos_le_half_sq ⟪z, x⟫, sq_nonneg ‖x‖]
  · have hnot : x ∉ Metric.ball (0 : Ed) 1 := by simpa [Metric.mem_ball] using hx
    have hx1 : 1 ≤ ‖x‖ := not_lt.mp hx
    rw [min_eq_left (by nlinarith), mul_one,
      show ballLevyIntegrand z x = 1 - Complex.exp (Complex.I * (⟪z, x⟫ : ℂ)) by
        simp [ballLevyIntegrand_def, hnot]]
    have hexp : ‖Complex.exp (Complex.I * (⟪z, x⟫ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    calc ‖1 - Complex.exp (Complex.I * (⟪z, x⟫ : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (⟪z, x⟫ : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hexp]; norm_num
      _ ≤ 2 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]

/-- For every Lévy measure $\mu$ on $\mathbb{R}^d$, `ballLevyIntegrand z` is $\mu$-integrable. -/
theorem IsLevyMeasure.integrable_ballLevyIntegrand {μ : Measure Ed} (hμ : IsLevyMeasure μ)
    (z : Ed) : Integrable (ballLevyIntegrand z) μ := by
  have hmeas : Measurable (ballLevyIntegrand z) := by
    unfold ballLevyIntegrand
    exact (by fun_prop : Measurable fun x : Ed ↦ 1 - Complex.exp (Complex.I * (⟪z, x⟫ : ℂ))).add
      ((by fun_prop : Measurable fun x : Ed ↦ Complex.I * (⟪z, x⟫ : ℂ)).indicator
        Metric.isOpen_ball.measurableSet)
  exact (hμ.integrable_min_one_norm_sq.const_mul (2 + ‖z‖ ^ 2)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ norm_ballLevyIntegrand_le z x)

/-- For every Lévy measure $\mu$, $x \mapsto 1 - \cos\langle z, x\rangle$ is $\mu$-integrable. -/
theorem IsLevyMeasure.integrable_one_sub_cos {μ : Measure Ed} (hμ : IsLevyMeasure μ) (z : Ed) :
    Integrable (fun x : Ed ↦ 1 - Real.cos ⟪z, x⟫) μ := by
  simpa only [Complex.reCLM_apply, re_ballLevyIntegrand] using
    Complex.reCLM.integrable_comp (hμ.integrable_ballLevyIntegrand z)

/-- For every Lévy measure $\mu$, the imaginary part of `ballLevyIntegrand z` is integrable. -/
theorem IsLevyMeasure.integrable_im_ballLevyIntegrand {μ : Measure Ed} (hμ : IsLevyMeasure μ)
    (z : Ed) : Integrable (fun x : Ed ↦ (ballLevyIntegrand z x).im) μ := by
  simpa only [Complex.imCLM_apply] using
    Complex.imCLM.integrable_comp (hμ.integrable_ballLevyIntegrand z)

/-- The unit-ball indicator-truncated Lévy–Khintchine characteristic exponent
$\psi(z) = i\langle a, z\rangle + \frac{1}{2}\langle z, Qz\rangle +
\int (1 - e^{i\langle z, x\rangle} + i\langle z, x\rangle \mathbf{1}_{\{\|x\| < 1\}})\,d\mu(x)$. -/
def ballLevyExponent (a : Ed) (Q : Matrix (Fin d) (Fin d) ℝ) (μ : Measure Ed) (z : Ed) : ℂ :=
  Complex.I * (⟪a, z⟫ : ℂ) + (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ Q.mulVec z.ofLp) : ℝ) : ℂ) +
    ∫ x, ballLevyIntegrand z x ∂μ

theorem ballLevyExponent_def (a : Ed) (Q : Matrix (Fin d) (Fin d) ℝ) (μ : Measure Ed) (z : Ed) :
    ballLevyExponent a Q μ z = Complex.I * (⟪a, z⟫ : ℂ) +
      (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ Q.mulVec z.ofLp) : ℝ) : ℂ) + ∫ x, ballLevyIntegrand z x ∂μ := rfl

@[simp, grind =] theorem ballLevyExponent_zero (a : Ed) (Q : Matrix (Fin d) (Fin d) ℝ)
    (μ : Measure Ed) : ballLevyExponent a Q μ 0 = 0 := by simp [ballLevyExponent_def]

/-- Real part of `ballLevyExponent` for a Lévy measure $\mu$. -/
theorem re_ballLevyExponent (a : Ed) (Q : Matrix (Fin d) (Fin d) ℝ) {μ : Measure Ed}
    (hμ : IsLevyMeasure μ) (z : Ed) : (ballLevyExponent a Q μ z).re =
      (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ Q.mulVec z.ofLp) + ∫ x, (1 - Real.cos ⟪z, x⟫) ∂μ := by
  rw [ballLevyExponent_def]
  have hint : (∫ x, ballLevyIntegrand z x ∂μ).re = ∫ x, (1 - Real.cos ⟪z, x⟫) ∂μ := by
    simpa only [Complex.reCLM_apply, re_ballLevyIntegrand] using
      (Complex.reCLM.integral_comp_comm (hμ.integrable_ballLevyIntegrand z)).symm
  simp [hint]

/-- Imaginary part of `ballLevyExponent` for a Lévy measure $\mu$. -/
theorem im_ballLevyExponent (a : Ed) (Q : Matrix (Fin d) (Fin d) ℝ) {μ : Measure Ed}
    (hμ : IsLevyMeasure μ) (z : Ed) : (ballLevyExponent a Q μ z).im = ⟪a, z⟫ +
      ∫ x, (-Real.sin ⟪z, x⟫ + (Metric.ball (0 : Ed) 1).indicator (fun y ↦ ⟪z, y⟫) x) ∂μ := by
  rw [ballLevyExponent_def]
  have hint : (∫ x, ballLevyIntegrand z x ∂μ).im =
      ∫ x, (-Real.sin ⟪z, x⟫ + (Metric.ball (0 : Ed) 1).indicator (fun y ↦ ⟪z, y⟫) x) ∂μ := by
    simpa only [Complex.imCLM_apply, im_ballLevyIntegrand] using
      (Complex.imCLM.integral_comp_comm (hμ.integrable_ballLevyIntegrand z)).symm
  simp [hint]

/-- Nonnegativity of `(ballLevyExponent a Q μ z).re` for `Q.PosSemidef` and `IsLevyMeasure μ`. -/
theorem re_ballLevyExponent_nonneg (a : Ed) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    {μ : Measure Ed} (hμ : IsLevyMeasure μ) (z : Ed) : 0 ≤ (ballLevyExponent a Q μ z).re := by
  rw [re_ballLevyExponent a Q hμ z]
  have hq : 0 ≤ z.ofLp ⬝ᵥ Q.mulVec z.ofLp := by
    simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg z.ofLp
  linarith [integral_nonneg (μ := μ) fun x ↦ sub_nonneg.mpr (Real.cos_le_one ⟪z, x⟫)]

/-- Integrability of the smooth-to-ball truncation difference vector
$x \mapsto (\frac{1}{1 + \|x\|^2} - \mathbf{1}_{\{\|x\| < 1\}}) x$ under any Lévy measure $\mu$. -/
theorem IsLevyMeasure.integrable_smooth_sub_ball_trunc {μ : Measure Ed} (hμ : IsLevyMeasure μ) :
    Integrable (fun x : Ed ↦ (1 / (1 + ‖x‖ ^ 2) -
      (Metric.ball (0 : Ed) 1).indicator (fun _ ↦ (1 : ℝ)) x) • x) μ := by
  have hmeas : Measurable fun x : Ed ↦ (1 / (1 + ‖x‖ ^ 2) -
      (Metric.ball (0 : Ed) 1).indicator (fun _ ↦ (1 : ℝ)) x) • x :=
    ((by fun_prop : Measurable fun x : Ed ↦ (1 : ℝ) / (1 + ‖x‖ ^ 2)).sub
      (measurable_const.indicator Metric.isOpen_ball.measurableSet)).smul measurable_id
  refine hμ.integrable_min_one_norm_sq.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hden : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hx : ‖x‖ < 1
  · have hmem : x ∈ Metric.ball (0 : Ed) 1 := by simpa [Metric.mem_ball] using hx
    rw [Set.indicator_of_mem hmem, min_eq_right (by nlinarith [norm_nonneg x]),
      show 1 / (1 + ‖x‖ ^ 2) - 1 = -(‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)) by field_simp [hden.ne']; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    calc ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ‖x‖
        ≤ ‖x‖ ^ 2 * 1 := mul_le_mul (div_le_self (sq_nonneg _) (by linarith [sq_nonneg ‖x‖]))
          hx.le (norm_nonneg _) (sq_nonneg _)
      _ = ‖x‖ ^ 2 := mul_one _
  · have hnot : x ∉ Metric.ball (0 : Ed) 1 := by simpa [Metric.mem_ball] using hx
    have hx1 : 1 ≤ ‖x‖ := not_lt.mp hx
    rw [Set.indicator_of_notMem hnot, sub_zero, abs_of_pos (by positivity),
      min_eq_left (by nlinarith), one_div, inv_mul_eq_div, div_le_one hden]
    nlinarith [sq_nonneg (‖x‖ - 1)]

/-- Canonical conversion from a unit-ball truncation Lévy triplet $(a, Q, \mu)$ to a smooth
truncation `LevyTriplet d`. -/
def LevyTriplet.ofBallTriplet (a : Ed) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef)
    (μ : Measure Ed) (hμ : IsLevyMeasure μ) : LevyTriplet d where
  drift := -a + ∫ x, (1 / (1 + ‖x‖ ^ 2) -
    (Metric.ball (0 : Ed) 1).indicator (fun _ ↦ (1 : ℝ)) x) • x ∂μ
  cov := Q
  cov_posSemidef := hQ
  levyMeasure := μ
  isLevyMeasure := hμ

@[simp, grind =] theorem LevyTriplet.ofBallTriplet_drift (a : Ed) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.PosSemidef) (μ : Measure Ed) (hμ : IsLevyMeasure μ) :
    (LevyTriplet.ofBallTriplet a Q hQ μ hμ).drift = -a + ∫ x, (1 / (1 + ‖x‖ ^ 2) -
      (Metric.ball (0 : Ed) 1).indicator (fun _ ↦ (1 : ℝ)) x) • x ∂μ := rfl

@[simp, grind =] theorem LevyTriplet.ofBallTriplet_cov (a : Ed) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.PosSemidef) (μ : Measure Ed) (hμ : IsLevyMeasure μ) :
    (LevyTriplet.ofBallTriplet a Q hQ μ hμ).cov = Q := rfl

@[simp, grind =] theorem LevyTriplet.ofBallTriplet_levyMeasure (a : Ed)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef) (μ : Measure Ed) (hμ : IsLevyMeasure μ) :
    (LevyTriplet.ofBallTriplet a Q hQ μ hμ).levyMeasure = μ := rfl

/-- Exact bridge between smooth-truncation `levyKhintchineExponent` and unit-ball
`ballLevyExponent`: $\Psi_{\mathrm{ofBallTriplet}(a, Q, \mu)}(z) = -\psi_{(a, Q, \mu)}(z)$. -/
theorem levyKhintchineExponent_ofBallTriplet (a : Ed) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.PosSemidef) (μ : Measure Ed) (hμ : IsLevyMeasure μ) (z : Ed) :
    levyKhintchineExponent (LevyTriplet.ofBallTriplet a Q hQ μ hμ) z =
      -ballLevyExponent a Q μ z := by
  rw [levyKhintchineExponent_def, ballLevyExponent_def]
  simp only [LevyTriplet.ofBallTriplet_drift, LevyTriplet.ofBallTriplet_cov,
    LevyTriplet.ofBallTriplet_levyMeasure]
  let w : Ed → ℝ := fun x ↦ 1 / (1 + ‖x‖ ^ 2) - (Metric.ball (0 : Ed) 1).indicator (fun _ ↦ 1) x
  let f : Ed → ℂ := fun x ↦ ((w x * ⟪x, z⟫ : ℝ) : ℂ) * Complex.I
  have hdiff_int : Integrable (fun x ↦ w x • x) μ := hμ.integrable_smooth_sub_ball_trunc
  have hinner : ⟪∫ x, w x • x ∂μ, z⟫ = ∫ x, w x * ⟪x, z⟫ ∂μ := by
    simpa [innerSL_apply_apply, real_inner_smul_right, real_inner_comm] using
      ((innerSL ℝ (E := Ed) z).integral_comp_comm hdiff_int).symm
  have hf_int : Integrable f μ :=
    (by simpa [innerSL_apply_apply, real_inner_smul_right, real_inner_comm] using
      (innerSL ℝ (E := Ed) z).integrable_comp hdiff_int :
        Integrable (fun x ↦ w x * ⟪x, z⟫) μ).ofReal.mul_const Complex.I
  have hpt : ∀ x, f x + levyKhintchineKernel z x = -ballLevyIntegrand z x := by
    intro x; rw [levyKhintchineKernel_def, ballLevyIntegrand_def]
    have hcomm : ⟪x, z⟫ = ⟪z, x⟫ := real_inner_comm z x
    by_cases hx : x ∈ Metric.ball (0 : Ed) 1
    · simp only [f, w, Set.indicator_of_mem hx, hcomm, one_div]; push_cast
      rw [mul_comm Complex.I (⟪z, x⟫ : ℂ)]; ring
    · simp only [f, w, Set.indicator_of_notMem hx, sub_zero, add_zero, hcomm, one_div]; push_cast
      rw [mul_comm Complex.I (⟪z, x⟫ : ℂ)]; ring
  have hsum_int : (⟪∫ x, w x • x ∂μ, z⟫ : ℂ) * Complex.I + ∫ x, levyKhintchineKernel z x ∂μ =
      -(∫ x, ballLevyIntegrand z x ∂μ) :=
    calc _ = (∫ x, f x ∂μ) + ∫ x, levyKhintchineKernel z x ∂μ := by
            rw [hinner, ← integral_complex_ofReal, ← integral_mul_const]
      _ = ∫ x, (f x + levyKhintchineKernel z x) ∂μ :=
            (integral_add hf_int (integrable_levyKhintchineKernel hμ z)).symm
      _ = -(∫ x, ballLevyIntegrand z x ∂μ) := by simp_rw [hpt, integral_neg]
  rw [inner_add_left, inner_neg_left, Complex.ofReal_add, Complex.ofReal_neg, add_mul, neg_mul]
  linear_combination hsum_int

/-- Global continuity of `ballLevyExponent a Q μ` for any Lévy measure $\mu$. -/
@[fun_prop] theorem continuous_ballLevyExponent (a : Ed) (Q : Matrix (Fin d) (Fin d) ℝ)
    {μ : Measure Ed} (hμ : IsLevyMeasure μ) : Continuous (ballLevyExponent a Q μ) := by
  have h0 : Continuous (ballLevyExponent a 0 μ) := by
    rw [show ballLevyExponent a 0 μ = fun z ↦ -levyKhintchineExponent
        (LevyTriplet.ofBallTriplet a 0 Matrix.PosSemidef.zero μ hμ) z by
      ext z; rw [levyKhintchineExponent_ofBallTriplet, neg_neg]]
    exact (continuous_levyKhintchineExponent _).neg
  have hquad : Continuous fun z : Ed ↦
      (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ Q.mulVec z.ofLp) : ℝ) : ℂ) := by
    simp_rw [show ∀ z : Ed, z.ofLp ⬝ᵥ Q.mulVec z.ofLp =
        ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Q z⟫ from fun z ↦ by simp [Matrix.inner_toEuclideanCLM]]
    exact Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).continuous))
  rw [show ballLevyExponent a Q μ = fun z ↦ ballLevyExponent a 0 μ z +
      (((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ Q.mulVec z.ofLp) : ℝ) : ℂ) by
    ext z; simp [ballLevyExponent_def]; ring]
  exact h0.add hquad

/-- Measurability of `ballLevyExponent a Q μ` for any Lévy measure $\mu$. -/
@[fun_prop] theorem measurable_ballLevyExponent (a : Ed) (Q : Matrix (Fin d) (Fin d) ℝ)
    {μ : Measure Ed} (hμ : IsLevyMeasure μ) : Measurable (ballLevyExponent a Q μ) :=
  (continuous_ballLevyExponent a Q hμ).measurable

end BallLevyExponent

/-! ### Characteristic exponent laws and shifted processes -/

section CharExponentAndShift
variable {d : ℕ} {Ω : Type*}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- Shifted process $(x + X_t)_{t \in \mathbb{R}}$ starting from $x \in E$. -/
def shiftedProcess {E : Type*} [Add E] (X : ℝ → Ω → E) (x : E) (t : ℝ) (ω : Ω) : E := x + X t ω

theorem shiftedProcess_def {E : Type*} [Add E] (X : ℝ → Ω → E) (x : E) (t : ℝ) (ω : Ω) :
    shiftedProcess X x t ω = x + X t ω := rfl

@[simp, grind =] theorem shiftedProcess_apply {E : Type*} [Add E] (X : ℝ → Ω → E) (x : E)
    (t : ℝ) (ω : Ω) : shiftedProcess X x t ω = x + X t ω := rfl

@[simp] theorem shiftedProcess_zero {E : Type*} [AddZeroClass E] (X : ℝ → Ω → E) :
    shiftedProcess X 0 = X := by ext t ω; simp

@[simp] theorem shiftedProcess_shiftedProcess {E : Type*} [AddSemigroup E] (X : ℝ → Ω → E)
    (x y : E) : shiftedProcess (shiftedProcess X x) y = shiftedProcess X (y + x) := by
  ext t ω; simp [add_assoc]

variable [MeasurableSpace Ω]

/-- A process $X : \mathbb{R} \to \Omega \to \mathbb{R}^d$ has characteristic exponent $\psi$ under
$P$ if $P$ is a probability measure and $\mathbb{E}[e^{i\langle z, X_t\rangle}] = e^{-t\psi(z)}$
for all $t \ge 0$ and $z \in \mathbb{R}^d$. -/
def HasCharExponent (P : Measure Ω) (X : ℝ → Ω → Ed) (ψ : Ed → ℂ) : Prop :=
  IsProbabilityMeasure P ∧ ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ z,
    ∫ ω, Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ)) ∂P = Complex.exp (-(t : ℂ) * ψ z)

@[simp, grind =] theorem hasCharExponent_iff (P : Measure Ω) (X : ℝ → Ω → Ed) (ψ : Ed → ℂ) :
    HasCharExponent P X ψ ↔ IsProbabilityMeasure P ∧ ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ z,
      ∫ ω, Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ)) ∂P = Complex.exp (-(t : ℂ) * ψ z) := Iff.rfl

/-- Bridge from `IsLevyTripletProcess`: extending $X$ via `Real.toNNReal` yields a process with
characteristic exponent `-levyKhintchineExponent τ`. -/
theorem IsLevyTripletProcess.hasCharExponent_neg {τ : LevyTriplet d} {X : ℝ≥0 → Ω → Ed}
    {P : Measure Ω} (hX : IsLevyTripletProcess τ X P) :
    HasCharExponent P (fun t ω ↦ X (Real.toNNReal t) ω) (fun z ↦ -levyKhintchineExponent τ z) := by
  refine ⟨hX.isProbabilityMeasure, fun t ht z ↦ ?_⟩
  let t₀ : ℝ≥0 := Real.toNNReal t; have hchar := hX.charFun_map t₀ z
  rw [charFun_apply, integral_map (hX.hasLaw t₀).aemeasurable (by fun_prop)] at hchar
  have heq : (∫ ω, Complex.exp (Complex.I * (⟪z, X t₀ ω⟫ : ℂ)) ∂P) =
      ∫ ω, Complex.exp ((⟪X t₀ ω, z⟫ : ℂ) * Complex.I) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [real_inner_comm, mul_comm])
  rw [heq, hchar]; simp [t₀, Real.coe_toNNReal t ht]

/-- Characteristic integral of the shifted process $x + X_t$ under `HasCharExponent P X ψ`. -/
theorem HasCharExponent.integral_exp_shiftedProcess {P : Measure Ω} {X : ℝ → Ω → Ed} {ψ : Ed → ℂ}
    (hX : HasCharExponent P X ψ) (x : Ed) {t : ℝ} (ht : 0 ≤ t) (z : Ed) :
    ∫ ω, Complex.exp (Complex.I * (⟪z, shiftedProcess X x t ω⟫ : ℂ)) ∂P =
      Complex.exp (Complex.I * (⟪z, x⟫ : ℂ)) * Complex.exp (-(t : ℂ) * ψ z) := by
  rw [show (fun ω ↦ Complex.exp (Complex.I * (⟪z, shiftedProcess X x t ω⟫ : ℂ))) = fun ω ↦
        Complex.exp (Complex.I * (⟪z, x⟫ : ℂ)) * Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ)) by
      ext ω; rw [shiftedProcess_apply, inner_add_right, Complex.ofReal_add, mul_add,
        Complex.exp_add], integral_const_mul, hX.2 ht z]

/-- Positive witness for `HasCharExponent`: the zero process has characteristic exponent $0$. -/
theorem hasCharExponent_zero (P : Measure Ω) [IsProbabilityMeasure P] :
    HasCharExponent P (fun _ _ ↦ (0 : Ed)) (fun _ ↦ 0) := ⟨inferInstance, fun _ _ _ ↦ by simp⟩

/-- Negative witness: the zero process cannot have a nonzero constant real exponent. -/
theorem not_hasCharExponent_const_nonzero (P : Measure Ω) [IsProbabilityMeasure P] {c : ℝ}
    (hc : c ≠ 0) : ¬ HasCharExponent P (fun _ _ ↦ (0 : Ed)) (fun _ ↦ (c : ℂ)) := by
  intro h; have h1 := h.2 zero_le_one (0 : Ed)
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, integral_const,
    probReal_univ, one_smul, Complex.ofReal_one, neg_mul, one_mul] at h1
  have hre := congrArg Complex.re h1
  rw [← Complex.ofReal_neg, Complex.exp_ofReal_re, Complex.one_re] at hre
  exact hc (neg_eq_zero.mp (Real.exp_injective (by rw [Real.exp_zero]; exact hre.symm)))
end CharExponentAndShift

/-! ### First hitting times, polar/thin/semipolar sets, and Hunt's hypothesis (H) -/

section HittingTimesAndHunt
section FirstHittingTime
variable {Ω E : Type*}

/-- The strict first hitting time $\sigma_D(\omega) = \inf\{t > 0 : X_t(\omega) \in D\}$ valued in
`ℝ≥0∞`, so non-hitting gives $\top = \infty$ without real `sInf ∅ = 0` degeneracy. -/
def strictFirstHittingTime (X : ℝ → Ω → E) (D : Set E) (ω : Ω) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {t : ℝ | 0 < t ∧ X t ω ∈ D})

theorem strictFirstHittingTime_def (X : ℝ → Ω → E) (D : Set E) (ω : Ω) :
    strictFirstHittingTime X D ω = sInf (ENNReal.ofReal '' {t : ℝ | 0 < t ∧ X t ω ∈ D}) := rfl

@[simp, grind =] theorem strictFirstHittingTime_empty (X : ℝ → Ω → E) (ω : Ω) :
    strictFirstHittingTime X ∅ ω = ⊤ := by simp [strictFirstHittingTime_def]

/-- Strict first hitting time is antitone in the target set $D$. -/
theorem strictFirstHittingTime_anti (X : ℝ → Ω → E) {D₁ D₂ : Set E} (h : D₁ ⊆ D₂) (ω : Ω) :
    strictFirstHittingTime X D₂ ω ≤ strictFirstHittingTime X D₁ ω :=
  sInf_le_sInf (image_mono fun _ ht ↦ ⟨ht.1, h ht.2⟩)

/-- If $X_t(\omega) \in D$ for some $t > 0$, then $\sigma_D(\omega) \le \mathrm{ofReal}(t)$. -/
theorem strictFirstHittingTime_le_of_mem (X : ℝ → Ω → E) {D : Set E} {t : ℝ} {ω : Ω}
    (ht : 0 < t) (hmem : X t ω ∈ D) : strictFirstHittingTime X D ω ≤ ENNReal.ofReal t :=
  sInf_le ⟨t, ⟨ht, hmem⟩, rfl⟩

/-- Strict first hitting time of a union is the infimum of the individual first hitting times. -/
theorem strictFirstHittingTime_iUnion {ι : Type*} (X : ℝ → Ω → E) (D : ι → Set E) (ω : Ω) :
    strictFirstHittingTime X (⋃ i, D i) ω = ⨅ i, strictFirstHittingTime X (D i) ω := by
  refine le_antisymm
    (le_iInf fun i ↦ strictFirstHittingTime_anti X (subset_iUnion D i) ω) (le_sInf ?_)
  rintro _ ⟨t, ⟨ht, hmem⟩, rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  exact iInf_le_of_le i (strictFirstHittingTime_le_of_mem X ht hi)

/-- Strict first hitting time of $D$ by $x + X$ equals that of $(x + \cdot)^{-1}(D)$ by $X$. -/
theorem strictFirstHittingTime_shiftedProcess_preimage [Add E] (X : ℝ → Ω → E) (x : E) (D : Set E)
    (ω : Ω) : strictFirstHittingTime (shiftedProcess X x) D ω =
      strictFirstHittingTime X ((x + ·) ⁻¹' D) ω := rfl
end FirstHittingTime

section HuntPredicates

variable {Ω E : Type*} [MeasurableSpace Ω] [AddGroup E] [MeasurableSpace E]

/-- A set $D \subseteq E$ is **polar** for $X$ under $P$ if there is a measurable superset
$C \supseteq D$ with $P(\sigma_C(x + X) < \infty) = 0$ for every starting point $x \in E$. -/
def IsPolarSet (P : Measure Ω) (X : ℝ → Ω → E) (D : Set E) : Prop :=
  ∃ C : Set E, MeasurableSet C ∧ D ⊆ C ∧
    ∀ x : E, P {ω | strictFirstHittingTime (shiftedProcess X x) C ω < ⊤} = 0

@[simp, grind =] theorem isPolarSet_iff (P : Measure Ω) (X : ℝ → Ω → E) (D : Set E) :
    IsPolarSet P X D ↔ ∃ C : Set E, MeasurableSet C ∧ D ⊆ C ∧
      ∀ x : E, P {ω | strictFirstHittingTime (shiftedProcess X x) C ω < ⊤} = 0 := Iff.rfl

/-- A set $D \subseteq E$ is **thin** for $X$ under $P$ if there is a measurable superset
$C \supseteq D$ with $P(\sigma_C(x + X) = 0) = 0$ for every starting point $x \in E$. -/
def IsThinSet (P : Measure Ω) (X : ℝ → Ω → E) (D : Set E) : Prop :=
  ∃ C : Set E, MeasurableSet C ∧ D ⊆ C ∧
    ∀ x : E, P {ω | strictFirstHittingTime (shiftedProcess X x) C ω = 0} = 0

@[simp, grind =] theorem isThinSet_iff (P : Measure Ω) (X : ℝ → Ω → E) (D : Set E) :
    IsThinSet P X D ↔ ∃ C : Set E, MeasurableSet C ∧ D ⊆ C ∧
      ∀ x : E, P {ω | strictFirstHittingTime (shiftedProcess X x) C ω = 0} = 0 := Iff.rfl

/-- A set $D \subseteq E$ is **semipolar** for $X$ under $P$ if it lies in a countable union of
thin sets. -/
def IsSemipolarSet (P : Measure Ω) (X : ℝ → Ω → E) (D : Set E) : Prop :=
  ∃ Dseq : ℕ → Set E, (∀ k, IsThinSet P X (Dseq k)) ∧ D ⊆ ⋃ k, Dseq k

@[simp, grind =] theorem isSemipolarSet_iff (P : Measure Ω) (X : ℝ → Ω → E) (D : Set E) :
    IsSemipolarSet P X D ↔
      ∃ Dseq : ℕ → Set E, (∀ k, IsThinSet P X (Dseq k)) ∧ D ⊆ ⋃ k, Dseq k := Iff.rfl

/-- A process $X$ satisfies **Hunt's hypothesis (H)** under $P$ if every semipolar set is polar. -/
def SatisfiesHuntHypothesis (P : Measure Ω) (X : ℝ → Ω → E) : Prop :=
  ∀ D : Set E, IsSemipolarSet P X D → IsPolarSet P X D

@[simp, grind =] theorem satisfiesHuntHypothesis_iff (P : Measure Ω) (X : ℝ → Ω → E) :
    SatisfiesHuntHypothesis P X ↔ ∀ D : Set E, IsSemipolarSet P X D → IsPolarSet P X D := Iff.rfl

theorem IsPolarSet.mono {P : Measure Ω} {X : ℝ → Ω → E} {D₁ D₂ : Set E}
    (h : IsPolarSet P X D₂) (hsub : D₁ ⊆ D₂) : IsPolarSet P X D₁ :=
  let ⟨C, hCm, hCsub, hC⟩ := h; ⟨C, hCm, hsub.trans hCsub, hC⟩

theorem IsPolarSet.empty (P : Measure Ω) (X : ℝ → Ω → E) : IsPolarSet P X ∅ :=
  ⟨∅, MeasurableSet.empty, Subset.rfl, fun _ ↦ by simp⟩

theorem IsThinSet.mono {P : Measure Ω} {X : ℝ → Ω → E} {D₁ D₂ : Set E}
    (h : IsThinSet P X D₂) (hsub : D₁ ⊆ D₂) : IsThinSet P X D₁ :=
  let ⟨C, hCm, hCsub, hC⟩ := h; ⟨C, hCm, hsub.trans hCsub, hC⟩

theorem IsThinSet.empty (P : Measure Ω) (X : ℝ → Ω → E) : IsThinSet P X ∅ :=
  ⟨∅, MeasurableSet.empty, Subset.rfl, fun _ ↦ by simp⟩

/-- Every polar set is thin. -/
theorem IsPolarSet.isThinSet {P : Measure Ω} {X : ℝ → Ω → E} {D : Set E} (h : IsPolarSet P X D) :
    IsThinSet P X D := let ⟨C, hCm, hCsub, hC⟩ := h; ⟨C, hCm, hCsub, fun x ↦ measure_mono_null
  (fun _ hω ↦ lt_of_eq_of_lt hω ENNReal.zero_lt_top) (hC x)⟩

theorem IsSemipolarSet.mono {P : Measure Ω} {X : ℝ → Ω → E} {D₁ D₂ : Set E}
    (h : IsSemipolarSet P X D₂) (hsub : D₁ ⊆ D₂) : IsSemipolarSet P X D₁ :=
  let ⟨s, hs, hss⟩ := h; ⟨s, hs, hsub.trans hss⟩

/-- Every thin set is semipolar. -/
theorem IsThinSet.isSemipolarSet {P : Measure Ω} {X : ℝ → Ω → E} {D : Set E}
    (h : IsThinSet P X D) : IsSemipolarSet P X D :=
  ⟨fun _ ↦ D, fun _ ↦ h, subset_iUnion (fun _ : ℕ ↦ D) 0⟩

/-- Every polar set is semipolar. -/
theorem IsPolarSet.isSemipolarSet {P : Measure Ω} {X : ℝ → Ω → E} {D : Set E}
    (h : IsPolarSet P X D) : IsSemipolarSet P X D := h.isThinSet.isSemipolarSet

theorem IsSemipolarSet.empty (P : Measure Ω) (X : ℝ → Ω → E) : IsSemipolarSet P X ∅ :=
  (IsThinSet.empty P X).isSemipolarSet

/-- Countable unions of semipolar sets are semipolar. -/
theorem IsSemipolarSet.iUnion {P : Measure Ω} {X : ℝ → Ω → E} {D : ℕ → Set E}
    (hD : ∀ n, IsSemipolarSet P X (D n)) : IsSemipolarSet P X (⋃ n, D n) := by
  choose S hS hsub using hD
  exact ⟨fun k ↦ S (Nat.unpair k).1 (Nat.unpair k).2, fun k ↦ hS _ _,
    iUnion_subset fun n ↦ (hsub n).trans (iUnion_subset fun m x hx ↦
      mem_iUnion.mpr ⟨Nat.pair n m, by simpa [Nat.unpair_pair] using hx⟩)⟩

/-- Under Hunt's hypothesis (H), any countable union of polar sets is polar. -/
theorem IsPolarSet.iUnion_of_satisfiesHuntHypothesis {P : Measure Ω} {X : ℝ → Ω → E}
    (hH : SatisfiesHuntHypothesis P X) {D : ℕ → Set E} (hD : ∀ n, IsPolarSet P X (D n)) :
    IsPolarSet P X (⋃ n, D n) :=
  hH (⋃ n, D n) (IsSemipolarSet.iUnion fun n ↦ (hD n).isSemipolarSet)

/-- Under Hunt's hypothesis (H), polar, thin, and semipolar sets coincide (`List.TFAE`). -/
theorem tfae_isPolarSet_isThinSet_isSemipolarSet_of_satisfiesHuntHypothesis
    {P : Measure Ω} {X : ℝ → Ω → E} (hH : SatisfiesHuntHypothesis P X) (D : Set E) :
    List.TFAE [IsPolarSet P X D, IsThinSet P X D, IsSemipolarSet P X D] := by
  tfae_have 1 → 2 := IsPolarSet.isThinSet
  tfae_have 2 → 3 := IsThinSet.isSemipolarSet
  tfae_have 3 → 1 := hH D; tfae_finish

/-- Positive witness: the constant zero process $X_t \equiv 0$ satisfies Hunt's hypothesis (H). -/
theorem satisfiesHuntHypothesis_const_zero (P : Measure Ω) [IsProbabilityMeasure P] :
    SatisfiesHuntHypothesis P (fun _ _ ↦ (0 : E)) := by
  have hthin_empty : ∀ D : Set E, IsThinSet P (fun _ _ ↦ (0 : E)) D → D = ∅ := by
    intro D ⟨C, _, hDC, hC⟩
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hhit : {ω : Ω | strictFirstHittingTime (shiftedProcess (fun _ _ ↦ (0 : E)) x) C ω = 0} =
        univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le
      rw [zero_add]
      by_cases htop : ε = ⊤
      · subst htop; exact le_top
      · have hle : strictFirstHittingTime (shiftedProcess (fun _ (_ : Ω) ↦ (0 : E)) x) C ω ≤
            ENNReal.ofReal ε.toReal := strictFirstHittingTime_le_of_mem _
          (ENNReal.toReal_pos hε.ne' htop) (by simpa [shiftedProcess_apply] using hDC hx)
        rwa [ENNReal.ofReal_toReal htop] at hle
    have hP := hC x; rw [hhit, measure_univ] at hP; exact one_ne_zero hP
  intro D ⟨S, hS, hsub⟩
  rw [eq_empty_of_subset_empty (hsub.trans (iUnion_subset fun k ↦ (hthin_empty _ (hS k)).subset))]
  exact IsPolarSet.empty P _

end HuntPredicates

section DriftCounterexample
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- For any nonzero drift vector $v \in \mathbb{R}^d$, $\{0\}$ is thin for $X_t = t \cdot v$. -/
theorem isThinSet_singleton_zero_smul_drift (P : Measure Ω) {v : Ed} (hv : v ≠ 0) :
    IsThinSet P (fun t _ ↦ t • v) ({0} : Set Ed) := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨{0}, measurableSet_singleton 0, Subset.rfl, fun x ↦ ?_⟩
  have hempty :
      {ω : Ω | strictFirstHittingTime (shiftedProcess (fun t _ ↦ t • v) x) {0} ω = 0} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rcases eq_or_ne x 0 with rfl | hx
    · have hset : {t : ℝ | 0 < t ∧ shiftedProcess (fun t _ ↦ t • v) 0 t ω ∈ ({0} : Set _)} =
          ∅ := by
        ext t; simp only [mem_ofPred_eq, shiftedProcess_apply, zero_add, mem_singleton_iff,
          smul_eq_zero, mem_empty_iff_false, iff_false, not_and]
        exact fun ht h0 ↦ h0.elim (fun h ↦ ht.ne' h) hv
      rw [strictFirstHittingTime_def, hset]; simp
    · have hle : ENNReal.ofReal (‖x‖ / ‖v‖) ≤
          strictFirstHittingTime (shiftedProcess (fun t _ ↦ t • v) x) {0} ω := by
        refine le_sInf ?_; rintro _ ⟨t, ⟨ht, hmem⟩, rfl⟩
        rw [shiftedProcess_apply, mem_singleton_iff] at hmem
        have hnorm := congrArg norm (eq_neg_of_add_eq_zero_right hmem)
        rw [norm_smul, Real.norm_of_nonneg ht.le, norm_neg] at hnorm
        rw [eq_div_of_mul_eq hv_pos.ne' hnorm]
      exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos (norm_pos_iff.mpr hx) hv_pos)) hle).ne'
  rw [hempty, measure_empty]

/-- For nonzero $v \in \mathbb{R}^d$, $\{0\}$ is semipolar for $X_t = t \cdot v$. -/
theorem isSemipolarSet_singleton_zero_smul_drift (P : Measure Ω) {v : Ed} (hv : v ≠ 0) :
    IsSemipolarSet P (fun t _ ↦ t • v) ({0} : Set Ed) :=
  (isThinSet_singleton_zero_smul_drift P hv).isSemipolarSet

/-- Under a probability measure $P$, $\{0\}$ is not polar for $X_t = t \cdot v$. -/
theorem not_isPolarSet_singleton_zero_smul_drift (P : Measure Ω) [IsProbabilityMeasure P] (v : Ed) :
    ¬ IsPolarSet P (fun t _ ↦ t • v) ({0} : Set Ed) := by
  rintro ⟨C, _, h0C, hC⟩
  have hhit : {ω : Ω | strictFirstHittingTime (shiftedProcess (fun t _ ↦ t • v) (-v)) C ω < ⊤} =
      univ := by
    ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact lt_of_le_of_lt (strictFirstHittingTime_le_of_mem _ zero_lt_one
      (by simpa [shiftedProcess_apply] using h0C (mem_singleton 0))) ENNReal.ofReal_lt_top
  have hP := hC (-v); rw [hhit, measure_univ] at hP; exact one_ne_zero hP

/-- Negative witness: any nonzero deterministic drift $X_t = t \cdot v$ ($v \ne 0$) on
$\mathbb{R}^d$ fails Hunt's hypothesis (H) under any probability measure $P$. -/
theorem not_satisfiesHuntHypothesis_smul_drift (P : Measure Ω) [IsProbabilityMeasure P]
    {v : Ed} (hv : v ≠ 0) : ¬ SatisfiesHuntHypothesis P (fun t _ ↦ t • v) := fun hH ↦
  not_isPolarSet_singleton_zero_smul_drift P v
    (hH {0} (isSemipolarSet_singleton_zero_smul_drift P hv))
end DriftCounterexample
end HittingTimesAndHunt

/-! ### Resolvent potentials, excessive functions, and the four potential principles -/

section ResolventAndPotentialPrinciples

section ProcessFiltration
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The $P$-augmented natural filtration of $(X_t)_{t \ge 0}$, intersected with the ambient
$\sigma$-algebra on $\Omega$ so that it forms a `Filtration ℝ≥0 ‹MeasurableSpace Ω›` without
extra measurability assumptions on $X$. -/
def processAugmentedNaturalFiltration (P : Measure Ω) (X : ℝ → Ω → E) :
    Filtration ℝ≥0 ‹MeasurableSpace Ω› where
  seq t :=
    ((⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (X (s : ℝ)) ‹MeasurableSpace E›) ⊔
      MeasurableSpace.generateFrom {A : Set Ω | MeasurableSet A ∧ P A = 0}) ⊓ ‹MeasurableSpace Ω›
  mono' _ _ h := by
    refine le_inf (le_trans inf_le_left ?_) inf_le_right
    refine sup_le ?_ le_sup_right
    exact le_trans (iSup₂_le fun s (hs : s ≤ _) ↦ le_iSup₂_of_le s (le_trans hs h) le_rfl)
      le_sup_left
  le' _ := inf_le_right

/-- When $(X_t)_{t \ge 0}$ is measurable at every $t \ge 0$, `processAugmentedNaturalFiltration`
equals the $P$-augmented natural $\sigma$-algebra $\sigma(X_s : 0 \le s \le t) \vee \mathcal{N}_P$.
-/
theorem processAugmentedNaturalFiltration_eq_of_measurable {P : Measure Ω} {X : ℝ → Ω → E}
    (hX : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t)) (t : ℝ≥0) :
    processAugmentedNaturalFiltration P X t =
      (⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (X (s : ℝ)) ‹MeasurableSpace E›) ⊔
        MeasurableSpace.generateFrom {A : Set Ω | MeasurableSet A ∧ P A = 0} := by
  dsimp only [processAugmentedNaturalFiltration]
  refine inf_eq_left.mpr (sup_le ?_ ?_)
  · exact iSup₂_le fun s _ ↦ (hX s.coe_nonneg).comap_le
  · exact MeasurableSpace.generateFrom_le fun _ hA ↦ hA.1

/-- The $P$-augmented right-continuous natural filtration $\mathcal{F}_{t+}^P(X)$ of
$(X_t)_{t \ge 0}$. -/
def processRightContFiltration (P : Measure Ω) (X : ℝ → Ω → E) :
    Filtration ℝ≥0 ‹MeasurableSpace Ω› :=
  (processAugmentedNaturalFiltration P X).rightCont

/-- Explicit right-limit formula for `processRightContFiltration`. -/
theorem processRightContFiltration_eq_iInf (P : Measure Ω) (X : ℝ → Ω → E) (t : ℝ≥0) :
    processRightContFiltration P X t =
      ⨅ u > t, processAugmentedNaturalFiltration P X u :=
  (processAugmentedNaturalFiltration P X).rightCont_eq t

/-- `processRightContFiltration P X` is right-continuous. -/
theorem isRightContinuous_processRightContFiltration (P : Measure Ω) (X : ℝ → Ω → E) :
    (processRightContFiltration P X).IsRightContinuous :=
  show (processAugmentedNaturalFiltration P X).rightCont.IsRightContinuous from inferInstance

/-- Every measurable $P$-null set belongs to `processRightContFiltration P X t`. -/
theorem measurableSet_processRightContFiltration_of_null (P : Measure Ω) (X : ℝ → Ω → E)
    {A : Set Ω} (hAm : MeasurableSet A) (hA0 : P A = 0) (t : ℝ≥0) :
    MeasurableSet[processRightContFiltration P X t] A := by
  rw [processRightContFiltration_eq_iInf]
  refine MeasurableSpace.measurableSet_iInf.mpr fun u ↦
    MeasurableSpace.measurableSet_iInf.mpr fun _ ↦ ?_
  exact ⟨MeasurableSpace.le_def.mp le_sup_right A
    (MeasurableSpace.measurableSet_generateFrom ⟨hAm, hA0⟩), hAm⟩

end ProcessFiltration

section AddPotentials
variable {Ω E : Type*} [MeasurableSpace Ω] [Add E]

/-- The $\alpha$-resolvent potential $(U^\alpha f)(x) =
\int_0^\infty e^{-\alpha t} \mathbb{E}[f(x + X_t)]\,dt$ for $X$ under $P$. -/
def levyResolventPotential (P : Measure Ω) (X : ℝ → Ω → E) (α : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * ∫ ω, f (shiftedProcess X x t ω) ∂P

theorem levyResolventPotential_def (P : Measure Ω) (X : ℝ → Ω → E) (α : ℝ) (f : E → ℝ) (x : E) :
    levyResolventPotential P X α f x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * ∫ ω, f (shiftedProcess X x t ω) ∂P := rfl

@[simp, grind =] theorem levyResolventPotential_zero (P : Measure Ω) (X : ℝ → Ω → E) (α : ℝ)
    (x : E) : levyResolventPotential P X α (fun _ ↦ 0) x = 0 := by simp [levyResolventPotential_def]

@[simp, grind =] theorem levyResolventPotential_zero_measure (X : ℝ → Ω → E) (α : ℝ) (f : E → ℝ)
    (x : E) : levyResolventPotential (0 : Measure Ω) X α f x = 0 := by
  simp [levyResolventPotential_def]

variable [MeasurableSpace E]

/-- A nonnegative measurable function $f : E \to \mathbb{R}$ is **$\alpha$-excessive** for $X$
under $P$ if $e^{-\alpha t}\mathbb{E}[f(x + X_t)] \le f(x)$ for $t \ge 0$ and converges to $f(x)$
as $t \downarrow 0$. -/
def IsExcessiveFunction (P : Measure Ω) (X : ℝ → Ω → E) (α : ℝ) (f : E → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x, Real.exp (-α * t) * ∫ ω, f (shiftedProcess X x t ω) ∂P ≤ f x) ∧
    ∀ x, Tendsto (fun t ↦ Real.exp (-α * t) * ∫ ω, f (shiftedProcess X x t ω) ∂P) (𝓝[>] 0) (𝓝 (f x))

@[simp, grind =] theorem isExcessiveFunction_iff (P : Measure Ω) (X : ℝ → Ω → E) (α : ℝ)
    (f : E → ℝ) : IsExcessiveFunction P X α f ↔ Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x, Real.exp (-α * t) * ∫ ω, f (shiftedProcess X x t ω) ∂P ≤ f x) ∧
      ∀ x, Tendsto (fun t ↦ Real.exp (-α * t) * ∫ ω, f (shiftedProcess X x t ω) ∂P)
        (𝓝[>] 0) (𝓝 (f x)) := Iff.rfl

theorem isExcessiveFunction_zero (P : Measure Ω) (X : ℝ → Ω → E) (α : ℝ) :
    IsExcessiveFunction P X α (fun _ ↦ 0) :=
  ⟨measurable_const, fun _ ↦ le_rfl, fun _ _ _ ↦ by simp, fun _ ↦ by simp⟩

theorem not_isExcessiveFunction_neg_one [Nonempty E] (P : Measure Ω) (X : ℝ → Ω → E) (α : ℝ) :
    ¬ IsExcessiveFunction P X α (fun _ ↦ -1) := fun h ↦
  absurd (h.2.1 (Classical.arbitrary E)) (by norm_num)

/-- An $\alpha$-excessive function $f$ is a **regular potential** if
$\mathbb{E}[e^{-\alpha T_n} f(x + X_{T_n}) \mathbf{1}_{\{T_n < \infty\}}] \to
\mathbb{E}[e^{-\alpha T} f(x + X_T) \mathbf{1}_{\{T < \infty\}}]$ for every starting point
$x \in E$ and every nondecreasing sequence of stopping times $T_n \uparrow T$ with respect to
`processRightContFiltration P X` (with the convention $e^{-\alpha \infty} f(x + X_\infty) := 0$).
-/
def IsRegularPotential (P : Measure Ω) (X : ℝ → Ω → E) (α : ℝ) (f : E → ℝ) : Prop :=
  IsExcessiveFunction P X α f ∧
    ∀ (x : E) (Tseq : ℕ → Ω → ℝ≥0∞) (T : Ω → ℝ≥0∞),
      (∀ n, IsStoppingTime (processRightContFiltration P X) (Tseq n)) →
      (∀ ω, Monotone (fun n ↦ Tseq n ω)) →
      (∀ ω, Tendsto (fun n ↦ Tseq n ω) atTop (𝓝 (T ω))) →
      Tendsto
        (fun n ↦ ∫ ω, (if Tseq n ω = ⊤ then 0 else
          Real.exp (-α * (Tseq n ω).toReal) *
            f (shiftedProcess X x (Tseq n ω).toReal ω)) ∂P)
        atTop
        (𝓝 (∫ ω, (if T ω = ⊤ then 0 else
          Real.exp (-α * (T ω).toReal) *
            f (shiftedProcess X x (T ω).toReal ω)) ∂P))

@[simp, grind =] theorem isRegularPotential_iff (P : Measure Ω) (X : ℝ → Ω → E) (α : ℝ)
    (f : E → ℝ) : IsRegularPotential P X α f ↔ IsExcessiveFunction P X α f ∧
      ∀ (x : E) (Tseq : ℕ → Ω → ℝ≥0∞) (T : Ω → ℝ≥0∞),
        (∀ n, IsStoppingTime (processRightContFiltration P X) (Tseq n)) →
        (∀ ω, Monotone (fun n ↦ Tseq n ω)) →
        (∀ ω, Tendsto (fun n ↦ Tseq n ω) atTop (𝓝 (T ω))) →
        Tendsto
          (fun n ↦ ∫ ω, (if Tseq n ω = ⊤ then 0 else
            Real.exp (-α * (Tseq n ω).toReal) *
              f (shiftedProcess X x (Tseq n ω).toReal ω)) ∂P)
          atTop
          (𝓝 (∫ ω, (if T ω = ⊤ then 0 else
            Real.exp (-α * (T ω).toReal) *
              f (shiftedProcess X x (T ω).toReal ω)) ∂P)) := Iff.rfl

theorem isRegularPotential_zero (P : Measure Ω) (X : ℝ → Ω → E) (α : ℝ) :
    IsRegularPotential P X α (fun _ ↦ 0) :=
  ⟨isExcessiveFunction_zero P X α, fun _ _ _ _ _ _ ↦ by simp⟩

theorem not_isRegularPotential_neg_one [Nonempty E] (P : Measure Ω) (X : ℝ → Ω → E) (α : ℝ) :
    ¬ IsRegularPotential P X α (fun _ ↦ -1) := fun h ↦ not_isExcessiveFunction_neg_one P X α h.1

/-- All $1$-excessive functions of $X$ under $P$ are lower semicontinuous. -/
def HasLowerSemicontinuousExcessive [TopologicalSpace E] (P : Measure Ω) (X : ℝ → Ω → E) : Prop :=
  ∀ f : E → ℝ, IsExcessiveFunction P X 1 f → LowerSemicontinuous f

@[simp, grind =] theorem hasLowerSemicontinuousExcessive_iff [TopologicalSpace E] (P : Measure Ω)
    (X : ℝ → Ω → E) : HasLowerSemicontinuousExcessive P X ↔
      ∀ f : E → ℝ, IsExcessiveFunction P X 1 f → LowerSemicontinuous f := Iff.rfl

/-- Positive witness for `HasLowerSemicontinuousExcessive` (zero measure). -/
theorem hasLowerSemicontinuousExcessive_zero_measure [TopologicalSpace E] (X : ℝ → Ω → E) :
    HasLowerSemicontinuousExcessive (0 : Measure Ω) X := fun f hf ↦ by
  rw [show f = fun _ ↦ 0 from funext fun x ↦ by have h := hf.2.2.2 x; simp at h; exact h.symm]
  exact lowerSemicontinuous_const
end AddPotentials

section KernelPrinciples
variable {E : Type*} [Sub E] [MeasurableSpace E]

/-- The $\alpha$-potential $(U^\alpha \nu)(x) = \int_E u^\alpha(x - y)\,d\nu(y)$ of a measure
$\nu$ with respect to a resolvent density kernel $u : \mathbb{R} \to E \to \mathbb{R}$. -/
def measureResolventPotential (u : ℝ → E → ℝ) (α : ℝ) (ν : Measure E) (x : E) : ℝ :=
  ∫ y, u α (x - y) ∂ν

theorem measureResolventPotential_def (u : ℝ → E → ℝ) (α : ℝ) (ν : Measure E) (x : E) :
    measureResolventPotential u α ν x = ∫ y, u α (x - y) ∂ν := rfl

@[simp, grind =] theorem measureResolventPotential_zero (u : ℝ → E → ℝ) (α : ℝ) (x : E) :
    measureResolventPotential u α (0 : Measure E) x = 0 := by simp [measureResolventPotential_def]

@[simp, grind =] theorem measureResolventPotential_zero_kernel (α : ℝ) (ν : Measure E) (x : E) :
    measureResolventPotential (fun _ _ ↦ (0 : ℝ)) α ν x = 0 := by
  simp [measureResolventPotential_def]

/-- The $\alpha$-potential $(U^\alpha \nu)(x)$ of a finite signed measure $\nu$ via its Jordan
decomposition $\nu = \nu_+ - \nu_-$. -/
def signedMeasureResolventPotential (u : ℝ → E → ℝ) (α : ℝ) (ν : SignedMeasure E) (x : E) : ℝ :=
  measureResolventPotential u α ν.toJordanDecomposition.posPart x -
    measureResolventPotential u α ν.toJordanDecomposition.negPart x

theorem signedMeasureResolventPotential_def (u : ℝ → E → ℝ) (α : ℝ) (ν : SignedMeasure E)
    (x : E) : signedMeasureResolventPotential u α ν x =
      measureResolventPotential u α ν.toJordanDecomposition.posPart x -
        measureResolventPotential u α ν.toJordanDecomposition.negPart x := rfl

@[simp, grind =] theorem signedMeasureResolventPotential_zero_kernel (α : ℝ) (ν : SignedMeasure E)
    (x : E) : signedMeasureResolventPotential (fun _ _ ↦ (0 : ℝ)) α ν x = 0 := by
  simp [signedMeasureResolventPotential_def]

/-- **Bounded maximum principle**: for every finite measure $\nu$ supported on a nonempty compact
set $K$ with $U^\alpha\nu$ bounded above, $\sup_E U^\alpha\nu = \sup_K U^\alpha\nu$. -/
def SatisfiesBoundedMaximumPrinciple [TopologicalSpace E] (u : ℝ → E → ℝ) (α : ℝ) : Prop :=
  ∀ (ν : Measure E) [IsFiniteMeasure ν] (K : Set E), IsCompact K → K.Nonempty → ν Kᶜ = 0 →
    BddAbove (range (measureResolventPotential u α ν)) →
    sSup (range (measureResolventPotential u α ν)) = sSup (measureResolventPotential u α ν '' K)

@[simp, grind =] theorem satisfiesBoundedMaximumPrinciple_iff [TopologicalSpace E] (u : ℝ → E → ℝ)
    (α : ℝ) : SatisfiesBoundedMaximumPrinciple u α ↔ ∀ (ν : Measure E) [IsFiniteMeasure ν]
      (K : Set E), IsCompact K → K.Nonempty → ν Kᶜ = 0 →
      BddAbove (range (measureResolventPotential u α ν)) →
      sSup (range (measureResolventPotential u α ν)) =
        sSup (measureResolventPotential u α ν '' K) := Iff.rfl

/-- Positive witness for the bounded maximum principle (zero kernel). -/
theorem satisfiesBoundedMaximumPrinciple_zero [TopologicalSpace E] (α : ℝ) :
    SatisfiesBoundedMaximumPrinciple (fun _ (_ : E) ↦ 0) α := fun ν _ K _ hKne _ _ ↦ by
  rw [show range (measureResolventPotential (fun _ _ ↦ (0 : ℝ)) α ν) = {0} by
      ext y; simp only [mem_range, measureResolventPotential_zero_kernel, mem_singleton_iff]
      exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hKne.some, hy.symm⟩⟩,
    show measureResolventPotential (fun _ _ ↦ (0 : ℝ)) α ν '' K = {0} by
      ext y; simp only [mem_image, measureResolventPotential_zero_kernel, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hKne.some, hKne.some_mem, hy.symm⟩⟩]

/-- **Bounded positivity principle**: for every finite signed measure $\nu$ whose potential
$U^\alpha \nu$ is bounded, the mutual energy $\int U^\alpha \nu\,d\nu \ge 0$. -/
def SatisfiesBoundedPositivityPrinciple (u : ℝ → E → ℝ) (α : ℝ) : Prop :=
  ∀ ν : SignedMeasure E, (∃ M : ℝ, ∀ x, |signedMeasureResolventPotential u α ν x| ≤ M) →
    0 ≤ (∫ x, signedMeasureResolventPotential u α ν x ∂ν.toJordanDecomposition.posPart) -
      ∫ x, signedMeasureResolventPotential u α ν x ∂ν.toJordanDecomposition.negPart

@[simp, grind =] theorem satisfiesBoundedPositivityPrinciple_iff (u : ℝ → E → ℝ) (α : ℝ) :
    SatisfiesBoundedPositivityPrinciple u α ↔ ∀ ν : SignedMeasure E,
      (∃ M : ℝ, ∀ x, |signedMeasureResolventPotential u α ν x| ≤ M) →
      0 ≤ (∫ x, signedMeasureResolventPotential u α ν x ∂ν.toJordanDecomposition.posPart) -
        ∫ x, signedMeasureResolventPotential u α ν x ∂ν.toJordanDecomposition.negPart := Iff.rfl

/-- Positive witness for the bounded positivity principle (zero kernel). -/
theorem satisfiesBoundedPositivityPrinciple_zero (α : ℝ) :
    SatisfiesBoundedPositivityPrinciple (fun _ (_ : E) ↦ 0) α := fun _ _ ↦ by simp
end KernelPrinciples

section GroupPrinciples
variable {Ω E : Type*} [MeasurableSpace Ω] [AddGroup E] [MeasurableSpace E]

/-- A process $X$ on $E$ has resolvent densities with respect to $\lambda$ if a nonnegative
measurable kernel $u^\alpha$ represents $U^\alpha f(x) = \int_E u^\alpha(x - y) f(y)\,d\lambda(y)$
for all $\alpha > 0$ and bounded measurable $f$. -/
def HasResolventDensities (P : Measure Ω) (X : ℝ → Ω → E) (lam : Measure E) : Prop :=
  ∃ u : ℝ → E → ℝ, (∀ α > 0, Measurable (u α) ∧ ∀ x, 0 ≤ u α x) ∧
    ∀ α > 0, ∀ f : E → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ∀ x,
      levyResolventPotential P X α f x = ∫ y, u α (x - y) * f y ∂lam

@[simp, grind =] theorem hasResolventDensities_iff (P : Measure Ω) (X : ℝ → Ω → E)
    (lam : Measure E) : HasResolventDensities P X lam ↔
      ∃ u : ℝ → E → ℝ, (∀ α > 0, Measurable (u α) ∧ ∀ x, 0 ≤ u α x) ∧
        ∀ α > 0, ∀ f : E → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ∀ x,
          levyResolventPotential P X α f x = ∫ y, u α (x - y) * f y ∂lam := Iff.rfl

/-- Positive witness for `HasResolventDensities` (zero measure, zero kernel). -/
theorem hasResolventDensities_zero_measure (X : ℝ → Ω → E) (lam : Measure E) :
    HasResolventDensities (0 : Measure Ω) X lam :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ ⟨measurable_const, fun _ ↦ le_rfl⟩, fun _ _ _ _ _ _ ↦ by simp⟩

variable [TopologicalSpace E]

/-- **Bounded energy principle**: every compactly supported finite measure $\nu$ with
$U^\alpha \nu$ bounded above does not charge any semipolar set. -/
def SatisfiesBoundedEnergyPrinciple (P : Measure Ω) (X : ℝ → Ω → E) (u : ℝ → E → ℝ) (α : ℝ) :
    Prop := ∀ (ν : Measure E) [IsFiniteMeasure ν] (K : Set E), IsCompact K → ν Kᶜ = 0 →
      BddAbove (range (measureResolventPotential u α ν)) → ∀ D : Set E, IsSemipolarSet P X D →
        ν D = 0

@[simp, grind =] theorem satisfiesBoundedEnergyPrinciple_iff (P : Measure Ω) (X : ℝ → Ω → E)
    (u : ℝ → E → ℝ) (α : ℝ) : SatisfiesBoundedEnergyPrinciple P X u α ↔
      ∀ (ν : Measure E) [IsFiniteMeasure ν] (K : Set E), IsCompact K → ν Kᶜ = 0 →
        BddAbove (range (measureResolventPotential u α ν)) →
        ∀ D : Set E, IsSemipolarSet P X D → ν D = 0 := Iff.rfl

/-- **Bounded regularity principle**: for every compactly supported finite measure $\nu$ with
$U^\alpha \nu$ bounded above, $U^\alpha \nu$ is a regular potential. -/
def SatisfiesBoundedRegularityPrinciple (P : Measure Ω) (X : ℝ → Ω → E) (u : ℝ → E → ℝ) (α : ℝ) :
    Prop := ∀ (ν : Measure E) [IsFiniteMeasure ν] (K : Set E), IsCompact K → ν Kᶜ = 0 →
      BddAbove (range (measureResolventPotential u α ν)) →
      IsRegularPotential P X α (measureResolventPotential u α ν)

@[simp, grind =] theorem satisfiesBoundedRegularityPrinciple_iff (P : Measure Ω) (X : ℝ → Ω → E)
    (u : ℝ → E → ℝ) (α : ℝ) : SatisfiesBoundedRegularityPrinciple P X u α ↔
      ∀ (ν : Measure E) [IsFiniteMeasure ν] (K : Set E), IsCompact K → ν Kᶜ = 0 →
        BddAbove (range (measureResolventPotential u α ν)) →
        IsRegularPotential P X α (measureResolventPotential u α ν) := Iff.rfl

/-- Bundled conjunction of the four potential-theoretic principles equivalent to Hunt's (H). -/
def SatisfiesFourPotentialPrinciples (P : Measure Ω) (X : ℝ → Ω → E) (u : ℝ → E → ℝ) (α : ℝ) :
    Prop := SatisfiesBoundedMaximumPrinciple u α ∧ SatisfiesBoundedEnergyPrinciple P X u α ∧
      SatisfiesBoundedRegularityPrinciple P X u α ∧ SatisfiesBoundedPositivityPrinciple u α

@[simp, grind =] theorem satisfiesFourPotentialPrinciples_iff (P : Measure Ω) (X : ℝ → Ω → E)
    (u : ℝ → E → ℝ) (α : ℝ) : SatisfiesFourPotentialPrinciples P X u α ↔
      SatisfiesBoundedMaximumPrinciple u α ∧ SatisfiesBoundedEnergyPrinciple P X u α ∧
        SatisfiesBoundedRegularityPrinciple P X u α ∧ SatisfiesBoundedPositivityPrinciple u α :=
  Iff.rfl

/-- Positive witness for the bounded energy principle (constant zero process). -/
theorem satisfiesBoundedEnergyPrinciple_const_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (u : ℝ → E → ℝ) (α : ℝ) : SatisfiesBoundedEnergyPrinciple P (fun _ _ ↦ (0 : E)) u α := by
  intro ν _ K _ _ _ D hD
  obtain ⟨C, _, hDC, hC⟩ := satisfiesHuntHypothesis_const_zero (E := E) P D hD
  rw [show D = ∅ from eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have hhit : {ω : Ω | strictFirstHittingTime (shiftedProcess (fun _ _ ↦ (0 : E)) x) C ω < ⊤} =
        univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact lt_of_le_of_lt (strictFirstHittingTime_le_of_mem _ zero_lt_one
        (by simpa [shiftedProcess_apply] using hDC hx)) ENNReal.ofReal_lt_top
    have hx0 := hC x; rw [hhit, measure_univ] at hx0; exact one_ne_zero hx0, measure_empty]

/-- Positive witness for the bounded regularity principle (zero kernel). -/
theorem satisfiesBoundedRegularityPrinciple_zero (P : Measure Ω) (X : ℝ → Ω → E) (α : ℝ) :
    SatisfiesBoundedRegularityPrinciple P X (fun _ _ ↦ 0) α := fun ν _ _ _ _ _ ↦ by
  rw [show measureResolventPotential (fun _ _ ↦ (0 : ℝ)) α ν = fun _ ↦ 0 by ext x; simp]
  exact isRegularPotential_zero P X α

/-- Positive witness: the constant zero process with zero kernel satisfies all four principles. -/
theorem satisfiesFourPotentialPrinciples_const_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (α : ℝ) : SatisfiesFourPotentialPrinciples P (fun _ _ ↦ (0 : E)) (fun _ _ ↦ 0) α :=
  ⟨satisfiesBoundedMaximumPrinciple_zero α,
    satisfiesBoundedEnergyPrinciple_const_zero P (fun _ _ ↦ 0) α,
    satisfiesBoundedRegularityPrinciple_zero P (fun _ _ ↦ 0) α,
    satisfiesBoundedPositivityPrinciple_zero α⟩
end GroupPrinciples

section NegativePrincipleWitnesses
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Negative witness: nonzero drift $X_t = t \cdot v$ fails `SatisfiesBoundedEnergyPrinciple`. -/
theorem not_satisfiesBoundedEnergyPrinciple_smul_drift {d : ℕ} (P : Measure Ω)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (α : ℝ) :
    ¬ SatisfiesBoundedEnergyPrinciple P (fun t _ ↦ t • v) (fun _ _ ↦ 0) α := fun hBE ↦ by
  have hK : (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) ({0} : Set _)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
  have h0 := hBE (Measure.dirac 0) {0} isCompact_singleton hK ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩
    {0} (isSemipolarSet_singleton_zero_smul_drift P hv)
  rw [Measure.dirac_apply' _ (measurableSet_singleton 0)] at h0; simp at h0

/-- Negative witness: nonzero drift $X_t = t \cdot v$ fails `SatisfiesFourPotentialPrinciples`. -/
theorem not_satisfiesFourPotentialPrinciples_smul_drift {d : ℕ} (P : Measure Ω)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (α : ℝ) :
    ¬ SatisfiesFourPotentialPrinciples P (fun t _ ↦ t • v) (fun _ _ ↦ 0) α :=
  fun h ↦ not_satisfiesBoundedEnergyPrinciple_smul_drift P hv α h.2.1

/-- Negative witness for `HasLowerSemicontinuousExcessive`: $\mathbf{1}_{\{0\}}$ is $1$-excessive
for the constant zero process on $\mathbb{R}$ yet not lower semicontinuous. -/
theorem not_hasLowerSemicontinuousExcessive_const_zero_real (P : Measure Ω)
    [IsProbabilityMeasure P] : ¬ HasLowerSemicontinuousExcessive P (fun _ _ ↦ (0 : ℝ)) := by
  intro hLSC; let f : ℝ → ℝ := ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
  have hf_exc : IsExcessiveFunction P (fun _ _ ↦ (0 : ℝ)) 1 f := by
    refine ⟨measurable_const.indicator (measurableSet_singleton 0),
      fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, fun t ht x ↦ ?_, fun x ↦ ?_⟩
    · simp only [shiftedProcess_apply, add_zero, integral_const, probReal_univ, one_smul]
      nlinarith [Set.indicator_nonneg (s := ({0} : Set ℝ)) (f := fun _ ↦ (1 : ℝ))
        (fun _ _ ↦ zero_le_one) x, Real.exp_le_one_iff.mpr (show -(1 : ℝ) * t ≤ 0 by linarith)]
    · simp only [shiftedProcess_apply, add_zero, integral_const, probReal_univ, one_smul]
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t) * f x).continuousAt
        (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hLSC f hf_exc 0 0 (by simp [f]))
  have hpos : 0 < f (δ / 2) := hball (show dist (δ / 2) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  rw [show f (δ / 2) = 0 from Set.indicator_of_notMem (by simp [ne_of_gt (half_pos hδ)]) _] at hpos
  exact lt_irrefl 0 hpos

/-- Negative witness for `IsRegularPotential`: for any $\alpha \in \mathbb{R}$, the resolvent
potential $f(x) = e^{\alpha x} \mathbf{1}_{(-\infty, 0)}(x)$ of the unit drift $X_t = t$ on
$\mathbb{R}$ fails stopping-time regularity along $T_n = 1 - \frac{1}{n + 2} \uparrow 1$ starting
from $x = -1$. -/
theorem not_isRegularPotential_unit_drift_resolvent (P : Measure Ω) [IsProbabilityMeasure P]
    (α : ℝ) :
    ¬ IsRegularPotential P (fun t _ ↦ t) α (fun x : ℝ ↦ if x < 0 then Real.exp (α * x) else 0) := by
  intro ⟨_, hreg⟩
  let q : ℕ → ℝ≥0 := fun n ↦
    ⟨1 - (1 : ℝ) / ((n : ℝ) + 2), by
      have hpos : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [div_le_one_of_le₀ hpos (by positivity)]⟩
  have hq : ∀ n : ℕ, ((q n : ℝ≥0) : ℝ) = 1 - (1 : ℝ) / ((n : ℝ) + 2) := fun _ ↦ rfl
  let Tseq : ℕ → Ω → ℝ≥0∞ := fun n _ ↦ (q n : ℝ≥0∞)
  let T : Ω → ℝ≥0∞ := fun _ ↦ (1 : ℝ≥0∞)
  have hstop : ∀ n, IsStoppingTime (processRightContFiltration P (fun t _ ↦ t)) (Tseq n) :=
    fun n ↦ isStoppingTime_const _ (q n)
  have hmono : ∀ ω, Monotone (fun n ↦ Tseq n ω) := fun _ n m hnm ↦ by
    change ((q n : ℝ≥0) : ℝ≥0∞) ≤ ((q m : ℝ≥0) : ℝ≥0∞)
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, hq, hq]
    have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by
      linarith [show (n : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hnm]
    linarith [one_div_le_one_div_of_le h1 h2]
  have htend : ∀ ω, Tendsto (fun n ↦ Tseq n ω) atTop (𝓝 (T ω)) := fun _ ↦ by
    have hreal : Tendsto (fun n : ℕ ↦ ((q n : ℝ≥0) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
      simp_rw [hq]
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hnn : Tendsto q atTop (𝓝 (1 : ℝ≥0)) := NNReal.tendsto_coe.mp hreal
    change Tendsto (ENNReal.ofNNReal ∘ q) atTop (𝓝 ((1 : ℝ≥0) : ℝ≥0∞))
    exact (ENNReal.continuous_coe.tendsto (1 : ℝ≥0)).comp hnn
  have hlim := hreg (-1) Tseq T hstop hmono htend
  have hlhs : ∀ n, (∫ ω, (if Tseq n ω = ⊤ then 0 else
      Real.exp (-α * (Tseq n ω).toReal) *
        (if shiftedProcess (fun t _ ↦ t) (-1) (Tseq n ω).toReal ω < 0 then
          Real.exp (α * shiftedProcess (fun t _ ↦ t) (-1) (Tseq n ω).toReal ω) else 0)) ∂P) =
      Real.exp (-α) := fun n ↦ by
    have hneg : -1 + ((q n : ℝ≥0) : ℝ) < 0 := by
      rw [hq]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    simp only [Tseq, ENNReal.coe_ne_top, ↓reduceIte, ENNReal.coe_toReal, shiftedProcess_apply, hneg,
      integral_const, probReal_univ, one_smul]
    rw [← Real.exp_add]; congr 1; ring
  have hrhs : (∫ ω, (if T ω = ⊤ then 0 else
      Real.exp (-α * (T ω).toReal) *
        (if shiftedProcess (fun t _ ↦ t) (-1) (T ω).toReal ω < 0 then
          Real.exp (α * shiftedProcess (fun t _ ↦ t) (-1) (T ω).toReal ω) else 0)) ∂P) = 0 := by
    simp [T, shiftedProcess_apply]
  simp_rw [hlhs, hrhs] at hlim
  exact (Real.exp_pos (-α)).ne' (tendsto_nhds_unique hlim tendsto_const_nhds).symm

/-- Negative witness: for $\alpha > 0$, the unit drift $X_t = t$ on $\mathbb{R}$ with its genuine
resolvent kernel $u^\alpha(z) = e^{\alpha z}\mathbf{1}_{(-\infty, 0)}(z)$ fails
`SatisfiesBoundedRegularityPrinciple`. -/
theorem not_satisfiesBoundedRegularityPrinciple_unit_drift (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α) :
    ¬ SatisfiesBoundedRegularityPrinciple P (fun t _ ↦ t)
      (fun a z ↦ if z < 0 then Real.exp (a * z) else 0) α := by
  intro hBR
  have hK : (Measure.dirac (0 : ℝ)) ({0} : Set ℝ)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
  have hpot : measureResolventPotential (fun a z ↦ if z < 0 then Real.exp (a * z) else 0) α
      (Measure.dirac 0) = fun x : ℝ ↦ if x < 0 then Real.exp (α * x) else 0 := by
    ext x; simp [measureResolventPotential_def]
  have hbdd : BddAbove (range (measureResolventPotential
      (fun a z ↦ if z < 0 then Real.exp (a * z) else 0) α (Measure.dirac 0))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [hpot]
    dsimp only
    split_ifs with hx
    · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα.le hx.le)
    · exact zero_le_one
  have hreg := hBR (Measure.dirac 0) {0} isCompact_singleton hK hbdd
  rw [hpot] at hreg
  exact not_isRegularPotential_unit_drift_resolvent P α hreg

/-- Negative witness for `HasResolventDensities`: the constant zero process on $\mathbb{R}$ under
a probability measure has no resolvent density with respect to the zero reference measure. -/
theorem not_hasResolventDensities_const_zero_zero_measure (P : Measure Ω)
    [IsProbabilityMeasure P] : ¬ HasResolventDensities P (fun _ _ ↦ (0 : ℝ)) (0 : Measure ℝ) := by
  rintro ⟨u, _, hu⟩
  have h1 := hu 1 zero_lt_one (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by simp⟩ 0
  simp only [levyResolventPotential_def, integral_const, probReal_univ, one_smul, mul_one,
    integral_zero_measure, neg_mul, one_mul] at h1
  exact one_ne_zero (α := ℝ) (by simpa [one_div] using integral_exp_neg_Ioi_zero.symm.trans h1)
end NegativePrincipleWitnesses
end ResolventAndPotentialPrinciples

/-! ### Glover–Rao subordination, Getoor's conjecture, and independent-sum stability -/

section SubordinationAndConjectures

/-- The subordinated (time-changed) process $(X_{T_t})_{t \in \mathbb{R}}$. -/
def subordinatedProcess {Ω E : Type*} (X : ℝ → Ω → E) (T : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : E :=
  X (T t ω) ω

theorem subordinatedProcess_def {Ω E : Type*} (X : ℝ → Ω → E) (T : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    subordinatedProcess X T t ω = X (T t ω) ω := rfl

@[simp, grind =] theorem subordinatedProcess_apply {Ω E : Type*} (X : ℝ → Ω → E) (T : ℝ → Ω → ℝ)
    (t : ℝ) (ω : Ω) : subordinatedProcess X T t ω = X (T t ω) ω := rfl

section ProcessIndependence
variable {Ω E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂]

/-- Two stochastic processes $(X_t)_{t \ge 0}$ and $(Y_t)_{t \ge 0}$ are **independent** under $P$
if their path-valued random variables on $[0, \infty)$ (equivalently, the generated
$\sigma$-algebras $\sigma(X_s : s \ge 0)$ and $\sigma(Y_t : t \ge 0)$) are independent under $P$.
-/
def IndepProcesses (X : ℝ → Ω → E₁) (Y : ℝ → Ω → E₂) (P : Measure Ω) : Prop :=
  IndepFun (fun ω (s : ℝ≥0) ↦ X (s : ℝ) ω) (fun ω (t : ℝ≥0) ↦ Y (t : ℝ) ω) P

@[simp, grind =] theorem indepProcesses_iff (X : ℝ → Ω → E₁) (Y : ℝ → Ω → E₂) (P : Measure Ω) :
    IndepProcesses X Y P ↔
      IndepFun (fun ω (s : ℝ≥0) ↦ X (s : ℝ) ω) (fun ω (t : ℝ≥0) ↦ Y (t : ℝ) ω) P := Iff.rfl

/-- `IndepProcesses X Y P` is equivalent to independence of the full process $\sigma$-algebras
$\sigma(X_s : s \ge 0)$ and $\sigma(Y_t : t \ge 0)$. -/
theorem indepProcesses_iff_indep (X : ℝ → Ω → E₁) (Y : ℝ → Ω → E₂) (P : Measure Ω) :
    IndepProcesses X Y P ↔
      Indep (⨆ s : ℝ≥0, MeasurableSpace.comap (X (s : ℝ)) ‹MeasurableSpace E₁›)
        (⨆ t : ℝ≥0, MeasurableSpace.comap (Y (t : ℝ)) ‹MeasurableSpace E₂›) P := by
  rw [indepProcesses_iff, IndepFun_iff_Indep, MeasurableSpace.comap_process_pi,
    MeasurableSpace.comap_process_pi]

/-- Full process independence implies pairwise marginal independence at all nonnegative times. -/
theorem IndepProcesses.indepFun_eval {X : ℝ → Ω → E₁} {Y : ℝ → Ω → E₂} {P : Measure Ω}
    (h : IndepProcesses X Y P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IndepFun (X s) (Y t) P := by
  rw [indepProcesses_iff_indep] at h
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le h
    (le_iSup_of_le ⟨s, hs⟩ le_rfl) (le_iSup_of_le ⟨t, ht⟩ le_rfl)

/-- Symmetry of process independence. -/
theorem IndepProcesses.symm {X : ℝ → Ω → E₁} {Y : ℝ → Ω → E₂} {P : Measure Ω}
    (h : IndepProcesses X Y P) : IndepProcesses Y X P :=
  IndepFun.symm h

end ProcessIndependence

section GloverRao
variable {Ω E : Type*} [MeasurableSpace Ω] [AddGroup E] [MeasurableSpace E]

/-- The **Glover–Rao subordination property**: whenever $T$ is a subordinator independent of $X$
(as full stochastic processes on $[0, \infty)$) satisfying Hunt's hypothesis (H),
`subordinatedProcess X T` satisfies Hunt's hypothesis (H). -/
def SatisfiesGloverRaoSubordination (P : Measure Ω) (X : ℝ → Ω → E) (T : ℝ → Ω → ℝ) : Prop :=
  IsSubordinator P T → IndepProcesses X T P →
    SatisfiesHuntHypothesis P T → SatisfiesHuntHypothesis P (subordinatedProcess X T)

@[simp, grind =] theorem satisfiesGloverRaoSubordination_iff (P : Measure Ω) (X : ℝ → Ω → E)
    (T : ℝ → Ω → ℝ) : SatisfiesGloverRaoSubordination P X T ↔
      (IsSubordinator P T → IndepProcesses X T P →
        SatisfiesHuntHypothesis P T → SatisfiesHuntHypothesis P (subordinatedProcess X T)) :=
  Iff.rfl

/-- Unconditional base case: when $T \equiv 0$ and $X_0 \equiv 0$, `subordinatedProcess X T`
satisfies Hunt's hypothesis (H) under any probability measure $P$. -/
theorem satisfiesHuntHypothesis_subordinatedProcess_zero (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℝ → Ω → E} (hX0 : ∀ ω, X 0 ω = 0) :
    SatisfiesHuntHypothesis P (subordinatedProcess X (fun _ _ ↦ 0)) := by
  rw [show subordinatedProcess X (fun _ _ ↦ 0) = fun _ _ ↦ (0 : E) by ext t ω; simp [hX0 ω]]
  exact satisfiesHuntHypothesis_const_zero P
end GloverRao

/-- Sharpness witness: subordinating a nonzero drift $X_t = t \cdot v$ along $T_t = t$ fails (H). -/
theorem not_satisfiesHuntHypothesis_subordinatedProcess_unit_drift {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ¬ SatisfiesHuntHypothesis P (subordinatedProcess (fun t _ ↦ t • v) (fun t _ ↦ t)) :=
  not_satisfiesHuntHypothesis_smul_drift P hv

/-- **Getoor's conjecture** in dimension $d$ (open for $d \ge 1$): every càdlàg Lévy process $X$ on
$\mathbb{R}^d$ for which every thin linear hyperplane $\{x \mid \langle v, x \rangle = 0\}$
($v \ne 0$) is polar (equivalently, no nonzero one-dimensional projection $\langle v, X \rangle$
has finite variation with nonzero drift) satisfies Hunt's hypothesis (H). -/
def GetoorHuntConjecture (d : ℕ) : Prop :=
  ∀ ⦃Ω : Type⦄ [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
    IsLevyProcess P X →
    (∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 →
      IsThinSet P X {x | ⟪v, x⟫ = 0} → IsPolarSet P X {x | ⟪v, x⟫ = 0}) →
    SatisfiesHuntHypothesis P X

@[simp, grind =] theorem getoorHuntConjecture_iff (d : ℕ) : GetoorHuntConjecture d ↔
    ∀ ⦃Ω : Type⦄ [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      IsLevyProcess P X →
      (∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 →
        IsThinSet P X {x | ⟪v, x⟫ = 0} → IsPolarSet P X {x | ⟪v, x⟫ = 0}) →
      SatisfiesHuntHypothesis P X := Iff.rfl

/-- Base case: Getoor's conjecture holds unconditionally in dimension $d = 0$. -/
theorem getoorHuntConjecture_zero : GetoorHuntConjecture 0 := by
  intro Ω _ P X hX _
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hzero : X = fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 0)) := by
    ext t ω i; exact Fin.elim0 i
  rw [hzero]
  exact satisfiesHuntHypothesis_const_zero P

/-- **Independent-sum stability of Hunt's hypothesis (H)** in dimension $d$ (open question): if
$X_1$ and $X_2$ are independent càdlàg Lévy processes on $\mathbb{R}^d$ (as full stochastic
processes on $[0, \infty)$) both satisfying (H), does $X_1 + X_2$ satisfy (H)? -/
def IndependentLevySumPreservesHunt (d : ℕ) : Prop :=
  ∀ ⦃Ω : Type⦄ [MeasurableSpace Ω] (P : Measure Ω) (X₁ X₂ : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
    IsLevyProcess P X₁ → IsLevyProcess P X₂ → IndepProcesses X₁ X₂ P →
    SatisfiesHuntHypothesis P X₁ → SatisfiesHuntHypothesis P X₂ →
    SatisfiesHuntHypothesis P (fun t ω ↦ X₁ t ω + X₂ t ω)

@[simp, grind =] theorem independentLevySumPreservesHunt_iff (d : ℕ) :
    IndependentLevySumPreservesHunt d ↔
      ∀ ⦃Ω : Type⦄ [MeasurableSpace Ω] (P : Measure Ω) (X₁ X₂ : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
        IsLevyProcess P X₁ → IsLevyProcess P X₂ → IndepProcesses X₁ X₂ P →
        SatisfiesHuntHypothesis P X₁ → SatisfiesHuntHypothesis P X₂ →
        SatisfiesHuntHypothesis P (fun t ω ↦ X₁ t ω + X₂ t ω) := Iff.rfl

/-- Unconditional sharpness witness: without excluding thin non-polar hyperplanes, deterministic
nonzero drift $X_t = t \cdot v$ ($v \ne 0$) is a càdlàg Lévy process failing Hunt's hypothesis
(H). -/
theorem exists_isLevyProcess_not_satisfiesHuntHypothesis {d : ℕ} (hd : 0 < d) :
    ∃ (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)), IsLevyProcess (Measure.dirac (0 : ℝ)) X ∧
      ¬ SatisfiesHuntHypothesis (Measure.dirac (0 : ℝ)) X := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hv : v ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h; simp [v] at h0
  exact ⟨fun t _ ↦ t • v, isLevyProcess_mul_const v,
    not_satisfiesHuntHypothesis_smul_drift (Measure.dirac (0 : ℝ)) hv⟩

/-- Sharpness witness for Getoor's conjecture: Lebesgue resolvent densities alone do not imply
Hunt's hypothesis (H); in dimension $d = 1$, the deterministic unit drift $X_t = t \cdot e_0$ is a
càdlàg Lévy process admitting Lebesgue resolvent densities $u^\alpha(z) =
e^{\alpha z_0} \mathbf{1}_{\{z_0 < 0\}}$, yet failing Hunt's hypothesis (H). -/
theorem exists_isLevyProcess_hasResolventDensities_not_satisfiesHuntHypothesis_oneDim :
    ∃ (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 1)),
      IsLevyProcess (Measure.dirac (0 : ℝ)) X ∧
      HasResolventDensities (Measure.dirac (0 : ℝ)) X volume ∧
      ¬ SatisfiesHuntHypothesis (Measure.dirac (0 : ℝ)) X := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp [e₀] at h0
  let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun t _ ↦ t • e₀
  refine ⟨X, isLevyProcess_mul_const e₀, ?_,
    not_satisfiesHuntHypothesis_smul_drift (Measure.dirac (0 : ℝ)) he₀⟩
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun α z ↦
    if z 0 < 0 then Real.exp (α * z 0) else 0
  refine ⟨u, fun α _ ↦ ⟨?_, fun z ↦ by dsimp only [u]; split_ifs <;> positivity⟩,
    fun α _ f _ _ x ↦ ?_⟩
  · have hcoord : Measurable fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
    exact Measurable.ite (measurableSet_lt hcoord measurable_const)
      (Real.continuous_exp.measurable.comp (measurable_const.mul hcoord)) measurable_const
  · simp only [levyResolventPotential_def, shiftedProcess_apply, integral_dirac, X]
    let φ : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.toMeasurableEquiv.trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ)
    have hmp : MeasurePreserving φ volume volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
        (PiLp.volume_preserving_ofLp (Fin 1))
    have hφ_apply : ∀ y : EuclideanSpace ℝ (Fin 1), φ y = y 0 := fun _ ↦ rfl
    have hshift : ∀ t : ℝ, φ.symm (x 0 + t) = x + t • e₀ := fun t ↦ by
      ext i; fin_cases i; simp [φ, e₀]
    symm
    calc ∫ y : EuclideanSpace ℝ (Fin 1), u α (x - y) * f y
        = ∫ s : ℝ, (if x 0 - s < 0 then Real.exp (α * (x 0 - s)) else 0) * f (φ.symm s) := by
          have hcomp := hmp.integral_comp'
            (g := fun s : ℝ ↦
              (if x 0 - s < 0 then Real.exp (α * (x 0 - s)) else 0) * f (φ.symm s))
          rw [← hcomp]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [MeasurableEquiv.symm_apply_apply]
          simp only [hφ_apply, u, PiLp.sub_apply]
          rfl
      _ = ∫ t : ℝ, (if x 0 - (x 0 + t) < 0 then Real.exp (α * (x 0 - (x 0 + t))) else 0) *
            f (φ.symm (x 0 + t)) :=
          (integral_add_left_eq_self _ (x 0)).symm
      _ = ∫ t : ℝ, (Ioi (0 : ℝ)).indicator
            (fun t ↦ Real.exp (-α * t) * f (x + t • e₀)) t := by
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          dsimp only
          rw [hshift t]
          by_cases ht : 0 < t
          · rw [Set.indicator_of_mem ht, ite_eq_left (show x 0 - (x 0 + t) < 0 by linarith)]
            congr 2; ring
          · rw [Set.indicator_of_notMem ht, ite_eq_right (show ¬ x 0 - (x 0 + t) < 0 by linarith),
              zero_mul]
      _ = ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * f (x + t • e₀) :=
          integral_indicator measurableSet_Ioi

end SubordinationAndConjectures
end ProbabilityTheory
