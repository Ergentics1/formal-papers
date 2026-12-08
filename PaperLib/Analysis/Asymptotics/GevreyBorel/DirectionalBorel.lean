module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.Resummation
public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.SectorBounds
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Directional Borel Summability, Sectorial Gluing, and Stokes Phenomenon

Radius-blowup and evaluation lemmas for the formal Borel transform on power series rings
(`PowerSeries.borelTransform`, defined in `PaperLib.Combinatorics.Analytic.GeneratingSeries`),
complex directional rays (`Asymptotics.directionalRay`, `Asymptotics.directionalRayAngle`),
directional Borel–Laplace sums (`Asymptotics.directionalBorelSum`), holomorphy and sectorial gluing,
directional and global $1$-summability (`Asymptotics.HasDirectionalOneSum`,
`Asymptotics.IsOneSummableInDir`, `Asymptotics.IsOneSummable`) with algebraic closure and Gevrey-$1$
necessity, Stokes phenomenon via Riemann's removable singularity theorem, and concrete Euler and
squared-factorial witnesses. Circle-boundary singularities and $m$-summability / multi-summability
live in the companion module `MultiSummability`.

## Main declarations

- `PowerSeries.borelTransform_zero`, `PowerSeries.borelTransform_add`,
  `PowerSeries.borelTransform_smul`, `PowerSeries.coeff_borelTransform_eq_div`,
  `PowerSeries.evalAt_borelTransform_ofReal`, `PowerSeries.le_radius_borelTransform_of_bound`,
  `PowerSeries.ofReal_inv_le_radius_borelTransform_of_bound`: algebraic, evaluation, and
  radius-blowup comparison lemmas for `PowerSeries.borelTransform` under Gevrey-$1$ coefficient
  bounds.
- `Asymptotics.directionalRay`, `Asymptotics.directionalRay_def`,
  `Asymptotics.mem_directionalRay_iff`, `Asymptotics.zero_mem_directionalRay`,
  `Asymptotics.directionalRay_neg_one`, `Asymptotics.directionalRayAngle`,
  `Asymptotics.directionalRayAngle_def`, `Asymptotics.mem_directionalRayAngle_iff`,
  `Asymptotics.zero_mem_directionalRayAngle`, `Asymptotics.directionalRayAngle_pi`: complex rays.
- `Asymptotics.directionalBorelSum`, `Asymptotics.directionalBorelSum_def`,
  `Asymptotics.directionalBorelSum_apply`, `Asymptotics.directionalBorelSum_zero`,
  `Asymptotics.integrableOn_directionalBorelSum_integrand`,
  `Asymptotics.differentiableOn_directionalBorelSum`,
  `Asymptotics.directionalBorelSum_eq_of_analytic_sector`,
  `Asymptotics.exists_differentiableOn_sector_directionalBorelSum`: directional Borel–Laplace sums,
  holomorphy, and sectorial gluing.
- `Asymptotics.HasDirectionalOneSum`, `Asymptotics.hasDirectionalOneSum_def`,
  `Asymptotics.IsOneSummableInDir`, `Asymptotics.isOneSummableInDir_iff`,
  `Asymptotics.isOneSummableInDir_of_continuation`, `Asymptotics.IsOneSummableInDir.congr_exp`,
  `Asymptotics.IsOneSummable`, `Asymptotics.isOneSummable_def`,
  `Asymptotics.isOneSummable_of_finite_exceptions`,
  `Asymptotics.IsOneSummableInDir.isGevreySeries`,
  `Asymptotics.IsOneSummableInDir.radius_borelTransform_pos`,
  `Asymptotics.IsOneSummable.exists_isOneSummableInDir`,
  `Asymptotics.IsOneSummable.isGevreySeries`, and algebraic closure (`zero`, `add`, `const_smul`,
  `neg`, `sub`) for both `IsOneSummableInDir` and `IsOneSummable`.
- `Asymptotics.radius_pos_of_differentiableOn_punctured_ball_of_bounded`,
  `Asymptotics.not_bounded_on_punctured_ball_of_radius_eq_zero`: Stokes removable-singularity
  obstructions for divergent asymptotic series.
- `Asymptotics.eulerCoeff`, `Asymptotics.eulerCoeff_def`, `Asymptotics.eulerCoeff_apply`,
  `Asymptotics.isOneSummableInDir_eulerCoeff`, `Asymptotics.isOneSummable_eulerCoeff`,
  `Asymptotics.not_isOneSummableInDir_eulerCoeff_pi`,
  `Asymptotics.radius_mk_eulerCoeff_eq_zero`,
  `Asymptotics.not_bounded_on_punctured_ball_eulerCoeff`,
  `Asymptotics.not_isOneSummableInDir_factorial_sq`,
  `Asymptotics.not_isOneSummable_factorial_sq`,
  `Asymptotics.exists_isOneSummable`, `Asymptotics.exists_not_isOneSummable`: Euler and
  squared-factorial witnesses.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped Topology BigOperators ENNReal NNReal PowerSeries

/-! ### Formal Borel Transform on Power Series Rings -/

namespace PowerSeries

section AlgebraRat

variable {R : Type*} [CommSemiring R] [Algebra ℚ R]

/-- The formal Borel transform sends zero to zero. -/
lemma borelTransform_zero : borelTransform (0 : R⟦X⟧) = 0 := map_zero _

/-- The formal Borel transform is additive. -/
lemma borelTransform_add (f g : R⟦X⟧) :
    borelTransform (f + g) = borelTransform f + borelTransform g := map_add _ _ _

/-- The formal Borel transform commutes with scalar multiplication compatible with $\mathbb{Q}$. -/
lemma borelTransform_smul {S : Type*} [Semiring S] [Module S R] [SMulCommClass ℚ S R] (a : S)
    (f : R⟦X⟧) : borelTransform (a • f) = a • borelTransform f := by
  ext k
  simp only [coeff_borelTransform, coeff_smul, ← Algebra.smul_def, smul_comm]

end AlgebraRat

section FieldCharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Over a field of characteristic zero, the $k$-th coefficient of `borelTransform f` is
`coeff k f / (k.factorial : K)`. -/
lemma coeff_borelTransform_eq_div (f : K⟦X⟧) (k : ℕ) :
    coeff k (borelTransform f) = coeff k f / (k.factorial : K) := by
  rw [coeff_borelTransform, one_div, map_inv₀, map_natCast, inv_mul_eq_div]

end FieldCharZero

section ComplexEvalAndRadius

/-- Evaluating `PowerSeries.borelTransform f` at a real point $\xi$ agrees with
`Asymptotics.borelTransform` of the coefficient sequence of $f$. -/
lemma evalAt_borelTransform_ofReal (f : ℂ⟦X⟧) (ξ : ℝ) :
    (borelTransform f).evalAt (ξ : ℂ) = Asymptotics.borelTransform (fun k ↦ coeff k f) ξ := by
  rw [evalAt_def, Asymptotics.borelTransform_apply]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_borelTransform_eq_div, smul_eq_mul, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast]
  ring

/-- **Borel radius-blowup comparison**: if $\|c_k\| \le C A^k k!$ for all $k \in \mathbb{N}$ with
$A > 0$, then the formal Borel transform of $f = \sum c_k X^k$ has radius of convergence at least
$A^{-1}$. -/
theorem le_radius_borelTransform_of_bound {K : Type*} [RCLike K] {f : K⟦X⟧} {C : ℝ} {A : ℝ≥0}
    (hA : 0 < A) (hc : ∀ k : ℕ, ‖coeff k f‖ ≤ C * (A : ℝ) ^ k * (k.factorial : ℝ)) :
    ((A : ℝ≥0∞)⁻¹) ≤ (borelTransform f).radius := by
  rw [← ENNReal.coe_inv hA.ne']
  refine le_radius_of_bound C (r := A⁻¹) fun k ↦ ?_
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [coeff_borelTransform_eq_div, norm_div, RCLike.norm_natCast, NNReal.coe_inv]
  calc (‖coeff k f‖ / (k.factorial : ℝ)) * ((A : ℝ)⁻¹) ^ k
      ≤ ((C * (A : ℝ) ^ k * (k.factorial : ℝ)) / (k.factorial : ℝ)) * ((A : ℝ)⁻¹) ^ k := by
        gcongr; exact hc k
    _ = C * ((A : ℝ) * (A : ℝ)⁻¹) ^ k := by rw [mul_pow]; field_simp [hfac]
    _ = C := by rw [mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr hA.ne'), one_pow, mul_one]

/-- Real-radius variant of `PowerSeries.le_radius_borelTransform_of_bound`. -/
theorem ofReal_inv_le_radius_borelTransform_of_bound {K : Type*} [RCLike K] {f : K⟦X⟧} {C A : ℝ}
    (hA : 0 < A) (hc : ∀ k : ℕ, ‖coeff k f‖ ≤ C * A ^ k * (k.factorial : ℝ)) :
    ENNReal.ofReal A⁻¹ ≤ (borelTransform f).radius := by
  let A₀ : ℝ≥0 := ⟨A, hA.le⟩
  have heq : ENNReal.ofReal A⁻¹ = (A₀ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hA, ENNReal.ofReal_eq_coe_nnreal hA.le]; rfl
  rw [heq]
  exact le_radius_borelTransform_of_bound (A := A₀) hA hc

end ComplexEvalAndRadius

end PowerSeries

/-! ### Directional Rays, Directional Borel Sum, Holomorphy, and Sectorial Gluing -/

namespace Asymptotics

section DirectionalRaysAndSums

/-- The closed half-line ray $\{t u : t \ge 0\} \subset \mathbb{C}$ in direction $u \in \mathbb{C}$.
-/
def directionalRay (u : ℂ) : Set ℂ :=
  {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = (t : ℂ) * u}

/-- Definitional unfolding of `directionalRay`. -/
lemma directionalRay_def :
    directionalRay = fun u : ℂ ↦ {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = (t : ℂ) * u} := rfl

/-- Membership characterization for `directionalRay u`. -/
@[simp, grind =]
lemma mem_directionalRay_iff {u w : ℂ} :
    w ∈ directionalRay u ↔ ∃ t : ℝ, 0 ≤ t ∧ w = (t : ℂ) * u := Iff.rfl

/-- The origin belongs to every directional ray. -/
lemma zero_mem_directionalRay (u : ℂ) : (0 : ℂ) ∈ directionalRay u := ⟨0, le_rfl, by simp⟩

/-- The ray in direction $-1$ is the closed negative real axis $\mathbb{R}_{\le 0}$. -/
lemma directionalRay_neg_one : directionalRay (-1 : ℂ) = {w : ℂ | w.re ≤ 0 ∧ w.im = 0} := by
  ext w
  simp only [mem_directionalRay_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩; simp [ht]
  · rintro ⟨hre, him⟩; refine ⟨-w.re, neg_nonneg.mpr hre, Complex.ext ?_ ?_⟩ <;> simp [him]

/-- The closed half-line ray at angle $\theta \in \mathbb{R}$, namely
`directionalRay (Complex.exp (θ * Complex.I))`. -/
noncomputable def directionalRayAngle (θ : ℝ) : Set ℂ :=
  directionalRay (Complex.exp ((θ : ℂ) * Complex.I))

/-- Definitional unfolding of `directionalRayAngle`. -/
lemma directionalRayAngle_def :
    directionalRayAngle = fun θ : ℝ ↦ directionalRay (Complex.exp ((θ : ℂ) * Complex.I)) := rfl

/-- Membership characterization for `directionalRayAngle θ`. -/
@[simp, grind =]
lemma mem_directionalRayAngle_iff {θ : ℝ} {w : ℂ} :
    w ∈ directionalRayAngle θ ↔
      ∃ t : ℝ, 0 ≤ t ∧ w = (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := Iff.rfl

/-- The origin belongs to `directionalRayAngle θ` for every $\theta \in \mathbb{R}$. -/
lemma zero_mem_directionalRayAngle (θ : ℝ) : (0 : ℂ) ∈ directionalRayAngle θ :=
  zero_mem_directionalRay _

/-- At angle $\pi$, `directionalRayAngle π` equals the negative real axis `directionalRay (-1)`. -/
lemma directionalRayAngle_pi : directionalRayAngle Real.pi = directionalRay (-1 : ℂ) := by
  rw [directionalRayAngle_def]; dsimp only; rw [Complex.exp_pi_mul_I]

/-- The *directional Borel–Laplace sum* along angle $\theta$ evaluated at $z \in \mathbb{C}$:
$$(\mathcal{L}_\theta B)(z) = \frac{e^{i\theta}}{z} \int_0^\infty e^{-t e^{i\theta} / z}
B(t e^{i\theta})\,dt.$$ -/
noncomputable def directionalBorelSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : ℂ → E) (θ : ℝ) (z : ℂ) : E :=
  (Complex.exp ((θ : ℂ) * Complex.I) / z) •
    ∫ t in Ioi (0 : ℝ),
      Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
        B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- Definitional unfolding of `directionalBorelSum`. -/
lemma directionalBorelSum_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    directionalBorelSum (E := E) = fun (B : ℂ → E) (θ : ℝ) (z : ℂ) ↦
      (Complex.exp ((θ : ℂ) * Complex.I) / z) •
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
            B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := rfl

/-- Evaluation formula for `directionalBorelSum B θ z`. -/
@[simp, grind =]
lemma directionalBorelSum_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : ℂ → E) (θ : ℝ) (z : ℂ) :
    directionalBorelSum B θ z =
      (Complex.exp ((θ : ℂ) * Complex.I) / z) •
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
            B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := rfl

/-- At $\theta = 0$, `directionalBorelSum` reduces to the positive-real-axis Laplace integral. -/
lemma directionalBorelSum_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : ℂ → E) (z : ℂ) :
    directionalBorelSum B 0 z =
      z⁻¹ • ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) / z) • B (t : ℂ) := by
  simp [directionalBorelSum_apply, neg_div]

/-- Bochner integrability on $(0, \infty)$ of the directional Borel–Laplace integrand whenever
$t \mapsto B(t e^{i\theta})$ is strongly measurable on $(0, \infty)$ and satisfies
$\|B(t e^{i\theta})\| \le M e^{\sigma t}$ ($t \ge 0$), at every $z \ne 0$ with
$\sigma < \mathrm{Re}(e^{i\theta} / z)$. -/
theorem integrableOn_directionalBorelSum_integrand {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {B : ℂ → E} {θ M σ : ℝ} {z : ℂ}
    (hB_meas :
      AEStronglyMeasurable (fun t : ℝ ↦ B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (volume.restrict (Ioi 0)))
    (hB_exp : ∀ t : ℝ, 0 ≤ t →
      ‖B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * Real.exp (σ * t))
    (hz_re : σ < (Complex.exp ((θ : ℂ) * Complex.I) / z).re) :
    IntegrableOn
      (fun t : ℝ ↦
        Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
          B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Ioi 0) volume := by
  let a : ℝ := (Complex.exp ((θ : ℂ) * Complex.I) / z).re - σ
  have ha : 0 < a := sub_pos.mpr hz_re
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (hB_exp 0 le_rfl)
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul M).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z))).aestronglyMeasurable.smul
      hB_meas
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hre : (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)).re =
        -(Complex.exp ((θ : ℂ) * Complex.I) / z).re * t := by
      rw [show -((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z) =
        -(Complex.exp ((θ : ℂ) * Complex.I) / z) * (t : ℂ) by ring,
        Complex.re_mul_ofReal, Complex.neg_re]
    rw [norm_smul, Complex.norm_exp, hre]
    calc Real.exp (-(Complex.exp ((θ : ℂ) * Complex.I) / z).re * t) *
            ‖B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
        ≤ Real.exp (-(Complex.exp ((θ : ℂ) * Complex.I) / z).re * t) * (M * Real.exp (σ * t)) :=
          mul_le_mul_of_nonneg_left (hB_exp t ht.le) (Real.exp_pos _).le
      _ = M * Real.exp (-a * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp [a]; ring

private lemma aestronglyMeasurable_ray_of_differentiableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {B : ℂ → E} {U : Set ℂ} {θ : ℝ}
    (hray : directionalRayAngle θ ⊆ U) (hB : DifferentiableOn ℂ B U) :
    AEStronglyMeasurable (fun t : ℝ ↦ B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (volume.restrict (Ioi 0)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Ioi 0) :=
    hB.continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ ↦
        (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).continuousOn
      fun t (ht : 0 < t) ↦ hray ⟨t, ht.le, rfl⟩
  exact hcont.aestronglyMeasurable measurableSet_Ioi

private lemma exponential_shift_integrableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • f t) (Ioi 0) volume := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hf_bound 0 le_rfl)
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).const_mul M).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ))).aestronglyMeasurable.smul hf_meas
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_smul, Complex.norm_exp, show -s * (t : ℂ) = (-s) * (t : ℂ) by ring,
      Complex.re_mul_ofReal, Complex.neg_re, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hf_bound t ht.le) (Real.exp_pos _).le

/-- **Holomorphy of the directional Borel–Laplace sum**: if $B : \mathbb{C} \to E$ into a complex
normed space is strongly measurable along the ray $t \mapsto t e^{i\theta}$ ($t > 0$) and
satisfies $\|B(t e^{i\theta})\| \le M e^{\sigma t}$ for $t \ge 0$, then `directionalBorelSum B θ`
is complex differentiable on the half-plane $\{z \ne 0 : \sigma < \mathrm{Re}(e^{i\theta} / z)\}$.
-/
theorem differentiableOn_directionalBorelSum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {B : ℂ → E} {θ M σ : ℝ}
    (hB_meas :
      AEStronglyMeasurable (fun t : ℝ ↦ B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (volume.restrict (Ioi 0)))
    (hB_exp : ∀ t : ℝ, 0 ≤ t →
      ‖B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * Real.exp (σ * t)) :
    DifferentiableOn ℂ (directionalBorelSum B θ)
      {z : ℂ | z ≠ 0 ∧ σ < (Complex.exp ((θ : ℂ) * Complex.I) / z).re} := by
  let f : ℝ → E := fun t ↦
    Complex.exp (-(σ : ℂ) * (t : ℂ)) • B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(σ : ℂ) * (t : ℂ))).aestronglyMeasurable.smul hB_meas
  have hf_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M := fun t ht ↦ by
    dsimp [f]
    rw [norm_smul, Complex.norm_exp, show -(σ : ℂ) * (t : ℂ) = ((-(σ * t) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
    calc Real.exp (-(σ * t)) * ‖B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
        ≤ Real.exp (-(σ * t)) * (M * Real.exp (σ * t)) :=
          mul_le_mul_of_nonneg_left (hB_exp t ht) (Real.exp_pos _).le
      _ = M := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  let L : ℂ → E := fun s ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) • f t
  have hL_diff : ∀ s₀ : ℂ, 0 < s₀.re → DifferentiableAt ℂ L s₀ := by
    intro s₀ hs₀
    let δ : ℝ := s₀.re / 2
    have hδ : 0 < δ := half_pos hs₀
    let F : ℂ → ℝ → E := fun s t ↦ Complex.exp (-s * (t : ℂ)) • f t
    let F' : ℂ → ℝ → E := fun s t ↦ (-(t : ℂ) * Complex.exp (-s * (t : ℂ))) • f t
    have hbound_int : IntegrableOn (fun t : ℝ ↦ M * t * Real.exp (-(δ * t))) (Ioi 0) volume :=
      IntegrableOn.congr_fun
        ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := δ)
          zero_lt_two hδ).const_mul M)
        (fun t _ ↦ by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_assoc])
        measurableSet_Ioi
    have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)) :=
      Eventually.of_forall fun s ↦
        (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-s * (t : ℂ))).aestronglyMeasurable.smul hf_meas
    have hF_int : Integrable (F s₀) (volume.restrict (Ioi 0)) :=
      exponential_shift_integrableOn hf_meas hf_bound hs₀
    have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi 0)) :=
      (by fun_prop : Continuous fun t : ℝ ↦
        -(t : ℂ) * Complex.exp (-s₀ * (t : ℂ))).aestronglyMeasurable.smul hf_meas
    have h_bound : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball s₀ δ,
        ‖F' s t‖ ≤ M * t * Real.exp (-(δ * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) s hs
      have hsub : |s.re - s₀.re| < δ := by
        simpa using (Complex.abs_re_le_norm (s - s₀)).trans_lt (mem_ball_iff_norm.mp hs)
      have hsre : δ < s.re := by
        have h1 : s₀.re - δ < s.re := by linarith [(abs_lt.mp hsub).1]
        have hδ_eq : s₀.re - δ = δ := by change s₀.re - s₀.re / 2 = s₀.re / 2; ring
        linarith
      dsimp [F']
      rw [norm_smul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
        Complex.norm_exp, show -s * (t : ℂ) = (-s) * (t : ℂ) by ring, Complex.re_mul_ofReal,
        Complex.neg_re]
      calc t * Real.exp (-s.re * t) * ‖f t‖
          ≤ t * Real.exp (-(δ * t)) * M := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ht.le)
              (hf_bound t ht.le) (norm_nonneg _) (by positivity)
            nlinarith [ht.le, hsre]
        _ = M * t * Real.exp (-(δ * t)) := by ring
    have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball s₀ δ,
        HasDerivAt (F · t) (F' s t) s := by
      filter_upwards with t s _
      convert ((hasDerivAt_id' s).neg.mul_const (t : ℂ)).cexp.smul_const (f t) using 1
      simp [F', mul_comm]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s₀ hδ)
      hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt
  intro z hz
  let φ : ℂ → ℂ := fun w ↦ Complex.exp ((θ : ℂ) * Complex.I) / w - (σ : ℂ)
  have hφ_diff : DifferentiableAt ℂ φ z :=
    ((differentiableAt_const _).div differentiableAt_id hz.1).sub_const _
  have hLφ : DifferentiableAt ℂ (fun w ↦ L (φ w)) z :=
    (hL_diff (φ z) (by simpa [φ] using sub_pos.mpr hz.2)).comp z hφ_diff
  have hpref : DifferentiableAt ℂ (fun w ↦ Complex.exp ((θ : ℂ) * Complex.I) / w) z :=
    (differentiableAt_const _).div differentiableAt_id hz.1
  have heq : directionalBorelSum B θ =
      fun w ↦ (Complex.exp ((θ : ℂ) * Complex.I) / w) • L (φ w) := by
    ext w; rw [directionalBorelSum_apply]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [L, φ, f]; rw [smul_smul, ← Complex.exp_add]; congr 2; ring
  rw [heq]
  exact (hpref.smul hLφ).differentiableWithinAt

private lemma polar_rect_cauchy_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {g : ℂ → E} {U : Set ℂ} {θ₁ θ₂ R : ℝ} (hθ : θ₁ ≤ θ₂) (hR : 0 ≤ R)
    (hU_open : IsOpen U)
    (hsector : ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Icc θ₁ θ₂, (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U)
    (hg_diff : DifferentiableOn ℂ g U) :
    (∫ t in (0 : ℝ)..R,
        Complex.exp ((θ₂ : ℂ) * Complex.I) • g ((t : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) -
      (∫ t in (0 : ℝ)..R,
        Complex.exp ((θ₁ : ℂ) * Complex.I) • g ((t : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))) =
    ∫ θ in θ₁..θ₂, ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
      g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hg'_cont : ContinuousOn (deriv g) U := ((hg_diff.analyticOnNhd hU_open).deriv).continuousOn
  have hg_deriv : ∀ w ∈ U, HasDerivAt g (deriv g w) w := fun w hw ↦
    (hg_diff.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
  let H : ℝ → ℝ → E := fun t θ ↦
    Complex.exp ((θ : ℂ) * Complex.I) • g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  let K : ℝ → ℝ → E := fun t θ ↦
    ((t : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
      g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  let D : ℝ → ℝ → E := fun t θ ↦
    ((t : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) *
        Complex.exp ((θ : ℂ) * Complex.I)) •
        deriv g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
      (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
        g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hH_deriv : ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Icc θ₁ θ₂, HasDerivAt (H t) (D t θ) θ := by
    intro t ht θ hθmem
    have hexp_d : HasDerivAt (fun α : ℝ ↦ Complex.exp ((α : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
      simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp
    have hg_d : HasDerivAt (fun α : ℝ ↦ g ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)))
        (((t : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) •
          deriv g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) θ :=
      (hg_deriv _ (hsector t ht θ hθmem)).scomp_of_eq θ (hexp_d.const_mul (t : ℂ)) rfl
    have hder : Complex.exp ((θ : ℂ) * Complex.I) •
          (((t : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) •
            deriv g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
          g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = D t θ := by
      dsimp only [D]
      rw [smul_smul, show Complex.exp ((θ : ℂ) * Complex.I) *
        ((t : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) =
        (t : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) *
          Complex.exp ((θ : ℂ) * Complex.I) by ring]
    exact hder ▸ hexp_d.smul hg_d
  have hK_deriv : ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Icc θ₁ θ₂, HasDerivAt (fun s ↦ K s θ) (D t θ) t := by
    intro t ht θ hθmem
    have hpre_d : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).mul_const
        (Complex.exp ((θ : ℂ) * Complex.I))
    have harg_d : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
        (Complex.exp ((θ : ℂ) * Complex.I))
    have hg_d : HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (Complex.exp ((θ : ℂ) * Complex.I) •
          deriv g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) t :=
      (hg_deriv _ (hsector t ht θ hθmem)).scomp_of_eq t harg_d rfl
    have hder : ((t : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
          (Complex.exp ((θ : ℂ) * Complex.I) •
            deriv g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
          g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = D t θ := by
      dsimp only [D]; rw [smul_smul]
    exact hder ▸ hpre_d.smul hg_d
  have hD_cont_rect : ContinuousOn D.uncurry (Icc 0 R ×ˢ Icc θ₁ θ₂) := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
      fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Icc 0 R ×ˢ Icc θ₁ θ₂) U := fun p hp ↦ hsector p.1 hp.1.1 p.2 hp.2
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.I * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Icc 0 R ×ˢ Icc θ₁ θ₂) := (by fun_prop : Continuous _).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
        (p.1 : ℂ) * Complex.I * Complex.exp ((p.2 : ℂ) * Complex.I) *
          Complex.exp ((p.2 : ℂ) * Complex.I)) (Icc 0 R ×ˢ Icc θ₁ θ₂) :=
      (by fun_prop : Continuous _).continuousOn
    exact (h2.smul (hg'_cont.comp hmap.continuousOn hmaps)).add
      (h1.smul (hg_diff.continuousOn.comp hmap.continuousOn hmaps))
  have hD_int : IntegrableOn D.uncurry (uIoc 0 R ×ˢ uIoc θ₁ θ₂) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      hD_cont_rect).mono_set ?_
    rw [uIoc_of_le hR, uIoc_of_le hθ]; exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hfubini := intervalIntegral_intervalIntegral_swap hD_int
  have hLHS : (∫ t in (0 : ℝ)..R, ∫ θ in θ₁..θ₂, D t θ) =
      (∫ t in (0 : ℝ)..R, H t θ₂) - (∫ t in (0 : ℝ)..R, H t θ₁) := by
    have hsub : ∀ t ∈ uIcc 0 R, ∫ θ in θ₁..θ₂, D t θ = H t θ₂ - H t θ₁ := fun t ht ↦ by
      rw [uIcc_of_le hR] at ht
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ hθu ↦ hH_deriv t ht.1 θ (uIcc_of_le hθ ▸ hθu)) (ContinuousOn.intervalIntegrable ?_)
      rw [uIcc_of_le hθ]
      exact hD_cont_rect.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ hθm ↦ ⟨ht, hθm⟩
    have hHcont : ∀ θ ∈ Icc θ₁ θ₂, IntervalIntegrable (fun t ↦ H t θ) volume 0 R :=
      fun θ hθm ↦ ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hR]
        exact (by fun_prop : Continuous fun _ : ℝ ↦
          Complex.exp ((θ : ℂ) * Complex.I)).continuousOn.smul
          (hg_diff.continuousOn.comp
            (by fun_prop : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
              (Icc 0 R)) fun t ht ↦ hsector t ht.1 θ hθm))
    rw [intervalIntegral.integral_congr hsub, intervalIntegral.integral_sub
      (hHcont θ₂ (right_mem_Icc.mpr hθ)) (hHcont θ₁ (left_mem_Icc.mpr hθ))]
  have hRHS : (∫ θ in θ₁..θ₂, ∫ t in (0 : ℝ)..R, D t θ) = ∫ θ in θ₁..θ₂, K R θ := by
    refine intervalIntegral.integral_congr fun θ hθu ↦ ?_
    rw [uIcc_of_le hθ] at hθu
    have hint : IntervalIntegrable (fun t ↦ D t θ) volume 0 R :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hR]
        exact hD_cont_rect.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, hθu⟩)
    simpa [K] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hK_deriv t (uIcc_of_le hR ▸ ht).1 θ hθu) hint
  rw [← hLHS, ← hRHS, hfubini]

private lemma tendsto_polar_arc_integral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : ℂ → E} {θ₁ θ₂ M σ : ℝ} {z : ℂ} (hθ : θ₁ ≤ θ₂)
    (hB_exp : ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Icc θ₁ θ₂,
      ‖B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * Real.exp (σ * t))
    (hz₀ : z ≠ 0) (hz_re : ∀ θ ∈ Icc θ₁ θ₂, σ < (Complex.exp ((θ : ℂ) * Complex.I) / z).re) :
    Tendsto (fun R : ℝ ↦ ∫ θ in θ₁..θ₂,
      ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
        (z⁻¹ • (Complex.exp (-((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / z) •
          B ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))) atTop (𝓝 0) := by
  obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨θ₁, left_mem_Icc.mpr hθ⟩
    (by fun_prop (disch := intro _; exact hz₀) :
      Continuous fun θ : ℝ ↦ (Complex.exp ((θ : ℂ) * Complex.I) / z).re - σ).continuousOn
  let δ : ℝ := (Complex.exp ((θ₀ : ℂ) * Complex.I) / z).re - σ
  have hδ : 0 < δ := sub_pos.mpr (hz_re θ₀ hθ₀)
  have hM0 : 0 ≤ M := by
    simpa using (norm_nonneg _).trans (hB_exp 0 le_rfl θ₁ (left_mem_Icc.mpr hθ))
  have hK_bound : ∀ᶠ R : ℝ in atTop,
      ‖∫ θ in θ₁..θ₂,
        ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
          (z⁻¹ • (Complex.exp (-((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / z) •
            B ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))‖ ≤
      (‖z‖⁻¹ * M * |θ₂ - θ₁|) * (R * Real.exp (-δ * R)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R (hR : 0 ≤ R)
    have hpt : ∀ θ ∈ uIoc θ₁ θ₂,
        ‖((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
          (z⁻¹ • (Complex.exp (-((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / z) •
            B ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))‖ ≤
        ‖z‖⁻¹ * M * (R * Real.exp (-δ * R)) := by
      intro θ hθu
      have hθm : θ ∈ Icc θ₁ θ₂ := Ioc_subset_Icc_self (uIoc_of_le hθ ▸ hθu)
      have hre : (-((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / z).re =
          -(Complex.exp ((θ : ℂ) * Complex.I) / z).re * R := by
        rw [show -((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / z =
          -(Complex.exp ((θ : ℂ) * Complex.I) / z) * (R : ℂ) by ring,
          Complex.re_mul_ofReal, Complex.neg_re]
      have hδθ : δ ≤ (Complex.exp ((θ : ℂ) * Complex.I) / z).re - σ := hmin hθm
      rw [norm_smul, norm_smul, norm_smul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hR, Complex.norm_I, mul_one,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, Complex.norm_exp, hre]
      calc R * (‖z‖⁻¹ * (Real.exp (-(Complex.exp ((θ : ℂ) * Complex.I) / z).re * R) *
              ‖B ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖))
          ≤ R * (‖z‖⁻¹ * (Real.exp (-(Complex.exp ((θ : ℂ) * Complex.I) / z).re * R) *
              (M * Real.exp (σ * R)))) := by gcongr; exact hB_exp R hR θ hθm
        _ = ‖z‖⁻¹ * M * (R * Real.exp (-((Complex.exp ((θ : ℂ) * Complex.I) / z).re - σ) * R))
              := by
            rw [mul_left_comm (Real.exp _), ← Real.exp_add,
              show -(Complex.exp ((θ : ℂ) * Complex.I) / z).re * R + σ * R =
                -((Complex.exp ((θ : ℂ) * Complex.I) / z).re - σ) * R by ring]
            ring
        _ ≤ ‖z‖⁻¹ * M * (R * Real.exp (-δ * R)) := by gcongr
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq (by ring)
  have hpow_lim : Tendsto (fun R : ℝ ↦ R * Real.exp (-δ * R)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa [mul_comm, mul_assoc] using ((h1.comp (tendsto_id.const_mul_atTop hδ)).const_mul
      δ⁻¹).congr fun R ↦ by simp [field]
  exact squeeze_zero_norm' hK_bound (by simpa using hpow_lim.const_mul (‖z‖⁻¹ * M * |θ₂ - θ₁|))

/-- **General sectorial gluing theorem**: if $B : \mathbb{C} \to E$ is holomorphic on an open
neighborhood $U$ of the closed sector
$\{t e^{i\theta} : t \ge 0,\; \theta \in [\theta_1, \theta_2]\}$ ($\theta_1 \le \theta_2$) and
satisfies $\|B(t e^{i\theta})\| \le M e^{\sigma t}$ for $t \ge 0$ and
$\theta \in [\theta_1, \theta_2]$, then the directional Borel sums along $\theta_1$ and $\theta_2$
coincide at every $z \ne 0$ such that $\sigma < \mathrm{Re}(e^{i\theta} / z)$ for all
$\theta \in [\theta_1, \theta_2]$. -/
theorem directionalBorelSum_eq_of_analytic_sector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {B : ℂ → E} {U : Set ℂ} {θ₁ θ₂ M σ : ℝ} {z : ℂ}
    (hθ : θ₁ ≤ θ₂) (hU_open : IsOpen U)
    (hsector : ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Icc θ₁ θ₂, (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U)
    (hB_diff : DifferentiableOn ℂ B U)
    (hB_exp : ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Icc θ₁ θ₂,
      ‖B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * Real.exp (σ * t))
    (hz₀ : z ≠ 0) (hz_re : ∀ θ ∈ Icc θ₁ θ₂, σ < (Complex.exp ((θ : ℂ) * Complex.I) / z).re) :
    directionalBorelSum B θ₁ z = directionalBorelSum B θ₂ z := by
  let g : ℂ → E := fun w ↦ z⁻¹ • (Complex.exp (-w / z) • B w)
  have hg_diff : DifferentiableOn ℂ g U :=
    ((differentiableOn_id.neg.div_const z).cexp.smul hB_diff).const_smul z⁻¹
  let H : ℝ → ℝ → E := fun t θ ↦
    Complex.exp ((θ : ℂ) * Complex.I) • g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hrect_eq : ∀ R : ℝ, 0 ≤ R →
      (∫ t in (0 : ℝ)..R, H t θ₂) - (∫ t in (0 : ℝ)..R, H t θ₁) =
        ∫ θ in θ₁..θ₂, ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
          g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := fun R hR ↦
    polar_rect_cauchy_integral_eq hθ hR hU_open hsector hg_diff
  have hH_int : ∀ θ ∈ Icc θ₁ θ₂, IntegrableOn (fun t : ℝ ↦ H t θ) (Ioi 0) volume := by
    intro θ hθm
    have heq : (fun t : ℝ ↦ H t θ) = fun t : ℝ ↦ (Complex.exp ((θ : ℂ) * Complex.I) / z) •
        (Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
          B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      ext t; simp only [H, g, smul_smul, div_eq_mul_inv, neg_mul]; congr 1; ring
    rw [heq]
    exact (integrableOn_directionalBorelSum_integrand
      (aestronglyMeasurable_ray_of_differentiableOn (fun _ ⟨t, ht, hw⟩ ↦ hw ▸ hsector t ht θ hθm)
        hB_diff)
      (fun t ht ↦ hB_exp t ht θ hθm) (hz_re θ hθm)).smul _
  have hLHS_lim :
      Tendsto (fun R : ℝ ↦ (∫ t in (0 : ℝ)..R, H t θ₂) - (∫ t in (0 : ℝ)..R, H t θ₁))
        atTop (𝓝 ((∫ t in Ioi (0 : ℝ), H t θ₂) - (∫ t in Ioi (0 : ℝ), H t θ₁))) :=
    (intervalIntegral_tendsto_integral_Ioi 0 (hH_int θ₂ (right_mem_Icc.mpr hθ)) tendsto_id).sub
      (intervalIntegral_tendsto_integral_Ioi 0 (hH_int θ₁ (left_mem_Icc.mpr hθ)) tendsto_id)
  have hK_lim : Tendsto (fun R : ℝ ↦ ∫ θ in θ₁..θ₂,
      ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
        g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) atTop (𝓝 0) :=
    tendsto_polar_arc_integral_zero hθ hB_exp hz₀ hz_re
  have hsum_eq : ∀ θ, directionalBorelSum B θ z = ∫ t in Ioi (0 : ℝ), H t θ := fun θ ↦ by
    rw [directionalBorelSum_apply, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [H, g, smul_smul, div_eq_mul_inv, neg_mul]; congr 1; ring
  rw [hsum_eq θ₁, hsum_eq θ₂, eq_comm, ← sub_eq_zero]
  exact tendsto_nhds_unique (hLHS_lim.congr' (eventually_ge_atTop (0 : ℝ) |>.mono hrect_eq)) hK_lim

private lemma exp_mul_I_sub_convex_re {z : ℂ} {σ α β θ : ℝ} (hσ : 0 ≤ σ) (hαβ : α < β)
    (hβθ : β < θ) (hwidth : θ - α ≤ Real.pi)
    (hα : σ < (Complex.exp ((α : ℂ) * Complex.I) / z).re)
    (hθ : σ < (Complex.exp ((θ : ℂ) * Complex.I) / z).re) :
    σ < (Complex.exp ((β : ℂ) * Complex.I) / z).re := by
  have hlt_pi : θ - α < Real.pi := by
    refine lt_of_le_of_ne hwidth fun heq ↦ ?_
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = -Complex.exp ((α : ℂ) * Complex.I) := by
      rw [show (θ : ℂ) = α + Real.pi by exact_mod_cast (by linarith : θ = α + Real.pi),
        add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    have hneg : (Complex.exp ((θ : ℂ) * Complex.I) / z).re =
        -(Complex.exp ((α : ℂ) * Complex.I) / z).re := by rw [hexp, neg_div, Complex.neg_re]
    linarith
  have hsin_pos : 0 < Real.sin (θ - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt_pi
  have hsin1_pos : 0 < Real.sin (θ - β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin2_pos : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hadd_sin : Real.sin (θ - α) =
      Real.sin (θ - β) * Real.cos (β - α) + Real.cos (θ - β) * Real.sin (β - α) := by
    rw [← Real.sin_add]; congr 1; ring
  have hexp_comb :
      (Real.sin (θ - α) : ℂ) * Complex.exp ((β : ℂ) * Complex.I) =
        (Real.sin (θ - β) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) +
          (Real.sin (β - α) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    have hmul : (Real.sin (θ - α) : ℂ) =
        (Real.sin (θ - β) : ℂ) * Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) +
          (Real.sin (β - α) : ℂ) * Complex.exp (((θ - β : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
        rw [hadd_sin, show α - β = -(β - α) by ring, Real.cos_neg]; ring
      · simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, zero_mul, add_zero]
        rw [show α - β = -(β - α) by ring, Real.sin_neg]; ring
    have h := congrArg (· * Complex.exp ((β : ℂ) * Complex.I)) hmul
    simp only [add_mul] at h
    convert h using 1; congr 1
    · rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    · rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hre_id : Real.sin (θ - α) * (Complex.exp ((β : ℂ) * Complex.I) / z).re =
      Real.sin (θ - β) * (Complex.exp ((α : ℂ) * Complex.I) / z).re +
        Real.sin (β - α) * (Complex.exp ((θ : ℂ) * Complex.I) / z).re := by
    have hdiv := congrArg (fun w : ℂ ↦ (w / z).re) hexp_comb
    rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hdiv
    exact hdiv
  have hsin_sum : Real.sin (θ - α) ≤ Real.sin (θ - β) + Real.sin (β - α) := by
    calc Real.sin (θ - α)
        = Real.sin (θ - β) * Real.cos (β - α) + Real.sin (β - α) * Real.cos (θ - β) := by
          linarith
      _ ≤ Real.sin (θ - β) * 1 + Real.sin (β - α) * 1 := by
          gcongr <;> exact Real.cos_le_one _
      _ = Real.sin (θ - β) + Real.sin (β - α) := by ring
  have hgt : Real.sin (θ - α) * σ < Real.sin (θ - α) * (Complex.exp ((β : ℂ) * Complex.I) / z).re
      := calc Real.sin (θ - α) * σ
      ≤ (Real.sin (θ - β) + Real.sin (β - α)) * σ := mul_le_mul_of_nonneg_right hsin_sum hσ
    _ = Real.sin (θ - β) * σ + Real.sin (β - α) * σ := by ring
    _ < Real.sin (θ - β) * (Complex.exp ((α : ℂ) * Complex.I) / z).re +
          Real.sin (β - α) * (Complex.exp ((θ : ℂ) * Complex.I) / z).re :=
        add_lt_add (mul_lt_mul_of_pos_left hα hsin1_pos) (mul_lt_mul_of_pos_left hθ hsin2_pos)
    _ = Real.sin (θ - α) * (Complex.exp ((β : ℂ) * Complex.I) / z).re := hre_id.symm
  exact lt_of_mul_lt_mul_left hgt hsin_pos.le

/-- **Glued holomorphic Borel sum on a sector**: under the hypotheses of
`directionalBorelSum_eq_of_analytic_sector` with $\sigma \ge 0$ and angular opening
$\theta_2 - \theta_1 \le \pi$, the overlapping directional Borel sums glue into a single
holomorphic function on the union sector
$\{z \ne 0 : \exists \theta \in [\theta_1, \theta_2],\; \sigma < \mathrm{Re}(e^{i\theta} / z)\}$.
-/
theorem exists_differentiableOn_sector_directionalBorelSum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {B : ℂ → E} {U : Set ℂ} {θ₁ θ₂ M σ : ℝ}
    (hwidth : θ₂ - θ₁ ≤ Real.pi) (hσ : 0 ≤ σ) (hU_open : IsOpen U)
    (hsector : ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Icc θ₁ θ₂, (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U)
    (hB_diff : DifferentiableOn ℂ B U)
    (hB_exp : ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Icc θ₁ θ₂,
      ‖B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * Real.exp (σ * t)) :
    ∃ F : ℂ → E,
      DifferentiableOn ℂ F
        {z : ℂ | z ≠ 0 ∧ ∃ θ ∈ Icc θ₁ θ₂, σ < (Complex.exp ((θ : ℂ) * Complex.I) / z).re} ∧
      ∀ θ ∈ Icc θ₁ θ₂, ∀ z : ℂ, z ≠ 0 → σ < (Complex.exp ((θ : ℂ) * Complex.I) / z).re →
        F z = directionalBorelSum B θ z := by
  classical
  let F : ℂ → E := fun z ↦
    if h : ∃ θ ∈ Icc θ₁ θ₂, σ < (Complex.exp ((θ : ℂ) * Complex.I) / z).re
    then directionalBorelSum B h.choose z else 0
  have hagree : ∀ θ ∈ Icc θ₁ θ₂, ∀ z : ℂ, z ≠ 0 → σ < (Complex.exp ((θ : ℂ) * Complex.I) / z).re →
      F z = directionalBorelSum B θ z := by
    intro θ hθm z hz0 hz_re
    have hex : ∃ α ∈ Icc θ₁ θ₂, σ < (Complex.exp ((α : ℂ) * Complex.I) / z).re := ⟨θ, hθm, hz_re⟩
    rw [show F z = directionalBorelSum B hex.choose z from by
      dsimp only [F]; split_ifs; rfl]
    let α := hex.choose
    have hαm : α ∈ Icc θ₁ θ₂ := hex.choose_spec.1
    have hα_re : σ < (Complex.exp ((α : ℂ) * Complex.I) / z).re := hex.choose_spec.2
    rcases lt_trichotomy α θ with hlt | rfl | hgt
    · refine directionalBorelSum_eq_of_analytic_sector hlt.le hU_open
        (fun t ht β hβ ↦ hsector t ht β ⟨hαm.1.trans hβ.1, hβ.2.trans hθm.2⟩) hB_diff
        (fun t ht β hβ ↦ hB_exp t ht β ⟨hαm.1.trans hβ.1, hβ.2.trans hθm.2⟩) hz0 fun β hβ ↦ ?_
      rcases eq_or_lt_of_le hβ.1 with rfl | hαβ
      · exact hα_re
      · rcases eq_or_lt_of_le hβ.2 with rfl | hβθ
        · exact hz_re
        · exact exp_mul_I_sub_convex_re hσ hαβ hβθ (by linarith [hαm.1, hθm.2]) hα_re hz_re
    · rfl
    · refine (directionalBorelSum_eq_of_analytic_sector hgt.le hU_open
        (fun t ht β hβ ↦ hsector t ht β ⟨hθm.1.trans hβ.1, hβ.2.trans hαm.2⟩) hB_diff
        (fun t ht β hβ ↦ hB_exp t ht β ⟨hθm.1.trans hβ.1, hβ.2.trans hαm.2⟩) hz0
        fun β hβ ↦ ?_).symm
      rcases eq_or_lt_of_le hβ.1 with rfl | hθβ
      · exact hz_re
      · rcases eq_or_lt_of_le hβ.2 with rfl | hβα
        · exact hα_re
        · exact exp_mul_I_sub_convex_re hσ hθβ hβα (by linarith [hθm.1, hαm.2]) hz_re hα_re
  refine ⟨F, fun z ⟨hz0, θ₀, hθ₀m, hz₀_re⟩ ↦ ?_, hagree⟩
  let V : Set ℂ := {w : ℂ | w ≠ 0 ∧ σ < (Complex.exp ((θ₀ : ℂ) * Complex.I) / w).re}
  have hre_cont : ContinuousAt (fun w : ℂ ↦ (Complex.exp ((θ₀ : ℂ) * Complex.I) / w).re) z :=
    Complex.continuous_re.continuousAt.comp ((continuousAt_const.div continuousAt_id hz0))
  have hV_mem : V ∈ 𝓝 z := Filter.inter_mem (isOpen_ne.mem_nhds hz0)
    (hre_cont.preimage_mem_nhds (Ioi_mem_nhds hz₀_re))
  have hdiff_V : DifferentiableOn ℂ (directionalBorelSum B θ₀) V :=
    differentiableOn_directionalBorelSum
      (aestronglyMeasurable_ray_of_differentiableOn
        (fun _ ⟨t, ht, hw⟩ ↦ hw ▸ hsector t ht θ₀ hθ₀m) hB_diff)
      (fun t ht ↦ hB_exp t ht θ₀ hθ₀m)
  exact ((hdiff_V.congr fun w hw ↦ hagree θ₀ hθ₀m w hw.1 hw.2).differentiableAt
    hV_mem).differentiableWithinAt

end DirectionalRaysAndSums

/-! ### Directional 1-Summability and Global 1-Summability -/

section OneSummable

/-- A formal coefficient sequence $c : \mathbb{N} \to \mathbb{C}$ admits *directional Borel sum*
$f : \mathbb{C} \to \mathbb{C}$ in direction $\theta \in \mathbb{R}$ if its formal Borel
transform converges on some open disk `ball 0 r` ($r > 0$), extends holomorphically to an open
neighborhood $U$ of an infinite closed sector
$\{t e^{i\alpha} : t \ge 0,\; \alpha \in [\theta - \varepsilon, \theta + \varepsilon]\}$
($\varepsilon > 0$) with uniform sectorial exponential growth bound
$\|B(t e^{i\alpha})\| \le M e^{\sigma t}$ ($t \ge 0$,
$\alpha \in [\theta - \varepsilon, \theta + \varepsilon]$), and $f(z) = \mathcal{L}_\alpha B(z)$
on $\{z \ne 0 : \sigma < \mathrm{Re}(e^{i\alpha} / z)\}$ for every
$\alpha \in [\theta - \varepsilon, \theta + \varepsilon]$. -/
def HasDirectionalOneSum (c : ℕ → ℂ) (θ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ (r ε : ℝ) (_ : 0 < r) (_ : 0 < ε) (U : Set ℂ) (_ : IsOpen U)
    (_ : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (θ - ε) (θ + ε),
      (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ U)
    (B : ℂ → ℂ) (_ : DifferentiableOn ℂ B U) (M σ : ℝ),
    (∀ w ∈ Metric.ball (0 : ℂ) r,
      Summable (fun k : ℕ ↦ (c k / (k.factorial : ℂ)) * w ^ k) ∧
        B w = (PowerSeries.borelTransform (PowerSeries.mk c)).evalAt w) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (θ - ε) (θ + ε),
      ‖B ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ≤ M * Real.exp (σ * t)) ∧
    (∀ α ∈ Icc (θ - ε) (θ + ε), ∀ z : ℂ, z ≠ 0 →
      σ < (Complex.exp ((α : ℂ) * Complex.I) / z).re →
      IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) / z)) •
          B ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) (Ioi 0) volume ∧
      f z = directionalBorelSum B α z)

/-- Definitional unfolding of `HasDirectionalOneSum`. -/
lemma hasDirectionalOneSum_def :
    HasDirectionalOneSum = fun (c : ℕ → ℂ) (θ : ℝ) (f : ℂ → ℂ) ↦
      ∃ (r ε : ℝ) (_ : 0 < r) (_ : 0 < ε) (U : Set ℂ) (_ : IsOpen U)
        (_ : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (θ - ε) (θ + ε),
          (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ U)
        (B : ℂ → ℂ) (_ : DifferentiableOn ℂ B U) (M σ : ℝ),
        (∀ w ∈ Metric.ball (0 : ℂ) r,
          Summable (fun k : ℕ ↦ (c k / (k.factorial : ℂ)) * w ^ k) ∧
            B w = (PowerSeries.borelTransform (PowerSeries.mk c)).evalAt w) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (θ - ε) (θ + ε),
          ‖B ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ≤ M * Real.exp (σ * t)) ∧
        (∀ α ∈ Icc (θ - ε) (θ + ε), ∀ z : ℂ, z ≠ 0 →
          σ < (Complex.exp ((α : ℂ) * Complex.I) / z).re →
          IntegrableOn
            (fun t : ℝ ↦
              Complex.exp (-((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) / z)) •
                B ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) (Ioi 0) volume ∧
          f z = directionalBorelSum B α z) := rfl

/-- A formal coefficient sequence $c : \mathbb{N} \to \mathbb{C}$ is *$1$-summable in direction
$\theta$* if it admits a directional Borel sum in direction $\theta$ (equivalently, its Borel
transform continues analytically to an infinite sector bisected by $\theta$ with uniform sectorial
exponential growth of order $1$). -/
def IsOneSummableInDir (c : ℕ → ℂ) (θ : ℝ) : Prop :=
  ∃ f : ℂ → ℂ, HasDirectionalOneSum c θ f

/-- Characterization of `IsOneSummableInDir c θ` via existence of a directional Borel sum. -/
@[simp, grind =]
lemma isOneSummableInDir_iff {c : ℕ → ℂ} {θ : ℝ} :
    IsOneSummableInDir c θ ↔ ∃ f : ℂ → ℂ, HasDirectionalOneSum c θ f := Iff.rfl

/-- Sufficient continuation criterion yielding `IsOneSummableInDir c θ` from an analytic Borel
continuation on an open neighborhood of an infinite closed sector bisected by angle $\theta$ with
uniform sectorial exponential growth. -/
theorem isOneSummableInDir_of_continuation {c : ℕ → ℂ} {θ r ε M σ : ℝ} {U : Set ℂ}
    {B : ℂ → ℂ} (hr : 0 < r) (hε : 0 < ε) (hU : IsOpen U)
    (hsector : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (θ - ε) (θ + ε),
      (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ U)
    (hB_diff : DifferentiableOn ℂ B U)
    (hB_eq : ∀ w ∈ Metric.ball (0 : ℂ) r,
      Summable (fun k : ℕ ↦ (c k / (k.factorial : ℂ)) * w ^ k) ∧
        B w = (PowerSeries.borelTransform (PowerSeries.mk c)).evalAt w)
    (hB_exp : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (θ - ε) (θ + ε),
      ‖B ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ≤ M * Real.exp (σ * t)) :
    IsOneSummableInDir c θ := by
  let ε' : ℝ := min ε (Real.pi / 2)
  let σ' : ℝ := max σ 0
  have hε' : 0 < ε' := lt_min hε (half_pos Real.pi_pos)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hwidth : (θ + ε') - (θ - ε') ≤ Real.pi := by linarith [min_le_right ε (Real.pi / 2)]
  have hM0 : 0 ≤ M := by
    simpa using (norm_nonneg _).trans (hB_exp 0 le_rfl θ ⟨by linarith, by linarith⟩)
  have hsub : ∀ α ∈ Icc (θ - ε') (θ + ε'), α ∈ Icc (θ - ε) (θ + ε) := fun α hα ↦
    ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hsector' : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (θ - ε') (θ + ε'),
      (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ U := fun t ht α hα ↦
    hsector t ht α (hsub α hα)
  have hB_exp' : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (θ - ε') (θ + ε'),
      ‖B ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ≤ M * Real.exp (σ' * t) :=
    fun t ht α hα ↦
      (hB_exp t ht α (hsub α hα)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left σ 0) ht)) hM0)
  obtain ⟨F, _, hF⟩ :=
    exists_differentiableOn_sector_directionalBorelSum hwidth (le_max_right σ 0)
      hU hsector' hB_diff hB_exp'
  exact ⟨F, r, ε', hr, hε', U, hU, hsector', B, hB_diff, M, σ', hB_eq, hB_exp',
    fun α hα z hz0 hz_re ↦ ⟨integrableOn_directionalBorelSum_integrand
      (aestronglyMeasurable_ray_of_differentiableOn
        (fun _ ⟨t, ht, hw⟩ ↦ hw ▸ hsector' t ht α hα) hB_diff)
      (fun t ht ↦ hB_exp' t ht α hα) hz_re, hF α hα z hz0 hz_re⟩⟩

/-- Congruence of `IsOneSummableInDir` under angle shifts leaving $e^{i\theta}$ unchanged. -/
theorem IsOneSummableInDir.congr_exp {c : ℕ → ℂ} {θ₁ θ₂ : ℝ}
    (hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I))
    (h : IsOneSummableInDir c θ₁) : IsOneSummableInDir c θ₂ := by
  obtain ⟨_, r, ε, hr, hε, U, hU, hsector, B, hB_diff, M, σ, hB_eq, hB_exp, _⟩ := h
  have hshift : ∀ α : ℝ,
      Complex.exp ((α : ℂ) * Complex.I) =
        Complex.exp (((α + (θ₁ - θ₂) : ℝ) : ℂ) * Complex.I) := fun α ↦ by
    have hdiff : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hdiff, mul_one]
  refine isOneSummableInDir_of_continuation (M := M) (σ := σ) hr hε hU (fun t ht α hα ↦ ?_)
    hB_diff hB_eq (fun t ht α hα ↦ ?_)
  · rw [hshift α]
    exact hsector t ht (α + (θ₁ - θ₂)) ⟨by linarith [hα.1], by linarith [hα.2]⟩
  · rw [hshift α]
    exact hB_exp t ht (α + (θ₁ - θ₂)) ⟨by linarith [hα.1], by linarith [hα.2]⟩

/-- A formal coefficient sequence $c : \mathbb{N} \to \mathbb{C}$ is *$1$-summable* if its formal
Borel transform has positive radius of convergence and $c$ is sectorially $1$-summable in all unit
directions $u \in S^1$ outside a finite set of exceptional directions $F$. -/
def IsOneSummable (c : ℕ → ℂ) : Prop :=
  0 < (PowerSeries.borelTransform (PowerSeries.mk c)).radius ∧
    ∃ F : Finset (Metric.sphere (0 : ℂ) 1),
      ∀ u : Metric.sphere (0 : ℂ) 1, u ∉ F →
        ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = u ∧ IsOneSummableInDir c θ

/-- Definitional unfolding of `IsOneSummable`. -/
lemma isOneSummable_def :
    IsOneSummable = fun c : ℕ → ℂ ↦
      0 < (PowerSeries.borelTransform (PowerSeries.mk c)).radius ∧
        ∃ F : Finset (Metric.sphere (0 : ℂ) 1),
          ∀ u : Metric.sphere (0 : ℂ) 1, u ∉ F →
            ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = u ∧ IsOneSummableInDir c θ := rfl

private lemma evalAt_borelTransform_mk (c : ℕ → ℂ) (w : ℂ) :
    (PowerSeries.borelTransform (PowerSeries.mk c)).evalAt w =
      ∑' k : ℕ, (c k / (k.factorial : ℂ)) * w ^ k := by
  rw [PowerSeries.evalAt_def]
  exact tsum_congr fun k ↦ by
    rw [PowerSeries.coeff_borelTransform_eq_div, PowerSeries.coeff_mk, smul_eq_mul]

/-- Every directionally $1$-summable series is a Gevrey-$1$ formal series. -/
theorem IsOneSummableInDir.isGevreySeries {c : ℕ → ℂ} {θ : ℝ} (h : IsOneSummableInDir c θ) :
    IsGevreySeries 1 c := by
  obtain ⟨_, r, _, hr, _, _, _, _, _, _, _, _, hB_eq, _⟩ := h
  have hr2 : 0 < r / 2 := half_pos hr
  have hw : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr2]
    exact half_lt_self hr
  have htend : Tendsto (fun k : ℕ ↦ ‖(c k / (k.factorial : ℂ)) * ((r / 2 : ℝ) : ℂ) ^ k‖)
      atTop (𝓝 0) := by
    have h1 := (Nat.cofinite_eq_atTop ▸ (hB_eq _ hw).1.tendsto_cofinite_zero).norm
    rwa [norm_zero] at h1
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  let C : ℝ := 1 + ∑ j ∈ range N, ‖(c j / (j.factorial : ℂ)) * ((r / 2 : ℝ) : ℂ) ^ j‖
  have hsum_nn : 0 ≤ ∑ j ∈ range N, ‖(c j / (j.factorial : ℂ)) * ((r / 2 : ℝ) : ℂ) ^ j‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨C, by linarith, 2 / r, by positivity, fun k ↦ ?_⟩
  have hle : ‖(c k / (k.factorial : ℂ)) * ((r / 2 : ℝ) : ℂ) ^ k‖ ≤ C := by
    by_cases hk : N ≤ k
    · linarith [hN k hk]
    · linarith [Finset.single_le_sum (s := range N)
        (fun j _ ↦ norm_nonneg ((c j / (j.factorial : ℂ)) * ((r / 2 : ℝ) : ℂ) ^ j))
        (Finset.mem_range.mpr (lt_of_not_ge hk))]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr2] at hle
  rw [Real.rpow_one]
  calc ‖c k‖
      = (‖c k‖ / (k.factorial : ℝ) * (r / 2) ^ k) * (2 / r) ^ k * (k.factorial : ℝ) := by
        rw [mul_assoc (‖c k‖ / _), ← mul_pow,
          show (r / 2) * (2 / r) = 1 by field_simp [hr.ne'], one_pow, mul_one]
        field_simp [hfac]
    _ ≤ C * (2 / r) ^ k * (k.factorial : ℝ) := by gcongr

/-- Directional $1$-summability in any single direction forces a positive Borel convergence radius.
-/
theorem IsOneSummableInDir.radius_borelTransform_pos {c : ℕ → ℂ} {θ : ℝ}
    (h : IsOneSummableInDir c θ) :
    0 < (PowerSeries.borelTransform (PowerSeries.mk c)).radius := by
  obtain ⟨_, _, A, hA, hc⟩ := h.isGevreySeries
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (inv_pos.mpr hA))
    (PowerSeries.ofReal_inv_le_radius_borelTransform_of_bound hA fun k ↦ by
      simpa [Real.rpow_one] using hc k)

private lemma infinite_sphere_complex : Infinite (Metric.sphere (0 : ℂ) 1) := by
  refine Set.infinite_univ_iff.mp ?_
  have hinj :
      InjOn (fun t : ℝ ↦ (⟨Complex.exp ((t : ℂ) * Complex.I), by simp⟩ : Metric.sphere (0 : ℂ) 1))
        (Ioo 0 1) := by
    intro a ha b hb hab
    have harg := congrArg Complex.arg (congrArg Subtype.val hab)
    have haI : a ∈ Ioc (-Real.pi) (-Real.pi + (2 * Real.pi)) :=
      ⟨by linarith [Real.pi_pos, ha.1], by linarith [Real.two_le_pi, ha.2]⟩
    have hbI : b ∈ Ioc (-Real.pi) (-Real.pi + (2 * Real.pi)) :=
      ⟨by linarith [Real.pi_pos, hb.1], by linarith [Real.two_le_pi, hb.2]⟩
    rwa [Complex.arg_exp_mul_I, Complex.arg_exp_mul_I,
      toIocMod_eq_self Real.two_pi_pos |>.mpr haI,
      toIocMod_eq_self Real.two_pi_pos |>.mpr hbI] at harg
  exact ((Ioo_infinite zero_lt_one).image hinj).mono (subset_univ _)

/-- Sufficient criterion for `IsOneSummable`: directional $1$-summability outside a finite set of
unit directions automatically implies positive Borel convergence radius and hence `IsOneSummable`.
-/
theorem isOneSummable_of_finite_exceptions {c : ℕ → ℂ} (F : Finset (Metric.sphere (0 : ℂ) 1))
    (hF : ∀ u : Metric.sphere (0 : ℂ) 1, u ∉ F →
      ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = u ∧ IsOneSummableInDir c θ) :
    IsOneSummable c := by
  have : Infinite (Metric.sphere (0 : ℂ) 1) := infinite_sphere_complex
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset F
  obtain ⟨θ, _, hθ⟩ := hF u hu
  exact ⟨hθ.radius_borelTransform_pos, F, hF⟩

/-- Every $1$-summable series is $1$-summable in at least one direction. -/
theorem IsOneSummable.exists_isOneSummableInDir {c : ℕ → ℂ} (h : IsOneSummable c) :
    ∃ θ : ℝ, IsOneSummableInDir c θ := by
  have : Infinite (Metric.sphere (0 : ℂ) 1) := infinite_sphere_complex
  obtain ⟨_, F, hF⟩ := h
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset F
  obtain ⟨θ, _, hθ⟩ := hF u hu
  exact ⟨θ, hθ⟩

/-- Every $1$-summable series is a Gevrey-$1$ formal series. -/
theorem IsOneSummable.isGevreySeries {c : ℕ → ℂ} (h : IsOneSummable c) : IsGevreySeries 1 c :=
  let ⟨_, hθ⟩ := h.exists_isOneSummableInDir; hθ.isGevreySeries

/-- The zero series is $1$-summable in every direction. -/
theorem IsOneSummableInDir.zero (θ : ℝ) : IsOneSummableInDir 0 θ :=
  isOneSummableInDir_of_continuation (r := 1) (ε := 1) (U := univ) (B := 0) (M := 0) (σ := 0)
    zero_lt_one zero_lt_one isOpen_univ (fun _ _ _ _ ↦ trivial) (differentiableOn_const (0 : ℂ))
    (fun _ _ ↦ ⟨by simp, by simp⟩) (fun _ _ _ _ ↦ by simp)

/-- Pointwise addition preserves directional $1$-summability. -/
theorem IsOneSummableInDir.add {c₁ c₂ : ℕ → ℂ} {θ : ℝ}
    (h₁ : IsOneSummableInDir c₁ θ) (h₂ : IsOneSummableInDir c₂ θ) :
    IsOneSummableInDir (c₁ + c₂) θ := by
  obtain ⟨_, r₁, ε₁, hr₁, hε₁, U₁, hU₁, hsec₁, B₁, hB₁_diff,
    M₁, σ₁, hB₁_eq, hB₁_exp, _⟩ := h₁
  obtain ⟨_, r₂, ε₂, hr₂, hε₂, U₂, hU₂, hsec₂, B₂, hB₂_diff,
    M₂, σ₂, hB₂_eq, hB₂_exp, _⟩ := h₂
  have hsub₁ :
      ∀ α ∈ Icc (θ - min ε₁ ε₂) (θ + min ε₁ ε₂), α ∈ Icc (θ - ε₁) (θ + ε₁) :=
    fun α hα ↦ ⟨by linarith [hα.1, min_le_left ε₁ ε₂],
      by linarith [hα.2, min_le_left ε₁ ε₂]⟩
  have hsub₂ :
      ∀ α ∈ Icc (θ - min ε₁ ε₂) (θ + min ε₁ ε₂), α ∈ Icc (θ - ε₂) (θ + ε₂) :=
    fun α hα ↦ ⟨by linarith [hα.1, min_le_right ε₁ ε₂],
      by linarith [hα.2, min_le_right ε₁ ε₂]⟩
  refine isOneSummableInDir_of_continuation (r := min r₁ r₂) (ε := min ε₁ ε₂)
    (U := U₁ ∩ U₂) (B := B₁ + B₂) (M := max M₁ 0 + max M₂ 0) (σ := max σ₁ σ₂)
    (lt_min hr₁ hr₂) (lt_min hε₁ hε₂) (hU₁.inter hU₂)
    (fun t ht α hα ↦ ⟨hsec₁ t ht α (hsub₁ α hα), hsec₂ t ht α (hsub₂ α hα)⟩)
    ((hB₁_diff.mono inter_subset_left).add (hB₂_diff.mono inter_subset_right))
    (fun w hw ↦ ?_) (fun t ht α hα ↦ ?_)
  · have hw₁ := Metric.ball_subset_ball (min_le_left _ _) hw
    have hw₂ := Metric.ball_subset_ball (min_le_right _ _) hw
    have hs₁ := (hB₁_eq w hw₁).1
    have hs₂ := (hB₂_eq w hw₂).1
    refine ⟨(hs₁.add hs₂).congr fun k ↦ by simp [add_div, add_mul], ?_⟩
    rw [Pi.add_apply, (hB₁_eq w hw₁).2, (hB₂_eq w hw₂).2, evalAt_borelTransform_mk,
      evalAt_borelTransform_mk, evalAt_borelTransform_mk, ← hs₁.tsum_add hs₂]
    exact tsum_congr fun k ↦ by simp [add_div, add_mul]
  · have hexp₁ : Real.exp (σ₁ * t) ≤ Real.exp (max σ₁ σ₂ * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
    have hexp₂ : Real.exp (σ₂ * t) ≤ Real.exp (max σ₁ σ₂ * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
    calc ‖(B₁ + B₂) ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖
        ≤ M₁ * Real.exp (σ₁ * t) + M₂ * Real.exp (σ₂ * t) :=
          (norm_add_le _ _).trans
            (add_le_add (hB₁_exp t ht α (hsub₁ α hα)) (hB₂_exp t ht α (hsub₂ α hα)))
      _ ≤ max M₁ 0 * Real.exp (max σ₁ σ₂ * t) + max M₂ 0 * Real.exp (max σ₁ σ₂ * t) :=
          add_le_add
            ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
              (mul_le_mul_of_nonneg_left hexp₁ (le_max_right _ _)))
            ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
              (mul_le_mul_of_nonneg_left hexp₂ (le_max_right _ _)))
      _ = (max M₁ 0 + max M₂ 0) * Real.exp (max σ₁ σ₂ * t) := by ring

/-- Constant scalar multiplication preserves directional $1$-summability. -/
theorem IsOneSummableInDir.const_smul (a : ℂ) {c : ℕ → ℂ} {θ : ℝ}
    (h : IsOneSummableInDir c θ) : IsOneSummableInDir (fun k ↦ a * c k) θ := by
  obtain ⟨_, r, ε, hr, hε, U, hU, hsector, B, hB_diff, M, σ, hB_eq, hB_exp, _⟩ := h
  refine isOneSummableInDir_of_continuation (r := r) (ε := ε) (U := U) (B := fun w ↦ a * B w)
    (M := ‖a‖ * max M 0) (σ := σ) hr hε hU hsector (hB_diff.const_mul a)
    (fun w hw ↦ ?_) (fun t ht α hα ↦ ?_)
  · have hs := (hB_eq w hw).1
    refine ⟨(hs.mul_left a).congr fun k ↦ by simp [mul_div_assoc, mul_assoc], ?_⟩
    rw [(hB_eq w hw).2, evalAt_borelTransform_mk, evalAt_borelTransform_mk, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  · calc ‖a * B ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖
        = ‖a‖ * ‖B ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ := norm_mul _ _
      _ ≤ ‖a‖ * (max M 0 * Real.exp (σ * t)) :=
          mul_le_mul_of_nonneg_left
            ((hB_exp t ht α hα).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.exp_pos _).le)) (norm_nonneg a)
      _ = ‖a‖ * max M 0 * Real.exp (σ * t) := by ring

/-- Pointwise negation preserves directional $1$-summability. -/
theorem IsOneSummableInDir.neg {c : ℕ → ℂ} {θ : ℝ} (h : IsOneSummableInDir c θ) :
    IsOneSummableInDir (-c) θ := by
  have heq : -c = fun k ↦ (-1 : ℂ) * c k := funext fun k ↦ by simp
  rw [heq]
  exact h.const_smul (-1 : ℂ)

/-- Pointwise subtraction preserves directional $1$-summability. -/
theorem IsOneSummableInDir.sub {c₁ c₂ : ℕ → ℂ} {θ : ℝ}
    (h₁ : IsOneSummableInDir c₁ θ) (h₂ : IsOneSummableInDir c₂ θ) :
    IsOneSummableInDir (c₁ - c₂) θ := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- The zero series is $1$-summable. -/
theorem IsOneSummable.zero : IsOneSummable 0 :=
  isOneSummable_of_finite_exceptions ∅ fun u _ ↦
    ⟨Complex.arg (u : ℂ), by
      have := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
      simpa [mem_sphere_zero_iff_norm.mp u.2] using this, IsOneSummableInDir.zero _⟩

/-- Pointwise addition preserves $1$-summability. -/
theorem IsOneSummable.add {c₁ c₂ : ℕ → ℂ} (h₁ : IsOneSummable c₁) (h₂ : IsOneSummable c₂) :
    IsOneSummable (c₁ + c₂) := by
  classical
  obtain ⟨_, F₁, hF₁⟩ := h₁
  obtain ⟨_, F₂, hF₂⟩ := h₂
  refine isOneSummable_of_finite_exceptions (F₁ ∪ F₂) fun u hu ↦ ?_
  rw [Finset.mem_union, not_or] at hu
  obtain ⟨θ₁, hθ₁_exp, hc₁⟩ := hF₁ u hu.1
  obtain ⟨θ₂, hθ₂_exp, hc₂⟩ := hF₂ u hu.2
  exact ⟨θ₁, hθ₁_exp, hc₁.add (hc₂.congr_exp (hθ₂_exp.trans hθ₁_exp.symm))⟩

/-- Constant scalar multiplication preserves $1$-summability. -/
theorem IsOneSummable.const_smul (a : ℂ) {c : ℕ → ℂ} (h : IsOneSummable c) :
    IsOneSummable (fun k ↦ a * c k) := by
  obtain ⟨_, F, hF⟩ := h
  refine isOneSummable_of_finite_exceptions F fun u hu ↦ ?_
  obtain ⟨θ, hθ_exp, hc⟩ := hF u hu
  exact ⟨θ, hθ_exp, hc.const_smul a⟩

/-- Pointwise negation preserves $1$-summability. -/
theorem IsOneSummable.neg {c : ℕ → ℂ} (h : IsOneSummable c) : IsOneSummable (-c) := by
  have heq : -c = fun k ↦ (-1 : ℂ) * c k := funext fun k ↦ by simp
  rw [heq]
  exact h.const_smul (-1 : ℂ)

/-- Pointwise subtraction preserves $1$-summability. -/
theorem IsOneSummable.sub {c₁ c₂ : ℕ → ℂ} (h₁ : IsOneSummable c₁) (h₂ : IsOneSummable c₂) :
    IsOneSummable (c₁ - c₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

end OneSummable

/-! ### Stokes Phenomenon via Riemann's Removable Singularity Theorem -/

section StokesAndSingularities

/-- **Riemann removable-singularity obstruction to uniform Borel sums**: if $f : \mathbb{C} \to
\mathbb{C}$ is holomorphic and bounded on a punctured open disk $B(0, r) \setminus \{0\}$ ($r > 0$)
and admits $c : \mathbb{N} \to \mathbb{C}$ as its all-orders Poincaré expansion along
$\mathcal{N}_{>0}(0)$ in the complex power scale $x^k$, then the formal power series
$\sum_{k=0}^\infty c_k X^k$ has positive radius of convergence. -/
theorem radius_pos_of_differentiableOn_punctured_ball_of_bounded {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ}
    (hr : 0 < r) (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r \ {0}))
    (hf_bdd : ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, ‖f z‖ ≤ M)
    (hf_asymp :
      HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k (x : ℝ) ↦ (x : ℂ) ^ k)
        (fun x : ℝ ↦ f (x : ℂ)) c) :
    0 < (PowerSeries.mk c).radius := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hb_above : BddAbove (norm ∘ f '' (Metric.ball (0 : ℂ) r \ {0})) :=
    ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM z hz⟩
  let ftilde : ℂ → ℂ := Function.update f 0 (limUnder (𝓝[≠] (0 : ℂ)) f)
  have hftilde_diff : DifferentiableOn ℂ ftilde (Metric.ball (0 : ℂ) r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 hr) hf_diff
      hb_above
  let r' : ℝ≥0 := ⟨r / 2, (half_pos hr).le⟩
  have hr' : 0 < r' := half_pos hr
  let p : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries ftilde 0 r'
  have hp : HasFPowerSeriesOnBall ftilde p 0 r' :=
    (hftilde_diff.mono (Metric.closedBall_subset_ball (half_lt_self hr))).hasFPowerSeriesOnBall hr'
  have hf_exp : HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k (x : ℝ) ↦ (x : ℂ) ^ k)
      (fun x : ℝ ↦ f (x : ℂ)) p.coeff := by
    rw [hasAllOrdersPoincareExpansion_iff]
    intro N
    rw [hasPoincareExpansion_iff]
    have hcomp := ((hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow N).comp_tendsto
      ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)).congr'
      (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) fun x hx ↦ by
        have hx' : 0 < x := hx
        have hup : ftilde (0 + (x : ℂ)) = f (x : ℂ) := by
          rw [zero_add]; exact Function.update_of_ne (Complex.ofReal_ne_zero.mpr hx'.ne') _ f
        have hsum : p.partialSum N (x : ℂ) = ∑ k ∈ range N, (x : ℂ) ^ k • p.coeff k := by
          change ∑ k ∈ range N, p k (fun _ ↦ (x : ℂ)) = _
          exact sum_congr rfl fun k _ ↦ p.apply_eq_pow_smul_coeff
        rw [Function.comp_apply, hup, hsum])
      (Eventually.of_forall fun _ ↦ rfl)
    refine hcomp.trans (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun x ↦ ?_⟩)
    simp [norm_pow]
  have hscale : IsAsymptoticScale (𝓝[>] (0 : ℝ)) (fun k (x : ℝ) ↦ (x : ℂ) ^ k) :=
    isAsymptoticScale_iff.mpr fun k ↦
      (isAsymptoticScale_iff.mp (isAsymptoticScale_pow_nhds_zero (𝕜 := ℂ)) k).comp_tendsto
        ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hne : ∀ k : ℕ, ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), (x : ℂ) ^ k ≠ 0 := fun k ↦
    Filter.eventually_of_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) fun x hx ↦
      pow_ne_zero k (Complex.ofReal_ne_zero.mpr (show 0 < x from hx).ne')
  have hp_eq : p.coeff = c :=
    HasAllOrdersPoincareExpansion.coeff_unique hscale hne hf_exp hf_asymp
  rw [PowerSeries.radius_eq_radius_of_norm_eq p fun k ↦ by
    rw [p.norm_apply_eq_norm_coef, PowerSeries.coeff_mk, ← hp_eq]]
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hr') hp.r_le

/-- **Stokes phenomenon corollary**: if the formal power series $\sum c_k X^k$ has zero radius of
convergence, then no function admitting $c$ as its all-orders Poincaré expansion along
$\mathcal{N}_{>0}(0)$ can be bounded and holomorphic on any punctured disk around the origin. -/
theorem not_bounded_on_punctured_ball_of_radius_eq_zero {c : ℕ → ℂ}
    (h0 : (PowerSeries.mk c).radius = 0) {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r \ {0}))
    (hf_asymp :
      HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k (x : ℝ) ↦ (x : ℂ) ^ k)
        (fun x : ℝ ↦ f (x : ℂ)) c) :
    ¬ ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, ‖f z‖ ≤ M := fun hbdd ↦
  (ne_of_gt (radius_pos_of_differentiableOn_punctured_ball_of_bounded hr hf_diff hbdd hf_asymp)) h0

end StokesAndSingularities

/-! ### Concrete Euler and Squared-Factorial Witnesses -/

section ConcreteWitnesses

/-- Euler's alternating factorial coefficient sequence $c_k = (-1)^k k!$. -/
def eulerCoeff (k : ℕ) : ℂ := (-1 : ℂ) ^ k * (k.factorial : ℂ)

/-- Definitional unfolding of `eulerCoeff`. -/
lemma eulerCoeff_def : eulerCoeff = fun k : ℕ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ) := rfl

/-- Evaluation formula for `eulerCoeff k`. -/
@[simp, grind =]
lemma eulerCoeff_apply (k : ℕ) : eulerCoeff k = (-1 : ℂ) ^ k * (k.factorial : ℂ) := rfl

/-- Euler's alternating factorial series $c_k = (-1)^k k!$ is directionally $1$-summable along
every angle $\theta \in \mathbb{R}$ with $e^{i\theta} \ne -1$. -/
theorem isOneSummableInDir_eulerCoeff {θ : ℝ}
    (hθ : Complex.exp ((θ : ℂ) * Complex.I) ≠ -1) :
    IsOneSummableInDir eulerCoeff θ := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_ne : u ≠ -1 := hθ
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu_re_gt : -1 < u.re := by
    have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
      calc u.re ^ 2 + u.im ^ 2
          = Complex.normSq u := by rw [Complex.normSq_apply]; ring
        _ = ‖u‖ ^ 2 := Complex.normSq_eq_norm_sq _
        _ = 1 := by rw [hu_norm, one_pow]
    have hle : |u.re| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg u.im],
      by nlinarith [sq_nonneg u.im]⟩
    refine lt_of_le_of_ne (by linarith [(abs_le.mp hle).1]) fun heq ↦ hu_ne ?_
    exact Complex.ext heq.symm (by simpa using (by nlinarith : u.im = 0))
  have hcos_gt : -1 < Real.cos θ := by simpa [u, Complex.exp_ofReal_mul_I_re] using hu_re_gt
  let c : ℝ := (1 + Real.cos θ) / 4
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_le : c ≤ 1 := by dsimp [c]; linarith [Real.cos_le_one θ]
  have hlower : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (θ - c) (θ + c),
      c ≤ ‖(1 : ℂ) + (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ := by
    intro t ht α hα
    let uα : ℂ := Complex.exp ((α : ℂ) * Complex.I)
    let s : ℂ := uα⁻¹
    have huα_norm : ‖uα‖ = 1 := Complex.norm_exp_ofReal_mul_I α
    have hs_norm : ‖s‖ = 1 := by simp [s, huα_norm]
    have hs_re : s.re = Real.cos α := by
      have hnsq : Complex.normSq uα = 1 := by rw [Complex.normSq_eq_norm_sq, huα_norm, one_pow]
      simp [s, uα, Complex.inv_def, hnsq, Complex.exp_ofReal_mul_I_re]
    have hcos_diff : |Real.cos α - Real.cos θ| ≤ c :=
      (Real.abs_cos_sub_cos_le α θ).trans
        (abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩)
    have hcosα : 2 * c - 1 ≤ Real.cos α := by
      have h1 : Real.cos θ - c ≤ Real.cos α := by linarith [(abs_le.mp hcos_diff).1]
      dsimp [c] at h1 ⊢
      linarith
    have hbound : c * (1 + t) ≤ ‖s + (t : ℂ)‖ := by
      have hs_ineq : (2 * c - 1) * ‖s‖ ≤ s.re := by rw [hs_norm, hs_re, mul_one]; exact hcosα
      simpa [hs_norm] using Complex.mul_norm_add_le_norm_add_ofReal hc_pos.le hc_le ht hs_ineq
    have huα0 : uα ≠ 0 := Complex.exp_ne_zero _
    have hprod : (1 : ℂ) + (t : ℂ) * uα = uα * (s + (t : ℂ)) := by
      dsimp [s]; rw [mul_add, mul_inv_cancel₀ huα0, mul_comm uα]
    calc c ≤ c * (1 + t) := le_mul_of_one_le_right hc_pos.le (by linarith)
      _ ≤ ‖s + (t : ℂ)‖ := hbound
      _ = ‖(1 : ℂ) + (t : ℂ) * uα‖ := by rw [hprod, norm_mul, huα_norm, one_mul]
  refine isOneSummableInDir_of_continuation (r := 1) (ε := c) (U := {(-1 : ℂ)}ᶜ)
    (B := fun w ↦ (1 + w)⁻¹) (M := c⁻¹) (σ := 0) zero_lt_one hc_pos isOpen_compl_singleton
    (fun t ht α hα hneg ↦ ?_) ?_ (fun w hw ↦ ?_) (fun t ht α hα ↦ ?_)
  · have hpos : 0 < ‖(1 : ℂ) + (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ :=
      lt_of_lt_of_le hc_pos (hlower t ht α hα)
    have h10 : (1 : ℂ) + (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = 0 := by
      rw [show (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = -1 from hneg]; norm_num
    simp [h10] at hpos
  · exact ((differentiableOn_const (1 : ℂ)).add differentiableOn_id).inv fun w hw h0 ↦
      hw (add_eq_zero_iff_neg_eq.mp (show (1 : ℂ) + w = 0 from h0)).symm
  · have hw1 : ‖-w‖ < 1 := by simpa [Metric.mem_ball] using hw
    have hterm : ∀ k : ℕ, (eulerCoeff k / (k.factorial : ℂ)) * w ^ k = (-w) ^ k := fun k ↦ by
      have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rw [eulerCoeff_apply, mul_div_cancel_right₀ _ hfac, ← mul_pow, neg_one_mul]
    refine ⟨(summable_geometric_of_norm_lt_one hw1).congr fun k ↦ (hterm k).symm, ?_⟩
    rw [evalAt_borelTransform_mk, tsum_congr hterm, tsum_geometric_of_norm_lt_one hw1]; ring_nf
  · rw [zero_mul, Real.exp_zero, mul_one, norm_inv]
    exact inv_anti₀ hc_pos (hlower t ht α hα)

/-- Euler's alternating factorial series $c_k = (-1)^k k!$ is $1$-summable in all unit directions
except $-1 \in S^1$ (corresponding to the negative real axis $\mathbb{R}_{\le 0}$). -/
theorem isOneSummable_eulerCoeff : IsOneSummable eulerCoeff := by
  refine isOneSummable_of_finite_exceptions {(⟨-1, by simp⟩ : Metric.sphere (0 : ℂ) 1)} fun u hu ↦
    ?_
  have hu_ne : (u : ℂ) ≠ -1 := fun heq ↦ hu (by simpa using Subtype.ext heq)
  have hexp_u : Complex.exp (((Complex.arg (u : ℂ)) : ℂ) * Complex.I) = u := by
    simpa [mem_sphere_zero_iff_norm.mp u.2] using Complex.norm_mul_exp_arg_mul_I (u : ℂ)
  exact ⟨Complex.arg (u : ℂ), hexp_u, isOneSummableInDir_eulerCoeff (hexp_u.symm ▸ hu_ne)⟩

/-- Euler's alternating factorial series fails to be $1$-summable in the negative-real direction
$\theta = \pi$ because $(1 + w)^{-1}$ has a pole at $w = -1$. -/
theorem not_isOneSummableInDir_eulerCoeff_pi : ¬ IsOneSummableInDir eulerCoeff Real.pi := by
  rintro ⟨_, r, ε, hr, hε, U, hU, hsector, B, hB_diff, _, _, hB_eq, _⟩
  have hray : directionalRayAngle Real.pi ⊆ U := by
    rintro w ⟨t, ht, rfl⟩
    exact hsector t ht Real.pi ⟨by linarith, by linarith⟩
  let S : Set ℂ := {w : ℂ | ∀ᶠ z in 𝓝 w, B z = (1 + z)⁻¹}
  have hS_open : IsOpen S := isOpen_iff_eventually.mpr fun _ hz ↦ hz.eventually_nhds
  let W : Set ℝ := (fun t : ℝ ↦ -(t : ℂ)) ⁻¹' S
  have hW_open : IsOpen W := hS_open.preimage (continuous_neg.comp Complex.continuous_ofReal)
  have hWc_open : IsOpen ((Subtype.val : Ico (0 : ℝ) 1 → ℝ) ⁻¹' Wᶜ) := by
    rw [Metric.isOpen_iff]
    rintro ⟨t₀, ht₀⟩ ht₀W
    have ht₀_mem : -(t₀ : ℂ) ∈ U := hray ⟨t₀, ht₀.1, by simp [Complex.exp_pi_mul_I]⟩
    have hne : (1 : ℂ) + -(t₀ : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re,
        Complex.zero_re] at hre
      linarith [ht₀.2]
    have hne_ev : ∀ᶠ z in 𝓝[≠] (-(t₀ : ℂ)), B z ≠ (1 + z)⁻¹ :=
      ((hB_diff.analyticAt (hU.mem_nhds ht₀_mem)).eventually_eq_or_eventually_ne
        ((analyticAt_const.add analyticAt_id).inv hne)).resolve_left ht₀W
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_ev
    obtain ⟨δ, hδ, hball⟩ := hne_ev
    refine ⟨δ, hδ, fun ⟨t, ht⟩ htdist htW ↦ ?_⟩
    by_cases hteq : t = t₀
    · exact ht₀W (hteq ▸ htW)
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at htdist
      have hdist_c : dist (-(t : ℂ)) (-(t₀ : ℂ)) < δ := by
        rw [dist_eq_norm, show -(t : ℂ) - -(t₀ : ℂ) = -(((t - t₀ : ℝ) : ℂ)) by push_cast; ring,
          norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact htdist
      exact hball hdist_c (by simpa [Complex.ofReal_inj] using hteq) htW.self_of_nhds
  have hclopen : IsClopen ((Subtype.val : Ico (0 : ℝ) 1 → ℝ) ⁻¹' W) :=
    ⟨by simpa using hWc_open.isClosed_compl, hW_open.preimage continuous_subtype_val⟩
  have h0_mem : (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : Ico (0 : ℝ) 1) ∈
      (Subtype.val : Ico (0 : ℝ) 1 → ℝ) ⁻¹' W := by
    simp only [Set.mem_preimage, W, S, Set.mem_ofPred_eq, Complex.ofReal_zero, neg_zero]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr zero_lt_one)] with w hw
    have hw_1 : ‖-w‖ < 1 := by
      simpa [Metric.mem_ball] using Metric.ball_subset_ball (min_le_right _ _) hw
    have hterm : ∀ k : ℕ, (eulerCoeff k / (k.factorial : ℂ)) * w ^ k = (-w) ^ k := fun k ↦ by
      have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rw [eulerCoeff, mul_div_cancel_right₀ _ hfac, ← mul_pow, neg_one_mul]
    rw [(hB_eq w (Metric.ball_subset_ball (min_le_left _ _) hw)).2, evalAt_borelTransform_mk,
      tsum_congr hterm, tsum_geometric_of_norm_lt_one hw_1]
    ring_nf
  have : PreconnectedSpace (Ico (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  have hall : ∀ t ∈ Ico (0 : ℝ) 1, B (-(t : ℂ)) = (1 + -(t : ℂ))⁻¹ := fun t ht ↦ by
    have heq := hclopen.eq_univ ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, h0_mem⟩
    have htW : (⟨t, ht⟩ : Ico (0 : ℝ) 1) ∈ (Subtype.val : Ico (0 : ℝ) 1 → ℝ) ⁻¹' W := by
      rw [heq]; trivial
    exact htW.self_of_nhds
  have hm1 : (-1 : ℂ) ∈ U := hray ⟨1, zero_le_one, by simp [Complex.exp_pi_mul_I]⟩
  have hneg_t : Tendsto (fun t : ℝ ↦ -(t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (-1 : ℂ)) := by
    simpa only [Complex.ofReal_one] using
      ((by fun_prop : Continuous fun t : ℝ ↦ -(t : ℂ)).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hB_cont : Tendsto (fun t : ℝ ↦ B (-(t : ℂ))) (𝓝[<] (1 : ℝ)) (𝓝 (B (-1 : ℂ))) :=
    (hB_diff.continuousOn.continuousAt (hU.mem_nhds hm1)).tendsto.comp hneg_t
  have hbd : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), ‖B (-(t : ℂ))‖ < ‖B (-1 : ℂ)‖ + 1 :=
    hB_cont.norm.eventually (gt_mem_nhds (lt_add_one ‖B (-1 : ℂ)‖))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbd
  obtain ⟨δ, hδ, hball⟩ := hbd
  let η : ℝ := min (1 / 2) (min (δ / 2) (1 / (2 * (‖B (-1 : ℂ)‖ + 1))))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (half_pos hδ) (by positivity))
  have hη_le1 : η ≤ 1 / 2 := min_le_left _ _
  have hη_le2 : η ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le3 : η ≤ 1 / (2 * (‖B (-1 : ℂ)‖ + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have ht_mem : 1 - η ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht_bd : ‖B (-((1 - η : ℝ) : ℂ))‖ < ‖B (-1 : ℂ)‖ + 1 :=
    hball (by rw [Real.dist_eq, show 1 - η - 1 = -η by ring, abs_neg, abs_of_pos hη]; linarith)
      ht_mem.2
  have hval : ‖B (-((1 - η : ℝ) : ℂ))‖ = η⁻¹ := by
    rw [hall (1 - η) ht_mem, show (1 : ℂ) + -((1 - η : ℝ) : ℂ) = (η : ℂ) by push_cast; ring,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hη.le]
  have hη_inv : 2 * (‖B (-1 : ℂ)‖ + 1) ≤ η⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hη]
    simpa [one_div] using hη_le3
  linarith [norm_nonneg (B (-1 : ℂ))]

/-- Euler's formal power series $\sum (-1)^k k! X^k$ has zero radius of convergence. -/
theorem radius_mk_eulerCoeff_eq_zero : (PowerSeries.mk eulerCoeff).radius = 0 := by
  by_contra h0
  obtain ⟨r, hr, hres⟩ := PowerSeries.radius_pos_iff.mp (pos_iff_ne_zero.mpr h0)
  obtain ⟨C, _, hbd⟩ := hres.exists_nonneg_norm_coeff_mul_pow_le
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨k, hk⟩ := ((Real.summable_pow_div_factorial r⁻¹).tendsto_atTop_zero.eventually
    (gt_mem_nhds (inv_pos.mpr hM))).exists
  have hfac : (k.factorial : ℝ) * r ^ k ≤ M := by
    have := hbd k
    rw [PowerSeries.coeff_mk, eulerCoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, Complex.norm_natCast, abs_of_pos hr] at this
    exact this.trans (le_max_left _ _)
  have hinv : M⁻¹ ≤ (r⁻¹) ^ k / (k.factorial : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr k.factorial_pos)]
    calc M⁻¹ * (k.factorial : ℝ)
        ≤ (((k.factorial : ℝ) * r ^ k)⁻¹) * (k.factorial : ℝ) := by gcongr
      _ = (r⁻¹) ^ k := by
          rw [mul_inv, inv_pow]; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  exact hinv.not_gt hk

/-- **Euler Stokes witness**: no holomorphic function bounded on a punctured disk around $0$ can
admit Euler's alternating factorial series as its all-orders Poincaré expansion along
$\mathcal{N}_{>0}(0)$. -/
theorem not_bounded_on_punctured_ball_eulerCoeff {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r \ {0}))
    (hf_asymp :
      HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k (x : ℝ) ↦ (x : ℂ) ^ k)
        (fun x : ℝ ↦ f (x : ℂ)) eulerCoeff) :
    ¬ ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, ‖f z‖ ≤ M :=
  not_bounded_on_punctured_ball_of_radius_eq_zero radius_mk_eulerCoeff_eq_zero hr hf_diff hf_asymp

private lemma not_isGevreySeries_complex_factorial_sq :
    ¬ IsGevreySeries 1 (fun k : ℕ ↦ ((k.factorial : ℂ)) ^ 2) := fun ⟨C, hC, A, hA, hb⟩ ↦
  not_isGevreySeries_one_factorial_sq ⟨C, hC, A, hA, fun k ↦ by
    simpa [norm_pow, Complex.norm_natCast] using hb k⟩

/-- The squared-factorial sequence $c_k = (k!)^2$ fails directional $1$-summability in every
direction $\theta \in \mathbb{R}$. -/
theorem not_isOneSummableInDir_factorial_sq (θ : ℝ) :
    ¬ IsOneSummableInDir (fun k : ℕ ↦ ((k.factorial : ℂ)) ^ 2) θ := fun h ↦
  not_isGevreySeries_complex_factorial_sq h.isGevreySeries

/-- The squared-factorial sequence $c_k = (k!)^2$ is not $1$-summable. -/
theorem not_isOneSummable_factorial_sq :
    ¬ IsOneSummable (fun k : ℕ ↦ ((k.factorial : ℂ)) ^ 2) := fun h ↦
  not_isGevreySeries_complex_factorial_sq h.isGevreySeries

/-- Non-vacuity witness: there exists a $1$-summable formal coefficient sequence. -/
theorem exists_isOneSummable : ∃ c : ℕ → ℂ, IsOneSummable c :=
  ⟨eulerCoeff, isOneSummable_eulerCoeff⟩

/-- Non-tautology witness: there exists a formal coefficient sequence that is not $1$-summable. -/
theorem exists_not_isOneSummable : ∃ c : ℕ → ℂ, ¬ IsOneSummable c :=
  ⟨fun k : ℕ ↦ ((k.factorial : ℂ)) ^ 2, not_isOneSummable_factorial_sq⟩

end ConcreteWitnesses

end Asymptotics
