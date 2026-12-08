module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded-Interval Cauchy Principal Value Integrals

This module develops the theory of bounded-interval Cauchy principal value integrals for real-valued
functions $f : \mathbb{R} \to \mathbb{R}$ on an open interval $(A, B)$ with an interior
singularity at $a \in (A, B)$:
$$
  \mathrm{PV}\int_A^B \frac{f(x)}{x - a}\,\mathrm{d}x
  = \lim_{\varepsilon \to 0^+} \left(
    \int_A^{a - \varepsilon} \frac{f(x)}{x - a}\,\mathrm{d}x
    + \int_{a + \varepsilon}^B \frac{f(x)}{x - a}\,\mathrm{d}x
  \right).
$$
It defines `intervalCauchyPV` and `HasIntervalCauchyPV`, establishes uniqueness, linearity, local
congruence, the exact logarithm formula for the pure Cauchy kernel, dominated-convergence reduction
when $x \mapsto f(x)/(x - a)$ is integrable on $(A, B)$, regularized subtraction and a
differentiability integrability criterion at $a$, reflection and parity identities on symmetric
intervals $(-R, R)$, and concrete non-vacuity and sharpness witnesses.

## Main declarations

- `MeasureTheory.intervalCauchyPV`, `MeasureTheory.intervalCauchyPV_def`,
  `MeasureTheory.HasIntervalCauchyPV`, `MeasureTheory.hasIntervalCauchyPV_def`,
  `MeasureTheory.HasIntervalCauchyPV.eventually_intervalIntegrable`,
  `MeasureTheory.HasIntervalCauchyPV.tendsto`,
  `MeasureTheory.hasIntervalCauchyPV_iff_tendsto`, `MeasureTheory.HasIntervalCauchyPV.eq`,
  `MeasureTheory.HasIntervalCauchyPV.intervalCauchyPV_eq`: bounded-interval Cauchy principal value
  and limit predicate.
- `MeasureTheory.hasIntervalCauchyPV_zero`, `MeasureTheory.intervalCauchyPV_zero`,
  `MeasureTheory.HasIntervalCauchyPV.const_mul`,
  `MeasureTheory.intervalCauchyPV_const_mul_of_has`,
  `MeasureTheory.HasIntervalCauchyPV.neg`, `MeasureTheory.intervalCauchyPV_neg_of_has`,
  `MeasureTheory.HasIntervalCauchyPV.add`, `MeasureTheory.intervalCauchyPV_add_of_has`,
  `MeasureTheory.HasIntervalCauchyPV.sub`, `MeasureTheory.intervalCauchyPV_sub_of_has`,
  `MeasureTheory.HasIntervalCauchyPV.congr_of_eqOn`,
  `MeasureTheory.intervalCauchyPV_congr_of_eqOn`: linearity and congruence on
  $(A, B) \setminus \{a\}$.
- `MeasureTheory.hasIntervalCauchyPV_const_one`, `MeasureTheory.intervalCauchyPV_const_one`:
  pure Cauchy kernel evaluation $\log\bigl((B - a)/(a - A)\bigr)$.
- `MeasureTheory.IntegrableOn.eventually_intervalIntegrable_div_sub`,
  `MeasureTheory.hasIntervalCauchyPV_of_integrableOn`,
  `MeasureTheory.intervalCauchyPV_of_integrableOn`: reduction to Lebesgue integrals on $(A, B)$.
- `MeasureTheory.hasIntervalCauchyPV_sub_const_add`,
  `MeasureTheory.intervalCauchyPV_sub_const_add`,
  `MeasureTheory.integrableOn_sub_div_of_hasDerivAt`,
  `MeasureTheory.hasIntervalCauchyPV_of_hasDerivAt_integrableOn`,
  `MeasureTheory.intervalCauchyPV_of_hasDerivAt_integrableOn`: regularized subtraction and
  differentiability criterion.
- `MeasureTheory.hasIntervalCauchyPV_comp_neg`,
  `MeasureTheory.intervalCauchyPV_comp_neg_of_has`,
  `MeasureTheory.hasIntervalCauchyPV_neg_of_even`,
  `MeasureTheory.intervalCauchyPV_neg_of_even_of_has`,
  `MeasureTheory.hasIntervalCauchyPV_neg_of_odd`,
  `MeasureTheory.intervalCauchyPV_neg_of_odd_of_has`,
  `MeasureTheory.hasIntervalCauchyPV_zero_of_even`,
  `MeasureTheory.intervalCauchyPV_zero_of_even`: reflection and parity identities on symmetric
  intervals $(-R, R)$.
- `MeasureTheory.hasIntervalCauchyPV_const_one_symm`,
  `MeasureTheory.intervalCauchyPV_const_one_symm`,
  `MeasureTheory.hasIntervalCauchyPV_const_one_half`,
  `MeasureTheory.intervalCauchyPV_const_one_half`,
  `MeasureTheory.intervalCauchyPV_const_one_half_ne_zero`,
  `MeasureTheory.intervalCauchyPV_id_half`,
  `MeasureTheory.not_exists_hasIntervalCauchyPV_heaviside`,
  `MeasureTheory.not_exists_hasIntervalCauchyPV_even_off_pole`: non-vacuity and sharpness
  witnesses.
-/

@[expose] public section

namespace MeasureTheory

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### Definitions and basic API -/

/-- Bounded-interval Cauchy principal value of $f(x)/(x - a)$ on $(A, B)$ around $a$, defined as
the right-hand limit $\lim_{\varepsilon \to 0^+} \bigl(\int_A^{a-\varepsilon}
\frac{f(x)}{x - a}\,\mathrm{d}x + \int_{a+\varepsilon}^B \frac{f(x)}{x - a}\,\mathrm{d}x\bigr)$.
-/
def intervalCauchyPV (f : ℝ → ℝ) (a A B : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
    (∫ x in A..(a - ε), f x / (x - a)) + (∫ x in (a + ε)..B, f x / (x - a))

/-- Definitional formula for `intervalCauchyPV`. -/
theorem intervalCauchyPV_def (f : ℝ → ℝ) (a A B : ℝ) :
    intervalCauchyPV f a A B = limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
      (∫ x in A..(a - ε), f x / (x - a)) + (∫ x in (a + ε)..B, f x / (x - a)) :=
  rfl

/-- Predicate asserting that the bounded-interval Cauchy principal value of $f(x)/(x - a)$ on
$(A, B)$ around $a$ exists and equals $L$: for sufficiently small $\varepsilon > 0$,
$x \mapsto f(x)/(x - a)$ is interval integrable on $A..(a - \varepsilon)$ and
$(a + \varepsilon)..B$, and the excised integral sum converges to $L$ as
$\varepsilon \to 0^+$. -/
def HasIntervalCauchyPV (f : ℝ → ℝ) (a A B L : ℝ) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0 : ℝ),
    IntervalIntegrable (fun x ↦ f x / (x - a)) volume A (a - ε) ∧
    IntervalIntegrable (fun x ↦ f x / (x - a)) volume (a + ε) B) ∧
  Tendsto (fun ε ↦ (∫ x in A..(a - ε), f x / (x - a)) + (∫ x in (a + ε)..B, f x / (x - a)))
    (𝓝[>] (0 : ℝ)) (𝓝 L)

/-- Definitional equality for `HasIntervalCauchyPV`. -/
theorem hasIntervalCauchyPV_def (f : ℝ → ℝ) (a A B L : ℝ) :
    HasIntervalCauchyPV f a A B L =
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IntervalIntegrable (fun x ↦ f x / (x - a)) volume A (a - ε) ∧
        IntervalIntegrable (fun x ↦ f x / (x - a)) volume (a + ε) B) ∧
      Tendsto (fun ε ↦ (∫ x in A..(a - ε), f x / (x - a)) + (∫ x in (a + ε)..B, f x / (x - a)))
        (𝓝[>] (0 : ℝ)) (𝓝 L)) :=
  rfl

/-- From `HasIntervalCauchyPV f a A B L`, extract eventual interval integrability of
$x \mapsto f(x)/(x - a)$ on the excised subintervals $A..(a - \varepsilon)$ and
$(a + \varepsilon)..B$. -/
theorem HasIntervalCauchyPV.eventually_intervalIntegrable {f : ℝ → ℝ} {a A B L : ℝ}
    (h : HasIntervalCauchyPV f a A B L) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (fun x ↦ f x / (x - a)) volume A (a - ε) ∧
      IntervalIntegrable (fun x ↦ f x / (x - a)) volume (a + ε) B :=
  h.1

/-- From `HasIntervalCauchyPV f a A B L`, extract convergence of the excised integral sum to $L$
as $\varepsilon \to 0^+$. -/
theorem HasIntervalCauchyPV.tendsto {f : ℝ → ℝ} {a A B L : ℝ}
    (h : HasIntervalCauchyPV f a A B L) :
    Tendsto (fun ε ↦ (∫ x in A..(a - ε), f x / (x - a)) + (∫ x in (a + ε)..B, f x / (x - a)))
      (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  h.2

/-- Characterization of `HasIntervalCauchyPV` as convergence along `𝓝[>] 0`, given eventual
interval integrability of the singular integrand on the excised subintervals. -/
theorem hasIntervalCauchyPV_iff_tendsto {f : ℝ → ℝ} {a A B L : ℝ}
    (hint : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (fun x ↦ f x / (x - a)) volume A (a - ε) ∧
      IntervalIntegrable (fun x ↦ f x / (x - a)) volume (a + ε) B) :
    HasIntervalCauchyPV f a A B L ↔
      Tendsto (fun ε ↦ (∫ x in A..(a - ε), f x / (x - a)) + (∫ x in (a + ε)..B, f x / (x - a)))
        (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  and_iff_right hint

/-- Uniqueness of the bounded-interval Cauchy principal value limit. -/
theorem HasIntervalCauchyPV.eq {f : ℝ → ℝ} {a A B L₁ L₂ : ℝ}
    (h₁ : HasIntervalCauchyPV f a A B L₁) (h₂ : HasIntervalCauchyPV f a A B L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- When `HasIntervalCauchyPV f a A B L` holds, `intervalCauchyPV f a A B` equals `L`. -/
theorem HasIntervalCauchyPV.intervalCauchyPV_eq {f : ℝ → ℝ} {a A B L : ℝ}
    (h : HasIntervalCauchyPV f a A B L) : intervalCauchyPV f a A B = L :=
  h.tendsto.limUnder_eq

/-! ### Linearity and congruence -/

/-- The zero function has bounded-interval Cauchy principal value `0`. -/
theorem hasIntervalCauchyPV_zero (a A B : ℝ) :
    HasIntervalCauchyPV (fun _ ↦ 0) a A B 0 := by
  refine ⟨Eventually.of_forall fun _ ↦ ?_, ?_⟩
  · simp only [zero_div]
    exact ⟨intervalIntegrable_const, intervalIntegrable_const⟩
  · simp only [zero_div, intervalIntegral.integral_zero, add_zero]
    exact tendsto_const_nhds

/-- The Cauchy principal value of the zero function is `0`. -/
theorem intervalCauchyPV_zero (a A B : ℝ) :
    intervalCauchyPV (fun _ ↦ 0) a A B = 0 :=
  (hasIntervalCauchyPV_zero a A B).intervalCauchyPV_eq

/-- Scaling a function by a constant scales its Cauchy principal value limit. -/
theorem HasIntervalCauchyPV.const_mul {f : ℝ → ℝ} {a A B L : ℝ} (c : ℝ)
    (hf : HasIntervalCauchyPV f a A B L) :
    HasIntervalCauchyPV (fun x ↦ c * f x) a A B (c * L) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.1] with ε hε
    simp_rw [mul_div_assoc]
    exact ⟨hε.1.const_mul c, hε.2.const_mul c⟩
  · have hfun : (fun ε ↦
        (∫ x in A..(a - ε), (c * f x) / (x - a)) + (∫ x in (a + ε)..B, (c * f x) / (x - a))) =
        fun ε ↦ c * ((∫ x in A..(a - ε), f x / (x - a)) +
          (∫ x in (a + ε)..B, f x / (x - a))) := by
      ext ε
      simp_rw [mul_div_assoc, intervalIntegral.integral_const_mul, mul_add]
    rw [hfun]
    exact Filter.Tendsto.const_mul c hf.2

/-- Scaling a function with a Cauchy principal value scales `intervalCauchyPV`. -/
theorem intervalCauchyPV_const_mul_of_has {f : ℝ → ℝ} {a A B L : ℝ} (c : ℝ)
    (hf : HasIntervalCauchyPV f a A B L) :
    intervalCauchyPV (fun x ↦ c * f x) a A B = c * intervalCauchyPV f a A B := by
  rw [(hf.const_mul c).intervalCauchyPV_eq, hf.intervalCauchyPV_eq]

/-- Negating a function negates its Cauchy principal value limit. -/
theorem HasIntervalCauchyPV.neg {f : ℝ → ℝ} {a A B L : ℝ}
    (hf : HasIntervalCauchyPV f a A B L) :
    HasIntervalCauchyPV (fun x ↦ -f x) a A B (-L) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.1] with ε hε
    simp_rw [neg_div]
    exact ⟨hε.1.neg, hε.2.neg⟩
  · have hfun : (fun ε ↦
        (∫ x in A..(a - ε), (-f x) / (x - a)) + (∫ x in (a + ε)..B, (-f x) / (x - a))) =
        fun ε ↦ -((∫ x in A..(a - ε), f x / (x - a)) +
          (∫ x in (a + ε)..B, f x / (x - a))) := by
      ext ε
      simp_rw [neg_div, intervalIntegral.integral_neg, neg_add]
    rw [hfun]
    exact Filter.Tendsto.neg hf.2

/-- Negating a function with a Cauchy principal value negates `intervalCauchyPV`. -/
theorem intervalCauchyPV_neg_of_has {f : ℝ → ℝ} {a A B L : ℝ}
    (hf : HasIntervalCauchyPV f a A B L) :
    intervalCauchyPV (fun x ↦ -f x) a A B = -intervalCauchyPV f a A B := by
  rw [hf.neg.intervalCauchyPV_eq, hf.intervalCauchyPV_eq]

/-- Additivity of the Cauchy principal value limit. -/
theorem HasIntervalCauchyPV.add {f g : ℝ → ℝ} {a A B L₁ L₂ : ℝ}
    (hf : HasIntervalCauchyPV f a A B L₁) (hg : HasIntervalCauchyPV g a A B L₂) :
    HasIntervalCauchyPV (fun x ↦ f x + g x) a A B (L₁ + L₂) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.1, hg.1] with ε hfε hgε
    simp_rw [add_div]
    exact ⟨hfε.1.add hgε.1, hfε.2.add hgε.2⟩
  · refine (Filter.Tendsto.add hf.2 hg.2).congr' ?_
    filter_upwards [hf.1, hg.1] with ε hfε hgε
    have hL : (∫ x in A..(a - ε), f x / (x - a)) + (∫ x in A..(a - ε), g x / (x - a)) =
        ∫ x in A..(a - ε), (f x + g x) / (x - a) := by
      rw [← intervalIntegral.integral_add hfε.1 hgε.1]
      simp_rw [add_div]
    have hR : (∫ x in (a + ε)..B, f x / (x - a)) + (∫ x in (a + ε)..B, g x / (x - a)) =
        ∫ x in (a + ε)..B, (f x + g x) / (x - a) := by
      rw [← intervalIntegral.integral_add hfε.2 hgε.2]
      simp_rw [add_div]
    linarith

/-- Additivity of `intervalCauchyPV` when both summands have Cauchy principal values. -/
theorem intervalCauchyPV_add_of_has {f g : ℝ → ℝ} {a A B L₁ L₂ : ℝ}
    (hf : HasIntervalCauchyPV f a A B L₁) (hg : HasIntervalCauchyPV g a A B L₂) :
    intervalCauchyPV (fun x ↦ f x + g x) a A B =
      intervalCauchyPV f a A B + intervalCauchyPV g a A B := by
  rw [(hf.add hg).intervalCauchyPV_eq, hf.intervalCauchyPV_eq, hg.intervalCauchyPV_eq]

/-- Subtractivity of the Cauchy principal value limit. -/
theorem HasIntervalCauchyPV.sub {f g : ℝ → ℝ} {a A B L₁ L₂ : ℝ}
    (hf : HasIntervalCauchyPV f a A B L₁) (hg : HasIntervalCauchyPV g a A B L₂) :
    HasIntervalCauchyPV (fun x ↦ f x - g x) a A B (L₁ - L₂) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Subtractivity of `intervalCauchyPV` when both terms have Cauchy principal values. -/
theorem intervalCauchyPV_sub_of_has {f g : ℝ → ℝ} {a A B L₁ L₂ : ℝ}
    (hf : HasIntervalCauchyPV f a A B L₁) (hg : HasIntervalCauchyPV g a A B L₂) :
    intervalCauchyPV (fun x ↦ f x - g x) a A B =
      intervalCauchyPV f a A B - intervalCauchyPV g a A B := by
  rw [(hf.sub hg).intervalCauchyPV_eq, hf.intervalCauchyPV_eq, hg.intervalCauchyPV_eq]

private lemma eventuallyEq_pvSum_of_eqOn {f g : ℝ → ℝ} {a A B : ℝ}
    (hA : A < a) (hB : a < B) (hfg : EqOn f g (Ioo A B \ {a})) :
    (fun ε ↦ (∫ x in A..(a - ε), f x / (x - a)) + (∫ x in (a + ε)..B, f x / (x - a))) =ᶠ[𝓝[>] 0]
      (fun ε ↦ (∫ x in A..(a - ε), g x / (x - a)) + (∫ x in (a + ε)..B, g x / (x - a))) := by
  have hδ : 0 < min (a - A) (B - a) := lt_min (sub_pos.mpr hA) (sub_pos.mpr hB)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hεA : A < a - ε := by linarith [(lt_min_iff.mp hε.2).1]
  have hεB : a + ε < B := by linarith [(lt_min_iff.mp hε.2).2]
  have hL : ∫ x in A..(a - ε), f x / (x - a) = ∫ x in A..(a - ε), g x / (x - a) := by
    refine intervalIntegral.integral_congr_ae ?_
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [uIoc_of_le hεA.le] at hx
    have hx' : x ∈ Ioo A B \ {a} := by
      refine ⟨⟨hx.1, by linarith [hx.2, hε.1]⟩, fun hxa ↦ ?_⟩
      rw [mem_singleton_iff] at hxa
      linarith [hx.2, hε.1]
    rw [hfg hx']
  have hR : ∫ x in (a + ε)..B, f x / (x - a) = ∫ x in (a + ε)..B, g x / (x - a) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x ∂volume, x ≠ B := ae_iff.2 (by simp)
    filter_upwards [hne] with x hxB hx
    rw [uIoc_of_le hεB.le] at hx
    have hx' : x ∈ Ioo A B \ {a} := by
      refine ⟨⟨by linarith [hx.1, hε.1], lt_of_le_of_ne hx.2 hxB⟩, fun hxa ↦ ?_⟩
      rw [mem_singleton_iff] at hxa
      linarith [hx.1, hε.1]
    rw [hfg hx']
  rw [hL, hR]

private lemma eventually_intervalIntegrable_of_eqOn {f g : ℝ → ℝ} {a A B : ℝ}
    (hA : A < a) (hB : a < B) (hfg : EqOn f g (Ioo A B \ {a}))
    (hf : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (fun x ↦ f x / (x - a)) volume A (a - ε) ∧
      IntervalIntegrable (fun x ↦ f x / (x - a)) volume (a + ε) B) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (fun x ↦ g x / (x - a)) volume A (a - ε) ∧
      IntervalIntegrable (fun x ↦ g x / (x - a)) volume (a + ε) B := by
  have hδ : 0 < min (a - A) (B - a) := lt_min (sub_pos.mpr hA) (sub_pos.mpr hB)
  filter_upwards [hf, Ioo_mem_nhdsGT hδ] with ε hεf hε
  have hεA : A < a - ε := by linarith [(lt_min_iff.mp hε.2).1]
  have hεB : a + ε < B := by linarith [(lt_min_iff.mp hε.2).2]
  refine ⟨hεf.1.congr_ae ?_, hεf.2.congr_ae ?_⟩
  · refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx ↦ ?_
    rw [uIoc_of_le hεA.le] at hx
    have hx' : x ∈ Ioo A B \ {a} := by
      refine ⟨⟨hx.1, by linarith [hx.2, hε.1]⟩, fun hxa ↦ ?_⟩
      rw [mem_singleton_iff] at hxa
      linarith [hx.2, hε.1]
    dsimp only
    rw [hfg hx']
  · have hne : ∀ᵐ x ∂(volume.restrict (uIoc (a + ε) B)), x ≠ B :=
      ae_mono Measure.restrict_le_self (ae_iff.2 (by simp))
    filter_upwards [ae_restrict_mem measurableSet_uIoc, hne] with x hx hxB
    rw [uIoc_of_le hεB.le] at hx
    have hx' : x ∈ Ioo A B \ {a} := by
      refine ⟨⟨by linarith [hx.1, hε.1], lt_of_le_of_ne hx.2 hxB⟩, fun hxa ↦ ?_⟩
      rw [mem_singleton_iff] at hxa
      linarith [hx.1, hε.1]
    rw [hfg hx']

/-- Congruence of `HasIntervalCauchyPV` under pointwise agreement on $(A, B) \setminus \{a\}$. -/
theorem HasIntervalCauchyPV.congr_of_eqOn {f g : ℝ → ℝ} {a A B L : ℝ}
    (hA : A < a) (hB : a < B) (hfg : EqOn f g (Ioo A B \ {a})) :
    HasIntervalCauchyPV f a A B L ↔ HasIntervalCauchyPV g a A B L :=
  and_congr
    ⟨eventually_intervalIntegrable_of_eqOn hA hB hfg,
      eventually_intervalIntegrable_of_eqOn hA hB hfg.symm⟩
    (tendsto_congr' (eventuallyEq_pvSum_of_eqOn hA hB hfg))

/-- Congruence of `intervalCauchyPV` under pointwise agreement on $(A, B) \setminus \{a\}$. -/
theorem intervalCauchyPV_congr_of_eqOn {f g : ℝ → ℝ} {a A B : ℝ}
    (hA : A < a) (hB : a < B) (hfg : EqOn f g (Ioo A B \ {a})) :
    intervalCauchyPV f a A B = intervalCauchyPV g a A B :=
  congrArg Filter.lim (Filter.map_congr (eventuallyEq_pvSum_of_eqOn hA hB hfg))

/-! ### Pure Cauchy kernel on `(A, B)` -/

/-- The Cauchy principal value of the pure kernel $1 / (x - a)$ on $(A, B)$ around $a \in (A, B)$
is $\log\bigl((B - a)/(a - A)\bigr)$. -/
theorem hasIntervalCauchyPV_const_one {a A B : ℝ} (hA : A < a) (hB : a < B) :
    HasIntervalCauchyPV (fun _ ↦ 1) a A B (Real.log ((B - a) / (a - A))) := by
  have hδ : 0 < min (a - A) (B - a) := lt_min (sub_pos.mpr hA) (sub_pos.mpr hB)
  have h_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (fun x ↦ (1 : ℝ) / (x - a)) volume A (a - ε) ∧
      IntervalIntegrable (fun x ↦ (1 : ℝ) / (x - a)) volume (a + ε) B := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hεA : A < a - ε := by linarith [(lt_min_iff.mp hε.2).1]
    have hεB : a + ε < B := by linarith [(lt_min_iff.mp hε.2).2]
    refine ⟨ContinuousOn.intervalIntegrable ?_, ContinuousOn.intervalIntegrable ?_⟩
    · refine continuousOn_const.div (continuous_id.sub continuous_const).continuousOn ?_
      intro x hx
      rw [uIcc_of_le hεA.le] at hx
      linarith [hx.2, hε.1]
    · refine continuousOn_const.div (continuous_id.sub continuous_const).continuousOn ?_
      intro x hx
      rw [uIcc_of_le hεB.le] at hx
      linarith [hx.1, hε.1]
  refine ⟨h_int, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ, h_int] with ε hε hε_int
  have hεA : A < a - ε := by linarith [(lt_min_iff.mp hε.2).1]
  have hεB : a + ε < B := by linarith [(lt_min_iff.mp hε.2).2]
  have hL_deriv : ∀ x ∈ uIcc A (a - ε),
      HasDerivAt (fun t ↦ Real.log (a - t)) (1 / (x - a)) x := by
    intro x hx
    rw [uIcc_of_le hεA.le] at hx
    have hax : 0 < a - x := by linarith [hx.2, hε.1]
    have hd := (Real.hasDerivAt_log hax.ne').comp x
      ((hasDerivAt_const x a).sub (hasDerivAt_id x))
    have h1 : (a - x)⁻¹ * (0 - 1) = 1 / (x - a) := by
      rw [zero_sub, mul_neg_one, one_div, ← inv_neg, neg_sub]
    simpa only [Function.comp_def, h1] using hd
  have hL : ∫ x in A..(a - ε), (1 : ℝ) / (x - a) = Real.log ε - Real.log (a - A) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hL_deriv hε_int.1]
    simp [sub_sub_cancel]
  have hR_deriv : ∀ x ∈ uIcc (a + ε) B,
      HasDerivAt (fun t ↦ Real.log (t - a)) (1 / (x - a)) x := by
    intro x hx
    rw [uIcc_of_le hεB.le] at hx
    have hxa : 0 < x - a := by linarith [hx.1, hε.1]
    have hd := (Real.hasDerivAt_log hxa.ne').comp x
      ((hasDerivAt_id x).sub (hasDerivAt_const x a))
    have h1 : (x - a)⁻¹ * (1 - 0) = 1 / (x - a) := by
      rw [sub_zero, mul_one, one_div]
    simpa only [Function.comp_def, Pi.sub_apply, id_eq, h1] using hd
  have hR : ∫ x in (a + ε)..B, (1 : ℝ) / (x - a) = Real.log (B - a) - Real.log ε := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hR_deriv hε_int.2]
    simp [add_sub_cancel_left]
  rw [hL, hR, Real.log_div (sub_pos.mpr hB).ne' (sub_pos.mpr hA).ne']
  ring

/-- Evaluation of `intervalCauchyPV (fun _ ↦ 1) a A B` for $A < a < B$. -/
theorem intervalCauchyPV_const_one {a A B : ℝ} (hA : A < a) (hB : a < B) :
    intervalCauchyPV (fun _ ↦ 1) a A B = Real.log ((B - a) / (a - A)) :=
  (hasIntervalCauchyPV_const_one hA hB).intervalCauchyPV_eq

/-! ### Integrable singular kernel reduction -/

/-- If `f` is Lebesgue integrable on $(A, B)$ with $A < a < B$, then $x \mapsto f(x)/(x - a)$ is
eventually interval-integrable on $A..(a - \varepsilon)$ and $(a + \varepsilon)..B$ as
$\varepsilon \to 0^+$. -/
theorem IntegrableOn.eventually_intervalIntegrable_div_sub {f : ℝ → ℝ} {a A B : ℝ}
    (hA : A < a) (hB : a < B) (hf : IntegrableOn f (Ioo A B)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (fun x ↦ f x / (x - a)) volume A (a - ε) ∧
      IntervalIntegrable (fun x ↦ f x / (x - a)) volume (a + ε) B := by
  have hδ : 0 < min (a - A) (B - a) := lt_min (sub_pos.mpr hA) (sub_pos.mpr hB)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hε0 : 0 < ε := hε.1
  have hεA : A ≤ a - ε := by linarith [(lt_min_iff.mp hε.2).1]
  have hεB : a + ε ≤ B := by linarith [(lt_min_iff.mp hε.2).2]
  have hmeas : Measurable (fun x : ℝ ↦ (x - a)⁻¹) :=
    (measurable_id.sub_const a).inv
  refine ⟨?_, ?_⟩
  · have hfL : IntegrableOn f (Ioc A (a - ε)) :=
      (hf.mono_set (Ioo_subset_Ioo_right (by linarith))).congr_set_ae Ioo_ae_eq_Ioc.symm
    have h_aesm :
        AEStronglyMeasurable (fun x ↦ f x / (x - a)) (volume.restrict (Ioc A (a - ε))) :=
      (hfL.aestronglyMeasurable.mul hmeas.aestronglyMeasurable).congr
        (Eventually.of_forall fun x ↦ (div_eq_mul_inv (f x) (x - a)).symm)
    have h_bound : ∀ᵐ x ∂(volume.restrict (Ioc A (a - ε))),
        ‖f x / (x - a)‖ ≤ ε⁻¹ * ‖f x‖ := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
      have hax : ε ≤ |x - a| := by
        rw [abs_of_neg (by linarith [hx.2])]
        linarith [hx.2]
      rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε0 hax) (abs_nonneg (f x))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hεA).mpr
      ((hfL.norm.const_mul ε⁻¹).mono' h_aesm h_bound)
  · have hfR : IntegrableOn f (Ioc (a + ε) B) :=
      (hf.mono_set (Ioo_subset_Ioo_left (by linarith))).congr_set_ae Ioo_ae_eq_Ioc.symm
    have h_aesm :
        AEStronglyMeasurable (fun x ↦ f x / (x - a)) (volume.restrict (Ioc (a + ε) B)) :=
      (hfR.aestronglyMeasurable.mul hmeas.aestronglyMeasurable).congr
        (Eventually.of_forall fun x ↦ (div_eq_mul_inv (f x) (x - a)).symm)
    have h_bound : ∀ᵐ x ∂(volume.restrict (Ioc (a + ε) B)),
        ‖f x / (x - a)‖ ≤ ε⁻¹ * ‖f x‖ := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
      have hax : ε ≤ |x - a| := by
        rw [abs_of_pos (by linarith [hx.1])]
        linarith [hx.1]
      rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε0 hax) (abs_nonneg (f x))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hεB).mpr
      ((hfR.norm.const_mul ε⁻¹).mono' h_aesm h_bound)

/-- If $x \mapsto f(x)/(x - a)$ is Lebesgue integrable on $(A, B)$ with $A < a < B$, then its
Cauchy principal value exists and equals the Lebesgue integral $\int_{(A, B)}
\frac{f(x)}{x - a}\,\mathrm{d}x$. -/
theorem hasIntervalCauchyPV_of_integrableOn {f : ℝ → ℝ} {a A B : ℝ}
    (hA : A < a) (hB : a < B) (hf : IntegrableOn (fun x ↦ f x / (x - a)) (Ioo A B)) :
    HasIntervalCauchyPV f a A B (∫ x in Ioo A B, f x / (x - a)) := by
  have hδ : 0 < min (a - A) (B - a) := lt_min (sub_pos.mpr hA) (sub_pos.mpr hB)
  refine ⟨?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hεA : A ≤ a - ε := by linarith [(lt_min_iff.mp hε.2).1]
    have hεB : a + ε ≤ B := by linarith [(lt_min_iff.mp hε.2).2]
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hεA).mpr
        ((hf.mono_set (Ioo_subset_Ioo_right (by linarith [hε.1]))).congr_set_ae
          Ioo_ae_eq_Ioc.symm),
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hεB).mpr
        ((hf.mono_set (Ioo_subset_Ioo_left (by linarith [hε.1]))).congr_set_ae
          Ioo_ae_eq_Ioc.symm)⟩
  · let g : ℝ → ℝ := fun x ↦ f x / (x - a)
    let s : ℝ → Set ℝ := fun ε ↦ {x | ε < |x - a|}
    have hs_meas (ε : ℝ) : MeasurableSet (s ε) :=
      measurableSet_lt measurable_const
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
    have hlim : Tendsto (fun ε ↦ ∫ x in Ioo A B, (s ε).indicator g x) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x in Ioo A B, g x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖) ?_ ?_ hf.norm ?_
      · exact Eventually.of_forall fun ε ↦ hf.aestronglyMeasurable.indicator (hs_meas ε)
      · refine Eventually.of_forall fun ε ↦ ae_of_all _ fun x ↦ ?_
        by_cases hx : x ∈ s ε
        · simp [hx]
        · simp [hx]
      · have hne : ∀ᵐ x ∂(volume.restrict (Ioo A B)), x ≠ a :=
          ae_mono Measure.restrict_le_self (ae_iff.2 (by simp))
        filter_upwards [hne] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (abs_sub_pos.mpr hx)] with ε hε
        simp [s, hε.2]
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεA : A ≤ a - ε := by linarith [(lt_min_iff.mp hε.2).1]
    have hεB : a + ε ≤ B := by linarith [(lt_min_iff.mp hε.2).2]
    have hL : ∫ x in A..(a - ε), g x = ∫ x in Ioo A (a - ε), g x := by
      rw [intervalIntegral.integral_of_le hεA, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have hR : ∫ x in (a + ε)..B, g x = ∫ x in Ioo (a + ε) B, g x := by
      rw [intervalIntegral.integral_of_le hεB, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have hsubL : Ioo A (a - ε) ⊆ Ioo A B := Ioo_subset_Ioo_right (by linarith)
    have hsubR : Ioo (a + ε) B ⊆ Ioo A B := Ioo_subset_Ioo_left (by linarith)
    have hdisj : Disjoint (Ioo A (a - ε)) (Ioo (a + ε) B) :=
      Set.disjoint_left.mpr fun x h₁ h₂ ↦ by linarith [h₁.2, h₂.1]
    have hunion : Ioo A (a - ε) ∪ Ioo (a + ε) B = Ioo A B ∩ s ε := by
      ext x
      simp only [mem_union, mem_Ioo, mem_inter_iff, mem_ofPred_eq, s]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, by linarith⟩, lt_abs.mpr (.inr (by linarith))⟩
        · exact ⟨⟨by linarith, h2⟩, lt_abs.mpr (.inl (by linarith))⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases lt_abs.mp h3 with h4 | h4
        · exact .inr ⟨by linarith, h2⟩
        · exact .inl ⟨h1, by linarith⟩
    rw [setIntegral_indicator (hs_meas ε), ← hunion,
      setIntegral_union hdisj measurableSet_Ioo (hf.mono_set hsubL) (hf.mono_set hsubR)]
    exact congrArg₂ (· + ·) hL.symm hR.symm

/-- Evaluation of `intervalCauchyPV` when $x \mapsto f(x)/(x - a)$ is integrable on $(A, B)$. -/
theorem intervalCauchyPV_of_integrableOn {f : ℝ → ℝ} {a A B : ℝ}
    (hA : A < a) (hB : a < B) (hf : IntegrableOn (fun x ↦ f x / (x - a)) (Ioo A B)) :
    intervalCauchyPV f a A B = ∫ x in Ioo A B, f x / (x - a) :=
  (hasIntervalCauchyPV_of_integrableOn hA hB hf).intervalCauchyPV_eq

/-! ### Regularized subtraction and differentiability criterion -/

/-- Regularized subtraction formula: if $x \mapsto (f(x) - f(a))/(x - a)$ is Lebesgue integrable
on $(A, B)$ with $A < a < B$, then the Cauchy principal value of $f(x)/(x - a)$ on $(A, B)$
exists and equals $f(a) \log\bigl((B - a)/(a - A)\bigr) + \int_{(A, B)}
\frac{f(x) - f(a)}{x - a}\,\mathrm{d}x$. -/
theorem hasIntervalCauchyPV_sub_const_add {f : ℝ → ℝ} {a A B : ℝ}
    (hA : A < a) (hB : a < B)
    (hf : IntegrableOn (fun x ↦ (f x - f a) / (x - a)) (Ioo A B)) :
    HasIntervalCauchyPV f a A B
      (f a * Real.log ((B - a) / (a - A)) + ∫ x in Ioo A B, (f x - f a) / (x - a)) := by
  have h1 : HasIntervalCauchyPV (fun _ ↦ f a) a A B (f a * Real.log ((B - a) / (a - A))) := by
    simpa only [mul_one] using (hasIntervalCauchyPV_const_one hA hB).const_mul (f a)
  have h2 : HasIntervalCauchyPV (fun x ↦ f x - f a) a A B
      (∫ x in Ioo A B, (f x - f a) / (x - a)) :=
    hasIntervalCauchyPV_of_integrableOn hA hB hf
  simpa only [add_sub_cancel] using h1.add h2

/-- Value formula for `intervalCauchyPV` under regularized integrability of
$(f(x) - f(a))/(x - a)$ on $(A, B)$. -/
theorem intervalCauchyPV_sub_const_add {f : ℝ → ℝ} {a A B : ℝ}
    (hA : A < a) (hB : a < B)
    (hf : IntegrableOn (fun x ↦ (f x - f a) / (x - a)) (Ioo A B)) :
    intervalCauchyPV f a A B =
      f a * Real.log ((B - a) / (a - A)) + ∫ x in Ioo A B, (f x - f a) / (x - a) :=
  (hasIntervalCauchyPV_sub_const_add hA hB hf).intervalCauchyPV_eq

/-- If $f$ is integrable on $(A, B)$ and differentiable at $a \in (A, B)$, then the regularized
difference quotient $x \mapsto (f(x) - f(a))/(x - a)$ is integrable on $(A, B)$. -/
theorem integrableOn_sub_div_of_hasDerivAt {f : ℝ → ℝ} {a A B f' : ℝ}
    (hA : A < a) (hB : a < B) (hderiv : HasDerivAt f f' a)
    (hint : IntegrableOn f (Ioo A B)) :
    IntegrableOn (fun x ↦ (f x - f a) / (x - a)) (Ioo A B) := by
  have hslope : Tendsto (slope f a) (𝓝[≠] a) (𝓝 f') := hasDerivAt_iff_tendsto_slope.mp hderiv
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hslope (Metric.ball_mem_nhds f' zero_lt_one))
  let δ : ℝ := min (r / 2) (min (a - A) (B - a) / 2)
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hr_pos) (half_pos (lt_min (sub_pos.mpr hA) (sub_pos.mpr hB)))
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hδA : A < a - δ := by
    have : δ ≤ (a - A) / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
    linarith
  have hδB : a + δ < B := by
    have : δ ≤ (B - a) / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
    linarith
  have h_aesm :
      AEStronglyMeasurable (fun x ↦ (f x - f a) / (x - a)) (volume.restrict (Ioo A B)) :=
    ((hint.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
      (measurable_id.sub_const a).inv.aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ (div_eq_mul_inv (f x - f a) (x - a)).symm)
  have hIcc_sub : Icc (a - δ) (a + δ) ⊆ Ioo A B := fun x hx ↦
    ⟨lt_of_lt_of_le hδA hx.1, lt_of_le_of_lt hx.2 hδB⟩
  have hint_mid : IntegrableOn (fun x ↦ (f x - f a) / (x - a)) (Icc (a - δ) (a + δ)) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ |f'| + 1) (Icc (a - δ) (a + δ)) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    refine hconst.mono' (h_aesm.mono_measure (Measure.restrict_mono hIcc_sub le_rfl)) ?_
    refine (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_
    by_cases hxa : x = a
    · subst hxa
      simp only [sub_self, div_zero, norm_zero]
      positivity
    · have hmem : x ∈ Metric.ball a r ∩ ({a}ᶜ : Set ℝ) := by
        refine ⟨?_, hxa⟩
        rw [Metric.mem_ball, Real.dist_eq]
        exact (abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩).trans_lt hδ_lt_r
      have hsl := hr hmem
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, slope_def_field] at hsl
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub ((f x - f a) / (x - a)) f']
  have hbound : IntegrableOn (fun x ↦ δ⁻¹ * (‖f x‖ + |f a|)) (Ioo A B) :=
    ((hint.norm).add (integrableOn_const measure_Ioo_lt_top.ne)).const_mul δ⁻¹
  have hsubL : Ioo A (a - δ) ⊆ Ioo A B := Ioo_subset_Ioo_right (by linarith)
  have hint_L : IntegrableOn (fun x ↦ (f x - f a) / (x - a)) (Ioo A (a - δ)) := by
    refine (hbound.mono_set hsubL).mono'
      (h_aesm.mono_measure (Measure.restrict_mono hsubL le_rfl)) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
    have hax : δ ≤ |x - a| := by
      rw [abs_of_neg (by linarith [hx.2])]
      linarith [hx.2]
    rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv, mul_comm, Real.norm_eq_abs]
    exact mul_le_mul (inv_anti₀ hδ_pos hax) (abs_sub (f x) (f a))
      (abs_nonneg _) (by positivity)
  have hsubR : Ioo (a + δ) B ⊆ Ioo A B := Ioo_subset_Ioo_left (by linarith)
  have hint_R : IntegrableOn (fun x ↦ (f x - f a) / (x - a)) (Ioo (a + δ) B) := by
    refine (hbound.mono_set hsubR).mono'
      (h_aesm.mono_measure (Measure.restrict_mono hsubR le_rfl)) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
    have hax : δ ≤ |x - a| := by
      rw [abs_of_pos (by linarith [hx.1])]
      linarith [hx.1]
    rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv, mul_comm, Real.norm_eq_abs]
    exact mul_le_mul (inv_anti₀ hδ_pos hax) (abs_sub (f x) (f a))
      (abs_nonneg _) (by positivity)
  have hcov : Ioo A B ⊆ (Ioo A (a - δ) ∪ Icc (a - δ) (a + δ)) ∪ Ioo (a + δ) B := by
    intro x hx
    rcases lt_or_ge x (a - δ) with hx1 | hx1
    · exact .inl (.inl ⟨hx.1, hx1⟩)
    · rcases le_or_gt x (a + δ) with hx2 | hx2
      · exact .inl (.inr ⟨hx1, hx2⟩)
      · exact .inr ⟨hx2, hx.2⟩
  exact ((hint_L.union hint_mid).union hint_R).mono_set hcov

/-- Regularized Cauchy principal value formula for a function integrable on $(A, B)$ and
differentiable at the pole $a \in (A, B)$. -/
theorem hasIntervalCauchyPV_of_hasDerivAt_integrableOn {f : ℝ → ℝ} {a A B f' : ℝ}
    (hA : A < a) (hB : a < B) (hderiv : HasDerivAt f f' a)
    (hint : IntegrableOn f (Ioo A B)) :
    HasIntervalCauchyPV f a A B
      (f a * Real.log ((B - a) / (a - A)) + ∫ x in Ioo A B, (f x - f a) / (x - a)) :=
  hasIntervalCauchyPV_sub_const_add hA hB (integrableOn_sub_div_of_hasDerivAt hA hB hderiv hint)

/-- Evaluation of `intervalCauchyPV` for a function integrable on $(A, B)$ and differentiable at
the pole $a \in (A, B)$. -/
theorem intervalCauchyPV_of_hasDerivAt_integrableOn {f : ℝ → ℝ} {a A B f' : ℝ}
    (hA : A < a) (hB : a < B) (hderiv : HasDerivAt f f' a)
    (hint : IntegrableOn f (Ioo A B)) :
    intervalCauchyPV f a A B =
      f a * Real.log ((B - a) / (a - A)) + ∫ x in Ioo A B, (f x - f a) / (x - a) :=
  (hasIntervalCauchyPV_of_hasDerivAt_integrableOn hA hB hderiv hint).intervalCauchyPV_eq

/-! ### Reflection and parity on symmetric intervals -/

/-- Negation substitution in the bounded-interval Cauchy principal value: reflecting $x \mapsto -x$
sends $(A, B)$ to $(-B, -A)$, the pole $a$ to $-a$, and negates the principal value. -/
theorem hasIntervalCauchyPV_comp_neg {f : ℝ → ℝ} {a A B L : ℝ}
    (h : HasIntervalCauchyPV f a A B L) :
    HasIntervalCauchyPV (fun x ↦ f (-x)) (-a) (-B) (-A) (-L) := by
  have hsub (x : ℝ) : f (-x) / (x - -a) = -(f (-x) / (-x - a)) := by
    rw [← div_neg]
    congr 1
    ring
  have hb1 (ε : ℝ) : -(-a - ε) = a + ε := by ring
  have hb2 : -(-B) = B := by ring
  have hb3 : -(-A) = A := by ring
  have hb4 (ε : ℝ) : -(-a + ε) = a - ε := by ring
  refine ⟨?_, ?_⟩
  · filter_upwards [h.1] with ε hε
    simp_rw [hsub]
    refine ⟨?_, ?_⟩
    · have h1 : IntervalIntegrable (fun x ↦ f (-x) / (-x - a)) volume (-B) (-a - ε) := by
        have h' := (IntervalIntegrable.iff_comp_neg (f := fun y ↦ f y / (y - a))).mp hε.2
        have hba : -(a + ε) = -a - ε := by ring
        simpa only [hba] using h'.symm
      exact h1.neg
    · have h2 : IntervalIntegrable (fun x ↦ f (-x) / (-x - a)) volume (-a + ε) (-A) := by
        have h' := (IntervalIntegrable.iff_comp_neg (f := fun y ↦ f y / (y - a))).mp hε.1
        have hba : -(a - ε) = -a + ε := by ring
        simpa only [hba] using h'.symm
      exact h2.neg
  · have hfun : (fun ε ↦
        (∫ x in (-B)..(-a - ε), f (-x) / (x - -a)) +
          (∫ x in (-a + ε)..(-A), f (-x) / (x - -a))) =
        fun ε ↦ -((∫ x in A..(a - ε), f x / (x - a)) +
          (∫ x in (a + ε)..B, f x / (x - a))) := by
      ext ε
      simp_rw [hsub, intervalIntegral.integral_neg]
      have h1 : ∫ x in (-B)..(-a - ε), f (-x) / (-x - a) =
          ∫ x in (a + ε)..B, f x / (x - a) := by
        rw [intervalIntegral.integral_comp_neg (f := fun y ↦ f y / (y - a)), hb1 ε, hb2]
      have h2 : ∫ x in (-a + ε)..(-A), f (-x) / (-x - a) =
          ∫ x in A..(a - ε), f x / (x - a) := by
        rw [intervalIntegral.integral_comp_neg (f := fun y ↦ f y / (y - a)), hb3, hb4 ε]
      rw [h1, h2]
      ring
    rw [hfun]
    exact Filter.Tendsto.neg h.2

/-- Value formula for `intervalCauchyPV` under reflection $x \mapsto -x$. -/
theorem intervalCauchyPV_comp_neg_of_has {f : ℝ → ℝ} {a A B L : ℝ}
    (h : HasIntervalCauchyPV f a A B L) :
    intervalCauchyPV (fun x ↦ f (-x)) (-a) (-B) (-A) = -intervalCauchyPV f a A B := by
  rw [(hasIntervalCauchyPV_comp_neg h).intervalCauchyPV_eq, h.intervalCauchyPV_eq]

/-- Reflecting the pole $a \mapsto -a$ on a symmetric interval $(-R, R)$ negates the Cauchy
principal value of an even function. -/
theorem hasIntervalCauchyPV_neg_of_even {f : ℝ → ℝ} {a R L : ℝ}
    (hf : Function.Even f) (h : HasIntervalCauchyPV f a (-R) R L) :
    HasIntervalCauchyPV f (-a) (-R) R (-L) := by
  have h1 := hasIntervalCauchyPV_comp_neg h
  simpa only [hf.eq, neg_neg] using h1

/-- Value formula for reflecting the pole $a \mapsto -a$ on $(-R, R)$ for an even function. -/
theorem intervalCauchyPV_neg_of_even_of_has {f : ℝ → ℝ} {a R L : ℝ}
    (hf : Function.Even f) (h : HasIntervalCauchyPV f a (-R) R L) :
    intervalCauchyPV f (-a) (-R) R = -intervalCauchyPV f a (-R) R := by
  rw [(hasIntervalCauchyPV_neg_of_even hf h).intervalCauchyPV_eq, h.intervalCauchyPV_eq]

/-- Reflecting the pole $a \mapsto -a$ on a symmetric interval $(-R, R)$ preserves the Cauchy
principal value of an odd function. -/
theorem hasIntervalCauchyPV_neg_of_odd {f : ℝ → ℝ} {a R L : ℝ}
    (hf : Function.Odd f) (h : HasIntervalCauchyPV f a (-R) R L) :
    HasIntervalCauchyPV f (-a) (-R) R L := by
  have h1 := (hasIntervalCauchyPV_comp_neg h).neg
  simpa only [hf.eq, neg_neg] using h1

/-- Value formula for reflecting the pole $a \mapsto -a$ on $(-R, R)$ for an odd function. -/
theorem intervalCauchyPV_neg_of_odd_of_has {f : ℝ → ℝ} {a R L : ℝ}
    (hf : Function.Odd f) (h : HasIntervalCauchyPV f a (-R) R L) :
    intervalCauchyPV f (-a) (-R) R = intervalCauchyPV f a (-R) R := by
  rw [(hasIntervalCauchyPV_neg_of_odd hf h).intervalCauchyPV_eq, h.intervalCauchyPV_eq]

/-- Every even function $f$ for which $x \mapsto f(x)/x$ is eventually interval integrable on
$\varepsilon..R$ as $\varepsilon \to 0^+$ has Cauchy principal value `0` around $a = 0$ on the
symmetric interval $(-R, R)$. -/
theorem hasIntervalCauchyPV_zero_of_even {f : ℝ → ℝ} (hf : Function.Even f) (R : ℝ)
    (hint : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable (fun x ↦ f x / x) volume ε R) :
    HasIntervalCauchyPV f 0 (-R) R 0 := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hint] with ε hε
    have hL : IntervalIntegrable (fun x ↦ f x / (x - 0)) volume (-R) (0 - ε) := by
      have hneg : IntervalIntegrable (fun x ↦ f (-x) / (-x)) volume (-R) (-ε) :=
        (IntervalIntegrable.iff_comp_neg (f := fun y ↦ f y / y)).mp hε.symm
      have hneg' : IntervalIntegrable (fun x ↦ -(f (-x) / (-x))) volume (-R) (-ε) := hneg.neg
      have heq : (fun x ↦ f x / (x - 0)) = fun x ↦ -(f (-x) / (-x)) := by
        ext x
        rw [hf x]
        ring
      simpa only [zero_sub, heq] using hneg'
    have hR : IntervalIntegrable (fun x ↦ f x / (x - 0)) volume (0 + ε) R := by
      simpa only [zero_add, sub_zero] using hε
    exact ⟨hL, hR⟩
  · have hsum : (fun ε : ℝ ↦
        (∫ x in (-R)..(0 - ε), f x / (x - 0)) + (∫ x in (0 + ε)..R, f x / (x - 0))) =
        fun _ ↦ 0 := by
      ext ε
      have h1 : ∫ x in (-R)..(0 - ε), f x / (x - 0) = -∫ x in (0 + ε)..R, f x / (x - 0) := by
        have hcomp : ∫ x in (-R)..(0 - ε), f x / (x - 0) =
            ∫ x in (-R)..(0 - ε), -(f (-x) / (-x - 0)) := by
          congr 1
          ext x
          rw [hf x]
          ring
        have hb1 : -(0 - ε) = 0 + ε := by ring
        have hb2 : -(-R) = R := by ring
        rw [hcomp, intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_neg (f := fun y ↦ f y / (y - 0)), hb1, hb2]
      rw [h1, neg_add_cancel]
    rw [hsum]
    exact tendsto_const_nhds

/-- On a symmetric interval $(-R, R)$, `intervalCauchyPV f 0 (-R) R = 0` for any even function $f$
such that $x \mapsto f(x)/x$ is eventually interval integrable on $\varepsilon..R$ as
$\varepsilon \to 0^+$. -/
theorem intervalCauchyPV_zero_of_even {f : ℝ → ℝ} (hf : Function.Even f) (R : ℝ)
    (hint : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable (fun x ↦ f x / x) volume ε R) :
    intervalCauchyPV f 0 (-R) R = 0 :=
  (hasIntervalCauchyPV_zero_of_even hf R hint).intervalCauchyPV_eq

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Symmetric positive witness: `HasIntervalCauchyPV (fun _ ↦ 1) 0 (-1) 1 0`. -/
theorem hasIntervalCauchyPV_const_one_symm :
    HasIntervalCauchyPV (fun _ ↦ 1) 0 (-1) 1 0 := by
  simpa using hasIntervalCauchyPV_const_one (a := 0) (A := -1) (B := 1) (by norm_num) (by norm_num)

/-- Symmetric value witness: `intervalCauchyPV (fun _ ↦ 1) 0 (-1) 1 = 0`. -/
theorem intervalCauchyPV_const_one_symm :
    intervalCauchyPV (fun _ ↦ 1) 0 (-1) 1 = 0 :=
  hasIntervalCauchyPV_const_one_symm.intervalCauchyPV_eq

/-- Asymmetric positive witness:
`HasIntervalCauchyPV (fun _ ↦ 1) (1 / 2) (-1) 1 (Real.log (1 / 3))`. -/
theorem hasIntervalCauchyPV_const_one_half :
    HasIntervalCauchyPV (fun _ ↦ 1) (1 / 2) (-1) 1 (Real.log (1 / 3)) := by
  have h := hasIntervalCauchyPV_const_one (a := (1 / 2 : ℝ)) (A := -1) (B := 1)
    (by norm_num) (by norm_num)
  have hval : ((1 : ℝ) - 1 / 2) / (1 / 2 - -1) = 1 / 3 := by norm_num
  simpa only [hval] using h

/-- Asymmetric value witness:
`intervalCauchyPV (fun _ ↦ 1) (1 / 2) (-1) 1 = Real.log (1 / 3)`. -/
theorem intervalCauchyPV_const_one_half :
    intervalCauchyPV (fun _ ↦ 1) (1 / 2) (-1) 1 = Real.log (1 / 3) :=
  hasIntervalCauchyPV_const_one_half.intervalCauchyPV_eq

/-- Asymmetric non-vanishing witness: `intervalCauchyPV (fun _ ↦ 1) (1 / 2) (-1) 1 ≠ 0`. -/
theorem intervalCauchyPV_const_one_half_ne_zero :
    intervalCauchyPV (fun _ ↦ 1) (1 / 2) (-1) 1 ≠ 0 := by
  rw [intervalCauchyPV_const_one_half]
  exact (Real.log_neg (by norm_num) (by norm_num)).ne

/-- Non-constant differentiable witness: for $f(x) = x$ on $(-1, 1)$ around $a = 1/2$,
`intervalCauchyPV (fun x ↦ x) (1 / 2) (-1) 1 = (1 / 2) * Real.log (1 / 3) + 2`. -/
theorem intervalCauchyPV_id_half :
    intervalCauchyPV (fun x ↦ x) (1 / 2) (-1) 1 = (1 / 2) * Real.log (1 / 3) + 2 := by
  have hint : IntegrableOn (fun x : ℝ ↦ x) (Ioo (-1) 1) :=
    (continuousOn_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hderiv : HasDerivAt (fun x : ℝ ↦ x) 1 (1 / 2 : ℝ) := hasDerivAt_id (1 / 2 : ℝ)
  have h := intervalCauchyPV_of_hasDerivAt_integrableOn (a := (1 / 2 : ℝ)) (A := -1) (B := 1)
    (by norm_num) (by norm_num) hderiv hint
  have hae : (fun x : ℝ ↦ (x - 1 / 2) / (x - 1 / 2)) =ᵐ[volume.restrict (Ioo (-1) 1)]
      fun _ ↦ (1 : ℝ) := by
    have hne : ∀ᵐ x ∂(volume.restrict (Ioo (-1 : ℝ) 1)), x ≠ 1 / 2 :=
      ae_mono Measure.restrict_le_self (ae_iff.2 (by simp))
    filter_upwards [hne] with x hx
    exact div_self (sub_ne_zero.mpr hx)
  have hint1 : ∫ x in Ioo (-1 : ℝ) 1, (x - 1 / 2) / (x - 1 / 2) = 2 := by
    rw [integral_congr_ae hae]
    simp [measureReal_def]
    norm_num
  have hval : ((1 : ℝ) - 1 / 2) / (1 / 2 - -1) = 1 / 3 := by norm_num
  rw [h, hint1, hval]

/-- Sharpness witness for the regularity hypothesis at $a$: the bounded integrable Heaviside step
$x \mapsto \mathbf{1}_{(0, \infty)}(x)$ on $(-1, 1)$ fails to have a Cauchy principal value
around $a = 0$. -/
theorem not_exists_hasIntervalCauchyPV_heaviside :
    ¬ ∃ L, HasIntervalCauchyPV (fun x ↦ if 0 < x then (1 : ℝ) else 0) 0 (-1) 1 L := by
  rintro ⟨L, hL⟩
  have hsum : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ x in (-1 : ℝ)..(0 - ε), (if 0 < x then (1 : ℝ) else 0) / (x - 0)) +
        (∫ x in (0 + ε)..1, (if 0 < x then (1 : ℝ) else 0) / (x - 0)) = -Real.log ε := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    have hL0 : ∫ x in (-1 : ℝ)..(0 - ε), (if 0 < x then (1 : ℝ) else 0) / (x - 0) = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le (by linarith [hε.2])] at hx
      have hx0 : ¬ 0 < x := by linarith [hx.2, hε.1]
      simp [hx0]
    have hR_deriv : ∀ x ∈ uIcc (0 + ε) 1, HasDerivAt Real.log (1 / x) x := by
      intro x hx
      rw [uIcc_of_le (by linarith [hε.2])] at hx
      have hx0 : 0 < x := by linarith [hx.1, hε.1]
      simpa only [one_div] using Real.hasDerivAt_log hx0.ne'
    have hR_int : IntervalIntegrable (fun x : ℝ ↦ 1 / x) volume (0 + ε) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div continuousOn_id ?_
      intro x hx
      rw [uIcc_of_le (by linarith [hε.2])] at hx
      linarith [hx.1, hε.1]
    have hR1 : ∫ x in (0 + ε)..1, (if 0 < x then (1 : ℝ) else 0) / (x - 0) =
        ∫ x in (0 + ε)..1, (1 : ℝ) / x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by linarith [hε.2])] at hx
      have hx0 : 0 < x := by linarith [hx.1, hε.1]
      simp [hx0]
    rw [hL0, zero_add, hR1, intervalIntegral.integral_eq_sub_of_hasDerivAt hR_deriv hR_int]
    simp
  have hlog : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) (𝓝 L) := hL.tendsto.congr' hsum
  have hbot : Tendsto (fun ε : ℝ ↦ Real.log ε) (𝓝[>] 0) (𝓝 (-L)) := by
    simpa only [neg_neg] using hlog.neg
  exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero (-L) hbot

/-- Sharpness witness for the excised integrability requirement: the even function
$f(x) = (|x| - 1/2)^{-1} \mathbf{1}_{|x| > 1/2}$ has non-integrable singularities at $x = \pm 1/2$
away from $0$, and therefore fails to have a Cauchy principal value on $(-1, 1)$ around $a = 0$. -/
theorem not_exists_hasIntervalCauchyPV_even_off_pole :
    ¬ ∃ L, HasIntervalCauchyPV
      (fun x ↦ if (1 / 2 : ℝ) < |x| then (|x| - 1 / 2)⁻¹ else 0) 0 (-1) 1 L := by
  let f : ℝ → ℝ := fun x ↦ if (1 / 2 : ℝ) < |x| then (|x| - 1 / 2)⁻¹ else 0
  rintro ⟨L, hL⟩
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ∈ Ioo (0 : ℝ) (1 / 2) ∧
        IntervalIntegrable (fun x ↦ f x / (x - 0)) volume (0 + ε) 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hL.1] with ε hε hε_int
    exact ⟨hε, hε_int.2⟩
  obtain ⟨ε, hε, hInt⟩ := hev.exists
  have hInt' : IntervalIntegrable (fun x ↦ f x / x) volume ε 1 := by
    simpa only [zero_add, sub_zero] using hInt
  set M : ℝ := ∫ x in ε..1, f x / x
  set δ : ℝ := min (1 / 4) (Real.exp (Real.log (1 / 2) - M - 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hε_le : ε ≤ 1 / 2 + δ := by linarith [hε.2]
  have hδ_le : 1 / 2 + δ ≤ 1 := by linarith
  have hInt1 : IntervalIntegrable (fun x ↦ f x / x) volume ε (1 / 2 + δ) :=
    hInt'.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (mem_uIcc.mpr (.inl ⟨hε_le, hδ_le⟩)))
  have hInt2 : IntervalIntegrable (fun x ↦ f x / x) volume (1 / 2 + δ) 1 :=
    hInt'.mono_set (uIcc_subset_uIcc
      (mem_uIcc.mpr (.inl ⟨hε_le, hδ_le⟩)) right_mem_uIcc)
  have hnonneg : 0 ≤ ∫ x in ε..(1 / 2 + δ), f x / x := by
    refine intervalIntegral.integral_nonneg hε_le fun x hx ↦ ?_
    have hx_pos : 0 < x := lt_of_lt_of_le hε.1 hx.1
    refine div_nonneg ?_ hx_pos.le
    dsimp only [f]
    split_ifs with h
    · exact inv_nonneg.mpr (by linarith)
    · exact le_rfl
  have hsplit : ∫ x in (1 / 2 + δ)..1, f x / x ≤ M := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
    linarith
  have hlog_deriv : ∀ x ∈ uIcc (1 / 2 + δ) 1,
      HasDerivAt (fun t ↦ Real.log (t - 1 / 2)) (x - 1 / 2)⁻¹ x := by
    intro x hx
    rw [uIcc_of_le hδ_le] at hx
    have hx' : 0 < x - 1 / 2 := by linarith [hx.1]
    have hd := (Real.hasDerivAt_log hx'.ne').comp x
      ((hasDerivAt_id x).sub (hasDerivAt_const x (1 / 2 : ℝ)))
    simpa only [Function.comp_def, Pi.sub_apply, id_eq, sub_zero, mul_one] using hd
  have hlog_int : IntervalIntegrable (fun x : ℝ ↦ (x - 1 / 2)⁻¹) volume (1 / 2 + δ) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuous_id.sub continuous_const).continuousOn.inv₀ ?_
    intro x hx
    rw [uIcc_of_le hδ_le] at hx
    change x - 1 / 2 ≠ 0
    linarith [hx.1]
  have hmono : ∫ x in (1 / 2 + δ)..1, (x - 1 / 2)⁻¹ ≤ ∫ x in (1 / 2 + δ)..1, f x / x := by
    refine intervalIntegral.integral_mono_on hδ_le hlog_int hInt2 fun x hx ↦ ?_
    have hx_pos : 0 < x := by linarith [hx.1]
    have hfx : f x = (x - 1 / 2)⁻¹ := by
      have hx_half : (1 / 2 : ℝ) < x := by linarith [hx.1]
      dsimp only [f]
      rw [abs_of_pos hx_pos, ite_eq_left_iff]
      intro h
      exact absurd hx_half h
    rw [hfx]
    exact (le_div_iff₀ hx_pos).mpr (mul_le_of_le_one_right
      (inv_nonneg.mpr (by linarith [hx.1])) hx.2)
  have hval : ∫ x in (1 / 2 + δ)..1, (x - 1 / 2)⁻¹ = Real.log (1 / 2) - Real.log δ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hlog_int]
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have h2 : (1 / 2 : ℝ) + δ - 1 / 2 = δ := by ring
    rw [h1, h2]
  have hlog_le : Real.log δ ≤ Real.log (1 / 2) - M - 1 := by
    calc Real.log δ ≤ Real.log (Real.exp (Real.log (1 / 2) - M - 1)) :=
          Real.log_le_log hδ_pos (min_le_right _ _)
      _ = Real.log (1 / 2) - M - 1 := Real.log_exp _
  linarith

end

end MeasureTheory
