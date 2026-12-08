/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bismut–Goette Equivariant Secondary Genus and Cotangent Interpolant

This module develops the domain-agnostic analytic foundations of the Bismut–Goette equivariant
secondary $I$-genus and its hyperbolic cotangent interpolant $\Phi_s$.

## Main declarations

* `Complex.coth_mul_I`, `Complex.coth_I_mul`: hyperbolic-trigonometric cotangent identity
  $\coth(i z) = -i \cot z$.
* `Complex.summable_cot_sub_term`, `Complex.cot_sub_cot_series_rep`,
  `Complex.coth_half_sub_coth_half_series_rep`: unconditionally convergent Mittag-Leffler
  difference expansions over `ℤ` for $\pi \cot(\pi z_1) - \pi \cot(\pi z_2)$ and
  $\frac{1}{2}(\coth(w_1/2) - \coth(w_2/2))$.
* `AlgebraicTopology.bismutGoettePhi`, `AlgebraicTopology.bismutGoettePhiSeries`,
  `AlgebraicTopology.bismutGoettePhi_eq_bismutGoettePhiSeries`: the closed-form hyperbolic
  cotangent interpolant $\Phi_s(\theta, \theta', x)$ and its exact equality with its
  unconditionally convergent Mittag-Leffler `ℤ`-series.
* `AlgebraicTopology.bismutGoetteIGenus`, `AlgebraicTopology.summable_bismutGoetteIGenus_term`:
  the Bismut–Goette secondary equivariant $I$-genus series $I(\theta, \theta', x)$ and its
  unconditional `ℤ`-summability.
* `AlgebraicTopology.tendsto_bismutGoettePhiSeries_zero_of_nonresonant`,
  `AlgebraicTopology.tendsto_bismutGoettePhiSeries_resonant`,
  `AlgebraicTopology.tendsto_bismutGoettePhi_resonant`,
  `AlgebraicTopology.tendsto_bismutGoettePhiSeries_theta'_zero_of_resonant`,
  `AlgebraicTopology.tendsto_bismutGoettePhi_theta'_zero_of_resonant`,
  `AlgebraicTopology.tendsto_bismutGoettePhi_zero_one_theta'_zero`: small-$s$ asymptotics in the
  non-resonant ($\theta \notin 2\pi\mathbb{Z}$) and resonant ($\theta \in 2\pi\mathbb{Z}$,
  $\theta' \neq 0$) regimes, together with the resonant removable-singularity limit
  $\Phi_s(\theta, \theta', x) \to 1 / x$ as $\theta' \to 0$ ($\theta' \neq 0$) for $s \neq 0$.
* `AlgebraicTopology.integral_bismutGoettePhi_div_self_of_nonresonant`,
  `AlgebraicTopology.integral_bismutGoettePhi_sub_inv_div_self_of_resonant`: unconditional proofs in
  standard Lean axioms of the Bismut–Goette integral formulas expressing $I(\theta, \theta',
  x)$ via
  $\int_0^1 \Phi_s \, ds / s$ and $\int_0^1 (\Phi_s - (i\theta' + x)^{-1}) \, ds / s$.
* `AlgebraicTopology.hasDerivAt_bismutGoetteIGenus_theta'`,
  `AlgebraicTopology.differentiableOn_bismutGoetteIGenus_theta'`,
  `AlgebraicTopology.differentiableOn_bismutGoetteIGenus_right`: complex differentiability of
  $I(\theta, \theta', x)$ with respect to $\theta'$ and $x$ near the origin.
* `AlgebraicTopology.bismutGoettePhi_half_pi_div_two_pi_zero`,
  `AlgebraicTopology.deriv_bismutGoetteIGenus_pi_zero_ne_zero`: explicit pole-free nontrivial
  evaluations.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Complex

private lemma eventually_abs_int_ge {M : ℝ} (hM : 0 < M) :
    ∀ᶠ k : ℤ in atBot ⊔ atTop, M ≤ |(k : ℝ)| := by
  rw [eventually_sup]
  refine ⟨(eventually_le_atBot (⌊-M⌋ - 1)).mono fun k hk ↦ ?_,
    (eventually_ge_atTop (⌈M⌉ + 1)).mono fun k hk ↦ ?_⟩
  · have h1 : (k : ℝ) ≤ (⌊-M⌋ : ℝ) - 1 := by exact_mod_cast hk
    have hkR : (k : ℝ) ≤ -M - 1 := by linarith [Int.floor_le (-M)]
    rw [abs_of_neg (by linarith)]; linarith
  · have h1 : (⌈M⌉ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hkR : M ≤ (k : ℝ) := by linarith [Int.le_ceil M]
    rw [abs_of_pos (by linarith)]; exact hkR

private lemma summable_const_div_int_sq (C : ℝ) :
    Summable fun k : ℤ ↦ C / ((k : ℝ) ^ 2) := by
  simpa [div_eq_mul_inv, mul_comm] using
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left C

/-- Complex hyperbolic-trigonometric cotangent relation $\coth(z i) = -i \cot z$. -/
@[simp, grind =]
theorem coth_mul_I (z : ℂ) : coth (z * I) = -I * cot z := by
  rw [coth_def, cot_eq_cos_div_sin, cosh_mul_I, sinh_mul_I]
  by_cases hsin : sin z = 0
  · simp [hsin]
  · field_simp [hsin, I_ne_zero]; linear_combination cos z * I_sq

/-- Complex hyperbolic-trigonometric cotangent relation $\coth(i z) = -i \cot z$. -/
@[simp, grind =]
theorem coth_I_mul (z : ℂ) : coth (I * z) = -I * cot z := by
  rw [mul_comm I z, coth_mul_I]

private lemma half_abs_int_le_norm_add {z : ℂ} {k : ℤ} (hz : 2 * ‖z‖ ≤ |(k : ℝ)|) :
    |(k : ℝ)| / 2 ≤ ‖z + k‖ := by
  have htr := norm_sub_norm_le (k : ℂ) (-z)
  rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_intCast] at htr; linarith

private lemma summable_inv_add_int_sq (z₁ z₂ : ℂ) :
    Summable fun k : ℤ ↦ 1 / ((z₁ + k) * (z₂ + k)) := by
  refine Summable.of_norm_bounded_eventually (summable_const_div_int_sq 4) ?_
  rw [Int.cofinite_eq]
  let M : ℝ := max 1 (max (2 * ‖z₁‖) (2 * ‖z₂‖))
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine (eventually_abs_int_ge hM0).mono fun k hk ↦ ?_
  have hk_pos : 0 < |(k : ℝ)| := lt_of_lt_of_le hM0 hk
  have h1 := half_abs_int_le_norm_add ((le_max_of_le_right (le_max_left _ _)).trans hk)
  have h2 := half_abs_int_le_norm_add ((le_max_of_le_right (le_max_right _ _)).trans hk)
  have hsq : (k : ℝ) ^ 2 / 4 ≤ ‖(z₁ + k) * (z₂ + k)‖ := by
    calc (k : ℝ) ^ 2 / 4 = (|(k : ℝ)| / 2) * (|(k : ℝ)| / 2) := by rw [← sq_abs]; ring
      _ ≤ ‖(z₁ + k) * (z₂ + k)‖ := by
        rw [norm_mul]; exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  have hk2_pos : 0 < (k : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_pos hk_pos 2
  rw [norm_div, norm_one]
  calc 1 / ‖(z₁ + k) * (z₂ + k)‖ ≤ 1 / ((k : ℝ) ^ 2 / 4) :=
        one_div_le_one_div_of_le (div_pos hk2_pos (by norm_num)) hsq
    _ = 4 / (k : ℝ) ^ 2 := by ring

/-- Unconditional summability over `ℤ` of the Mittag-Leffler cotangent difference summand
`(z₂ - z₁) / ((z₁ + k) * (z₂ + k))`. -/
theorem summable_cot_sub_term (z₁ z₂ : ℂ) :
    Summable fun k : ℤ ↦ (z₂ - z₁) / ((z₁ + k) * (z₂ + k)) := by
  simpa [div_eq_mul_inv] using (summable_inv_add_int_sq z₁ z₂).mul_left (z₂ - z₁)

/-- Mittag-Leffler difference expansion for the complex cotangent: for `z₁, z₂ ∈ ℂ \ ℤ`,
`π * cot (π * z₁) - π * cot (π * z₂)` equals the unconditionally convergent `ℤ`-series
`∑' k : ℤ, (z₂ - z₁) / ((z₁ + k) * (z₂ + k))`. -/
theorem cot_sub_cot_series_rep {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ integerComplement) (hz₂ : z₂ ∈ integerComplement) :
    (π : ℂ) * cot ((π : ℂ) * z₁) - (π : ℂ) * cot ((π : ℂ) * z₂) =
      ∑' k : ℤ, (z₂ - z₁) / ((z₁ + k) * (z₂ + k)) := by
  let f : ℤ → ℂ := fun k ↦ (z₂ - z₁) / ((z₁ + k) * (z₂ + k))
  have hf : Summable f := summable_cot_sub_term z₁ z₂
  have htsum_sub : (∑' n : ℕ, cotTerm z₁ n) - (∑' n : ℕ, cotTerm z₂ n) =
      ∑' n : ℕ, (cotTerm z₁ n - cotTerm z₂ n) :=
    ((summable_cotTerm hz₁).hasSum.sub (summable_cotTerm hz₂).hasSum).tsum_eq.symm
  have hpair_eq : ∀ n : ℕ,
      cotTerm z₁ n - cotTerm z₂ n = f (n + 1) + f (-(n + 1 : ℤ)) := fun n ↦ by
    have h1p : z₁ + ((n : ℂ) + 1) ≠ 0 := by
      simpa [Int.cast_add] using integerComplement_add_ne_zero hz₁ ((n : ℤ) + 1)
    have h1m : z₁ - ((n : ℂ) + 1) ≠ 0 := by
      simpa [sub_eq_add_neg, Int.cast_add] using
        integerComplement_add_ne_zero hz₁ (-((n : ℤ) + 1))
    have h2p : z₂ + ((n : ℂ) + 1) ≠ 0 := by
      simpa [Int.cast_add] using integerComplement_add_ne_zero hz₂ ((n : ℤ) + 1)
    have h2m : z₂ - ((n : ℂ) + 1) ≠ 0 := by
      simpa [sub_eq_add_neg, Int.cast_add] using
        integerComplement_add_ne_zero hz₂ (-((n : ℤ) + 1))
    dsimp only [cotTerm, f]; push_cast
    rw [show z₁ + -((n : ℂ) + 1) = z₁ - ((n : ℂ) + 1) by ring,
      show z₂ + -((n : ℂ) + 1) = z₂ - ((n : ℂ) + 1) by ring]
    field_simp [h1p, h1m, h2p, h2m]; ring
  have hf0 : 1 / z₁ - 1 / z₂ = f 0 := by
    dsimp only [f]; rw [Int.cast_zero, add_zero, add_zero]
    field_simp [integerComplement.ne_zero hz₁, integerComplement.ne_zero hz₂]
  have hsplit : ∑' k : ℤ, f k = f 0 + ∑' n : ℕ, (f (n + 1) + f (-(n + 1 : ℤ))) := by
    have hnat : Summable fun n : ℕ ↦ f n := hf.comp_injective Nat.cast_injective
    have hneg : Summable fun n : ℕ ↦ f (-(n + 1 : ℤ)) :=
      hf.comp_injective fun a b hab ↦ by omega
    have hadd1 : Summable fun n : ℕ ↦ f (n + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hnat
    rw [tsum_of_nat_of_neg_add_one hnat hneg, hnat.tsum_eq_zero_add]
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    rw [add_assoc, (hadd1.hasSum.add hneg.hasSum).tsum_eq]
  calc (π : ℂ) * cot ((π : ℂ) * z₁) - (π : ℂ) * cot ((π : ℂ) * z₂)
      = (1 / z₁ - 1 / z₂) + ((π : ℂ) * cot ((π : ℂ) * z₁) - 1 / z₁ -
          ((π : ℂ) * cot ((π : ℂ) * z₂) - 1 / z₂)) := by ring
    _ = f 0 + ((∑' n : ℕ, cotTerm z₁ n) - ∑' n : ℕ, cotTerm z₂ n) := by
        rw [hf0, cot_series_rep' hz₁, cot_series_rep' hz₂]
    _ = f 0 + ∑' n : ℕ, (f (n + 1) + f (-(n + 1 : ℤ))) := by
        rw [htsum_sub, tsum_congr hpair_eq]
    _ = ∑' k : ℤ, f k := hsplit.symm

/-- Mittag-Leffler difference expansion for `(coth (w₁ / 2) - coth (w₂ / 2)) / 2` over `ℤ`
when `w₁ / (2 * π * I)` and `w₂ / (2 * π * I)` avoid `ℤ`. -/
theorem coth_half_sub_coth_half_series_rep {w₁ w₂ : ℂ}
    (hw₁ : w₁ / (2 * (π : ℂ) * I) ∈ integerComplement)
    (hw₂ : w₂ / (2 * (π : ℂ) * I) ∈ integerComplement) :
    (coth (w₁ / 2) - coth (w₂ / 2)) / 2 =
      ∑' k : ℤ, (w₂ - w₁) /
        ((2 * (π : ℂ) * I * k + w₁) * (2 * (π : ℂ) * I * k + w₂)) := by
  have hpi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) I_ne_zero
  rw [show w₁ / 2 = ((π : ℂ) * (w₁ / (2 * (π : ℂ) * I))) * I by field_simp [hpi_ne, I_ne_zero],
    show w₂ / 2 = ((π : ℂ) * (w₂ / (2 * (π : ℂ) * I))) * I by field_simp [hpi_ne, I_ne_zero],
    coth_mul_I, coth_mul_I]
  have hcot := congrArg (fun u : ℂ ↦ (-I / (2 * (π : ℂ))) * u)
    (cot_sub_cot_series_rep hw₁ hw₂)
  have hlhs : (-I * cot ((π : ℂ) * (w₁ / (2 * (π : ℂ) * I))) -
      -I * cot ((π : ℂ) * (w₂ / (2 * (π : ℂ) * I)))) / 2 =
      (-I / (2 * (π : ℂ))) * ((π : ℂ) * cot ((π : ℂ) * (w₁ / (2 * (π : ℂ) * I))) -
        (π : ℂ) * cot ((π : ℂ) * (w₂ / (2 * (π : ℂ) * I)))) := by field_simp [hpi_ne]; ring
  rw [hlhs, hcot, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hd1 := integerComplement_add_ne_zero hw₁ k
  have hd2 := integerComplement_add_ne_zero hw₂ k
  rw [show 2 * (π : ℂ) * I * (k : ℂ) + w₁ =
        2 * (π : ℂ) * I * (w₁ / (2 * (π : ℂ) * I) + k) by field_simp [h2piI]; ring,
    show 2 * (π : ℂ) * I * (k : ℂ) + w₂ =
        2 * (π : ℂ) * I * (w₂ / (2 * (π : ℂ) * I) + k) by field_simp [h2piI]; ring,
    show w₂ / (2 * (π : ℂ) * I) - w₁ / (2 * (π : ℂ) * I) = (w₂ - w₁) / (2 * (π : ℂ) * I) by ring]
  set u₁ : ℂ := w₁ / (2 * (π : ℂ) * I) + k
  set u₂ : ℂ := w₂ / (2 * (π : ℂ) * I) + k
  field_simp [hpi_ne, I_ne_zero, hd1, hd2]; rw [I_sq]; ring

end Complex

namespace AlgebraicTopology

/-- Closed-form Bismut–Goette hyperbolic cotangent interpolant
$\Phi_s(\theta, \theta', x) = \frac{1}{2}\bigl(\coth\frac{i\theta + s i\theta'}{2} -
\coth\frac{i\theta + i\theta' + x}{2}\bigr) \frac{s i\theta'}{(1 - s) i\theta' + x}$. -/
noncomputable def bismutGoettePhi (s : ℝ) (θ : ℝ) (θ' x : ℂ) : ℂ :=
  ((Complex.coth ((Complex.I * (θ : ℂ) + (s : ℂ) * Complex.I * θ') / 2) -
      Complex.coth ((Complex.I * (θ : ℂ) + Complex.I * θ' + x) / 2)) / 2) *
    (((s : ℂ) * Complex.I * θ') / ((1 - (s : ℂ)) * Complex.I * θ' + x))

/-- Definitional unfolding of `bismutGoettePhi`. -/
theorem bismutGoettePhi_def (s : ℝ) (θ : ℝ) (θ' x : ℂ) :
    bismutGoettePhi s θ θ' x =
      ((Complex.coth ((Complex.I * (θ : ℂ) + (s : ℂ) * Complex.I * θ') / 2) -
          Complex.coth ((Complex.I * (θ : ℂ) + Complex.I * θ' + x) / 2)) / 2) *
        (((s : ℂ) * Complex.I * θ') / ((1 - (s : ℂ)) * Complex.I * θ' + x)) :=
  rfl

@[simp, grind =]
theorem bismutGoettePhi_zero_left (θ : ℝ) (θ' x : ℂ) :
    bismutGoettePhi 0 θ θ' x = 0 := by simp [bismutGoettePhi_def]

@[simp, grind =]
theorem bismutGoettePhi_zero_theta' (s : ℝ) (θ : ℝ) (x : ℂ) :
    bismutGoettePhi s θ 0 x = 0 := by simp [bismutGoettePhi_def]

/-- Unconditionally convergent Mittag-Leffler series expansion of the Bismut–Goette interpolant:
$\sum'_{k \in \mathbb{Z}} s\theta' / \bigl((2\pi k + \theta + s\theta')
(i(2\pi k + \theta + \theta') + x)\bigr)$. -/
noncomputable def bismutGoettePhiSeries (s : ℝ) (θ : ℝ) (θ' x : ℂ) : ℂ :=
  ∑' k : ℤ,
    ((s : ℂ) * θ') /
      ((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ') *
        (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x))

/-- Definitional unfolding of `bismutGoettePhiSeries`. -/
theorem bismutGoettePhiSeries_def (s : ℝ) (θ : ℝ) (θ' x : ℂ) :
    bismutGoettePhiSeries s θ θ' x =
      ∑' k : ℤ,
        ((s : ℂ) * θ') /
          ((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ') *
            (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x)) :=
  rfl

@[simp, grind =]
theorem bismutGoettePhiSeries_zero_left (θ : ℝ) (θ' x : ℂ) :
    bismutGoettePhiSeries 0 θ θ' x = 0 := by simp [bismutGoettePhiSeries_def]

@[simp, grind =]
theorem bismutGoettePhiSeries_zero_theta' (s : ℝ) (θ : ℝ) (x : ℂ) :
    bismutGoettePhiSeries s θ 0 x = 0 := by simp [bismutGoettePhiSeries_def]

/-- Unconditional summability over `ℤ` of the Mittag-Leffler summand of
`bismutGoettePhiSeries`. -/
theorem summable_bismutGoettePhiSeries_term (s : ℝ) (θ : ℝ) (θ' x : ℂ) :
    Summable fun k : ℤ ↦
      ((s : ℂ) * θ') /
        ((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ') *
          (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x)) := by
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : 2 * (π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hpi_ne
  have h2piI : 2 * (π : ℂ) * Complex.I ≠ 0 := mul_ne_zero h2pi Complex.I_ne_zero
  let z₁ : ℂ := ((θ : ℂ) + (s : ℂ) * θ') / (2 * (π : ℂ))
  let z₂ : ℂ := (Complex.I * ((θ : ℂ) + θ') + x) / (2 * (π : ℂ) * Complex.I)
  refine ((Complex.summable_inv_add_int_sq z₁ z₂).mul_left
    (((s : ℂ) * θ') / ((2 * (π : ℂ)) * (2 * (π : ℂ) * Complex.I)))).congr fun k ↦ ?_
  rw [show 2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ' =
        (2 * (π : ℂ)) * (z₁ + k) by dsimp only [z₁]; field_simp [h2pi]; ring,
    show Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x =
        (2 * (π : ℂ) * Complex.I) * (z₂ + k) by dsimp only [z₂]; field_simp [h2piI]; ring]
  set u₁ : ℂ := z₁ + k
  set u₂ : ℂ := z₂ + k
  by_cases hd : u₁ * u₂ = 0
  · have hzero : (2 * (π : ℂ) * u₁) * (2 * (π : ℂ) * Complex.I * u₂) = 0 := by
      linear_combination (2 * (π : ℂ)) * (2 * (π : ℂ) * Complex.I) * hd
    rw [hd, hzero, div_zero, mul_zero, div_zero]
  · field_simp [hpi_ne, Complex.I_ne_zero, hd]

/-- Exact equality `bismutGoettePhi s θ θ' x = bismutGoettePhiSeries s θ θ' x` whenever
`(θ + s * θ') / (2 * π)` and `(I * (θ + θ') + x) / (2 * π * I)` avoid `ℤ` and
`(1 - s) * I * θ' + x ≠ 0`. -/
theorem bismutGoettePhi_eq_bismutGoettePhiSeries {s : ℝ} {θ : ℝ} {θ' x : ℂ}
    (hw₁ : ((θ : ℂ) + (s : ℂ) * θ') / (2 * (π : ℂ)) ∈ Complex.integerComplement)
    (hw₂ : (Complex.I * ((θ : ℂ) + θ') + x) / (2 * (π : ℂ) * Complex.I) ∈
      Complex.integerComplement)
    (hden : (1 - (s : ℂ)) * Complex.I * θ' + x ≠ 0) :
    bismutGoettePhi s θ θ' x = bismutGoettePhiSeries s θ θ' x := by
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set w₁ : ℂ := Complex.I * (θ : ℂ) + (s : ℂ) * Complex.I * θ'
  set w₂ : ℂ := Complex.I * (θ : ℂ) + Complex.I * θ' + x
  have hw₁' : w₁ / (2 * (π : ℂ) * Complex.I) ∈ Complex.integerComplement := by
    rwa [show w₁ / (2 * (π : ℂ) * Complex.I) = ((θ : ℂ) + (s : ℂ) * θ') / (2 * (π : ℂ)) by
      dsimp only [w₁]; field_simp [hpi_ne, Complex.I_ne_zero]]
  have hw₂' : w₂ / (2 * (π : ℂ) * Complex.I) ∈ Complex.integerComplement := by
    rwa [show w₂ / (2 * (π : ℂ) * Complex.I) =
      (Complex.I * ((θ : ℂ) + θ') + x) / (2 * (π : ℂ) * Complex.I) by dsimp only [w₂]; ring]
  rw [bismutGoettePhi_def, bismutGoettePhiSeries_def]
  change ((Complex.coth (w₁ / 2) - Complex.coth (w₂ / 2)) / 2) *
      (((s : ℂ) * Complex.I * θ') / ((1 - (s : ℂ)) * Complex.I * θ' + x)) = _
  rw [Complex.coth_half_sub_coth_half_series_rep hw₁' hw₂', ← tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  rw [show w₂ - w₁ = (1 - (s : ℂ)) * Complex.I * θ' + x by dsimp only [w₁, w₂]; ring,
    show 2 * (π : ℂ) * Complex.I * (k : ℂ) + w₁ =
      Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ') by dsimp only [w₁]; ring,
    show 2 * (π : ℂ) * Complex.I * (k : ℂ) + w₂ =
      Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x by dsimp only [w₂]; ring]
  set A : ℂ := 2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ'
  set B : ℂ := Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x
  by_cases hAB : A * B = 0
  · rw [hAB, show (Complex.I * A) * B = 0 by rw [mul_assoc, hAB, mul_zero], div_zero, zero_mul,
      div_zero]
  · field_simp [Complex.I_ne_zero, hden, hAB]

/-! ### Bismut–Goette $I$-genus, small-$s$ asymptotics, and integral representation -/

/-- The Bismut–Goette secondary equivariant $I$-genus series
$I(\theta, \theta', x) = \sum'_{k \in \mathbb{Z},\, 2\pi k + \theta \neq 0}
\frac{\log(1 + \theta' / (2\pi k + \theta))}{i(2\pi k + \theta + \theta') + x}$. -/
noncomputable def bismutGoetteIGenus (θ : ℝ) (θ' x : ℂ) : ℂ :=
  ∑' k : ℤ,
    if 2 * Real.pi * (k : ℝ) + θ = 0 then 0
    else Complex.log (1 + θ' / (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ))) /
      (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x)

/-- Definitional unfolding of `bismutGoetteIGenus`. -/
theorem bismutGoetteIGenus_def (θ : ℝ) (θ' x : ℂ) :
    bismutGoetteIGenus θ θ' x =
      ∑' k : ℤ,
        if 2 * Real.pi * (k : ℝ) + θ = 0 then 0
        else Complex.log (1 + θ' / (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ))) /
          (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x) :=
  rfl

@[simp, grind =]
theorem bismutGoetteIGenus_zero_theta' (θ : ℝ) (x : ℂ) :
    bismutGoetteIGenus θ 0 x = 0 := by simp [bismutGoetteIGenus_def]

private lemma two_pi_mul_add_eq_ofReal (θ : ℝ) (k : ℤ) :
    2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) = ((2 * Real.pi * (k : ℝ) + θ : ℝ) : ℂ) := by
  push_cast; ring

private lemma abs_int_le_two_pi_add {θ : ℝ} {k : ℤ} (hθ : |θ| ≤ |(k : ℝ)|) :
    |(k : ℝ)| ≤ |2 * Real.pi * (k : ℝ) + θ| := by
  have htri := abs_sub_abs_le_abs_sub (2 * Real.pi * (k : ℝ)) (-θ)
  rw [sub_neg_eq_add, abs_mul, abs_of_pos Real.two_pi_pos, abs_neg] at htri
  nlinarith [Real.two_le_pi, abs_nonneg (k : ℝ)]

private lemma quarter_abs_int_le_norm_den {θ : ℝ} {θ' x : ℂ} {k : ℤ}
    (hw : 2 * ‖Complex.I * ((θ : ℂ) + θ') + x‖ ≤ |(k : ℝ)|) :
    |(k : ℝ)| / 4 ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖ := by
  rw [show Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x =
      2 * (π : ℂ) * Complex.I * (k : ℂ) + (Complex.I * ((θ : ℂ) + θ') + x) by ring]
  have htr := norm_sub_norm_le (2 * (π : ℂ) * Complex.I * (k : ℂ))
    (-(Complex.I * ((θ : ℂ) + θ') + x))
  rw [sub_neg_eq_add, norm_neg,
    show ‖2 * (π : ℂ) * Complex.I * (k : ℂ)‖ = 2 * Real.pi * |(k : ℝ)| by
      simp [abs_of_pos Real.pi_pos, mul_assoc]] at htr
  nlinarith [Real.two_le_pi, abs_nonneg (k : ℝ)]

private lemma summable_const_div_two_pi_add_sq (θ : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    Summable fun k : ℤ ↦
      if 2 * Real.pi * (k : ℝ) + θ = 0 then (0 : ℝ)
      else C / |2 * Real.pi * (k : ℝ) + θ| ^ 2 := by
  refine Summable.of_norm_bounded_eventually (Complex.summable_const_div_int_sq C) ?_
  rw [Int.cofinite_eq]
  let M : ℝ := max 1 |θ|
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine (Complex.eventually_abs_int_ge hM0).mono fun k hk ↦ ?_
  by_cases hak : 2 * Real.pi * (k : ℝ) + θ = 0
  · rw [ite_eq_left hak, norm_zero]; positivity
  · rw [ite_eq_right hak, Real.norm_of_nonneg (by positivity)]
    have hk_pos : 0 < |(k : ℝ)| := lt_of_lt_of_le hM0 hk
    have hak_ge := abs_int_le_two_pi_add ((le_max_right 1 |θ|).trans hk)
    calc C / |2 * Real.pi * (k : ℝ) + θ| ^ 2
        ≤ C / |(k : ℝ)| ^ 2 := div_le_div_of_nonneg_left hC (pow_pos hk_pos 2)
            (pow_le_pow_left₀ hk_pos.le hak_ge 2)
      _ = C / (k : ℝ) ^ 2 := by rw [sq_abs]

/-- Unconditional summability over `ℤ` of the Bismut–Goette $I$-genus summand for every
`θ : ℝ` and `θ', x : ℂ`. -/
theorem summable_bismutGoetteIGenus_term (θ : ℝ) (θ' x : ℂ) :
    Summable fun k : ℤ ↦
      if 2 * Real.pi * (k : ℝ) + θ = 0 then (0 : ℂ)
      else Complex.log (1 + θ' / (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ))) /
        (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x) := by
  refine Summable.of_norm_bounded_eventually (Complex.summable_const_div_int_sq (6 * ‖θ'‖)) ?_
  rw [Int.cofinite_eq]
  let w : ℂ := Complex.I * ((θ : ℂ) + θ') + x
  let M : ℝ := max 1 (max |θ| (max (2 * ‖θ'‖) (2 * ‖w‖)))
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine (Complex.eventually_abs_int_ge hM0).mono fun k hk ↦ ?_
  have hk_pos : 0 < |(k : ℝ)| := lt_of_lt_of_le hM0 hk
  have hak_ge := abs_int_le_two_pi_add ((le_max_of_le_right (le_max_left _ _)).trans hk)
  have hMθ' : 2 * ‖θ'‖ ≤ |(k : ℝ)| :=
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans hk
  have hden_ge := quarter_abs_int_le_norm_den
    ((le_max_of_le_right (le_max_of_le_right (le_max_right _ _))).trans hk)
  have hak_ne : 2 * Real.pi * (k : ℝ) + θ ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hak_ge; linarith
  rw [ite_eq_right hak_ne, norm_div]
  have hak_norm : ‖2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)‖ = |2 * Real.pi * (k : ℝ) + θ| := by
    rw [two_pi_mul_add_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hquot_le : ‖θ' / (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ))‖ ≤ 1 / 2 := by
    rw [norm_div, hak_norm, div_le_iff₀ (lt_of_lt_of_le hk_pos hak_ge)]; linarith
  have hlog_le : ‖Complex.log (1 + θ' / (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)))‖ ≤
      (3 / 2) * (‖θ'‖ / |(k : ℝ)|) := by
    refine (Complex.norm_log_one_add_half_le_self hquot_le).trans ?_
    rw [norm_div, hak_norm]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (norm_nonneg θ') hk_pos hak_ge) (by norm_num)
  calc ‖Complex.log (1 + θ' / (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)))‖ /
        ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖
      ≤ ((3 / 2) * (‖θ'‖ / |(k : ℝ)|)) / (|(k : ℝ)| / 4) :=
        div_le_div₀ (by positivity) hlog_le (by linarith) hden_ge
    _ = (6 * ‖θ'‖) / (k : ℝ) ^ 2 := by rw [← sq_abs]; ring

private lemma majorant_term_nonneg {θ : ℝ} {θ' x : ℂ} {k : ℤ}
    (hgap : 0 < |2 * Real.pi * (k : ℝ) + θ|)
    (hden : 0 < ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    0 ≤ 2 * ‖θ'‖ / ((|2 * Real.pi * (k : ℝ) + θ| / 2) *
      ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) := by
  have h1 : 0 < |2 * Real.pi * (k : ℝ) + θ| / 2 := by linarith
  positivity

private lemma summable_inv_gap_mul_den (θ : ℝ) (θ' x : ℂ) (p : ℤ → Prop) [DecidablePred p]
    {η : ℝ} (hη : 0 < η) (hgap : ∀ k : ℤ, ¬ p k → 0 < |2 * Real.pi * (k : ℝ) + θ|)
    (hden : ∀ k : ℤ, ¬ p k →
      η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    Summable fun k : ℤ ↦
      if p k then (0 : ℝ)
      else 2 * ‖θ'‖ /
        ((|2 * Real.pi * (k : ℝ) + θ| / 2) *
          ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) := by
  refine Summable.of_norm_bounded_eventually (Complex.summable_const_div_int_sq (16 * ‖θ'‖)) ?_
  rw [Int.cofinite_eq]
  let M : ℝ := max 1 (max |θ| (2 * ‖Complex.I * ((θ : ℂ) + θ') + x‖))
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine (Complex.eventually_abs_int_ge hM0).mono fun k hk ↦ ?_
  by_cases hpk : p k
  · simp only [hpk, ↓reduceIte, norm_zero]; positivity
  · simp only [hpk, ↓reduceIte]
    rw [Real.norm_of_nonneg (majorant_term_nonneg (hgap k hpk) (lt_of_lt_of_le hη (hden k hpk)))]
    have hak_ge := abs_int_le_two_pi_add ((le_max_of_le_right (le_max_left _ _)).trans hk)
    have hden_ge := quarter_abs_int_le_norm_den ((le_max_of_le_right (le_max_right _ _)).trans hk)
    have hprod_ge : (|(k : ℝ)| / 2) * (|(k : ℝ)| / 4) ≤
        (|2 * Real.pi * (k : ℝ) + θ| / 2) *
          ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖ :=
      mul_le_mul (by linarith) hden_ge (by positivity) (by linarith)
    have hk_pos : 0 < |(k : ℝ)| := lt_of_lt_of_le hM0 hk
    calc 2 * ‖θ'‖ / ((|2 * Real.pi * (k : ℝ) + θ| / 2) *
            ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖)
        ≤ 2 * ‖θ'‖ / ((|(k : ℝ)| / 2) * (|(k : ℝ)| / 4)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge
      _ = (16 * ‖θ'‖) / (k : ℝ) ^ 2 := by rw [← sq_abs]; ring

private lemma half_gap_le_norm_two_pi_shift {θ s : ℝ} {θ' : ℂ} {k : ℤ}
    (hs : |s| ≤ 1) (hθ' : ‖θ'‖ ≤ |2 * Real.pi * (k : ℝ) + θ| / 2) :
    |2 * Real.pi * (k : ℝ) + θ| / 2 ≤
      ‖2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ'‖ := by
  rw [two_pi_mul_add_eq_ofReal]
  have htr := norm_sub_norm_le ((2 * Real.pi * (k : ℝ) + θ : ℝ) : ℂ) (-((s : ℂ) * θ'))
  rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs] at htr
  nlinarith [norm_nonneg θ']

private lemma norm_theta_div_phi_den_le {θ s : ℝ} {θ' x : ℂ} {k : ℤ}
    (hs : |s| ≤ 1) (hgap : 0 < |2 * Real.pi * (k : ℝ) + θ|)
    (hθ' : ‖θ'‖ ≤ |2 * Real.pi * (k : ℝ) + θ| / 2)
    (hden : 0 < ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    ‖θ' / ((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ') *
        (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x))‖ ≤
      2 * ‖θ'‖ / ((|2 * Real.pi * (k : ℝ) + θ| / 2) *
        ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) := by
  have h1 := half_gap_le_norm_two_pi_shift hs hθ'
  have h1_pos : 0 < |2 * Real.pi * (k : ℝ) + θ| / 2 := by linarith
  rw [norm_div, norm_mul]
  set D : ℝ := (|2 * Real.pi * (k : ℝ) + θ| / 2) *
    ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖
  have hD_pos : 0 < D := mul_pos h1_pos hden
  calc ‖θ'‖ / (‖2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ'‖ *
          ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖)
      ≤ ‖θ'‖ / D := div_le_div_of_nonneg_left (norm_nonneg θ') hD_pos
          (mul_le_mul_of_nonneg_right h1 hden.le)
    _ ≤ 2 * ‖θ'‖ / D := div_le_div_of_nonneg_right (by linarith [norm_nonneg θ']) hD_pos.le

private lemma norm_phiSeries_term_le {θ s : ℝ} {θ' x : ℂ} {k : ℤ}
    (hs : |s| ≤ 1) (hgap : 0 < |2 * Real.pi * (k : ℝ) + θ|)
    (hθ' : ‖θ'‖ ≤ |2 * Real.pi * (k : ℝ) + θ| / 2)
    (hden : 0 < ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    ‖((s : ℂ) * θ') / ((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ') *
        (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x))‖ ≤
      (2 * ‖θ'‖ / ((|2 * Real.pi * (k : ℝ) + θ| / 2) *
        ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖)) * |s| := by
  rw [mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm |s|]
  exact mul_le_mul_of_nonneg_right (norm_theta_div_phi_den_le hs hgap hθ' hden) (abs_nonneg s)

private lemma resonant_gap_ge_two_pi {θ : ℝ} {k₀ k : ℤ}
    (hθ : 2 * Real.pi * (k₀ : ℝ) + θ = 0) (hk : k ≠ k₀) :
    2 * Real.pi ≤ |2 * Real.pi * (k : ℝ) + θ| := by
  have hdiff : 2 * Real.pi * (k : ℝ) + θ = 2 * Real.pi * ((k - k₀ : ℤ) : ℝ) := by
    push_cast; linarith
  have hk1 : (1 : ℝ) ≤ |((k - k₀ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
  rw [hdiff, abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.pi_pos]

/-- Small-$s$ Lipschitz bound for `bismutGoettePhiSeries` when $\theta \notin 2\pi\mathbb{Z}$:
if $|2\pi k + \theta| \ge \delta > 0$, $\|\theta'\| \le \delta / 2$, and
$\|i(2\pi k + \theta + \theta') + x\| \ge \eta > 0$ for all $k \in \mathbb{Z}$, then
`bismutGoettePhiSeries s θ θ' x = O(s)` on `[-1, 1]`. -/
theorem norm_bismutGoettePhiSeries_le_mul_abs {θ : ℝ} {θ' x : ℂ} {δ η : ℝ}
    (hδ : 0 < δ) (hgap : ∀ k : ℤ, δ ≤ |2 * Real.pi * (k : ℝ) + θ|) (hθ' : ‖θ'‖ ≤ δ / 2)
    (hη : 0 < η)
    (hden : ∀ k : ℤ, η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    ∃ C ≥ 0, ∀ s ∈ Icc (-1 : ℝ) 1,
      ‖bismutGoettePhiSeries s θ θ' x‖ ≤ C * |s| := by
  let b : ℤ → ℝ := fun k ↦
    2 * ‖θ'‖ / ((|2 * Real.pi * (k : ℝ) + θ| / 2) *
      ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖)
  have hb_sum : Summable b := by
    simpa [b] using summable_inv_gap_mul_den θ θ' x (fun _ ↦ False) hη
      (fun k _ ↦ lt_of_lt_of_le hδ (hgap k)) (fun k _ ↦ hden k)
  refine ⟨∑' k : ℤ, b k, tsum_nonneg fun k ↦
    majorant_term_nonneg (lt_of_lt_of_le hδ (hgap k)) (lt_of_lt_of_le hη (hden k)), fun s hs ↦ ?_⟩
  rw [bismutGoettePhiSeries_def, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm (summable_bismutGoettePhiSeries_term s θ θ' x).norm).trans ?_
  refine Summable.tsum_le_tsum (fun k ↦ norm_phiSeries_term_le (abs_le.mpr hs)
    (lt_of_lt_of_le hδ (hgap k)) (by linarith [hgap k]) (lt_of_lt_of_le hη (hden k)))
    (summable_bismutGoettePhiSeries_term s θ θ' x).norm (hb_sum.mul_right |s|)

/-- Non-resonant small-$s$ limit: under the hypotheses of `norm_bismutGoettePhiSeries_le_mul_abs`,
`bismutGoettePhiSeries s θ θ' x → 0` as `s → 0`. -/
theorem tendsto_bismutGoettePhiSeries_zero_of_nonresonant {θ : ℝ} {θ' x : ℂ} {δ η : ℝ}
    (hδ : 0 < δ) (hgap : ∀ k : ℤ, δ ≤ |2 * Real.pi * (k : ℝ) + θ|) (hθ' : ‖θ'‖ ≤ δ / 2)
    (hη : 0 < η)
    (hden : ∀ k : ℤ, η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    Tendsto (fun s : ℝ ↦ bismutGoettePhiSeries s θ θ' x) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := norm_bismutGoettePhiSeries_le_mul_abs hδ hgap hθ' hη hden
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s : ℝ ↦ C * |s|) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    Continuous.tendsto' (by fun_prop) 0 0 (by simp)
  refine squeeze_zero'
    (Eventually.of_forall fun s : ℝ ↦ norm_nonneg (bismutGoettePhiSeries s θ θ' x - 0)) ?_ hlim
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with s hs using by simpa using hC s hs

/-- Resonant decomposition of `bismutGoettePhiSeries` when $\theta = -2\pi k_0 \in 2\pi\mathbb{Z}$
and $s \neq 0$, $\theta' \neq 0$: splitting off the resonant mode $k = k_0$ yields the
$s$-independent singular limit `(Complex.I * θ' + x)⁻¹` plus the regular $O(s)$ remainder. -/
theorem bismutGoettePhiSeries_sub_inv_of_resonant {s : ℝ} {θ : ℝ} {θ' x : ℂ} {k₀ : ℤ}
    (hθ : 2 * Real.pi * (k₀ : ℝ) + θ = 0) (hs : s ≠ 0) (hθ' : θ' ≠ 0) :
    bismutGoettePhiSeries s θ θ' x - 1 / (Complex.I * θ' + x) =
      ∑' k : ℤ,
        if k = k₀ then 0
        else ((s : ℂ) * θ') /
          ((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ') *
            (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x)) := by
  rw [bismutGoettePhiSeries_def,
    (summable_bismutGoettePhiSeries_term s θ θ' x).tsum_eq_add_tsum_ite k₀]
  have hθC : 2 * (π : ℂ) * (k₀ : ℂ) + (θ : ℂ) = 0 := by exact_mod_cast hθ
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hk0_term : ((s : ℂ) * θ') /
      ((2 * (π : ℂ) * (k₀ : ℂ) + (θ : ℂ) + (s : ℂ) * θ') *
        (Complex.I * (2 * (π : ℂ) * (k₀ : ℂ) + (θ : ℂ) + θ') + x)) =
      1 / (Complex.I * θ' + x) := by
    rw [hθC, zero_add, zero_add]
    by_cases hden : Complex.I * θ' + x = 0
    · simp [hden]
    · field_simp [hsC, hθ', hden]
  rw [hk0_term, add_sub_cancel_left]

/-- Resonant small-$s$ $O(s)$ remainder bound: when $\theta = -2\pi k_0 \in 2\pi\mathbb{Z}$,
$\theta' \neq 0$, $\|\theta'\| \le \pi$, and $\|i(2\pi k + \theta + \theta') + x\| \ge \eta > 0$
for all $k \neq k_0$, the difference `bismutGoettePhiSeries s θ θ' x - 1 / (Complex.I * θ' + x)`
is $O(s)$ on `[-1, 1] \ {0}`. -/
theorem norm_bismutGoettePhiSeries_sub_inv_le_of_resonant
    {θ : ℝ} {θ' x : ℂ} {k₀ : ℤ} {η : ℝ}
    (hθ : 2 * Real.pi * (k₀ : ℝ) + θ = 0) (hθ'_ne : θ' ≠ 0) (hθ'_le : ‖θ'‖ ≤ Real.pi)
    (hη : 0 < η)
    (hden : ∀ k : ℤ, k ≠ k₀ →
      η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    ∃ C ≥ 0, ∀ s ∈ Icc (-1 : ℝ) 1, s ≠ 0 →
      ‖bismutGoettePhiSeries s θ θ' x - 1 / (Complex.I * θ' + x)‖ ≤ C * |s| := by
  have hgap : ∀ k : ℤ, k ≠ k₀ → 2 * Real.pi ≤ |2 * Real.pi * (k : ℝ) + θ| :=
    fun k hk ↦ resonant_gap_ge_two_pi hθ hk
  let b : ℤ → ℝ := fun k ↦
    if k = k₀ then 0
    else 2 * ‖θ'‖ / ((|2 * Real.pi * (k : ℝ) + θ| / 2) *
      ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖)
  have hb_sum : Summable b := summable_inv_gap_mul_den θ θ' x (fun k ↦ k = k₀) hη
    (fun k hk ↦ lt_of_lt_of_le Real.two_pi_pos (hgap k hk)) hden
  refine ⟨∑' k : ℤ, b k, tsum_nonneg fun k ↦ by
      dsimp only [b]; by_cases hk : k = k₀
      · simp [hk]
      · rw [ite_eq_right hk]
        exact majorant_term_nonneg (lt_of_lt_of_le Real.two_pi_pos (hgap k hk))
          (lt_of_lt_of_le hη (hden k hk)),
    fun s hs hs0 ↦ ?_⟩
  rw [bismutGoettePhiSeries_sub_inv_of_resonant hθ hs0 hθ'_ne, ← tsum_mul_right]
  have hterm_sum : Summable fun k : ℤ ↦
      if k = k₀ then (0 : ℂ)
      else ((s : ℂ) * θ') / ((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ') *
        (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x)) :=
    Summable.of_norm_bounded (summable_bismutGoettePhiSeries_term s θ θ' x).norm fun k ↦ by
      split_ifs
      · rw [norm_zero]; exact norm_nonneg _
      · exact le_rfl
  refine (norm_tsum_le_tsum_norm hterm_sum.norm).trans ?_
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hterm_sum.norm (hb_sum.mul_right |s|)
  dsimp only [b]; by_cases hk : k = k₀
  · simp [hk]
  · rw [ite_eq_right hk, ite_eq_right hk]
    exact norm_phiSeries_term_le (abs_le.mpr hs)
      (lt_of_lt_of_le Real.two_pi_pos (hgap k hk)) (by linarith [hgap k hk])
      (lt_of_lt_of_le hη (hden k hk))

/-- Resonant small-$s$ limit: under the hypotheses of
`norm_bismutGoettePhiSeries_sub_inv_le_of_resonant`,
`bismutGoettePhiSeries s θ θ' x → 1 / (Complex.I * θ' + x)` as `s → 0` in `ℝ \ {0}`. -/
theorem tendsto_bismutGoettePhiSeries_resonant {θ : ℝ} {θ' x : ℂ} {k₀ : ℤ} {η : ℝ}
    (hθ : 2 * Real.pi * (k₀ : ℝ) + θ = 0) (hθ'_ne : θ' ≠ 0) (hθ'_le : ‖θ'‖ ≤ Real.pi)
    (hη : 0 < η)
    (hden : ∀ k : ℤ, k ≠ k₀ →
      η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    Tendsto (fun s : ℝ ↦ bismutGoettePhiSeries s θ θ' x)
      (𝓝[≠] 0) (𝓝 (1 / (Complex.I * θ' + x))) := by
  obtain ⟨C, _, hC⟩ :=
    norm_bismutGoettePhiSeries_sub_inv_le_of_resonant hθ hθ'_ne hθ'_le hη hden
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s : ℝ ↦ C * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun s : ℝ ↦
    norm_nonneg (bismutGoettePhiSeries s θ θ' x - 1 / (Complex.I * θ' + x))) ?_ hlim
  filter_upwards [nhdsWithin_le_nhds
      (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)),
    self_mem_nhdsWithin] with s hs hs0 using hC s hs hs0

private lemma mem_integerComplement_of_mul_add_ne_zero {c w : ℂ} (hc : c ≠ 0)
    (hne : ∀ k : ℤ, c * (k : ℂ) + w ≠ 0) : w / c ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  refine hne (-n) ?_
  have hn' := (div_eq_iff hc).mp hn.symm
  push_cast; linear_combination hn'

/-- Resonant small-$s$ limit for the closed-form cotangent interpolant `bismutGoettePhi`: under the
hypotheses of `tendsto_bismutGoettePhiSeries_resonant` together with `Complex.I * θ' + x ≠ 0`,
`bismutGoettePhi s θ θ' x → 1 / (Complex.I * θ' + x)` as `s → 0` in `ℝ \ {0}`. -/
theorem tendsto_bismutGoettePhi_resonant {θ : ℝ} {θ' x : ℂ} {k₀ : ℤ} {η : ℝ}
    (hθ : 2 * Real.pi * (k₀ : ℝ) + θ = 0) (hθ'_ne : θ' ≠ 0)
    (hθ'_le : ‖θ'‖ ≤ Real.pi) (hden₀ : Complex.I * θ' + x ≠ 0) (hη : 0 < η)
    (hden : ∀ k : ℤ, k ≠ k₀ →
      η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    Tendsto (fun s : ℝ ↦ bismutGoettePhi s θ θ' x)
      (𝓝[≠] 0) (𝓝 (1 / (Complex.I * θ' + x))) := by
  have hgap : ∀ k : ℤ, k ≠ k₀ → 2 * Real.pi ≤ |2 * Real.pi * (k : ℝ) + θ| :=
    fun k hk ↦ resonant_gap_ge_two_pi hθ hk
  have hθC : 2 * (π : ℂ) * (k₀ : ℂ) + (θ : ℂ) = 0 := by exact_mod_cast hθ
  have h2pi : 2 * (π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hden₀_pos : 0 < ‖Complex.I * θ' + x‖ := norm_pos_iff.mpr hden₀
  let r : ℝ := min 1 (‖Complex.I * θ' + x‖ / (‖θ'‖ + 1))
  have hr_pos : 0 < r := lt_min one_pos (div_pos hden₀_pos (by positivity))
  refine (tendsto_bismutGoettePhiSeries_resonant hθ hθ'_ne hθ'_le hη hden).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr_pos),
    self_mem_nhdsWithin] with s hs hs0
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  have hs_le1 : |s| ≤ 1 := (hs.le).trans (min_le_left _ _)
  have hs_den : (1 - (s : ℂ)) * Complex.I * θ' + x ≠ 0 := by
    have hlt : ‖(s : ℂ) * Complex.I * θ'‖ < ‖Complex.I * θ' + x‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have h1 : |s| < ‖Complex.I * θ' + x‖ / (‖θ'‖ + 1) :=
        lt_of_lt_of_le hs (min_le_right _ _)
      have h2 : |s| * (‖θ'‖ + 1) < ‖Complex.I * θ' + x‖ :=
        (lt_div_iff₀ (by positivity)).mp h1
      nlinarith [abs_nonneg s]
    have htr := norm_sub_norm_le (Complex.I * θ' + x) ((s : ℂ) * Complex.I * θ')
    rw [show (Complex.I * θ' + x) - (s : ℂ) * Complex.I * θ' =
        (1 - (s : ℂ)) * Complex.I * θ' + x by ring] at htr
    exact norm_pos_iff.mp (by linarith)
  refine (bismutGoettePhi_eq_bismutGoettePhiSeries
    (mem_integerComplement_of_mul_add_ne_zero h2pi fun k ↦ ?_)
    (mem_integerComplement_of_mul_add_ne_zero (mul_ne_zero h2pi Complex.I_ne_zero) fun k ↦ ?_)
    hs_den).symm
  · rw [← add_assoc]; by_cases hk : k = k₀
    · rw [hk, hθC, zero_add]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0) hθ'_ne
    · have h1 := half_gap_le_norm_two_pi_shift (k := k) (θ := θ) (θ' := θ')
        hs_le1 (by linarith [hgap k hk])
      exact norm_pos_iff.mp (by linarith [hgap k hk, Real.pi_pos])
  · rw [show 2 * (π : ℂ) * Complex.I * (k : ℂ) + (Complex.I * ((θ : ℂ) + θ') + x) =
      Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x by ring]
    by_cases hk : k = k₀
    · rw [hk, hθC, zero_add]; exact hden₀
    · exact norm_pos_iff.mp (lt_of_lt_of_le hη (hden k hk))

private lemma exists_pos_norm_two_pi_I_mul_add_ge {x : ℂ}
    (hx : x / (2 * (π : ℂ) * Complex.I) ∈ Complex.integerComplement) :
    ∃ η : ℝ, 0 < η ∧
      ∀ m : ℤ, 2 * η ≤ ‖2 * (π : ℂ) * Complex.I * (m : ℂ) + x‖ := by
  have h2piI : 2 * (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hne : ∀ m : ℤ, 2 * (π : ℂ) * Complex.I * (m : ℂ) + x ≠ 0 := fun m ↦ by
    have h1 := Complex.integerComplement_add_ne_zero hx m
    have h2 : 2 * (π : ℂ) * Complex.I * (x / (2 * (π : ℂ) * Complex.I) + (m : ℂ)) =
        2 * (π : ℂ) * Complex.I * (m : ℂ) + x := by field_simp [h2piI]; ring
    rw [← h2]; exact mul_ne_zero h2piI h1
  let N : ℕ := Nat.ceil (‖x‖ + 1)
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hS : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let f : ℤ → ℝ := fun m ↦ ‖2 * (π : ℂ) * Complex.I * (m : ℂ) + x‖
  let m₀ : ℝ := S.inf' hS f
  have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff hS).mpr fun m _ ↦ norm_pos_iff.mpr (hne m)
  refine ⟨min (1 / 2) (m₀ / 2), lt_min (by norm_num) (half_pos hm₀_pos), fun m ↦ ?_⟩
  by_cases hm : m ∈ S
  · have hle : m₀ ≤ f m := Finset.inf'_le f hm
    have hmin : min (1 / 2) (m₀ / 2) ≤ m₀ / 2 := min_le_right _ _
    dsimp only [f] at hle; linarith
  · rw [Finset.mem_Icc] at hm
    have hN_lt : (N : ℝ) < |(m : ℝ)| := by
      by_cases hneg : m < -(N : ℤ)
      · have h1 : (m : ℝ) < -(N : ℝ) := by exact_mod_cast hneg
        rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) N])]; linarith
      · have hpos : (N : ℤ) < m := by omega
        have h1 : (N : ℝ) < (m : ℝ) := by exact_mod_cast hpos
        rw [abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])]; exact h1
    have hx_le : ‖x‖ + 1 ≤ (N : ℝ) := Nat.le_ceil _
    have htr := norm_sub_norm_le (2 * (π : ℂ) * Complex.I * (m : ℂ)) (-x)
    rw [sub_neg_eq_add, norm_neg,
      show ‖2 * (π : ℂ) * Complex.I * (m : ℂ)‖ = 2 * Real.pi * |(m : ℝ)| by
        simp [abs_of_pos Real.pi_pos, mul_assoc]] at htr
    have hmin : min (1 / 2) (m₀ / 2) ≤ 1 / 2 := min_le_left _ _
    nlinarith [Real.two_le_pi, norm_nonneg x]

private lemma summable_resonant_theta'_majorant {θ : ℝ} {x : ℂ} {k₀ : ℤ} {s : ℝ}
    (hθ : 2 * Real.pi * (k₀ : ℝ) + θ = 0)
    (hx : x / (2 * (π : ℂ) * Complex.I) ∈ Complex.integerComplement) :
    Summable fun k : ℤ ↦
      if k = k₀ then (0 : ℝ)
      else 4 * |s| / (|2 * Real.pi * (k : ℝ) + θ| *
        ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x‖) := by
  obtain ⟨η, hη, hη_ge⟩ := exists_pos_norm_two_pi_I_mul_add_ge hx
  have hθC : 2 * (π : ℂ) * (k₀ : ℂ) + (θ : ℂ) = 0 := by exact_mod_cast hθ
  have hden_ge : ∀ k : ℤ,
      2 * η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x‖ := fun k ↦ by
    have heq : Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x =
        2 * (π : ℂ) * Complex.I * ((k - k₀ : ℤ) : ℂ) + x := by
      push_cast; linear_combination Complex.I * hθC
    rw [heq]; exact hη_ge (k - k₀)
  refine Summable.of_norm_bounded_eventually (Complex.summable_const_div_int_sq (16 * |s|)) ?_
  rw [Int.cofinite_eq]
  let M : ℝ := max 1 (max |θ| (2 * ‖Complex.I * (θ : ℂ) + x‖))
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine (Complex.eventually_abs_int_ge hM0).mono fun k hk ↦ ?_
  by_cases hk0 : k = k₀
  · simp only [hk0, ↓reduceIte, norm_zero]; positivity
  · simp only [hk0, ↓reduceIte]
    have hgap := resonant_gap_ge_two_pi hθ hk0
    have hden_pos : 0 < ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x‖ :=
      lt_of_lt_of_le (by linarith) (hden_ge k)
    rw [Real.norm_of_nonneg (by positivity)]
    have hak_ge := abs_int_le_two_pi_add ((le_max_of_le_right (le_max_left _ _)).trans hk)
    have hq_ge :
        |(k : ℝ)| / 4 ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x‖ := by
      simpa only [add_zero] using
        quarter_abs_int_le_norm_den (θ := θ) (θ' := 0) (x := x) (k := k)
          (by simpa only [add_zero] using (le_max_of_le_right (le_max_right _ _)).trans hk)
    have hk_pos : 0 < |(k : ℝ)| := lt_of_lt_of_le hM0 hk
    have hprod_ge : |(k : ℝ)| * (|(k : ℝ)| / 4) ≤
        |2 * Real.pi * (k : ℝ) + θ| *
          ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x‖ :=
      mul_le_mul hak_ge hq_ge (by positivity) (by positivity)
    calc 4 * |s| / (|2 * Real.pi * (k : ℝ) + θ| *
            ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x‖)
        ≤ 4 * |s| / (|(k : ℝ)| * (|(k : ℝ)| / 4)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge
      _ = (16 * |s|) / (k : ℝ) ^ 2 := by rw [← sq_abs]; ring

/-- Resonant removable-singularity limit for `bismutGoettePhiSeries` as $\theta' \to 0$:
when $\theta = -2\pi k_0 \in 2\pi\mathbb{Z}$, $s \neq 0$, and $x / (2\pi i) \notin \mathbb{Z}$,
the indeterminate form at $\theta' = 0$ has punctured limit $1 / x$, i.e.,
`bismutGoettePhiSeries s θ θ' x → 1 / x` as `θ' → 0` in `ℂ \ {0}`. -/
theorem tendsto_bismutGoettePhiSeries_theta'_zero_of_resonant
    {s : ℝ} {θ : ℝ} {x : ℂ} {k₀ : ℤ}
    (hθ : 2 * Real.pi * (k₀ : ℝ) + θ = 0) (hs : s ≠ 0)
    (hx : x / (2 * (π : ℂ) * Complex.I) ∈ Complex.integerComplement) :
    Tendsto (fun θ' : ℂ ↦ bismutGoettePhiSeries s θ θ' x) (𝓝[≠] 0) (𝓝 (1 / x)) := by
  obtain ⟨η, hη, hη_ge⟩ := exists_pos_norm_two_pi_I_mul_add_ge hx
  have hθC : 2 * (π : ℂ) * (k₀ : ℂ) + (θ : ℂ) = 0 := by exact_mod_cast hθ
  have hden_ge : ∀ k : ℤ,
      2 * η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x‖ := fun k ↦ by
    have heq : Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x =
        2 * (π : ℂ) * Complex.I * ((k - k₀ : ℤ) : ℂ) + x := by
      push_cast; linear_combination Complex.I * hθC
    rw [heq]; exact hη_ge (k - k₀)
  have hx0 : x ≠ 0 := by
    have h := hη_ge 0
    simp only [Int.cast_zero, mul_zero, zero_add] at h
    exact norm_pos_iff.mp (by linarith)
  let b : ℤ → ℝ := fun k ↦
    if k = k₀ then 0
    else 4 * |s| / (|2 * Real.pi * (k : ℝ) + θ| *
      ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x‖)
  have hb_sum : Summable b := summable_resonant_theta'_majorant hθ hx
  let r : ℝ := min (Real.pi / |s|) η
  have hr_pos : 0 < r := lt_min (div_pos Real.pi_pos (abs_pos.mpr hs)) hη
  have hrem :
      Tendsto (fun θ' : ℂ ↦ bismutGoettePhiSeries s θ θ' x - 1 / (Complex.I * θ' + x))
        (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun θ' : ℂ ↦ (∑' k : ℤ, b k) * ‖θ'‖)
        (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℝ)) :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun θ' : ℂ ↦
      norm_nonneg (bismutGoettePhiSeries s θ θ' x - 1 / (Complex.I * θ' + x) - 0)) ?_ hlim
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr_pos),
      self_mem_nhdsWithin] with θ' hθ'_ball hθ'_ne
    rw [Metric.mem_ball, dist_zero_right] at hθ'_ball
    rw [sub_zero, bismutGoettePhiSeries_sub_inv_of_resonant hθ hs hθ'_ne, ← tsum_mul_right]
    have hterm_sum : Summable fun k : ℤ ↦
        if k = k₀ then (0 : ℂ)
        else ((s : ℂ) * θ') / ((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ') *
          (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x)) :=
      Summable.of_norm_bounded (summable_bismutGoettePhiSeries_term s θ θ' x).norm fun k ↦ by
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl
    refine (norm_tsum_le_tsum_norm hterm_sum.norm).trans ?_
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hterm_sum.norm (hb_sum.mul_right ‖θ'‖)
    dsimp only [b]; by_cases hk : k = k₀
    · simp [hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
      have hgap := resonant_gap_ge_two_pi hθ hk
      have hsθ' : |s| * ‖θ'‖ ≤ Real.pi := by
        have h1 : ‖θ'‖ ≤ Real.pi / |s| := hθ'_ball.le.trans (min_le_left _ _)
        exact (le_div_iff₀' (abs_pos.mpr hs)).mp h1
      have h1 : |2 * Real.pi * (k : ℝ) + θ| / 2 ≤
          ‖2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ'‖ := by
        rw [two_pi_mul_add_eq_ofReal]
        have htr := norm_sub_norm_le
          ((2 * Real.pi * (k : ℝ) + θ : ℝ) : ℂ) (-((s : ℂ) * θ'))
        rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs] at htr
        linarith
      have h2 : ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x‖ / 2 ≤
          ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖ := by
        have hθ'_le_η : ‖θ'‖ ≤ η := hθ'_ball.le.trans (min_le_right _ _)
        have htr := norm_sub_norm_le
          (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x) (-(Complex.I * θ'))
        rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_I, one_mul,
          show Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x + Complex.I * θ' =
            Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x by ring] at htr
        linarith [hden_ge k]
      have hden_pos : 0 < ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x‖ :=
        lt_of_lt_of_le (by linarith) (hden_ge k)
      have hgap_pos : 0 < |2 * Real.pi * (k : ℝ) + θ| := lt_of_lt_of_le Real.two_pi_pos hgap
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |s| * ‖θ'‖ /
            (‖2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ'‖ *
              ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖)
          ≤ |s| * ‖θ'‖ /
              ((|2 * Real.pi * (k : ℝ) + θ| / 2) *
                (‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x‖ / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul h1 h2 (by positivity) (by positivity))
        _ = 4 * |s| / (|2 * Real.pi * (k : ℝ) + θ| *
              ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x‖) * ‖θ'‖ := by
          ring
  have hmain :
      Tendsto (fun θ' : ℂ ↦ 1 / (Complex.I * θ' + x)) (𝓝[≠] 0) (𝓝 (1 / x)) := by
    have hcont : ContinuousAt (fun θ' : ℂ ↦ 1 / (Complex.I * θ' + x)) 0 := by
      have hne0 : Complex.I * (0 : ℂ) + x ≠ 0 := by simpa using hx0
      fun_prop (disch := exact hne0)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa using hrem.add hmain

/-- Resonant removable-singularity limit for the closed-form cotangent interpolant
`bismutGoettePhi` as $\theta' \to 0$: when $\theta = -2\pi k_0 \in 2\pi\mathbb{Z}$, $s \neq 0$,
and $x / (2\pi i) \notin \mathbb{Z}$, `bismutGoettePhi s θ θ' x → 1 / x` as `θ' → 0` in
`ℂ \ {0}`. -/
theorem tendsto_bismutGoettePhi_theta'_zero_of_resonant
    {s : ℝ} {θ : ℝ} {x : ℂ} {k₀ : ℤ}
    (hθ : 2 * Real.pi * (k₀ : ℝ) + θ = 0) (hs : s ≠ 0)
    (hx : x / (2 * (π : ℂ) * Complex.I) ∈ Complex.integerComplement) :
    Tendsto (fun θ' : ℂ ↦ bismutGoettePhi s θ θ' x) (𝓝[≠] 0) (𝓝 (1 / x)) := by
  obtain ⟨η, hη, hη_ge⟩ := exists_pos_norm_two_pi_I_mul_add_ge hx
  have hθC : 2 * (π : ℂ) * (k₀ : ℂ) + (θ : ℂ) = 0 := by exact_mod_cast hθ
  have h2pi : 2 * (π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hden_ge : ∀ k : ℤ,
      2 * η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x‖ := fun k ↦ by
    have heq : Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x =
        2 * (π : ℂ) * Complex.I * ((k - k₀ : ℤ) : ℂ) + x := by
      push_cast; linear_combination Complex.I * hθC
    rw [heq]; exact hη_ge (k - k₀)
  have hx_pos : 0 < ‖x‖ := by
    have h := hη_ge 0
    simp only [Int.cast_zero, mul_zero, zero_add] at h
    linarith
  let r : ℝ := min (min (Real.pi / |s|) η) (‖x‖ / (|1 - s| + 1))
  have hr_pos : 0 < r :=
    lt_min (lt_min (div_pos Real.pi_pos (abs_pos.mpr hs)) hη) (div_pos hx_pos (by positivity))
  refine (tendsto_bismutGoettePhiSeries_theta'_zero_of_resonant hθ hs hx).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr_pos),
    self_mem_nhdsWithin] with θ' hθ'_ball hθ'_ne
  rw [Metric.mem_ball, dist_zero_right] at hθ'_ball
  have hden_s : (1 - (s : ℂ)) * Complex.I * θ' + x ≠ 0 := by
    have h1 : ‖θ'‖ < ‖x‖ / (|1 - s| + 1) := lt_of_lt_of_le hθ'_ball (min_le_right _ _)
    have h2 : |1 - s| * ‖θ'‖ < ‖x‖ := by
      have h3 : ‖θ'‖ * (|1 - s| + 1) < ‖x‖ := (lt_div_iff₀ (by positivity)).mp h1
      nlinarith [norm_nonneg θ']
    have htr := norm_sub_norm_le x (-((1 - (s : ℂ)) * Complex.I * θ'))
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one,
      show ‖1 - (s : ℂ)‖ = |1 - s| by
        rw [show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]] at htr
    exact norm_pos_iff.mp (by linarith)
  refine (bismutGoettePhi_eq_bismutGoettePhiSeries
    (mem_integerComplement_of_mul_add_ne_zero h2pi fun k ↦ ?_)
    (mem_integerComplement_of_mul_add_ne_zero (mul_ne_zero h2pi Complex.I_ne_zero) fun k ↦ ?_)
    hden_s).symm
  · rw [← add_assoc]; by_cases hk : k = k₀
    · rw [hk, hθC, zero_add]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) hθ'_ne
    · have hgap := resonant_gap_ge_two_pi hθ hk
      have hsθ' : |s| * ‖θ'‖ ≤ Real.pi := by
        have h1 : ‖θ'‖ ≤ Real.pi / |s| :=
          hθ'_ball.le.trans ((min_le_left _ _).trans (min_le_left _ _))
        exact (le_div_iff₀' (abs_pos.mpr hs)).mp h1
      rw [two_pi_mul_add_eq_ofReal]
      have htr := norm_sub_norm_le ((2 * Real.pi * (k : ℝ) + θ : ℝ) : ℂ) (-((s : ℂ) * θ'))
      rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs] at htr
      exact norm_pos_iff.mp (by linarith [Real.pi_pos])
  · rw [show 2 * (π : ℂ) * Complex.I * (k : ℂ) + (Complex.I * ((θ : ℂ) + θ') + x) =
      Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x by ring]
    have hθ'_le_η : ‖θ'‖ ≤ η :=
      hθ'_ball.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have htr := norm_sub_norm_le
      (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x) (-(Complex.I * θ'))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_I, one_mul,
      show Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)) + x + Complex.I * θ' =
        Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x by ring] at htr
    exact norm_pos_iff.mp (by linarith [hden_ge k])

/-- Concrete resonant removable-singularity evaluation at $\theta = 0$, $x = 1$: for every
$s \neq 0$, both `bismutGoettePhi s 0 θ' 1` and `bismutGoettePhiSeries s 0 θ' 1` converge to
$1 = (i \cdot 0 + 1)^{-1}$ as $\theta' \to 0$ in $\mathbb{C} \setminus \{0\}$. -/
theorem tendsto_bismutGoettePhi_zero_one_theta'_zero {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun θ' : ℂ ↦ bismutGoettePhi s 0 θ' 1) (𝓝[≠] 0) (𝓝 1) ∧
      Tendsto (fun θ' : ℂ ↦ bismutGoettePhiSeries s 0 θ' 1) (𝓝[≠] 0) (𝓝 1) := by
  have hx : (1 : ℂ) / (2 * (π : ℂ) * Complex.I) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    have hdiv : (1 : ℂ) / (2 * (π : ℂ) * Complex.I) =
        Complex.I * ((-(1 / (2 * Real.pi)) : ℝ) : ℂ) := by
      have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi_ne, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hdiv] at him
    simp only [Complex.intCast_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add] at him
    have hpos : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    linarith
  have hθ : 2 * Real.pi * ((0 : ℤ) : ℝ) + (0 : ℝ) = 0 := by simp
  refine ⟨by simpa using tendsto_bismutGoettePhi_theta'_zero_of_resonant hθ hs hx,
    by simpa using tendsto_bismutGoettePhiSeries_theta'_zero_of_resonant hθ hs hx⟩

private lemma integral_theta_div_add_eq_log {a : ℝ} {θ' B : ℂ}
    (ha : a ≠ 0) (hθ' : ‖θ'‖ < |a|) :
    ∫ s in (0 : ℝ)..1, θ' / (((a : ℂ) + (s : ℂ) * θ') * B) =
      Complex.log (1 + θ' / (a : ℂ)) / B := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hnorm_lt : ‖θ' / (a : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_lt_one (abs_pos.mpr ha)]; exact hθ'
  rw [Complex.log_eq_integral (Complex.mem_slitPlane_of_norm_lt_one hnorm_lt),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Complex.real_smul, show (a : ℂ) + (s : ℂ) * θ' =
      (a : ℂ) * (1 + (s : ℂ) * (θ' / (a : ℂ))) by field_simp [haC]]
  by_cases hB : B = 0
  · simp [hB]
  · by_cases hden : 1 + (s : ℂ) * (θ' / (a : ℂ)) = 0
    · rw [hden, mul_zero, zero_mul, div_zero, inv_zero, mul_zero, zero_div]
    · field_simp [haC, hB, hden]

private lemma integral_filtered_phiSeries_div_self (θ : ℝ) (θ' x : ℂ)
    (p : ℤ → Prop) [DecidablePred p] {δ η : ℝ}
    (hδ : 0 < δ) (hgap : ∀ k : ℤ, ¬ p k → δ ≤ |2 * Real.pi * (k : ℝ) + θ|)
    (hθ' : ‖θ'‖ ≤ δ / 2) (hη : 0 < η)
    (hden : ∀ k : ℤ, ¬ p k →
      η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    (∫ s in (0 : ℝ)..1,
      ∑' k : ℤ,
        if p k then (0 : ℂ)
        else θ' / ((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ') *
          (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x))) =
    ∑' k : ℤ,
      if p k then (0 : ℂ)
      else Complex.log (1 + θ' / (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ))) /
        (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x) := by
  let F : ℤ → ℝ → ℂ := fun k s ↦
    if p k then 0
    else θ' / ((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ') *
      (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x))
  let b : ℤ → ℝ := fun k ↦
    if p k then 0
    else 2 * ‖θ'‖ / ((|2 * Real.pi * (k : ℝ) + θ| / 2) *
      ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖)
  have hb_sum : Summable b := summable_inv_gap_mul_den θ θ' x p hη
    (fun k hk ↦ lt_of_lt_of_le hδ (hgap k hk)) hden
  have hF_cont : ∀ k : ℤ, ContinuousOn (F k) (uIcc 0 1) := fun k ↦ by
    dsimp only [F]; by_cases hk : p k
    · simp only [hk, ↓reduceIte]; exact continuousOn_const
    · simp only [hk, ↓reduceIte]; rw [uIcc_of_le zero_le_one]
      refine continuousOn_const.div (by fun_prop) fun s hs ↦ ?_
      have h1 := half_gap_le_norm_two_pi_shift (k := k) (θ := θ) (θ' := θ')
        (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) (by linarith [hgap k hk])
      exact mul_ne_zero (norm_pos_iff.mp (by linarith [hgap k hk]))
        (norm_pos_iff.mp (lt_of_lt_of_le hη (hden k hk)))
  have hF_bound : ∀ (k : ℤ) (s : ℝ), s ∈ uIoc (0 : ℝ) 1 → ‖F k s‖ ≤ b k := fun k s hs ↦ by
    rw [uIoc_of_le zero_le_one] at hs; dsimp only [F, b]
    by_cases hk : p k
    · simp [hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
      exact norm_theta_div_phi_den_le (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
        (lt_of_lt_of_le hδ (hgap k hk)) (by linarith [hgap k hk]) (lt_of_lt_of_le hη (hden k hk))
  have hhasSum : HasSum (fun k : ℤ ↦ ∫ s in (0 : ℝ)..1, F k s)
      (∫ s in (0 : ℝ)..1, ∑' k : ℤ, F k s) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ ↦ b k)
      (fun k ↦ (hF_cont k).aestronglyMeasurable measurableSet_uIcc |>.mono_measure
        (Measure.restrict_mono uIoc_subset_uIcc le_rfl))
      (fun k ↦ Eventually.of_forall (hF_bound k))
      (Eventually.of_forall fun _ _ ↦ hb_sum) intervalIntegrable_const
      (Eventually.of_forall fun s hs ↦
        (Summable.of_norm_bounded hb_sum fun k ↦ hF_bound k s hs).hasSum)
  rw [← hhasSum.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [F]; by_cases hk : p k
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hak_ne : 2 * Real.pi * (k : ℝ) + θ ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ (hgap k hk))
    rw [two_pi_mul_add_eq_ofReal, integral_theta_div_add_eq_log hak_ne (by linarith [hgap k hk])]

private lemma ae_one_sub_mul_I_add_ne_zero {θ' : ℂ} (hθ' : θ' ≠ 0) (x : ℂ) :
    ∀ᵐ s : ℝ ∂volume, (1 - (s : ℂ)) * Complex.I * θ' + x ≠ 0 := by
  have hsub : ({s : ℝ | (1 - (s : ℂ)) * Complex.I * θ' + x = 0}).Subsingleton := by
    intro s₁ hs₁ s₂ hs₂
    rw [mem_ofPred_eq] at hs₁ hs₂
    have hdiff : ((s₂ : ℂ) - (s₁ : ℂ)) * (Complex.I * θ') = 0 := by linear_combination hs₁ - hs₂
    exact Complex.ofReal_injective (sub_eq_zero.mp
      ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero Complex.I_ne_zero hθ'))).symm
  exact hsub.countable.ae_notMem volume

private lemma div_mul_self_cancel_aux {s : ℝ} (hs : s ≠ 0) (θ' D : ℂ) :
    ((s : ℂ) * θ' / D) / (s : ℂ) = θ' / D := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hs0, hD]

/-- Non-resonant Bismut–Goette integral identity for `bismutGoettePhiSeries`: when
$|2\pi k + \theta| \ge \delta > 0$, $\|\theta'\| \le \delta / 2$, and
$\|i(2\pi k + \theta + \theta') + x\| \ge \eta > 0$ for all $k \in \mathbb{Z}$,
$\int_0^1 \frac{\Phi_s^{\mathrm{ser}}(\theta, \theta', x)}{s}\,ds = I(\theta, \theta', x)$. -/
theorem integral_bismutGoettePhiSeries_div_self_of_nonresonant
    {θ : ℝ} {θ' x : ℂ} {δ η : ℝ}
    (hδ : 0 < δ) (hgap : ∀ k : ℤ, δ ≤ |2 * Real.pi * (k : ℝ) + θ|) (hθ' : ‖θ'‖ ≤ δ / 2)
    (hη : 0 < η)
    (hden : ∀ k : ℤ, η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    (∫ s in (0 : ℝ)..1, bismutGoettePhiSeries s θ θ' x / (s : ℂ)) =
      bismutGoetteIGenus θ θ' x := by
  have hae : ∀ᵐ s : ℝ ∂volume, s ∈ uIoc (0 : ℝ) 1 →
      bismutGoettePhiSeries s θ θ' x / (s : ℂ) =
        ∑' k : ℤ,
          if False then (0 : ℂ)
          else θ' / ((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ') *
            (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x)) := by
    filter_upwards with s hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [bismutGoettePhiSeries_def, ← tsum_div_const]
    exact tsum_congr fun k ↦ by simpa only [↓reduceIte] using div_mul_self_cancel_aux hs.1.ne' θ' _
  rw [intervalIntegral.integral_congr_ae hae,
    integral_filtered_phiSeries_div_self θ θ' x (fun _ ↦ False) hδ
      (fun k _ ↦ hgap k) hθ' hη (fun k _ ↦ hden k), bismutGoetteIGenus_def]
  exact tsum_congr fun k ↦ by simp [abs_pos.mp (lt_of_lt_of_le hδ (hgap k))]

/-- Non-resonant Bismut–Goette integral identity for the closed-form cotangent interpolant
`bismutGoettePhi`: under the hypotheses of
`integral_bismutGoettePhiSeries_div_self_of_nonresonant`,
$\int_0^1 \frac{\Phi_s(\theta, \theta', x)}{s}\,ds = I(\theta, \theta', x)$. -/
theorem integral_bismutGoettePhi_div_self_of_nonresonant
    {θ : ℝ} {θ' x : ℂ} {δ η : ℝ}
    (hδ : 0 < δ) (hgap : ∀ k : ℤ, δ ≤ |2 * Real.pi * (k : ℝ) + θ|) (hθ' : ‖θ'‖ ≤ δ / 2)
    (hη : 0 < η)
    (hden : ∀ k : ℤ, η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    (∫ s in (0 : ℝ)..1, bismutGoettePhi s θ θ' x / (s : ℂ)) =
      bismutGoetteIGenus θ θ' x := by
  by_cases hθ'0 : θ' = 0
  · subst hθ'0; simp
  have h2pi : 2 * (π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hae : ∀ᵐ s : ℝ ∂volume, s ∈ uIoc (0 : ℝ) 1 →
      bismutGoettePhi s θ θ' x / (s : ℂ) = bismutGoettePhiSeries s θ θ' x / (s : ℂ) := by
    filter_upwards [ae_one_sub_mul_I_add_ne_zero hθ'0 x] with s hs_ne hs
    rw [uIoc_of_le zero_le_one] at hs; congr 1
    refine bismutGoettePhi_eq_bismutGoettePhiSeries
      (mem_integerComplement_of_mul_add_ne_zero h2pi fun k ↦ ?_)
      (mem_integerComplement_of_mul_add_ne_zero (mul_ne_zero h2pi Complex.I_ne_zero) fun k ↦ ?_)
      hs_ne
    · have h1 := half_gap_le_norm_two_pi_shift (k := k) (θ := θ) (θ' := θ')
        (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) (by linarith [hgap k])
      rw [← add_assoc]; exact norm_pos_iff.mp (by linarith [hgap k])
    · rw [show 2 * (π : ℂ) * Complex.I * (k : ℂ) + (Complex.I * ((θ : ℂ) + θ') + x) =
        Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x by ring]
      exact norm_pos_iff.mp (lt_of_lt_of_le hη (hden k))
  rw [intervalIntegral.integral_congr_ae hae]
  exact integral_bismutGoettePhiSeries_div_self_of_nonresonant hδ hgap hθ' hη hden

/-- Resonant Bismut–Goette integral identity for `bismutGoettePhiSeries`: when
$\theta = -2\pi k_0 \in 2\pi\mathbb{Z}$, $\theta' \neq 0$, $\|\theta'\| \le \pi$, and
$\|i(2\pi k + \theta + \theta') + x\| \ge \eta > 0$ for all $k \neq k_0$,
$\int_0^1 \bigl(\Phi_s^{\mathrm{ser}}(\theta, \theta', x) - \frac{1}{i\theta' + x}\bigr)\frac{ds}{s}
= I(\theta, \theta', x)$. -/
theorem integral_bismutGoettePhiSeries_sub_inv_div_self_of_resonant
    {θ : ℝ} {θ' x : ℂ} {k₀ : ℤ} {η : ℝ}
    (hθ : 2 * Real.pi * (k₀ : ℝ) + θ = 0) (hθ'_ne : θ' ≠ 0) (hθ'_le : ‖θ'‖ ≤ Real.pi)
    (hη : 0 < η)
    (hden : ∀ k : ℤ, k ≠ k₀ →
      η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    (∫ s in (0 : ℝ)..1,
      (bismutGoettePhiSeries s θ θ' x - 1 / (Complex.I * θ' + x)) / (s : ℂ)) =
      bismutGoetteIGenus θ θ' x := by
  have hgap : ∀ k : ℤ, k ≠ k₀ → 2 * Real.pi ≤ |2 * Real.pi * (k : ℝ) + θ| :=
    fun k hk ↦ resonant_gap_ge_two_pi hθ hk
  have hae : ∀ᵐ s : ℝ ∂volume, s ∈ uIoc (0 : ℝ) 1 →
      (bismutGoettePhiSeries s θ θ' x - 1 / (Complex.I * θ' + x)) / (s : ℂ) =
        ∑' k : ℤ,
          if k = k₀ then (0 : ℂ)
          else θ' / ((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + (s : ℂ) * θ') *
            (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x)) := by
    filter_upwards with s hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [bismutGoettePhiSeries_sub_inv_of_resonant hθ hs.1.ne' hθ'_ne, ← tsum_div_const]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = k₀
    · simp [hk]
    · rw [ite_eq_right hk, ite_eq_right hk]; exact div_mul_self_cancel_aux hs.1.ne' θ' _
  rw [intervalIntegral.integral_congr_ae hae,
    integral_filtered_phiSeries_div_self θ θ' x (fun k ↦ k = k₀) Real.two_pi_pos hgap
      (by linarith) hη hden, bismutGoetteIGenus_def]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k = k₀
  · subst hk; simp [hθ]
  · simp [hk, abs_pos.mp (lt_of_lt_of_le Real.two_pi_pos (hgap k hk))]

/-- Resonant Bismut–Goette integral identity for the closed-form cotangent interpolant
`bismutGoettePhi`: when $\theta = -2\pi k_0 \in 2\pi\mathbb{Z}$, $\theta' \neq 0$,
$\|\theta'\| \le \pi$, $i\theta' + x \neq 0$, and
$\|i(2\pi k + \theta + \theta') + x\| \ge \eta > 0$ for all $k \neq k_0$,
$\int_0^1 \bigl(\Phi_s(\theta, \theta', x) - \frac{1}{i\theta' + x}\bigr)\frac{ds}{s}
= I(\theta, \theta', x)$. -/
theorem integral_bismutGoettePhi_sub_inv_div_self_of_resonant
    {θ : ℝ} {θ' x : ℂ} {k₀ : ℤ} {η : ℝ}
    (hθ : 2 * Real.pi * (k₀ : ℝ) + θ = 0) (hθ'_ne : θ' ≠ 0) (hθ'_le : ‖θ'‖ ≤ Real.pi)
    (hden₀ : Complex.I * θ' + x ≠ 0) (hη : 0 < η)
    (hden : ∀ k : ℤ, k ≠ k₀ →
      η ≤ ‖Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x‖) :
    (∫ s in (0 : ℝ)..1,
      (bismutGoettePhi s θ θ' x - 1 / (Complex.I * θ' + x)) / (s : ℂ)) =
      bismutGoetteIGenus θ θ' x := by
  have hgap : ∀ k : ℤ, k ≠ k₀ → 2 * Real.pi ≤ |2 * Real.pi * (k : ℝ) + θ| :=
    fun k hk ↦ resonant_gap_ge_two_pi hθ hk
  have hθC : 2 * (π : ℂ) * (k₀ : ℂ) + (θ : ℂ) = 0 := by exact_mod_cast hθ
  have h2pi : 2 * (π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hae : ∀ᵐ s : ℝ ∂volume, s ∈ uIoc (0 : ℝ) 1 →
      (bismutGoettePhi s θ θ' x - 1 / (Complex.I * θ' + x)) / (s : ℂ) =
        (bismutGoettePhiSeries s θ θ' x - 1 / (Complex.I * θ' + x)) / (s : ℂ) := by
    filter_upwards [ae_one_sub_mul_I_add_ne_zero hθ'_ne x] with s hs_ne hs
    rw [uIoc_of_le zero_le_one] at hs; congr 2
    refine bismutGoettePhi_eq_bismutGoettePhiSeries
      (mem_integerComplement_of_mul_add_ne_zero h2pi fun k ↦ ?_)
      (mem_integerComplement_of_mul_add_ne_zero (mul_ne_zero h2pi Complex.I_ne_zero) fun k ↦ ?_)
      hs_ne
    · rw [← add_assoc]; by_cases hk : k = k₀
      · rw [hk, hθC, zero_add]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.1.ne') hθ'_ne
      · have h1 := half_gap_le_norm_two_pi_shift (k := k) (θ := θ) (θ' := θ')
          (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) (by linarith [hgap k hk])
        exact norm_pos_iff.mp (by linarith [hgap k hk, Real.pi_pos])
    · rw [show 2 * (π : ℂ) * Complex.I * (k : ℂ) + (Complex.I * ((θ : ℂ) + θ') + x) =
        Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x by ring]
      by_cases hk : k = k₀
      · rw [hk, hθC, zero_add]; exact hden₀
      · exact norm_pos_iff.mp (lt_of_lt_of_le hη (hden k hk))
  rw [intervalIntegral.integral_congr_ae hae]
  exact integral_bismutGoettePhiSeries_sub_inv_div_self_of_resonant hθ hθ'_ne hθ'_le hη hden

/-! ### Complex differentiability of `bismutGoetteIGenus` near the origin -/

private lemma half_abs_le_norm_I_shift_add {a : ℝ} {θ' x : ℂ}
    (h : 2 * (‖θ'‖ + ‖x‖) ≤ |a|) :
    |a| / 2 ≤ ‖Complex.I * ((a : ℂ) + θ') + x‖ := by
  rw [show Complex.I * ((a : ℂ) + θ') + x = Complex.I * (a : ℂ) + (Complex.I * θ' + x) by ring]
  have htr := norm_sub_norm_le (Complex.I * (a : ℂ)) (-(Complex.I * θ' + x))
  rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs] at htr
  have htri2 := norm_add_le (Complex.I * θ') x
  rw [norm_mul, Complex.norm_I, one_mul] at htri2; linarith

private lemma norm_log_one_add_div_le_three_quarters {a : ℝ} (w : ℂ)
    (ha : 0 < |a|) (hw : 2 * ‖w‖ ≤ |a|) :
    ‖Complex.log (1 + w / (a : ℂ))‖ ≤ 3 / 4 := by
  have hquot_le : ‖w / (a : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ ha]; linarith
  exact (Complex.norm_log_one_add_half_le_self hquot_le).trans (by linarith)

/-- Termwise complex derivative of `θ' ↦ bismutGoetteIGenus θ θ' x` on `Metric.ball 0 r`
whenever every non-resonant mode satisfies `2 * (r + ‖x‖) ≤ |2 * π * k + θ|`. -/
theorem hasDerivAt_bismutGoetteIGenus_theta' {θ : ℝ} {x θ' : ℂ} {r : ℝ} (hr : 0 < r)
    (hx : ∀ k : ℤ, 2 * Real.pi * (k : ℝ) + θ ≠ 0 →
      2 * (r + ‖x‖) ≤ |2 * Real.pi * (k : ℝ) + θ|)
    (hθ' : θ' ∈ Metric.ball (0 : ℂ) r) :
    HasDerivAt (fun w : ℂ ↦ bismutGoetteIGenus θ w x)
      (∑' k : ℤ,
        if 2 * Real.pi * (k : ℝ) + θ = 0 then 0
        else
          (((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ')⁻¹) *
              (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x) -
            Complex.log (1 + θ' / (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ))) * Complex.I) /
            (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x) ^ 2) θ' := by
  have hgap : ∀ k : ℤ, 2 * Real.pi * (k : ℝ) + θ ≠ 0 → 2 * r ≤ |2 * Real.pi * (k : ℝ) + θ| :=
    fun k hk ↦ by linarith [hx k hk, norm_nonneg x]
  let g : ℤ → ℂ → ℂ := fun k w ↦
    if 2 * Real.pi * (k : ℝ) + θ = 0 then 0
    else Complex.log (1 + w / (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ))) /
      (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + w) + x)
  let g' : ℤ → ℂ → ℂ := fun k w ↦
    if 2 * Real.pi * (k : ℝ) + θ = 0 then 0
    else (((2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + w)⁻¹) *
        (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + w) + x) -
      Complex.log (1 + w / (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ))) * Complex.I) /
      (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + w) + x) ^ 2
  have hu_sum := summable_const_div_two_pi_add_sq θ (by positivity : (0 : ℝ) ≤ 7)
  have hg_deriv : ∀ k : ℤ, ∀ w ∈ Metric.ball (0 : ℂ) r, HasDerivAt (g k) (g' k w) w := by
    intro k w hw; rw [Metric.mem_ball, dist_zero_right] at hw; dsimp only [g, g']
    by_cases hak : 2 * Real.pi * (k : ℝ) + θ = 0
    · simp only [hak, ↓reduceIte]; exact hasDerivAt_const w 0
    · simp only [hak, ↓reduceIte]
      set a : ℝ := 2 * Real.pi * (k : ℝ) + θ
      have ha_eq := two_pi_mul_add_eq_ofReal θ k
      have ha_pos : 0 < |a| := abs_pos.mpr hak
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hak
      have hslit : 1 + w / (a : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_of_norm_lt_one (by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_lt_one ha_pos]
          linarith [hgap k hak])
      have hnum : HasDerivAt (fun z : ℂ ↦ Complex.log (1 + z / (a : ℂ))) ((a : ℂ) + w)⁻¹ w := by
        have h1 : HasDerivAt (fun z : ℂ ↦ 1 + z / (a : ℂ)) ((a : ℂ)⁻¹) w := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_id w).div_const (a : ℂ)).const_add 1
        refine ((Complex.hasDerivAt_log hslit).comp w h1).congr_deriv ?_
        have hsum_ne : (a : ℂ) + w ≠ 0 := fun h0 ↦
          Complex.slitPlane_ne_zero hslit (by field_simp [haC]; linear_combination h0)
        field_simp [haC, hsum_ne, Complex.slitPlane_ne_zero hslit]
      have hden : HasDerivAt (fun z : ℂ ↦ Complex.I * ((a : ℂ) + z) + x) Complex.I w := by
        simpa using (((hasDerivAt_id w).const_add (a : ℂ)).const_mul Complex.I).add_const x
      have hden_ge := half_abs_le_norm_I_shift_add (a := a) (θ' := w) (x := x)
        (by linarith [hx k hak])
      simpa only [ha_eq] using hnum.fun_div hden (norm_pos_iff.mp (by linarith))
  have hg'_bound : ∀ k : ℤ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖g' k w‖ ≤ if 2 * Real.pi * (k : ℝ) + θ = 0 then 0
        else 7 / |2 * Real.pi * (k : ℝ) + θ| ^ 2 := by
    intro k w hw; rw [Metric.mem_ball, dist_zero_right] at hw; dsimp only [g']
    by_cases hak : 2 * Real.pi * (k : ℝ) + θ = 0
    · simp [hak]
    · rw [ite_eq_right hak, ite_eq_right hak, two_pi_mul_add_eq_ofReal]
      set a : ℝ := 2 * Real.pi * (k : ℝ) + θ
      have ha_pos : 0 < |a| := abs_pos.mpr hak
      have ha1 : |a| / 2 ≤ ‖(a : ℂ) + w‖ := by
        have htr := norm_sub_norm_le (a : ℂ) (-w)
        rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs] at htr
        linarith [hgap k hak]
      have hden_ge := half_abs_le_norm_I_shift_add (a := a) (θ' := w) (x := x)
        (by linarith [hx k hak])
      have hlog_le := norm_log_one_add_div_le_three_quarters w ha_pos (by linarith [hgap k hak])
      set W : ℂ := Complex.I * ((a : ℂ) + w) + x
      have hW_pos : 0 < ‖W‖ := lt_of_lt_of_le (by linarith) hden_ge
      calc ‖(((a : ℂ) + w)⁻¹ * W - Complex.log (1 + w / (a : ℂ)) * Complex.I) / W ^ 2‖
          ≤ (‖((a : ℂ) + w)⁻¹ * W‖ +
              ‖Complex.log (1 + w / (a : ℂ)) * Complex.I‖) / ‖W‖ ^ 2 := by
            rw [norm_div, norm_pow]
            exact div_le_div_of_nonneg_right (norm_sub_le _ _) (sq_nonneg _)
        _ = ‖(a : ℂ) + w‖⁻¹ / ‖W‖ + ‖Complex.log (1 + w / (a : ℂ))‖ / ‖W‖ ^ 2 := by
            rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one, add_div]
            congr 1; field_simp [hW_pos.ne']
        _ ≤ (|a| / 2)⁻¹ / (|a| / 2) + (3 / 4) / (|a| / 2) ^ 2 :=
            add_le_add (div_le_div₀ (by positivity) (inv_anti₀ (by linarith) ha1)
              (by linarith) hden_ge) (div_le_div₀ (by positivity) hlog_le (pow_pos (by linarith) 2)
                (pow_le_pow_left₀ (by linarith) hden_ge 2))
        _ = 7 / |a| ^ 2 := by field_simp [ha_pos.ne']; ring
  exact hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg_deriv hg'_bound
    (Metric.mem_ball_self hr) (summable_bismutGoetteIGenus_term θ 0 x) hθ'

/-- Complex differentiability of `θ' ↦ bismutGoetteIGenus θ θ' x` on the open ball
`Metric.ball 0 r` whenever every non-resonant mode satisfies
`2 * (r + ‖x‖) ≤ |2 * π * k + θ|`. -/
theorem differentiableOn_bismutGoetteIGenus_theta' {θ : ℝ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hx : ∀ k : ℤ, 2 * Real.pi * (k : ℝ) + θ ≠ 0 →
      2 * (r + ‖x‖) ≤ |2 * Real.pi * (k : ℝ) + θ|) :
    DifferentiableOn ℂ (fun w : ℂ ↦ bismutGoetteIGenus θ w x) (Metric.ball 0 r) :=
  fun _ hw ↦
    (hasDerivAt_bismutGoetteIGenus_theta' hr hx hw).differentiableAt.differentiableWithinAt

/-- Complex differentiability of `x ↦ bismutGoetteIGenus θ θ' x` on the open ball
`Metric.ball 0 r` whenever every non-resonant mode satisfies
`2 * (‖θ'‖ + r) ≤ |2 * π * k + θ|`. -/
theorem differentiableOn_bismutGoetteIGenus_right {θ : ℝ} {θ' : ℂ} {r : ℝ} (hr : 0 < r)
    (hgap : ∀ k : ℤ, 2 * Real.pi * (k : ℝ) + θ ≠ 0 →
      2 * (‖θ'‖ + r) ≤ |2 * Real.pi * (k : ℝ) + θ|) :
    DifferentiableOn ℂ (fun x : ℂ ↦ bismutGoetteIGenus θ θ' x) (Metric.ball 0 r) := by
  let g : ℤ → ℂ → ℂ := fun k x ↦
    if 2 * Real.pi * (k : ℝ) + θ = 0 then 0
    else Complex.log (1 + θ' / (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ))) /
      (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x)
  let g' : ℤ → ℂ → ℂ := fun k x ↦
    if 2 * Real.pi * (k : ℝ) + θ = 0 then 0
    else -Complex.log (1 + θ' / (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ))) /
      (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x) ^ 2
  have hu_sum := summable_const_div_two_pi_add_sq θ (by positivity : (0 : ℝ) ≤ 3)
  have hg_deriv : ∀ k : ℤ, ∀ x ∈ Metric.ball (0 : ℂ) r, HasDerivAt (g k) (g' k x) x := by
    intro k x hx; rw [Metric.mem_ball, dist_zero_right] at hx; dsimp only [g, g']
    by_cases hak : 2 * Real.pi * (k : ℝ) + θ = 0
    · simp only [hak, ↓reduceIte]; exact hasDerivAt_const x 0
    · simp only [hak, ↓reduceIte]
      set a : ℝ := 2 * Real.pi * (k : ℝ) + θ
      set L : ℂ := Complex.log (1 + θ' / (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ)))
      have ha_pos : 0 < |a| := abs_pos.mpr hak
      have hden_ge := half_abs_le_norm_I_shift_add (a := a) (θ' := θ') (x := x)
        (by linarith [hgap k hak])
      have hden_ne : Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ') + x ≠ 0 := by
        rw [two_pi_mul_add_eq_ofReal]; exact norm_pos_iff.mp (by linarith)
      have hd := (hasDerivAt_const x L).fun_div
        ((hasDerivAt_id x).const_add (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (θ : ℂ) + θ'))) hden_ne
      refine hd.congr_deriv (by simp only [id_eq, zero_mul, zero_sub, mul_one])
  have hg'_bound : ∀ k : ℤ, ∀ x ∈ Metric.ball (0 : ℂ) r,
      ‖g' k x‖ ≤ if 2 * Real.pi * (k : ℝ) + θ = 0 then 0
        else 3 / |2 * Real.pi * (k : ℝ) + θ| ^ 2 := by
    intro k x hx; rw [Metric.mem_ball, dist_zero_right] at hx; dsimp only [g']
    by_cases hak : 2 * Real.pi * (k : ℝ) + θ = 0
    · simp [hak]
    · rw [ite_eq_right hak, ite_eq_right hak, two_pi_mul_add_eq_ofReal]
      set a : ℝ := 2 * Real.pi * (k : ℝ) + θ
      have ha_pos : 0 < |a| := abs_pos.mpr hak
      have hlog_le := norm_log_one_add_div_le_three_quarters θ' ha_pos (by linarith [hgap k hak])
      have hden_ge := half_abs_le_norm_I_shift_add (a := a) (θ' := θ') (x := x)
        (by linarith [hgap k hak])
      rw [norm_div, norm_neg, norm_pow]
      calc ‖Complex.log (1 + θ' / (a : ℂ))‖ / ‖Complex.I * ((a : ℂ) + θ') + x‖ ^ 2
          ≤ (3 / 4) / (|a| / 2) ^ 2 :=
            div_le_div₀ (by positivity) hlog_le (pow_pos (by linarith) 2)
              (pow_le_pow_left₀ (by linarith) hden_ge 2)
        _ = 3 / |a| ^ 2 := by field_simp [ha_pos.ne']; ring
  exact fun _ hx ↦ (hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg_deriv hg'_bound
    (Metric.mem_ball_self hr) (summable_bismutGoetteIGenus_term θ θ' 0) hx).differentiableAt
    |>.differentiableWithinAt

/-! ### Concrete `[Nontrivial]` evaluations and non-vacuity witnesses -/

/-- Explicit pole-free nontrivial evaluation of `bismutGoettePhi` and `bismutGoettePhiSeries`:
at $s = 1/2$, $\theta = \pi / 2$, $\theta' = \pi$, and $x = 0$, both hyperbolic cotangent
arguments $(\pi / 2) i$ and $(3\pi / 4) i$ avoid poles of $\coth$, $(1 - s) i \theta' + x =
(\pi / 2) i \neq 0$, and
$\Phi_{1/2}(\pi / 2, \pi, 0) = \Phi_{1/2}^{\mathrm{ser}}(\pi / 2, \pi, 0) = -i / 2 \neq 0$. -/
theorem bismutGoettePhi_half_pi_div_two_pi_zero :
    bismutGoettePhi (1 / 2) (Real.pi / 2) (Real.pi : ℂ) 0 = -Complex.I / 2 ∧
      bismutGoettePhiSeries (1 / 2) (Real.pi / 2) (Real.pi : ℂ) 0 = -Complex.I / 2 ∧
      bismutGoettePhi (1 / 2) (Real.pi / 2) (Real.pi : ℂ) 0 ≠ 0 := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg1 : (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) +
      ((1 / 2 : ℝ) : ℂ) * Complex.I * (Real.pi : ℂ)) / 2 =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have harg2 : (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ) + 0) / 2 =
      ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hcoth1 : Complex.coth (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = 0 := by
    rw [Complex.coth_def, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hcoth2 : Complex.coth (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.coth_mul_I, Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq2 : (Real.sqrt 2 / 2 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [show ((Real.sqrt 2 : ℂ) / 2) ≠ 0 by exact_mod_cast hsq2]
  have hval : bismutGoettePhi (1 / 2) (Real.pi / 2) (Real.pi : ℂ) 0 = -Complex.I / 2 := by
    rw [bismutGoettePhi_def, harg1, harg2, hcoth1, hcoth2]
    push_cast; field_simp [hpi_ne, Complex.I_ne_zero]; ring
  have hw₁ :
      (((Real.pi / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ)) / (2 * (π : ℂ)) ∈
        Complex.integerComplement := by
    rw [show (((Real.pi / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ)) /
        (2 * (π : ℂ)) = (1 / 2 : ℂ) by push_cast; field_simp [hpi_ne]; ring]
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    have hre' : (n : ℝ) = 1 / 2 := by
      simpa using hre
    have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (n : ℝ) = 1)
    omega
  have hw₂ : (Complex.I * (((Real.pi / 2 : ℝ) : ℂ) + (Real.pi : ℂ)) + 0) /
      (2 * (π : ℂ) * Complex.I) ∈ Complex.integerComplement := by
    rw [show (Complex.I * (((Real.pi / 2 : ℝ) : ℂ) + (Real.pi : ℂ)) + 0) /
        (2 * (π : ℂ) * Complex.I) = (3 / 4 : ℂ) by
      push_cast; field_simp [hpi_ne, Complex.I_ne_zero]; ring]
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    have hre' : (n : ℝ) = 3 / 4 := by
      simpa using hre
    have h4 : (4 * n : ℤ) = 3 := by exact_mod_cast (by linarith : (4 : ℝ) * (n : ℝ) = 3)
    omega
  have hden : (1 - ((1 / 2 : ℝ) : ℂ)) * Complex.I * (Real.pi : ℂ) + 0 ≠ 0 := by
    rw [add_zero]
    refine mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) hpi_ne
    norm_num
  have hser : bismutGoettePhiSeries (1 / 2) (Real.pi / 2) (Real.pi : ℂ) 0 = -Complex.I / 2 :=
    (bismutGoettePhi_eq_bismutGoettePhiSeries hw₁ hw₂ hden).symm.trans hval
  exact ⟨hval, hser, hval ▸ div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) two_ne_zero⟩

/-- Concrete nontrivial derivative witness for `bismutGoetteIGenus` at $(\theta, \theta', x) =
(\pi, 0, 0)$: `deriv (fun θ' : ℂ ↦ bismutGoetteIGenus π θ' 0) 0 ≠ 0`. -/
theorem deriv_bismutGoetteIGenus_pi_zero_ne_zero :
    deriv (fun θ' : ℂ ↦ bismutGoetteIGenus Real.pi θ' 0) 0 ≠ 0 := by
  have hgap : ∀ k : ℤ, Real.pi ≤ |2 * Real.pi * (k : ℝ) + Real.pi| := fun k ↦ by
    rw [show 2 * Real.pi * (k : ℝ) + Real.pi = Real.pi * (2 * (k : ℝ) + 1) by ring,
      abs_mul, abs_of_pos Real.pi_pos]
    have h1 : (1 : ℝ) ≤ |((2 * k + 1 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (by omega)
    push_cast at h1; nlinarith [Real.pi_pos]
  have hd := hasDerivAt_bismutGoetteIGenus_theta' (θ := Real.pi) (x := 0) (r := Real.pi / 2)
    (by positivity) (fun k _ ↦ by linarith [hgap k, norm_zero (E := ℂ)])
    (Metric.mem_ball_self (by positivity))
  rw [hd.deriv]
  let f : ℤ → ℝ := fun k ↦ 1 / (2 * Real.pi * (k : ℝ) + Real.pi) ^ 2
  have hf_sum : Summable f :=
    (summable_const_div_two_pi_add_sq Real.pi zero_le_one).congr fun k ↦ by
      have hne : 2 * Real.pi * (k : ℝ) + Real.pi ≠ 0 :=
        abs_pos.mp (lt_of_lt_of_le Real.pi_pos (hgap k))
      simp [f, hne, sq_abs]
  have htsum_pos : 0 < ∑' k : ℤ, f k :=
    hf_sum.tsum_pos (fun k ↦ by dsimp [f]; positivity) 0 (by dsimp [f]; positivity)
  have heq : (∑' k : ℤ,
      if 2 * Real.pi * (k : ℝ) + Real.pi = 0 then (0 : ℂ)
      else (((2 * (π : ℂ) * (k : ℂ) + (π : ℂ) + 0)⁻¹) *
          (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (π : ℂ) + 0) + 0) -
        Complex.log (1 + 0 / (2 * (π : ℂ) * (k : ℂ) + (π : ℂ))) * Complex.I) /
        (Complex.I * (2 * (π : ℂ) * (k : ℂ) + (π : ℂ) + 0) + 0) ^ 2) =
      (-Complex.I) * ((∑' k : ℤ, f k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hne : 2 * Real.pi * (k : ℝ) + Real.pi ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le Real.pi_pos (hgap k))
    rw [ite_eq_right hne, two_pi_mul_add_eq_ofReal]
    set a : ℝ := 2 * Real.pi * (k : ℝ) + Real.pi
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    simp only [add_zero, zero_div, Complex.log_one, zero_mul, sub_zero, f, a]
    push_cast; field_simp [haC, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  rw [heq]
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr htsum_pos.ne')

end AlgebraicTopology
