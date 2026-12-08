module

public import PaperLib.Analysis.HarmonicMapping.StableMapping
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Complex.UnivalentDistortion.DeBranges
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Coefficient Bounds for Stable Univalent Planar Harmonic Mappings

This module formalizes Hernández and Martín's sharp Taylor coefficient theorem for stable
harmonic univalent (SHU) mappings $f = h + \overline{g} \in \mathcal{S}^0_{\mathcal{H}}$
(`Complex.IsStableHarmonicUnivalent`), together with unconditional base cases ($n \le 2$),
radial Koebe sharpness, and hypothesis-sharpness counterexamples under standard Lean axioms.

## Main declarations

* `Complex.IsStableHarmonicUnivalent.taylorCoeff_norm_add_norm_le`,
  `Complex.IsStableHarmonicUnivalent.coeff_bounds`: `@[megatheorem_corollary]` forms of
  Hernández–Martín Theorem 8.1, proving
  $\big||a_n| - |b_n|\big| \le \max\{|a_n|, |b_n|\} \le |a_n| + |b_n| \le n$ for every
  $n \in \mathbb{N}$ via Theorem 3.1 (`Complex.IsStableHarmonicUnivalent.isSchlicht_add_smul`) and
  de Branges' theorem (`Complex.norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht`).
* `Complex.IsStableHarmonicUnivalent.taylorCoeff_norm_add_norm_le_of_le_two`,
  `Complex.IsStableHarmonicUnivalent.coeff_bounds_of_le_two`: unconditional base cases ($n \le 2$)
  proved under standard Lean axioms.
* `Complex.coeff_bounds_koebeFun`: exact sharpness of all inequalities in Hernández–Martín
  Theorem 8.1 at the Koebe function `Complex.koebeFun`, proved under standard Lean axioms.
* `Complex.not_isStableHarmonicUnivalent_add_three_mul_sq`,
  `Complex.not_isStableHarmonicUnivalent_two_mul_id`: hypothesis-sharpness counterexamples under
  standard Lean axioms.
-/

public section

namespace Complex

open Metric Set
open scoped ComplexConjugate Topology

private lemma exists_unit_norm_add_mul_eq_norm_add_norm (a b : ℂ) :
    ∃ lam : ℂ, ‖lam‖ = 1 ∧ ‖a + lam * b‖ = ‖a‖ + ‖b‖ := by
  by_cases ha : a = 0
  · exact ⟨1, norm_one, by simp [ha]⟩
  · by_cases hb : b = 0
    · exact ⟨1, norm_one, by simp [hb]⟩
    · refine ⟨(a / (‖a‖ : ℂ)) * ((‖b‖ : ℂ) / b), ?_, ?_⟩
      · have h1 : ‖a / (‖a‖ : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr ha)]
        have h2 : ‖(‖b‖ : ℂ) / b‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr hb)]
        rw [norm_mul, h1, h2, mul_one]
      · have ha0 : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
        have heq : a + ((a / (‖a‖ : ℂ)) * ((‖b‖ : ℂ) / b)) * b =
            ((1 + ‖b‖ / ‖a‖ : ℝ) : ℂ) * a := by
          push_cast
          field_simp [ha0, hb]
        rw [heq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖b‖ / ‖a‖)]
        have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
        field_simp [hna]

private lemma iteratedDeriv_add_const_mul_div_factorial {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (lam : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z ↦ h z + lam * g z) 0 / (n.factorial : ℂ) =
      iteratedDeriv n h 0 / (n.factorial : ℂ) +
        lam * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := by
  have hlin : iteratedDeriv n (fun z ↦ h z + lam * g z) 0 =
      iteratedDeriv n h 0 + lam * iteratedDeriv n g 0 := by
    have hadd : (fun z ↦ h z + lam * g z) = h + (fun z ↦ lam * g z) := rfl
    rw [hadd, iteratedDeriv_add (hh 0 (mem_ball_self one_pos)).contDiffAt
      ((analyticOnNhd_const.mul hg) 0 (mem_ball_self one_pos)).contDiffAt,
      iteratedDeriv_const_mul_field]
  rw [hlin]
  ring

/-! ### Hernández–Martín Theorem 8.1 via De Branges' Theorem -/

section DeBrangesCorollaries

/-- **Hernández–Martín Theorem 8.1 (coefficient sum bound):** for any stable harmonic univalent
map `f = h + \overline{g}` (`g 0 = 0`), the Taylor coefficients satisfy
`‖h^{(n)}(0) / n!‖ + ‖g^{(n)}(0) / n!‖ ≤ n` for all `n : ℕ`. -/
@[megatheorem_corollary]
theorem IsStableHarmonicUnivalent.taylorCoeff_norm_add_norm_le {f h g : ℂ → ℂ}
    (hf : IsStableHarmonicUnivalent f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) (n : ℕ) :
    ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ +
        ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ≤ n := by
  obtain ⟨lam, hlam, hnorm⟩ :=
    exists_unit_norm_add_mul_eq_norm_add_norm
      (iteratedDeriv n h 0 / (n.factorial : ℂ)) (iteratedDeriv n g 0 / (n.factorial : ℂ))
  have hsch := hf.isSchlicht_add_smul hh hg hg0 hfg hlam.le
  have hbd := hsch.norm_iteratedDeriv_zero_div_factorial_le n
  rw [iteratedDeriv_add_const_mul_div_factorial hh hg lam n, hnorm] at hbd
  exact hbd

/-- **Hernández–Martín Theorem 8.1 (full coefficient chain):** for any stable harmonic univalent
map `f = h + \overline{g}` (`g 0 = 0`), setting `a_n = h^{(n)}(0) / n!` and
`b_n = g^{(n)}(0) / n!`, we have
`|‖a_n‖ - ‖b_n‖| ≤ max ‖a_n‖ ‖b_n‖ ≤ ‖a_n‖ + ‖b_n‖ ≤ n`. -/
@[megatheorem_corollary]
theorem IsStableHarmonicUnivalent.coeff_bounds {f h g : ℂ → ℂ}
    (hf : IsStableHarmonicUnivalent f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) (n : ℕ) :
    let a := iteratedDeriv n h 0 / (n.factorial : ℂ)
    let b := iteratedDeriv n g 0 / (n.factorial : ℂ)
    |‖a‖ - ‖b‖| ≤ max ‖a‖ ‖b‖ ∧ max ‖a‖ ‖b‖ ≤ ‖a‖ + ‖b‖ ∧ ‖a‖ + ‖b‖ ≤ n := by
  intro a b
  have hsum := hf.taylorCoeff_norm_add_norm_le hh hg hg0 hfg n
  refine ⟨?_, ?_, hsum⟩
  · rw [abs_sub_le_iff]
    constructor <;> linarith [norm_nonneg a, norm_nonneg b, le_max_left ‖a‖ ‖b‖,
      le_max_right ‖a‖ ‖b‖]
  · exact max_le (le_add_of_nonneg_right (norm_nonneg b)) (le_add_of_nonneg_left (norm_nonneg a))

end DeBrangesCorollaries

/-! ### Unconditional base cases ($n \le 2$), Koebe sharpness, and counterexamples -/

section UnconditionalBaseCasesAndWitnesses

/-- Unconditional base cases `n ≤ 2` of Hernández–Martín Theorem 8.1 proved under standard Lean
axioms via Bieberbach's second-coefficient bound. -/
theorem IsStableHarmonicUnivalent.taylorCoeff_norm_add_norm_le_of_le_two {f h g : ℂ → ℂ}
    (hf : IsStableHarmonicUnivalent f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) {n : ℕ} (hn : n ≤ 2) :
    ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ +
        ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ≤ n := by
  obtain ⟨lam, hlam, hnorm⟩ :=
    exists_unit_norm_add_mul_eq_norm_add_norm
      (iteratedDeriv n h 0 / (n.factorial : ℂ)) (iteratedDeriv n g 0 / (n.factorial : ℂ))
  have hsch := hf.isSchlicht_add_smul hh hg hg0 hfg hlam.le
  have hbd := norm_iteratedDeriv_zero_div_factorial_le_of_le_two hsch hn
  rw [iteratedDeriv_add_const_mul_div_factorial hh hg lam n, hnorm] at hbd
  exact hbd

/-- Full unconditional coefficient chain for `n ≤ 2` under standard Lean axioms. -/
theorem IsStableHarmonicUnivalent.coeff_bounds_of_le_two {f h g : ℂ → ℂ}
    (hf : IsStableHarmonicUnivalent f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) {n : ℕ} (hn : n ≤ 2) :
    let a := iteratedDeriv n h 0 / (n.factorial : ℂ)
    let b := iteratedDeriv n g 0 / (n.factorial : ℂ)
    |‖a‖ - ‖b‖| ≤ max ‖a‖ ‖b‖ ∧ max ‖a‖ ‖b‖ ≤ ‖a‖ + ‖b‖ ∧ ‖a‖ + ‖b‖ ≤ n := by
  intro a b
  have hsum := hf.taylorCoeff_norm_add_norm_le_of_le_two hh hg hg0 hfg hn
  refine ⟨?_, ?_, hsum⟩
  · rw [abs_sub_le_iff]
    constructor <;> linarith [norm_nonneg a, norm_nonneg b, le_max_left ‖a‖ ‖b‖,
      le_max_right ‖a‖ ‖b‖]
  · exact max_le (le_add_of_nonneg_right (norm_nonneg b)) (le_add_of_nonneg_left (norm_nonneg a))

/-- Exact sharpness of Hernández–Martín Theorem 8.1: for the analytic Koebe function
`Complex.koebeFun` (with `g = 0`), every term in the coefficient chain equals `(n : ℝ)` for all
`n : ℕ`, proved unconditionally under standard Lean axioms. -/
theorem coeff_bounds_koebeFun (n : ℕ) :
    let a := iteratedDeriv n koebeFun 0 / (n.factorial : ℂ)
    let b := iteratedDeriv n (fun _ : ℂ ↦ (0 : ℂ)) 0 / (n.factorial : ℂ)
    |‖a‖ - ‖b‖| = n ∧ max ‖a‖ ‖b‖ = n ∧ ‖a‖ + ‖b‖ = n := by
  intro a b
  have hev : koebeFun =ᶠ[𝓝 (0 : ℂ)] rotatedKoebeFun 0 :=
    Filter.Eventually.of_forall fun z ↦ (rotatedKoebeFun_zero z).symm
  have ha : ‖a‖ = n := by
    dsimp [a]
    rw [hev.iteratedDeriv_eq n]
    exact norm_iteratedDeriv_rotatedKoebeFun_zero_div_factorial 0 n
  have hb : ‖b‖ = 0 := by simp [b]
  rw [ha, hb, sub_zero, abs_of_nonneg (Nat.cast_nonneg n), max_eq_left (Nat.cast_nonneg n),
    add_zero]
  exact ⟨rfl, rfl, rfl⟩

/-- Hypothesis-sharpness counterexample (univalence cannot be dropped): `z ↦ z + 3 * z ^ 2` is
normalized harmonic (`IsNormalizedHarmonic`), yet fails `IsStableHarmonicUnivalent` and violates
`|a_2| + |b_2| ≤ 2`, proved under standard Lean axioms. -/
theorem not_isStableHarmonicUnivalent_add_three_mul_sq :
    ¬ IsStableHarmonicUnivalent (fun z : ℂ ↦ z + 3 * z ^ 2) ∧
      IsNormalizedHarmonic (fun z : ℂ ↦ z + 3 * z ^ 2) ∧
      2 < ‖iteratedDeriv 2 (fun z : ℂ ↦ z + 3 * z ^ 2) 0 / ((2).factorial : ℂ)‖ +
        ‖iteratedDeriv 2 (fun _ : ℂ ↦ (0 : ℂ)) 0 / ((2).factorial : ℂ)‖ := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z + 3 * z ^ 2) (ball (0 : ℂ) 1) :=
    (differentiable_id.add ((differentiable_pow 2).const_mul 3)).differentiableOn
  have hderiv : deriv (fun z : ℂ ↦ z + 3 * z ^ 2) = fun z : ℂ ↦ 1 + 6 * z := by
    ext z
    have h : HasDerivAt (fun w : ℂ ↦ w + 3 * w ^ 2) (1 + 6 * z) z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id z).fun_add ((hasDerivAt_pow 2 z).const_mul 3)).congr_deriv
          (by ring : 1 + 3 * (2 * z ^ 1) = 1 + 6 * z)
    exact h.deriv
  have h2val : iteratedDeriv 2 (fun z : ℂ ↦ z + 3 * z ^ 2) 0 / ((2).factorial : ℂ) = 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
    have h2' : HasDerivAt (fun w : ℂ ↦ 1 + 6 * w) 6 (0 : ℂ) := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul 6).const_add 1
    rw [h2'.deriv]
    norm_num
  have hnorm : IsNormalizedHarmonic (fun z : ℂ ↦ z + 3 * z ^ 2) :=
    isNormalizedHarmonic_of_isNormalizedAnalytic
      (isNormalizedAnalytic_iff.mpr ⟨hdiff, by simp, by rw [hderiv]; norm_num⟩)
  have hb0 : ‖iteratedDeriv 2 (fun _ : ℂ ↦ (0 : ℂ)) 0 / ((2).factorial : ℂ)‖ = 0 := by simp
  refine ⟨?_, hnorm, by rw [h2val, hb0]; norm_num⟩
  intro hf
  have hsch := hf.isSchlicht_left (hdiff.analyticOnNhd isOpen_ball) analyticOnNhd_const rfl
    fun _ _ ↦ by simp
  have hle := norm_iteratedDeriv_zero_div_factorial_le_of_le_two hsch le_rfl
  rw [h2val] at hle
  norm_num at hle

/-- Hypothesis-sharpness counterexample (derivative normalization cannot be dropped):
`z ↦ 2 * z` is analytic, injective, and sense-preserving on `Metric.ball (0 : ℂ) 1` fixing `0`,
yet fails `IsStableHarmonicUnivalent` and violates `|a_1| + |b_1| ≤ 1`, proved under standard Lean
axioms. -/
theorem not_isStableHarmonicUnivalent_two_mul_id :
    ¬ IsStableHarmonicUnivalent (fun z : ℂ ↦ 2 * z) ∧
      Set.InjOn (fun z : ℂ ↦ 2 * z) (ball (0 : ℂ) 1) ∧
      IsSensePreservingOn (fun z : ℂ ↦ 2 * z) (ball (0 : ℂ) 1) ∧
      1 < ‖iteratedDeriv 1 (fun z : ℂ ↦ 2 * z) 0 / ((1).factorial : ℂ)‖ +
        ‖iteratedDeriv 1 (fun _ : ℂ ↦ (0 : ℂ)) 0 / ((1).factorial : ℂ)‖ := by
  have hd : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 (0 : ℂ) := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ 2 * z) (ball (0 : ℂ) 1) :=
    (differentiable_id.const_mul 2).differentiableOn
  have hsp : IsSensePreservingOn (fun z : ℂ ↦ 2 * z) (ball (0 : ℂ) 1) := by
    have hsp' := (isSensePreservingOn_add_conj_iff
      (fun z hz ↦ (hdiff z hz).differentiableAt (isOpen_ball.mem_nhds hz))
      (fun _ _ ↦ differentiableAt_const 0)).mpr fun z _ ↦ by
        have hd' : deriv (fun w : ℂ ↦ 2 * w) z = 2 := by simp
        simp [hd']
    intro z hz
    simpa using hsp' z hz
  have hb0 : ‖iteratedDeriv 1 (fun _ : ℂ ↦ (0 : ℂ)) 0 / ((1).factorial : ℂ)‖ = 0 := by simp
  refine ⟨?_, fun _ _ _ _ h ↦ mul_left_cancel₀ two_ne_zero h, hsp, ?_⟩
  · intro hf
    have hsch := hf.isSchlicht_left (hdiff.analyticOnNhd isOpen_ball) analyticOnNhd_const rfl
      fun _ _ ↦ by simp
    have h1 := hsch.deriv_zero
    rw [hd.deriv] at h1
    norm_num at h1
  · rw [iteratedDeriv_one, hd.deriv, hb0]
    norm_num

end UnconditionalBaseCasesAndWitnesses

end Complex
