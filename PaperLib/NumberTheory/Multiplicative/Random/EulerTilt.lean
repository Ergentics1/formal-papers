module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.NumberTheory.Multiplicative.Random.EulerProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Integration
import PaperLib.NumberTheory.Multiplicative.Random.Orthogonality

/-!
# Sobolev Inequality, Product Radon–Nikodym Tilting, and Finite-Prime Euler Products

Analytic and probabilistic tools for critical multiplicative chaos of Steinhaus and Rademacher
random multiplicative functions, proved completely under standard Lean axioms:

- 1D complex Sobolev inequality bounding pointwise $|g(t)|^2$ on $[a, b]$ by the $L^2$ averages
  of $g$ and $g'$ via the fundamental theorem of calculus;
- product Radon–Nikodym tilting preserving prime-coordinate independence;
- finite-prime-set Steinhaus and Rademacher Euler products, their derivatives with respect to the
  vertical shift $t$, and second-moment identities for the products.

## References

- A. J. Harper, *Moments of random multiplicative functions, I: Low moments, better than squareroot
  cancellation, and critical multiplicative chaos*, Forum of Mathematics, Pi **8** (2020), e1,
  DOI: `10.1017/fmp.2019.7`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory RandomMultiplicative Set
open scoped ENNReal NNReal Real

namespace PaperLib.RandomMultiplicative

/-! ### 1. 1D Complex Sobolev Inequality -/

/-- **1D complex Sobolev inequality:** for a $C^1$ complex function $g$ on $[a, b]$ with $a < b$,
every $t \in [a, b]$ satisfies
$$\|g(t)\|^2 \le \frac{2}{b - a} \int_a^b \|g(u)\|^2 \, du
  + (b - a) \int_a^b \|g'(u)\|^2 \, du.$$ -/
theorem sobolev_sq_le_intervalIntegral {g g' : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b)) (hg' : ContinuousOn g' (Set.Icc a b))
    (hderiv : ∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖g t‖ ^ 2 ≤ (2 / (b - a)) * (∫ u in a..b, ‖g u‖ ^ 2) +
      (b - a) * (∫ u in a..b, ‖g' u‖ ^ 2) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  let φ : ℝ → ℝ := fun u ↦ ‖g u‖ ^ 2
  let φ' : ℝ → ℝ := fun u ↦ 2 * ((g u).re * (g' u).re + (g u).im * (g' u).im)
  have hφ_eq : ∀ u, φ u = (g u).re ^ 2 + (g u).im ^ 2 := fun u ↦ by
    dsimp only [φ]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hφ_deriv : ∀ u ∈ Set.Icc a b, HasDerivAt φ (φ' u) u := fun u hu ↦ by
    have hre : HasDerivAt (fun x ↦ (g x).re) (g' u).re u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hderiv u hu)
    have him : HasDerivAt (fun x ↦ (g x).im) (g' u).im u :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hderiv u hu)
    have hsq := (hre.pow 2).add (him.pow 2)
    have hfun : ((fun x ↦ (g x).re) ^ 2 + (fun x ↦ (g x).im) ^ 2) = φ :=
      funext fun x ↦ (hφ_eq x).symm
    rw [hfun] at hsq
    convert hsq using 1
    dsimp only [φ']
    ring
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := hg.norm.pow 2
  have hφ'_cont : ContinuousOn φ' (Set.Icc a b) := by
    have hre : ContinuousOn (fun u ↦ (g u).re) (Set.Icc a b) :=
      Complex.continuous_re.comp_continuousOn hg
    have him : ContinuousOn (fun u ↦ (g u).im) (Set.Icc a b) :=
      Complex.continuous_im.comp_continuousOn hg
    have hre' : ContinuousOn (fun u ↦ (g' u).re) (Set.Icc a b) :=
      Complex.continuous_re.comp_continuousOn hg'
    have him' : ContinuousOn (fun u ↦ (g' u).im) (Set.Icc a b) :=
      Complex.continuous_im.comp_continuousOn hg'
    exact continuousOn_const.mul ((hre.mul hre').add (him.mul him'))
  have hψ_cont : ContinuousOn (fun u ↦ ‖g' u‖ ^ 2) (Set.Icc a b) := hg'.norm.pow 2
  have hφ'_bd : ∀ u, |φ' u| ≤ (1 / (b - a)) * φ u + (b - a) * ‖g' u‖ ^ 2 := fun u ↦ by
    have hcs : ((g u).re * (g' u).re + (g u).im * (g' u).im) ^ 2 ≤
        ((g u).re ^ 2 + (g u).im ^ 2) * ((g' u).re ^ 2 + (g' u).im ^ 2) := by
      nlinarith [sq_nonneg ((g u).re * (g' u).im - (g u).im * (g' u).re)]
    have hnorm' : (g' u).re ^ 2 + (g' u).im ^ 2 = ‖g' u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [← hφ_eq u, hnorm'] at hcs
    have h2 : |φ' u| ≤ 2 * ‖g u‖ * ‖g' u‖ := by
      have hsq : |φ' u| ^ 2 ≤ (2 * ‖g u‖ * ‖g' u‖) ^ 2 := by
        rw [sq_abs]
        dsimp only [φ', φ] at hcs ⊢
        nlinarith
      have hnn : 0 ≤ 2 * ‖g u‖ * ‖g' u‖ := by positivity
      nlinarith [abs_nonneg (φ' u), hnn, hsq]
    have hamgm : 2 * ‖g u‖ * ‖g' u‖ ≤ (1 / (b - a)) * ‖g u‖ ^ 2 + (b - a) * ‖g' u‖ ^ 2 := by
      have hsq := sq_nonneg (‖g u‖ / Real.sqrt (b - a) - ‖g' u‖ * Real.sqrt (b - a))
      have hspos : 0 < Real.sqrt (b - a) := Real.sqrt_pos.mpr hL
      have hsq_eq : (‖g u‖ / Real.sqrt (b - a) - ‖g' u‖ * Real.sqrt (b - a)) ^ 2 =
          (1 / (b - a)) * ‖g u‖ ^ 2 + (b - a) * ‖g' u‖ ^ 2 - 2 * ‖g u‖ * ‖g' u‖ := by
        field_simp [hspos.ne']
        rw [Real.sq_sqrt hL.le]
        ring
      linarith
    exact h2.trans hamgm
  have hpoint : ∀ s ∈ Set.Icc a b, φ t ≤ φ s + ∫ u in a..b, |φ' u| := fun s hs ↦ by
    have hsub : Set.uIcc s t ⊆ Set.Icc a b := by
      intro x hx
      rw [Set.mem_uIcc] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hs.1.trans h1, h2.trans ht.2⟩
      · exact ⟨ht.1.trans h1, h2.trans hs.2⟩
    have hftc : ∫ u in s..t, φ' u = φ t - φ s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ hφ_deriv u (hsub hu))
        ((hφ'_cont.mono hsub).intervalIntegrable)
    have hle_abs : φ t - φ s ≤ |∫ u in s..t, φ' u| := by rw [hftc]; exact le_abs_self _
    have habs_int : |∫ u in s..t, φ' u| ≤ ∫ u in a..b, |φ' u| := by
      rcases le_total s t with hst | hts
      · calc |∫ u in s..t, φ' u|
            ≤ ∫ u in s..t, |φ' u| := by
              exact intervalIntegral.abs_integral_le_integral_abs hst
          _ ≤ ∫ u in a..b, |φ' u| := by
              have h1 : ∫ u in a..s, |φ' u| ≥ 0 :=
                intervalIntegral.integral_nonneg hs.1 fun u _ ↦ abs_nonneg _
              have h2 : ∫ u in t..b, |φ' u| ≥ 0 :=
                intervalIntegral.integral_nonneg ht.2 fun u _ ↦ abs_nonneg _
              have hi1 := ((continuous_abs.comp_continuousOn hφ'_cont).mono
                (Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1
              have hi2 := ((continuous_abs.comp_continuousOn hφ'_cont).mono
                (Set.Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc (μ := volume) hst
              have hi3 := ((continuous_abs.comp_continuousOn hφ'_cont).mono
                (Set.Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) ht.2
              have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
              have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
              simp only [Function.comp_apply] at hadd1 hadd2
              linarith
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ u in t..s, φ' u|
            ≤ ∫ u in t..s, |φ' u| := by
              exact intervalIntegral.abs_integral_le_integral_abs hts
          _ ≤ ∫ u in a..b, |φ' u| := by
              have h1 : ∫ u in a..t, |φ' u| ≥ 0 :=
                intervalIntegral.integral_nonneg ht.1 fun u _ ↦ abs_nonneg _
              have h2 : ∫ u in s..b, |φ' u| ≥ 0 :=
                intervalIntegral.integral_nonneg hs.2 fun u _ ↦ abs_nonneg _
              have hi1 := ((continuous_abs.comp_continuousOn hφ'_cont).mono
                (Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
              have hi2 := ((continuous_abs.comp_continuousOn hφ'_cont).mono
                (Set.Icc_subset_Icc ht.1 hs.2)).intervalIntegrable_of_Icc (μ := volume) hts
              have hi3 := ((continuous_abs.comp_continuousOn hφ'_cont).mono
                (Set.Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs.2
              have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
              have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
              simp only [Function.comp_apply] at hadd1 hadd2
              linarith
    linarith
  have havg : (b - a) * φ t ≤ (∫ s in a..b, φ s) + (b - a) * (∫ u in a..b, |φ' u|) := by
    have h1 := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      ((hφ_cont.intervalIntegrable_of_Icc (μ := volume) hab.le).add intervalIntegrable_const) hpoint
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add (hφ_cont.intervalIntegrable_of_Icc (μ := volume) hab.le)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1
  have hint_abs_le : ∫ u in a..b, |φ' u| ≤
      (1 / (b - a)) * (∫ u in a..b, φ u) + (b - a) * (∫ u in a..b, ‖g' u‖ ^ 2) := by
    have h1 := intervalIntegral.integral_mono_on hab.le
      ((continuous_abs.comp_continuousOn hφ'_cont).intervalIntegrable_of_Icc (μ := volume) hab.le)
      (((hφ_cont.intervalIntegrable_of_Icc (μ := volume) hab.le).const_mul (1 / (b - a))).add
        ((hψ_cont.intervalIntegrable_of_Icc (μ := volume) hab.le).const_mul (b - a)))
      (fun u _ ↦ hφ'_bd u)
    rw [intervalIntegral.integral_add
        ((hφ_cont.intervalIntegrable_of_Icc (μ := volume) hab.le).const_mul (1 / (b - a)))
        ((hψ_cont.intervalIntegrable_of_Icc (μ := volume) hab.le).const_mul (b - a)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    exact h1
  have hmul : (b - a) * φ t ≤ (b - a) *
      ((2 / (b - a)) * (∫ u in a..b, φ u) + (b - a) * (∫ u in a..b, ‖g' u‖ ^ 2)) := by
    have heq : (b - a) * ((2 / (b - a)) * (∫ u in a..b, φ u) +
          (b - a) * (∫ u in a..b, ‖g' u‖ ^ 2)) =
        (∫ u in a..b, φ u) + (b - a) * ((1 / (b - a)) * (∫ u in a..b, φ u) +
          (b - a) * (∫ u in a..b, ‖g' u‖ ^ 2)) := by
      field_simp [hL.ne']; ring
    rw [heq]
    have hstep := mul_le_mul_of_nonneg_left hint_abs_le hL.le
    linarith
  exact le_of_mul_le_mul_left hmul hL

/-! ### 2. Product Radon–Nikodym Tilting Preserving Prime Independence -/

/-- Product Radon–Nikodym tilted measure associated with nonnegative prime-coordinate weights
$w_p(f(p, \omega))$ for $p \in S$. -/
def primeTiltMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : ℕ → Ω → ℂ)
    (S : Finset ℕ) (w : ℕ → ℂ → ℝ) : Measure Ω :=
  μ.withDensity (fun ω ↦ ENNReal.ofReal (∏ p ∈ S, w p (f p ω)))

private lemma prod_primeSubtype_image_eq {M : Type*} [CommMonoid M]
    (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (h : ℕ → M) :
    (∏ q : (T.attach.image fun q ↦ (⟨q.1, hT q.1 q.2⟩ : {q : ℕ // q.Prime})), h q.1.1) =
      ∏ q ∈ T, h q := by
  classical
  let T' : Finset {q : ℕ // q.Prime} := T.attach.image fun q ↦ ⟨q.1, hT q.1 q.2⟩
  rw [Finset.prod_coe_sort T' (fun q ↦ h q.1)]
  refine Finset.prod_nbij (fun q : {q : ℕ // q.Prime} ↦ q.1)
    (fun q hq ↦ by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hq
      have : r.1 = q.1 := congrArg Subtype.val hr
      exact this ▸ r.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun q hq ↦ ⟨⟨q, hT q hq⟩, Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Expectation of a finite product of bounded functions of independent prime coordinates. -/
theorem integral_prod_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℂ} (hf_meas : ∀ n, Measurable (f n))
    (hf_ind : iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.1) μ)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {g : ℕ → ℂ → ℝ}
    (hg_meas : ∀ p ∈ S, Measurable (g p))
    (hg_bd : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, |g p (f p ω)| ≤ M) :
    ∫ ω, (∏ p ∈ S, g p (f p ω)) ∂μ = ∏ p ∈ S, ∫ ω, g p (f p ω) ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT_prime : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hT_meas : ∀ q ∈ T, Measurable (g q) := fun q hq ↦ hg_meas q (Finset.mem_insert_of_mem hq)
    have hT_bd : ∀ q ∈ T, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, |g q (f q ω)| ≤ M := fun q hq ↦
      hg_bd q (Finset.mem_insert_of_mem hq)
    let p' : {q : ℕ // q.Prime} := ⟨p, hp_prime⟩
    let T' : Finset {q : ℕ // q.Prime} := T.attach.image fun q ↦ ⟨q.1, hT_prime q.1 q.2⟩
    have hp'_not : p' ∉ T' := by
      simp only [T', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, not_exists]
      intro q hq heq
      have : q = p := congrArg Subtype.val heq
      exact hpT (this ▸ hq)
    have hind_set := hf_ind.indepFun_finset {p'} T' (Finset.disjoint_singleton_left.mpr hp'_not)
      (fun q ↦ hf_meas q.1)
    let φ₁ : (({p'} : Finset {q : ℕ // q.Prime}) → ℂ) → ℝ := fun x ↦
      g p (x ⟨p', Finset.mem_singleton_self p'⟩)
    let φ₂ : (T' → ℂ) → ℝ := fun x ↦ ∏ q : T', g q.1.1 (x q)
    have hφ₁_meas : Measurable φ₁ :=
      (hg_meas p (Finset.mem_insert_self p T)).comp
        (measurable_pi_apply (X := fun _ : ({p'} : Finset {q : ℕ // q.Prime}) ↦ ℂ)
          ⟨p', Finset.mem_singleton_self p'⟩)
    have hφ₂_meas : Measurable φ₂ :=
      Finset.measurable_prod _ fun q _ ↦
        have hqT : q.1.1 ∈ T := by
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp q.2
          have : r.1 = q.1.1 := congrArg Subtype.val hr
          exact this ▸ r.2
        (hT_meas q.1.1 hqT).comp (measurable_pi_apply q)
    have hcomp := hind_set.comp hφ₁_meas hφ₂_meas
    have hT'_prod : ∀ ω, (∏ q : T', g q.1.1 (f q.1.1 ω)) = ∏ q ∈ T, g q (f q ω) := fun ω ↦
      prod_primeSubtype_image_eq T hT_prime (fun q ↦ g q (f q ω))
    have hind_gp : IndepFun (fun ω ↦ g p (f p ω)) (fun ω ↦ ∏ q ∈ T, g q (f q ω)) μ :=
      hcomp.congr (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall hT'_prod)
    have hm1 : Measurable (fun ω ↦ g p (f p ω)) :=
      (hg_meas p (Finset.mem_insert_self p T)).comp (hf_meas p)
    have hm2 : Measurable (fun ω ↦ ∏ q ∈ T, g q (f q ω)) :=
      Finset.measurable_prod _ fun q hq ↦ (hT_meas q hq).comp (hf_meas q)
    have hmul := hind_gp.integral_mul_eq_mul_integral hm1.aestronglyMeasurable
      hm2.aestronglyMeasurable
    simp only [Pi.mul_apply] at hmul
    rw [Finset.prod_insert hpT]
    have hcongr : (fun ω ↦ ∏ q ∈ insert p T, g q (f q ω)) =
        fun ω ↦ g p (f p ω) * ∏ q ∈ T, g q (f q ω) := funext fun ω ↦ Finset.prod_insert hpT
    rw [hcongr, hmul, ih hT_prime hT_meas hT_bd]

/-- Expectation of a finite product of bounded complex functions of independent prime
coordinates. -/
theorem integral_prod_complex_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℂ} (hf_meas : ∀ n, Measurable (f n))
    (hf_ind : iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.1) μ)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {g : ℕ → ℂ → ℂ}
    (hg_meas : ∀ p ∈ S, Measurable (g p))
    (hg_bd : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖g p (f p ω)‖ ≤ M) :
    ∫ ω, (∏ p ∈ S, g p (f p ω)) ∂μ = ∏ p ∈ S, ∫ ω, g p (f p ω) ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT_prime : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hT_meas : ∀ q ∈ T, Measurable (g q) := fun q hq ↦ hg_meas q (Finset.mem_insert_of_mem hq)
    have hT_bd : ∀ q ∈ T, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖g q (f q ω)‖ ≤ M := fun q hq ↦
      hg_bd q (Finset.mem_insert_of_mem hq)
    let p' : {q : ℕ // q.Prime} := ⟨p, hp_prime⟩
    let T' : Finset {q : ℕ // q.Prime} := T.attach.image fun q ↦ ⟨q.1, hT_prime q.1 q.2⟩
    have hp'_not : p' ∉ T' := by
      simp only [T', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, not_exists]
      intro q hq heq
      have : q = p := congrArg Subtype.val heq
      exact hpT (this ▸ hq)
    have hind_set := hf_ind.indepFun_finset {p'} T' (Finset.disjoint_singleton_left.mpr hp'_not)
      (fun q ↦ hf_meas q.1)
    let φ₁ : (({p'} : Finset {q : ℕ // q.Prime}) → ℂ) → ℂ := fun x ↦
      g p (x ⟨p', Finset.mem_singleton_self p'⟩)
    let φ₂ : (T' → ℂ) → ℂ := fun x ↦ ∏ q : T', g q.1.1 (x q)
    have hφ₁_meas : Measurable φ₁ :=
      (hg_meas p (Finset.mem_insert_self p T)).comp
        (measurable_pi_apply (X := fun _ : ({p'} : Finset {q : ℕ // q.Prime}) ↦ ℂ)
          ⟨p', Finset.mem_singleton_self p'⟩)
    have hφ₂_meas : Measurable φ₂ :=
      Finset.measurable_prod _ fun q _ ↦
        have hqT : q.1.1 ∈ T := by
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp q.2
          have : r.1 = q.1.1 := congrArg Subtype.val hr
          exact this ▸ r.2
        (hT_meas q.1.1 hqT).comp (measurable_pi_apply q)
    have hcomp := hind_set.comp hφ₁_meas hφ₂_meas
    have hT'_prod : ∀ ω, (∏ q : T', g q.1.1 (f q.1.1 ω)) = ∏ q ∈ T, g q (f q ω) := fun ω ↦
      prod_primeSubtype_image_eq T hT_prime (fun q ↦ g q (f q ω))
    have hind_gp : IndepFun (fun ω ↦ g p (f p ω)) (fun ω ↦ ∏ q ∈ T, g q (f q ω)) μ :=
      hcomp.congr (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall hT'_prod)
    have hm1 : Measurable (fun ω ↦ g p (f p ω)) :=
      (hg_meas p (Finset.mem_insert_self p T)).comp (hf_meas p)
    have hm2 : Measurable (fun ω ↦ ∏ q ∈ T, g q (f q ω)) :=
      Finset.measurable_prod _ fun q hq ↦ (hT_meas q hq).comp (hf_meas q)
    have hmul := hind_gp.integral_mul_eq_mul_integral hm1.aestronglyMeasurable
      hm2.aestronglyMeasurable
    simp only [Pi.mul_apply] at hmul
    rw [Finset.prod_insert hpT]
    have hcongr : (fun ω ↦ ∏ q ∈ insert p T, g q (f q ω)) =
        fun ω ↦ g p (f p ω) * ∏ q ∈ T, g q (f q ω) := funext fun ω ↦ Finset.prod_insert hpT
    rw [hcongr, hmul, ih hT_prime hT_meas hT_bd]

private lemma integrable_prod_of_bd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℂ} (hf_meas : ∀ n, Measurable (f n))
    {S : Finset ℕ} {g : ℕ → ℂ → ℝ} (hg_meas : ∀ p ∈ S, Measurable (g p))
    (hg_bd : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, |g p (f p ω)| ≤ M) :
    Integrable (fun ω ↦ ∏ p ∈ S, g p (f p ω)) μ := by
  choose M hM_nn hM_bd using hg_bd
  refine Integrable.of_bound
    (Finset.measurable_prod S fun p hp ↦ (hg_meas p hp).comp (hf_meas p)).aestronglyMeasurable
    (∏ p ∈ S.attach, M p.1 p.2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_attach S (fun p ↦ |g p (f p ω)|)]
  exact Finset.prod_le_prod₀ (fun p _ ↦ abs_nonneg (g p.1 (f p.1 ω))) fun p _ ↦ hM_bd p.1 p.2 ω

/-- The product-tilted measure `primeTiltMeasure` is a probability measure whenever each prime
weight $w_p(f(p))$ is nonnegative, bounded, and has expectation $1$. -/
theorem isProbabilityMeasure_primeTiltMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℂ} (hf_meas : ∀ n, Measurable (f n))
    (hf_ind : iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.1) μ)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {w : ℕ → ℂ → ℝ}
    (hw_meas : ∀ p ∈ S, Measurable (w p))
    (hw_nn : ∀ p ∈ S, ∀ ω, 0 ≤ w p (f p ω))
    (hw_bd : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, w p (f p ω) ≤ M)
    (hw_mean : ∀ p ∈ S, ∫ ω, w p (f p ω) ∂μ = 1) :
    IsProbabilityMeasure (primeTiltMeasure μ f S w) := by
  rw [isProbabilityMeasure_iff, primeTiltMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hw_abs : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, |w p (f p ω)| ≤ M := fun p hp ↦ by
    obtain ⟨M, hM, hbd⟩ := hw_bd p hp
    exact ⟨M, hM, fun ω ↦ by rw [abs_of_nonneg (hw_nn p hp ω)]; exact hbd ω⟩
  have hint := integrable_prod_of_bd (μ := μ) hf_meas hw_meas hw_abs
  have hnn : ∀ ω, 0 ≤ ∏ p ∈ S, w p (f p ω) := fun ω ↦ Finset.prod_nonneg fun p hp ↦ hw_nn p hp ω
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
    integral_prod_of_iIndepFun hf_meas hf_ind hS hw_meas hw_abs]
  have h1 : ∏ p ∈ S, ∫ ω, w p (f p ω) ∂μ = 1 := Finset.prod_eq_one hw_mean
  rw [h1, ENNReal.ofReal_one]

/-- Integration against `primeTiltMeasure` reduces to weighted integration against $\mu$. -/
theorem integral_primeTiltMeasure_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf_meas : ∀ n, Measurable (f n))
    {S : Finset ℕ} {w : ℕ → ℂ → ℝ} (hw_meas : ∀ p ∈ S, Measurable (w p))
    (hw_nn : ∀ p ∈ S, ∀ ω, 0 ≤ w p (f p ω))
    (g : Ω → ℝ) :
    ∫ ω, g ω ∂(primeTiltMeasure μ f S w) =
      ∫ ω, (∏ p ∈ S, w p (f p ω)) * g ω ∂μ := by
  have hW_meas : Measurable (fun ω ↦ ∏ p ∈ S, w p (f p ω)) :=
    Finset.measurable_prod S fun p hp ↦ (hw_meas p hp).comp (hf_meas p)
  have hW_nn : ∀ ω, 0 ≤ ∏ p ∈ S, w p (f p ω) := fun ω ↦ Finset.prod_nonneg fun p hp ↦ hw_nn p hp ω
  rw [primeTiltMeasure, integral_withDensity_eq_integral_toReal_smul
    hW_meas.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [ENNReal.toReal_ofReal (hW_nn ω), smul_eq_mul]

/-- The real measure of a measurable event $E$ under `primeTiltMeasure` equals the set integral of
the product density over $E$. -/
theorem primeTiltMeasure_real_apply_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℂ} (hf_meas : ∀ n, Measurable (f n))
    {S : Finset ℕ} {w : ℕ → ℂ → ℝ} (hw_meas : ∀ p ∈ S, Measurable (w p))
    (hw_nn : ∀ p ∈ S, ∀ ω, 0 ≤ w p (f p ω))
    (hw_bd : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, w p (f p ω) ≤ M)
    {E : Set Ω} (hE : MeasurableSet E) :
    (primeTiltMeasure μ f S w).real E = ∫ ω in E, (∏ p ∈ S, w p (f p ω)) ∂μ := by
  have hw_abs : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, |w p (f p ω)| ≤ M := fun p hp ↦ by
    obtain ⟨M, hM, hbd⟩ := hw_bd p hp
    exact ⟨M, hM, fun ω ↦ by rw [abs_of_nonneg (hw_nn p hp ω)]; exact hbd ω⟩
  have hint := integrable_prod_of_bd (μ := μ) hf_meas hw_meas hw_abs
  have hnn : ∀ ω, 0 ≤ ∏ p ∈ S, w p (f p ω) := fun ω ↦ Finset.prod_nonneg fun p hp ↦ hw_nn p hp ω
  rw [Measure.real, primeTiltMeasure, withDensity_apply _ hE,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Eventually.of_forall hnn),
    ENNReal.toReal_ofReal (setIntegral_nonneg hE fun ω _ ↦ hnn ω)]

/-- Single-coordinate expectation under `primeTiltMeasure` reduces to the single-prime tilted
expectation. -/
theorem integral_prime_primeTiltMeasure_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℂ} (hf_meas : ∀ n, Measurable (f n))
    (hf_ind : iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.1) μ)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {w : ℕ → ℂ → ℝ}
    (hw_meas : ∀ p ∈ S, Measurable (w p))
    (hw_nn : ∀ p ∈ S, ∀ ω, 0 ≤ w p (f p ω))
    (hw_bd : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, w p (f p ω) ≤ M)
    (hw_mean : ∀ p ∈ S, ∫ ω, w p (f p ω) ∂μ = 1)
    {p₀ : ℕ} (hp₀ : p₀ ∈ S) {h : ℂ → ℝ} (hh_meas : Measurable h)
    (hh_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, |h (f p₀ ω)| ≤ M) :
    ∫ ω, h (f p₀ ω) ∂(primeTiltMeasure μ f S w) =
      ∫ ω, w p₀ (f p₀ ω) * h (f p₀ ω) ∂μ := by
  classical
  rw [integral_primeTiltMeasure_eq hf_meas hw_meas hw_nn]
  let g : ℕ → ℂ → ℝ := fun p z ↦ if p = p₀ then w p z * h z else w p z
  have hcongr : (fun ω ↦ (∏ p ∈ S, w p (f p ω)) * h (f p₀ ω)) =
      fun ω ↦ ∏ p ∈ S, g p (f p ω) := funext fun ω ↦ by
    rw [← Finset.mul_prod_erase S _ hp₀, ← Finset.mul_prod_erase S _ hp₀]
    have h1 : g p₀ (f p₀ ω) = w p₀ (f p₀ ω) * h (f p₀ ω) := by simp [g]
    have h2 : ∏ p ∈ S.erase p₀, g p (f p ω) = ∏ p ∈ S.erase p₀, w p (f p ω) :=
      Finset.prod_congr rfl fun p hp ↦ by simp [g, Finset.ne_of_mem_erase hp]
    rw [h1, h2]
    ring
  rw [hcongr, integral_prod_of_iIndepFun hf_meas hf_ind hS]
  · rw [← Finset.mul_prod_erase S _ hp₀]
    have h1 : (∫ ω, g p₀ (f p₀ ω) ∂μ) = ∫ ω, w p₀ (f p₀ ω) * h (f p₀ ω) ∂μ := by
      simp [g]
    have h2 : ∏ p ∈ S.erase p₀, ∫ ω, g p (f p ω) ∂μ = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        have hne : p ≠ p₀ := Finset.ne_of_mem_erase hp
        have heq : (fun ω ↦ g p (f p ω)) = fun ω ↦ w p (f p ω) :=
          funext fun ω ↦ by simp [g, hne]
        rw [heq, hw_mean p (Finset.mem_of_mem_erase hp)]
    rw [h1, h2, mul_one]
  · intro p hp
    by_cases hpeq : p = p₀
    · subst hpeq
      have heq : g p = fun z ↦ w p z * h z := funext fun z ↦ by simp [g]
      rw [heq]
      exact (hw_meas p hp).mul hh_meas
    · have heq : g p = w p := funext fun z ↦ by simp [g, hpeq]
      rw [heq]
      exact hw_meas p hp
  · intro p hp
    obtain ⟨Mw, hMw, hbdw⟩ := hw_bd p hp
    by_cases hpeq : p = p₀
    · subst hpeq
      obtain ⟨Mh, hMh, hbdh⟩ := hh_bd
      refine ⟨Mw * Mh, mul_nonneg hMw hMh, fun ω ↦ ?_⟩
      simp only [g, ↓reduceIte, abs_mul, abs_of_nonneg (hw_nn p hp ω)]
      exact mul_le_mul (hbdw ω) (hbdh ω) (abs_nonneg _) hMw
    · refine ⟨Mw, hMw, fun ω ↦ ?_⟩
      simp only [g, hpeq, ↓reduceIte, abs_of_nonneg (hw_nn p hp ω)]
      exact hbdw ω

/-- The prime coordinates $\{f(p) : p \in S\}$ remain mutually independent under
`primeTiltMeasure`. -/
theorem iIndepFun_primeTiltMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℂ} (hf_meas : ∀ n, Measurable (f n))
    (hf_ind : iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.1) μ)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {w : ℕ → ℂ → ℝ}
    (hw_meas : ∀ p ∈ S, Measurable (w p))
    (hw_nn : ∀ p ∈ S, ∀ ω, 0 ≤ w p (f p ω))
    (hw_bd : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, w p (f p ω) ≤ M)
    (hw_mean : ∀ p ∈ S, ∫ ω, w p (f p ω) ∂μ = 1) :
    iIndepFun (fun p : S ↦ f p.1) (primeTiltMeasure μ f S w) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  have h_eval : ∀ (U : Finset S), U ⊆ T →
      (primeTiltMeasure μ f S w) (⋂ p ∈ U, f p.1 ⁻¹' sets p) =
        ENNReal.ofReal (∏ p ∈ U, ∫ ω, w p.1 (f p.1 ω) *
          (sets p).indicator (fun _ ↦ (1 : ℝ)) (f p.1 ω) ∂μ) := fun U hUT ↦ by
    have hU_meas : MeasurableSet (⋂ p ∈ U, f p.1 ⁻¹' sets p) :=
      Finset.measurableSet_biInter U fun p hp ↦ (hf_meas p.1) (hsets p (hUT hp))
    let g : ℕ → ℂ → ℝ := fun p z ↦
      if hpS : p ∈ S then
        if hpU : (⟨p, hpS⟩ : S) ∈ U then
          w p z * (sets ⟨p, hpS⟩).indicator (fun _ ↦ (1 : ℝ)) z
        else w p z
      else 1
    have hg_meas : ∀ p ∈ S, Measurable (g p) := fun p hpS ↦ by
      by_cases hpU : (⟨p, hpS⟩ : S) ∈ U
      · have heq : g p = fun z ↦ w p z * (sets ⟨p, hpS⟩).indicator (fun _ ↦ (1 : ℝ)) z :=
          funext fun z ↦ by simp only [g, hpS, hpU, ↓reduceDIte]
        rw [heq]
        exact (hw_meas p hpS).mul (measurable_const.indicator (hsets ⟨p, hpS⟩ (hUT hpU)))
      · have heq : g p = w p := funext fun z ↦ by simp only [g, hpS, hpU, ↓reduceDIte]
        rw [heq]
        exact hw_meas p hpS
    have hg_nn : ∀ p ∈ S, ∀ ω, 0 ≤ g p (f p ω) := fun p hpS ω ↦ by
      by_cases hpU : (⟨p, hpS⟩ : S) ∈ U
      · simp only [g, hpS, hpU, ↓reduceDIte]
        exact mul_nonneg (hw_nn p hpS ω) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      · simp only [g, hpS, hpU, ↓reduceDIte]
        exact hw_nn p hpS ω
    have hg_bd : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, |g p (f p ω)| ≤ M := fun p hpS ↦ by
      obtain ⟨Mw, hMw, hbdw⟩ := hw_bd p hpS
      refine ⟨Mw, hMw, fun ω ↦ ?_⟩
      rw [abs_of_nonneg (hg_nn p hpS ω)]
      by_cases hpU : (⟨p, hpS⟩ : S) ∈ U
      · simp only [g, hpS, hpU, ↓reduceDIte]
        have hind1 : (sets ⟨p, hpS⟩).indicator (fun _ ↦ (1 : ℝ)) (f p ω) ≤ 1 := by
          by_cases h : f p ω ∈ sets ⟨p, hpS⟩ <;> simp [h]
        exact (mul_le_mul_of_nonneg_left hind1 (hw_nn p hpS ω)).trans (by simpa using hbdw ω)
      · simp only [g, hpS, hpU, ↓reduceDIte]
        exact hbdw ω
    have hprod_eq : ∀ ω, (⋂ p ∈ U, f p.1 ⁻¹' sets p).indicator
        (fun ω ↦ ∏ p ∈ S, w p (f p ω)) ω = ∏ p ∈ S, g p (f p ω) := fun ω ↦ by
      by_cases hω : ω ∈ ⋂ p ∈ U, f p.1 ⁻¹' sets p
      · rw [Set.indicator_of_mem hω]
        refine Finset.prod_congr rfl fun p hpS ↦ ?_
        by_cases hpU : (⟨p, hpS⟩ : S) ∈ U
        · have hmem : f p ω ∈ sets ⟨p, hpS⟩ := (Set.mem_iInter₂.mp hω) ⟨p, hpS⟩ hpU
          simp only [g, hpS, hpU, ↓reduceDIte, Set.indicator_of_mem hmem, mul_one]
        · simp only [g, hpS, hpU, ↓reduceDIte]
      · rw [Set.indicator_of_notMem hω]
        simp only [Set.mem_iInter, Set.mem_preimage, not_forall] at hω
        obtain ⟨q, hqU, hqnot⟩ := hω
        symm
        refine Finset.prod_eq_zero q.2 ?_
        simp only [g, q.2, hqU, ↓reduceDIte, Set.indicator_of_notMem hqnot, mul_zero]
    have hw_abs : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, |w p (f p ω)| ≤ M := fun p hp ↦ by
      obtain ⟨M, hM, hbd⟩ := hw_bd p hp
      exact ⟨M, hM, fun ω ↦ by rw [abs_of_nonneg (hw_nn p hp ω)]; exact hbd ω⟩
    have hW_int := integrable_prod_of_bd (μ := μ) hf_meas hw_meas hw_abs
    have hW_nn : ∀ ω, 0 ≤ ∏ p ∈ S, w p (f p ω) := fun ω ↦
      Finset.prod_nonneg fun p hp ↦ hw_nn p hp ω
    rw [primeTiltMeasure, withDensity_apply _ hU_meas,
      ← ofReal_integral_eq_lintegral_ofReal hW_int.integrableOn (Eventually.of_forall hW_nn),
      ← integral_indicator hU_meas]
    simp_rw [hprod_eq]
    rw [integral_prod_of_iIndepFun hf_meas hf_ind hS hg_meas hg_bd]
    congr 1
    rw [← Finset.prod_attach S]
    have hsplit : (∏ p ∈ S.attach, ∫ ω, g p.1 (f p.1 ω) ∂μ) =
        (∏ p ∈ U, ∫ ω, g p.1 (f p.1 ω) ∂μ) *
          (∏ p ∈ S.attach \ U, ∫ ω, g p.1 (f p.1 ω) ∂μ) := by
      have hunion : S.attach = U ∪ (S.attach \ U) :=
        (Finset.union_sdiff_of_subset (fun p _ ↦ Finset.mem_attach S p)).symm
      conv_lhs => rw [hunion]
      exact Finset.prod_union Finset.disjoint_sdiff
    rw [hsplit]
    have h1 : ∏ p ∈ S.attach \ U, ∫ ω, g p.1 (f p.1 ω) ∂μ = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        have hnotU : p ∉ U := (Finset.mem_sdiff.mp hp).2
        have hcongr : (fun ω ↦ g p.1 (f p.1 ω)) = fun ω ↦ w p.1 (f p.1 ω) := funext fun ω ↦ by
          simp only [g, p.2, hnotU, ↓reduceDIte]
        rw [hcongr, hw_mean p.1 p.2]
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun p hpU ↦ ?_
    have hcongr : (fun ω ↦ g p.1 (f p.1 ω)) =
        fun ω ↦ w p.1 (f p.1 ω) * (sets p).indicator (fun _ ↦ (1 : ℝ)) (f p.1 ω) :=
      funext fun ω ↦ by simp only [g, p.2, hpU, ↓reduceDIte]
    rw [hcongr]
  rw [h_eval T Finset.Subset.rfl]
  have hsingle : ∀ p ∈ T, (primeTiltMeasure μ f S w) (f p.1 ⁻¹' sets p) =
      ENNReal.ofReal (∫ ω, w p.1 (f p.1 ω) *
        (sets p).indicator (fun _ ↦ (1 : ℝ)) (f p.1 ω) ∂μ) := fun p hpT ↦ by
    have h := h_eval {p} (Finset.singleton_subset_iff.mpr hpT)
    simpa only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton] using h
  rw [Finset.prod_congr rfl hsingle, ← ENNReal.ofReal_prod_of_nonneg]
  intro p hpT
  exact integral_nonneg fun ω ↦
    mul_nonneg (hw_nn p.1 p.2 ω) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-! ### 3. Finite-Prime-Set Euler Products, Derivatives, and Second Moments -/

/-- Finite-prime-set Steinhaus Euler product
$\prod_{p \in S} (1 - f(p, \omega) p^{-1/2 - it})^{-1}$. -/
@[expose] def steinhausProd {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) (t : ℝ) (ω : Ω) : ℂ :=
  ∏ p ∈ S, (1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹

/-- Finite-prime-set Rademacher Euler product
$\prod_{p \in S} (1 + f(p, \omega) p^{-1/2 - it})$. -/
@[expose] def rademacherProd {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) (t : ℝ) (ω : Ω) : ℂ :=
  ∏ p ∈ S, (1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))

/-- Mean-square normalization $\prod_{p \in S} (1 - 1/p)^{-1}$ for Steinhaus Euler products. -/
@[expose] def steinhausMeanSqSet (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹

/-- Mean-square normalization $\prod_{p \in S} (1 + 1/p)$ for Rademacher Euler products. -/
@[expose] def rademacherMeanSqSet (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 + 1 / (p : ℝ))

/-- Derivative in $t$ of the Steinhaus Euler product over $S$. -/
@[expose] def steinhausProdDeriv {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) (t : ℝ) (ω : Ω) : ℂ :=
  ∑ p ∈ S, (-((Real.log (p : ℝ) : ℂ) * Complex.I) *
      (f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) *
      (1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) ^ (-2 : ℤ)) *
    ∏ q ∈ S.erase p, (1 - f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹

/-- Derivative in $t$ of the Rademacher Euler product over $S$. -/
@[expose] def rademacherProdDeriv {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) (t : ℝ) (ω : Ω) : ℂ :=
  ∑ p ∈ S, (-((Real.log (p : ℝ) : ℂ) * Complex.I) *
      (f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))) *
    ∏ q ∈ S.erase p, (1 + f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))

/-- Definitional unfolding lemma for `steinhausProd`. -/
theorem steinhausProd_def {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) (t : ℝ) (ω : Ω) :
    steinhausProd f S t ω =
      ∏ p ∈ S, (1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹ := rfl

/-- Definitional unfolding lemma for `rademacherProd`. -/
theorem rademacherProd_def {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) (t : ℝ) (ω : Ω) :
    rademacherProd f S t ω =
      ∏ p ∈ S, (1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) := rfl

/-- Definitional unfolding lemma for `steinhausMeanSqSet`. -/
theorem steinhausMeanSqSet_def (S : Finset ℕ) :
    steinhausMeanSqSet S = ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := rfl

/-- Definitional unfolding lemma for `rademacherMeanSqSet`. -/
theorem rademacherMeanSqSet_def (S : Finset ℕ) :
    rademacherMeanSqSet S = ∏ p ∈ S, (1 + 1 / (p : ℝ)) := rfl

/-- Definitional unfolding lemma for `steinhausProdDeriv`. -/
theorem steinhausProdDeriv_def {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) (t : ℝ) (ω : Ω) :
    steinhausProdDeriv f S t ω =
      ∑ p ∈ S, (-((Real.log (p : ℝ) : ℂ) * Complex.I) *
          (f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) *
          (1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) ^ (-2 : ℤ)) *
        ∏ q ∈ S.erase p, (1 - f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹ := rfl

/-- Definitional unfolding lemma for `rademacherProdDeriv`. -/
theorem rademacherProdDeriv_def {Ω : Type*} (f : ℕ → Ω → ℂ) (S : Finset ℕ) (t : ℝ) (ω : Ω) :
    rademacherProdDeriv f S t ω =
      ∑ p ∈ S, (-((Real.log (p : ℝ) : ℂ) * Complex.I) *
          (f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))) *
        ∏ q ∈ S.erase p, (1 + f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) := rfl

/-- Empty-set value of `steinhausProd`. -/
@[simp] theorem steinhausProd_empty {Ω : Type*} (f : ℕ → Ω → ℂ) (t : ℝ) (ω : Ω) :
    steinhausProd f ∅ t ω = 1 := by simp [steinhausProd]

/-- Empty-set value of `rademacherProd`. -/
@[simp] theorem rademacherProd_empty {Ω : Type*} (f : ℕ → Ω → ℂ) (t : ℝ) (ω : Ω) :
    rademacherProd f ∅ t ω = 1 := by simp [rademacherProd]

/-- Empty-set value of `steinhausMeanSqSet`. -/
@[simp] theorem steinhausMeanSqSet_empty : steinhausMeanSqSet ∅ = 1 := by simp [steinhausMeanSqSet]

/-- Empty-set value of `rademacherMeanSqSet`. -/
@[simp] theorem rademacherMeanSqSet_empty : rademacherMeanSqSet ∅ = 1 := by
  simp [rademacherMeanSqSet]

/-- Norm of the critical-line prime Dirichlet character $p^{-(1/2 + it)}$. -/
theorem norm_prime_cpow_half (p : ℕ) (hp : p.Prime) (t : ℝ) :
    ‖(p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ = (Real.sqrt (p : ℝ))⁻¹ := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  have hre : (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by simp
  rw [hre, Real.rpow_neg (Nat.cast_nonneg p), Real.sqrt_eq_rpow]

private lemma hasDerivAt_prime_cpow (p : ℕ) (hp : p.Prime) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (u : ℂ) * Complex.I)))
      (-((Real.log (p : ℝ) : ℂ) * Complex.I) *
        (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) t := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  have hfun : (fun u : ℝ ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) =
      fun u : ℝ ↦ Complex.exp ((Real.log (p : ℝ) : ℂ) * (-((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) :=
    funext fun u ↦ by rw [Complex.cpow_def_of_ne_zero hp0, hlog]
  rw [hfun]
  have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hinner : HasDerivAt
      (fun u : ℝ ↦ (Real.log (p : ℝ) : ℂ) * (-((1 / 2 : ℝ) + (u : ℂ) * Complex.I)))
      (-((Real.log (p : ℝ) : ℂ) * Complex.I)) t := by
    have h1 := ((hid.mul_const Complex.I).const_add ((1 / 2 : ℝ) : ℂ)).neg.const_mul
      ((Real.log (p : ℝ) : ℂ))
    convert h1 using 1
    ring
  have hexp := hinner.cexp
  convert hexp using 1
  rw [Complex.cpow_def_of_ne_zero hp0, hlog]
  ring

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (g g' : ι → ℝ → ℂ) (t : ℝ) (h : ∀ i ∈ S, HasDerivAt (g i) (g' i t) t) :
    HasDerivAt (fun u ↦ ∏ i ∈ S, g i u)
      (∑ i ∈ S, g' i t * ∏ j ∈ S.erase i, g j t) t := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (1 : ℂ)
  | insert a T haT ih =>
    have hfun : (fun u ↦ ∏ i ∈ insert a T, g i u) = fun u ↦ g a u * ∏ i ∈ T, g i u :=
      funext fun u ↦ Finset.prod_insert haT
    rw [hfun]
    have ha := h a (Finset.mem_insert_self a T)
    have hT := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    convert ha.mul hT using 1
    rw [Finset.sum_insert haT, Finset.erase_insert haT, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun heq ↦ haT (heq ▸ hi)
    have herase : (insert a T).erase i = insert a (T.erase i) :=
      Finset.erase_insert_of_ne hia.symm
    have ha_not : a ∉ T.erase i := fun hmem ↦ haT (Finset.mem_of_mem_erase hmem)
    rw [herase, Finset.prod_insert ha_not]
    ring

/-- Differentiability of `steinhausProd` with respect to $t$. -/
theorem hasDerivAt_steinhausProd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (ω : Ω) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ steinhausProd f S u ω) (steinhausProdDeriv f S t ω) t := by
  classical
  refine hasDerivAt_finset_prod S
    (fun p u ↦ (1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (u : ℂ) * Complex.I)))⁻¹)
    (fun p u ↦ -((Real.log (p : ℝ) : ℂ) * Complex.I) *
      (f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) *
      (1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) ^ (-2 : ℤ)) t fun p hp ↦ ?_
  have hp_prime := hS p hp
  have hd1 := ((hasDerivAt_prime_cpow p hp_prime t).const_mul (f p ω)).const_sub (1 : ℂ)
  have hne : 1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)) ≠ 0 := by
    intro h0
    have h1 : f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)) = 1 :=
      (sub_eq_zero.mp h0).symm
    have hnorm : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ < 1 := by
      rw [norm_mul, hf.norm_prime hp_prime ω, one_mul, norm_prime_cpow_half p hp_prime t,
        inv_lt_one_iff₀]
      right
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hp_prime.one_lt)
    rw [h1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  convert hd1.inv hne using 1
  rw [zpow_neg, zpow_two, div_eq_mul_inv]
  ring

/-- Differentiability of `rademacherProd` with respect to $t$. -/
theorem hasDerivAt_rademacherProd {Ω : Type*} (f : ℕ → Ω → ℂ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (ω : Ω) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ rademacherProd f S u ω) (rademacherProdDeriv f S t ω) t := by
  classical
  refine hasDerivAt_finset_prod S
    (fun p u ↦ 1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (u : ℂ) * Complex.I)))
    (fun p u ↦ -((Real.log (p : ℝ) : ℂ) * Complex.I) *
      (f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (u : ℂ) * Complex.I)))) t fun p hp ↦ ?_
  have hd := ((hasDerivAt_prime_cpow p (hS p hp) t).const_mul (f p ω)).const_add (1 : ℂ)
  convert hd using 1
  ring

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (S : Finset ι)
    {g : ι → α → ℂ} (hg : ∀ i ∈ S, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ S, g i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i T hiT ih =>
    have hcongr : (fun x ↦ ∑ j ∈ insert i T, g j x) = fun x ↦ g i x + ∑ j ∈ T, g j x :=
      funext fun x ↦ Finset.sum_insert hiT
    rw [hcongr]
    exact (hg i (Finset.mem_insert_self i T)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma continuous_prod_finset {ι α : Type*} [TopologicalSpace α] (S : Finset ι)
    {g : ι → α → ℂ} (hg : ∀ i ∈ S, Continuous (g i)) :
    Continuous (fun x ↦ ∏ i ∈ S, g i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i T hiT ih =>
    have hcongr : (fun x ↦ ∏ j ∈ insert i T, g j x) = fun x ↦ g i x * ∏ j ∈ T, g j x :=
      funext fun x ↦ Finset.prod_insert hiT
    rw [hcongr]
    exact (hg i (Finset.mem_insert_self i T)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Continuity of `steinhausProdDeriv` in $t$. -/
theorem continuous_steinhausProdDeriv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (ω : Ω) :
    Continuous (fun t : ℝ ↦ steinhausProdDeriv f S t ω) := by
  have hcpow : ∀ p ∈ S,
      Continuous (fun t : ℝ ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) := fun p hp ↦ by
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
    have hfun : (fun t : ℝ ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) =
        fun t : ℝ ↦ Complex.exp (Complex.log (p : ℂ) * (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) :=
      funext fun t ↦ Complex.cpow_def_of_ne_zero hp0 _
    rw [hfun]; fun_prop
  have hne : ∀ p ∈ S, ∀ t : ℝ,
      1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)) ≠ 0 := fun p hp t h0 ↦ by
    have h1 : f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)) = 1 :=
      (sub_eq_zero.mp h0).symm
    have hnorm : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ < 1 := by
      rw [norm_mul, hf.norm_prime (hS p hp) ω, one_mul, norm_prime_cpow_half p (hS p hp) t,
        inv_lt_one_iff₀]
      right; rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (hS p hp).one_lt)
    rw [h1, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  refine continuous_sum_finset S fun p hp ↦ Continuous.mul ?_ ?_
  · refine (continuous_const.mul (continuous_const.mul (hcpow p hp))).mul ?_
    have hinv : Continuous (fun t : ℝ ↦
        (1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹) :=
      Continuous.inv₀ (continuous_const.sub (continuous_const.mul (hcpow p hp))) (hne p hp)
    have hpow : (fun t : ℝ ↦
        (1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) ^ (-2 : ℤ)) =
        fun t : ℝ ↦ ((1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹) ^ 2 :=
      funext fun t ↦ by rw [zpow_neg, zpow_two, ← sq, inv_pow]
    rw [hpow]
    exact hinv.pow 2
  · exact continuous_prod_finset _ fun q hq ↦
      Continuous.inv₀
        (continuous_const.sub (continuous_const.mul (hcpow q (Finset.mem_of_mem_erase hq))))
        (hne q (Finset.mem_of_mem_erase hq))

/-- Continuity of `rademacherProdDeriv` in $t$. -/
theorem continuous_rademacherProdDeriv {Ω : Type*} (f : ℕ → Ω → ℂ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (ω : Ω) :
    Continuous (fun t : ℝ ↦ rademacherProdDeriv f S t ω) := by
  have hcpow : ∀ p ∈ S,
      Continuous (fun t : ℝ ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) := fun p hp ↦ by
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
    have hfun : (fun t : ℝ ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) =
        fun t : ℝ ↦ Complex.exp (Complex.log (p : ℂ) * (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) :=
      funext fun t ↦ Complex.cpow_def_of_ne_zero hp0 _
    rw [hfun]; fun_prop
  exact continuous_sum_finset S fun p hp ↦
    (continuous_const.mul (continuous_const.mul (hcpow p hp))).mul
      (continuous_prod_finset _ fun q hq ↦
        continuous_const.add (continuous_const.mul (hcpow q (Finset.mem_of_mem_erase hq))))

/-- Single-prime Steinhaus second-moment identity:
$\mathbb{E}[|1 - f(p) p^{-1/2 - it}|^{-2}] = (1 - 1/p)^{-1}$. -/
theorem IsSteinhausRandomMult.integral_inv_norm_sq_prime {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f)
    {p : ℕ} (hp : p.Prime) (t : ℝ) :
    ∫ ω, ‖(1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2 ∂μ =
      (1 - 1 / (p : ℝ))⁻¹ := by
  have := hf.isProbabilityMeasure
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hy1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hy0 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ p - 1 by omega)
  have hsplit_e := hf.eulerProd_prime_eq_mul_pred hp (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I)
    (by simp)
  have h1 := hf.isRandomMultiplicative.integral_norm_eulerProd_sq_eq_eulerMeanSq hy1 t
  have h0 := hf.isRandomMultiplicative.integral_norm_eulerProd_sq_eq_eulerMeanSq hy0 t
  rw [hf.eulerMeanSq_eq_prod hy1] at h1
  rw [hf.eulerMeanSq_eq_prod hy0] at h0
  have hfloor_p : ⌊(p : ℝ)⌋₊ = p := Nat.floor_natCast p
  have hfloor_pm1 : ⌊((p - 1 : ℕ) : ℝ)⌋₊ = p - 1 := Nat.floor_natCast (p - 1)
  rw [hfloor_p] at h1
  rw [hfloor_pm1] at h0
  have hprimes_ins : Nat.primesLE p = insert p (Nat.primesLE (p - 1)) := by
    ext q; simp only [Nat.mem_primesLE, Finset.mem_insert]; constructor
    · rintro ⟨hqle, hqp⟩
      by_cases hqp_eq : q = p
      · exact Or.inl hqp_eq
      · exact Or.inr ⟨by omega, hqp⟩
    · rintro (rfl | ⟨hqle, hqp⟩)
      · exact ⟨le_rfl, hp⟩
      · exact ⟨by omega, hqp⟩
  have hp_not : p ∉ Nat.primesLE (p - 1) := by simp [Nat.mem_primesLE]; omega
  rw [hprimes_ins, Finset.prod_insert hp_not] at h1
  -- Independence of f(p) and eulerProd f (p - 1)
  let S₀ : Finset {q : ℕ // q.Prime} := (Nat.primesLE (p - 1)).attach.image
    fun q ↦ ⟨q.1, (Nat.mem_primesLE.mp q.2).2⟩
  let p' : {q : ℕ // q.Prime} := ⟨p, hp⟩
  have hp'_not : p' ∉ S₀ := by
    simp only [S₀, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, not_exists]
    intro q hq heq
    have : q = p := congrArg Subtype.val heq
    exact hp_not (this ▸ hq)
  have hind_set := hf.iIndepFun_prime.indepFun_finset {p'} S₀
    (Finset.disjoint_singleton_left.mpr hp'_not) (fun q ↦ hf.measurable q.1)
  let φ₁ : (({p'} : Finset {q : ℕ // q.Prime}) → ℂ) → ℝ := fun x ↦
    ‖(1 - x ⟨p', Finset.mem_singleton_self p'⟩ *
      (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2
  let φ₂ : (S₀ → ℂ) → ℝ := fun x ↦
    ‖∏ q : S₀, (1 - x q * (q.1.1 : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2
  have hφ₁_meas : Measurable φ₁ :=
    (((measurable_const.sub ((measurable_pi_apply
      (X := fun _ : ({p'} : Finset {q : ℕ // q.Prime}) ↦ ℂ)
      ⟨p', Finset.mem_singleton_self p'⟩).mul_const _)).inv).norm).pow_const 2
  have hφ₂_meas : Measurable φ₂ :=
    ((Finset.measurable_prod _ fun q _ ↦
      (measurable_const.sub ((measurable_pi_apply q).mul_const _)).inv).norm).pow_const 2
  have hcomp := hind_set.comp hφ₁_meas hφ₂_meas
  have hprod_prev : ∀ ω,
      (‖∏ q : S₀, (1 - f q.1.1 ω * (q.1.1 : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2) =
      ‖eulerProd f ((p - 1 : ℕ) : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 := fun ω ↦ by
    rw [hf.eulerProd_eq_prod hy0 (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω, hfloor_pm1]
    congr 2
    exact prod_primeSubtype_image_eq (Nat.primesLE (p - 1))
      (fun q hq ↦ (Nat.mem_primesLE.mp hq).2)
      (fun q ↦ (1 - f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹)
  have hind_pair : IndepFun
      (fun ω ↦ ‖(1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2)
      (fun ω ↦ ‖eulerProd f ((p - 1 : ℕ) : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2) μ :=
    hcomp.congr (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall hprod_prev)
  have hm1 : Measurable
      (fun ω ↦ ‖(1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2) :=
    (((measurable_const.sub ((hf.measurable p).mul_const _)).inv).norm).pow_const 2
  have hm2 : Measurable
      (fun ω ↦ ‖eulerProd f ((p - 1 : ℕ) : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2) := by
    have heq : (fun ω ↦ ‖eulerProd f ((p - 1 : ℕ) : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2) =
        fun ω ↦ ‖∏ q ∈ Nat.primesLE (p - 1),
          (1 - f q ω * (q : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2 :=
      funext fun ω ↦ by
        rw [hf.eulerProd_eq_prod hy0 (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω,
          hfloor_pm1]
    rw [heq]
    exact ((Finset.measurable_prod _ fun q _ ↦
      (measurable_const.sub ((hf.measurable q).mul_const _)).inv).norm).pow_const 2
  have hmul := hind_pair.integral_mul_eq_mul_integral hm1.aestronglyMeasurable
    hm2.aestronglyMeasurable
  simp only [Pi.mul_apply] at hmul
  have hnorm_split : (fun ω ↦ ‖eulerProd f (p : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2) =
      fun ω ↦ ‖(1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2 *
        ‖eulerProd f ((p - 1 : ℕ) : ℝ) ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 :=
    funext fun ω ↦ by
      rw [hsplit_e ω, norm_mul, mul_pow, mul_comm]
  rw [hnorm_split, hmul, h0] at h1
  have hpos_prod : 0 < ∏ q ∈ Nat.primesLE (p - 1), (1 - 1 / (q : ℝ))⁻¹ :=
    Finset.prod_pos fun q hq ↦ by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.two_le
      have : 1 / (q : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) hq2
      exact inv_pos.mpr (by linarith)
  exact mul_right_cancel₀ hpos_prod.ne' h1

/-- Single-prime Rademacher second-moment identity:
$\mathbb{E}[|1 + f(p) p^{-1/2 - it}|^2] = 1 + 1/p$. -/
theorem IsRademacherRandomMult.integral_norm_sq_prime {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsRademacherRandomMult μ f)
    {p : ℕ} (hp : p.Prime) (t : ℝ) :
    ∫ ω, ‖1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ ^ 2 ∂μ =
      1 + 1 / (p : ℝ) := by
  have := hf.isProbabilityMeasure
  set z : ℂ := (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))
  have hz_norm : ‖z‖ ^ 2 = 1 / (p : ℝ) := by
    rw [norm_prime_cpow_half p hp t, inv_pow, Real.sq_sqrt (Nat.cast_nonneg p), one_div]
  have hpt : ∀ ω, ‖1 + f p ω * z‖ ^ 2 =
      (1 + 1 / (p : ℝ)) + 2 * (f p ω).re * z.re := fun ω ↦ by
    have hnorm : ‖1 + f p ω * z‖ ^ 2 = (1 + (f p ω * z).re) ^ 2 + (f p ω * z).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 / (p : ℝ) := by
      rw [← hz_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rcases hf.prime_eq_one_or_neg_one hp ω with h1 | h1
    · rw [hnorm, h1, one_mul, Complex.one_re]
      linarith
    · rw [hnorm, h1, neg_one_mul]
      simp only [Complex.neg_re, Complex.neg_im, Complex.one_re]
      linarith
  simp_rw [hpt]
  have hre_int : Integrable (fun ω ↦ (f p ω).re) μ :=
    Integrable.of_bound
      (Complex.continuous_re.measurable.comp (hf.measurable p)).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm (f p ω)).trans (hf.norm_prime hp ω).le)
  have hre_mean : ∫ ω, (f p ω).re ∂μ = 0 := by
    have h0 := hf.integral_prime_eq_zero hp
    have := congrArg Complex.re h0
    rw [Complex.zero_re] at this
    have hre_eq : (∫ ω, f p ω ∂μ).re = ∫ ω, (f p ω).re ∂μ :=
      (Complex.reCLM.integral_comp_comm (hf.isRandomMultiplicative.integrable p)).symm
    linarith
  rw [integral_add (integrable_const _) ((hre_int.const_mul 2).mul_const z.re),
    integral_const, integral_mul_const, integral_const_mul, hre_mean]
  simp

/-- Second-moment identity for finite-prime-set Steinhaus Euler products:
$\mathbb{E}[|F_S(1/2 + it)|^2] = \prod_{p \in S} (1 - 1/p)^{-1}$. -/
theorem IsSteinhausRandomMult.integral_norm_steinhausProd_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (t : ℝ) :
    ∫ ω, ‖steinhausProd f S t ω‖ ^ 2 ∂μ = steinhausMeanSqSet S := by
  have := hf.isProbabilityMeasure
  have hcongr : (fun ω ↦ ‖steinhausProd f S t ω‖ ^ 2) =
      fun ω ↦ ∏ p ∈ S, ‖(1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2 :=
    funext fun ω ↦ by rw [steinhausProd, norm_prod, Finset.prod_pow]
  rw [hcongr, integral_prod_of_iIndepFun hf.measurable hf.iIndepFun_prime hS
    (g := fun p w ↦ ‖(1 - w * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹‖ ^ 2)]
  · exact Finset.prod_congr rfl fun p hp ↦
      IsSteinhausRandomMult.integral_inv_norm_sq_prime hf (hS p hp) t
  · intro p _
    exact (((measurable_const.sub (measurable_id.mul_const _)).inv).norm).pow_const 2
  · intro p hp
    have hp_prime := hS p hp
    have hlt1 : (Real.sqrt (p : ℝ))⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hp_prime.one_lt)
    refine ⟨((1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ^ 2, by positivity, fun ω ↦ ?_⟩
    rw [abs_of_nonneg (sq_nonneg _), norm_inv]
    have hlow : 1 - (Real.sqrt (p : ℝ))⁻¹ ≤
        ‖1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ := by
      have htri := norm_sub_norm_le (1 : ℂ)
        (f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
      rw [norm_one, norm_mul, hf.norm_prime hp_prime ω, one_mul,
        norm_prime_cpow_half p hp_prime t] at htri
      exact htri
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) hlow) 2

/-- Second-moment identity for finite-prime-set Rademacher Euler products:
$\mathbb{E}[|F_S(1/2 + it)|^2] = \prod_{p \in S} (1 + 1/p)$. -/
theorem IsRademacherRandomMult.integral_norm_rademacherProd_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsRademacherRandomMult μ f)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (t : ℝ) :
    ∫ ω, ‖rademacherProd f S t ω‖ ^ 2 ∂μ = rademacherMeanSqSet S := by
  have := hf.isProbabilityMeasure
  have hcongr : (fun ω ↦ ‖rademacherProd f S t ω‖ ^ 2) =
      fun ω ↦ ∏ p ∈ S, ‖1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ ^ 2 :=
    funext fun ω ↦ by rw [rademacherProd, norm_prod, Finset.prod_pow]
  rw [hcongr, integral_prod_of_iIndepFun hf.measurable hf.iIndepFun_prime hS
    (g := fun p w ↦ ‖1 + w * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ ^ 2)]
  · exact Finset.prod_congr rfl fun p hp ↦
      IsRademacherRandomMult.integral_norm_sq_prime hf (hS p hp) t
  · intro p _
    exact ((measurable_const.add (measurable_id.mul_const _)).norm).pow_const 2
  · intro p hp
    refine ⟨4, by norm_num, fun ω ↦ ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    have hnorm : ‖1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ ≤ 2 := by
      calc ‖1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖
          ≤ ‖(1 : ℂ)‖ + ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ :=
            norm_add_le _ _
        _ = 1 + (Real.sqrt (p : ℝ))⁻¹ := by
            rw [norm_one, norm_mul, hf.norm_prime (hS p hp) ω, one_mul,
              norm_prime_cpow_half p (hS p hp) t]
        _ ≤ 2 := by
            have : (Real.sqrt (p : ℝ))⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast (hS p hp).one_le))
            linarith
    nlinarith [norm_nonneg (1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))]


end PaperLib.RandomMultiplicative
