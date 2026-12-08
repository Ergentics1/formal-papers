module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleCascade
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Cavity Truncation and Multivariate Gaussian Product Continuity

Provides:
1. Symmetric truncation `satL` and uniform exponential-moment bounds for
   `log ∑ p_s 2 cosh(Z_s + h)` (`abs_integral_log_sum_two_cosh_sub_satL`) and
   `log ∑ p_s exp(Y_s)` (`abs_integral_log_sum_exp_sub_satL`) under arbitrary finite convex
   weights `p`.
2. Hadamard product PSD closure (`posSemidef_hadamard`), weak continuity
   (`tendsto_gaussProdExpect_of_tendsto`) and compact uniform continuity
   (`exists_delta_gaussProdExpect`) of multivariate Gaussian product expectations
   `gaussProdExpect f r S` on PSD matrices, and law transfer `integral_prod_eq_gaussProdExpect`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set BoundedContinuousFunction
open scoped Topology ENNReal Matrix

namespace ProbabilityTheory

/-! ### Truncation of Gaussian cavity log-sum-exp observables -/

section CavityTruncation

/-- Symmetric clipping `max (-L) (min L x)` onto `[-L, L]`. -/
def satL (L x : ℝ) : ℝ := max (-L) (min L x)

lemma satL_def (L x : ℝ) : satL L x = max (-L) (min L x) := rfl

@[fun_prop]
lemma continuous_satL (L : ℝ) : Continuous (satL L) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma abs_satL_le {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : |satL L x| ≤ L := by
  dsimp only [satL]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma abs_satL_le_abs {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : |satL L x| ≤ |x| := by
  by_cases hx : |x| ≤ L
  · dsimp only [satL]
    rw [abs_le] at hx
    rw [min_eq_right hx.2, max_eq_right hx.1]
  · push Not at hx
    exact (abs_satL_le hL x).trans hx.le

lemma satL_eq_self {L x : ℝ} (hx : |x| ≤ L) : satL L x = x := by
  dsimp only [satL]
  rw [abs_le] at hx
  rw [min_eq_right hx.2, max_eq_right hx.1]

lemma two_cosh_satL_mem_Icc {L : ℝ} (hL : 0 ≤ L) (h z : ℝ) :
    2 * Real.cosh (satL L z + h) ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)) := by
  refine ⟨by linarith [Real.one_le_cosh (satL L z + h)], ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.cosh_abs (satL L z + h)]
  exact Real.cosh_le_cosh.mpr <| by
    rw [abs_abs, abs_of_nonneg (add_nonneg hL (abs_nonneg h))]
    exact (abs_add_le _ _).trans (add_le_add (abs_satL_le hL z) le_rfl)

lemma exp_satL_mem_Icc {L : ℝ} (hL : 0 ≤ L) (y : ℝ) :
    Real.exp (satL L y) ∈ Set.Icc (Real.exp (-L)) (Real.exp L) := by
  have hle := abs_le.mp (abs_satL_le hL y)
  exact ⟨Real.exp_le_exp.mpr hle.1, Real.exp_le_exp.mpr hle.2⟩

private lemma abs_log_sub_log_le {m A B : ℝ} (hm : 0 < m) (hA : m ≤ A) (hB : m ≤ B) :
    |Real.log B - Real.log A| ≤ |B - A| / m := by
  have hAp : 0 < A := hm.trans_le hA
  have hBp : 0 < B := hm.trans_le hB
  rw [abs_le]
  constructor
  · have h1 : Real.log (A / B) ≤ A / B - 1 := Real.log_le_sub_one_of_pos (div_pos hAp hBp)
    rw [Real.log_div hAp.ne' hBp.ne'] at h1
    have h2 : (A - B) / B ≤ |B - A| / m := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul ((abs_sub_comm A B ▸ le_abs_self (A - B)))
        (inv_anti₀ hm hB) (inv_nonneg.mpr hBp.le) (abs_nonneg _)
    have hAB : A / B - 1 = (A - B) / B := by field_simp [hBp.ne']
    linarith
  · have h1 : Real.log (B / A) ≤ B / A - 1 := Real.log_le_sub_one_of_pos (div_pos hBp hAp)
    rw [Real.log_div hBp.ne' hAp.ne'] at h1
    have h2 : (B - A) / A ≤ |B - A| / m := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul (le_abs_self _) (inv_anti₀ hm hA)
        (inv_nonneg.mpr hAp.le) (abs_nonneg _)
    have hBA : B / A - 1 = (B - A) / A := by field_simp [hAp.ne']
    linarith

private lemma inv_sum_mul_exp_le {S : Type*} [Fintype S] (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s : S, p s = 1) (y : S → ℝ) :
    (∑ s : S, p s * Real.exp (y s))⁻¹ ≤ ∑ s : S, p s * Real.exp (-y s) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
    (fun s ↦ Real.sqrt (p s * Real.exp (y s)))
    (fun s ↦ Real.sqrt (p s * Real.exp (-y s)))
  have hlhs : (∑ s : S, Real.sqrt (p s * Real.exp (y s)) *
      Real.sqrt (p s * Real.exp (-y s))) = 1 := by
    calc ∑ s : S, Real.sqrt (p s * Real.exp (y s)) * Real.sqrt (p s * Real.exp (-y s))
        = ∑ s : S, Real.sqrt (p s ^ 2 * (Real.exp (y s) * Real.exp (-y s))) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Real.sqrt_mul (mul_nonneg (hp s) (Real.exp_pos _).le)]
          congr 1; ring
      _ = ∑ s : S, p s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, Real.sqrt_sq (hp s)]
      _ = 1 := hp1
  have hr1 : (∑ s : S, Real.sqrt (p s * Real.exp (y s)) ^ 2) =
      ∑ s : S, p s * Real.exp (y s) :=
    Finset.sum_congr rfl fun s _ ↦ Real.sq_sqrt (mul_nonneg (hp s) (Real.exp_pos _).le)
  have hr2 : (∑ s : S, Real.sqrt (p s * Real.exp (-y s)) ^ 2) =
      ∑ s : S, p s * Real.exp (-y s) :=
    Finset.sum_congr rfl fun s _ ↦ Real.sq_sqrt (mul_nonneg (hp s) (Real.exp_pos _).le)
  rw [hlhs, one_pow, hr1, hr2] at hcs
  have hpos : 0 < ∑ s : S, p s * Real.exp (y s) := by
    by_contra hle
    push Not at hle
    have h0 : ∑ s : S, p s * Real.exp (y s) = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hp s) (Real.exp_pos _).le)
    rw [h0, zero_mul] at hcs
    linarith
  exact (inv_le_iff_one_le_mul₀' hpos).mpr hcs

lemma integral_exp_mul_abs_gaussianReal_le {v c : ℝ} (_hc : 0 ≤ c) :
    ∫ z : ℝ, Real.exp (c * |z|) ∂gaussianReal 0 v.toNNReal ≤
      2 * Real.exp (c ^ 2 * max v 0 / 2) := by
  have hmgf (t : ℝ) : (∫ z : ℝ, Real.exp (t * z) ∂gaussianReal 0 v.toNNReal) =
      Real.exp ((v.toNNReal : ℝ) * t ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := v.toNNReal)) t
  have hint (t : ℝ) : Integrable (fun z : ℝ ↦ Real.exp (t * z)) (gaussianReal 0 v.toNNReal) :=
    integrable_exp_mul_gaussianReal t
  have hle : ∀ z : ℝ, Real.exp (c * |z|) ≤ Real.exp (c * z) + Real.exp ((-c) * z) := fun z ↦ by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hz, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hint_abs : Integrable (fun z : ℝ ↦ Real.exp (c * |z|)) (gaussianReal 0 v.toNNReal) := by
    refine (hint c |>.add (hint (-c))).mono
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact hle z
  calc ∫ z : ℝ, Real.exp (c * |z|) ∂gaussianReal 0 v.toNNReal
      ≤ ∫ z : ℝ, (Real.exp (c * z) + Real.exp ((-c) * z)) ∂gaussianReal 0 v.toNNReal :=
        integral_mono hint_abs ((hint c).add (hint (-c))) hle
    _ = (∫ z : ℝ, Real.exp (c * z) ∂gaussianReal 0 v.toNNReal) +
          (∫ z : ℝ, Real.exp ((-c) * z) ∂gaussianReal 0 v.toNNReal) :=
        integral_add (hint c) (hint (-c))
    _ = 2 * Real.exp ((v.toNNReal : ℝ) * c ^ 2 / 2) := by
        rw [hmgf c, hmgf (-c), neg_sq]; ring
    _ = 2 * Real.exp (c ^ 2 * max v 0 / 2) := by
        rw [Real.coe_toNNReal']; congr 2; ring

lemma integrable_log_sum_two_cosh {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s : S, p s = 1) (h : ℝ) {Z : Ω → S → ℝ} {v : S → ℝ}
    (hZm : ∀ s, Measurable (fun ω ↦ Z ω s))
    (hZlaw : ∀ s, P.map (fun ω ↦ Z ω s) = gaussianReal 0 (v s).toNNReal) :
    Integrable (fun ω ↦ Real.log (∑ s : S, p s * (2 * Real.cosh (Z ω s + h)))) P := by
  have hint_abs (s : S) : Integrable (fun ω ↦ |Z ω s|) P := by
    have hmp : MeasurePreserving (fun ω ↦ Z ω s) P (gaussianReal 0 (v s).toNNReal) :=
      ⟨hZm s, hZlaw s⟩
    exact ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving hmp).integrable
      one_le_two
  have hdom : Integrable (fun ω ↦ Real.log 2 + |h| + ∑ s : S, |Z ω s|) P :=
    ((integrable_const _).add (integrable_const _)).add
      (integrable_finsetSum _ fun s _ ↦ hint_abs s)
  have hmeas : Measurable (fun ω ↦ Real.log (∑ s : S, p s * (2 * Real.cosh (Z ω s + h)))) :=
    Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun s _ ↦
      measurable_const.mul (measurable_const.mul (Real.continuous_cosh.measurable.comp
        ((hZm s).add measurable_const))))
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have hlo : 2 ≤ ∑ s : S, p s * (2 * Real.cosh (Z ω s + h)) := by
    calc (2 : ℝ) = ∑ s : S, p s * 2 := by rw [← Finset.sum_mul, hp1, one_mul]
      _ ≤ ∑ s : S, p s * (2 * Real.cosh (Z ω s + h)) := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (by linarith [Real.one_le_cosh (Z ω s + h)]) (hp s)
  have hhi : ∑ s : S, p s * (2 * Real.cosh (Z ω s + h)) ≤
      2 * Real.exp (|h| + ∑ t : S, |Z ω t|) := by
    calc ∑ s : S, p s * (2 * Real.cosh (Z ω s + h))
        ≤ ∑ s : S, p s * (2 * Real.exp (|h| + ∑ t : S, |Z ω t|)) := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hp s)
          have hc : Real.cosh (Z ω s + h) ≤ Real.exp |Z ω s + h| := by
            rw [Real.cosh_eq]
            have h1 := Real.exp_le_exp.mpr (le_abs_self (Z ω s + h))
            have h2 := Real.exp_le_exp.mpr (neg_le_abs (Z ω s + h))
            linarith
          have habs : |Z ω s + h| ≤ |h| + ∑ t : S, |Z ω t| := by
            calc |Z ω s + h| ≤ |Z ω s| + |h| := abs_add_le _ _
              _ ≤ (∑ t : S, |Z ω t|) + |h| :=
                add_le_add_left (Finset.single_le_sum (fun t _ ↦ abs_nonneg (Z ω t))
                  (Finset.mem_univ s)) _
              _ = |h| + ∑ t : S, |Z ω t| := add_comm _ _
          exact mul_le_mul_of_nonneg_left (hc.trans (Real.exp_le_exp.mpr habs)) zero_le_two
      _ = 2 * Real.exp (|h| + ∑ t : S, |Z ω t|) := by rw [← Finset.sum_mul, hp1, one_mul]
  rw [Real.norm_eq_abs, abs_le]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsum_nn : 0 ≤ ∑ t : S, |Z ω t| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  constructor
  · have h1 := Real.log_le_log zero_lt_two hlo
    linarith [abs_nonneg h]
  · have h1 := Real.log_le_log (by linarith) hhi
    rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp] at h1
    linarith

lemma integrable_log_sum_exp {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s : S, p s = 1) {Y : Ω → S → ℝ} {v : S → ℝ}
    (hYm : ∀ s, Measurable (fun ω ↦ Y ω s))
    (hYlaw : ∀ s, P.map (fun ω ↦ Y ω s) = gaussianReal 0 (v s).toNNReal) :
    Integrable (fun ω ↦ Real.log (∑ s : S, p s * Real.exp (Y ω s))) P := by
  have hint_abs (s : S) : Integrable (fun ω ↦ |Y ω s|) P := by
    have hmp : MeasurePreserving (fun ω ↦ Y ω s) P (gaussianReal 0 (v s).toNNReal) :=
      ⟨hYm s, hYlaw s⟩
    exact ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving hmp).integrable
      one_le_two
  have hdom : Integrable (fun ω ↦ ∑ s : S, |Y ω s|) P :=
    integrable_finsetSum _ fun s _ ↦ hint_abs s
  have hmeas : Measurable (fun ω ↦ Real.log (∑ s : S, p s * Real.exp (Y ω s))) :=
    Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun s _ ↦
      measurable_const.mul (Real.continuous_exp.measurable.comp (hYm s)))
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have hlo : Real.exp (-∑ t : S, |Y ω t|) ≤ ∑ s : S, p s * Real.exp (Y ω s) := by
    calc Real.exp (-∑ t : S, |Y ω t|)
        = ∑ s : S, p s * Real.exp (-∑ t : S, |Y ω t|) := by
          rw [← Finset.sum_mul, hp1, one_mul]
      _ ≤ ∑ s : S, p s * Real.exp (Y ω s) := by
          refine Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hp s)
          have h1 := neg_abs_le (Y ω s)
          have h2 : |Y ω s| ≤ ∑ t : S, |Y ω t| :=
            Finset.single_le_sum (fun t _ ↦ abs_nonneg (Y ω t)) (Finset.mem_univ s)
          linarith
  have hhi : ∑ s : S, p s * Real.exp (Y ω s) ≤ Real.exp (∑ t : S, |Y ω t|) := by
    calc ∑ s : S, p s * Real.exp (Y ω s)
        ≤ ∑ s : S, p s * Real.exp (∑ t : S, |Y ω t|) := by
          refine Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hp s)
          exact (le_abs_self _).trans
            (Finset.single_le_sum (fun t _ ↦ abs_nonneg (Y ω t)) (Finset.mem_univ s))
      _ = Real.exp (∑ t : S, |Y ω t|) := by rw [← Finset.sum_mul, hp1, one_mul]
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have h1 := Real.log_le_log (Real.exp_pos _) hlo
    rwa [Real.log_exp] at h1
  · have h1 := Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi
    rwa [Real.log_exp] at h1

private lemma abs_two_cosh_sub_satL_le {L : ℝ} (hL : 0 ≤ L) (h z : ℝ) :
    |2 * Real.cosh (z + h) - 2 * Real.cosh (satL L z + h)| ≤
      4 * Real.exp (|h| - L / 2) * Real.exp ((3 / 2 : ℝ) * |z|) := by
  by_cases hz : |z| ≤ L
  · rw [satL_eq_self hz, sub_self, abs_zero]
    positivity
  · push Not at hz
    have h1 : 2 * Real.cosh (z + h) ≤ 2 * Real.exp (|h| + |z|) := by
      rw [Real.cosh_eq]
      have ha : Real.exp (z + h) ≤ Real.exp (|h| + |z|) :=
        Real.exp_le_exp.mpr (by linarith [le_abs_self z, le_abs_self h])
      have hb : Real.exp (-(z + h)) ≤ Real.exp (|h| + |z|) :=
        Real.exp_le_exp.mpr (by linarith [neg_le_abs z, neg_le_abs h])
      linarith
    have h2 : 2 * Real.cosh (satL L z + h) ≤ 2 * Real.exp (|h| + |z|) := by
      rw [Real.cosh_eq]
      have hsat := abs_le.mp (abs_satL_le_abs hL z)
      have ha : Real.exp (satL L z + h) ≤ Real.exp (|h| + |z|) :=
        Real.exp_le_exp.mpr (by linarith [le_abs_self h])
      have hb : Real.exp (-(satL L z + h)) ≤ Real.exp (|h| + |z|) :=
        Real.exp_le_exp.mpr (by linarith [neg_le_abs h])
      linarith
    have hdiff : |2 * Real.cosh (z + h) - 2 * Real.cosh (satL L z + h)| ≤
        4 * Real.exp (|h| + |z|) := by
      calc |2 * Real.cosh (z + h) - 2 * Real.cosh (satL L z + h)|
          ≤ |2 * Real.cosh (z + h)| + |2 * Real.cosh (satL L z + h)| := abs_sub _ _
        _ = 2 * Real.cosh (z + h) + 2 * Real.cosh (satL L z + h) := by
          rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
        _ ≤ 4 * Real.exp (|h| + |z|) := by linarith
    refine hdiff.trans ?_
    have hexp : 4 * Real.exp (|h| + |z|) ≤
        4 * Real.exp (|h| - L / 2) * Real.exp ((3 / 2 : ℝ) * |z|) := by
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    exact hexp

private lemma abs_exp_sub_satL_le {L : ℝ} (hL : 0 ≤ L) (y : ℝ) :
    |Real.exp y - Real.exp (satL L y)| ≤
      2 * Real.exp (-L / 2) * Real.exp ((3 / 2 : ℝ) * |y|) := by
  by_cases hy : |y| ≤ L
  · rw [satL_eq_self hy, sub_self, abs_zero]; positivity
  · push Not at hy
    have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.mpr (le_abs_self y)
    have h2 : Real.exp (satL L y) ≤ Real.exp |y| :=
      Real.exp_le_exp.mpr ((abs_le.mp (abs_satL_le_abs hL y)).2)
    have hdiff : |Real.exp y - Real.exp (satL L y)| ≤ 2 * Real.exp |y| := by
      calc |Real.exp y - Real.exp (satL L y)|
          ≤ |Real.exp y| + |Real.exp (satL L y)| := abs_sub _ _
        _ = Real.exp y + Real.exp (satL L y) := by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        _ ≤ 2 * Real.exp |y| := by linarith
    refine hdiff.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem abs_integral_log_sum_two_cosh_sub_satL {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s : S, p s = 1) (h : ℝ) {L : ℝ} (hL : 0 ≤ L) {Z : Ω → S → ℝ} {v : S → ℝ} {V : ℝ}
    (hv : ∀ s, v s ≤ V) (hV : 0 ≤ V)
    (hZm : ∀ s, Measurable (fun ω ↦ Z ω s))
    (hZlaw : ∀ s, P.map (fun ω ↦ Z ω s) = gaussianReal 0 (v s).toNNReal) :
    |∫ ω, Real.log (∑ s : S, p s * (2 * Real.cosh (Z ω s + h))) ∂P -
      ∫ ω, Real.log (∑ s : S, p s * (2 * Real.cosh (satL L (Z ω s) + h))) ∂P| ≤
      4 * Real.exp (|h| - L / 2 + 9 / 8 * V) := by
  have hint1 : Integrable (fun ω ↦ Real.log (∑ s : S, p s * (2 * Real.cosh (Z ω s + h)))) P :=
    integrable_log_sum_two_cosh p hp hp1 h hZm hZlaw
  have hsat_bdd (ω : Ω) :
      |Real.log (∑ s : S, p s * (2 * Real.cosh (satL L (Z ω s) + h)))| ≤
        Real.log (2 * Real.cosh (L + |h|)) := by
    have hlo : (2 : ℝ) ≤ ∑ s : S, p s * (2 * Real.cosh (satL L (Z ω s) + h)) := by
      calc (2 : ℝ) = ∑ s : S, p s * 2 := by rw [← Finset.sum_mul, hp1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h (Z ω s)).1 (hp s)
    have hhi : ∑ s : S, p s * (2 * Real.cosh (satL L (Z ω s) + h)) ≤
        2 * Real.cosh (L + |h|) := by
      calc _ ≤ ∑ s : S, p s * (2 * Real.cosh (L + |h|)) := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h (Z ω s)).2 (hp s)
        _ = 2 * Real.cosh (L + |h|) := by rw [← Finset.sum_mul, hp1, one_mul]
    rw [abs_le]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlc : Real.log 2 ≤ Real.log (2 * Real.cosh (L + |h|)) :=
      Real.log_le_log two_pos (by linarith [Real.one_le_cosh (L + |h|)])
    constructor
    · linarith [Real.log_le_log two_pos hlo]
    · exact Real.log_le_log (by linarith) hhi
  have hint2 :
      Integrable (fun ω ↦ Real.log (∑ s : S, p s * (2 * Real.cosh (satL L (Z ω s) + h)))) P :=
    Integrable.of_bound
      ((Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun s _ ↦
        measurable_const.mul (measurable_const.mul (Real.continuous_cosh.measurable.comp
          (((continuous_satL L).measurable.comp (hZm s)).add
            measurable_const))))).aestronglyMeasurable)
      _ (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hsat_bdd ω)
  have hint_exp (s : S) :
      Integrable (fun ω ↦ Real.exp ((3 / 2 : ℝ) * |Z ω s|)) P := by
    have hmp : MeasurePreserving (fun ω ↦ Z ω s) P (gaussianReal 0 (v s).toNNReal) :=
      ⟨hZm s, hZlaw s⟩
    have hint_g : Integrable (fun z : ℝ ↦ Real.exp ((3 / 2 : ℝ) * |z|))
        (gaussianReal 0 (v s).toNNReal) := by
      have hg1 := integrable_exp_mul_gaussianReal (μ := 0) (v := (v s).toNNReal) (3 / 2 : ℝ)
      have hg2 := integrable_exp_mul_gaussianReal (μ := 0) (v := (v s).toNNReal) (-(3 / 2 : ℝ))
      refine (hg1.add hg2).mono
        ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
        Real.norm_eq_abs, abs_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos hz, mul_neg, neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    exact (integrable_map_measure
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
      hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ hint_g)
  have hint_dom : Integrable
      (fun ω ↦ 2 * Real.exp (|h| - L / 2) * ∑ s : S, p s * Real.exp ((3 / 2 : ℝ) * |Z ω s|)) P :=
    (integrable_finsetSum _ fun s _ ↦ (hint_exp s).const_mul (p s)).const_mul _
  have hpt (ω : Ω) :
      ‖Real.log (∑ s : S, p s * (2 * Real.cosh (Z ω s + h))) -
        Real.log (∑ s : S, p s * (2 * Real.cosh (satL L (Z ω s) + h)))‖ ≤
      2 * Real.exp (|h| - L / 2) * ∑ s : S, p s * Real.exp ((3 / 2 : ℝ) * |Z ω s|) := by
    rw [Real.norm_eq_abs]
    have hA : (2 : ℝ) ≤ ∑ s : S, p s * (2 * Real.cosh (satL L (Z ω s) + h)) := by
      calc (2 : ℝ) = ∑ s : S, p s * 2 := by rw [← Finset.sum_mul, hp1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h (Z ω s)).1 (hp s)
    have hB : (2 : ℝ) ≤ ∑ s : S, p s * (2 * Real.cosh (Z ω s + h)) := by
      calc (2 : ℝ) = ∑ s : S, p s * 2 := by rw [← Finset.sum_mul, hp1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (by linarith [Real.one_le_cosh (Z ω s + h)]) (hp s)
    refine (abs_log_sub_log_le two_pos hA hB).trans ?_
    rw [div_le_iff₀ two_pos]
    calc |(∑ s : S, p s * (2 * Real.cosh (Z ω s + h))) -
          (∑ s : S, p s * (2 * Real.cosh (satL L (Z ω s) + h)))|
        = |∑ s : S, p s * (2 * Real.cosh (Z ω s + h) -
            2 * Real.cosh (satL L (Z ω s) + h))| := by
          congr 1; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ ≤ ∑ s : S, |p s * (2 * Real.cosh (Z ω s + h) -
            2 * Real.cosh (satL L (Z ω s) + h))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : S, p s * |2 * Real.cosh (Z ω s + h) -
            2 * Real.cosh (satL L (Z ω s) + h)| := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hp s)]
      _ ≤ ∑ s : S, p s * (4 * Real.exp (|h| - L / 2) * Real.exp ((3 / 2 : ℝ) * |Z ω s|)) :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (abs_two_cosh_sub_satL_le hL h (Z ω s)) (hp s)
      _ = (2 * Real.exp (|h| - L / 2) * ∑ s : S, p s * Real.exp ((3 / 2 : ℝ) * |Z ω s|)) * 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
  calc |∫ ω, Real.log (∑ s : S, p s * (2 * Real.cosh (Z ω s + h))) ∂P -
        ∫ ω, Real.log (∑ s : S, p s * (2 * Real.cosh (satL L (Z ω s) + h))) ∂P|
      = ‖∫ ω, (Real.log (∑ s : S, p s * (2 * Real.cosh (Z ω s + h))) -
          Real.log (∑ s : S, p s * (2 * Real.cosh (satL L (Z ω s) + h)))) ∂P‖ := by
        rw [integral_sub hint1 hint2, Real.norm_eq_abs]
    _ ≤ ∫ ω, ‖Real.log (∑ s : S, p s * (2 * Real.cosh (Z ω s + h))) -
          Real.log (∑ s : S, p s * (2 * Real.cosh (satL L (Z ω s) + h)))‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, 2 * Real.exp (|h| - L / 2) * ∑ s : S, p s * Real.exp ((3 / 2 : ℝ) * |Z ω s|) ∂P :=
        integral_mono (hint1.sub hint2).norm hint_dom hpt
    _ = 2 * Real.exp (|h| - L / 2) * ∑ s : S, p s * ∫ ω, Real.exp ((3 / 2 : ℝ) * |Z ω s|) ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun s _ ↦ (hint_exp s).const_mul (p s)]
        congr 1; exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul (p s) _
    _ ≤ 2 * Real.exp (|h| - L / 2) *
          ∑ s : S, p s * (2 * Real.exp ((3 / 2 : ℝ) ^ 2 * V / 2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left ?_ (hp s)) (by positivity)
        have hmap : (∫ ω, Real.exp ((3 / 2 : ℝ) * |Z ω s|) ∂P) =
            ∫ z : ℝ, Real.exp ((3 / 2 : ℝ) * |z|) ∂gaussianReal 0 (v s).toNNReal := by
          rw [← hZlaw s]
          exact (integral_map (hZm s).aemeasurable
            (Real.continuous_exp.comp
              (continuous_const.mul continuous_abs)).aestronglyMeasurable).symm
        rw [hmap]
        refine (integral_exp_mul_abs_gaussianReal_le (v := v s) (by norm_num)).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          gcongr; exact max_le (hv s) hV)) zero_le_two
    _ = 4 * Real.exp (|h| - L / 2 + 9 / 8 * V) := by
        rw [← Finset.sum_mul, hp1, one_mul,
          show (3 / 2 : ℝ) ^ 2 * V / 2 = 9 / 8 * V by ring]
        rw [show (2 : ℝ) * Real.exp (|h| - L / 2) * (2 * Real.exp (9 / 8 * V)) =
            4 * (Real.exp (|h| - L / 2) * Real.exp (9 / 8 * V)) by ring, ← Real.exp_add]

theorem abs_integral_log_sum_exp_sub_satL {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s : S, p s = 1) {L : ℝ} (hL : 0 ≤ L) {Y : Ω → S → ℝ} {v : S → ℝ} {V : ℝ}
    (hv : ∀ s, v s ≤ V) (hV : 0 ≤ V)
    (hYm : ∀ s, Measurable (fun ω ↦ Y ω s))
    (hYlaw : ∀ s, P.map (fun ω ↦ Y ω s) = gaussianReal 0 (v s).toNNReal) :
    |∫ ω, Real.log (∑ s : S, p s * Real.exp (Y ω s)) ∂P -
      ∫ ω, Real.log (∑ s : S, p s * Real.exp (satL L (Y ω s))) ∂P| ≤
      8 * Real.exp (-L / 2 + 9 / 2 * V) := by
  have hint1 : Integrable (fun ω ↦ Real.log (∑ s : S, p s * Real.exp (Y ω s))) P :=
    integrable_log_sum_exp p hp hp1 hYm hYlaw
  have hsat_bdd (ω : Ω) :
      |Real.log (∑ s : S, p s * Real.exp (satL L (Y ω s)))| ≤ L := by
    have hlo : Real.exp (-L) ≤ ∑ s : S, p s * Real.exp (satL L (Y ω s)) := by
      calc Real.exp (-L) = ∑ s : S, p s * Real.exp (-L) := by rw [← Finset.sum_mul, hp1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL (Y ω s)).1 (hp s)
    have hhi : ∑ s : S, p s * Real.exp (satL L (Y ω s)) ≤ Real.exp L := by
      calc _ ≤ ∑ s : S, p s * Real.exp L := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL (Y ω s)).2 (hp s)
        _ = Real.exp L := by rw [← Finset.sum_mul, hp1, one_mul]
    rw [abs_le]
    constructor
    · have h1 := Real.log_le_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at h1
    · have h1 := Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi; rwa [Real.log_exp] at h1
  have hint2 : Integrable (fun ω ↦ Real.log (∑ s : S, p s * Real.exp (satL L (Y ω s)))) P :=
    Integrable.of_bound
      ((Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun s _ ↦
        measurable_const.mul (Real.continuous_exp.measurable.comp
          ((continuous_satL L).measurable.comp (hYm s))))).aestronglyMeasurable)
      L (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hsat_bdd ω)
  have hint_exp (c : ℝ) (s : S) : Integrable (fun ω ↦ Real.exp (c * |Y ω s|)) P := by
    have hmp : MeasurePreserving (fun ω ↦ Y ω s) P (gaussianReal 0 (v s).toNNReal) :=
      ⟨hYm s, hYlaw s⟩
    have hint_g : Integrable (fun y : ℝ ↦ Real.exp (c * |y|))
        (gaussianReal 0 (v s).toNNReal) := by
      have hg1 := integrable_exp_mul_gaussianReal (μ := 0) (v := (v s).toNNReal) c
      have hg2 := integrable_exp_mul_gaussianReal (μ := 0) (v := (v s).toNNReal) (-c)
      refine (hg1.add hg2).mono
        ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
        Real.norm_eq_abs, abs_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos hy, mul_neg, neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    exact (integrable_map_measure
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
      hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ hint_g)
  have hint_dom : Integrable (fun ω ↦ 2 * Real.exp (-L / 2) * ∑ s : S, p s *
      (Real.exp (2 * |Y ω s|) + Real.exp (3 * |Y ω s|))) P :=
    (integrable_finsetSum _ fun s _ ↦
      ((hint_exp 2 s).add (hint_exp 3 s)).const_mul (p s)).const_mul _
  have hpt (ω : Ω) :
      ‖Real.log (∑ s : S, p s * Real.exp (Y ω s)) -
        Real.log (∑ s : S, p s * Real.exp (satL L (Y ω s)))‖ ≤
      2 * Real.exp (-L / 2) * ∑ s : S, p s *
        (Real.exp (2 * |Y ω s|) + Real.exp (3 * |Y ω s|)) := by
    rw [Real.norm_eq_abs]
    let m : ℝ := min (∑ s : S, p s * Real.exp (satL L (Y ω s)))
      (∑ s : S, p s * Real.exp (Y ω s))
    have hm_pos : 0 < m := lt_min
      (lt_of_lt_of_le (Real.exp_pos (-L)) (by
        calc Real.exp (-L) = ∑ s : S, p s * Real.exp (-L) := by rw [← Finset.sum_mul, hp1, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL (Y ω s)).1 (hp s)))
      (by
        have hex : ∃ s₀ : S, 0 < p s₀ := by
          by_contra h0
          push Not at h0
          have hsum0 : ∑ s : S, p s = 0 := Finset.sum_eq_zero fun s _ ↦ le_antisymm (h0 s) (hp s)
          linarith [hp1]
        obtain ⟨s₀, hs₀⟩ := hex
        exact lt_of_lt_of_le (mul_pos hs₀ (Real.exp_pos _))
          (Finset.single_le_sum (fun s _ ↦ mul_nonneg (hp s) (Real.exp_pos _).le)
            (Finset.mem_univ s₀)))
    have hlog_le := abs_log_sub_log_le hm_pos (min_le_left _ _) (min_le_right _ _)
    have hinv_le : m⁻¹ ≤ ∑ s : S, p s * (2 * Real.exp |Y ω s|) := by
      have h1 : (∑ s : S, p s * Real.exp (satL L (Y ω s)))⁻¹ ≤
          ∑ s : S, p s * Real.exp (-satL L (Y ω s)) := inv_sum_mul_exp_le p hp hp1 _
      have h2 : (∑ s : S, p s * Real.exp (Y ω s))⁻¹ ≤
          ∑ s : S, p s * Real.exp (-Y ω s) := inv_sum_mul_exp_le p hp hp1 _
      have h3 : ∑ s : S, p s * Real.exp (-satL L (Y ω s)) ≤ ∑ s : S, p s * Real.exp |Y ω s| :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr ((abs_le.mp (abs_satL_le_abs hL (Y ω s))).1 |> fun h ↦ by linarith))
          (hp s)
      have h4 : ∑ s : S, p s * Real.exp (-Y ω s) ≤ ∑ s : S, p s * Real.exp |Y ω s| :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_abs _)) (hp s)
      have hsum_eq : ∑ s : S, p s * (2 * Real.exp |Y ω s|) =
          ∑ s : S, p s * Real.exp |Y ω s| + ∑ s : S, p s * Real.exp |Y ω s| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hsum_eq]
      rcases le_total (∑ s : S, p s * Real.exp (satL L (Y ω s)))
          (∑ s : S, p s * Real.exp (Y ω s)) with hle | hle
      · rw [show m = ∑ s : S, p s * Real.exp (satL L (Y ω s)) from min_eq_left hle]
        exact h1.trans (h3.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦
          mul_nonneg (hp s) (Real.exp_pos _).le)))
      · rw [show m = ∑ s : S, p s * Real.exp (Y ω s) from min_eq_right hle]
        exact h2.trans (h4.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun s _ ↦
          mul_nonneg (hp s) (Real.exp_pos _).le)))
    have hdiff_le : |(∑ s : S, p s * Real.exp (Y ω s)) -
          (∑ s : S, p s * Real.exp (satL L (Y ω s)))| ≤
        2 * Real.exp (-L / 2) * ∑ t : S, p t * Real.exp ((3 / 2 : ℝ) * |Y ω t|) := by
      calc |(∑ s : S, p s * Real.exp (Y ω s)) -
            (∑ s : S, p s * Real.exp (satL L (Y ω s)))|
          = |∑ s : S, p s * (Real.exp (Y ω s) - Real.exp (satL L (Y ω s)))| := by
            congr 1; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
        _ ≤ ∑ s : S, p s * |Real.exp (Y ω s) - Real.exp (satL L (Y ω s))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (hp s)]
        _ ≤ ∑ s : S, p s * (2 * Real.exp (-L / 2) * Real.exp ((3 / 2 : ℝ) * |Y ω s|)) :=
            Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left (abs_exp_sub_satL_le hL (Y ω s)) (hp s)
        _ = 2 * Real.exp (-L / 2) * ∑ s : S, p s * Real.exp ((3 / 2 : ℝ) * |Y ω s|) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
    refine hlog_le.trans ?_
    rw [div_eq_mul_inv]
    calc |(∑ s : S, p s * Real.exp (Y ω s)) -
          (∑ s : S, p s * Real.exp (satL L (Y ω s)))| * m⁻¹
        ≤ (2 * Real.exp (-L / 2) * ∑ t : S, p t * Real.exp ((3 / 2 : ℝ) * |Y ω t|)) *
            (∑ s : S, p s * (2 * Real.exp |Y ω s|)) :=
          mul_le_mul hdiff_le hinv_le (inv_nonneg.mpr hm_pos.le)
            (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hp t) (Real.exp_pos _).le))
      _ = 2 * Real.exp (-L / 2) * ∑ s : S, ∑ t : S, p s * p t *
            (2 * (Real.exp |Y ω s| * Real.exp ((3 / 2 : ℝ) * |Y ω t|))) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
      _ ≤ 2 * Real.exp (-L / 2) * ∑ s : S, ∑ t : S, p s * p t *
            (Real.exp (2 * |Y ω s|) + Real.exp (3 * |Y ω t|)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp s) (hp t))) (by positivity)
          have ham := two_mul_le_add_sq (Real.exp |Y ω s|) (Real.exp ((3 / 2 : ℝ) * |Y ω t|))
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul] at ham
          have h3 : ((2 : ℕ) : ℝ) * ((3 / 2 : ℝ) * |Y ω t|) = 3 * |Y ω t| := by norm_num; ring
          have h2 : ((2 : ℕ) : ℝ) * |Y ω s| = 2 * |Y ω s| := by norm_num
          rw [h2, h3] at ham
          linarith
      _ = 2 * Real.exp (-L / 2) * ∑ s : S, p s *
            (Real.exp (2 * |Y ω s|) + Real.exp (3 * |Y ω s|)) := by
          congr 1
          have hs1 : ∑ s : S, ∑ t : S, p s * p t * Real.exp (2 * |Y ω s|) =
              ∑ s : S, p s * Real.exp (2 * |Y ω s|) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, hp1, mul_one]
          have hs2 : ∑ s : S, ∑ t : S, p s * p t * Real.exp (3 * |Y ω t|) =
              ∑ t : S, p t * Real.exp (3 * |Y ω t|) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Finset.sum_mul, ← Finset.sum_mul, hp1, one_mul]
          simp_rw [mul_add, Finset.sum_add_distrib, hs1, hs2]
  calc |∫ ω, Real.log (∑ s : S, p s * Real.exp (Y ω s)) ∂P -
        ∫ ω, Real.log (∑ s : S, p s * Real.exp (satL L (Y ω s))) ∂P|
      = ‖∫ ω, (Real.log (∑ s : S, p s * Real.exp (Y ω s)) -
          Real.log (∑ s : S, p s * Real.exp (satL L (Y ω s)))) ∂P‖ := by
        rw [integral_sub hint1 hint2, Real.norm_eq_abs]
    _ ≤ ∫ ω, ‖Real.log (∑ s : S, p s * Real.exp (Y ω s)) -
          Real.log (∑ s : S, p s * Real.exp (satL L (Y ω s)))‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, 2 * Real.exp (-L / 2) * ∑ s : S, p s *
          (Real.exp (2 * |Y ω s|) + Real.exp (3 * |Y ω s|)) ∂P :=
        integral_mono (hint1.sub hint2).norm hint_dom hpt
    _ = 2 * Real.exp (-L / 2) * ∑ s : S, p s *
          ((∫ ω, Real.exp (2 * |Y ω s|) ∂P) + (∫ ω, Real.exp (3 * |Y ω s|) ∂P)) := by
        rw [integral_const_mul]
        congr 1
        rw [integral_finsetSum (f := fun s ω ↦ p s * (Real.exp (2 * |Y ω s|) +
            Real.exp (3 * |Y ω s|))) Finset.univ
          (fun s _ ↦ ((hint_exp 2 s).add (hint_exp 3 s)).const_mul (p s))]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [integral_const_mul, integral_add (hint_exp 2 s) (hint_exp 3 s)]
    _ ≤ 2 * Real.exp (-L / 2) * ∑ s : S, p s *
          (2 * Real.exp ((2 : ℝ) ^ 2 * V / 2) + 2 * Real.exp ((3 : ℝ) ^ 2 * V / 2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hp s)) (by positivity)
        · have hmap : (∫ ω, Real.exp (2 * |Y ω s|) ∂P) =
              ∫ y : ℝ, Real.exp (2 * |y|) ∂gaussianReal 0 (v s).toNNReal := by
            rw [← hYlaw s]
            exact (integral_map (hYm s).aemeasurable
              (Real.continuous_exp.comp
                (continuous_const.mul continuous_abs)).aestronglyMeasurable).symm
          rw [hmap]
          refine (integral_exp_mul_abs_gaussianReal_le (v := v s) zero_le_two).trans ?_
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            gcongr; exact max_le (hv s) hV)) zero_le_two
        · have hmap : (∫ ω, Real.exp (3 * |Y ω s|) ∂P) =
              ∫ y : ℝ, Real.exp (3 * |y|) ∂gaussianReal 0 (v s).toNNReal := by
            rw [← hYlaw s]
            exact (integral_map (hYm s).aemeasurable
              (Real.continuous_exp.comp
                (continuous_const.mul continuous_abs)).aestronglyMeasurable).symm
          rw [hmap]
          refine (integral_exp_mul_abs_gaussianReal_le (v := v s) (by norm_num)).trans ?_
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            gcongr; exact max_le (hv s) hV)) zero_le_two
    _ ≤ 2 * Real.exp (-L / 2) * (2 * Real.exp (9 / 2 * V) + 2 * Real.exp (9 / 2 * V)) := by
        rw [← Finset.sum_mul, hp1, one_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
        · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
    _ = 8 * Real.exp (-L / 2 + 9 / 2 * V) := by
        rw [show 2 * Real.exp (-L / 2) * (2 * Real.exp (9 / 2 * V) + 2 * Real.exp (9 / 2 * V)) =
            8 * (Real.exp (-L / 2) * Real.exp (9 / 2 * V)) by ring_nf, ← Real.exp_add]

end CavityTruncation

/-! ### Multivariate Gaussian product expectations and Hadamard PSD closure -/

section GaussProdContinuity

/-- Entrywise Hadamard square `(M ⊙ M)_{ij} = M_{ij}^2` of a square matrix. -/
def hadamardSq {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ M i j * M i j

@[simp]
lemma hadamardSq_apply {n : Type*} (M : Matrix n n ℝ) (i j : n) :
    hadamardSq M i j = M i j * M i j := rfl

lemma continuous_hadamardSq {n : Type*} : Continuous (hadamardSq (n := n)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    ((continuous_apply j).comp (continuous_apply i)).mul
      ((continuous_apply j).comp (continuous_apply i))

private lemma continuous_matrix_entry {r : ℕ} (i j : Fin r) :
    Continuous (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_matrix_of {r : ℕ} :
    Continuous (Matrix.of : (Fin r → Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)

private lemma integral_mul_multivariateGaussian {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosSemidef) (i j : Fin r) :
    ∫ x : EuclideanSpace ℝ (Fin r), x i * x j ∂multivariateGaussian 0 S = S i j := by
  have hmem (k : Fin r) :
      MemLp (fun x : EuclideanSpace ℝ (Fin r) ↦ x k) 2 (multivariateGaussian 0 S) :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian hS)
  have hcov := covariance_eval_multivariateGaussian (μ := 0) hS i j
  rw [covariance_eq_sub (hmem i) (hmem j)] at hcov
  have hex (k : Fin r) :
      ∫ x : EuclideanSpace ℝ (Fin r), x k ∂multivariateGaussian 0 S = 0 := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin r)))
      hS (i := k)
    have hid : ∫ z : ℝ, z ∂((multivariateGaussian 0 S).map fun x ↦ x k) =
        ∫ x : EuclideanSpace ℝ (Fin r), x k ∂multivariateGaussian 0 S :=
      integral_map (by fun_prop) aestronglyMeasurable_id
    rw [← hid, hmp.map_eq, integral_id_gaussianReal]; rfl
  simpa [hex i, hex j] using hcov

/-- Schur product theorem: the entrywise product of two real PSD matrices is PSD. -/
theorem posSemidef_hadamard {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.of fun i j ↦ A i j * B i j).PosSemidef := by
  have hsymm : (Matrix.of fun i j ↦ A i j * B i j).IsHermitian := by
    ext i j
    have hAij : A j i = A i j := by simpa using congr_fun (congr_fun hA.isHermitian i) j
    have hBij : B j i = B i j := by simpa using congr_fun (congr_fun hB.isHermitian i) j
    simp [Matrix.conjTranspose_apply, hAij, hBij]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun c ↦ ?_
  let μA : Measure (EuclideanSpace ℝ (Fin r)) := multivariateGaussian 0 A
  let μB : Measure (EuclideanSpace ℝ (Fin r)) := multivariateGaussian 0 B
  have hint_prod (i j : Fin r) :
      Integrable (fun p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
        c i * c j * ((p.1 i * p.1 j) * (p.2 i * p.2 j))) (μA.prod μB) := by
    have hmemA (k : Fin r) : MemLp (fun x : EuclideanSpace ℝ (Fin r) ↦ x k) 2 μA :=
      (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
        (measurePreserving_eval_multivariateGaussian hA)
    have hmemB (k : Fin r) : MemLp (fun x : EuclideanSpace ℝ (Fin r) ↦ x k) 2 μB :=
      (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
        (measurePreserving_eval_multivariateGaussian hB)
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin r) ↦ x i * x j) μA :=
      (hmemA i).integrable_mul (hmemA j)
    have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin r) ↦ x i * x j) μB :=
      (hmemB i).integrable_mul (hmemB j)
    exact (Integrable.mul_prod h1 h2).const_mul (c i * c j)
  have hnonneg : 0 ≤ ∫ p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r),
      (∑ i : Fin r, c i * p.1 i * p.2 i) ^ 2 ∂(μA.prod μB) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand (p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) :
      (∑ i : Fin r, c i * p.1 i * p.2 i) ^ 2 =
        ∑ i : Fin r, ∑ j : Fin r, c i * c j * ((p.1 i * p.1 j) * (p.2 i * p.2 j)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexpand] at hnonneg
  rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_prod i j] at hnonneg
  have hterm (i j : Fin r) :
      ∫ p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r),
        c i * c j * ((p.1 i * p.1 j) * (p.2 i * p.2 j)) ∂(μA.prod μB) =
      c i * (A i j * B i j) * c j := by
    rw [integral_const_mul,
      integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin r) ↦ x i * x j)
        (g := fun y : EuclideanSpace ℝ (Fin r) ↦ y i * y j),
      integral_mul_multivariateGaussian hA i j, integral_mul_multivariateGaussian hB i j]
    ring
  have hdot : star c ⬝ᵥ (Matrix.of fun i j ↦ A i j * B i j) *ᵥ c =
      ∑ i : Fin r, ∑ j : Fin r, c i * (A i j * B i j) * c j := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hdot]
  refine le_trans hnonneg (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_prod i j]
  exact Finset.sum_congr rfl fun j _ ↦ hterm i j

theorem posSemidef_hadamardSq {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) :
    (hadamardSq A).PosSemidef :=
  posSemidef_hadamard hA hA

/-- Expectation `∫ ∏ i, f (x i) dN(0, S)` on `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def gaussProdExpect (f : ℝ → ℝ) (r : ℕ) (S : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin r), (∏ i : Fin r, f (x i)) ∂multivariateGaussian 0 S

lemma abs_gaussProdExpect_le {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (_hM0 : 0 ≤ M)
    (hfM : ∀ x, |f x| ≤ M) (r : ℕ) (S : Matrix (Fin r) (Fin r) ℝ) :
    |gaussProdExpect f r S| ≤ M ^ r := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) S
  have hpt (x : EuclideanSpace ℝ (Fin r)) : ‖∏ i : Fin r, f (x i)‖ ≤ M ^ r := by
    calc ‖∏ i : Fin r, f (x i)‖
        = ∏ i : Fin r, |f (x i)| := by rw [Real.norm_eq_abs, abs_prod]
      _ ≤ ∏ _i : Fin r, M := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hfM (x i)
      _ = M ^ r := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin r) ↦ ∏ i : Fin r, f (x i)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (M ^ r) (.of_forall hpt)
  calc |gaussProdExpect f r S|
      = ‖∫ x : EuclideanSpace ℝ (Fin r), (∏ i : Fin r, f (x i)) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : EuclideanSpace ℝ (Fin r), ‖∏ i : Fin r, f (x i)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _x : EuclideanSpace ℝ (Fin r), M ^ r ∂μ :=
        integral_mono hint.norm (integrable_const _) hpt
    _ = M ^ r := by rw [integral_const, probReal_univ, one_smul]

theorem tendsto_gaussProdExpect_of_tendsto {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (_hM0 : 0 ≤ M)
    (hfM : ∀ x, |f x| ≤ M) (r : ℕ) {S : ℕ → Matrix (Fin r) (Fin r) ℝ}
    {L : Matrix (Fin r) (Fin r) ℝ} (hS : ∀ n, (S n).PosSemidef) (hL : L.PosSemidef)
    (hlim : Tendsto S atTop (𝓝 L)) :
    Tendsto (fun n ↦ gaussProdExpect f r (S n)) atTop (𝓝 (gaussProdExpect f r L)) := by
  let μn : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin r)) :=
    fun n ↦ ⟨multivariateGaussian 0 (S n), inferInstance⟩
  let μL : ProbabilityMeasure (EuclideanSpace ℝ (Fin r)) :=
    ⟨multivariateGaussian 0 L, inferInstance⟩
  have hchar (t : EuclideanSpace ℝ (Fin r)) :
      Tendsto (fun n ↦ charFun (μn n : Measure (EuclideanSpace ℝ (Fin r))) t) atTop
        (𝓝 (charFun (μL : Measure (EuclideanSpace ℝ (Fin r))) t)) := by
    have hev (n : ℕ) :
        charFun (μn n : Measure (EuclideanSpace ℝ (Fin r))) t =
          Complex.exp (-((t ⬝ᵥ S n *ᵥ t : ℝ) / 2)) := by
      dsimp [μn]
      simpa using charFun_multivariateGaussian (μ := 0) (hS n) t
    have hLcf :
        charFun (μL : Measure (EuclideanSpace ℝ (Fin r))) t =
          Complex.exp (-((t ⬝ᵥ L *ᵥ t : ℝ) / 2)) := by
      dsimp [μL]
      simpa using charFun_multivariateGaussian (μ := 0) hL t
    simp_rw [hev, hLcf]
    have hquad_cont : Continuous (fun A : Matrix (Fin r) (Fin r) ℝ ↦ t ⬝ᵥ A *ᵥ t) := by
      simp_rw [dotProduct, Matrix.mulVec]
      exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
        (continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_matrix_entry i j).mul continuous_const)
    have hquad : Tendsto (fun n ↦ t ⬝ᵥ S n *ᵥ t) atTop (𝓝 (t ⬝ᵥ L *ᵥ t)) :=
      (hquad_cont.tendsto L).comp hlim
    exact (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp hquad).div_const 2).neg
  have hweak : Tendsto μn atTop (𝓝 μL) := ProbabilityMeasure.tendsto_of_tendsto_charFun hchar
  let G : EuclideanSpace ℝ (Fin r) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ ∏ i : Fin r, f (x i)) (by fun_prop) (M ^ r) fun x ↦ by
        calc ‖∏ i : Fin r, f (x i)‖
            = ∏ i : Fin r, |f (x i)| := by rw [Real.norm_eq_abs, abs_prod]
          _ ≤ ∏ _i : Fin r, M :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hfM (x i)
          _ = M ^ r := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hint_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) G
  simpa [gaussProdExpect, μn, μL, G] using hint_lim

theorem continuousOn_gaussProdExpect {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM0 : 0 ≤ M)
    (hfM : ∀ x, |f x| ≤ M) (r : ℕ) :
    ContinuousOn (gaussProdExpect f r) {S : Matrix (Fin r) (Fin r) ℝ | S.PosSemidef} := by
  let D : Set (Fin r → Fin r → ℝ) := Matrix.of ⁻¹' {S : Matrix (Fin r) (Fin r) ℝ | S.PosSemidef}
  have hD : ContinuousOn (fun A : Fin r → Fin r → ℝ ↦ gaussProdExpect f r (Matrix.of A)) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_seqContinuous.mpr fun S L hS ↦ ?_
    exact tendsto_gaussProdExpect_of_tendsto hf hM0 hfM r (fun n ↦ (S n).2) L.2
      ((continuous_matrix_of.tendsto L.1).comp ((continuous_subtype_val.tendsto L).comp hS))
  let toFun : Matrix (Fin r) (Fin r) ℝ → (Fin r → Fin r → ℝ) := fun A i j ↦ A i j
  have htoFun : Continuous toFun :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_matrix_entry i j
  have heq : gaussProdExpect f r = (fun A ↦ gaussProdExpect f r (Matrix.of A)) ∘ toFun := by
    ext A; rfl
  rw [heq]
  exact hD.comp htoFun.continuousOn fun A hA ↦ hA

theorem isClosed_posSemidef (r : ℕ) :
    IsClosed {S : Matrix (Fin r) (Fin r) ℝ | S.PosSemidef} := by
  have heq : {S : Matrix (Fin r) (Fin r) ℝ | S.PosSemidef} =
      (⋂ i : Fin r, ⋂ j : Fin r, {S | S i j = S j i}) ∩
      (⋂ c : Fin r → ℝ, {S | 0 ≤ ∑ i : Fin r, c i * ∑ j : Fin r, S i j * c j}) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨fun ⟨hs, hq⟩ ↦ ⟨fun i j ↦ ?_, fun c ↦ ?_⟩, fun ⟨hs, hq⟩ ↦ ⟨?_, fun c ↦ ?_⟩⟩
    · simpa using congr_fun (congr_fun hs j) i
    · simpa [dotProduct, Matrix.mulVec] using hq c
    · ext i j; simpa using hs j i
    · simpa [dotProduct, Matrix.mulVec] using hq c
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
    (isClosed_iInter fun c ↦ ?_)
  · exact isClosed_eq (continuous_matrix_entry i j) (continuous_matrix_entry j i)
  · exact isClosed_le continuous_const (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        (continuous_matrix_entry i j).mul continuous_const))

theorem isCompact_posSemidef_bdd (r : ℕ) (C : ℝ) :
    IsCompact {S : Matrix (Fin r) (Fin r) ℝ | S.PosSemidef ∧ ∀ i j, |S i j| ≤ C} := by
  let K0 : Set (Fin r → Fin r → ℝ) :=
    Set.pi Set.univ fun _ : Fin r ↦ Set.pi Set.univ fun _ : Fin r ↦ Set.Icc (-C) C
  have hK0 : IsCompact K0 :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let K : Set (Matrix (Fin r) (Fin r) ℝ) := Matrix.of '' K0
  have hK : IsCompact K := hK0.image continuous_matrix_of
  have heq : {S : Matrix (Fin r) (Fin r) ℝ | S.PosSemidef ∧ ∀ i j, |S i j| ≤ C} =
      K ∩ {S : Matrix (Fin r) (Fin r) ℝ | S.PosSemidef} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, K, Set.mem_image, K0, Set.mem_pi,
      Set.mem_univ, Set.mem_Icc, true_implies, abs_le]
    constructor
    · rintro ⟨hS, hC⟩
      exact ⟨⟨fun i j ↦ S i j, hC, by ext i j; rfl⟩, hS⟩
    · rintro ⟨⟨M, hM, rfl⟩, hS⟩
      exact ⟨hS, hM⟩
  rw [heq]
  exact hK.inter_right (isClosed_posSemidef r)

lemma exists_delta_gaussProdExpect {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM0 : 0 ≤ M)
    (hfM : ∀ x, |f x| ≤ M) (r : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A B : Matrix (Fin r) (Fin r) ℝ,
      A.PosSemidef → (∀ i j, |A i j| ≤ C) →
      B.PosSemidef → (∀ i j, |B i j| ≤ C) →
      (∀ i j, |A i j - B i j| < δ) →
      |gaussProdExpect f r A - gaussProdExpect f r B| < ε := by
  let K0 : Set (Fin r → Fin r → ℝ) :=
    (Set.pi Set.univ fun _ : Fin r ↦ Set.pi Set.univ fun _ : Fin r ↦ Set.Icc (-C) C) ∩
      (Matrix.of ⁻¹' {S : Matrix (Fin r) (Fin r) ℝ | S.PosSemidef})
  have hK0 : IsCompact K0 :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      ((isClosed_posSemidef r).preimage continuous_matrix_of)
  by_contra hno
  push Not at hno
  have hseq (n : ℕ) : ∃ p : (Fin r → Fin r → ℝ) × (Fin r → Fin r → ℝ),
      p ∈ K0 ×ˢ K0 ∧
      (∀ i j, |p.1 i j - p.2 i j| < 1 / ((n : ℝ) + 1)) ∧
      ε ≤ |gaussProdExpect f r (Matrix.of p.1) - gaussProdExpect f r (Matrix.of p.2)| := by
    obtain ⟨A, B, hA1, hA2, hB1, hB2, hAB, hge⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨(fun i j ↦ A i j, fun i j ↦ B i j), ⟨⟨fun i _ j _ ↦ abs_le.mp (hA2 i j), hA1⟩,
      ⟨fun i _ j _ ↦ abs_le.mp (hB2 i j), hB1⟩⟩, hAB, hge⟩
  choose p hpK hp1 hp2 using hseq
  obtain ⟨⟨A₀, B₀⟩, hAB0_mem, φ, hφ, hlim⟩ := (hK0.prod hK0).tendsto_subseq hpK
  have hA_lim : Tendsto (fun n ↦ (p (φ n)).1) atTop (𝓝 A₀) :=
    (continuous_fst.tendsto (A₀, B₀)).comp hlim
  have hB_lim : Tendsto (fun n ↦ (p (φ n)).2) atTop (𝓝 B₀) :=
    (continuous_snd.tendsto (A₀, B₀)).comp hlim
  have heq_ij (i j : Fin r) : A₀ i j = B₀ i j := by
    have hdiff_lim : Tendsto (fun n ↦ |(p (φ n)).1 i j - (p (φ n)).2 i j|) atTop
        (𝓝 |A₀ i j - B₀ i j|) := by
      have h1 := (((continuous_apply j).comp (continuous_apply i)).tendsto A₀).comp hA_lim
      have h2 := (((continuous_apply j).comp (continuous_apply i)).tendsto B₀).comp hB_lim
      exact (h1.sub h2).abs
    have hzero : |A₀ i j - B₀ i j| ≤ 0 := by
      refine le_of_tendsto_of_tendsto hdiff_lim
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (.of_forall fun n ↦ ?_)
      have hle := (hp1 (φ n) i j).le
      have hden : (1 : ℝ) / ((φ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        gcongr; exact Nat.cast_le.mpr (hφ.id_le n)
      exact hle.trans hden
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  have hAB : A₀ = B₀ := by ext i j; exact heq_ij i j
  have hgA : Tendsto (fun n ↦ gaussProdExpect f r (Matrix.of (p (φ n)).1)) atTop
      (𝓝 (gaussProdExpect f r (Matrix.of A₀))) :=
    tendsto_gaussProdExpect_of_tendsto hf hM0 hfM r
      (fun n ↦ (hpK (φ n)).1.2) hAB0_mem.1.2 ((continuous_matrix_of.tendsto A₀).comp hA_lim)
  have hgB : Tendsto (fun n ↦ gaussProdExpect f r (Matrix.of (p (φ n)).2)) atTop
      (𝓝 (gaussProdExpect f r (Matrix.of B₀))) :=
    tendsto_gaussProdExpect_of_tendsto hf hM0 hfM r
      (fun n ↦ (hpK (φ n)).2.2) hAB0_mem.2.2 ((continuous_matrix_of.tendsto B₀).comp hB_lim)
  have hdiff0 : Tendsto (fun n ↦ |gaussProdExpect f r (Matrix.of (p (φ n)).1) -
      gaussProdExpect f r (Matrix.of (p (φ n)).2)|) atTop (𝓝 0) := by
    have hsub := (hgA.sub hgB).abs
    rwa [hAB, sub_self, abs_zero] at hsub
  have hge_eps : ε ≤ 0 := ge_of_tendsto hdiff0 (.of_forall fun n ↦ hp2 (φ n))
  linarith

theorem integral_prod_eq_gaussProdExpect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {X : Ω → (Fin r → ℝ)}
    (hX : HasGaussianLaw X P) (hEX : ∀ i, ∫ ω, X ω i ∂P = 0)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosSemidef)
    (hcov : ∀ i j, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = S i j)
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (_hM0 : 0 ≤ M) (_hfM : ∀ x, |f x| ≤ M) :
    ∫ ω, (∏ i : Fin r, f (X ω i)) ∂P = gaussProdExpect f r S := by
  let μG := multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) S
  let Y : EuclideanSpace ℝ (Fin r) → (Fin r → ℝ) := fun x i ↦ x i
  have hY : HasGaussianLaw Y μG := by
    let L : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin r → ℝ) :=
      (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap
    have hId : HasGaussianLaw id μG :=
      ⟨aemeasurable_id, by simpa [Measure.map_id] using isGaussian_multivariateGaussian⟩
    exact hId.map L
  have hEY (i : Fin r) : ∫ x, Y x i ∂μG = 0 := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
    have hid : ∫ z : ℝ, z ∂(μG.map fun x ↦ x i) = ∫ x, Y x i ∂μG :=
      integral_map (by fun_prop) aestronglyMeasurable_id
    rw [← hid, hmp.map_eq, integral_id_gaussianReal]; rfl
  have hcovY (i j : Fin r) : cov[fun x ↦ Y x i, fun x ↦ Y x j; μG] = S i j :=
    covariance_eval_multivariateGaussian (μ := 0) hS i j
  have hmap : P.map X = μG.map Y :=
    measure_map_eq_of_hasGaussianLaw_of_cov_eq hX hY hEX hEY fun i j ↦ by
      rw [hcov i j, hcovY i j]
  have hf_meas : AEStronglyMeasurable (fun v : Fin r → ℝ ↦ ∏ i : Fin r, f (v i)) (P.map X) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  have hf_measY : AEStronglyMeasurable (fun v : Fin r → ℝ ↦ ∏ i : Fin r, f (v i)) (μG.map Y) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  calc ∫ ω, (∏ i : Fin r, f (X ω i)) ∂P
      = ∫ v : Fin r → ℝ, (∏ i : Fin r, f (v i)) ∂(P.map X) :=
        (integral_map hX.aemeasurable hf_meas).symm
    _ = ∫ v : Fin r → ℝ, (∏ i : Fin r, f (v i)) ∂(μG.map Y) := by rw [hmap]
    _ = gaussProdExpect f r S := integral_map hY.aemeasurable hf_measY

end GaussProdContinuity

end ProbabilityTheory

