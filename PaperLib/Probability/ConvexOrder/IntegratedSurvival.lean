module

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
public import PaperLib.Probability.ConvexOrder.Increasing

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Higher-Order Integrated Survival Functions and Stop-Loss Transforms

Higher-order integrated survival functions `integratedSurvival`, call-power moment identities,
regularity and left-asymptote remainder integrals, moment-difference improper integrals, the
characterization of stop-loss transforms `IsStopLossTransform`, and stop-loss bridges to
first-order stochastic dominance and `ConvexOrder` on `ℝ`.

## Main declarations

* `ProbabilityTheory.integratedSurvival`, `ProbabilityTheory.integratedSurvival_nonneg`,
  `ProbabilityTheory.integratedSurvival_eq_integral_callPayoff_pow`
* `ProbabilityTheory.integratedSurvival_sub_asymptote_eq`,
  `ProbabilityTheory.integral_integratedSurvival_sub_eq`
* `ProbabilityTheory.IsStopLossTransform`, `ProbabilityTheory.IsStopLossTransform.measure`,
  `ProbabilityTheory.exists_measure_callPriceMeasure_eq`
* `ProbabilityTheory.isStochasticallyDominated_iff_antitone_callPriceMeasure_sub`,
  `ProbabilityTheory.convexOrder_iff_callPriceMeasure_le_and_tendsto_sub_atBot`
-/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section IntegratedSurvival

/-- On `[IsFiniteMeasure μ]`, `|y| ^ m` integrable implies `|y| ^ k` integrable for `k ≤ m`. -/
theorem integrable_abs_pow_of_le {μ : Measure ℝ} [IsFiniteMeasure μ] {k m : ℕ} (hkm : k ≤ m)
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ m) μ) : Integrable (fun y : ℝ ↦ |y| ^ k) μ := by
  refine ((integrable_const (1 : ℝ)).add hμ).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg y) k)]
  rcases le_or_gt |y| 1 with hle | hgt
  · linarith [pow_le_one₀ (abs_nonneg y) hle (n := k), pow_nonneg (abs_nonneg y) m]
  · linarith [pow_le_pow_right₀ hgt.le hkm]

/-- On `[IsFiniteMeasure μ]`, `|y| ^ m` integrable (`1 ≤ m`) implies `id` integrable. -/
theorem integrable_id_of_integrable_abs_pow {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℕ}
    (hm : 1 ≤ m) (hμ : Integrable (fun y : ℝ ↦ |y| ^ m) μ) : Integrable (id : ℝ → ℝ) μ :=
  (integrable_norm_iff aestronglyMeasurable_id).mp
    (by simpa [Real.norm_eq_abs] using integrable_abs_pow_of_le hm hμ)

private lemma integrable_of_norm_le_abs_add_pow {μ : Measure ℝ} [IsFiniteMeasure μ] {k m : ℕ}
    {f : ℝ → ℝ} (hkm : k ≤ m) (hμ : Integrable (fun y : ℝ ↦ |y| ^ m) μ) (c : ℝ)
    (hf : AEStronglyMeasurable f μ) (hb : ∀ y : ℝ, ‖f y‖ ≤ (|y| + c) ^ k) : Integrable f μ := by
  have hdom : Integrable (fun y : ℝ ↦ (|y| + c) ^ k) μ := by
    rw [show (fun y : ℝ ↦ (|y| + c) ^ k) = fun y ↦
        ∑ j ∈ Finset.range (k + 1), |y| ^ j * c ^ (k - j) * (k.choose j : ℝ) from
      funext fun y ↦ add_pow |y| c k]
    exact integrable_finsetSum _ fun j hj ↦ (((integrable_abs_pow_of_le
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hkm) hμ).mul_const _).mul_const _)
  exact hdom.mono' hf (ae_of_all _ hb)

/-- On `[IsFiniteMeasure μ]`, `|y| ^ m` integrable implies `(callPayoff x y) ^ k` integrable for
`k ≤ m`. -/
theorem integrable_callPayoff_pow_of_integrable_abs_pow {μ : Measure ℝ} [IsFiniteMeasure μ]
    {k m : ℕ} (hkm : k ≤ m) (hμ : Integrable (fun y : ℝ ↦ |y| ^ m) μ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ (callPayoff x y) ^ k) μ :=
  integrable_of_norm_le_abs_add_pow hkm hμ |x|
    (((lipschitzWith_one_callPayoff_right x).continuous.pow k).aestronglyMeasurable) fun y ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (callPayoff_nonneg x y) k), callPayoff_apply]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le ((le_abs_self _).trans ((abs_sub y x).trans (by linarith [abs_nonneg x])))
          (add_nonneg (abs_nonneg y) (abs_nonneg x))) k

/-- Higher-order integrated survival functions `F̄_μ^[n]` of a Borel measure `μ` on `ℝ`:
`F̄_μ^[0] = 0`, `F̄_μ^[1] = survivalFun μ`, and `F̄_μ^[n + 2] x = ∫ t in Ioi x, F̄_μ^[n + 1] t`. -/
noncomputable def integratedSurvival (μ : Measure ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, x => survivalFun μ x
  | n + 2, x => ∫ t in Set.Ioi x, integratedSurvival μ (n + 1) t

/-- Structural unfolding of `ProbabilityTheory.integratedSurvival`. -/
theorem integratedSurvival_def (μ : Measure ℝ) : ∀ n x, integratedSurvival μ n x =
    match n with
    | 0 => 0 | 1 => survivalFun μ x | m + 2 => ∫ t in Set.Ioi x, integratedSurvival μ (m + 1) t
  | 0, _ => rfl | 1, _ => rfl | _ + 2, _ => rfl

/-- Base value `integratedSurvival μ 0 x = 0` at degree `0`. -/
@[simp, grind =]
theorem integratedSurvival_zero (μ : Measure ℝ) (x : ℝ) : integratedSurvival μ 0 x = 0 := by rfl

/-- Base value `integratedSurvival μ 1 x = survivalFun μ x` at degree `1`. -/
@[simp, grind =]
theorem integratedSurvival_one (μ : Measure ℝ) (x : ℝ) :
    integratedSurvival μ 1 x = survivalFun μ x := by rfl

/-- Recursive step `integratedSurvival μ (n + 2) x = ∫ t in Ioi x, integratedSurvival μ (n + 1) t`
for `n ≥ 0`. -/
@[simp, grind =]
theorem integratedSurvival_add_two (μ : Measure ℝ) (n : ℕ) (x : ℝ) :
    integratedSurvival μ (n + 2) x = ∫ t in Set.Ioi x, integratedSurvival μ (n + 1) t := by rfl

/-- `0 ≤ integratedSurvival μ n x` for every Borel measure `μ` on `ℝ`, `n : ℕ`, and `x : ℝ`. -/
theorem integratedSurvival_nonneg (μ : Measure ℝ) : ∀ (n : ℕ) (x : ℝ), 0 ≤ integratedSurvival μ n x
  | 0, _ => le_rfl
  | 1, x => survivalFun_nonneg μ x
  | n + 2, _ => setIntegral_nonneg measurableSet_Ioi fun t _ ↦ integratedSurvival_nonneg μ (n + 1) t

/-- For `[IsProbabilityMeasure μ]` with `Integrable id μ`,
`integratedSurvival μ 2 x = callPriceMeasure μ x`. -/
theorem integratedSurvival_two_eq_callPriceMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) : integratedSurvival μ 2 x = callPriceMeasure μ x :=
  (callPriceMeasure_eq_setIntegral_survivalFun hμ x).symm

private lemma setIntegral_Ioi_callPayoff_pow (k : ℕ) (x y : ℝ) :
    ∫ t in Set.Ioi x, (callPayoff t y) ^ (k + 1) =
      (callPayoff x y) ^ (k + 2) / ((k + 2 : ℕ) : ℝ) := by
  rcases le_or_gt y x with hyx | hxy
  · rw [callPayoff_of_le hyx, zero_pow (by positivity), zero_div]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t (ht : x < t) ↦ by
      rw [callPayoff_of_le (hyx.trans ht.le), zero_pow (by positivity)]
  · rw [callPayoff_of_ge hxy.le]
    have hcont : Continuous (fun t : ℝ ↦ (callPayoff t y) ^ (k + 1)) :=
      (lipschitzWith_one_callPayoff_left y).continuous.pow (k + 1)
    have hzero : ∀ t ∈ Set.Ioi y, (callPayoff t y) ^ (k + 1) = 0 := fun t (ht : y < t) ↦ by
      rw [callPayoff_of_le ht.le, zero_pow (by positivity)]
    rw [← Set.Ioc_union_Ioi_eq_Ioi hxy.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi hcont.integrableOn_Ioc ((integrableOn_zero (s := Set.Ioi y)).congr_fun
          (fun t ht ↦ (hzero t ht).symm) measurableSet_Ioi),
      setIntegral_eq_zero_of_forall_eq_zero hzero, add_zero,
      show ∫ t in Set.Ioc x y, (callPayoff t y) ^ (k + 1) = ∫ t in x..y, (y - t) ^ (k + 1) by
        rw [intervalIntegral.integral_of_le hxy.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [callPayoff_of_ge ht.2]]
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hderiv : ∀ t ∈ Set.uIcc x y, HasDerivAt (fun t ↦ -(y - t) ^ (k + 2) / ((k + 2 : ℕ) : ℝ))
        ((y - t) ^ (k + 1)) t := fun t _ ↦ by
      refine ((((hasDerivAt_const t y).sub (hasDerivAt_id t)).pow (k + 2)).neg.div_const
        ((k + 2 : ℕ) : ℝ)).congr_deriv ?_
      dsimp only [Pi.sub_apply, id_eq]; rw [show k + 2 - 1 = k + 1 from rfl]; field_simp [hk2]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) x y),
      sub_self, zero_pow (by positivity : k + 2 ≠ 0), neg_zero, zero_div, zero_sub,
      neg_div, neg_neg]

private lemma integrable_prod_callPayoff_pow {μ : Measure ℝ} [IsProbabilityMeasure μ] (k : ℕ)
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (k + 2)) μ) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ (callPayoff p.1 p.2) ^ (k + 1))
      ((volume.restrict (Set.Ioi x)).prod μ) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ (callPayoff p.1 p.2) ^ (k + 1)) := by
    simpa [callPayoff_apply] using
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (max (p.2 - p.1) 0) ^ (k + 1)).measurable
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
  · refine (((integrable_indicator_iff measurableSet_Ioc).mpr
      (((lipschitzWith_one_callPayoff_left y).continuous.pow (k + 1)).integrableOn_Ioc
        (a := x) (b := max x y))).integrableOn).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : x < t) ↦ ?_)
    dsimp only; by_cases hty : t ≤ max x y
    · exact Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, hty⟩) _
    · rw [Set.indicator_of_notMem (fun h ↦ hty (Set.mem_Ioc.mp h).2),
        callPayoff_of_le ((le_max_right x y).trans (not_le.mp hty).le), zero_pow (by positivity)]
  · refine (integrable_callPayoff_pow_of_integrable_abs_pow le_rfl hμ x |>.div_const
      ((k + 2 : ℕ) : ℝ)).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [← setIntegral_Ioi_callPayoff_pow k x y]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      (Real.norm_of_nonneg (pow_nonneg (callPayoff_nonneg t y) _)).symm

/-- **Call-power representation of `integratedSurvival`**: for `2 ≤ n` and `|y| ^ (n - 1)`
integrable, `integratedSurvival μ n x = ((n - 1)!)⁻¹ * ∫ y, (callPayoff x y) ^ (n - 1) ∂μ`. -/
theorem integratedSurvival_eq_integral_callPayoff_pow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ) (x : ℝ) :
    integratedSurvival μ n x =
      ((n - 1).factorial : ℝ)⁻¹ * ∫ y, (callPayoff x y) ^ (n - 1) ∂μ := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := Nat.exists_eq_add_of_le' hn
  have hrec : ∀ m : ℕ, Integrable (fun y : ℝ ↦ |y| ^ (m + 1)) μ → ∀ z : ℝ,
      integratedSurvival μ (m + 2) z =
        ((m + 1).factorial : ℝ)⁻¹ * ∫ y, (callPayoff z y) ^ (m + 1) ∂μ := by
    intro m; induction m with
    | zero =>
      intro hm0 z; simpa [callPriceMeasure_apply] using integratedSurvival_two_eq_callPriceMeasure
        (integrable_id_of_integrable_abs_pow le_rfl hm0) z
    | succ m ih =>
      intro hm z
      rw [integratedSurvival_add_two, show (fun t ↦ integratedSurvival μ (m + 2) t) =
          fun t ↦ ((m + 1).factorial : ℝ)⁻¹ * ∫ y, (callPayoff t y) ^ (m + 1) ∂μ from
        funext (ih (integrable_abs_pow_of_le (Nat.le_succ (m + 1)) hm)), integral_const_mul,
        integral_integral_swap (f := fun t y ↦ (callPayoff t y) ^ (m + 1))
          (integrable_prod_callPayoff_pow m hm z)]
      simp_rw [setIntegral_Ioi_callPayoff_pow m z, div_eq_mul_inv, integral_mul_const]
      rw [show ((m + 2).factorial : ℝ)⁻¹ = ((m + 1).factorial : ℝ)⁻¹ * ((m + 2 : ℕ) : ℝ)⁻¹ by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]]; ring
  exact hrec k hμ x

/-- For `1 ≤ n` and `Integrable (fun y ↦ |y| ^ (n - 1)) μ`, `integratedSurvival μ n` is antitone. -/
theorem antitone_integratedSurvival {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ) : Antitone (integratedSurvival μ n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact antitone_survivalFun μ
  · intro x₁ x₂ hx
    rw [integratedSurvival_eq_integral_callPayoff_pow hn2 hμ x₁,
      integratedSurvival_eq_integral_callPayoff_pow hn2 hμ x₂]
    refine mul_le_mul_of_nonneg_left
      (integral_mono (integrable_callPayoff_pow_of_integrable_abs_pow le_rfl hμ x₂)
        (integrable_callPayoff_pow_of_integrable_abs_pow le_rfl hμ x₁) fun y ↦ ?_) (by positivity)
    rw [callPayoff_apply, callPayoff_apply]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (sub_le_sub_left hx y)) _

/-- For `1 ≤ n` and `|y| ^ n` integrable, `integratedSurvival μ n` is integrable on `Set.Ioi x`. -/
theorem integrableOn_integratedSurvival_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 1 ≤ n) (hμ : Integrable (fun y : ℝ ↦ |y| ^ n) μ) (x : ℝ) :
    IntegrableOn (integratedSurvival μ n) (Set.Ioi x) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact integrableOn_survivalFun_Ioi (integrable_id_of_integrable_abs_pow le_rfl hμ) x
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := Nat.exists_eq_add_of_le' hn2
    rw [IntegrableOn, show integratedSurvival μ (k + 2) =
        fun t ↦ ((k + 1).factorial : ℝ)⁻¹ * ∫ y, (callPayoff t y) ^ (k + 1) ∂μ from
      funext (integratedSurvival_eq_integral_callPayoff_pow (by omega)
        (integrable_abs_pow_of_le (Nat.le_succ (k + 1)) hμ))]
    exact (integrable_prod_callPayoff_pow k hμ x).integral_prod_left.const_mul _

/-- For `2 ≤ n` and `|y| ^ (n - 1)` integrable under `μ`, `integratedSurvival μ n` is continuous. -/
theorem continuous_integratedSurvival {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 2 ≤ n) (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ) :
    Continuous (integratedSurvival μ n) := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [show integratedSurvival μ n =
      fun x ↦ ((n - 1).factorial : ℝ)⁻¹ * ∫ y, (callPayoff x y) ^ (n - 1) ∂μ from
    funext (integratedSurvival_eq_integral_callPayoff_pow hn hμ)]
  refine ContinuousAt.const_mul ?_ _; rw [ContinuousAt]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ (|y| + (|x₀| + 1)) ^ (n - 1))
    (Eventually.of_forall fun x ↦
      ((lipschitzWith_one_callPayoff_right x).continuous.pow (n - 1)).aestronglyMeasurable) ?_
    (integrable_of_norm_le_abs_add_pow le_rfl hμ (|x₀| + 1) (by fun_prop) fun y ↦
      by rw [Real.norm_of_nonneg (pow_nonneg (by positivity) _)])
    (ae_of_all _ fun y ↦
      (((lipschitzWith_one_callPayoff_left y).continuous.pow (n - 1)).continuousAt).tendsto)
  filter_upwards [Ioi_mem_nhds (sub_one_lt x₀)] with x (hx : x₀ - 1 < x)
  exact ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (callPayoff_nonneg x y) _), callPayoff_apply]
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith [le_abs_self y, neg_abs_le x₀]) (by positivity)) _

/-- For `3 ≤ n` and `|y| ^ (n - 1)` integrable under `μ`, `integratedSurvival μ n` has derivative
`-integratedSurvival μ (n - 1) x` at every `x : ℝ`. -/
theorem hasDerivAt_integratedSurvival {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 3 ≤ n) (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ) (x : ℝ) :
    HasDerivAt (integratedSurvival μ n) (-integratedSurvival μ (n - 1) x) x := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := Nat.exists_eq_add_of_le' hn
  rw [show k + 3 - 1 = k + 2 from rfl] at hμ ⊢
  set f := integratedSurvival μ (k + 2)
  have hf : Continuous f :=
    continuous_integratedSurvival (by omega) (integrable_abs_pow_of_le (Nat.le_succ (k + 1)) hμ)
  let a : ℝ := x - 1
  refine ((intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_sub
    (integratedSurvival μ (k + 3) a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (sub_one_lt x)] with z (hz : a < z)
  rw [integratedSurvival_add_two μ (k + 1) z, integratedSurvival_add_two μ (k + 1) a,
    ← Set.Ioc_union_Ioi_eq_Ioi hz.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi ((integrableOn_integratedSurvival_Ioi (by omega) hμ a).mono_set
        Set.Ioc_subset_Ioi_self) (integrableOn_integratedSurvival_Ioi (by omega) hμ z),
    intervalIntegral.integral_of_le hz.le]; ring

/-- For `2 ≤ n` and `|y| ^ (n - 1)` integrable, `integratedSurvival μ n` tends to `0` at `+∞`. -/
theorem tendsto_integratedSurvival_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 2 ≤ n) (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ) :
    Tendsto (integratedSurvival μ n) atTop (𝓝 0) := by
  rw [show integratedSurvival μ n =
      fun x ↦ ((n - 1).factorial : ℝ)⁻¹ * ∫ y, (callPayoff x y) ^ (n - 1) ∂μ from
    funext (integratedSurvival_eq_integral_callPayoff_pow hn hμ),
    show (0 : ℝ) = ((n - 1).factorial : ℝ)⁻¹ * ∫ _ : ℝ, (0 : ℝ) ∂μ by simp]
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ |y| ^ (n - 1)) (Eventually.of_forall fun x ↦
      ((lipschitzWith_one_callPayoff_right x).continuous.pow (n - 1)).aestronglyMeasurable) ?_
    hμ (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ?_))
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with x (hx : 0 ≤ x)
    exact ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (callPayoff_nonneg x y) _), callPayoff_apply]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith [le_abs_self y]) (abs_nonneg y)) _
  · filter_upwards [Ici_mem_atTop y] with x (hx : y ≤ x)
    rw [callPayoff_of_le hx, zero_pow (by omega : n - 1 ≠ 0)]

end IntegratedSurvival

section LeftAsymptoteAndMomentDiff

private lemma integrable_neg_part_pow_of_integrable_abs_pow {μ : Measure ℝ} [IsFiniteMeasure μ]
    {k m : ℕ} (hkm : k ≤ m) (hμ : Integrable (fun y : ℝ ↦ |y| ^ m) μ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ (max (x - y) 0) ^ k) μ :=
  integrable_of_norm_le_abs_add_pow hkm hμ |x| (by fun_prop) fun y ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (le_max_right _ _) k)]
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le ((le_abs_self _).trans ((abs_sub x y).trans (by linarith [abs_nonneg y])))
        (add_nonneg (abs_nonneg y) (abs_nonneg x))) k

/-- **Pointwise left-asymptote remainder identity**: for `3 ≤ n` and `|y| ^ (n - 2)` integrable,
`integratedSurvival μ (n - 1) x - ((n - 2)!)⁻¹ * ∫ y, (y - x) ^ (n - 2) ∂μ =
(-1) ^ (n - 1) / (n - 2)! * ∫ y, (max (x - y) 0) ^ (n - 2) ∂μ`. -/
theorem integratedSurvival_sub_asymptote_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 3 ≤ n) (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 2)) μ) (x : ℝ) :
    integratedSurvival μ (n - 1) x - ((n - 2).factorial : ℝ)⁻¹ * ∫ y, (y - x) ^ (n - 2) ∂μ =
      (-1 : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ) * ∫ y, (max (x - y) 0) ^ (n - 2) ∂μ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := Nat.exists_eq_add_of_le' hn
  rw [show m + 3 - 2 = m + 1 from rfl] at hμ
  have hsub_int : Integrable (fun y : ℝ ↦ (y - x) ^ (m + 1)) μ :=
    integrable_of_norm_le_abs_add_pow le_rfl hμ |x| (by fun_prop) fun y ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub y x).trans (by linarith [abs_nonneg x])) _
  rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl,
    integratedSurvival_eq_integral_callPayoff_pow (by omega) hμ x, show m + 2 - 1 = m + 1 from rfl,
    ← mul_sub, ← integral_sub (integrable_callPayoff_pow_of_integrable_abs_pow le_rfl hμ x)
      hsub_int]
  have hpt : (fun y : ℝ ↦ (callPayoff x y) ^ (m + 1) - (y - x) ^ (m + 1)) =
      fun y ↦ (-1 : ℝ) ^ (m + 2) * (max (x - y) 0) ^ (m + 1) := funext fun y ↦ by
    rcases le_or_gt x y with hxy | hyx
    · rw [callPayoff_of_ge hxy, max_eq_right (sub_nonpos.mpr hxy), zero_pow (by positivity),
        mul_zero, sub_self]
    · rw [callPayoff_of_le hyx.le, zero_pow (by positivity), zero_sub,
        max_eq_left (sub_nonneg.mpr hyx.le), show y - x = -(x - y) by ring, neg_pow,
        pow_succ (-1 : ℝ) (m + 1)]; ring
  rw [hpt, integral_const_mul, div_eq_mul_inv]; ring

/-- **Left-asymptote limit**: for `3 ≤ n` and `|y| ^ (n - 2)` integrable under `μ`,
`integratedSurvival μ (n - 1) x - ((n - 2)!)⁻¹ * ∫ y, (y - x) ^ (n - 2) ∂μ` tends to `0` as
`x → -∞`. -/
theorem tendsto_integratedSurvival_sub_asymptote_atBot {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 3 ≤ n) (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 2)) μ) :
    Tendsto (fun x : ℝ ↦ integratedSurvival μ (n - 1) x -
      ((n - 2).factorial : ℝ)⁻¹ * ∫ y, (y - x) ^ (n - 2) ∂μ) atBot (𝓝 0) := by
  simp_rw [integratedSurvival_sub_asymptote_eq hn hμ]
  suffices h0 : Tendsto (fun x : ℝ ↦ ∫ y, (max (x - y) 0) ^ (n - 2) ∂μ)
      atBot (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) by
    simpa using h0.const_mul ((-1 : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ))
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ |y| ^ (n - 2))
    (Eventually.of_forall fun x ↦
      (by fun_prop : Continuous fun y : ℝ ↦ (max (x - y) 0) ^ (n - 2)).aestronglyMeasurable)
    ?_ hμ (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ?_)
  · filter_upwards [Iic_mem_atBot (0 : ℝ)] with x (hx : x ≤ 0)
    exact ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (le_max_right _ _) _)]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith [neg_abs_le y]) (abs_nonneg y)) _
  · filter_upwards [Iic_mem_atBot y] with x (hx : x ≤ y)
    rw [max_eq_right (sub_nonpos.mpr hx), zero_pow (by omega : n - 2 ≠ 0)]

private lemma measurePreserving_neg_Ioi_Iic :
    MeasurePreserving (fun t : ℝ ↦ -t) (volume.restrict (Set.Ioi (0 : ℝ)))
      (volume.restrict (Set.Iic (0 : ℝ))) := by
  have hae := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (s := Set.Iic (0 : ℝ)) measurableSet_Iic
  rw [show (fun t : ℝ ↦ -t) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) by ext; simp] at hae
  exact ⟨hae.measurable, by rw [Measure.restrict_congr_set Ioi_ae_eq_Ici, hae.map_eq]⟩

private lemma lintegral_Iic_zero_cdf_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∫⁻ u in Set.Iic (0 : ℝ), ENNReal.ofReal (cdf μ u) =
      ∫⁻ y, ENNReal.ofReal (max (-y) 0) ∂μ := by
  rw [← measurePreserving_neg_Ioi_Iic.lintegral_comp_emb (measurableEmbedding_neg (α := ℝ)),
    lintegral_eq_lintegral_meas_le μ (f := fun y : ℝ ↦ max (-y) 0)
      (ae_of_all _ fun _ ↦ le_max_right _ _)
      (by fun_prop : Measurable fun y : ℝ ↦ max (-y) 0).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  congr 1; ext y; simp only [Set.mem_Iic, Set.mem_ofPred_eq, le_max_iff]
  exact ⟨fun h ↦ Or.inl (by linarith),
    fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h0 ↦ absurd ht h0.not_gt)⟩

private lemma integrable_abs_pow_map_neg {μ : Measure ℝ} (k : ℕ)
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ k) μ) :
    Integrable (fun y : ℝ ↦ |y| ^ k) (μ.map Neg.neg) := by
  rw [integrable_map_measure (by fun_prop : Continuous fun y : ℝ ↦ |y| ^ k).aestronglyMeasurable
    measurable_neg.aemeasurable]; simpa [Function.comp_def] using hμ

private lemma integratedSurvival_map_neg_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ}
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (m + 1)) μ) (t : ℝ) :
    have : IsProbabilityMeasure (μ.map Neg.neg) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
    integratedSurvival (μ.map Neg.neg) (m + 2) t =
      ((m + 1).factorial : ℝ)⁻¹ * ∫ y, (max (-t - y) 0) ^ (m + 1) ∂μ := by
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
  rw [integratedSurvival_eq_integral_callPayoff_pow (μ := μ.map Neg.neg) (by omega)
      (integrable_abs_pow_map_neg (m + 1) hμ) t, show m + 2 - 1 = m + 1 from rfl,
    integral_map (μ := μ) (φ := Neg.neg) measurable_neg.aemeasurable
      (f := fun y : ℝ ↦ (callPayoff t y) ^ (m + 1))
      (((lipschitzWith_one_callPayoff_right t).continuous.pow (m + 1)).aestronglyMeasurable)]
  congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [callPayoff_apply, show -y - t = -t - y by ring]

/-- **Integrability of the left-asymptote remainder on `(-∞, 0]`**: for `2 ≤ n` and `|y| ^ (n - 1)`
integrable, the remainder against `((n - 2)!)⁻¹ * ∫ y, (y - u)^(n - 2)` is integrable on `Iic 0`. -/
theorem integrableOn_Iic_zero_integratedSurvival_sub_asymptote {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ) :
    IntegrableOn (fun u ↦ integratedSurvival μ (n - 1) u -
      ((n - 2).factorial : ℝ)⁻¹ * ∫ y, (y - u) ^ (n - 2) ∂μ) (Set.Iic 0) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hcdf_int : IntegrableOn (cdf μ) (Set.Iic 0) := by
      rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
        (monotone_cdf μ).measurable.aestronglyMeasurable (ae_of_all _ fun u ↦ cdf_nonneg μ u),
        lintegral_Iic_zero_cdf_eq]
      exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
        (ae_of_all _ fun _ ↦ le_max_right _ _)).mpr (by
          simpa using integrable_neg_part_pow_of_integrable_abs_pow (k := 1) (m := 1) le_rfl hμ 0)
    exact hcdf_int.neg.congr_fun (fun u _ ↦ by simp [survivalFun_def]) measurableSet_Iic
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := Nat.exists_eq_add_of_le' hn3
    rw [show m + 3 - 1 = m + 2 from rfl] at hμ
    have : IsProbabilityMeasure (μ.map Neg.neg) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
    have hcomp := (measurePreserving_neg_Ioi_Iic.integrable_comp_emb
      (measurableEmbedding_neg (α := ℝ))
      (g := fun u ↦ integratedSurvival (μ.map Neg.neg) (m + 2) (-u))).mp
      ((integrableOn_integratedSurvival_Ioi (μ := μ.map Neg.neg) (by omega)
        (integrable_abs_pow_map_neg (m + 2) hμ) 0).congr_fun
        (fun t _ ↦ by dsimp only [Function.comp_apply]; rw [neg_neg]) measurableSet_Ioi)
    refine IntegrableOn.congr_fun (hcomp.const_mul ((-1 : ℝ) ^ (m + 2)))
      (fun u _ ↦ ?_) measurableSet_Iic
    have hm1 := integrable_abs_pow_of_le (Nat.le_succ (m + 1)) hμ
    rw [integratedSurvival_sub_asymptote_eq (by omega) hm1 u,
      integratedSurvival_map_neg_eq hm1 (-u)]
    simp only [neg_neg]
    rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl, div_eq_mul_inv]; ring

/-- **Left-asymptote improper integral on `(-∞, 0]`**: for `2 ≤ n` and `|y| ^ (n - 1)` integrable,
`∫ u in Iic 0, (integratedSurvival μ (n - 1) u - ((n - 2)!)⁻¹ * ∫ y, (y - u) ^ (n - 2) ∂μ) =
(-1) ^ (n - 1) / (n - 1)! * ∫ y, (max (-y) 0) ^ (n - 1) ∂μ`. -/
theorem integral_Iic_zero_integratedSurvival_sub_asymptote {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ) :
    ∫ u in Set.Iic 0, (integratedSurvival μ (n - 1) u -
        ((n - 2).factorial : ℝ)⁻¹ * ∫ y, (y - u) ^ (n - 2) ∂μ) =
      (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) * ∫ y, (max (-y) 0) ^ (n - 1) ∂μ := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [show (2 - 1 : ℕ) = 1 from rfl, show (2 - 2 : ℕ) = 0 from rfl,
      setIntegral_congr_fun measurableSet_Iic (fun u _ ↦ by simp [survivalFun_def] :
        Set.EqOn _ (fun u ↦ -cdf μ u) (Set.Iic 0)),
      integral_neg, integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Set.Iic (0 : ℝ)))
        (ae_of_all _ fun u ↦ cdf_nonneg μ u) (monotone_cdf μ).measurable.aestronglyMeasurable,
      lintegral_Iic_zero_cdf_eq, ← integral_eq_lintegral_of_nonneg_ae (μ := μ)
        (f := fun y : ℝ ↦ max (-y) 0) (ae_of_all _ fun _ ↦ le_max_right _ _) (by fun_prop)]
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := Nat.exists_eq_add_of_le' hn3
    have hm_sub : m + 3 - 1 = m + 2 := rfl; rw [hm_sub] at hμ
    have hm1 := integrable_abs_pow_of_le (Nat.le_succ (m + 1)) hμ
    have : IsProbabilityMeasure (μ.map Neg.neg) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
    rw [← measurePreserving_neg_Ioi_Iic.integral_comp (measurableEmbedding_neg (α := ℝ)),
      setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by
        dsimp only; rw [integratedSurvival_sub_asymptote_eq (by omega) hm1 (-t),
          integratedSurvival_map_neg_eq hm1 t,
          show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl, div_eq_mul_inv]
        ring : Set.EqOn _ (fun t ↦ (-1 : ℝ) ^ (m + 2) *
          integratedSurvival (μ.map Neg.neg) (m + 2) t) (Set.Ioi 0)),
      integral_const_mul, ← integratedSurvival_add_two (μ.map Neg.neg) (m + 1) 0,
      integratedSurvival_map_neg_eq hμ 0]
    simp only [neg_zero, zero_sub, hm_sub, div_eq_mul_inv]; ring

private lemma integral_sub_pow_eq_of_moments_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m : ℕ}
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ m) μ) (hν : Integrable (fun y : ℝ ↦ |y| ^ m) ν)
    (hmom : ∀ k ∈ Finset.Icc 1 m, ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν) (u : ℝ) :
    ∫ y, (y - u) ^ m ∂μ = ∫ y, (y - u) ^ m ∂ν := by
  have hexp : ∀ ξ : Measure ℝ, IsProbabilityMeasure ξ → Integrable (fun y : ℝ ↦ |y| ^ m) ξ →
      ∫ y, (y - u) ^ m ∂ξ =
        ∑ k ∈ Finset.range (m + 1), ((-u) ^ (m - k) * (m.choose k : ℝ)) * ∫ y, y ^ k ∂ξ := by
    intro ξ _ hξ
    rw [show (fun y : ℝ ↦ (y - u) ^ m) =
        fun y ↦ ∑ k ∈ Finset.range (m + 1), ((-u) ^ (m - k) * (m.choose k : ℝ)) * y ^ k by
      ext y; rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      integral_finsetSum _ fun k hk ↦ (integrable_pow_of_integrable_abs_pow
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hξ).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  rw [hexp μ inferInstance hμ, hexp ν inferInstance hν]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [hmom k (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0,
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩)]

/-- **Full-line integrability of `integratedSurvival` differences under matching lower moments**:
for `2 ≤ n` and probability measures `μ, ν` with finite `(n - 1)`-th absolute moments and equal
moments of orders `1 ≤ k ≤ n - 2`, `integratedSurvival ν (n - 1) - integratedSurvival μ (n - 1)` is
Lebesgue integrable on `ℝ`. -/
theorem integrable_integratedSurvival_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {n : ℕ} (hn : 2 ≤ n)
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ)
    (hν : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν)
    (hmom : ∀ k ∈ Finset.Icc 1 (n - 2), ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν) :
    Integrable (fun x ↦ integratedSurvival ν (n - 1) x - integratedSurvival μ (n - 1) x) := by
  have hasymp_eq := integral_sub_pow_eq_of_moments_eq
    (integrable_abs_pow_of_le (by omega) hμ) (integrable_abs_pow_of_le (by omega) hν) hmom
  have hIic : IntegrableOn
      (fun x ↦ integratedSurvival ν (n - 1) x - integratedSurvival μ (n - 1) x) (Set.Iic 0) :=
    ((integrableOn_Iic_zero_integratedSurvival_sub_asymptote hn hν).sub
      (integrableOn_Iic_zero_integratedSurvival_sub_asymptote hn hμ)).congr_fun
      (fun u _ ↦ by dsimp only [Pi.sub_apply]; rw [hasymp_eq u]; ring) measurableSet_Iic
  have hunion := hIic.union ((integrableOn_integratedSurvival_Ioi (by omega) hν 0).sub
    (integrableOn_integratedSurvival_Ioi (by omega) hμ 0))
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion

/-- **Moment-difference integral identity for `integratedSurvival`**: for `2 ≤ n` and probability
measures `μ, ν` with finite `(n - 1)`-th absolute moments and equal moments of orders
`1 ≤ k ≤ n - 2`, `∫ x, (integratedSurvival ν (n - 1) x - integratedSurvival μ (n - 1) x) =
((n - 1)!)⁻¹ * ((∫ y, y ^ (n - 1) ∂ν) - (∫ y, y ^ (n - 1) ∂μ))`. -/
theorem integral_integratedSurvival_sub_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {n : ℕ} (hn : 2 ≤ n)
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) μ)
    (hν : Integrable (fun y : ℝ ↦ |y| ^ (n - 1)) ν)
    (hmom : ∀ k ∈ Finset.Icc 1 (n - 2), ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν) :
    ∫ x, (integratedSurvival ν (n - 1) x - integratedSurvival μ (n - 1) x) =
      ((n - 1).factorial : ℝ)⁻¹ * ((∫ y, y ^ (n - 1) ∂ν) - (∫ y, y ^ (n - 1) ∂μ)) := by
  set g : ℝ → ℝ := fun x ↦ integratedSurvival ν (n - 1) x - integratedSurvival μ (n - 1) x
  have hg_int : Integrable g := integrable_integratedSurvival_sub hn hμ hν hmom
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hg_int.integrableOn hg_int.integrableOn]
  have hasymp_eq := integral_sub_pow_eq_of_moments_eq
    (integrable_abs_pow_of_le (by omega) hμ) (integrable_abs_pow_of_le (by omega) hν) hmom
  have hIic_eq : ∫ u in Set.Iic 0, g u = (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
      ((∫ y, (max (-y) 0) ^ (n - 1) ∂ν) - (∫ y, (max (-y) 0) ^ (n - 1) ∂μ)) := by
    rw [mul_sub, ← integral_Iic_zero_integratedSurvival_sub_asymptote hn hν,
      ← integral_Iic_zero_integratedSurvival_sub_asymptote hn hμ,
      ← integral_sub (integrableOn_Iic_zero_integratedSurvival_sub_asymptote hn hν)
        (integrableOn_Iic_zero_integratedSurvival_sub_asymptote hn hμ)]
    exact setIntegral_congr_fun measurableSet_Iic fun u _ ↦ by
      dsimp only [g, Pi.sub_apply]; rw [hasymp_eq u]; ring
  rw [hIic_eq]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := Nat.exists_eq_add_of_le' hn
  have hm_sub : m + 2 - 1 = m + 1 := rfl
  rw [show g = fun x ↦ integratedSurvival ν (m + 1) x - integratedSurvival μ (m + 1) x from rfl]
  rw [hm_sub] at hμ hν ⊢
  rw [integral_sub (integrableOn_integratedSurvival_Ioi (by omega) hν 0)
      (integrableOn_integratedSurvival_Ioi (by omega) hμ 0),
    ← integratedSurvival_add_two ν m 0, ← integratedSurvival_add_two μ m 0,
    integratedSurvival_eq_integral_callPayoff_pow (by omega) hν 0,
    integratedSurvival_eq_integral_callPayoff_pow (by omega) hμ 0, hm_sub]
  simp only [callPayoff_apply, sub_zero, ← mul_sub]
  have hcomb : ∀ ξ : Measure ℝ, IsProbabilityMeasure ξ → Integrable (fun y : ℝ ↦ |y| ^ (m + 1)) ξ →
      ∫ y, y ^ (m + 1) ∂ξ =
        (∫ y, (max y 0) ^ (m + 1) ∂ξ) + (-1 : ℝ) ^ (m + 1) * (∫ y, (max (-y) 0) ^ (m + 1) ∂ξ) := by
    intro ξ _ hξ
    have hp : Integrable (fun y : ℝ ↦ (max y 0) ^ (m + 1)) ξ := by
      simpa [callPayoff_apply] using integrable_callPayoff_pow_of_integrable_abs_pow le_rfl hξ 0
    have hn_int : Integrable (fun y : ℝ ↦ (max (-y) 0) ^ (m + 1)) ξ := by
      simpa using integrable_neg_part_pow_of_integrable_abs_pow le_rfl hξ 0
    rw [← integral_const_mul, ← integral_add hp (hn_int.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rcases le_or_gt 0 y with hy | hy
    · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), zero_pow (by positivity), mul_zero,
        add_zero]
    · rw [max_eq_right hy.le, zero_pow (by positivity), zero_add,
        max_eq_left (neg_nonneg.mpr hy.le), ← mul_pow, neg_one_mul, neg_neg]
  rw [hcomb ν inferInstance hν, hcomb μ inferInstance hμ, div_eq_mul_inv]; ring

/-- For probability measures `μ, ν` on `ℝ` with finite second moments and equal means,
`u ↦ callPriceMeasure ν u - callPriceMeasure μ u` is Lebesgue integrable on `ℝ`. -/
theorem integrable_callPriceMeasure_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ 2) μ) (hν : Integrable (fun y : ℝ ↦ |y| ^ 2) ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) :
    Integrable (fun u ↦ callPriceMeasure ν u - callPriceMeasure μ u) := by
  have hmom : ∀ k ∈ Finset.Icc 1 (3 - 2), ∫ y, y ^ k ∂μ = ∫ y, y ^ k ∂ν := fun k hk ↦ by
    obtain rfl : k = 1 := by simp at hk; omega
    simpa using hmean
  exact (integrable_integratedSurvival_sub (n := 3) (by omega) hμ hν hmom).congr
    (ae_of_all _ fun u ↦ by
      dsimp only
      rw [integratedSurvival_two_eq_callPriceMeasure
          (integrable_id_of_integrable_abs_pow (by omega) hν) u,
        integratedSurvival_two_eq_callPriceMeasure
          (integrable_id_of_integrable_abs_pow (by omega) hμ) u])

/-- For probability measures `μ, ν` on `ℝ` with finite second moments and equal means, the `L^1`
tail `∫ u in Iic t, |callPriceMeasure ν u - callPriceMeasure μ u|` tends to `0` as `t → -∞`. -/
theorem tendsto_setIntegral_Iic_abs_sub_callPriceMeasure_atBot {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun y : ℝ ↦ |y| ^ 2) μ) (hν : Integrable (fun y : ℝ ↦ |y| ^ 2) ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) :
    Tendsto (fun t ↦ ∫ u in Set.Iic t, |callPriceMeasure ν u - callPriceMeasure μ u|)
      atBot (𝓝 0) := by
  set g : ℝ → ℝ := fun u ↦ |callPriceMeasure ν u - callPriceMeasure μ u|
  have hg_int : Integrable g := (integrable_callPriceMeasure_sub hμ hν hmean).abs
  rw [show (fun t : ℝ ↦ ∫ u in Set.Iic t, g u) = fun t ↦ ∫ u, (Set.Iic t).indicator g u from
    funext fun t ↦ (integral_indicator measurableSet_Iic).symm,
    show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦
      (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (abs_nonneg _)))
    hg_int (ae_of_all _ fun u ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [Iio_mem_atBot u] with t (ht : t < u)
  exact (Set.indicator_of_notMem (not_le.mpr ht) _).symm

end LeftAsymptoteAndMomentDiff

section StopLossTransform

/-- Mixin predicate asserting that `Ψ : ℝ → ℝ` is a **stop-loss transform**: antitone, convex on
`Set.univ`, with right derivative `derivWithin Ψ (Set.Ioi x) x ∈ [-1, 0]` everywhere, vanishing at
`+∞`, and admitting a finite asymptotic intercept `lim_{x → -∞} (x + Ψ x)`. -/
class IsStopLossTransform (Ψ : ℝ → ℝ) : Prop where
  /-- A stop-loss transform is antitone on `ℝ`. -/
  antitone : Antitone Ψ
  /-- A stop-loss transform is convex on `Set.univ`. -/
  convexOn : ConvexOn ℝ Set.univ Ψ
  /-- The right-hand derivative of a stop-loss transform is bounded below by `-1`. -/
  neg_one_le_rightDeriv : ∀ x : ℝ, -1 ≤ derivWithin Ψ (Set.Ioi x) x
  /-- The right-hand derivative of a stop-loss transform is nonpositive. -/
  rightDeriv_nonpos : ∀ x : ℝ, derivWithin Ψ (Set.Ioi x) x ≤ 0
  /-- A stop-loss transform tends to `0` at `+∞`. -/
  tendsto_atTop : Filter.Tendsto Ψ Filter.atTop (nhds 0)
  /-- `x + Ψ x` converges to a finite real limit as `x → -∞`. -/
  exists_tendsto_add_atBot : ∃ m : ℝ, Filter.Tendsto (fun x ↦ x + Ψ x) Filter.atBot (nhds m)

/-- Characterization of `IsStopLossTransform Ψ` as the conjunction of its six defining axioms. -/
@[simp, grind =]
theorem isStopLossTransform_iff {Ψ : ℝ → ℝ} :
    IsStopLossTransform Ψ ↔
      Antitone Ψ ∧ ConvexOn ℝ Set.univ Ψ ∧ (∀ x : ℝ, -1 ≤ derivWithin Ψ (Set.Ioi x) x) ∧
        (∀ x : ℝ, derivWithin Ψ (Set.Ioi x) x ≤ 0) ∧ Filter.Tendsto Ψ Filter.atTop (nhds 0) ∧
        (∃ m : ℝ, Filter.Tendsto (fun x ↦ x + Ψ x) Filter.atBot (nhds m)) :=
  ⟨fun h ↦ ⟨h.antitone, h.convexOn, h.neg_one_le_rightDeriv, h.rightDeriv_nonpos, h.tendsto_atTop,
    h.exists_tendsto_add_atBot⟩, fun ⟨ha, hc, hn1, hnp, ht, hb⟩ ↦ ⟨ha, hc, hn1, hnp, ht, hb⟩⟩

/-- For a Borel probability measure `μ` on `ℝ` with integrable identity, `callPriceMeasure μ` has
right derivative `-survivalFun μ x` at every `x : ℝ`. -/
theorem hasDerivWithinAt_callPriceMeasure_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) :
    HasDerivWithinAt (callPriceMeasure μ) (-survivalFun μ x) (Set.Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have h0 : Tendsto (fun z : ℝ ↦ z - x) (𝓝[>] x) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_id.sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds |>.trans (by rw [sub_self]))
      (eventually_mem_nhdsWithin.mono fun z (hz : x < z) ↦ sub_pos.mpr hz)
  refine (((tendsto_callPriceMeasure_sub_div_nhdsGT hμ x).comp h0).neg).congr'
    (eventually_mem_nhdsWithin.mono fun z (_ : x < z) ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [slope_def_field, show x + (z - x) = z by ring, ← neg_div, neg_sub]

/-- Right-hand derivative `derivWithin (callPriceMeasure μ) (Ioi x) x = -survivalFun μ x`. -/
theorem derivWithin_callPriceMeasure_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) :
    derivWithin (callPriceMeasure μ) (Set.Ioi x) x = -survivalFun μ x :=
  (hasDerivWithinAt_callPriceMeasure_Ioi hμ x).derivWithin (uniqueDiffWithinAt_Ioi x)

/-- For `[IsProbabilityMeasure μ]` and `Integrable id μ`, `callPriceMeasure μ` tends to `0` at `+∞`.
-/
theorem tendsto_callPriceMeasure_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : Tendsto (callPriceMeasure μ) atTop (𝓝 0) :=
  (tendsto_integratedSurvival_atTop (n := 2) le_rfl (by simpa using hμ.norm)).congr
    (integratedSurvival_two_eq_callPriceMeasure hμ)

/-- For `[IsProbabilityMeasure μ]` and `Integrable id μ`, `x + callPriceMeasure μ x → ∫ y, y ∂μ` as
`x → -∞`. -/
theorem tendsto_add_callPriceMeasure_atBot {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    Tendsto (fun x ↦ x + callPriceMeasure μ x) atBot (𝓝 (∫ y, y ∂μ)) := by
  have hμ' : Integrable (fun y : ℝ ↦ y) μ := hμ
  have hident : ∀ x : ℝ, (x + callPriceMeasure μ x) - ∫ y, y ∂μ = ∫ y, max (x - y) 0 ∂μ := by
    intro x
    rw [← show ∫ y, ((x + callPayoff x y) - y) ∂μ = (x + callPriceMeasure μ x) - ∫ y, y ∂μ by
      rw [integral_sub (f := fun y : ℝ ↦ x + callPayoff x y) (g := fun y : ℝ ↦ y)
          ((integrable_const x).add (integrable_callPayoff_of_integrable_id hμ x)) hμ',
        integral_add (f := fun _ : ℝ ↦ x) (g := callPayoff x) (integrable_const x)
          (integrable_callPayoff_of_integrable_id hμ x),
        integral_const, probReal_univ, one_smul, callPriceMeasure_apply]]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [callPayoff_apply]; rcases le_total x y with hxy | hyx
    · rw [max_eq_left (sub_nonneg.mpr hxy), max_eq_right (sub_nonpos.mpr hxy)]; ring
    · rw [max_eq_right (sub_nonpos.mpr hyx), max_eq_left (sub_nonneg.mpr hyx)]; ring
  suffices h0 : Tendsto (fun x ↦ ∫ y, max (x - y) 0 ∂μ) atBot (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) by
    have hadd := (by simpa using h0 : Tendsto _ atBot (𝓝 (0 : ℝ))).add_const (∫ y, y ∂μ)
    rw [zero_add] at hadd; exact hadd.congr fun x ↦ by linarith [hident x]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ |y|)
    (Eventually.of_forall fun x ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_ hμ'.abs
    (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ?_)
  · filter_upwards [Iic_mem_atBot (0 : ℝ)] with x (hx : x ≤ 0)
    exact ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [neg_abs_le y]) (abs_nonneg y)
  · filter_upwards [Iic_mem_atBot y] with x (hx : x ≤ y)
    exact (max_eq_right (sub_nonpos.mpr hx)).symm

/-- For `[IsProbabilityMeasure μ]` and `Integrable id μ`, `callPriceMeasure μ` is a stop-loss
transform. -/
theorem isStopLossTransform_callPriceMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : IsStopLossTransform (callPriceMeasure μ) where
  antitone := antitone_callPriceMeasure hμ
  convexOn := convexOn_callPriceMeasure hμ
  neg_one_le_rightDeriv x := by
    rw [derivWithin_callPriceMeasure_Ioi hμ x, neg_le_neg_iff]; exact survivalFun_le_one μ x
  rightDeriv_nonpos x := by
    rw [derivWithin_callPriceMeasure_Ioi hμ x]; exact neg_nonpos.mpr (survivalFun_nonneg μ x)
  tendsto_atTop := tendsto_callPriceMeasure_atTop hμ
  exists_tendsto_add_atBot := ⟨∫ y, y ∂μ, tendsto_add_callPriceMeasure_atBot hμ⟩

private lemma rightContinuous_rightDeriv_of_convexOn_univ {Ψ : ℝ → ℝ}
    (hΨ : ConvexOn ℝ Set.univ Ψ) (x : ℝ) :
    ContinuousWithinAt (fun z ↦ derivWithin Ψ (Set.Ioi z) z) (Set.Ici x) x := by
  have hcont : Continuous Ψ := continuousOn_univ.mp (hΨ.continuousOn isOpen_univ)
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hinf := hΨ.rightDeriv_eq_sInf_slope_of_mem_interior (x := x) (by simp)
  obtain ⟨s, ⟨b, ⟨_, hxb⟩, rfl⟩, hsb⟩ := (csInf_lt_iff
    (bddBelow_slope_lt_of_mem_interior hΨ (by simp))
    ⟨slope Ψ x (x + 1), x + 1, ⟨trivial, lt_add_one x⟩, rfl⟩).mp
      (by linarith : sInf (slope Ψ x '' {y | y ∈ (Set.univ : Set ℝ) ∧ x < y}) <
        derivWithin Ψ (Set.Ioi x) x + ε / 2)
  have hcont_slope : ContinuousAt (fun z : ℝ ↦ (Ψ b - Ψ z) / (b - z)) x :=
    (continuousAt_const.sub hcont.continuousAt).div
      (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hxb.ne')
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hcont_slope (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (b - x), lt_min hδ₁ (sub_pos.mpr hxb), fun z (hz : x ≤ z) hz_dist ↦ ?_⟩
  have hzb : z < b := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz)] at hz_dist
    linarith [hz_dist.trans_le (min_le_right δ₁ (b - x))]
  have hd_ge := hΨ.monotoneOn_rightDeriv (by simp) (by simp) hz
  have hd_le := hΨ.rightDeriv_le_slope_of_mem_interior (x := z) (y := b) (by simp) trivial hzb
  rw [slope_def_field] at hd_le hsb
  have hdist_slope := hclose (hz_dist.trans_le (min_le_left δ₁ (b - x)))
  rw [Real.dist_eq] at hdist_slope ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hd_ge)]; linarith [abs_lt.mp hdist_slope]

/-- If `Ψ` is a stop-loss transform, `x ↦ derivWithin Ψ (Ioi x) x + 1` satisfies `IsCdf`. -/
theorem IsStopLossTransform.isCdf_rightDeriv_add_one {Ψ : ℝ → ℝ} (hΨ : IsStopLossTransform Ψ) :
    IsCdf (fun x ↦ derivWithin Ψ (Set.Ioi x) x + 1) where
  monotone a b hab := by
    dsimp only; linarith [hΨ.convexOn.monotoneOn_rightDeriv (by simp) (by simp) hab]
  continuousWithinAt_Ici x :=
    (rightContinuous_rightDeriv_of_convexOn_univ hΨ.convexOn x).add continuousWithinAt_const
  tendsto_atBot := by
    obtain ⟨m, hm⟩ := hΨ.exists_tendsto_add_atBot
    suffices hd : Tendsto (fun x ↦ derivWithin Ψ (Set.Ioi x) x) atBot (𝓝 (-1)) by
      simpa using hd.add_const (1 : ℝ)
    have hsub := ((hm.comp (tendsto_atBot_add_const_right _ 1 tendsto_id)).sub hm).add_const (-1)
    rw [sub_self, zero_add] at hsub
    have hup : Tendsto (fun x : ℝ ↦ Ψ (x + 1) - Ψ x) atBot (𝓝 (-1)) :=
      hsub.congr fun x ↦ by dsimp only [Function.comp_apply, id_eq]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      hΨ.neg_one_le_rightDeriv fun x ↦ ?_
    have hle := hΨ.convexOn.rightDeriv_le_slope_of_mem_interior (x := x) (y := x + 1)
      (by simp) trivial (lt_add_one x)
    rwa [slope_def_field, add_sub_cancel_left, div_one] at hle
  tendsto_atTop := by
    suffices hd : Tendsto (fun x ↦ derivWithin Ψ (Set.Ioi x) x) atTop (𝓝 0) by
      simpa using hd.add_const (1 : ℝ)
    have hshift : Tendsto (fun x : ℝ ↦ Ψ (x - 1)) atTop (𝓝 0) :=
      (hΨ.tendsto_atTop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).congr
        fun x ↦ congrArg Ψ (sub_eq_add_neg x 1).symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hΨ.tendsto_atTop.sub hshift)
      tendsto_const_nhds (fun x ↦ ?_) hΨ.rightDeriv_nonpos
    have hsl := hΨ.convexOn.slope_le_leftDeriv_of_mem_interior trivial (by simp) (sub_one_lt x)
    rw [slope_def_field, show x - (x - 1) = 1 by ring, div_one] at hsl
    exact hsl.trans (hΨ.convexOn.leftDeriv_le_rightDeriv_of_mem_interior (by simp))

/-- The canonical Borel probability measure on `ℝ` induced by a stop-loss transform `Ψ` via the
Lebesgue–Stieltjes cumulative distribution function `x ↦ derivWithin Ψ (Ioi x) x + 1`. -/
noncomputable def IsStopLossTransform.measure {Ψ : ℝ → ℝ} (hΨ : IsStopLossTransform Ψ) :
    Measure ℝ := hΨ.isCdf_rightDeriv_add_one.toStieltjesFunction.measure

/-- Definitional unfolding of `ProbabilityTheory.IsStopLossTransform.measure`. -/
theorem IsStopLossTransform.measure_def {Ψ : ℝ → ℝ} (hΨ : IsStopLossTransform Ψ) :
    hΨ.measure = hΨ.isCdf_rightDeriv_add_one.toStieltjesFunction.measure := by rfl

/-- `hΨ.measure` is a Borel probability measure on `ℝ`. -/
instance IsStopLossTransform.isProbabilityMeasure_measure {Ψ : ℝ → ℝ}
    (hΨ : IsStopLossTransform Ψ) : IsProbabilityMeasure hΨ.measure :=
  hΨ.isCdf_rightDeriv_add_one.isProbabilityMeasure_measure

/-- `cdf hΨ.measure x = derivWithin Ψ (Set.Ioi x) x + 1`. -/
@[simp, grind =]
theorem IsStopLossTransform.cdf_measure {Ψ : ℝ → ℝ} (hΨ : IsStopLossTransform Ψ) (x : ℝ) :
    cdf hΨ.measure x = derivWithin Ψ (Set.Ioi x) x + 1 :=
  congrFun hΨ.isCdf_rightDeriv_add_one.cdf_measure x

/-- `survivalFun hΨ.measure x = -derivWithin Ψ (Set.Ioi x) x`. -/
@[simp, grind =]
theorem IsStopLossTransform.survivalFun_measure {Ψ : ℝ → ℝ} (hΨ : IsStopLossTransform Ψ)
    (x : ℝ) : survivalFun hΨ.measure x = -derivWithin Ψ (Set.Ioi x) x := by
  rw [survivalFun_def, hΨ.cdf_measure x]; ring

private lemma setIntegral_Ioc_survivalFun_measure {Ψ : ℝ → ℝ} (hΨ : IsStopLossTransform Ψ)
    {a b : ℝ} (hab : a ≤ b) : ∫ t in Set.Ioc a b, survivalFun hΨ.measure t = Ψ a - Ψ b := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (continuousOn_univ.mp (hΨ.convexOn.continuousOn isOpen_univ)).continuousOn
    (fun t _ ↦ hΨ.convexOn.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((integrableOn_survivalFun_Ioc hΨ.measure a b).neg.congr_fun
        (fun t _ ↦ by simp) measurableSet_Ioc))
  rw [intervalIntegral.integral_of_le hab,
    setIntegral_congr_fun measurableSet_Ioc (fun t _ ↦ by simp :
      Set.EqOn _ (fun t ↦ -survivalFun hΨ.measure t) (Set.Ioc a b)), integral_neg] at hftc
  linarith

private lemma setIntegral_Ioi_survivalFun_measure_and_integrableOn {Ψ : ℝ → ℝ}
    (hΨ : IsStopLossTransform Ψ) (a : ℝ) :
    IntegrableOn (survivalFun hΨ.measure) (Set.Ioi a) ∧
      ∫ t in Set.Ioi a, survivalFun hΨ.measure t = Ψ a := by
  have hsub : Tendsto (fun b : ℝ ↦ Ψ a - Ψ b) atTop (𝓝 (Ψ a)) := by
    simpa using tendsto_const_nhds.sub hΨ.tendsto_atTop
  have hint : IntegrableOn (survivalFun hΨ.measure) (Set.Ioi a) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto (Ψ a) a
      (fun b ↦ integrableOn_survivalFun_Ioc hΨ.measure a b) tendsto_id (hsub.congr' (by
        filter_upwards [Ici_mem_atTop a] with b (hab : a ≤ b)
        rw [intervalIntegral.integral_of_le hab, ← setIntegral_Ioc_survivalFun_measure hΨ hab]
        exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
          (Real.norm_of_nonneg (survivalFun_nonneg hΨ.measure t)).symm))
  refine ⟨hint, tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi a hint tendsto_id)
    (hsub.congr' ?_)⟩
  filter_upwards [Ici_mem_atTop a] with b (hab : a ≤ b)
  rw [id_eq, intervalIntegral.integral_of_le hab, setIntegral_Ioc_survivalFun_measure hΨ hab]

/-- The identity map on `ℝ` is integrable under `hΨ.measure` for any stop-loss transform `Ψ`. -/
theorem IsStopLossTransform.integrable_id_measure {Ψ : ℝ → ℝ} (hΨ : IsStopLossTransform Ψ) :
    Integrable id hΨ.measure := by
  obtain ⟨m, hm⟩ := hΨ.exists_tendsto_add_atBot
  have h1 := (setIntegral_Ioi_survivalFun_measure_and_integrableOn hΨ 0).1
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
    (measurable_survivalFun hΨ.measure).aestronglyMeasurable
    (ae_of_all _ fun u ↦ survivalFun_nonneg hΨ.measure u),
    show ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun hΨ.measure u) =
      ∫⁻ y, ENNReal.ofReal (max y 0) ∂hΨ.measure by
      rw [lintegral_eq_lintegral_meas_lt hΨ.measure (f := fun y : ℝ ↦ max y 0)
        (ae_of_all _ fun _ ↦ le_max_right _ _) (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top hΨ.measure _)]
      congr 1; ext y; simp [lt_max_iff, hu.not_gt]] at h1
  have hpos : Integrable (fun y : ℝ ↦ max y 0) hΨ.measure :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun _ ↦ le_max_right _ _)).mp h1
  have hcdf_int : IntegrableOn (cdf hΨ.measure) (Set.Iic 0) :=
    integrableOn_Iic_of_intervalIntegral_norm_tendsto (Ψ 0 - m) 0
      (fun a ↦ (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
        (monotone_cdf hΨ.measure).measurable.aestronglyMeasurable
        (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (cdf_nonneg _ t)]; exact cdf_le_one _ t))
      tendsto_id ((tendsto_const_nhds.sub hm).congr' (by
        filter_upwards [Iic_mem_atBot (0 : ℝ)] with a (ha : a ≤ 0)
        rw [id_eq, intervalIntegral.integral_of_le ha, show Ψ 0 - (a + Ψ a) =
            ∫ t in Set.Ioc a 0, cdf hΨ.measure t by
          rw [setIntegral_congr_fun measurableSet_Ioc (fun t _ ↦ by
              dsimp only; rw [survivalFun_def, sub_sub_cancel] :
              Set.EqOn (cdf hΨ.measure : ℝ → ℝ) (fun t ↦ 1 - survivalFun hΨ.measure t)
                (Set.Ioc a 0)),
            integral_sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (integrableOn_survivalFun_Ioc hΨ.measure a 0), setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioc_of_le ha, mul_one, setIntegral_Ioc_survivalFun_measure hΨ ha]
          ring]
        exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
          (Real.norm_of_nonneg (cdf_nonneg hΨ.measure t)).symm))
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
    (monotone_cdf hΨ.measure).measurable.aestronglyMeasurable
    (ae_of_all _ fun u ↦ cdf_nonneg hΨ.measure u), lintegral_Iic_zero_cdf_eq] at hcdf_int
  have hneg : Integrable (fun y : ℝ ↦ max (-y) 0) hΨ.measure :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun _ ↦ le_max_right _ _)).mp hcdf_int
  refine (hpos.sub hneg).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.sub_apply, id_eq]; rcases le_total 0 y with hy | hy
  · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), sub_zero]
  · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), zero_sub, neg_neg]

/-- Stop-loss inversion identity: `callPriceMeasure hΨ.measure x = Ψ x` for every `x : ℝ`. -/
@[grind =]
theorem IsStopLossTransform.callPriceMeasure_measure {Ψ : ℝ → ℝ} (hΨ : IsStopLossTransform Ψ)
    (x : ℝ) : callPriceMeasure hΨ.measure x = Ψ x := by
  rw [callPriceMeasure_eq_setIntegral_survivalFun hΨ.integrable_id_measure x]
  exact (setIntegral_Ioi_survivalFun_measure_and_integrableOn hΨ x).2

/-- If `Tendsto (fun x ↦ x + Ψ x) atBot (𝓝 m)`, then `∫ y, y ∂hΨ.measure = m`. -/
theorem IsStopLossTransform.integral_id_measure {Ψ : ℝ → ℝ} (hΨ : IsStopLossTransform Ψ) {m : ℝ}
    (hm : Tendsto (fun x ↦ x + Ψ x) atBot (𝓝 m)) : ∫ y, y ∂hΨ.measure = m := by
  have htend := tendsto_add_callPriceMeasure_atBot hΨ.integrable_id_measure
  simp_rw [hΨ.callPriceMeasure_measure] at htend
  exact tendsto_nhds_unique htend hm

/-- **Characterization of stop-loss transforms**: `IsStopLossTransform Ψ` holds iff `Ψ` is the
call-option price function of a Borel probability measure on `ℝ` with integrable identity. -/
theorem exists_measure_callPriceMeasure_eq {Ψ : ℝ → ℝ} :
    IsStopLossTransform Ψ ↔
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Integrable id μ ∧ callPriceMeasure μ = Ψ :=
  ⟨fun hΨ ↦ ⟨hΨ.measure, inferInstance, hΨ.integrable_id_measure,
    funext hΨ.callPriceMeasure_measure⟩,
   fun ⟨_, _, hμ, hcall⟩ ↦ hcall ▸ isStopLossTransform_callPriceMeasure hμ⟩

/-- **Stop-loss characterization of first-order stochastic dominance**: for probability measures
`μ, ν` on `ℝ` with integrable identities, `IsStochasticallyDominated μ ν` holds iff
`x ↦ callPriceMeasure ν x - callPriceMeasure μ x` is antitone on `ℝ`. -/
theorem isStochasticallyDominated_iff_antitone_callPriceMeasure_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    IsStochasticallyDominated μ ν ↔
      Antitone (fun x ↦ callPriceMeasure ν x - callPriceMeasure μ x) := by
  rw [isStochasticallyDominated_iff_cdf_le, show (∀ x : ℝ, cdf ν x ≤ cdf μ x) ↔
      ∀ x : ℝ, survivalFun μ x ≤ survivalFun ν x from forall_congr' fun x ↦ by
    rw [survivalFun_def, survivalFun_def]; constructor <;> intro <;> linarith]
  refine ⟨fun h x₁ x₂ hx ↦ ?_, fun hanti x ↦ ?_⟩
  · have hsplit : ∀ ξ : Measure ℝ, IsProbabilityMeasure ξ → Integrable id ξ →
        callPriceMeasure ξ x₁ - callPriceMeasure ξ x₂ =
          ∫ t in Set.Ioc x₁ x₂, survivalFun ξ t := fun ξ _ hξ ↦ by
      rw [callPriceMeasure_eq_setIntegral_survivalFun hξ x₁,
        callPriceMeasure_eq_setIntegral_survivalFun hξ x₂, ← Set.Ioc_union_Ioi_eq_Ioi hx,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (integrableOn_survivalFun_Ioc ξ x₁ x₂) (integrableOn_survivalFun_Ioi hξ x₂),
        add_sub_cancel_right]
    have hle := integral_mono (integrableOn_survivalFun_Ioc μ x₁ x₂)
      (integrableOn_survivalFun_Ioc ν x₁ x₂) h
    linarith [hsplit μ inferInstance hμ, hsplit ν inferInstance hν]
  · have hderiv := ((hasDerivWithinAt_callPriceMeasure_Ioi hν x).sub
      (hasDerivWithinAt_callPriceMeasure_Ioi hμ x))
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hderiv
    have hle : -survivalFun ν x - (-survivalFun μ x) ≤ 0 :=
      le_of_tendsto hderiv (eventually_mem_nhdsWithin.mono fun z (hz : x < z) ↦ by
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti hz.le)) (sub_nonneg.mpr hz.le))
    linarith

/-- **Stop-loss characterization of `ConvexOrder` on `ℝ`**: for probability measures `μ, ν` on `ℝ`
with integrable identities, `ConvexOrder μ ν` holds iff `callPriceMeasure μ ≤ callPriceMeasure ν`
pointwise and `Tendsto (fun x ↦ callPriceMeasure ν x - callPriceMeasure μ x) atBot (𝓝 0)`. -/
theorem convexOrder_iff_callPriceMeasure_le_and_tendsto_sub_atBot {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ConvexOrder μ ν ↔ (∀ x : ℝ, callPriceMeasure μ x ≤ callPriceMeasure ν x) ∧
      Tendsto (fun x ↦ callPriceMeasure ν x - callPriceMeasure μ x) atBot (𝓝 0) := by
  rw [convexOrder_iff_isCallConvexOrder, isCallConvexOrder_iff]
  have htend_diff : Tendsto (fun x ↦ callPriceMeasure ν x - callPriceMeasure μ x)
      atBot (𝓝 ((∫ y, y ∂ν) - (∫ y, y ∂μ))) :=
    ((tendsto_add_callPriceMeasure_atBot hν).sub (tendsto_add_callPriceMeasure_atBot hμ)).congr
      fun x ↦ by ring
  refine ⟨fun ⟨_, _, hmean, hcall⟩ ↦ ⟨hcall, by simpa [hmean] using htend_diff⟩,
    fun ⟨hcall, h0⟩ ↦ ⟨hμ, hν, by linarith [tendsto_nhds_unique htend_diff h0], hcall⟩⟩

/-- Positive non-vacuity witness for `ProbabilityTheory.IsStopLossTransform`, realized by the
non-degenerate symmetric Rademacher probability measure on `ℝ`. -/
theorem exists_isStopLossTransform :
    ∃ (μ : Measure ℝ) (Ψ : ℝ → ℝ), IsProbabilityMeasure μ ∧
      (∀ c : ℝ, μ ≠ Measure.dirac c) ∧ Ψ = callPriceMeasure μ ∧ IsStopLossTransform Ψ := by
  refine ⟨TauCeti.Probability.rademacherMeasure,
    callPriceMeasure TauCeti.Probability.rademacherMeasure, inferInstance, ?_, rfl,
    isStopLossTransform_callPriceMeasure (TauCeti.Probability.integrable_rademacherMeasure id)⟩
  intro c hc
  have hm1 : ∫ x : ℝ, x ∂TauCeti.Probability.rademacherMeasure = c := by rw [hc, integral_dirac]
  have hm2 : ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.rademacherMeasure = c ^ 2 := by
    rw [hc, integral_dirac]
  rw [TauCeti.Probability.integral_rademacherMeasure] at hm1 hm2
  norm_num at hm1 hm2; nlinarith

/-- Negative non-tautology witness for `IsStopLossTransform`, realized by `x ↦ 1`. -/
theorem exists_not_isStopLossTransform : ∃ Ψ : ℝ → ℝ, ¬ IsStopLossTransform Ψ :=
  ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop)⟩

end StopLossTransform

end ProbabilityTheory
