module

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Integral.Integrable
public import TauCeti.Probability.Finance.SimpleStrategy.Basic
public import TauCeti.Probability.Process.TimeMeasure

import PaperLib.Probability.FunctionalLimit.Donsker
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.BrownianMotion.Integral.Square
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Finance.SimpleStrategy.Congruence
import TauCeti.Probability.Finance.SimpleStrategy.Refinement

/-!
# Elementary Predictable Integrals, Stopping Commutation, and Continuous-Horizon Isometry

This module develops the pathwise algebra, random-time stopping commutation, discrete-grid
product formula, continuous-horizon $L^2$ Brownian isometry, cross-grid bilinear covariance,
compensated-square martingale, and domain-authentic non-vacuity and anticipating obstructions for
elementary predictable stochastic integrals (`TauCeti.Finance.simpleHolding` and
`TauCeti.Finance.simpleGains`):

1. **Pathwise calculus and stopping**: bilinearity of `simpleHolding` and `simpleGains` in heights
   and integrators, order-topological pathwise continuity, exact stopping commutation
   `stoppedProcess (simpleGains τ n a X) σ = simpleGains τ n a (stoppedProcess X σ)`, and discrete
   summation by parts `mul_sub_mul_eq_simpleGains_add`.
2. **Square-energy membership and continuous-horizon Brownian isometry**: membership of
   `simpleHolding` in `TauCeti.BrownianIntegrable` and `MemLp · 2 ((timeMeasure t).prod P)`,
   representation independence `simpleGains_congr_timeMeasure_of_ae_eq`, the $L^2$ martingale
   property `martingale_simpleGains` (without boundedness), continuous-horizon Itô isometry, and
   cross-grid difference isometry and bilinear covariance across distinct partitions.
3. **Compensated-square martingale**: finite-$L^p$ moments `memLp_simpleGains_of_bdd` and
   `PaperLib.Probability.StochasticIntegration.martingale_sq_simpleGains_sub` for uniformly bounded
   predictable step heights.
4. **Non-vacuity and anticipating obstruction**: concrete standard Brownian witness on
   `ℕ → C(unitInterval, ℝ)` with unit $L^2$ energy for `(0, 1]` and expectation `1 ≠ 0` for
   `W 1 ω * (W 1 ω - W 0 ω)`.

## Main declarations

* `TauCeti.Finance.simpleHolding_neg`, `TauCeti.Finance.simpleHolding_sub`,
  `TauCeti.Finance.simpleHolding_zero`.
* `TauCeti.Finance.simpleGains_add_price`, `TauCeti.Finance.simpleGains_smul_price`,
  `TauCeti.Finance.simpleGains_neg_price`, `TauCeti.Finance.simpleGains_sub_price`,
  `TauCeti.Finance.simpleGains_zero_price`, `TauCeti.Finance.simpleGains_neg`,
  `TauCeti.Finance.simpleGains_sub`, `TauCeti.Finance.simpleGains_zero`.
* `TauCeti.Finance.continuous_simpleGains_elementary`,
  `TauCeti.Finance.stoppedProcess_simpleGains_apply`,
  `TauCeti.Finance.stoppedProcess_simpleGains`, `TauCeti.Finance.mul_sub_mul_eq_simpleGains_add`,
  `TauCeti.Finance.mul_sub_mul_eq_simpleGains_add_of_ge`.
* `TauCeti.Finance.memLp_simpleHolding`, `TauCeti.Finance.brownianIntegrable_simpleHolding`,
  `TauCeti.Finance.integral_sq_simpleHolding`, `TauCeti.Finance.setIntegral_sq_simpleHolding`,
  `TauCeti.Finance.simpleGains_congr_timeMeasure_of_ae_eq`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_simpleGains`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_simpleGains`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_simpleGains_eq_zero`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_sq_simpleGains_eq_sum`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_sq_simpleGains`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eLpNorm_simpleGains`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_sq_simpleGains_sub`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eLpNorm_simpleGains_sub`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_simpleGains_mul`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_simpleGains_of_bdd`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_four_simpleGains`.
* `PaperLib.Probability.StochasticIntegration.martingale_sq_simpleGains_sub`.
* `ProbabilityTheory.exists_nontrivial_brownian_simpleGains_and_anticipating`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.Finance

/-! ### Pathwise bilinearity, continuity, stopping commutation, and discrete product formula -/

section Pathwise

variable {Ω ι : Type*} [LinearOrder ι]

/-- Negating the strategy heights negates the simple holding process. -/
@[simp, grind =]
theorem simpleHolding_neg (τ : ℕ → ι) (n : ℕ) (a : ℕ → Ω → ℝ) (t : ι) (ω : Ω) :
    simpleHolding τ n (-a) t ω = -simpleHolding τ n a t ω := by
  simpa only [neg_one_smul, neg_one_mul] using simpleHolding_smul τ n (-1) a t ω

/-- Subtracting strategy heights subtracts the corresponding simple holding processes. -/
@[simp, grind =]
theorem simpleHolding_sub (τ : ℕ → ι) (n : ℕ) (a₁ a₂ : ℕ → Ω → ℝ) (t : ι) (ω : Ω) :
    simpleHolding τ n (a₁ - a₂) t ω = simpleHolding τ n a₁ t ω - simpleHolding τ n a₂ t ω := by
  rw [sub_eq_add_neg, simpleHolding_add, simpleHolding_neg, sub_eq_add_neg]

/-- The zero strategy has identically zero simple holding. -/
@[simp, grind =]
theorem simpleHolding_zero (τ : ℕ → ι) (n : ℕ) (t : ι) (ω : Ω) :
    simpleHolding τ n (0 : ℕ → Ω → ℝ) t ω = 0 := by
  simp [simpleHolding_def]

/-- Elementary stochastic gains are additive in the integrator process `X`. -/
@[simp, grind =]
theorem simpleGains_add_price (τ : ℕ → ι) (n : ℕ) (a : ℕ → Ω → ℝ) (X Y : ι → Ω → ℝ) (t : ι)
    (ω : Ω) :
    simpleGains τ n a (X + Y) t ω = simpleGains τ n a X t ω + simpleGains τ n a Y t ω := by
  simp only [simpleGains_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Elementary stochastic gains commute with scalar multiplication of the integrator process `X`. -/
@[simp, grind =]
theorem simpleGains_smul_price (τ : ℕ → ι) (n : ℕ) (a : ℕ → Ω → ℝ) (c : ℝ) (X : ι → Ω → ℝ)
    (t : ι) (ω : Ω) :
    simpleGains τ n a (c • X) t ω = c * simpleGains τ n a X t ω := by
  simp only [simpleGains_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negating the integrator process negates the elementary stochastic gains. -/
@[simp, grind =]
theorem simpleGains_neg_price (τ : ℕ → ι) (n : ℕ) (a : ℕ → Ω → ℝ) (X : ι → Ω → ℝ) (t : ι)
    (ω : Ω) :
    simpleGains τ n a (-X) t ω = -simpleGains τ n a X t ω := by
  simpa only [neg_one_smul, neg_one_mul] using simpleGains_smul_price τ n a (-1) X t ω

/-- Elementary stochastic gains preserve subtraction in the integrator process `X`. -/
@[simp, grind =]
theorem simpleGains_sub_price (τ : ℕ → ι) (n : ℕ) (a : ℕ → Ω → ℝ) (X Y : ι → Ω → ℝ)
    (t : ι) (ω : Ω) :
    simpleGains τ n a (X - Y) t ω = simpleGains τ n a X t ω - simpleGains τ n a Y t ω := by
  rw [sub_eq_add_neg, simpleGains_add_price, simpleGains_neg_price, sub_eq_add_neg]

/-- Trading the zero integrator process yields zero elementary gains. -/
@[simp, grind =]
theorem simpleGains_zero_price (τ : ℕ → ι) (n : ℕ) (a : ℕ → Ω → ℝ) (t : ι) (ω : Ω) :
    simpleGains τ n a (0 : ι → Ω → ℝ) t ω = 0 := by
  simp [simpleGains_def]

/-- Negating the strategy heights negates the elementary stochastic gains. -/
@[simp, grind =]
theorem simpleGains_neg (τ : ℕ → ι) (n : ℕ) (a : ℕ → Ω → ℝ) (X : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    simpleGains τ n (-a) X t ω = -simpleGains τ n a X t ω := by
  simpa only [neg_one_smul, neg_one_mul] using simpleGains_smul τ n (-1) a X t ω

/-- Subtracting strategy heights subtracts the elementary stochastic gains. -/
@[simp, grind =]
theorem simpleGains_sub (τ : ℕ → ι) (n : ℕ) (a₁ a₂ : ℕ → Ω → ℝ) (X : ι → Ω → ℝ)
    (t : ι) (ω : Ω) :
    simpleGains τ n (a₁ - a₂) X t ω = simpleGains τ n a₁ X t ω - simpleGains τ n a₂ X t ω := by
  rw [sub_eq_add_neg, simpleGains_add, simpleGains_neg, sub_eq_add_neg]

/-- The zero strategy yields identically zero elementary stochastic gains. -/
@[simp, grind =]
theorem simpleGains_zero (τ : ℕ → ι) (n : ℕ) (X : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    simpleGains τ n (0 : ℕ → Ω → ℝ) X t ω = 0 := by
  simp [simpleGains_def]

/-- **Pathwise continuity of elementary stochastic integrals**: on a linearly ordered index set
equipped with its order topology, if the sample path `t ↦ X t ω` is continuous, then the elementary
integral path `t ↦ simpleGains τ n a X t ω` is continuous. -/
theorem continuous_simpleGains_elementary [TopologicalSpace ι] [OrderTopology ι]
    {τ : ℕ → ι} {n : ℕ} {a : ℕ → Ω → ℝ} {X : ι → Ω → ℝ} {ω : Ω}
    (hX : Continuous (fun t ↦ X t ω)) :
    Continuous (fun t ↦ simpleGains τ n a X t ω) := by
  simp_rw [simpleGains_def]
  fun_prop

/-- **Exact pathwise stopping commutation** (pointwise form): stopping an elementary stochastic
integral at an arbitrary random time `σ : Ω → WithTop ι` equals the elementary stochastic integral
with respect to the stopped integrator `stoppedProcess X σ`. -/
@[simp, grind =]
theorem stoppedProcess_simpleGains_apply [Nonempty ι] (τ : ℕ → ι) (n : ℕ) (a : ℕ → Ω → ℝ)
    (X : ι → Ω → ℝ) (σ : Ω → WithTop ι) (t : ι) (ω : Ω) :
    stoppedProcess (simpleGains τ n a X) σ t ω =
      simpleGains τ n a (stoppedProcess X σ) t ω := by
  have huntop (u : ι) : ((u : WithTop ι).untopA : ι) = u := by
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
    rfl
  have hmin (u v : ι) : (min (u : WithTop ι) (v : WithTop ι)).untopA = min u v := by
    rw [← WithTop.coe_min, huntop]
  cases hσ : σ ω with
  | top =>
    simp only [stoppedProcess, simpleGains_def, hσ, min_top_right, huntop]
  | coe s =>
    simp only [stoppedProcess, simpleGains_def, hσ, hmin, min_assoc]

/-- **Exact pathwise stopping commutation** (process form): `stoppedProcess (simpleGains τ n a X) σ`
coincides with `simpleGains τ n a (stoppedProcess X σ)` as a process on `ι → Ω → ℝ`. -/
theorem stoppedProcess_simpleGains [Nonempty ι] (τ : ℕ → ι) (n : ℕ) (a : ℕ → Ω → ℝ)
    (X : ι → Ω → ℝ) (σ : Ω → WithTop ι) :
    stoppedProcess (simpleGains τ n a X) σ = simpleGains τ n a (stoppedProcess X σ) := by
  ext t ω
  exact stoppedProcess_simpleGains_apply τ n a X σ t ω

/-- **Discrete-grid summation by parts / product formula**: for arbitrary processes
`X Y : ι → Ω → ℝ`, grid `τ : ℕ → ι`, horizon `t : ι`, and sample `ω : Ω`, the increment of `X * Y`
across the clipped grid decomposes into the two elementary integrals with left-endpoint weights plus
the finite quadratic covariation sum. -/
theorem mul_sub_mul_eq_simpleGains_add (τ : ℕ → ι) (n : ℕ) (X Y : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    X (min (τ n) t) ω * Y (min (τ n) t) ω - X (min (τ 0) t) ω * Y (min (τ 0) t) ω =
      simpleGains τ n (fun j ω' ↦ X (min (τ j) t) ω') Y t ω +
        simpleGains τ n (fun j ω' ↦ Y (min (τ j) t) ω') X t ω +
        ∑ j ∈ range n,
          (X (min (τ (j + 1)) t) ω - X (min (τ j) t) ω) *
            (Y (min (τ (j + 1)) t) ω - Y (min (τ j) t) ω) := by
  induction n with
  | zero => simp [simpleGains_def]
  | succ n ih =>
    have hstep (b : ℕ → Ω → ℝ) (Z : ι → Ω → ℝ) :
        simpleGains τ (n + 1) b Z t ω =
          simpleGains τ n b Z t ω + b n ω * (Z (min (τ (n + 1)) t) ω - Z (min (τ n) t) ω) := by
      rw [simpleGains_def, sum_range_succ, ← simpleGains_def]
    rw [hstep, hstep, sum_range_succ]
    linear_combination ih

/-- Specialization of `mul_sub_mul_eq_simpleGains_add` at any horizon `t ≥ τ n` when `τ` is
monotone on `Set.Iic n`. -/
theorem mul_sub_mul_eq_simpleGains_add_of_ge {τ : ℕ → ι} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) {t : ι} (ht : τ n ≤ t) (X Y : ι → Ω → ℝ) (ω : Ω) :
    X (τ n) ω * Y (τ n) ω - X (τ 0) ω * Y (τ 0) ω =
      simpleGains τ n (fun j ω' ↦ X (τ j) ω') Y t ω +
        simpleGains τ n (fun j ω' ↦ Y (τ j) ω') X t ω +
        ∑ j ∈ range n,
          (X (τ (j + 1)) ω - X (τ j) ω) * (Y (τ (j + 1)) ω - Y (τ j) ω) := by
  have hle (j : ℕ) (hj : j ≤ n) : τ j ≤ t := (hτ hj Set.self_mem_Iic hj).trans ht
  have hbase := mul_sub_mul_eq_simpleGains_add τ n X Y t ω
  rw [min_eq_left ht, min_eq_left (hle 0 (Nat.zero_le n))] at hbase
  rw [hbase]
  have hg (U V : ι → Ω → ℝ) : simpleGains τ n (fun j ω' ↦ U (min (τ j) t) ω') V t ω =
      simpleGains τ n (fun j ω' ↦ U (τ j) ω') V t ω := by
    rw [simpleGains_def, simpleGains_def]
    exact sum_congr rfl fun j hj ↦ by rw [min_eq_left (hle j (mem_range.mp hj).le)]
  have hsum : ∑ j ∈ range n,
      (X (min (τ (j + 1)) t) ω - X (min (τ j) t) ω) *
        (Y (min (τ (j + 1)) t) ω - Y (min (τ j) t) ω) =
      ∑ j ∈ range n, (X (τ (j + 1)) ω - X (τ j) ω) * (Y (τ (j + 1)) ω - Y (τ j) ω) :=
    sum_congr rfl fun j hj ↦ by
      have hj' := mem_range.mp hj
      rw [min_eq_left (hle (j + 1) hj'), min_eq_left (hle j hj'.le)]
  rw [hg X Y, hg Y X, hsum]

end Pathwise

/-! ### Square-energy membership, energy formulas, and `timeMeasure` congruence on `ℝ≥0` -/

section EnergyAndCongruence

private lemma timeMeasure_Ioc_of_le (t : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) :
    timeMeasure t (Ioc a b) = ENNReal.ofReal ((min b t : ℝ) - (min a t : ℝ)) := by
  rw [timeMeasure_Ioc]
  rcases le_total a t with hat | hta
  · rw [min_eq_left (NNReal.coe_le_coe.mpr hat), NNReal.coe_min]
  · have hbt : (min b t : ℝ≥0) ≤ a := (min_le_right b t).trans hta
    rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hbt)),
      min_eq_right (NNReal.coe_le_coe.mpr hta),
      min_eq_right (NNReal.coe_le_coe.mpr (hta.trans hab)), sub_self, ENNReal.ofReal_zero]

private lemma simpleHolding_sq {Ω ι : Type*} [LinearOrder ι] {τ : ℕ → ι} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) (a : ℕ → Ω → ℝ) (t : ι) (ω : Ω) :
    (simpleHolding τ n a t ω) ^ 2 =
      simpleHolding τ n (fun j ω' ↦ (a j ω') ^ 2) t ω := by
  by_cases ht : t ∈ Ioc (τ 0) (τ n)
  · obtain ⟨j, hj, htj⟩ := exists_lt_mem_Ioc_of_mem_Ioc ht
    rw [simpleHolding_of_mem_Ioc hτ hj htj, simpleHolding_of_mem_Ioc hτ hj htj]
  · rw [simpleHolding_of_notMem_Ioc hτ ht, simpleHolding_of_notMem_Ioc hτ ht, zero_pow two_ne_zero]

private lemma memLp_indicator_Ioc_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [SFinite P] {u v t : ℝ≥0} {ξ : Ω → ℝ} (hξ₂ : MemLp ξ 2 P) :
    MemLp (fun p : ℝ≥0 × Ω ↦ (Ioc u v).indicator (fun _ ↦ ξ p.2) p.1) 2
      ((timeMeasure t).prod P) := by
  have h1 : MemLp (fun p : ℝ≥0 × Ω ↦ ξ p.2) 2 ((timeMeasure t).prod P) :=
    hξ₂.comp_snd (timeMeasure t)
  have h2 : (fun p : ℝ≥0 × Ω ↦ (Ioc u v).indicator (fun _ ↦ ξ p.2) p.1) =
      (Ioc u v ×ˢ (univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦ ξ p.2) := by
    ext ⟨s, ω⟩
    by_cases hs : s ∈ Ioc u v <;> simp [hs]
  rw [h2]
  exact h1.indicator (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet

/-- On any s-finite sample space, a `simpleHolding` with `L²(P)` heights belongs to
`L²((timeMeasure t).prod P)` on every finite horizon `t : ℝ≥0`. -/
theorem memLp_simpleHolding {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
    (τ : ℕ → ℝ≥0) {n : ℕ} {a : ℕ → Ω → ℝ} (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    MemLp (Function.uncurry (simpleHolding τ n a)) 2 ((timeMeasure t).prod P) := by
  have heq : Function.uncurry (simpleHolding τ n a) =
      fun p : ℝ≥0 × Ω ↦ ∑ j ∈ range n,
        (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ a j p.2) p.1 := by
    ext ⟨s, ω⟩
    exact simpleHolding_def τ n a s ω
  rw [heq]
  exact memLp_finsetSum _ fun j hj ↦ memLp_indicator_Ioc_mul (ha₂ j (mem_range.mp hj))

/-- **Expected-square-energy membership for elementary step processes**: if each `a j` (`j < n`) is
strongly `ℱ (τ j)`-measurable and belongs to `L²(P)`, then `simpleHolding τ n a` belongs to
`TauCeti.BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_simpleHolding {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P]
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) :
    BrownianIntegrable ℱ P (simpleHolding τ n a) := by
  refine ⟨isStronglyPredictable_simpleHolding ha, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  exact memLp_simpleHolding τ ha₂ T

/-- **Exact product-square-integral formula for `simpleHolding`**: for a partition `τ` monotone up
to `n` and `L²(P)` heights `a j`, the expected square energy on `(0, t] × Ω` equals
`∑ j ∈ range n, (∫ ω, a j ω ^ 2 ∂P) * (min (τ (j + 1)) t - min (τ j) t)`. -/
theorem integral_sq_simpleHolding {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    ∫ p, (simpleHolding τ n a p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) =
      ∑ j ∈ range n,
        (∫ ω, a j ω ^ 2 ∂P) * ((min (τ (j + 1)) t : ℝ) - (min (τ j) t : ℝ)) := by
  have hterm_int (j : ℕ) (hj : j < n) :
      Integrable (fun p : ℝ≥0 × Ω ↦
        (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ (a j p.2) ^ 2) p.1)
        ((timeMeasure t).prod P) := by
    have hmem := memLp_indicator_Ioc_mul (t := t) (u := τ j) (v := τ (j + 1)) (ha₂ j hj)
    refine hmem.integrable_sq.congr (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    by_cases hs : s ∈ Ioc (τ j) (τ (j + 1)) <;> simp [hs]
  have hp_eq (p : ℝ≥0 × Ω) :
      (simpleHolding τ n a p.1 p.2) ^ 2 =
        ∑ j ∈ range n,
          (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ (a j p.2) ^ 2) p.1 := by
    rw [simpleHolding_sq hτ, simpleHolding_def]
  simp_rw [hp_eq]
  rw [integral_finsetSum _ fun j hj ↦ hterm_int j (mem_range.mp hj)]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j < n := mem_range.mp hj
  have hprod : (fun p : ℝ≥0 × Ω ↦
      (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ (a j p.2) ^ 2) p.1) =
      fun p : ℝ≥0 × Ω ↦
        ((Ioc (τ j) (τ (j + 1))).indicator (fun _ : ℝ≥0 ↦ (1 : ℝ)) p.1) * (a j p.2) ^ 2 := by
    ext ⟨s, ω⟩
    by_cases hs : s ∈ Ioc (τ j) (τ (j + 1)) <;> simp [hs]
  rw [hprod, integral_prod_mul (f := (Ioc (τ j) (τ (j + 1))).indicator fun _ : ℝ≥0 ↦ (1 : ℝ))
      (g := fun ω ↦ (a j ω) ^ 2),
    integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_one,
    Measure.real_def, timeMeasure_Ioc_of_le t (hτ hj'.le hj' (Nat.le_succ j)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_min_right (t : ℝ)
      (NNReal.coe_le_coe.mpr (hτ hj'.le hj' (Nat.le_succ j))))), mul_comm]

/-- **Pathwise quadratic energy formula for `simpleHolding`**: for a partition `τ` monotone up to
`n`, the Lebesgue integral of `(simpleHolding τ n a s ω) ^ 2` over `s ∈ Ioc 0 t` equals
`∑ j ∈ range n, (a j ω) ^ 2 * (min (τ (j + 1)) t - min (τ j) t)`. -/
theorem setIntegral_sq_simpleHolding {Ω : Type*} {τ : ℕ → ℝ≥0} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) (a : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ∫ s in Ioc 0 t, (simpleHolding τ n a s ω) ^ 2
      ∂(Measure.comap ((↑) : ℝ≥0 → ℝ) volume) =
      ∑ j ∈ range n, (a j ω) ^ 2 * ((min (τ (j + 1)) t : ℝ) - (min (τ j) t : ℝ)) := by
  rw [← timeMeasure_def]
  have hp_eq (s : ℝ≥0) :
      (simpleHolding τ n a s ω) ^ 2 =
        ∑ j ∈ range n, (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ (a j ω) ^ 2) s := by
    rw [simpleHolding_sq hτ, simpleHolding_def]
  simp_rw [hp_eq]
  rw [integral_finsetSum _ fun _ _ ↦ (integrable_const _).indicator measurableSet_Ioc]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j < n := mem_range.mp hj
  have hstep : τ j ≤ τ (j + 1) := hτ hj'.le hj' (Nat.le_succ j)
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, Measure.real_def,
    timeMeasure_Ioc_of_le t hstep,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_min_right (t : ℝ)
      (NNReal.coe_le_coe.mpr hstep))), mul_comm]

/-- **Representation independence of `simpleGains` on `ℝ≥0`**: if two simple holdings over
partitions monotone up to `n` and `m` agree `timeMeasure t`-almost everywhere along a fixed sample
`ω`, then their elementary stochastic gains at time `t` against **any** process `X : ℝ≥0 → Ω → ℝ`
are equal. -/
theorem simpleGains_congr_timeMeasure_of_ae_eq {Ω : Type*} {τ ρ : ℕ → ℝ≥0} {n m : ℕ}
    {a b : ℕ → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hτ : MonotoneOn τ (Set.Iic n)) (hρ : MonotoneOn ρ (Set.Iic m)) (ω : Ω)
    (hab : (fun u ↦ simpleHolding τ n a u ω) =ᵐ[timeMeasure t]
      (fun u ↦ simpleHolding ρ m b u ω)) :
    simpleGains τ n a X t ω = simpleGains ρ m b X t ω := by
  let τ' : ℕ → ℝ := fun j ↦ (τ j : ℝ)
  let ρ' : ℕ → ℝ := fun j ↦ (ρ j : ℝ)
  let X' : ℝ → Ω → ℝ := fun x ω' ↦ X x.toNNReal ω'
  have hτ' : MonotoneOn τ' (Set.Iic n) := fun i hi j hj hij ↦ NNReal.coe_le_coe.mpr (hτ hi hj hij)
  have hρ' : MonotoneOn ρ' (Set.Iic m) := fun i hi j hj hij ↦ NNReal.coe_le_coe.mpr (hρ hi hj hij)
  have hhold (σ : ℕ → ℝ≥0) (k : ℕ) (c : ℕ → Ω → ℝ) (u : ℝ) (hu0 : 0 ≤ u) :
      simpleHolding (fun j ↦ (σ j : ℝ)) k c u ω = simpleHolding σ k c u.toNNReal ω := by
    rw [simpleHolding_def, simpleHolding_def]
    refine sum_congr rfl fun j _ ↦ ?_
    have hmem : u ∈ Ioc (σ j : ℝ) (σ (j + 1) : ℝ) ↔ u.toNNReal ∈ Ioc (σ j) (σ (j + 1)) := by
      simp [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal u hu0]
    by_cases h : u ∈ Ioc (σ j : ℝ) (σ (j + 1) : ℝ)
    · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (hmem.not.mp h)]
  have hgains (σ : ℕ → ℝ≥0) (k : ℕ) (c : ℕ → Ω → ℝ) :
      simpleGains σ k c X t ω = simpleGains (fun j ↦ (σ j : ℝ)) k c X' (t : ℝ) ω := by
    rw [simpleGains_def, simpleGains_def]
    exact sum_congr rfl fun _ _ ↦ by simp [X', ← NNReal.coe_min]
  rw [hgains τ n a, hgains ρ m b]
  refine simpleGains_congr_on_horizon_of_ae_eq hτ' hρ' (τ 0).coe_nonneg (ρ 0).coe_nonneg ω ?_
  let S : Set ℝ≥0 := {s : ℝ≥0 | simpleHolding τ n a s ω ≠ simpleHolding ρ m b s ω}
  have hS_meas : MeasurableSet S := by
    have hm (σ : ℕ → ℝ≥0) (k : ℕ) (c : ℕ → Ω → ℝ) :
        Measurable (fun s : ℝ≥0 ↦ simpleHolding σ k c s ω) := by
      simp_rw [simpleHolding_def]
      exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc
    exact (measurableSet_eq_fun (hm τ n a) (hm ρ m b)).compl
  have hS0 : volume (((↑) : ℝ≥0 → ℝ) '' (S ∩ Ioc 0 t)) = 0 := by
    rw [← timeMeasure_apply t hS_meas]
    exact MeasureTheory.ae_iff.mp hab
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc, MeasureTheory.ae_iff]
  refine measure_mono_null (fun u hu ↦ ?_) hS0
  push Not at hu
  obtain ⟨huI, hne⟩ := hu
  refine ⟨u.toNNReal, ⟨?_, Real.toNNReal_pos.mpr huI.1, Real.toNNReal_le_iff_le_coe.mpr huI.2⟩,
    Real.coe_toNNReal u huI.1.le⟩
  rwa [hhold τ n a u huI.1.le, hhold ρ m b u huI.1.le] at hne

end EnergyAndCongruence

end TauCeti.Finance

/-! ### Continuous-horizon Brownian isometry, cross-grid covariance, and compensated square -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section IsometryAndCovariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private lemma exists_clipped_grid_simpleGains {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    ∃ (τ' : ℕ → ℝ≥0) (a' : ℕ → Ω → ℝ),
      MonotoneOn τ' (Set.Iic n) ∧
      (∀ j < n, StronglyMeasurable[ℱ (τ' j)] (a' j)) ∧
      (∀ j < n, MemLp (a' j) 2 P) ∧
      (∀ ω, simpleGains τ n a W t ω =
        ∑ j ∈ range n, a' j ω * (W (τ' (j + 1)) ω - W (τ' j) ω)) ∧
      (∀ j < n, (∫ ω, a' j ω ^ 2 ∂P) * ((τ' (j + 1) : ℝ) - τ' j) =
        (∫ ω, a j ω ^ 2 ∂P) * ((min (τ (j + 1)) t : ℝ) - (min (τ j) t : ℝ))) := by
  classical
  refine ⟨fun j ↦ min (τ j) t, fun j ↦ if τ j ≤ t then a j else 0,
    fun i hi j hj hij ↦ min_le_min_right t (hτ hi hj hij), ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjt : τ j ≤ t
    · simpa [hjt, min_eq_left hjt] using (ha j hj).mono (ℱ.mono (le_min le_rfl hjt))
    · simpa [hjt] using (stronglyMeasurable_zero : StronglyMeasurable[ℱ (min (τ j) t)] (0 : Ω → ℝ))
  · intro j hj
    by_cases hjt : τ j ≤ t <;> simp [hjt, ha₂ j hj]
  · intro ω
    rw [simpleGains_def]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    by_cases hjt : τ j ≤ t
    · simp [hjt]
    · have htj : t ≤ τ j := le_of_not_ge hjt
      simp [hjt, min_eq_right htj, min_eq_right (htj.trans (hτ hj'.le hj' (Nat.le_succ j)))]
  · intro j hj
    by_cases hjt : τ j ≤ t
    · simp [hjt, NNReal.coe_min]
    · have htj : t ≤ τ j := le_of_not_ge hjt
      have htj1 : t ≤ τ (j + 1) := htj.trans (hτ hj.le hj (Nat.le_succ j))
      simp [min_eq_right htj, min_eq_right htj1,
        min_eq_right (NNReal.coe_le_coe.mpr htj), min_eq_right (NNReal.coe_le_coe.mpr htj1)]

/-- At any continuous observation horizon `t : ℝ≥0`, the elementary Brownian integral
`simpleGains τ n a W t` with `L²(P)` predictable heights belongs to `L²(P)`. -/
theorem memLp_simpleGains (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    MemLp (simpleGains τ n a W t) 2 P := by
  obtain ⟨τ', a', hτ', ha', ha₂', heq, -⟩ := exists_clipped_grid_simpleGains (W := W) hτ ha ha₂ t
  rw [funext heq]
  exact hW.memLp_sum_mul_sub hτ' ha' ha₂'

/-- **Martingale property of elementary Brownian integrals**: for a filtered pre-Brownian motion
`W` and `L²(P)` left-measurable step heights `a j` (`j < n`), the process `simpleGains τ n a W` is
a martingale with respect to `(ℱ, P)` (without any boundedness hypothesis on `a`). -/
theorem martingale_simpleGains (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) :
    Martingale (simpleGains τ n a W) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine hW.martingale.simpleGains hτ ha fun j hj t ↦ ?_
  rcases le_total (τ j) t with hjt | htj
  · have hmin : min (τ j) t = τ j := min_eq_left hjt
    have hstep : τ j ≤ min (τ (j + 1)) t := le_min (hτ hj.le hj (Nat.le_succ j)) hjt
    have hm : MemLp (fun ω ↦ a j ω * (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω)) 2 P := by
      rw [hmin]
      exact hW.memLp_mul_sub hstep (ha j hj) (ha₂ j hj)
    exact hm.integrable one_le_two
  · have h0 : a j * (W (min (τ (j + 1)) t) - W (min (τ j) t)) = 0 := by
      ext ω
      simp [min_eq_right htj, min_eq_right (htj.trans (hτ hj.le hj (Nat.le_succ j)))]
    rw [h0]
    exact integrable_zero _ _ _

/-- At every continuous horizon `t : ℝ≥0`, the elementary Brownian integral `simpleGains τ n a W t`
has zero expectation. -/
theorem integral_simpleGains_eq_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    ∫ ω, simpleGains τ n a W t ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm := hW.martingale_simpleGains hτ ha ha₂
  have hset := hm.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  rw [Measure.restrict_univ] at hset
  rw [← hset]
  have h0 (ω : Ω) : simpleGains τ n a W 0 ω = 0 :=
    simpleGains_of_le hτ (zero_le : (0 : ℝ≥0) ≤ τ 0) W ω
  simp [h0]

/-- **Continuous-horizon Brownian second-moment sum formula**: at every `t : ℝ≥0`, the second moment
of `simpleGains τ n a W t` equals the clipped sum
`∑ j ∈ range n, (∫ ω, a j ω ^ 2 ∂P) * (min (τ (j + 1)) t - min (τ j) t)`. -/
theorem integral_sq_simpleGains_eq_sum (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    ∫ ω, (simpleGains τ n a W t ω) ^ 2 ∂P =
      ∑ j ∈ range n,
        (∫ ω, a j ω ^ 2 ∂P) * ((min (τ (j + 1)) t : ℝ) - (min (τ j) t : ℝ)) := by
  obtain ⟨τ', a', hτ', ha', ha₂', heq, hterm⟩ :=
    exists_clipped_grid_simpleGains (W := W) hτ ha ha₂ t
  simp_rw [heq]
  rw [hW.integral_sq_sum_mul_sub hτ' ha' ha₂']
  exact sum_congr rfl fun j hj ↦ hterm j (mem_range.mp hj)

/-- **Continuous-horizon Brownian Itô isometry** (second-moment form): at every horizon `t : ℝ≥0`,
`∫ ω, (simpleGains τ n a W t ω) ^ 2 ∂P =`
`∫ p, (simpleHolding τ n a p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)`. -/
theorem integral_sq_simpleGains (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    ∫ ω, (simpleGains τ n a W t ω) ^ 2 ∂P =
      ∫ p, (simpleHolding τ n a p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [hW.integral_sq_simpleGains_eq_sum hτ ha ha₂ t, integral_sq_simpleHolding hτ ha₂ t]

/-- **Continuous-horizon Brownian Itô isometry** (`eLpNorm` form): at every horizon `t : ℝ≥0`,
`eLpNorm (simpleGains τ n a W t) 2 P =`
`eLpNorm (Function.uncurry (simpleHolding τ n a)) 2 ((timeMeasure t).prod P)`. -/
theorem eLpNorm_simpleGains (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    eLpNorm (simpleGains τ n a W t) 2 P =
      eLpNorm (Function.uncurry (simpleHolding τ n a)) 2 ((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm1 := hW.memLp_simpleGains hτ ha ha₂ t
  have hm2 := memLp_simpleHolding τ ha₂ t
  rw [hm1.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    hm2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hW.integral_sq_simpleGains hτ ha ha₂ t]
  rfl

private lemma refine_to_grid_simpleHolding
    {σ τ : ℕ → ℝ≥0} {N n : ℕ} {a : ℕ → Ω → ℝ}
    (hσ : MonotoneOn σ (Set.Iic N))
    (hmem : ∀ j ≤ n, ∃ r ≤ N, σ r = τ j)
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) :
    ∃ a' : ℕ → Ω → ℝ,
      (∀ r < N, StronglyMeasurable[ℱ (σ r)] (a' r)) ∧
      (∀ r < N, MemLp (a' r) 2 P) ∧
      (∀ t ω, simpleHolding σ N a' t ω = simpleHolding τ n a t ω) := by
  classical
  let L (j : ℕ) : ℕ := if hj : j < n then (hmem j hj.le).choose else 0
  let U (j : ℕ) : ℕ := if hj : j < n then (hmem (j + 1) hj).choose else 0
  have hL (j : ℕ) (hj : j < n) : L j ≤ N ∧ σ (L j) = τ j := by
    simpa [L, hj] using (hmem j hj.le).choose_spec
  have hU (j : ℕ) (hj : j < n) : U j ≤ N ∧ σ (U j) = τ (j + 1) := by
    simpa [U, hj] using (hmem (j + 1) hj).choose_spec
  refine ⟨fun r ω ↦ ∑ j ∈ range n, if L j ≤ r ∧ r < U j then a j ω else 0, ?_, ?_, ?_⟩
  · intro r hr
    refine Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    by_cases hij : L j ≤ r ∧ r < U j
    · simpa [hij] using (ha j hj').mono (ℱ.mono ((hL j hj').2 ▸ hσ (hL j hj').1 hr.le hij.1))
    · simpa [hij] using (stronglyMeasurable_const : StronglyMeasurable[ℱ (σ r)] fun _ : Ω ↦ (0 : ℝ))
  · intro r _
    refine memLp_finsetSum _ fun j hj ↦ ?_
    by_cases hij : L j ≤ r ∧ r < U j
    · simpa [hij] using ha₂ j (mem_range.mp hj)
    · simp [hij]
  · intro t ω
    rw [simpleHolding_eq_sum_indicator_Ioc (range n) hσ L U
      (fun j hj ↦ (hL j (mem_range.mp hj)).1)
      (fun j hj ↦ (hU j (mem_range.mp hj)).1), simpleHolding_def]
    exact sum_congr rfl fun j hj ↦ by
      rw [(hL j (mem_range.mp hj)).2, (hU j (mem_range.mp hj)).2]

private lemma exists_common_grid_simpleHolding
    {τ ρ : ℕ → ℝ≥0} {n m : ℕ} {a b : ℕ → Ω → ℝ}
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P)
    (hb : ∀ k < m, StronglyMeasurable[ℱ (ρ k)] (b k))
    (hb₂ : ∀ k < m, MemLp (b k) 2 P) :
    ∃ (N : ℕ) (σ : ℕ → ℝ≥0) (a' b' : ℕ → Ω → ℝ),
      StrictMonoOn σ (Set.Iic N) ∧
      (∀ r < N, StronglyMeasurable[ℱ (σ r)] (a' r)) ∧
      (∀ r < N, MemLp (a' r) 2 P) ∧
      (∀ r < N, StronglyMeasurable[ℱ (σ r)] (b' r)) ∧
      (∀ r < N, MemLp (b' r) 2 P) ∧
      (∀ t ω, simpleHolding σ N a' t ω = simpleHolding τ n a t ω) ∧
      (∀ t ω, simpleHolding σ N b' t ω = simpleHolding ρ m b t ω) := by
  classical
  let d : Finset ℝ≥0 := insert 0 (((range (n + 1)).image τ) ∪ ((range (m + 1)).image ρ))
  obtain ⟨σ, -, hσ, -, himage, -⟩ :=
    d.exists_strictMonoOn_Iic_surj ⟨0, mem_insert_self _ _⟩
  let N := d.card - 1
  have hsurj (x : ℝ≥0) (hx : x ∈ d) : ∃ r ≤ N, σ r = x := by
    have hximg : x ∈ σ '' Set.Iic N := himage.symm ▸ hx
    exact hximg
  obtain ⟨a', ha', ha₂', hhold_a⟩ := refine_to_grid_simpleHolding hσ.monotoneOn
    (fun j hj ↦ hsurj _ (mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem τ (mem_range.mpr (by omega)))))) ha ha₂
  obtain ⟨b', hb', hb₂', hhold_b⟩ := refine_to_grid_simpleHolding hσ.monotoneOn
    (fun k hk ↦ hsurj _ (mem_insert_of_mem (mem_union_right _
      (mem_image_of_mem ρ (mem_range.mpr (by omega)))))) hb hb₂
  exact ⟨N, σ, a', b', hσ, ha', ha₂', hb', hb₂', hhold_a, hhold_b⟩

/-- **Cross-grid difference second-moment isometry**: for two elementary predictable integrands on
possibly different monotone partitions `τ` and `ρ`, the mean-square difference of their Brownian
gains at any horizon `t : ℝ≥0` equals the product-measure square energy of the difference of their
holdings. -/
theorem integral_sq_simpleGains_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ ρ : ℕ → ℝ≥0} {n m : ℕ} {a b : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) (ha₂ : ∀ j < n, MemLp (a j) 2 P)
    (hρ : MonotoneOn ρ (Set.Iic m)) (hb : ∀ k < m, StronglyMeasurable[ℱ (ρ k)] (b k))
    (hb₂ : ∀ k < m, MemLp (b k) 2 P) (t : ℝ≥0) :
    ∫ ω, (simpleGains τ n a W t ω - simpleGains ρ m b W t ω) ^ 2 ∂P =
      ∫ p, (simpleHolding τ n a p.1 p.2 - simpleHolding ρ m b p.1 p.2) ^ 2
        ∂((timeMeasure t).prod P) := by
  obtain ⟨N, σ, a', b', hσ, ha', ha₂', hb', hb₂', hhold_a, hhold_b⟩ :=
    exists_common_grid_simpleHolding ha ha₂ hb hb₂
  have hgains_a (ω : Ω) : simpleGains σ N a' W t ω = simpleGains τ n a W t ω :=
    simpleGains_congr_timeMeasure_of_ae_eq hσ.monotoneOn hτ ω (.of_forall fun u ↦ hhold_a u ω)
  have hgains_b (ω : Ω) : simpleGains σ N b' W t ω = simpleGains ρ m b W t ω :=
    simpleGains_congr_timeMeasure_of_ae_eq hσ.monotoneOn hρ ω (.of_forall fun u ↦ hhold_b u ω)
  have hsub_gains (ω : Ω) :
      simpleGains τ n a W t ω - simpleGains ρ m b W t ω =
        simpleGains σ N (a' - b') W t ω := by
    rw [← hgains_a ω, ← hgains_b ω, simpleGains_sub]
  have hsub_hold (p : ℝ≥0 × Ω) :
      simpleHolding τ n a p.1 p.2 - simpleHolding ρ m b p.1 p.2 =
        simpleHolding σ N (a' - b') p.1 p.2 := by
    rw [← hhold_a p.1 p.2, ← hhold_b p.1 p.2, simpleHolding_sub]
  simp_rw [hsub_gains, hsub_hold]
  exact hW.integral_sq_simpleGains hσ.monotoneOn
    (fun r hr ↦ (ha' r hr).sub (hb' r hr))
    (fun r hr ↦ (ha₂' r hr).sub (hb₂' r hr)) t

/-- **Cross-grid difference isometry** (`eLpNorm` form): for two elementary predictable integrands
on possibly different monotone partitions `τ` and `ρ`, the `L²(P)` distance between their Brownian
gains equals the `L²((timeMeasure t).prod P)` distance between their holdings. -/
theorem eLpNorm_simpleGains_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ ρ : ℕ → ℝ≥0} {n m : ℕ} {a b : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) (ha₂ : ∀ j < n, MemLp (a j) 2 P)
    (hρ : MonotoneOn ρ (Set.Iic m)) (hb : ∀ k < m, StronglyMeasurable[ℱ (ρ k)] (b k))
    (hb₂ : ∀ k < m, MemLp (b k) 2 P) (t : ℝ≥0) :
    eLpNorm (simpleGains τ n a W t - simpleGains ρ m b W t) 2 P =
      eLpNorm (fun p ↦ simpleHolding τ n a p.1 p.2 - simpleHolding ρ m b p.1 p.2) 2
        ((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm1 := (hW.memLp_simpleGains hτ ha ha₂ t).sub (hW.memLp_simpleGains hρ hb hb₂ t)
  have hm2 : MemLp (fun p : ℝ≥0 × Ω ↦ simpleHolding τ n a p.1 p.2 - simpleHolding ρ m b p.1 p.2) 2
      ((timeMeasure t).prod P) :=
    (memLp_simpleHolding τ ha₂ t).sub (memLp_simpleHolding ρ hb₂ t)
  rw [hm1.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    hm2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, Pi.sub_apply,
    hW.integral_sq_simpleGains_sub hτ ha ha₂ hρ hb hb₂ t]

private lemma integral_sq_sub_eq_add_sub_two_mul {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, (f x - g x) ^ 2 ∂μ =
      (∫ x, f x ^ 2 ∂μ) + (∫ x, g x ^ 2 ∂μ) - 2 * ∫ x, f x * g x ∂μ := by
  have hi1 : Integrable (fun x ↦ f x ^ 2) μ := hf.integrable_sq
  have hi2 : Integrable (fun x ↦ g x ^ 2) μ := hg.integrable_sq
  have hi12 : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  have hdiff := integral_sub (hi1.add hi2) (hi12.const_mul 2)
  have hsum := integral_add hi1 hi2
  have hmul := integral_const_mul (μ := μ) 2 (fun x ↦ f x * g x)
  simp only [Pi.add_apply] at hdiff hsum
  have hexp : ∫ x, (f x - g x) ^ 2 ∂μ =
      ∫ x, (f x ^ 2 + g x ^ 2 - 2 * (f x * g x)) ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp; ring)
  linarith

/-- **Cross-grid bilinear covariance identity**: for two elementary predictable integrands on
possibly different monotone partitions `τ` and `ρ`, the `L²(P)` inner product of their Brownian
gains at any horizon `t : ℝ≥0` equals the `L²((timeMeasure t).prod P)` inner product of their
holdings. -/
theorem integral_simpleGains_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ ρ : ℕ → ℝ≥0} {n m : ℕ} {a b : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) (ha₂ : ∀ j < n, MemLp (a j) 2 P)
    (hρ : MonotoneOn ρ (Set.Iic m)) (hb : ∀ k < m, StronglyMeasurable[ℱ (ρ k)] (b k))
    (hb₂ : ∀ k < m, MemLp (b k) 2 P) (t : ℝ≥0) :
    ∫ ω, simpleGains τ n a W t ω * simpleGains ρ m b W t ω ∂P =
      ∫ p, simpleHolding τ n a p.1 p.2 * simpleHolding ρ m b p.1 p.2
        ∂((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hI_a := hW.memLp_simpleGains hτ ha ha₂ t
  have hI_b := hW.memLp_simpleGains hρ hb hb₂ t
  have hH_a := memLp_simpleHolding τ ha₂ t
  have hH_b := memLp_simpleHolding ρ hb₂ t
  have hpol_I := integral_sq_sub_eq_add_sub_two_mul hI_a hI_b
  have hpol_H : ∫ p, (simpleHolding τ n a p.1 p.2 - simpleHolding ρ m b p.1 p.2) ^ 2
      ∂((timeMeasure t).prod P) =
      (∫ p, (simpleHolding τ n a p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)) +
        (∫ p, (simpleHolding ρ m b p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)) -
        2 * ∫ p, simpleHolding τ n a p.1 p.2 * simpleHolding ρ m b p.1 p.2
          ∂((timeMeasure t).prod P) := integral_sq_sub_eq_add_sub_two_mul hH_a hH_b
  have hsq_sub := hW.integral_sq_simpleGains_sub hτ ha ha₂ hρ hb hb₂ t
  have hsq_a := hW.integral_sq_simpleGains hτ ha ha₂ t
  have hsq_b := hW.integral_sq_simpleGains hρ hb hb₂ t
  linarith

end IsometryAndCovariance

/-! ### Finite-`Lᵖ` moments and compensated-square martingale for bounded heights -/

section CompensatedSquare

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private lemma memLp_mul_sub_of_bdd (hW : IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0}
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) (hbdd : ∃ C, ∀ ω, ‖ξ ω‖ ≤ C)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ ξ ω * (W t ω - W s ω)) p P := by
  obtain ⟨C, hC⟩ := hbdd
  have hΔ : MemLp (W t - W s) p P :=
    (hW.hasLaw_sub t s).memLp (memLp_id_gaussianReal' p hp)
  refine MemLp.of_le_mul (c := max C 0) hΔ
    ((hξ.mono (ℱ.le s)).aestronglyMeasurable.mul hΔ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, Pi.sub_apply]
  exact mul_le_mul_of_nonneg_right ((hC ω).trans (le_max_left C 0)) (norm_nonneg _)

/-- When each height `a j` (`j < n`) is uniformly bounded on `Ω`, the elementary Brownian integral
`simpleGains τ n a W t` belongs to `Lᵖ(P)` for every finite exponent `p ≠ ∞`. -/
theorem memLp_simpleGains_of_bdd (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha_bdd : ∀ j < n, ∃ C, ∀ ω, ‖a j ω‖ ≤ C)
    (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (simpleGains τ n a W t) p P := by
  have heq : simpleGains τ n a W t =
      fun ω ↦ ∑ j ∈ range n, a j ω * (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω) :=
    funext fun ω ↦ simpleGains_def τ n a W t ω
  rw [heq]
  refine memLp_finsetSum _ fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  rcases le_total (τ j) t with hjt | htj
  · have hmin : min (τ j) t = τ j := min_eq_left hjt
    rw [hmin]
    exact memLp_mul_sub_of_bdd hW (ha j hj') (ha_bdd j hj') hp
  · have h1 : min (τ (j + 1)) t = t :=
      min_eq_right (htj.trans (hτ hj'.le hj' (Nat.le_succ j)))
    have h0 : min (τ j) t = t := min_eq_right htj
    simp only [h1, h0, sub_self, mul_zero]
    exact MemLp.zero

/-- Fourth-moment specialization of `memLp_simpleGains_of_bdd`: for uniformly bounded predictable
heights, `simpleGains τ n a W t` belongs to `L⁴(P)` at every horizon `t : ℝ≥0`. -/
theorem memLp_four_simpleGains (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha_bdd : ∀ j < n, ∃ C, ∀ ω, ‖a j ω‖ ≤ C) (t : ℝ≥0) :
    MemLp (simpleGains τ n a W t) 4 P :=
  hW.memLp_simpleGains_of_bdd hτ ha ha_bdd t (by norm_num)

end CompensatedSquare

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace PaperLib.Probability.StochasticIntegration

section CompensatedSquare

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- **Compensated-square martingale for elementary Brownian integrals**: when each predictable step
height `a j` (`j < n`) is uniformly bounded on `Ω`, the compensated square process
`(t, ω) ↦ (simpleGains τ n a W t ω) ^ 2 - ∫ s in Ioc 0 t, (simpleHolding τ n a s ω) ^ 2 ∂λ` is a
martingale with respect to `(ℱ, P)`. -/
theorem martingale_sq_simpleGains_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha_bdd : ∀ j < n, ∃ C, ∀ ω, ‖a j ω‖ ≤ C) :
    Martingale (fun t ω ↦ (simpleGains τ n a W t ω) ^ 2 -
      ∫ s in Ioc 0 t, (simpleHolding τ n a s ω) ^ 2
        ∂(Measure.comap ((↑) : ℝ≥0 → ℝ) volume)) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ha₂ : ∀ j < n, MemLp (a j) 2 P := fun j hj ↦ by
    obtain ⟨C, hC⟩ := ha_bdd j hj
    exact MemLp.of_bound ((ha j hj).mono (ℱ.le _)).aestronglyMeasurable C (.of_forall hC)
  convert hW.martingale_sq_simpleGains_sub hτ ha ha₂ using 3 with t ω
  rw [setIntegral_sq_simpleHolding hτ]
  simp only [NNReal.coe_min]

end CompensatedSquare

end PaperLib.Probability.StochasticIntegration

/-! ### Non-vacuity and anticipating right-endpoint obstruction -/

namespace ProbabilityTheory

/-- **Non-vacuity and anticipating obstruction on a concrete nontrivial Brownian space**:
there exist a nontrivial measurable space `(Ω, mΩ)`, a probability measure `P`, a filtration `ℱ`,
and a pathwise-continuous standard Brownian motion `W` adapted to `ℱ` with independent increments
such that:
1. the predictable unit step integrand on `(0, 1]` has elementary Brownian integral with second
   moment `1 > 0` and `L²(P)` norm `1` at `t = 1` (while its expectation is `0`);
2. the anticipating right-endpoint product `ω ↦ W 1 ω * (W 1 ω - W 0 ω)` has expectation `1 ≠ 0`. -/
theorem exists_nontrivial_brownian_simpleGains_and_anticipating :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : @Filtration Ω ℝ≥0 _ mΩ) (W : ℝ≥0 → Ω → ℝ),
      @IsBrownianReal Ω mΩ W P ∧
      @IsFilteredPreBrownianReal Ω mΩ ℱ W P ∧
      (∀ ω, W 0 ω = 0 ∧ Continuous (fun t ↦ W t ω)) ∧
      (∫ ω, simpleGains (fun j : ℕ ↦ (j : ℝ≥0)) 1 (fun _ _ ↦ 1) W 1 ω ∂P = 0) ∧
      (∫ ω, (simpleGains (fun j : ℕ ↦ (j : ℝ≥0)) 1 (fun _ _ ↦ 1) W 1 ω) ^ 2 ∂P = 1) ∧
      eLpNorm (simpleGains (fun j : ℕ ↦ (j : ℝ≥0)) 1 (fun _ _ ↦ 1) W 1) 2 P = 1 ∧
      (∫ ω, W 1 ω * (W 1 ω - W 0 ω) ∂P = 1) := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  have hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural gluedWienerProcess hmeas
  have hB : IsBrownianReal gluedWienerProcess P := isBrownianReal_gluedWienerProcess
  have hFB : IsFilteredPreBrownianReal ℱ gluedWienerProcess P :=
    hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hmeas
  have hτ : MonotoneOn (fun j : ℕ ↦ (j : ℝ≥0)) (Set.Iic 1) :=
    fun _ _ _ _ hij ↦ Nat.cast_le.mpr hij
  have hsq1 : ∫ ω, (gluedWienerProcess 1 ω - gluedWienerProcess 0 ω) ^ 2 ∂P = 1 := by
    simpa only [NNReal.coe_one, NNReal.coe_zero, sub_zero] using
      hB.toIsPreBrownianReal.integral_sq_sub_of_le (zero_le : (0 : ℝ≥0) ≤ 1)
  have hgains_pt (ω : Ω) :
      simpleGains (fun j : ℕ ↦ (j : ℝ≥0)) 1 (fun _ _ ↦ 1) gluedWienerProcess 1 ω =
        gluedWienerProcess 1 ω - gluedWienerProcess 0 ω := by
    rw [simpleGains_def, sum_range_one]
    norm_num
  refine ⟨Ω, inferInstance, inferInstance, P, inferInstance, ℱ, gluedWienerProcess,
    hB, hFB, fun ω ↦ ⟨gluedWienerProcess_zero ω, continuous_gluedWienerProcess ω⟩,
    hFB.integral_simpleGains_eq_zero hτ (fun _ _ ↦ stronglyMeasurable_const)
      (fun _ _ ↦ memLp_const 1) 1,
    ?_, ?_, ?_⟩
  · exact (integral_congr_ae (.of_forall fun ω ↦ congrArg (· ^ 2) (hgains_pt ω))).trans hsq1
  · have hgains :
        simpleGains (fun j : ℕ ↦ (j : ℝ≥0)) 1 (fun _ _ ↦ 1) gluedWienerProcess 1 =
          fun ω ↦ gluedWienerProcess 1 ω - gluedWienerProcess 0 ω :=
      funext hgains_pt
    rw [hgains]
    have hmem : MemLp (fun ω ↦ gluedWienerProcess 1 ω - gluedWienerProcess 0 ω) 2 P :=
      (hB.toIsPreBrownianReal.memLp_eval 1 (by norm_num)).sub
        (hB.toIsPreBrownianReal.memLp_eval 0 (by norm_num))
    rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    have hsq :
        ∫ ω, ‖gluedWienerProcess 1 ω - gluedWienerProcess 0 ω‖ ^ (2 : ℝ≥0∞).toReal ∂P = 1 := by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      exact hsq1
    rw [hsq, Real.one_rpow, ENNReal.ofReal_one]
  · refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans hsq1
    rw [gluedWienerProcess_zero, sub_zero, sq]

end ProbabilityTheory
