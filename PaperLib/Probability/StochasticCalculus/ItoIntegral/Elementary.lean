module

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Integral.Integrable
public import TauCeti.Probability.BrownianMotion.Integral.Stopping
public import TauCeti.Probability.Finance.SimpleStrategy.Basic
public import TauCeti.Probability.Process.TimeMeasure

import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Finance.SimpleStrategy.Congruence
import TauCeti.Probability.Finance.SimpleStrategy.Refinement

/-!
# Elementary Brownian Calculus, `L²` Helpers, and Simple Holding Algebra

This module develops the elementary predictable calculus and `L²` infrastructure underlying the
continuous-time Brownian Itô integral on raw filtrations:
1. Continuous process indistinguishability (`ProbabilityTheory.indist_iff_forall_ae_eq`),
   stopped-path continuity (`ProbabilityTheory.continuous_stoppedProcess`), and `L²` limit
   uniqueness, second-moment equivalence, and polarization
   (`MeasureTheory.ae_eq_of_tendsto_eLpNorm_two`,
   `MeasureTheory.eLpNorm_two_eq_iff_integral_sq_eq`, `MeasureTheory.integral_mul_eq_of_sq`).
2. Stopping-time cutoffs, subtraction, and product `timeMeasure` `L²`-membership for
   `TauCeti.BrownianIntegrable`.
3. Pathwise congruence, subtraction, horizon truncation, and common-grid representation for
   `TauCeti.Finance.simpleHolding` and `TauCeti.Finance.simpleGains`.
4. Clipped-time elementary Brownian `L²` isometry, difference isometry, bilinear covariance,
   integrability, and path continuity for `TauCeti.Probability.IsFilteredPreBrownianReal`.

## Main declarations

* `ProbabilityTheory.indist_iff_forall_ae_eq`, `ProbabilityTheory.continuous_stoppedProcess`,
  `MeasureTheory.ae_eq_of_tendsto_eLpNorm_two`, `MeasureTheory.eLpNorm_two_eq_iff_integral_sq_eq`,
  `MeasureTheory.integral_mul_eq_of_sq`
* `TauCeti.BrownianIntegrable.memLp_timeMeasure`, `TauCeti.BrownianIntegrable.ite_le_const`,
  `TauCeti.BrownianIntegrable.sub`
* `TauCeti.Finance.simpleGains_congr_of_eq_on_Ioc`,
  `TauCeti.Finance.simpleGains_eq_sub_of_simpleHolding_eq_sub`,
  `TauCeti.Finance.simpleHolding_min_horizon`, `TauCeti.Finance.simpleGains_min_horizon`,
  `TauCeti.Finance.exists_simpleHolding_sub`
* `TauCeti.Probability.IsFilteredPreBrownianReal.integrable_simpleGains_eval`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.ae_continuous_simpleGains`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eLpNorm_simpleGains_eq`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eLpNorm_simpleGains_sub_eq`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_mul_simpleGains`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Indistinguishability, stopped-path continuity, and `L²` helpers -/

namespace ProbabilityTheory

/-- Continuous processes on `ℝ≥0` into a `T₂` space are indistinguishable iff fixed-time a.e.
equal. -/
theorem indist_iff_forall_ae_eq {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace E] [T2Space E] {X Y : ℝ≥0 → Ω → E}
    (hX : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (hY : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) :
    (X ≡ᵐ[P] Y) ↔ ∀ t : ℝ≥0, X t =ᵐ[P] Y t := by
  refine ⟨fun h t ↦ h.ae_eq_eval t, fun h ↦ ?_⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  filter_upwards [hX, hY, (ae_ball_iff hDc).2 fun t _ ↦ h t] with ω hcX hcY heq
  exact funext_iff.mp (Continuous.ext_on hDd hcX hcY heq)

/-- Stopping a sample-path-continuous process at any time `τ` preserves sample-path continuity. -/
theorem continuous_stoppedProcess {Ω E : Type*} [TopologicalSpace E]
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hX : Continuous (fun t ↦ X t ω)) (τ : Ω → WithTop ℝ≥0) :
    Continuous (fun t ↦ stoppedProcess X τ t ω) := by
  cases hτ : τ ω with
  | top => exact hX.congr fun t ↦ (stoppedProcess_eq_of_le (hτ ▸ le_top)).symm
  | coe u =>
    refine (hX.comp (continuous_id.min (continuous_const (y := u)))).congr fun t ↦ ?_
    rcases le_total t u with htu | hut
    · simp [min_eq_left htu, stoppedProcess_eq_of_le (hτ ▸ WithTop.coe_le_coe.mpr htu)]
    · rw [Function.comp_apply, id_eq, min_eq_right hut,
        stoppedProcess_eq_of_ge (hτ ▸ WithTop.coe_le_coe.mpr hut), hτ]; rfl

end ProbabilityTheory

namespace MeasureTheory

/-- Uniqueness of `L²` limits: if `f m → g₁` and `f m → g₂` in `L²(P)`, then `g₁ =ᵐ[P] g₂`. -/
theorem ae_eq_of_tendsto_eLpNorm_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {g₁ g₂ : Ω → ℝ} (hf : ∀ m, MemLp (f m) 2 P) (hg₁ : MemLp g₁ 2 P)
    (hg₂ : MemLp g₂ 2 P) (ht₁ : Tendsto (fun m ↦ eLpNorm (f m - g₁) 2 P) atTop (𝓝 0))
    (ht₂ : Tendsto (fun m ↦ eLpNorm (f m - g₂) 2 P) atTop (𝓝 0)) : g₁ =ᵐ[P] g₂ := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have heq : hg₁.toLp g₁ = hg₂.toLp g₂ :=
    tendsto_nhds_unique ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g₁ hg₁).mpr ht₁)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g₂ hg₂).mpr ht₂)
  exact hg₁.coeFn_toLp.symm.trans ((Lp.ext_iff.mp heq).trans hg₂.coeFn_toLp)

/-- Two `L²` real-valued functions have equal `eLpNorm · 2` iff they have equal second moments. -/
theorem eLpNorm_two_eq_iff_integral_sq_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → ℝ} {g : β → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    eLpNorm f 2 μ = eLpNorm g 2 ν ↔ ∫ x, f x ^ 2 ∂μ = ∫ y, g y ^ 2 ∂ν := by
  have hsqf : eLpNorm f 2 μ ^ (2 : ℝ) = ‖∫ x, f x ^ 2 ∂μ‖ₑ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      RCLike.ofReal_real_eq_id, id_eq] using
      hf.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) two_ne_zero ENNReal.ofNat_ne_top
  have hsqg : eLpNorm g 2 ν ^ (2 : ℝ) = ‖∫ y, g y ^ 2 ∂ν‖ₑ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      RCLike.ofReal_real_eq_id, id_eq] using
      hg.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) two_ne_zero ENNReal.ofNat_ne_top
  have hfn : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hgn : 0 ≤ ∫ y, g y ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have he : ‖∫ x, f x ^ 2 ∂μ‖ₑ = ‖∫ y, g y ^ 2 ∂ν‖ₑ := by rw [← hsqf, heq, hsqg]
    rwa [Real.eNorm_eq_ofReal hfn, Real.eNorm_eq_ofReal hgn, ENNReal.ofReal_eq_ofReal_iff hfn hgn]
      at he
  · calc eLpNorm f 2 μ = (eLpNorm f 2 μ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
      _ = (eLpNorm g 2 ν ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by rw [hsqf, heq, hsqg]
      _ = eLpNorm g 2 ν := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]

private lemma integral_sub_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : ∫ z, (u z - v z) ^ 2 ∂μ =
      (∫ z, u z ^ 2 ∂μ) - 2 * (∫ z, u z * v z ∂μ) + ∫ z, v z ^ 2 ∂μ := by
  have huv := hu.integrable_mul hv
  simp_rw [show ∀ z, (u z - v z) ^ 2 = (u z ^ 2 - 2 * (u z * v z)) + v z ^ 2 by intro; ring]
  rw [integral_add (f := fun z ↦ u z ^ 2 - 2 * (u z * v z)) (g := fun z ↦ v z ^ 2)
      (hu.integrable_sq.sub (huv.const_mul 2)) hv.integrable_sq,
    integral_sub (f := fun z ↦ u z ^ 2) (g := fun z ↦ 2 * (u z * v z))
      hu.integrable_sq (huv.const_mul 2), integral_const_mul]

/-- Polarization for `L²` integrals: matching individual and difference second moments yields
equal inner products. -/
theorem integral_mul_eq_of_sq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f₁ f₂ : α → ℝ} {g₁ g₂ : β → ℝ}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) (hg₁ : MemLp g₁ 2 ν) (hg₂ : MemLp g₂ 2 ν)
    (h1 : ∫ x, f₁ x ^ 2 ∂μ = ∫ y, g₁ y ^ 2 ∂ν) (h2 : ∫ x, f₂ x ^ 2 ∂μ = ∫ y, g₂ y ^ 2 ∂ν)
    (hdiff : ∫ x, (f₁ x - f₂ x) ^ 2 ∂μ = ∫ y, (g₁ y - g₂ y) ^ 2 ∂ν) :
    ∫ x, f₁ x * f₂ x ∂μ = ∫ y, g₁ y * g₂ y ∂ν := by
  linarith [integral_sub_sq_eq hf₁ hf₂, integral_sub_sq_eq hg₁ hg₂]

end MeasureTheory

/-! ### Stopping-time cutoffs in `BrownianIntegrable` and simple holding properties -/

namespace TauCeti.BrownianIntegrable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {H K : ℝ≥0 → Ω → ℝ}

/-- A `BrownianIntegrable` process is `L²`-integrable with respect to `(timeMeasure t).prod P`. -/
theorem memLp_timeMeasure (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (Function.uncurry H) 2 ((timeMeasure t).prod P) := by
  simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using hH.memLp t

/-- Cutting a `BrownianIntegrable` process off after a horizon `S : ℝ≥0` preserves it. -/
theorem ite_le_const (hH : BrownianIntegrable ℱ P H) (S : ℝ≥0) :
    BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ S then H t ω else 0) := by
  simpa only [WithTop.coe_le_coe] using hH.ite_le (isStoppingTime_const ℱ S)

/-- Subtraction preserves `BrownianIntegrable`. -/
theorem sub (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) :
    BrownianIntegrable ℱ P (H - K) := by
  rw [show H - K = fun t ω ↦ H t ω + -1 * K t ω by ext t ω; simp [sub_eq_add_neg]]
  exact hH.add (hK.const_mul (-1))

end TauCeti.BrownianIntegrable

namespace TauCeti.Finance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {τ ρ : ℕ → ℝ≥0} {n m : ℕ} {a b : ℕ → Ω → ℝ}

private lemma simpleGains_nnreal_eq_real (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    simpleGains τ n a X t ω =
      simpleGains (fun j ↦ (τ j : ℝ)) n a (fun x ω' ↦ X x.toNNReal ω') (t : ℝ) ω := by
  simp only [simpleGains_def]
  exact sum_congr rfl fun j _ ↦ by simp_rw [← NNReal.coe_min, Real.toNNReal_coe]

private lemma simpleHolding_real_eq_nnreal {u : ℝ} (hu : 0 ≤ u) (ω : Ω) :
    simpleHolding (fun j ↦ (τ j : ℝ)) n a u ω = simpleHolding τ n a u.toNNReal ω := by
  simp only [simpleHolding_def]; refine sum_congr rfl fun j _ ↦ ?_
  have hm : u ∈ Ioc (τ j : ℝ) (τ (j + 1) : ℝ) ↔ u.toNNReal ∈ Ioc (τ j) (τ (j + 1)) := by
    simp only [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal u hu]
  by_cases h : u ∈ Ioc (τ j : ℝ) (τ (j + 1) : ℝ)
  · rw [indicator_of_mem h, indicator_of_mem (hm.mp h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hm.mpr h)]

/-- Simple holdings over monotone grids agreeing on `(0, t]` yield equal `simpleGains` at `t`. -/
theorem simpleGains_congr_of_eq_on_Ioc (hτ : MonotoneOn τ (Set.Iic n))
    (hρ : MonotoneOn ρ (Set.Iic m)) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hab : ∀ u ∈ Set.Ioc 0 t, simpleHolding τ n a u ω = simpleHolding ρ m b u ω) :
    simpleGains τ n a X t ω = simpleGains ρ m b X t ω := by
  rw [simpleGains_nnreal_eq_real, simpleGains_nnreal_eq_real]
  apply simpleGains_congr_on_horizon_of_ae_eq (c := 0)
    (fun _ hi _ hj hij ↦ NNReal.coe_le_coe.mpr (hτ hi hj hij))
    (fun _ hi _ hj hij ↦ NNReal.coe_le_coe.mpr (hρ hi hj hij))
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) ω
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun u hu ↦ ?_)
  dsimp only; rw [simpleHolding_real_eq_nnreal hu.1.le, simpleHolding_real_eq_nnreal hu.1.le]
  exact hab u.toNNReal ⟨Real.toNNReal_pos.mpr hu.1, Real.toNNReal_le_iff_le_coe.mpr hu.2⟩

/-- Pathwise subtraction of `simpleGains` when `simpleHolding`s subtract on `(0, t]`. -/
theorem simpleGains_eq_sub_of_simpleHolding_eq_sub {τ₁ τ₂ : ℕ → ℝ≥0} {n₁ n₂ : ℕ}
    {a₁ a₂ : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (hτ₁ : MonotoneOn τ₁ (Set.Iic n₁)) (hτ₂ : MonotoneOn τ₂ (Set.Iic n₂))
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hhold : ∀ u ∈ Set.Ioc 0 t,
      simpleHolding τ n a u ω = simpleHolding τ₁ n₁ a₁ u ω - simpleHolding τ₂ n₂ a₂ u ω) :
    simpleGains τ n a X t ω = simpleGains τ₁ n₁ a₁ X t ω - simpleGains τ₂ n₂ a₂ X t ω := by
  let nodes := insert (t : ℝ)
    (((range (n + 1)).image fun j ↦ min (τ j : ℝ) (t : ℝ)) ∪
     (((range (n₁ + 1)).image fun j ↦ min (τ₁ j : ℝ) (t : ℝ)) ∪
      ((range (n₂ + 1)).image fun j ↦ min (τ₂ j : ℝ) (t : ℝ))))
  let pol : Polynomial ℝ := Lagrange.interpolate nodes id (fun x ↦ X x.toNNReal ω)
  have hpol (x : ℝ) (hx : x ∈ nodes) : pol.eval x = X x.toNNReal ω :=
    Lagrange.eval_interpolate_at_node _ (fun _ _ _ _ h ↦ h) hx
  have hint_pol : IntegrableOn (fun u ↦ pol.derivative.eval u) (Set.Icc 0 (t : ℝ)) :=
    pol.derivative.differentiable.continuous.integrableOn_Icc
  have hftc : ∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ),
      pol.eval x = pol.eval 0 + ∫ u in (0 : ℝ)..x, pol.derivative.eval u := fun x _ ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ pol.hasDerivAt y)
      (pol.derivative.differentiable.continuous.intervalIntegrable _ _)]; ring
  have hrep (k : ℕ) (σ : ℕ → ℝ≥0) (c : ℕ → Ω → ℝ) (hσ : MonotoneOn σ (Set.Iic k))
      (hmem : ∀ j ≤ k, min (σ j : ℝ) (t : ℝ) ∈ nodes) : simpleGains σ k c X t ω =
        ∫ u in (0 : ℝ)..t, simpleHolding (fun j ↦ (σ j : ℝ)) k c u ω * pol.derivative.eval u := by
    rw [simpleGains_nnreal_eq_real, ← simpleGains_congr_price ω
      (Y := fun x ω' ↦ X x.toNNReal ω') (X := fun x _ ↦ pol.eval x)
      fun j hj ↦ hpol _ (hmem j hj)]
    exact simpleGains_eq_integral (X' := fun u _ ↦ pol.derivative.eval u)
      (fun _ hi _ hj hij ↦ NNReal.coe_le_coe.mpr (hσ hi hj hij))
      (NNReal.coe_nonneg _) ω hint_pol hftc c
  have hint_prod (k : ℕ) (σ : ℕ → ℝ≥0) (c : ℕ → Ω → ℝ) : IntervalIntegrable
      (fun u ↦ simpleHolding (fun j ↦ (σ j : ℝ)) k c u ω *
        pol.derivative.eval u) volume 0 (t : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg, show
      (fun u ↦ simpleHolding (fun j ↦ (σ j : ℝ)) k c u ω * pol.derivative.eval u) = fun u ↦
        ∑ j ∈ range k, c j ω * (Ioc (σ j : ℝ) (σ (j + 1) : ℝ)).indicator pol.derivative.eval u by
      ext u; rw [simpleHolding_def, sum_mul]; refine sum_congr rfl fun j _ ↦ ?_
      by_cases hu : u ∈ Ioc (σ j : ℝ) (σ (j + 1) : ℝ) <;> simp [hu]]
    exact integrable_finsetSum _ fun _ _ ↦ (hint_pol.indicator measurableSet_Ioc).const_mul _
  rw [hrep n τ a hτ fun j hj ↦ mem_insert_of_mem (mem_union_left _
        (mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩)),
      hrep n₁ τ₁ a₁ hτ₁ fun j hj ↦ mem_insert_of_mem (mem_union_right _ (mem_union_left _
        (mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩))),
      hrep n₂ τ₂ a₂ hτ₂ fun j hj ↦ mem_insert_of_mem (mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩))),
      ← intervalIntegral.integral_sub (hint_prod n₁ τ₁ a₁) (hint_prod n₂ τ₂ a₂)]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le t.coe_nonneg]
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun u hu ↦ ?_)
  dsimp only; rw [simpleHolding_real_eq_nnreal hu.1.le, simpleHolding_real_eq_nnreal hu.1.le,
    simpleHolding_real_eq_nnreal hu.1.le,
    hhold u.toNNReal ⟨Real.toNNReal_pos.mpr hu.1, Real.toNNReal_le_iff_le_coe.mpr hu.2⟩, sub_mul]

/-- Truncating grid dates at `S` cuts `simpleHolding` off to `(0, S]`. -/
theorem simpleHolding_min_horizon (S t : ℝ≥0) (ω : Ω) :
    simpleHolding (fun j ↦ min (τ j) S) n a t ω =
      if t ∈ Set.Ioc 0 S then simpleHolding τ n a t ω else 0 := by
  simp only [simpleHolding_def]; split_ifs with htS
  · refine sum_congr rfl fun j _ ↦ ?_
    have hm : t ∈ Ioc (min (τ j) S) (min (τ (j + 1)) S) ↔ t ∈ Ioc (τ j) (τ (j + 1)) := by
      simp only [Set.mem_Ioc, min_lt_iff, le_min_iff]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1.resolve_right htS.2.not_gt, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2, htS.2⟩⟩
    by_cases h : t ∈ Ioc (τ j) (τ (j + 1))
    · rw [indicator_of_mem (hm.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (mt hm.mp h), indicator_of_notMem h]
  · refine sum_eq_zero fun j _ ↦ indicator_of_notMem (fun h ↦ htS ?_) _
    exact ⟨(zero_le : 0 ≤ min (τ j) S).trans_lt h.1, h.2.trans (min_le_right _ _)⟩

/-- Truncating grid dates at `S` stops `simpleGains` at `min t S`. -/
theorem simpleGains_min_horizon (S t : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    simpleGains (fun j ↦ min (τ j) S) n a X t ω = simpleGains τ n a X (min t S) ω := by
  simp only [simpleGains_def]; exact sum_congr rfl fun j _ ↦ by
    rw [min_assoc, min_comm S t, ← min_assoc, min_assoc (τ j) S t, min_comm S t]

/-- Difference of two simple holdings represented on one common strictly increasing grid. -/
theorem exists_simpleHolding_sub {τ₁ τ₂ : ℕ → ℝ≥0} {n₁ n₂ : ℕ} {a₁ a₂ : ℕ → Ω → ℝ}
    (ha₁ : ∀ j < n₁, StronglyMeasurable[ℱ (τ₁ j)] (a₁ j))
    (ha₂ : ∀ j < n₂, StronglyMeasurable[ℱ (τ₂ j)] (a₂ j))
    (hL₁ : ∀ j < n₁, MemLp (a₁ j) 2 P) (hL₂ : ∀ j < n₂, MemLp (a₂ j) 2 P) :
    ∃ (n : ℕ) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ),
      τ 0 = 0 ∧ StrictMonoOn τ (Set.Iic n) ∧
      (∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) ∧ (∀ j < n, MemLp (a j) 2 P) ∧
      ∀ t ω, simpleHolding τ n a t ω =
        simpleHolding τ₁ n₁ a₁ t ω - simpleHolding τ₂ n₂ a₂ t ω := by
  classical
  let κ := Fin n₁ ⊕ Fin n₂
  let l : κ → ℝ≥0 := Sum.elim (fun i ↦ τ₁ i.1) (fun j ↦ τ₂ j.1)
  let u : κ → ℝ≥0 := Sum.elim (fun i ↦ τ₁ (i.1 + 1)) (fun j ↦ τ₂ (j.1 + 1))
  let c : κ → Ω → ℝ := Sum.elim (fun i ↦ a₁ i.1) (fun j ω ↦ -a₂ j.1 ω)
  have hc_m : ∀ k ∈ (Finset.univ : Finset κ), StronglyMeasurable[ℱ (l k)] (c k) := by
    rintro (i | j) -; exacts [ha₁ i.1 i.2, (ha₂ j.1 j.2).neg]
  have hc_lp : ∀ k : κ, MemLp (c k) 2 P := by
    rintro (i | j); exacts [hL₁ i.1 i.2, (hL₂ j.1 j.2).neg]
  obtain ⟨n, τ, a, hτ0, hτ, ha, -, hhold, -⟩ :=
    exists_simpleHolding_simpleGains_eq_sum ℱ (Finset.univ : Finset κ) l u c hc_m
  refine ⟨n, τ, a, hτ0.trans bot_eq_zero, hτ, ha, fun j hj ↦ ?_, fun t ω ↦ ?_⟩
  · have hm : τ (j + 1) ∈ Ioc (τ j) (τ (j + 1)) :=
      ⟨hτ hj.le (Nat.succ_le_of_lt hj) (Nat.lt_succ_self j), le_rfl⟩
    rw [show a j = fun ω ↦ ∑ k : κ, (Ioc (l k) (u k)).indicator (fun _ ↦ c k ω) (τ (j + 1)) by
      ext ω; exact (simpleHolding_of_mem_Ioc hτ.monotoneOn hj hm ω).symm.trans (hhold _ ω)]
    refine memLp_finsetSum _ fun k _ ↦ ?_
    by_cases hk : τ (j + 1) ∈ Ioc (l k) (u k)
    · rw [show (fun ω ↦ (Ioc (l k) (u k)).indicator (fun _ ↦ c k ω) (τ (j + 1))) = c k by
        ext ω; exact indicator_of_mem hk _]; exact hc_lp k
    · rw [show (fun ω ↦ (Ioc (l k) (u k)).indicator (fun _ ↦ c k ω) (τ (j + 1))) = 0 by
        ext ω; exact indicator_of_notMem hk _]; exact MemLp.zero
  · rw [hhold, Fintype.sum_sum_type]; simp only [l, u, c, Sum.elim_inl, Sum.elim_inr]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (Ioc (τ₁ i) (τ₁ (i + 1))).indicator (fun _ ↦ a₁ i ω) t),
      Fin.sum_univ_eq_sum_range (fun j ↦ (Ioc (τ₂ j) (τ₂ (j + 1))).indicator (fun _ ↦ -a₂ j ω) t),
      show ∑ j ∈ range n₂, (Ioc (τ₂ j) (τ₂ (j + 1))).indicator (fun _ ↦ -a₂ j ω) t =
        -∑ j ∈ range n₂, (Ioc (τ₂ j) (τ₂ (j + 1))).indicator (fun _ ↦ a₂ j ω) t by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun j _ ↦ ?_
        by_cases ht : t ∈ Ioc (τ₂ j) (τ₂ (j + 1)) <;> simp [ht],
      ← sub_eq_add_neg, ← simpleHolding_def, ← simpleHolding_def]

end TauCeti.Finance

/-! ### Clipped-time elementary Brownian integral calculus -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section Elementary

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {τ τ₁ τ₂ : ℕ → ℝ≥0} {n n₁ n₂ : ℕ} {a a₁ a₂ : ℕ → Ω → ℝ}

/-- `simpleGains τ n a W t` is `P`-integrable under square-integrable left-measurable heights. -/
theorem integrable_simpleGains_eval (hW : IsFilteredPreBrownianReal ℱ W P)
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) : Integrable (simpleGains τ n a W t) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (hW.memLp_simpleGains hτ ha ha₂ t).integrable one_le_two

/-- Almost-sure path continuity of `W` transfers to `simpleGains τ n a W`. -/
theorem ae_continuous_simpleGains (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ simpleGains τ n a W t ω) := by
  filter_upwards [hc] with ω hω; simp_rw [simpleGains_def]; fun_prop

/-- **Clipped-time elementary Itô isometry (`eLpNorm` form).** -/
theorem eLpNorm_simpleGains_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    eLpNorm (simpleGains τ n a W t) 2 P =
      eLpNorm (Function.uncurry (simpleHolding τ n a)) 2 ((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (eLpNorm_two_eq_iff_integral_sq_eq (hW.memLp_simpleGains hτ ha ha₂ t)
    ((brownianIntegrable_simpleHolding ha ha₂).memLp_timeMeasure t)).mpr
    (hW.integral_sq_simpleGains hτ ha ha₂ t)

/-- **Common-grid `eLpNorm` difference isometry** for two elementary Brownian integrals. -/
theorem eLpNorm_simpleGains_sub_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hτ₁ : MonotoneOn τ₁ (Set.Iic n₁)) (hτ₂ : MonotoneOn τ₂ (Set.Iic n₂))
    (ha₁ : ∀ j < n₁, StronglyMeasurable[ℱ (τ₁ j)] (a₁ j))
    (ha₂ : ∀ j < n₂, StronglyMeasurable[ℱ (τ₂ j)] (a₂ j))
    (hL₁ : ∀ j < n₁, MemLp (a₁ j) 2 P) (hL₂ : ∀ j < n₂, MemLp (a₂ j) 2 P) (t : ℝ≥0) :
    eLpNorm (simpleGains τ₁ n₁ a₁ W t - simpleGains τ₂ n₂ a₂ W t) 2 P =
      eLpNorm (fun p ↦ simpleHolding τ₁ n₁ a₁ p.1 p.2 - simpleHolding τ₂ n₂ a₂ p.1 p.2) 2
        ((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (eLpNorm_two_eq_iff_integral_sq_eq
    ((hW.memLp_simpleGains hτ₁ ha₁ hL₁ t).sub (hW.memLp_simpleGains hτ₂ ha₂ hL₂ t))
    (((brownianIntegrable_simpleHolding ha₁ hL₁).memLp_timeMeasure t).sub
      ((brownianIntegrable_simpleHolding ha₂ hL₂).memLp_timeMeasure t))).mpr
    (hW.integral_sq_simpleGains_sub hτ₁ ha₁ hL₁ hτ₂ ha₂ hL₂ t)

/-- **Elementary bilinear covariance identity** for two elementary Brownian integrals. -/
theorem integral_mul_simpleGains (hW : IsFilteredPreBrownianReal ℱ W P)
    (hτ₁ : MonotoneOn τ₁ (Set.Iic n₁)) (hτ₂ : MonotoneOn τ₂ (Set.Iic n₂))
    (ha₁ : ∀ j < n₁, StronglyMeasurable[ℱ (τ₁ j)] (a₁ j))
    (ha₂ : ∀ j < n₂, StronglyMeasurable[ℱ (τ₂ j)] (a₂ j))
    (hL₁ : ∀ j < n₁, MemLp (a₁ j) 2 P) (hL₂ : ∀ j < n₂, MemLp (a₂ j) 2 P) (t : ℝ≥0) :
    ∫ ω, simpleGains τ₁ n₁ a₁ W t ω * simpleGains τ₂ n₂ a₂ W t ω ∂P =
      ∫ p, simpleHolding τ₁ n₁ a₁ p.1 p.2 * simpleHolding τ₂ n₂ a₂ p.1 p.2
        ∂((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact integral_mul_eq_of_sq
    (hW.memLp_simpleGains hτ₁ ha₁ hL₁ t) (hW.memLp_simpleGains hτ₂ ha₂ hL₂ t)
    ((brownianIntegrable_simpleHolding ha₁ hL₁).memLp_timeMeasure t)
    ((brownianIntegrable_simpleHolding ha₂ hL₂).memLp_timeMeasure t)
    (hW.integral_sq_simpleGains hτ₁ ha₁ hL₁ t) (hW.integral_sq_simpleGains hτ₂ ha₂ hL₂ t)
    (hW.integral_sq_simpleGains_sub hτ₁ ha₁ hL₁ hτ₂ ha₂ hL₂ t)

end Elementary

end TauCeti.Probability.IsFilteredPreBrownianReal

end
end
