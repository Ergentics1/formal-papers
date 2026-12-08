/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.HeatOp
public import PaperLib.MeasureTheory.Covering.ClosedBallAverage

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Zorn

/-!
# $\alpha$-Hölder Grand Maximal Operator, Nets, and Lebesgue-Point Domination

This module defines normalized $\alpha$-Hölder bump functions (`IsHolderBump`) and the uncentered
$\alpha$-Hölder grand maximal operator `PaperLib.MeasureTheory.grandMaximalOp` on a pseudometric
measure space, proves that its strict superlevel sets are open (hence it is Borel measurable),
constructs countable maximal separated nets in separable spaces, proves the dyadic polynomial-tail
bound against the Hardy–Littlewood maximal function, and establishes almost-everywhere
Lebesgue-point domination $\|g(x)\|_e \le C\,\mathcal{M}_\alpha g(x)$ for $g \in L^1(\mu)$.

## Main declarations

- `isDoublingMetricMeasure_of_isPolyDoubling`: bridges `IsPolyDoublingMeasure` + positive finite
  balls to `IsDoublingMetricMeasure`, yielding `SeparableSpace` and `SecondCountableTopology`.
- `IsHolderBump`, `isHolderBump_def`, `isHolderBump_iff`, `IsHolderBump.continuous`: normalized
  $\alpha$-Hölder test functions supported in an open ball $B(z, r)$.
- `PaperLib.MeasureTheory.grandMaximalOp`, `PaperLib.MeasureTheory.grandMaximalOp_def`,
  `le_grandMaximalOp`, `isOpen_lt_grandMaximalOp`,
  `PaperLib.MeasureTheory.measurable_grandMaximalOp`, `grandMaximalOp_congr_ae`,
  `PaperLib.MeasureTheory.grandMaximalOp_zero`, `grandMaximalOp_const_smul`: the uncentered
  $\alpha$-Hölder grand maximal operator.
- `tsum_rpow_le`: subadditivity $(\sum'_i a_i)^\theta \le \sum'_i a_i^\theta$ on
  $\mathbb{R}_{\ge 0}^\infty$ for $0 < \theta \le 1$.
- `exists_maximal_separated_net`: countable maximal $\delta$-separated nets in separable spaces.
- `lintegral_inv_poly_mul_le_maximalFunction`: dyadic annulus polynomial-tail bound against
  `TauCeti.maximalFunction`.
- `ae_enorm_le_grandMaximalOp`: almost-everywhere domination
  $\|g(x)\|_e \le C\,\mathcal{M}_\alpha g(x)$ for $g \in L^1(\mu)$ via radial tent functions
  and Lebesgue differentiation.
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory Metric Set Filter Topology TopologicalSpace PaperLib.MeasureTheory

namespace MeasureTheory

section GrandMaximalDef

variable {Y : Type*} [PseudoMetricSpace Y]

/-- Polynomial doubling together with positive finite balls yields a globally closed-ball doubling
metric measure space (`IsDoublingMetricMeasure`). -/
theorem isDoublingMetricMeasure_of_isPolyDoubling [MeasurableSpace Y] {μ : Measure Y} {d C_d : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) :
    IsDoublingMetricMeasure μ := by
  have hγ : 1 ≤ max 1 (C_d * (3 : ℝ) ^ d) := le_max_left _ _
  have hW : IsDoublingMetricMeasureWith (max 1 (C_d * (3 : ℝ) ^ d)) μ := by
    refine ⟨hγ, fun x {r} hr ↦ ⟨?_, ?_, ?_⟩⟩
    · exact (hBall x (2 * r) (by positivity)).1.trans_le (measure_mono ball_subset_closedBall)
    · calc μ (closedBall x (2 * r))
        _ ≤ μ (ball x (3 * r)) := measure_mono (closedBall_subset_ball (by linarith))
        _ ≤ ENNReal.ofReal (C_d * (3 : ℝ) ^ d) * μ (ball x r) :=
          hD.measure_ball_mul_le x hr (by norm_num)
        _ ≤ ENNReal.ofReal (max 1 (C_d * (3 : ℝ) ^ d)) * μ (closedBall x r) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
            (measure_mono ball_subset_closedBall)
    · exact (measure_mono (closedBall_subset_ball (by linarith : r < 2 * r))).trans_lt
        (hBall x (2 * r) (by positivity)).2
  exact hW.isDoublingMetricMeasure

/-- A normalized `α`-Hölder test function supported in `ball z r` with respect to `μ`:
supported in `ball z r`, bounded by `(μ (ball z r)).toReal⁻¹`, and `α`-Hölder with
constant `(μ (ball z r)).toReal⁻¹ * r⁻¹ ^ α`. -/
def IsHolderBump [MeasurableSpace Y] (μ : Measure Y) (α : ℝ) (z : Y) (r : ℝ)
    (φ : Y → ℝ) : Prop :=
  (∀ y, y ∉ ball z r → φ y = 0) ∧
  (∀ y, |φ y| ≤ (μ (ball z r)).toReal⁻¹) ∧
  (∀ u v, |φ u - φ v| ≤ (μ (ball z r)).toReal⁻¹ * (dist u v / r) ^ α)

/-- Definitional unfolding of `IsHolderBump`. -/
lemma isHolderBump_def [MeasurableSpace Y] (μ : Measure Y) (α : ℝ) (z : Y) (r : ℝ) (φ : Y → ℝ) :
    IsHolderBump μ α z r φ =
      ((∀ y, y ∉ ball z r → φ y = 0) ∧
      (∀ y, |φ y| ≤ (μ (ball z r)).toReal⁻¹) ∧
      (∀ u v, |φ u - φ v| ≤ (μ (ball z r)).toReal⁻¹ * (dist u v / r) ^ α)) :=
  rfl

/-- Equivalence characterization of `IsHolderBump`. -/
lemma isHolderBump_iff [MeasurableSpace Y] (μ : Measure Y) (α : ℝ) (z : Y) (r : ℝ) (φ : Y → ℝ) :
    IsHolderBump μ α z r φ ↔
      (∀ y, y ∉ ball z r → φ y = 0) ∧
      (∀ y, |φ y| ≤ (μ (ball z r)).toReal⁻¹) ∧
      (∀ u v, |φ u - φ v| ≤ (μ (ball z r)).toReal⁻¹ * (dist u v / r) ^ α) :=
  Iff.rfl

/-- Every normalized `α`-Hölder bump with `0 < α` and `0 < r` is continuous. -/
lemma IsHolderBump.continuous [MeasurableSpace Y] {μ : Measure Y} {α : ℝ} {z : Y} {r : ℝ}
    {φ : Y → ℝ} (hφ : IsHolderBump μ α z r φ) (hα : 0 < α) (hr : 0 < r) :
    Continuous φ := by
  rw [Metric.continuous_iff]
  intro x ε hε
  set C : ℝ := (μ (ball z r)).toReal⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr ENNReal.toReal_nonneg
  by_cases hC0 : C = 0
  · refine ⟨1, one_pos, fun y _ ↦ ?_⟩
    rw [Real.dist_eq]
    have h : |φ y - φ x| ≤ C * (dist y x / r) ^ α := hφ.2.2 y x
    rw [hC0, zero_mul] at h
    linarith
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    set δ : ℝ := r * (ε / (2 * C)) ^ α⁻¹
    have hδ : 0 < δ := mul_pos hr (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    calc |φ y - φ x|
      _ ≤ C * (dist y x / r) ^ α := hφ.2.2 y x
      _ ≤ C * (δ / r) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hy.le hr.le) hα.le) hC
      _ = ε / 2 := by
        have h1 : δ / r = (ε / (2 * C)) ^ α⁻¹ := by
          dsimp only [δ]; field_simp [hr.ne']
        rw [h1, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one]
        field_simp [hCpos.ne']
      _ < ε := half_lt_self hε

end GrandMaximalDef

end MeasureTheory

namespace PaperLib.MeasureTheory

section GrandMaximalOp

variable {Y : Type*} [PseudoMetricSpace Y]

/-- The uncentered `α`-Hölder grand maximal function of `g : Y → ℂ` with respect to `μ`:
supremum of `‖∫ φ * g ∂μ‖ₑ` over all balls `ball z r` containing `x` and all normalized
`α`-Hölder bumps `φ` on `ball z r`. -/
noncomputable def grandMaximalOp [MeasurableSpace Y] (μ : Measure Y) (α : ℝ)
    (g : Y → ℂ) (x : Y) : ℝ≥0∞ :=
  ⨆ (z : Y) (r : Ioi (0 : ℝ)) (_ : x ∈ ball z r.1)
    (φ : {φ : Y → ℝ // IsHolderBump μ α z r.1 φ}),
      ‖∫ y, (φ.1 y : ℂ) * g y ∂μ‖ₑ

/-- Definitional unfolding of `PaperLib.MeasureTheory.grandMaximalOp`. -/
lemma grandMaximalOp_def [MeasurableSpace Y] (μ : Measure Y) (α : ℝ) (g : Y → ℂ) (x : Y) :
    grandMaximalOp μ α g x =
      ⨆ (z : Y) (r : Ioi (0 : ℝ)) (_ : x ∈ ball z r.1)
        (φ : {φ : Y → ℝ // IsHolderBump μ α z r.1 φ}),
          ‖∫ y, (φ.1 y : ℂ) * g y ∂μ‖ₑ :=
  rfl

/-- `PaperLib.MeasureTheory.grandMaximalOp` of the zero function vanishes identically. -/
@[simp]
lemma grandMaximalOp_zero [MeasurableSpace Y] (μ : Measure Y) (α : ℝ) (x : Y) :
    grandMaximalOp μ α (0 : Y → ℂ) x = 0 := by
  simp [grandMaximalOp_def]

end GrandMaximalOp

end PaperLib.MeasureTheory

namespace MeasureTheory

section GrandMaximalProps

variable {Y : Type*} [PseudoMetricSpace Y]

/-- Pointwise bound for a single normalized `α`-Hölder bump against `grandMaximalOp`. -/
lemma le_grandMaximalOp [MeasurableSpace Y] (μ : Measure Y) (α : ℝ) (g : Y → ℂ)
    {z x : Y} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball z r) {φ : Y → ℝ}
    (hφ : IsHolderBump μ α z r φ) :
    ‖∫ y, (φ y : ℂ) * g y ∂μ‖ₑ ≤ grandMaximalOp μ α g x :=
  le_iSup_of_le z <| le_iSup_of_le ⟨r, hr⟩ <| le_iSup_of_le hx <|
    le_iSup_of_le ⟨φ, hφ⟩ le_rfl

/-- Every strict superlevel set `{x | s < grandMaximalOp μ α g x}` is open. -/
theorem isOpen_lt_grandMaximalOp [MeasurableSpace Y] (μ : Measure Y) (α : ℝ)
    (g : Y → ℂ) (s : ℝ≥0∞) :
    IsOpen {x : Y | s < grandMaximalOp μ α g x} := by
  have heq : {x : Y | s < grandMaximalOp μ α g x} =
      ⋃ (z : Y) (r : Ioi (0 : ℝ))
        (φ : {φ : Y → ℝ // IsHolderBump μ α z r.1 φ})
        (_ : s < ‖∫ y, (φ.1 y : ℂ) * g y ∂μ‖ₑ), ball z r.1 := by
    ext x
    simp only [mem_ofPred_eq, grandMaximalOp_def, lt_iSup_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨z, r, hx, φ, hs⟩; exact ⟨z, r, φ, hs, hx⟩
    · rintro ⟨z, r, φ, hs, hx⟩; exact ⟨z, r, hx, φ, hs⟩
  rw [heq]
  exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    isOpen_iUnion fun _ ↦ isOpen_ball

/-- Almost-everywhere equal functions have identical grand maximal functions everywhere. -/
lemma grandMaximalOp_congr_ae [MeasurableSpace Y] {μ : Measure Y} (α : ℝ)
    {g₁ g₂ : Y → ℂ} (h : g₁ =ᵐ[μ] g₂) :
    grandMaximalOp μ α g₁ = grandMaximalOp μ α g₂ := by
  ext x
  simp only [grandMaximalOp_def]
  refine iSup_congr fun z ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ iSup_congr fun φ ↦ ?_
  congr 1
  exact integral_congr_ae (h.mono fun y hy ↦ by simp [hy])

/-- Scaling invariance of `grandMaximalOp`. -/
lemma grandMaximalOp_const_smul [MeasurableSpace Y] (μ : Measure Y) (α : ℝ) (c : ℂ)
    (g : Y → ℂ) (x : Y) :
    grandMaximalOp μ α (fun y ↦ c * g y) x = ‖c‖ₑ * grandMaximalOp μ α g x := by
  simp only [grandMaximalOp_def]
  have hmul : ∀ (z : Y) (r : Ioi (0 : ℝ)) (φ : {φ : Y → ℝ // IsHolderBump μ α z r.1 φ}),
      ‖∫ y, (φ.1 y : ℂ) * (c * g y) ∂μ‖ₑ = ‖c‖ₑ * ‖∫ y, (φ.1 y : ℂ) * g y ∂μ‖ₑ := by
    intro z r φ
    have h1 : (fun y ↦ (φ.1 y : ℂ) * (c * g y)) = fun y ↦ c * ((φ.1 y : ℂ) * g y) := by
      ext y; ring
    rw [h1, integral_const_mul, eNorm_mul]
  simp_rw [hmul, ← ENNReal.mul_iSup]

end GrandMaximalProps

end MeasureTheory

namespace PaperLib.MeasureTheory

/-- The grand maximal function `PaperLib.MeasureTheory.grandMaximalOp μ α g` is Borel
measurable. -/
theorem measurable_grandMaximalOp {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) (α : ℝ) (g : Y → ℂ) :
    Measurable (grandMaximalOp μ α g) :=
  measurable_of_Ioi fun s ↦ (isOpen_lt_grandMaximalOp μ α g s).measurableSet

end PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### Auxiliary Summation, Net, and Dyadic Tail Lemmas -/

section Helpers

variable {Y : Type*} [PseudoMetricSpace Y]

/-- Subadditivity of `x ↦ x ^ θ` on `ℝ≥0∞` for `0 < θ ≤ 1` over arbitrary sums (`tsum`). -/
lemma tsum_rpow_le {ι : Type*} (a : ι → ℝ≥0∞) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (∑' i, a i) ^ θ ≤ ∑' i, (a i) ^ θ := by
  have hfin : ∀ s : Finset ι, (∑ i ∈ s, a i) ^ θ ≤ ∑ i ∈ s, (a i) ^ θ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hθ]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hθ.le hθ1).trans (add_le_add_right ih _)
  rw [tsum_eq_iSup_sum]
  refine le_of_forall_lt fun t ht ↦ ?_
  have ht' : t ^ θ⁻¹ < ⨆ s : Finset ι, ∑ i ∈ s, a i := by
    have h := ENNReal.rpow_lt_rpow ht (inv_pos.mpr hθ)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ.ne', ENNReal.rpow_one] at h
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp ht'
  have h1 : t < (∑ i ∈ s, a i) ^ θ := by
    have h := ENNReal.rpow_lt_rpow hs hθ
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hθ.ne', ENNReal.rpow_one] at h
  exact h1.trans_le ((hfin s).trans (sum_le_tsum s))

/-- Every separable pseudometric space admits a countable maximal `δ`-separated net `S` for
every `δ > 0`: distinct points of `S` are at distance `≥ δ` and every point of `Y` lies at
distance `< δ` from some point of `S`. -/
theorem exists_maximal_separated_net [SeparableSpace Y] {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Set Y, S.Countable ∧
      (S.Pairwise fun u v ↦ δ ≤ dist u v) ∧
      (∀ y : Y, ∃ u ∈ S, dist y u < δ) := by
  set F : Set (Set Y) := {A : Set Y | A.Pairwise fun u v ↦ δ ≤ dist u v}
  have hchain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ ub ∈ F, ∀ A ∈ c, A ⊆ ub := by
    intro c hcF hc
    refine ⟨⋃₀ c, ?_, fun A hA ↦ subset_sUnion_of_mem hA⟩
    intro u hu v hv huv
    obtain ⟨A₁, hA₁c, hu₁⟩ := mem_sUnion.mp hu
    obtain ⟨A₂, hA₂c, hv₂⟩ := mem_sUnion.mp hv
    rcases hc.total hA₁c hA₂c with h12 | h21
    · exact hcF hA₂c (h12 hu₁) hv₂ huv
    · exact hcF hA₁c hu₁ (h21 hv₂) huv
  obtain ⟨S, hSF, hSmax⟩ := zorn_subset F hchain
  have hcov : ∀ y : Y, ∃ u ∈ S, dist y u < δ := by
    intro y
    by_contra hno
    push Not at hno
    have hS' : insert y S ∈ F := by
      intro u hu v hv huv
      rcases mem_insert_iff.mp hu with rfl | huS <;> rcases mem_insert_iff.mp hv with rfl | hvS
      · exact (huv rfl).elim
      · exact hno v hvS
      · rw [dist_comm]; exact hno u huS
      · exact hSF huS hvS huv
    have hyS : y ∈ S := hSmax hS' (subset_insert y S) (mem_insert y S)
    have hle := hno y hyS
    rw [dist_self] at hle
    linarith
  have hcount : S.Countable := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Y
    have hpick : ∀ u : S, ∃ d : D, d.1 ∈ ball u.1 (δ / 2) := fun u ↦ by
      have hne : (ball u.1 (δ / 2) ∩ D).Nonempty :=
        hDd.inter_open_nonempty (ball u.1 (δ / 2)) isOpen_ball ⟨u.1, mem_ball_self (by positivity)⟩
      obtain ⟨d, hdB, hdD⟩ := hne
      exact ⟨⟨d, hdD⟩, hdB⟩
    choose f hf using hpick
    have hinj : Function.Injective f := by
      intro u v huv
      by_contra hne
      have hsep : δ ≤ dist u.1 v.1 := hSF u.2 v.2 (Subtype.coe_ne_coe.mpr hne)
      have h1 : dist (f u).1 u.1 < δ / 2 := mem_ball.mp (hf u)
      have h2 : dist (f u).1 v.1 < δ / 2 := by rw [huv]; exact mem_ball.mp (hf v)
      have htri : dist u.1 v.1 ≤ dist u.1 (f u).1 + dist (f u).1 v.1 := dist_triangle _ _ _
      rw [dist_comm u.1 (f u).1] at htri
      linarith
    have : Countable D := hDc.to_subtype
    exact Set.countable_coe_iff.mp (hinj.countable)
  exact ⟨S, hcount, hSF, hcov⟩

/-- Dyadic annulus tail bound: for `β > d`, integrating `(1 + dist x₀ y / r)^{-β} * h y` against a
polynomial doubling measure with positive finite balls is controlled by
`C * μ (ball x₀ r) * TauCeti.maximalFunction μ h x₀`. -/
theorem lintegral_inv_poly_mul_le_maximalFunction [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} {d C_d β : ℝ} (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) (hβ : d < β) :
    ∃ C > 0, ∀ (h : Y → ℝ≥0∞) (x₀ : Y) {r : ℝ}, 0 < r →
      ∫⁻ y, ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-β)) * h y ∂μ ≤
        ENNReal.ofReal C * μ (ball x₀ r) * TauCeti.maximalFunction μ h x₀ := by
  have hd_pos : 0 < d := hD.dim_pos
  have hβ_pos : 0 < β := hd_pos.trans hβ
  have hq_lt : (2 : ℝ) ^ (d - β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq_nonneg : 0 ≤ (2 : ℝ) ^ (d - β) := Real.rpow_nonneg two_pos.le _
  set S_geom : ℝ := (1 - (2 : ℝ) ^ (d - β))⁻¹
  have hS_pos : 0 < S_geom := inv_pos.mpr (sub_pos.mpr hq_lt)
  set C : ℝ := 1 + C_d * (2 : ℝ) ^ d * S_geom
  have hC_pos : 0 < C := by
    have := hD.const_pos
    have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d
    positivity
  refine ⟨C, hC_pos, fun h x₀ {r} hr ↦ ?_⟩
  set M_hl : ℝ≥0∞ := TauCeti.maximalFunction μ h x₀
  have havg : ∀ {R : ℝ}, 0 < R → ∫⁻ y in ball x₀ R, h y ∂μ ≤ μ (ball x₀ R) * M_hl := fun {R} hR ↦ by
    have hle : ⨍⁻ y in ball x₀ R, h y ∂μ ≤ M_hl :=
      TauCeti.setLAverage_le_maximalFunction μ h x₀ hR
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul] at hle
    calc ∫⁻ y in ball x₀ R, h y ∂μ
      _ = μ (ball x₀ R) * ((μ (ball x₀ R))⁻¹ * ∫⁻ y in ball x₀ R, h y ∂μ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (hBall x₀ R hR).1.ne' (hBall x₀ R hR).2.ne, one_mul]
      _ ≤ μ (ball x₀ R) * M_hl := mul_le_mul_right hle _
  set A : ℕ → Set Y := fun k ↦ ball x₀ ((2 : ℝ) ^ (k + 1) * r) \ ball x₀ ((2 : ℝ) ^ k * r)
  have hcov : (univ : Set Y) ⊆ ball x₀ r ∪ ⋃ k : ℕ, A k := by
    intro y _
    by_cases hy : y ∈ ball x₀ r
    · exact Or.inl hy
    · right
      rw [mem_ball, not_lt] at hy
      have hex : ∃ n : ℕ, dist y x₀ < (2 : ℝ) ^ (n + 1) * r := by
        obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀ / r)
        refine ⟨n, ?_⟩
        have h2 : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
          have h := Nat.lt_two_pow_self (n := n + 1)
          have h' : (n : ℝ) < ((2 ^ (n + 1) : ℕ) : ℝ) := by
            exact_mod_cast (Nat.lt_succ_self n).trans h
          simpa using h'
        exact (div_lt_iff₀ hr).mp (hn.trans h2)
      classical
      set k : ℕ := Nat.find hex
      have hk_lt : dist y x₀ < (2 : ℝ) ^ (k + 1) * r := Nat.find_spec hex
      have hk_ge : (2 : ℝ) ^ k * r ≤ dist y x₀ := by
        cases hk : k with
        | zero => simpa using hy
        | succ m =>
          have hmin := Nat.find_min hex (show m < Nat.find hex by dsimp only [k] at hk; omega)
          exact not_lt.mp hmin
      exact mem_iUnion.mpr ⟨k, mem_ball.mpr hk_lt, fun h ↦ not_lt.mpr hk_ge (mem_ball.mp h)⟩
  have hB0 : ∫⁻ y in ball x₀ r, ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-β)) * h y ∂μ ≤
      μ (ball x₀ r) * M_hl := by
    calc ∫⁻ y in ball x₀ r, ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-β)) * h y ∂μ
      _ ≤ ∫⁻ y in ball x₀ r, 1 * h y ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_
        have h1 : (1 + dist x₀ y / r) ^ (-β) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [div_nonneg (dist_nonneg (x := x₀) (y := y)) hr.le])
            (neg_nonpos.mpr hβ_pos.le)
        exact mul_le_mul_left (ENNReal.ofReal_le_one.mpr h1) _
      _ = ∫⁻ y in ball x₀ r, h y ∂μ := by simp
      _ ≤ μ (ball x₀ r) * M_hl := havg hr
  have hAk : ∀ k : ℕ,
      ∫⁻ y in A k, ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-β)) * h y ∂μ ≤
        ENNReal.ofReal (C_d * (2 : ℝ) ^ d * ((2 : ℝ) ^ (d - β)) ^ k) *
          (μ (ball x₀ r) * M_hl) := fun k ↦ by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
    have hpow1_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
    have hbound_y : ∀ y ∈ A k,
        (1 + dist x₀ y / r) ^ (-β) ≤ ((2 : ℝ) ^ k) ^ (-β) := fun y hy ↦ by
      have hy2 : (2 : ℝ) ^ k * r ≤ dist x₀ y := by
        have := hy.2; rw [mem_ball, not_lt, dist_comm] at this; exact this
      have hge : (2 : ℝ) ^ k ≤ 1 + dist x₀ y / r := by
        have := (le_div_iff₀ hr).mpr hy2; linarith
      exact Real.rpow_le_rpow_of_nonpos hpow_pos hge (neg_nonpos.mpr hβ_pos.le)
    calc ∫⁻ y in A k, ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-β)) * h y ∂μ
      _ ≤ ∫⁻ y in A k, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-β)) * h y ∂μ := by
        refine setLIntegral_mono_ae' (measurableSet_ball.diff measurableSet_ball)
          (.of_forall fun y hy ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbound_y y hy)) _)
      _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-β)) * ∫⁻ y in A k, h y ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-β)) *
            ∫⁻ y in ball x₀ ((2 : ℝ) ^ (k + 1) * r), h y ∂μ :=
        mul_le_mul_right (lintegral_mono_set sdiff_subset) _
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-β)) *
            (μ (ball x₀ ((2 : ℝ) ^ (k + 1) * r)) * M_hl) :=
        mul_le_mul_right (havg (mul_pos (pow_pos two_pos _) hr)) _
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-β)) *
            ((ENNReal.ofReal (C_d * ((2 : ℝ) ^ (k + 1)) ^ d) * μ (ball x₀ r)) * M_hl) := by
        gcongr
        exact hD.measure_ball_mul_le x₀ hr hpow1_ge
      _ = ENNReal.ofReal (C_d * (2 : ℝ) ^ d * ((2 : ℝ) ^ (d - β)) ^ k) *
            (μ (ball x₀ r) * M_hl) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hpow_pos.le _)]
        have hcoef : ((2 : ℝ) ^ k) ^ (-β) * (C_d * ((2 : ℝ) ^ (k + 1)) ^ d) =
            C_d * (2 : ℝ) ^ d * ((2 : ℝ) ^ (d - β)) ^ k := by
          have h1 : ((2 : ℝ) ^ k) ^ (-β) = (2 : ℝ) ^ ((k : ℝ) * (-β)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
          have h2 : ((2 : ℝ) ^ (k + 1)) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ ((k : ℝ) * d) := by
            rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, ← Real.rpow_mul two_pos.le,
              add_mul, one_mul, Real.rpow_add two_pos, mul_comm]
          have h3 : ((2 : ℝ) ^ (d - β)) ^ k = (2 : ℝ) ^ ((k : ℝ) * (d - β)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm]
          rw [h1, h2, h3]
          have h4 : (2 : ℝ) ^ ((k : ℝ) * (-β)) * (2 : ℝ) ^ ((k : ℝ) * d) =
              (2 : ℝ) ^ ((k : ℝ) * (d - β)) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
          calc (2 : ℝ) ^ ((k : ℝ) * (-β)) * (C_d * ((2 : ℝ) ^ d * (2 : ℝ) ^ ((k : ℝ) * d)))
            _ = C_d * (2 : ℝ) ^ d * ((2 : ℝ) ^ ((k : ℝ) * (-β)) * (2 : ℝ) ^ ((k : ℝ) * d)) := by
              ring
            _ = C_d * (2 : ℝ) ^ d * (2 : ℝ) ^ ((k : ℝ) * (d - β)) := by rw [h4]
        rw [hcoef, mul_assoc]
  have hgeom : ∑' k : ℕ, ENNReal.ofReal (C_d * (2 : ℝ) ^ d * ((2 : ℝ) ^ (d - β)) ^ k) =
      ENNReal.ofReal (C_d * (2 : ℝ) ^ d * S_geom) := by
    have hsumm : Summable fun k : ℕ ↦ ((2 : ℝ) ^ (d - β)) ^ k :=
      summable_geometric_of_lt_one hq_nonneg hq_lt
    have htsum : ∑' k : ℕ, C_d * (2 : ℝ) ^ d * ((2 : ℝ) ^ (d - β)) ^ k =
        C_d * (2 : ℝ) ^ d * S_geom := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt]
    rw [← htsum, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (mul_nonneg hD.const_pos.le (Real.rpow_nonneg two_pos.le _))
        (pow_nonneg hq_nonneg k)) (hsumm.mul_left _)]
  calc ∫⁻ y, ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-β)) * h y ∂μ
    _ = ∫⁻ y in univ, ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-β)) * h y ∂μ :=
      (setLIntegral_univ _).symm
    _ ≤ ∫⁻ y in ball x₀ r ∪ ⋃ k : ℕ, A k,
          ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-β)) * h y ∂μ := lintegral_mono_set hcov
    _ ≤ (∫⁻ y in ball x₀ r, ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-β)) * h y ∂μ) +
          ∫⁻ y in ⋃ k : ℕ, A k,
            ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-β)) * h y ∂μ := lintegral_union_le _ _ _
    _ ≤ μ (ball x₀ r) * M_hl +
          ∑' k : ℕ, ∫⁻ y in A k,
            ENNReal.ofReal ((1 + dist x₀ y / r) ^ (-β)) * h y ∂μ :=
      add_le_add hB0 (lintegral_iUnion_le _ _)
    _ ≤ μ (ball x₀ r) * M_hl +
          ∑' k : ℕ, ENNReal.ofReal (C_d * (2 : ℝ) ^ d * ((2 : ℝ) ^ (d - β)) ^ k) *
            (μ (ball x₀ r) * M_hl) := add_le_add_right (tsum_le_tsum hAk) _
    _ = (1 + ENNReal.ofReal (C_d * (2 : ℝ) ^ d * S_geom)) * (μ (ball x₀ r) * M_hl) := by
      rw [ENNReal.tsum_mul_right, hgeom, add_mul, one_mul]
    _ = ENNReal.ofReal C * μ (ball x₀ r) * M_hl := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by
        have := hD.const_pos.le; have := Real.rpow_nonneg two_pos.le d; positivity), ← mul_assoc]

end Helpers

/-! ### Almost-Everywhere Lebesgue-Point Domination -/

section LebesguePoint

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}

/-- Radial tent function `y ↦ max 0 (1 - dist x y / r)` normalized by `(μ (ball x r)).toReal⁻¹`
is an `α`-Hölder bump for every `0 < α ≤ 1`. -/
lemma isHolderBump_tent {α : ℝ} (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (x : Y) {r : ℝ} (hr : 0 < r) :
    IsHolderBump μ α x r (fun y ↦ (μ (ball x r)).toReal⁻¹ * max 0 (1 - dist x y / r)) := by
  set ψ : Y → ℝ := fun y ↦ max 0 (1 - dist x y / r)
  set C : ℝ := (μ (ball x r)).toReal⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hψ_nn : ∀ y, 0 ≤ ψ y := fun _ ↦ le_max_left _ _
  have hψ_le1 : ∀ y, ψ y ≤ 1 := fun y ↦
    max_le zero_le_one (by linarith [div_nonneg (dist_nonneg (x := x) (y := y)) hr.le])
  refine ⟨fun y hy ↦ ?_, fun y ↦ ?_, fun u v ↦ ?_⟩
  · have hge : r ≤ dist x y := by rw [mem_ball, not_lt, dist_comm] at hy; exact hy
    have h1 : 1 - dist x y / r ≤ 0 := by linarith [(one_le_div hr).mpr hge]
    simp [max_eq_left h1]
  · rw [abs_mul, abs_of_nonneg hC, abs_of_nonneg (hψ_nn y)]
    nlinarith [hψ_le1 y]
  · rw [← mul_sub, abs_mul, abs_of_nonneg hC]
    refine mul_le_mul_of_nonneg_left ?_ hC
    by_cases hfar : r ≤ dist u v
    · have h1 : |ψ u - ψ v| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hψ_le1 u, hψ_nn v],
        by linarith [hψ_le1 v, hψ_nn u]⟩
      exact h1.trans (Real.one_le_rpow ((one_le_div hr).mpr hfar) hα_pos.le)
    · push Not at hfar
      have hlip : |ψ u - ψ v| ≤ dist u v / r := by
        have h1 : |max (0 : ℝ) (1 - dist x u / r) - max 0 (1 - dist x v / r)| ≤
            |(1 - dist x u / r) - (1 - dist x v / r)| := by
          rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
          exact abs_max_sub_max_le_abs _ _ _
        have h2 : |(1 - dist x u / r) - (1 - dist x v / r)| = |dist x v - dist x u| / r := by
          rw [show (1 - dist x u / r) - (1 - dist x v / r) = (dist x v - dist x u) / r by ring,
            abs_div, abs_of_pos hr]
        have h3 : |dist x v - dist x u| ≤ dist u v := by
          rw [dist_comm x v, dist_comm x u, dist_comm u v]; exact abs_dist_sub_le v u x
        exact h1.trans (h2 ▸ div_le_div_of_nonneg_right h3 hr.le)
      have hle1 : dist u v / r ≤ 1 := (div_le_one hr).mpr hfar.le
      calc |ψ u - ψ v| ≤ dist u v / r := hlip
        _ = (dist u v / r) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (dist u v / r) ^ α :=
          Real.rpow_le_rpow_of_exponent_ge' (by positivity) hle1 hα_pos.le hα_le1

/-- Helper: monotonicity and integrability of `s ↦ (μ (closedBall x (s * r))).toReal`
on `Ioo 0 1`. -/
private lemma integrableOn_closedBall_toReal
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (x : Y) {r : ℝ} (hr_pos : 0 < r) :
    Monotone (fun s : ℝ ↦ (μ (closedBall x (s * r))).toReal) ∧
    IntegrableOn (fun s : ℝ ↦ (μ (closedBall x (s * r))).toReal) (Ioo (0 : ℝ) 1) volume := by
  have hmono : Monotone fun s : ℝ ↦ (μ (closedBall x (s * r))).toReal := fun s₁ s₂ h ↦ by
    by_cases hs₂ : s₂ ≤ 0
    · exact ENNReal.toReal_mono ((measure_mono (closedBall_subset_ball
        (by nlinarith : s₂ * r < r))).trans_lt (hBall x r hr_pos).2).ne
        (measure_mono (closedBall_subset_closedBall (by nlinarith)))
    · push Not at hs₂
      exact ENNReal.toReal_mono ((measure_mono (closedBall_subset_ball
        (by nlinarith : s₂ * r < 2 * (s₂ * r)))).trans_lt
        (hBall x (2 * (s₂ * r)) (by positivity)).2).ne
        (measure_mono (closedBall_subset_closedBall (by nlinarith)))
  refine ⟨hmono, Integrable.mono' (integrableOn_const (C := (μ (ball x r)).toReal)
    (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    hmono.measurable.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun s hs ↦ ?_))⟩
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (hBall x r hr_pos).2.ne
    (measure_mono (closedBall_subset_ball (by nlinarith [hs.2])))

/-- **Almost-everywhere Lebesgue-point domination**: for `0 < α ≤ 1` and any `g ∈ L¹(μ)` on a
Borel-regular polynomial doubling space,
`‖g x‖ₑ ≤ ENNReal.ofReal (2 * C_d * 2^d) * grandMaximalOp μ α g x` for `μ`-almost every `x`. -/
theorem ae_enorm_le_grandMaximalOp [OpensMeasurableSpace Y] [IsBorelRegularMetricMeasure μ]
    {d C_d α : ℝ} (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) {g : Y → ℂ} (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ ENNReal.ofReal (2 * C_d * (2 : ℝ) ^ d) * grandMaximalOp μ α g x := by
  have : IsDoublingMetricMeasure μ := isDoublingMetricMeasure_of_isPolyDoubling hD hBall
  have : SigmaFinite μ := sigmaFinite_of_ball_lt_top hD hBall
  have hleb := ae_tendsto_closedBallAvg_of_memLp (p := 1) le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr hg)
  filter_upwards [hleb] with x hx
  set C₀ : ℝ := 2 * C_d * (2 : ℝ) ^ d
  have hC₀_pos : 0 < C₀ := by
    have := hD.const_pos; have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d; positivity
  suffices hε : ∀ ε > 0, ENNReal.ofReal (C₀⁻¹ * ‖g x‖) ≤
      ENNReal.ofReal ε + grandMaximalOp μ α g x by
    have hle : ENNReal.ofReal (C₀⁻¹ * ‖g x‖) ≤ grandMaximalOp μ α g x := by
      have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1)) + grandMaximalOp μ α g x)
          atTop (𝓝 (0 + grandMaximalOp μ α g x)) := by
        refine Tendsto.add ?_ tendsto_const_nhds
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat
      rw [zero_add] at htend
      exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hε _ (by positivity))
    calc ‖g x‖ₑ = ENNReal.ofReal ‖g x‖ := (ofReal_norm _).symm
      _ = ENNReal.ofReal C₀ * ENNReal.ofReal (C₀⁻¹ * ‖g x‖) := by
        rw [← ENNReal.ofReal_mul hC₀_pos.le, ← mul_assoc, mul_inv_cancel₀ hC₀_pos.ne', one_mul]
      _ ≤ ENNReal.ofReal C₀ * grandMaximalOp μ α g x := mul_le_mul_right hle _
  intro ε hε_pos
  rw [Metric.tendsto_nhds] at hx
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hx ε hε_pos))
  set ψ : Y → ℝ := fun y ↦ max 0 (1 - dist x y / r)
  have hψ_layer : ∀ y : Y,
      ψ y = ∫ s in Ioo (0 : ℝ) 1, (closedBall x (s * r)).indicator (fun _ ↦ (1 : ℝ)) y ∂volume := by
    intro y
    by_cases hy : r ≤ dist x y
    · have h1 : 1 - dist x y / r ≤ 0 := by linarith [(one_le_div hr_pos).mpr hy]
      simp only [ψ, max_eq_left h1]
      symm
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      refine indicator_of_notMem ?_ _
      rw [mem_closedBall, not_le, dist_comm]
      have : s * r < r := by nlinarith [hs.2]
      linarith
    · push Not at hy
      set a : ℝ := dist x y / r
      have ha_nn : 0 ≤ a := div_nonneg dist_nonneg hr_pos.le
      have ha_lt1 : a < 1 := (div_lt_one hr_pos).mpr hy
      have hψ_val : ψ y = 1 - a := max_eq_right (by linarith)
      rw [hψ_val]
      have hset : ∫ s in Ioo (0 : ℝ) 1,
          (closedBall x (s * r)).indicator (fun _ ↦ (1 : ℝ)) y ∂volume =
          ∫ s in Ioo a 1, (1 : ℝ) ∂volume := by
        have hIoo_sub : Ioo a 1 ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦ ⟨ha_nn.trans_lt hs.1, hs.2⟩
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae ?_
        have hne : ∀ᵐ s ∂volume, s ≠ a := by
          rw [ae_iff]; simp only [not_not]; exact measure_singleton a
        filter_upwards [hne] with s hs
        by_cases h01 : s ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem h01]
          by_cases hsa : a < s
          · have hmem : y ∈ closedBall x (s * r) := by
              rw [mem_closedBall, dist_comm]; exact ((div_lt_iff₀ hr_pos).mp hsa).le
            have hmem2 : s ∈ Ioo a 1 := ⟨hsa, h01.2⟩
            rw [indicator_of_mem hmem, indicator_of_mem hmem2]
          · have hlt : s < a := lt_of_le_of_ne (not_lt.mp hsa) hs
            have hnot : y ∉ closedBall x (s * r) := by
              rw [mem_closedBall, not_le, dist_comm]; exact (lt_div_iff₀ hr_pos).mp hlt
            have hnot2 : s ∉ Ioo a 1 := fun h ↦ hsa h.1
            rw [indicator_of_notMem hnot, indicator_of_notMem hnot2]
        · have hnot2 : s ∉ Ioo a 1 := fun h ↦ h01 (hIoo_sub h)
          rw [indicator_of_notMem h01, indicator_of_notMem hnot2]
      rw [hset, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le ha_lt1.le]
  set E : Set (ℝ × Y) := {p : ℝ × Y | dist p.2 x ≤ p.1 * r}
  have hE_meas : MeasurableSet E :=
    measurableSet_le ((continuous_dist.comp (continuous_id.prodMk continuous_const)).measurable.comp
      measurable_snd) (measurable_fst.mul_const r)
  have hμ_Ioo : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hint_prod : Integrable (fun p : ℝ × Y ↦ E.indicator (fun q ↦ g q.2) p)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod μ) := by
    have haesm : AEStronglyMeasurable (fun p : ℝ × Y ↦ E.indicator (fun q ↦ g q.2) p)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod μ) :=
      (hg.aestronglyMeasurable.comp_snd).indicator hE_meas
    refine ⟨haesm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ haesm.eNorm]
    calc ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ y, ‖E.indicator (fun q : ℝ × Y ↦ g q.2) (s, y)‖ₑ ∂μ ∂volume
      _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ∫⁻ y, ‖g y‖ₑ ∂μ ∂volume :=
        setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun s _ ↦
          lintegral_mono fun y ↦ by by_cases h : (s, y) ∈ E <;> simp [h])
      _ = (∫⁻ y, ‖g y‖ₑ ∂μ) * volume (Ioo (0 : ℝ) 1) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top hg.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hFub_g : ∫ y, (ψ y : ℂ) * g y ∂μ =
      ∫ s in Ioo (0 : ℝ) 1, (∫ y in closedBall x (s * r), g y ∂μ) ∂volume := by
    have h1 : ∀ y : Y, (ψ y : ℂ) * g y =
        ∫ s in Ioo (0 : ℝ) 1, E.indicator (fun q : ℝ × Y ↦ g q.2) (s, y) ∂volume := fun y ↦ by
      rw [hψ_layer y]
      have hR : ((∫ s in Ioo (0 : ℝ) 1,
          (closedBall x (s * r)).indicator (fun _ ↦ (1 : ℝ)) y ∂volume : ℝ) : ℂ) =
          ∫ s in Ioo (0 : ℝ) 1,
            (((closedBall x (s * r)).indicator (fun _ ↦ (1 : ℝ)) y : ℝ) : ℂ) ∂volume :=
        integral_ofReal.symm
      rw [hR, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      by_cases hmem : dist y x ≤ s * r
      · have h1 : (s, y) ∈ E := hmem; have h2 : y ∈ closedBall x (s * r) := hmem; simp [h1, h2]
      · have h1 : (s, y) ∉ E := hmem; have h2 : y ∉ closedBall x (s * r) := hmem; simp [h1, h2]
    simp_rw [h1]
    rw [integral_integral_swap (f := fun y s ↦ E.indicator (fun q : ℝ × Y ↦ g q.2) (s, y))
      hint_prod.swap]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hmem : dist y x ≤ s * r
    · have h1 : (s, y) ∈ E := hmem; have h2 : y ∈ closedBall x (s * r) := hmem; simp [h1, h2]
    · have h1 : (s, y) ∉ E := hmem; have h2 : y ∉ closedBall x (s * r) := hmem; simp [h1, h2]
  have hFub_1 : ∫ y, ψ y ∂μ =
      ∫ s in Ioo (0 : ℝ) 1, (μ (closedBall x (s * r))).toReal ∂volume := by
    have hint_1 : Integrable (fun p : ℝ × Y ↦ E.indicator (fun _ ↦ (1 : ℝ)) p)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod μ) := by
      have haesm : AEStronglyMeasurable (fun p : ℝ × Y ↦ E.indicator (fun _ ↦ (1 : ℝ)) p)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod μ) :=
        aestronglyMeasurable_const.indicator hE_meas
      refine ⟨haesm, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ haesm.eNorm]
      calc ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ y, ‖E.indicator (fun _ : ℝ × Y ↦ (1 : ℝ)) (s, y)‖ₑ ∂μ ∂volume
        _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, μ (ball x r) ∂volume := by
          refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun s hs ↦ ?_)
          have hle : ∫⁻ y, ‖E.indicator (fun _ : ℝ × Y ↦ (1 : ℝ)) (s, y)‖ₑ ∂μ =
              μ (closedBall x (s * r)) := by
            rw [← lintegral_indicator_one measurableSet_closedBall]
            refine lintegral_congr fun y ↦ ?_
            by_cases hmem : dist y x ≤ s * r
            · have h1 : (s, y) ∈ E := hmem; have h2 : y ∈ closedBall x (s * r) := hmem
              simp [h1, h2]
            · have h1 : (s, y) ∉ E := hmem; have h2 : y ∉ closedBall x (s * r) := hmem
              simp [h1, h2]
          rw [hle]
          exact measure_mono (closedBall_subset_ball (by nlinarith [hs.2]))
        _ = μ (ball x r) * volume (Ioo (0 : ℝ) 1) := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top (hBall x r hr_pos).2
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    have h1 : ∀ y : Y, ψ y =
        ∫ s in Ioo (0 : ℝ) 1, E.indicator (fun _ : ℝ × Y ↦ (1 : ℝ)) (s, y) ∂volume := fun y ↦ by
      rw [hψ_layer y]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      by_cases hmem : dist y x ≤ s * r
      · have h1 : (s, y) ∈ E := hmem; have h2 : y ∈ closedBall x (s * r) := hmem; simp [h1, h2]
      · have h1 : (s, y) ∉ E := hmem; have h2 : y ∉ closedBall x (s * r) := hmem; simp [h1, h2]
    simp_rw [h1]
    rw [integral_integral_swap (f := fun y s ↦ E.indicator (fun _ : ℝ × Y ↦ (1 : ℝ)) (s, y))
      hint_1.swap]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have heq : (fun y ↦ E.indicator (fun _ : ℝ × Y ↦ (1 : ℝ)) (s, y)) =
        (closedBall x (s * r)).indicator (1 : Y → ℝ) := by
      ext y
      by_cases hmem : dist y x ≤ s * r
      · have h1 : (s, y) ∈ E := hmem; have h2 : y ∈ closedBall x (s * r) := hmem; simp [h1, h2]
      · have h1 : (s, y) ∉ E := hmem; have h2 : y ∉ closedBall x (s * r) := hmem; simp [h1, h2]
    rw [heq]
    simpa [Measure.real_def] using integral_indicator_one (μ := μ) measurableSet_closedBall
  obtain ⟨hmono_cb, hint_cb⟩ := integrableOn_closedBall_toReal hBall x hr_pos
  have hIψ_pos_le : C₀⁻¹ * (μ (ball x r)).toReal ≤ ∫ y, ψ y ∂μ ∧
      ∫ y, ψ y ∂μ ≤ (μ (ball x r)).toReal := by
    have hψ_int : Integrable ψ μ := by
      have hcont : Continuous ψ :=
        continuous_const.max (continuous_const.sub
          ((continuous_dist.comp (continuous_const.prodMk continuous_id)).div_const r))
      have h1 : Integrable ((ball x r).indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_indicator_iff measurableSet_ball).mpr
          (integrableOn_const (hs := (hBall x r hr_pos).2.ne))
      refine h1.mono' hcont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      by_cases hy : y ∈ ball x r
      · rw [indicator_of_mem hy]
        exact max_le zero_le_one
          (by linarith [div_nonneg (dist_nonneg (x := x) (y := y)) hr_pos.le])
      · rw [indicator_of_notMem hy]
        have hge : r ≤ dist x y := by rw [mem_ball, not_lt, dist_comm] at hy; exact hy
        exact max_le le_rfl (by linarith [(one_le_div hr_pos).mpr hge])
    constructor
    · have hhalf : (1 / 2 : ℝ) * (μ (ball x (r / 2))).toReal ≤ ∫ y, ψ y ∂μ := by
        have h1 : ∫ y in ball x (r / 2), (1 / 2 : ℝ) ∂μ ≤ ∫ y in ball x (r / 2), ψ y ∂μ := by
          refine setIntegral_mono_on
            (integrableOn_const (hs := (hBall x (r / 2) (half_pos hr_pos)).2.ne))
            hψ_int.integrableOn measurableSet_ball fun y hy ↦ ?_
          have hlt : dist x y < r / 2 := by rw [dist_comm]; exact mem_ball.mp hy
          have hdiv : dist x y / r ≤ 1 / 2 := by rw [div_le_iff₀ hr_pos]; linarith
          exact le_max_of_le_right (by linarith)
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm] at h1
        exact h1.trans (setIntegral_le_integral hψ_int (.of_forall fun _ ↦ le_max_left _ _))
      have hdoub : (μ (ball x r)).toReal ≤ C_d * (2 : ℝ) ^ d * (μ (ball x (r / 2))).toReal := by
        have h := hD.measure_ball_mul_le x (half_pos hr_pos) (show (1 : ℝ) ≤ 2 by norm_num)
        rw [show (2 : ℝ) * (r / 2) = r by ring] at h
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (hBall x (r / 2) (half_pos hr_pos)).2.ne) h
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
          have := hD.const_pos.le; have := Real.rpow_nonneg two_pos.le d; positivity)] at h1
      have hC₀_eq : C₀⁻¹ * (C_d * (2 : ℝ) ^ d) = 1 / 2 := by
        dsimp only [C₀]; field_simp [hD.const_pos.ne', (Real.rpow_pos_of_pos two_pos d).ne']
      calc C₀⁻¹ * (μ (ball x r)).toReal
        _ ≤ C₀⁻¹ * (C_d * (2 : ℝ) ^ d * (μ (ball x (r / 2))).toReal) :=
          mul_le_mul_of_nonneg_left hdoub (inv_nonneg.mpr hC₀_pos.le)
        _ = (1 / 2 : ℝ) * (μ (ball x (r / 2))).toReal := by rw [← mul_assoc, hC₀_eq]
        _ ≤ ∫ y, ψ y ∂μ := hhalf
    · rw [hFub_1]
      calc ∫ s in Ioo (0 : ℝ) 1, (μ (closedBall x (s * r))).toReal ∂volume
        _ ≤ ∫ _ in Ioo (0 : ℝ) 1, (μ (ball x r)).toReal ∂volume :=
          setIntegral_mono_on hint_cb (integrableOn_const (hs := by
            rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioo fun s hs ↦
              ENNReal.toReal_mono (hBall x r hr_pos).2.ne
                (measure_mono (closedBall_subset_ball (by nlinarith [hs.2])))
        _ = (μ (ball x r)).toReal := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one]; ring
  have hdiff_le : ‖(∫ y, (ψ y : ℂ) * g y ∂μ) - ((∫ y, ψ y ∂μ : ℝ) : ℂ) * g x‖ ≤
      (∫ y, ψ y ∂μ) * ε := by
    rw [hFub_g, hFub_1]
    have hR1 : ((∫ s in Ioo (0 : ℝ) 1, (μ (closedBall x (s * r))).toReal ∂volume : ℝ) : ℂ) =
        ∫ s in Ioo (0 : ℝ) 1, ((μ (closedBall x (s * r))).toReal : ℂ) ∂volume :=
      integral_ofReal.symm
    rw [hR1, ← integral_mul_const]
    have hint_lhs : IntegrableOn (fun s ↦ ∫ y in closedBall x (s * r), g y ∂μ)
        (Ioo (0 : ℝ) 1) volume := by
      have h := hint_prod.integral_prod_left
      refine h.congr (.of_forall fun s ↦ ?_)
      dsimp only
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hmem : dist y x ≤ s * r
      · have h1 : (s, y) ∈ E := hmem; have h2 : y ∈ closedBall x (s * r) := hmem; simp [h1, h2]
      · have h1 : (s, y) ∉ E := hmem; have h2 : y ∉ closedBall x (s * r) := hmem; simp [h1, h2]
    have hint_rhs : IntegrableOn (fun s ↦ ((μ (closedBall x (s * r))).toReal : ℂ) * g x)
        (Ioo (0 : ℝ) 1) volume :=
      (Complex.ofRealCLM.integrable_comp hint_cb).mul_const (g x)
    rw [← integral_sub hint_lhs hint_rhs]
    calc ‖∫ s in Ioo (0 : ℝ) 1,
            ((∫ y in closedBall x (s * r), g y ∂μ) -
              ((μ (closedBall x (s * r))).toReal : ℂ) * g x) ∂volume‖
      _ ≤ ∫ s in Ioo (0 : ℝ) 1,
            ‖(∫ y in closedBall x (s * r), g y ∂μ) -
              ((μ (closedBall x (s * r))).toReal : ℂ) * g x‖ ∂volume :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioo (0 : ℝ) 1, (μ (closedBall x (s * r))).toReal * ε ∂volume := by
        refine setIntegral_mono_on (hint_lhs.sub hint_rhs).norm (hint_cb.mul_const ε)
          measurableSet_Ioo fun s hs ↦ ?_
        have hsr_pos : 0 < s * r := mul_pos hs.1 hr_pos
        have hsr_lt : s * r < r := by nlinarith [hs.2]
        have hdist : dist (closedBallAvg μ (s * r) g x) (g x) < ε := by
          refine hr_ball ?_ hsr_pos
          rw [Real.dist_eq, sub_zero, abs_of_pos hsr_pos]; exact hsr_lt
        have havg_eq : ∫ y in closedBall x (s * r), g y ∂μ =
            ((μ (closedBall x (s * r))).toReal : ℂ) * closedBallAvg μ (s * r) g x := by
          rw [closedBallAvg_apply, setAverage_eq, Measure.real_def, Complex.real_smul,
            ← mul_assoc, ← Complex.ofReal_mul]
          have hpos : 0 < (μ (closedBall x (s * r))).toReal :=
            ENNReal.toReal_pos
              ((hBall x (s * r) hsr_pos).1.trans_le (measure_mono ball_subset_closedBall)).ne'
              ((measure_mono (closedBall_subset_ball hsr_lt)).trans_lt (hBall x r hr_pos).2).ne
          rw [mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]
        rw [havg_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ENNReal.toReal_nonneg]
        rw [dist_eq_norm] at hdist
        exact mul_le_mul_of_nonneg_left hdist.le ENNReal.toReal_nonneg
      _ = (∫ s in Ioo (0 : ℝ) 1, (μ (closedBall x (s * r))).toReal ∂volume) * ε :=
        integral_mul_const _ _
  have hvol_pos : 0 < (μ (ball x r)).toReal :=
    ENNReal.toReal_pos (hBall x r hr_pos).1.ne' (hBall x r hr_pos).2.ne
  have hreal : C₀⁻¹ * ‖g x‖ ≤
      ε + ‖∫ y, (((μ (ball x r)).toReal⁻¹ * ψ y : ℝ) : ℂ) * g y ∂μ‖ := by
    have htri : (∫ y, ψ y ∂μ) * ‖g x‖ ≤
        ‖(∫ y, (ψ y : ℂ) * g y ∂μ) - ((∫ y, ψ y ∂μ : ℝ) : ℂ) * g x‖ +
          ‖∫ y, (ψ y : ℂ) * g y ∂μ‖ := by
      have h1 : ‖((∫ y, ψ y ∂μ : ℝ) : ℂ) * g x‖ ≤
          ‖((∫ y, ψ y ∂μ : ℝ) : ℂ) * g x - ∫ y, (ψ y : ℂ) * g y ∂μ‖ +
            ‖∫ y, (ψ y : ℂ) * g y ∂μ‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (((∫ y, ψ y ∂μ : ℝ) : ℂ) * g x - ∫ y, (ψ y : ℂ) * g y ∂μ) (∫ y, (ψ y : ℂ) * g y ∂μ)
      rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_trans (by positivity) hIψ_pos_le.1)] at h1
      exact h1
    have hmul_int : ‖∫ y, (((μ (ball x r)).toReal⁻¹ * ψ y : ℝ) : ℂ) * g y ∂μ‖ =
        (μ (ball x r)).toReal⁻¹ * ‖∫ y, (ψ y : ℂ) * g y ∂μ‖ := by
      have heq : (fun y ↦ (((μ (ball x r)).toReal⁻¹ * ψ y : ℝ) : ℂ) * g y) =
          fun y ↦ (((μ (ball x r)).toReal⁻¹ : ℝ) : ℂ) * ((ψ y : ℂ) * g y) := by
        ext y; rw [Complex.ofReal_mul]; ring
      rw [heq, integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
    rw [hmul_int]
    have hdiv := mul_le_mul_of_nonneg_left (htri.trans (add_le_add_left hdiff_le _))
      (inv_nonneg.mpr hvol_pos.le)
    rw [mul_add] at hdiv
    have h1 : C₀⁻¹ * ‖g x‖ ≤ (μ (ball x r)).toReal⁻¹ * ((∫ y, ψ y ∂μ) * ‖g x‖) := by
      have := mul_le_mul_of_nonneg_right hIψ_pos_le.1 (norm_nonneg (g x))
      have := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hvol_pos.le)
      rwa [show (μ (ball x r)).toReal⁻¹ * (C₀⁻¹ * (μ (ball x r)).toReal * ‖g x‖) =
        C₀⁻¹ * ‖g x‖ by field_simp [hvol_pos.ne']] at this
    have h2 : (μ (ball x r)).toReal⁻¹ * ((∫ y, ψ y ∂μ) * ε) ≤ ε := by
      have := mul_le_mul_of_nonneg_right hIψ_pos_le.2 hε_pos.le
      have := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hvol_pos.le)
      rwa [show (μ (ball x r)).toReal⁻¹ * ((μ (ball x r)).toReal * ε) = ε by
        field_simp [hvol_pos.ne']] at this
    linarith
  calc ENNReal.ofReal (C₀⁻¹ * ‖g x‖)
    _ ≤ ENNReal.ofReal (ε + ‖∫ y, (((μ (ball x r)).toReal⁻¹ * ψ y : ℝ) : ℂ) * g y ∂μ‖) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ε + ‖∫ y, (((μ (ball x r)).toReal⁻¹ * ψ y : ℝ) : ℂ) * g y ∂μ‖ₑ := by
      rw [ENNReal.ofReal_add hε_pos.le (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal ε + grandMaximalOp μ α g x :=
      add_le_add_right (le_grandMaximalOp μ α g hr_pos (mem_ball_self hr_pos)
        (isHolderBump_tent hα_pos hα_le1 x hr_pos)) _

end LebesguePoint

end MeasureTheory
