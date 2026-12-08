/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.Flow.Straightening
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Flowbox bump perturbations and $C^1$-closeness for the closing lemma

This module provides the analytic and manifold-level building blocks for smooth flowbox
perturbations on finite-dimensional boundaryless manifolds:

1. **Scale-invariant flowbox bumps on $\mathbb{R} \times E'$**: smooth temporal and spatial
   cutoff bumps `temporalBump` and `spatialBump`, the perturbed coordinate field `perturbedField`,
   exact integration along `[0, a]` (`hasDerivAt_perturbedField_integral`), vanishing outside
   `Ioo 0 a ×ˢ Metric.ball c ρ` together with its Fréchet derivative, and scale-invariant $C^1$
   norm bounds (`exists_norm_perturbedField_le`) in terms of `‖w‖` and `‖w‖ / ρ`.
2. **Intrinsic $C^1$-closeness on manifolds**: `chartVecField`, `openChartField`,
   `IsC1CloseOnChart`, and `IsC1Close` on finite chart covers, chart-change invariance on compact
   overlaps (`exists_c1Close_of_isC1CloseOnChart`), and completeness preservation under compactly
   supported perturbations (`isCompleteVectorField_of_eqOn_of_isCompact`).
-/

public section

noncomputable section

open Bundle Filter Metric Set Topology VectorField
open scoped ContDiff Manifold

namespace Dynamics.ClosingLemma

/-! ### 1. Scale-invariant flowbox bump perturbation in `ℝ × E'` -/

section BumpModel

/-- Unit temporal bump supported on `(0, 1)` with maximum `1` at `1 / 2`. -/
def unitTemporalBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Unfolding lemma for `unitTemporalBump.rIn`. -/
@[simp, grind =]
theorem unitTemporalBump_rIn : unitTemporalBump.rIn = 1 / 4 := by
  unfold unitTemporalBump; rfl

/-- Unfolding lemma for `unitTemporalBump.rOut`. -/
@[simp, grind =]
theorem unitTemporalBump_rOut : unitTemporalBump.rOut = 1 / 2 := by
  unfold unitTemporalBump; rfl

/-- The support of `unitTemporalBump` is `(0, 1)`. -/
theorem unitTemporalBump_support :
    Function.support (unitTemporalBump : ℝ → ℝ) = Ioo 0 1 := by
  rw [unitTemporalBump.support_eq, Real.ball_eq_Ioo]
  norm_num

/-- The integral of `unitTemporalBump` over `[0, 1]` is strictly positive. -/
theorem unitTemporalBump_integral_pos :
    0 < ∫ t in (0 : ℝ)..1, (unitTemporalBump t : ℝ) := by
  refine intervalIntegral.integral_pos zero_lt_one unitTemporalBump.continuous.continuousOn
    (fun t _ ↦ unitTemporalBump.nonneg) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  simpa using unitTemporalBump.pos_of_mem_ball (mem_ball_self (by norm_num))

/-- Normalized smooth temporal bump supported on `(0, a)` with integral `1` over `[0, a]`. -/
def temporalBump (a t : ℝ) : ℝ :=
  a⁻¹ * ((∫ s in (0 : ℝ)..1, (unitTemporalBump s : ℝ))⁻¹ * unitTemporalBump (a⁻¹ * t))

/-- Definition of `temporalBump`. -/
theorem temporalBump_def (a t : ℝ) :
    temporalBump a t =
      a⁻¹ * ((∫ s in (0 : ℝ)..1, (unitTemporalBump s : ℝ))⁻¹ * unitTemporalBump (a⁻¹ * t)) := by
  unfold temporalBump; rfl

/-- `temporalBump a` is smooth of any order `n : ℕ∞`. -/
theorem contDiff_temporalBump {n : ℕ∞} (a : ℝ) : ContDiff ℝ n (temporalBump a) := by
  have hfun : temporalBump a = fun t ↦
      a⁻¹ * ((∫ s in (0 : ℝ)..1, (unitTemporalBump s : ℝ))⁻¹ * unitTemporalBump (a⁻¹ * t)) := by
    ext t; exact temporalBump_def a t
  rw [hfun]
  exact contDiff_const.mul (contDiff_const.mul
    (unitTemporalBump.contDiff.comp (contDiff_const.mul contDiff_id)))

/-- `temporalBump a` is nonnegative whenever `0 ≤ a`. -/
theorem temporalBump_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : 0 ≤ temporalBump a t := by
  have hm : 0 ≤ (∫ s in (0 : ℝ)..1, (unitTemporalBump s : ℝ))⁻¹ :=
    inv_nonneg.2 unitTemporalBump_integral_pos.le
  rw [temporalBump_def]
  exact mul_nonneg (inv_nonneg.2 ha) (mul_nonneg hm unitTemporalBump.nonneg)

/-- `temporalBump a` vanishes outside `(0, a)`. -/
theorem temporalBump_eq_zero_of_notMem {a t : ℝ} (ha : 0 < a) (ht : t ∉ Ioo 0 a) :
    temporalBump a t = 0 := by
  have hat : a⁻¹ * t ∉ Function.support (unitTemporalBump : ℝ → ℝ) := by
    rw [unitTemporalBump_support, mem_Ioo, not_and_or, not_lt, not_lt]
    rcases le_or_gt t 0 with h0 | h0
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ha.le) h0)
    · have hta : a ≤ t := by
        by_contra hlt
        exact ht ⟨h0, not_le.1 hlt⟩
      refine Or.inr ?_
      calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
        _ ≤ a⁻¹ * t := mul_le_mul_of_nonneg_left hta (inv_nonneg.2 ha.le)
  rw [temporalBump_def, Function.notMem_support.1 hat, mul_zero, mul_zero]

/-- The integral of `temporalBump a` over `[0, a]` equals `1` when `0 < a`. -/
theorem integral_temporalBump {a : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..a, temporalBump a t = 1 := by
  simp only [temporalBump_def]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcomp : ∫ t in (0 : ℝ)..a, (unitTemporalBump (a⁻¹ * t) : ℝ) =
      a • ∫ s in (a⁻¹ * 0)..(a⁻¹ * a), (unitTemporalBump s : ℝ) := by
    simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
      (f := fun s : ℝ ↦ (unitTemporalBump s : ℝ)) (a := 0) (b := a) (inv_ne_zero ha.ne')
  rw [hcomp, mul_zero, inv_mul_cancel₀ ha.ne', smul_eq_mul]
  have hpos := unitTemporalBump_integral_pos.ne'
  field_simp [ha.ne', hpos]

/-- Uniform `C⁰` bound for `temporalBump a`. -/
theorem temporalBump_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    temporalBump a t ≤ a⁻¹ * (∫ s in (0 : ℝ)..1, (unitTemporalBump s : ℝ))⁻¹ := by
  rw [temporalBump_def]
  have hm : 0 ≤ (∫ s in (0 : ℝ)..1, (unitTemporalBump s : ℝ))⁻¹ :=
    inv_nonneg.2 unitTemporalBump_integral_pos.le
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ha.le)
  simpa using mul_le_mul_of_nonneg_left (unitTemporalBump.le_one (x := a⁻¹ * t)) hm

/-- Uniform `C¹` derivative bound for `temporalBump a`, scaling as `a⁻²`. -/
theorem exists_deriv_temporalBump_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 0 < a → ∀ t : ℝ, |deriv (temporalBump a) t| ≤ C / a ^ 2 := by
  have hsupp : HasCompactSupport (deriv (unitTemporalBump : ℝ → ℝ)) :=
    unitTemporalBump.hasCompactSupport.deriv
  have hcont : Continuous (fun s : ℝ ↦ ‖deriv (unitTemporalBump : ℝ → ℝ) s‖) :=
    (unitTemporalBump.contDiff (n := 1)).continuous_deriv le_rfl |>.norm
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hsupp.norm
  set I₀ : ℝ := ∫ s in (0 : ℝ)..1, (unitTemporalBump s : ℝ)
  have hI₀ : 0 < I₀ := unitTemporalBump_integral_pos
  refine ⟨max M 0 * I₀⁻¹ + 1, by positivity, fun {a} ha t ↦ ?_⟩
  have hfun : temporalBump a = fun s ↦ (a⁻¹ * I₀⁻¹) * unitTemporalBump (a⁻¹ * s) := by
    ext s; simp [temporalBump_def, I₀, mul_assoc]
  have hd : HasDerivAt (temporalBump a)
      ((a⁻¹ * I₀⁻¹) * (deriv (unitTemporalBump : ℝ → ℝ) (a⁻¹ * t) * a⁻¹)) t := by
    rw [hfun]
    refine HasDerivAt.const_mul (a⁻¹ * I₀⁻¹) ?_
    have hcomp := ((unitTemporalBump.contDiff (n := 1)).differentiable
      one_ne_zero (a⁻¹ * t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul a⁻¹)
    simpa [Function.comp_def, mul_one] using hcomp
  rw [hd.deriv, abs_mul, abs_mul, abs_of_pos (inv_pos.2 ha), abs_of_pos (inv_pos.2 hI₀),
    abs_mul, abs_of_pos (inv_pos.2 ha)]
  have hM' : |deriv (unitTemporalBump : ℝ → ℝ) (a⁻¹ * t)| ≤ max M 0 := by
    have h := (hM (a⁻¹ * t)).trans (le_max_left M 0)
    simpa [Real.norm_eq_abs] using h
  calc a⁻¹ * I₀⁻¹ * (|deriv (unitTemporalBump : ℝ → ℝ) (a⁻¹ * t)| * a⁻¹)
      = (|deriv (unitTemporalBump : ℝ → ℝ) (a⁻¹ * t)| * I₀⁻¹) / a ^ 2 := by ring
    _ ≤ (max M 0 * I₀⁻¹) / a ^ 2 := by gcongr
    _ ≤ (max M 0 * I₀⁻¹ + 1) / a ^ 2 := by gcongr; linarith

/-- Standard spatial bump on `E'`, equal to `1` on `closedBall 0 (1 / 2)` and `0` outside
`ball 0 1`. -/
def spatialBump (E' : Type*) [NormedAddCommGroup E'] :
    ContDiffBump (0 : E') :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Unfolding lemma for `spatialBump.rIn`. -/
@[simp, grind =]
theorem spatialBump_rIn (E' : Type*) [NormedAddCommGroup E'] :
    (spatialBump E').rIn = 1 / 2 := by
  unfold spatialBump; rfl

/-- Unfolding lemma for `spatialBump.rOut`. -/
@[simp, grind =]
theorem spatialBump_rOut (E' : Type*) [NormedAddCommGroup E'] :
    (spatialBump E').rOut = 1 := by
  unfold spatialBump; rfl

section SpatialProps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- `spatialBump E'` equals `1` on `Metric.closedBall 0 (1 / 2)`. -/
theorem spatialBump_eq_one_of_mem_closedBall {y : E'} (hy : y ∈ closedBall (0 : E') (1 / 2)) :
    spatialBump E' y = 1 :=
  (spatialBump E').one_of_mem_closedBall hy

/-- `spatialBump E'` vanishes outside `Metric.ball 0 1`. -/
theorem spatialBump_eq_zero_of_notMem_ball {y : E'} (hy : y ∉ ball (0 : E') 1) :
    spatialBump E' y = 0 :=
  Function.notMem_support.1 (by rwa [(spatialBump E').support_eq, spatialBump_rOut])

/-- Uniform bound on `‖fderiv ℝ (spatialBump E') y‖`. -/
theorem exists_fderiv_spatialBump_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y : E', ‖fderiv ℝ (spatialBump E') y‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := (spatialBump E').hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    (n := 1) ((spatialBump E').contDiff (n := 1))
  refine ⟨C + 1, by positivity, fun y ↦ ?_⟩
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
  exact (hC 1 le_rfl y).trans (le_add_of_nonneg_right zero_le_one)

/-- Perturbed vector field on `ℝ × E'` shifting `(1, 0)` inside `(0, a) ×ˢ ball c ρ` by `w`. -/
def perturbedField (a : ℝ) (c : E') (ρ : ℝ) (w : E') (z : ℝ × E') : ℝ × E' :=
  (1, (temporalBump a z.1 * spatialBump E' (ρ⁻¹ • (z.2 - c))) • w)

/-- Unfolding lemma for `perturbedField`. -/
theorem perturbedField_def (a : ℝ) (c : E') (ρ : ℝ) (w : E') (z : ℝ × E') :
    perturbedField a c ρ w z =
      (1, (temporalBump a z.1 * spatialBump E' (ρ⁻¹ • (z.2 - c))) • w) := by
  unfold perturbedField; rfl

/-- `perturbedField` is `C^n` for every `n : ℕ∞`. -/
theorem contDiff_perturbedField {n : ℕ∞} (a : ℝ) (c : E') (ρ : ℝ) (w : E') :
    ContDiff ℝ n (perturbedField a c ρ w) := by
  have hfun : perturbedField a c ρ w = fun z ↦
      (1, (temporalBump a z.1 * spatialBump E' (ρ⁻¹ • (z.2 - c))) • w) := by
    ext z <;> simp [perturbedField_def]
  rw [hfun]
  refine contDiff_const.prodMk ?_
  have h1 : ContDiff ℝ n (fun z : ℝ × E' ↦ temporalBump a z.1) :=
    (contDiff_temporalBump a).comp contDiff_fst
  have h2 : ContDiff ℝ n (fun z : ℝ × E' ↦ (spatialBump E' (ρ⁻¹ • (z.2 - c)) : ℝ)) :=
    (spatialBump E').contDiff.comp (contDiff_const.smul (contDiff_snd.sub contDiff_const))
  exact (h1.mul h2).smul contDiff_const

/-- Outside `(0, a) ×ˢ Metric.ball c ρ`, `perturbedField` agrees with the constant field
`(1, 0)`. -/
theorem perturbedField_eq_of_notMem {a : ℝ} (ha : 0 < a) {c : E'} {ρ : ℝ} (hρ : 0 < ρ) (w : E')
    {t : ℝ} {y : E'} (h : t ∉ Ioo 0 a ∨ y ∉ ball c ρ) :
    perturbedField a c ρ w (t, y) = (1, 0) := by
  rw [perturbedField_def]
  rcases h with ht | hy
  · rw [temporalBump_eq_zero_of_notMem ha ht, zero_mul, zero_smul]
  · have hy' : ρ⁻¹ • (y - c) ∉ ball (0 : E') 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ,
        ← div_eq_inv_mul, div_lt_one hρ, ← dist_eq_norm]
      exact hy
    rw [spatialBump_eq_zero_of_notMem_ball hy', mul_zero, zero_smul]

/-- Both the value and the Fréchet derivative of `z ↦ perturbedField a c ρ w z - (1, 0)` vanish
outside `(0, a) ×ˢ Metric.ball c ρ`. -/
theorem fderiv_perturbedField_sub_eq_zero_of_notMem {a : ℝ} (ha : 0 < a) {c : E'} {ρ : ℝ}
    (hρ : 0 < ρ) (w : E') {t : ℝ} {y : E'} (h : t ∉ Ioo 0 a ∨ y ∉ ball c ρ) :
    fderiv ℝ (fun z ↦ perturbedField a c ρ w z - (1, 0)) (t, y) = 0 := by
  let χ : ℝ × E' → ℝ := fun z ↦ temporalBump a z.1 * spatialBump E' (ρ⁻¹ • (z.2 - c))
  have hmin : IsLocalMin χ (t, y) := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have h0 : χ (t, y) = 0 := by
      rcases h with ht | hy
      · simp [χ, temporalBump_eq_zero_of_notMem ha ht]
      · have hy' : ρ⁻¹ • (y - c) ∉ ball (0 : E') 1 := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ,
            ← div_eq_inv_mul, div_lt_one hρ, ← dist_eq_norm]
          exact hy
        simp [χ, spatialBump_eq_zero_of_notMem_ball hy']
    rw [h0]
    exact mul_nonneg (temporalBump_nonneg ha.le z.1) (spatialBump E').nonneg
  have hdχ : fderiv ℝ χ (t, y) = 0 := hmin.fderiv_eq_zero
  have hfun : (fun z ↦ perturbedField a c ρ w z - (1, 0)) =
      fun z ↦ (ContinuousLinearMap.inr ℝ ℝ E') (χ z • w) := by
    ext z <;> simp [χ, perturbedField_def]
  have hχ_diff : DifferentiableAt ℝ χ (t, y) :=
    ((contDiff_temporalBump (n := 1) a).comp contDiff_fst |>.mul
      ((spatialBump E').contDiff.comp (contDiff_const.smul
        (contDiff_snd.sub contDiff_const)))).differentiable one_ne_zero (t, y)
  have hd : HasFDerivAt (fun z ↦ (ContinuousLinearMap.inr ℝ ℝ E') (χ z • w))
      ((ContinuousLinearMap.inr ℝ ℝ E').comp ((fderiv ℝ χ (t, y)).smulRight w)) (t, y) :=
    (ContinuousLinearMap.inr ℝ ℝ E').hasFDerivAt.comp (t, y)
      (hχ_diff.hasFDerivAt.smul_const w)
  rw [hfun, hd.fderiv, hdχ]
  ext z <;> simp

/-- **Exact integration inside a flowbox**: if `u, u + w ∈ closedBall c (ρ / 2)`, then the
curve `γ t = (t, u + (∫ s in 0..t, temporalBump a s) • w)` solves `γ' = perturbedField ∘ γ`
on all of `ℝ`, with `γ 0 = (0, u)` and `γ a = (a, u + w)`. -/
theorem hasDerivAt_perturbedField_integral {a : ℝ} (ha : 0 < a) {c : E'} {ρ : ℝ} (hρ : 0 < ρ)
    {u w : E'} (hu : u ∈ closedBall c (ρ / 2)) (huw : u + w ∈ closedBall c (ρ / 2)) :
    let γ : ℝ → ℝ × E' := fun t ↦ (t, u + (∫ s in (0 : ℝ)..t, temporalBump a s) • w)
    γ 0 = (0, u) ∧ γ a = (a, u + w) ∧
      ∀ t : ℝ, HasDerivAt γ (perturbedField a c ρ w (γ t)) t := by
  intro γ
  have h0 : γ 0 = (0, u) := by simp [γ]
  have ha_val : γ a = (a, u + w) := by simp [γ, integral_temporalBump ha]
  refine ⟨h0, ha_val, fun t ↦ ?_⟩
  have hint_range : ∫ s in (0 : ℝ)..t, temporalBump a s ∈ Icc (0 : ℝ) 1 := by
    rcases le_or_gt t 0 with ht0 | ht0
    · have hzero : ∫ s in (0 : ℝ)..t, temporalBump a s = 0 := by
        rw [intervalIntegral.integral_symm t 0, neg_eq_zero]
        have hcon : EqOn (temporalBump a) (fun _ ↦ 0) (uIcc t 0) := fun s hs ↦ by
          rw [uIcc_of_le ht0] at hs
          exact temporalBump_eq_zero_of_notMem ha fun h ↦ absurd (h.1.trans_le hs.2) (lt_irrefl 0)
        rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_zero]
      rw [hzero]; exact ⟨le_rfl, zero_le_one⟩
    · rcases le_or_gt t a with hta | hta
      · refine ⟨?_, ?_⟩
        · exact intervalIntegral.integral_nonneg ht0.le fun s _ ↦ temporalBump_nonneg ha.le s
        · rw [← integral_temporalBump ha]
          exact intervalIntegral.integral_mono_interval le_rfl ht0.le hta
            (Filter.Eventually.of_forall fun s ↦ temporalBump_nonneg ha.le s)
            ((contDiff_temporalBump (n := 0) a).continuous.intervalIntegrable 0 a)
      · have heq : ∫ s in (0 : ℝ)..t, temporalBump a s = 1 := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            ((contDiff_temporalBump (n := 0) a).continuous.intervalIntegrable 0 a)
            ((contDiff_temporalBump (n := 0) a).continuous.intervalIntegrable a t),
            integral_temporalBump ha]
          have htail : ∫ s in a..t, temporalBump a s = 0 := by
            have hcon : EqOn (temporalBump a) (fun _ ↦ 0) (uIcc a t) := fun s hs ↦ by
              rw [uIcc_of_le hta.le] at hs
              exact temporalBump_eq_zero_of_notMem ha fun h ↦
                absurd (hs.1.trans_lt h.2) (lt_irrefl a)
            rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_zero]
          rw [htail, add_zero]
        rw [heq]; exact ⟨zero_le_one, le_rfl⟩
  have hmem : (γ t).2 ∈ closedBall c (ρ / 2) := by
    have hconv : Convex ℝ (closedBall c (ρ / 2)) := convex_closedBall c (ρ / 2)
    have hcomb := hconv.add_smul_sub_mem hu huw hint_range
    simpa [γ] using hcomb
  have hspatial : spatialBump E' (ρ⁻¹ • ((γ t).2 - c)) = 1 := by
    refine spatialBump_eq_one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ,
      ← div_eq_inv_mul, div_le_iff₀ hρ]
    rw [mem_closedBall_iff_norm] at hmem
    linarith
  have hd_int : HasDerivAt (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, temporalBump a r) (temporalBump a t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((contDiff_temporalBump (n := 0) a).continuous.intervalIntegrable 0 t)
      ((contDiff_temporalBump (n := 0) a).continuous.stronglyMeasurableAtFilter _ _)
      (contDiff_temporalBump (n := 0) a).continuous.continuousAt
  have hd2 : HasDerivAt (fun s : ℝ ↦ u + (∫ r in (0 : ℝ)..s, temporalBump a r) • w)
      (temporalBump a t • w) t := by
    simpa using (hd_int.smul_const w).const_add u
  have hd := (hasDerivAt_id t).prodMk hd2
  rw [perturbedField_def, hspatial, mul_one]
  exact hd

/-- **Scale-invariant $C^1$ norm bound** for `perturbedField`: the $C^0$ norm scales as `‖w‖`
and the $C^1$ norm scales as `‖w‖ + ‖w‖ / ρ`, with a constant depending only on `a` and `E'`. -/
theorem exists_norm_perturbedField_le {a : ℝ} (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ (c : E') {ρ : ℝ}, 0 < ρ → ∀ (w : E') (t : ℝ) (y : E'),
      ‖perturbedField a c ρ w (t, y) - (1, 0)‖ ≤ C * ‖w‖ ∧
      ‖fderiv ℝ (fun z ↦ perturbedField a c ρ w z - (1, 0)) (t, y)‖ ≤
        C * (‖w‖ + ‖w‖ / ρ) := by
  obtain ⟨C₁, hC₁, hderiv1⟩ := exists_deriv_temporalBump_le
  obtain ⟨C₂, hC₂, hfderiv2⟩ := exists_fderiv_spatialBump_le (E' := E')
  set I₀ : ℝ := ∫ s in (0 : ℝ)..1, (unitTemporalBump s : ℝ)
  have hI₀ : 0 < I₀ := unitTemporalBump_integral_pos
  set C : ℝ := max (a⁻¹ * I₀⁻¹) (max (C₁ / a ^ 2) (a⁻¹ * I₀⁻¹ * C₂)) + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun c {ρ} hρ w t y ↦ ?_⟩
  set β₁ := temporalBump a
  set β₂ : E' → ℝ := (spatialBump E' : E' → ℝ)
  have hβ₁_nonneg : 0 ≤ β₁ t := temporalBump_nonneg ha.le t
  have hβ₁_le : β₁ t ≤ a⁻¹ * I₀⁻¹ := temporalBump_le ha t
  have hβ₂_nonneg : 0 ≤ β₂ (ρ⁻¹ • (y - c)) := (spatialBump E').nonneg
  have hβ₂_le : β₂ (ρ⁻¹ • (y - c)) ≤ 1 := (spatialBump E').le_one
  refine ⟨?_, ?_⟩
  · have hsub : perturbedField a c ρ w (t, y) - (1, 0) =
        (0, (β₁ t * β₂ (ρ⁻¹ • (y - c))) • w) := by
      ext <;> simp [perturbedField_def, β₁, β₂]
    rw [hsub, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hβ₁_nonneg hβ₂_nonneg)]
    have hmul : β₁ t * β₂ (ρ⁻¹ • (y - c)) ≤ C := by
      calc β₁ t * β₂ (ρ⁻¹ • (y - c)) ≤ (a⁻¹ * I₀⁻¹) * 1 :=
            mul_le_mul hβ₁_le hβ₂_le hβ₂_nonneg (by positivity)
        _ ≤ C := by rw [mul_one]; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg w)
  · let χ₁ : ℝ × E' → ℝ := fun z ↦ β₁ z.1
    let χ₂ : ℝ × E' → ℝ := fun z ↦ β₂ (ρ⁻¹ • (z.2 - c))
    let χ : ℝ × E' → ℝ := fun z ↦ χ₁ z * χ₂ z
    have hχ₁_diff : DifferentiableAt ℝ χ₁ (t, y) :=
      ((contDiff_temporalBump (n := 1) a).comp contDiff_fst).differentiable one_ne_zero (t, y)
    have hχ₂_diff : DifferentiableAt ℝ χ₂ (t, y) :=
      ((spatialBump E').contDiff.comp
        (contDiff_const.smul (contDiff_snd.sub contDiff_const))).differentiable one_ne_zero (t, y)
    have hfun : (fun z ↦ perturbedField a c ρ w z - (1, 0)) =
        fun z ↦ (ContinuousLinearMap.inr ℝ ℝ E') (χ z • w) := by
      ext z <;> simp [χ, χ₁, χ₂, β₁, β₂, perturbedField_def]
    have hdχ : HasFDerivAt χ (χ₁ (t, y) • fderiv ℝ χ₂ (t, y) +
        χ₂ (t, y) • fderiv ℝ χ₁ (t, y)) (t, y) :=
      hχ₁_diff.hasFDerivAt.mul hχ₂_diff.hasFDerivAt
    have hd : HasFDerivAt (fun z ↦ (ContinuousLinearMap.inr ℝ ℝ E') (χ z • w))
        ((ContinuousLinearMap.inr ℝ ℝ E').comp ((fderiv ℝ χ (t, y)).smulRight w)) (t, y) :=
      (ContinuousLinearMap.inr ℝ ℝ E').hasFDerivAt.comp (t, y)
        (hdχ.differentiableAt.hasFDerivAt.smul_const w)
    rw [hfun, hd.fderiv]
    have h1 : ‖fderiv ℝ χ₁ (t, y)‖ ≤ C₁ / a ^ 2 := by
      have hb : HasDerivAt β₁ (deriv β₁ t) t :=
        ((contDiff_temporalBump (n := 1) a).differentiable one_ne_zero t).hasDerivAt
      have hd1 : HasFDerivAt (β₁ ∘ fun z : ℝ × E' ↦ z.1)
          ((ContinuousLinearMap.toSpanSingleton ℝ (deriv β₁ t)).comp
            (ContinuousLinearMap.fst ℝ ℝ E')) (t, y) :=
        hb.hasFDerivAt.comp (t, y) (ContinuousLinearMap.fst ℝ ℝ E').hasFDerivAt
      have hfst : ‖ContinuousLinearMap.fst ℝ ℝ E'‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
          rw [one_mul]; exact le_max_left _ _
      rw [show χ₁ = β₁ ∘ fun z : ℝ × E' ↦ z.1 from rfl, hd1.fderiv]
      calc ‖(ContinuousLinearMap.toSpanSingleton ℝ (deriv β₁ t)).comp
              (ContinuousLinearMap.fst ℝ ℝ E')‖
          ≤ ‖ContinuousLinearMap.toSpanSingleton ℝ (deriv β₁ t)‖ *
              ‖ContinuousLinearMap.fst ℝ ℝ E'‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = |deriv β₁ t| * ‖ContinuousLinearMap.fst ℝ ℝ E'‖ := by
            rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
        _ ≤ (C₁ / a ^ 2) * 1 := mul_le_mul (hderiv1 ha t) hfst (norm_nonneg _) (by positivity)
        _ = C₁ / a ^ 2 := mul_one _
    have h2 : ‖fderiv ℝ χ₂ (t, y)‖ ≤ C₂ / ρ := by
      let A : ℝ × E' →L[ℝ] E' := ρ⁻¹ • ContinuousLinearMap.snd ℝ ℝ E'
      have hA : HasFDerivAt (fun z : ℝ × E' ↦ ρ⁻¹ • (z.2 - c)) A (t, y) :=
        ((ContinuousLinearMap.snd ℝ ℝ E').hasFDerivAt.sub_const c).const_smul ρ⁻¹
      have hb2 : HasFDerivAt β₂ (fderiv ℝ β₂ (ρ⁻¹ • (y - c))) (ρ⁻¹ • (y - c)) :=
        (((spatialBump E').contDiff (n := 1)).differentiable
          one_ne_zero (ρ⁻¹ • (y - c))).hasFDerivAt
      have hcomp2 : HasFDerivAt (β₂ ∘ fun z : ℝ × E' ↦ ρ⁻¹ • (z.2 - c))
          ((fderiv ℝ β₂ (ρ⁻¹ • (y - c))).comp A) (t, y) :=
        hb2.comp (t, y) hA
      rw [show χ₂ = β₂ ∘ fun z : ℝ × E' ↦ ρ⁻¹ • (z.2 - c) from rfl, hcomp2.fderiv]
      have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ E'‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
          rw [one_mul]; exact le_max_right _ _
      have hAn : ‖A‖ ≤ ρ⁻¹ := by
        dsimp [A]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
        exact mul_le_of_le_one_right (inv_nonneg.2 hρ.le) hsnd
      calc ‖(fderiv ℝ β₂ (ρ⁻¹ • (y - c))).comp A‖
          ≤ ‖fderiv ℝ β₂ (ρ⁻¹ • (y - c))‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C₂ * ρ⁻¹ := mul_le_mul (hfderiv2 _) hAn (norm_nonneg _) hC₂.le
        _ = C₂ / ρ := div_eq_mul_inv C₂ ρ |>.symm
    have hdχ_norm : ‖fderiv ℝ χ (t, y)‖ ≤ C * (1 + 1 / ρ) := by
      rw [hdχ.fderiv]
      calc ‖χ₁ (t, y) • fderiv ℝ χ₂ (t, y) + χ₂ (t, y) • fderiv ℝ χ₁ (t, y)‖
          ≤ ‖χ₁ (t, y) • fderiv ℝ χ₂ (t, y)‖ + ‖χ₂ (t, y) • fderiv ℝ χ₁ (t, y)‖ :=
            norm_add_le _ _
        _ = |β₁ t| * ‖fderiv ℝ χ₂ (t, y)‖ + |β₂ (ρ⁻¹ • (y - c))| * ‖fderiv ℝ χ₁ (t, y)‖ := by
            simp [norm_smul, Real.norm_eq_abs, χ₁, χ₂]
        _ ≤ (a⁻¹ * I₀⁻¹) * (C₂ / ρ) + 1 * (C₁ / a ^ 2) := by
            gcongr
            · rwa [abs_of_nonneg hβ₁_nonneg]
            · rwa [abs_of_nonneg hβ₂_nonneg]
        _ = (a⁻¹ * I₀⁻¹ * C₂) / ρ + (C₁ / a ^ 2) := by ring
        _ ≤ C * (1 / ρ) + C * 1 := by
            have hC1_le : C₁ / a ^ 2 ≤ C :=
              ((le_max_left _ _).trans (le_max_right _ _)).trans
                (le_add_of_nonneg_right zero_le_one)
            have hC2_le : a⁻¹ * I₀⁻¹ * C₂ ≤ C :=
              ((le_max_right _ _).trans (le_max_right _ _)).trans
                (le_add_of_nonneg_right zero_le_one)
            have h1' : (a⁻¹ * I₀⁻¹ * C₂) / ρ ≤ C * (1 / ρ) := by
              rw [div_eq_mul_inv, one_div]
              exact mul_le_mul_of_nonneg_right hC2_le (inv_nonneg.2 hρ.le)
            linarith
        _ = C * (1 + 1 / ρ) := by ring
    have hinr : ‖ContinuousLinearMap.inr ℝ ℝ E'‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    calc ‖(ContinuousLinearMap.inr ℝ ℝ E').comp ((fderiv ℝ χ (t, y)).smulRight w)‖
        ≤ ‖ContinuousLinearMap.inr ℝ ℝ E'‖ * ‖(fderiv ℝ χ (t, y)).smulRight w‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖fderiv ℝ χ (t, y)‖ * ‖w‖) := by
          refine mul_le_mul hinr ?_ (norm_nonneg _) zero_le_one
          rw [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ (C * (1 + 1 / ρ)) * ‖w‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right hdχ_norm (norm_nonneg w)
      _ = C * (‖w‖ + ‖w‖ / ρ) := by ring

end SpatialProps

end BumpModel

/-! ### 2. Chart vector fields, $C^1$-closeness, chart-change invariance, and completeness -/

section ChartVectorFields

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Coordinate representation of a vector field `f` in an extended chart `e.extend I`. -/
def chartVecField (e : OpenPartialHomeomorph M H) (f : (x : M) → TangentSpace I x) (z : E) : E :=
  VectorField.mpullback 𝓘(ℝ, E) I (e.extend I).symm f z

/-- Unfolding lemma for `chartVecField`. -/
theorem chartVecField_def (e : OpenPartialHomeomorph M H) (f : (x : M) → TangentSpace I x)
    (z : E) :
    chartVecField e f z = VectorField.mpullback 𝓘(ℝ, E) I (e.extend I).symm f z := by
  unfold chartVecField; rfl

/-- `chartVecField` is linear in subtraction. -/
theorem chartVecField_sub (e : OpenPartialHomeomorph M H)
    (f g : (x : M) → TangentSpace I x) (z : E) :
    chartVecField e (f - g) z = chartVecField e f z - chartVecField e g z := by
  simp only [chartVecField_def, VectorField.mpullback_apply, Pi.sub_apply]
  exact map_sub _ _ _

/-- `chartVecField` is linear in addition. -/
theorem chartVecField_add (e : OpenPartialHomeomorph M H)
    (f g : (x : M) → TangentSpace I x) (z : E) :
    chartVecField e (f + g) z = chartVecField e f z + chartVecField e g z := by
  simp only [chartVecField_def, VectorField.mpullback_apply, Pi.add_apply]
  exact map_add _ _ _

/-- `chartVecField` maps zero to zero. -/
@[simp]
theorem chartVecField_zero (e : OpenPartialHomeomorph M H) (z : E) :
    chartVecField (I := I) e 0 z = 0 := by
  simp only [chartVecField_def, VectorField.mpullback_apply, Pi.zero_apply]
  exact map_zero _

/-- `chartVecField` on `Finset.sum`. -/
theorem chartVecField_sum {κ : Type*} (s : Finset κ) (e : OpenPartialHomeomorph M H)
    (h : κ → (x : M) → TangentSpace I x) (z : E) :
    chartVecField e (∑ k ∈ s, h k) z = ∑ k ∈ s, chartVecField e (h k) z := by
  simp only [chartVecField_def, VectorField.mpullback_apply, Finset.sum_apply]
  exact map_sum _ _ _

variable (I) in
/-- Pushforward of a model-space vector field `w` by a chart `e`, extended by `0` outside
`e.source`. -/
def openChartField (e : OpenPartialHomeomorph M H) (w : E → E) (y : M) : TangentSpace I y :=
  by classical exact if y ∈ e.source then VectorField.mpullback I 𝓘(ℝ, E) (e.extend I) w y else 0

/-- Unfolding lemma for `openChartField`. -/
theorem openChartField_def (e : OpenPartialHomeomorph M H) (w : E → E) (y : M) :
    openChartField I e w y =
      by classical exact if y ∈ e.source then
        VectorField.mpullback I 𝓘(ℝ, E) (e.extend I) w y else 0 := by
  unfold openChartField; rfl

/-- Inside `e.source`, `openChartField I e w` is the pullback along `e.extend I`. -/
theorem openChartField_of_mem {e : OpenPartialHomeomorph M H} {w : E → E} {y : M}
    (hy : y ∈ e.source) :
    openChartField I e w y =
      VectorField.mpullback I 𝓘(ℝ, E) (e.extend I)
        (fun p : E ↦ (w p : TangentSpace 𝓘(ℝ, E) p)) y := by
  classical
  simp [openChartField_def, hy]

/-- Outside `e.source`, `openChartField I e w` vanishes. -/
@[simp]
theorem openChartField_of_notMem {e : OpenPartialHomeomorph M H} {w : E → E} {y : M}
    (hy : y ∉ e.source) :
    openChartField I e w y = 0 := by
  classical
  simp [openChartField_def, hy]

/-- If `w` vanishes outside `K ⊆ (e.extend I).target`, then `openChartField I e w` vanishes
outside `(e.extend I).symm '' K`. -/
theorem openChartField_eq_zero {e : OpenPartialHomeomorph M H} {w : E → E} {K : Set E}
    (hwK : ∀ p ∉ K, w p = 0) {y : M} (hy : y ∉ (e.extend I).symm '' K) :
    openChartField I e w y = 0 := by
  by_cases hs : y ∈ e.source
  · have hK : e.extend I y ∉ K :=
      fun h ↦ hy ⟨_, h, (e.extend I).left_inv (by rwa [e.extend_source])⟩
    rw [openChartField_of_mem hs]
    have h0 : w (e.extend I y) = 0 := hwK _ hK
    change (mfderiv I 𝓘(ℝ, E) (e.extend I) y).inverse
      (w (e.extend I y) : TangentSpace 𝓘(ℝ, E) (e.extend I y)) = 0
    rw [h0]
    exact map_zero _
  · exact openChartField_of_notMem hs

section ChartCalc

omit [ChartedSpace H M] in
private lemma isOpen_extend_target (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (e : OpenPartialHomeomorph M H) :
    IsOpen (e.extend I).target := by
  rw [e.extend_target, I.range_eq_univ, inter_univ]
  exact e.open_target.preimage I.continuous_symm

omit [ChartedSpace H M] in
private lemma extend_target_eq_image (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (e : OpenPartialHomeomorph M H) :
    (e.extend I).target = I '' e.target := by
  rw [e.extend_target, I.image_eq, I.range_eq_univ, inter_univ]

omit [ChartedSpace H M] in
private lemma extend_symm_mem_source {e : OpenPartialHomeomorph M H} {z : E}
    (hz : z ∈ (e.extend I).target) : (e.extend I).symm z ∈ e.source := by
  rw [← e.extend_source (I := I)]
  exact (e.extend I).map_target hz

variable [I.Boundaryless]

private lemma extend_mfderiv_equiv {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) {z : E} (hz : z ∈ (e.extend I).target) :
    ∃ A : TangentSpace 𝓘(ℝ, E) z ≃L[ℝ] TangentSpace I ((e.extend I).symm z),
      (A : TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace I ((e.extend I).symm z)) =
        mfderiv 𝓘(ℝ, E) I (e.extend I).symm z ∧
      (A.symm : TangentSpace I ((e.extend I).symm z) →L[ℝ] TangentSpace 𝓘(ℝ, E) z) =
        mfderiv I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm z) := by
  have hy : (e.extend I).symm z ∈ e.source := extend_symm_mem_source hz
  have hsymm_md : ContMDiffOn 𝓘(ℝ, E) I 1 (e.extend I).symm (e.extend I).target := by
    rw [extend_target_eq_image I e]
    exact contMDiffOn_extend_symm he
  have hmd1 : MDifferentiableAt I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm z) :=
    ((e.contMDiffOn_extend (I := I) he).mdifferentiableOn one_ne_zero _ hy).mdifferentiableAt
      (e.open_source.mem_nhds hy)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, E) I (e.extend I).symm z :=
    (hsymm_md.mdifferentiableOn one_ne_zero _ hz).mdifferentiableAt
      ((isOpen_extend_target I e).mem_nhds hz)
  have hLR : (mfderiv I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm z)).comp
      (mfderiv 𝓘(ℝ, E) I (e.extend I).symm z) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) z) := by
    have hid : id =ᶠ[𝓝 z] (e.extend I) ∘ (e.extend I).symm := by
      filter_upwards [(isOpen_extend_target I e).mem_nhds hz] with w hw
      exact ((e.extend I).right_inv hw).symm
    have hcomp := (hmd1.hasMFDerivAt.comp z hmd2.hasMFDerivAt).congr_of_eventuallyEq hid
    exact hcomp.mfderiv.symm.trans (mfderiv_id (I := 𝓘(ℝ, E)))
  have hmd2' :
      MDifferentiableAt 𝓘(ℝ, E) I (e.extend I).symm (e.extend I ((e.extend I).symm z)) := by
    rwa [(e.extend I).right_inv hz]
  have hRL : (mfderiv 𝓘(ℝ, E) I (e.extend I).symm z).comp
      (mfderiv I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm z)) =
        ContinuousLinearMap.id ℝ (TangentSpace I ((e.extend I).symm z)) := by
    have hid : id =ᶠ[𝓝 ((e.extend I).symm z)] (e.extend I).symm ∘ (e.extend I) := by
      filter_upwards [e.open_source.mem_nhds hy] with w hw
      exact ((e.extend I).left_inv (by rwa [e.extend_source])).symm
    have hcomp := (hmd2'.hasMFDerivAt.comp ((e.extend I).symm z)
      hmd1.hasMFDerivAt).congr_of_eventuallyEq hid
    have hEq := hcomp.mfderiv.symm.trans (mfderiv_id (I := I))
    rwa [(e.extend I).right_inv hz] at hEq
  refine ⟨ContinuousLinearEquiv.equivOfInverse
    (mfderiv 𝓘(ℝ, E) I (e.extend I).symm z)
    (mfderiv I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm z))
    (fun v ↦ congrArg (· v) hLR) (fun v ↦ congrArg (· v) hRL), rfl, rfl⟩

/-- On the target of a `C¹` chart `e`, `chartVecField e f z` equals
`mfderiv I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm z) (f ((e.extend I).symm z))`. -/
theorem chartVecField_eq_mfderiv {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (f : (x : M) → TangentSpace I x) {z : E}
    (hz : z ∈ (e.extend I).target) :
    chartVecField e f z =
      mfderiv I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm z) (f ((e.extend I).symm z)) := by
  obtain ⟨A, hA, hAs⟩ := extend_mfderiv_equiv he hz
  rw [chartVecField_def, VectorField.mpullback_apply, ← hA,
    ContinuousLinearMap.inverse_equiv]
  exact congrArg (· (f ((e.extend I).symm z))) hAs

/-- Reading `openChartField I e w` back in chart `e` recovers `w` on `(e.extend I).target`. -/
theorem chartVecField_openChartField {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (w : E → E) {z : E}
    (hz : z ∈ (e.extend I).target) :
    chartVecField e (openChartField I e w) z = w z := by
  have hy : (e.extend I).symm z ∈ e.source := extend_symm_mem_source hz
  rw [chartVecField_eq_mfderiv he _ hz, openChartField_of_mem hy]
  change (mfderiv I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm z))
    ((mfderiv I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm z)).inverse
      (w (e.extend I ((e.extend I).symm z)))) = w z
  rw [(e.extend I).right_inv hz]
  exact (isInvertible_mfderiv_extend he hy).self_apply_inverse (w z)

variable [IsManifold I 1 M]

/-- `chartVecField e f` is `C^m` on `(e.extend I).target` when `e` is `C^(m+1)` and `f` is `C^m`. -/
theorem contDiffOn_chartVecField [CompleteSpace E] {m : ℕ∞} {n : ℕ∞ω}
    (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) + 1 ≤ n)
    {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M)
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent m (fun y ↦ (⟨y, f y⟩ : TangentBundle I M))) :
    ContDiffOn ℝ m (chartVecField e f) (e.extend I).target := by
  have h1n : (1 : ℕ∞ω) ≤ n := le_trans (by exact_mod_cast hm) (le_self_add.trans hmn)
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le h1n he
  have hsymm_md : ContMDiffOn 𝓘(ℝ, E) I n (e.extend I).symm (e.extend I).target := by
    rw [extend_target_eq_image I e]
    exact contMDiffOn_extend_symm he
  rw [← contMDiffOn_iff_contDiffOn]
  intro z hz
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I n (e.extend I).symm z :=
    (hsymm_md z hz).contMDiffAt ((isOpen_extend_target I e).mem_nhds hz)
  obtain ⟨A, hA, -⟩ := extend_mfderiv_equiv he1 hz
  have hinv : (mfderiv 𝓘(ℝ, E) I (e.extend I).symm z).IsInvertible := ⟨A, hA⟩
  have hpb := ContMDiffAt.mpullback_vectorField_preimage (hf ((e.extend I).symm z))
    hsymm hinv hmn
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp hpb).contDiffWithinAt
    |>.contMDiffWithinAt

/-- `openChartField I e w` is `C^m` on `M` when `w` is `C^m` on `(e.extend I).target` and
vanishes outside a compact subset `K ⊆ (e.extend I).target`. -/
theorem contMDiff_openChartField [CompleteSpace E] [T2Space M] {m : ℕ∞} {n : ℕ∞ω}
    (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) + 1 ≤ n) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) {w : E → E}
    (hw : ContDiffOn ℝ m w (e.extend I).target) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (e.extend I).target) (hwK : ∀ p ∉ K, w p = 0) :
    ContMDiff I I.tangent m (fun y ↦ (⟨y, openChartField I e w y⟩ : TangentBundle I M)) := by
  have h1n : (1 : ℕ∞ω) ≤ n := le_trans (by exact_mod_cast hm) (le_self_add.trans hmn)
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le h1n he
  intro y
  by_cases hy : y ∈ (e.extend I).symm '' K
  · obtain ⟨p, hp, rfl⟩ := hy
    have hs : (e.extend I).symm p ∈ e.source := extend_symm_mem_source (hKt hp)
    have hwp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent m
        (fun z ↦ (⟨z, (w z : TangentSpace 𝓘(ℝ, E) z)⟩ : TangentBundle 𝓘(ℝ, E) E))
        (e.extend I ((e.extend I).symm p)) := by
      rw [(e.extend I).right_inv (hKt hp)]
      exact contMDiffAt_vectorSpace_iff_contDiffAt.2
        ((hw p (hKt hp)).contDiffAt ((isOpen_extend_target I e).mem_nhds (hKt hp)))
    have hext : ContMDiffAt I 𝓘(ℝ, E) n (e.extend I) ((e.extend I).symm p) :=
      ((e.contMDiffOn_extend (I := I) he) _ hs).contMDiffAt (e.open_source.mem_nhds hs)
    have hpb := ContMDiffAt.mpullback_vectorField_preimage hwp hext
      (isInvertible_mfderiv_extend he1 hs) hmn
    refine hpb.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hs] with z hz
    rw [openChartField_of_mem hz]
  · have hcomp : IsCompact ((e.extend I).symm '' K) := by
      have hcont : ContinuousOn (e.extend I).symm (I '' e.target) :=
        (contMDiffOn_extend_symm he1).continuousOn
      exact hK.image_of_continuousOn (hcont.mono (extend_target_eq_image I e ▸ hKt))
    refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _) y).congr_of_eventuallyEq ?_
    filter_upwards [hcomp.isClosed.isOpen_compl.mem_nhds hy] with z hz
    rw [openChartField_eq_zero hwK hz]
    rfl

end ChartCalc

/-! #### Intrinsic $C^1$-closeness and chart-change invariance -/

variable (I) in
/-- Two vector fields `f` and `g` on `M` are `ε`-close in $C^1$ on `S ⊆ M` in chart `e` when
`0 ≤ ε` and on `(e.extend I) '' S` both the chart difference `w_g - w_f` and its Fréchet
derivative have norm at most `ε`. -/
def IsC1CloseOnChart (e : OpenPartialHomeomorph M H) (S : Set M) (ε : ℝ)
    (f g : (x : M) → TangentSpace I x) : Prop :=
  0 ≤ ε ∧ ∀ z ∈ (e.extend I) '' S,
    ‖chartVecField e g z - chartVecField e f z‖ ≤ ε ∧
    ‖fderiv ℝ (fun y ↦ chartVecField e g y - chartVecField e f y) z‖ ≤ ε

/-- Unfolding lemma for `IsC1CloseOnChart`. -/
theorem isC1CloseOnChart_def (e : OpenPartialHomeomorph M H) (S : Set M) (ε : ℝ)
    (f g : (x : M) → TangentSpace I x) :
    IsC1CloseOnChart I e S ε f g ↔
      0 ≤ ε ∧ ∀ z ∈ (e.extend I) '' S,
        ‖chartVecField e g z - chartVecField e f z‖ ≤ ε ∧
        ‖fderiv ℝ (fun y ↦ chartVecField e g y - chartVecField e f y) z‖ ≤ ε :=
  Iff.rfl

/-- Symmetry of `IsC1CloseOnChart`. -/
theorem IsC1CloseOnChart.symm {e : OpenPartialHomeomorph M H} {S : Set M} {ε : ℝ}
    {f g : (x : M) → TangentSpace I x} (h : IsC1CloseOnChart I e S ε f g) :
    IsC1CloseOnChart I e S ε g f := by
  refine ⟨h.1, fun z hz ↦ ?_⟩
  obtain ⟨h0, h1⟩ := h.2 z hz
  refine ⟨?_, ?_⟩
  · simpa only [norm_sub_rev] using h0
  · have hneg : (fun y ↦ chartVecField e f y - chartVecField e g y) =
        -fun y ↦ chartVecField e g y - chartVecField e f y := by
      ext y; simp
    rw [hneg, fderiv_neg, norm_neg]
    exact h1

/-- Monotonicity of `IsC1CloseOnChart` in the radius `ε` and subset `S`. -/
theorem IsC1CloseOnChart.mono {e : OpenPartialHomeomorph M H} {S S' : Set M} {ε ε' : ℝ}
    {f g : (x : M) → TangentSpace I x} (h : IsC1CloseOnChart I e S ε f g)
    (hS : S' ⊆ S) (hε : ε ≤ ε') :
    IsC1CloseOnChart I e S' ε' f g :=
  ⟨h.1.trans hε, fun z hz ↦
    let ⟨h0, h1⟩ := h.2 z (Set.image_mono hS hz)
    ⟨h0.trans hε, h1.trans hε⟩⟩

/-- Reflexivity of `IsC1CloseOnChart` at `ε ≥ 0`. -/
@[simp]
theorem isC1CloseOnChart_self {e : OpenPartialHomeomorph M H} {S : Set M} {ε : ℝ}
    (hε : 0 ≤ ε) (f : (x : M) → TangentSpace I x) :
    IsC1CloseOnChart I e S ε f f :=
  ⟨hε, fun _ _ ↦ by simp [hε]⟩

variable (I) in
/-- Two vector fields `f` and `g` on `M` are `ε`-close in $C^1$ on a finite family of charts and
subsets `(Φ i, K i)` when `0 ≤ ε` and `IsC1CloseOnChart I (Φ i) (K i) ε f g` holds for every
`i`. -/
def IsC1Close {ι : Type*} (Φ : ι → OpenPartialHomeomorph M H) (K : ι → Set M) (ε : ℝ)
    (f g : (x : M) → TangentSpace I x) : Prop :=
  0 ≤ ε ∧ ∀ i, IsC1CloseOnChart I (Φ i) (K i) ε f g

/-- Unfolding lemma for `IsC1Close`. -/
theorem isC1Close_def {ι : Type*} (Φ : ι → OpenPartialHomeomorph M H) (K : ι → Set M) (ε : ℝ)
    (f g : (x : M) → TangentSpace I x) :
    IsC1Close I Φ K ε f g ↔ 0 ≤ ε ∧ ∀ i, IsC1CloseOnChart I (Φ i) (K i) ε f g :=
  Iff.rfl

/-- Reflexivity of `IsC1Close` at `ε ≥ 0`. -/
@[simp]
theorem isC1Close_self {ι : Type*} (Φ : ι → OpenPartialHomeomorph M H) (K : ι → Set M) {ε : ℝ}
    (hε : 0 ≤ ε) (f : (x : M) → TangentSpace I x) :
    IsC1Close I Φ K ε f f :=
  ⟨hε, fun _ ↦ isC1CloseOnChart_self hε f⟩

/-- Monotonicity of `IsC1Close` in `ε`. -/
theorem IsC1Close.mono {ι : Type*} {Φ : ι → OpenPartialHomeomorph M H} {K : ι → Set M}
    {ε ε' : ℝ} {f g : (x : M) → TangentSpace I x} (h : IsC1Close I Φ K ε f g)
    (hε : ε ≤ ε') :
    IsC1Close I Φ K ε' f g :=
  ⟨h.1.trans hε, fun i ↦ (h.2 i).mono Subset.rfl hε⟩

section CoordChangeInvariance

variable [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M] in
/-- Coordinate-change formula for `chartVecField` between two `C²` charts. -/
theorem chartVecField_coordChange_eq
    {e e' : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 2 M)
    (he' : e' ∈ IsManifold.maximalAtlas I 2 M) (h : (x : M) → TangentSpace I x)
    {z' : E} (hz' : z' ∈ (I.extendCoordChange e' e).source) :
    chartVecField e' h z' =
      fderiv ℝ (I.extendCoordChange e e') (I.extendCoordChange e' e z')
        (chartVecField e h (I.extendCoordChange e' e z')) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_cast
  have he1 := IsManifold.maximalAtlas_subset_of_le h12 he
  have he'1 := IsManifold.maximalAtlas_subset_of_le h12 he'
  set τ := I.extendCoordChange e' e
  set σ := I.extendCoordChange e e'
  have hz'_mem : z' ∈ (e'.extend I).target ∧ (e'.extend I).symm z' ∈ e.source := by
    simpa [τ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, e.extend_source]
      using hz'
  have hy : (e'.extend I).symm z' ∈ e'.source := extend_symm_mem_source hz'_mem.1
  have hy_e : (e'.extend I).symm z' ∈ e.source := hz'_mem.2
  have hτz' : τ z' ∈ (e.extend I).target := by
    rw [← e.extend_source (I := I)] at hy_e
    exact (e.extend I).map_source hy_e
  have hsymm_eq : (e.extend I).symm (τ z') = (e'.extend I).symm z' := by
    simp only [τ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply]
    rw [(e.extend I).left_inv (by simpa [e.extend_source] using hy_e)]
  rw [chartVecField_eq_mfderiv he'1 h hz'_mem.1, chartVecField_eq_mfderiv he1 h hτz', hsymm_eq]
  have hcomp : (e'.extend I) =ᶠ[𝓝 ((e'.extend I).symm z')] σ ∘ (e.extend I) := by
    have hmem : e.source ∩ e'.source ∈ 𝓝 ((e'.extend I).symm z') :=
      (e.open_source.inter e'.open_source).mem_nhds ⟨hy_e, hy⟩
    filter_upwards [hmem] with p hp
    simp only [Function.comp_apply, σ, ModelWithCorners.extendCoordChange,
      PartialEquiv.trans_apply, (e.extend I).left_inv (by simpa [e.extend_source] using hp.1)]
  have hσ_diff : DifferentiableAt ℝ σ (τ z') := by
    have hσ_src : τ z' ∈ σ.source := by
      dsimp only [τ, σ]
      rw [← ModelWithCorners.extendCoordChange_symm (I := I), PartialEquiv.symm_source]
      exact τ.map_source hz'
    have hcont : ContDiffOn ℝ 2 σ σ.source := I.contDiffOn_extendCoordChange he he'
    have hopen : IsOpen σ.source := I.isOpen_extendCoordChange_source
    exact ((hcont _ hσ_src).differentiableWithinAt (by norm_num)).differentiableAt
      (hopen.mem_nhds hσ_src)
  have he_diff : MDifferentiableAt I 𝓘(ℝ, E) (e.extend I) ((e'.extend I).symm z') :=
    ((e.contMDiffOn_extend (I := I) he1).mdifferentiableOn one_ne_zero _ hy_e).mdifferentiableAt
      (e.open_source.mem_nhds hy_e)
  have hmf : mfderiv I 𝓘(ℝ, E) (e'.extend I) ((e'.extend I).symm z') =
      (fderiv ℝ σ (τ z')).comp (mfderiv I 𝓘(ℝ, E) (e.extend I) ((e'.extend I).symm z')) := by
    have hτ_eq : e.extend I ((e'.extend I).symm z') = τ z' := rfl
    have hcomp_mf := hσ_diff.mdifferentiableAt.hasMFDerivAt.comp ((e'.extend I).symm z')
      he_diff.hasMFDerivAt
    have hcongr := hcomp_mf.congr_of_eventuallyEq hcomp
    rw [hcongr.mfderiv, hτ_eq, mfderiv_eq_fderiv]
    rfl
  rw [hmf]
  rfl

/-- **Chart-change invariance of $C^1$-closeness on compact overlaps**: if `g` agrees with `f`
outside a compact subset `K₀ ⊆ e.source` and `f, g` are `C¹`, then for any finite family of
`C²` charts `(Φ i, K i)` with compact `K i ⊆ (Φ i).source`, there exists a constant `C > 0`
depending only on `e`, `K₀`, `Φ`, and `K` (not on `f`, `g`, or `ε₁`) such that
`IsC1CloseOnChart I e K₀ ε₁ f g` implies `IsC1Close I Φ K (C * ε₁) f g`. -/
theorem exists_c1Close_of_isC1CloseOnChart
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 2 M)
    {K₀ : Set M} (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ e.source)
    {ι : Type*} [Finite ι]
    (Φ : ι → OpenPartialHomeomorph M H) (hΦ : ∀ i, Φ i ∈ IsManifold.maximalAtlas I 2 M)
    (K : ι → Set M) (hK_comp : ∀ i, IsCompact (K i)) (hK_sub : ∀ i, K i ⊆ (Φ i).source) :
    ∃ C > (0 : ℝ), ∀ (f g : (x : M) → TangentSpace I x),
      ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)) →
      ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)) →
      (∀ y ∉ K₀, g y = f y) →
      ∀ {ε₁ : ℝ}, IsC1CloseOnChart I e K₀ ε₁ f g → IsC1Close I Φ K (C * ε₁) f g := by
  cases nonempty_fintype ι
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_cast
  have h22 : ((1 : ℕ∞) : ℕ∞ω) + 1 ≤ 2 := by norm_cast
  have hΦ1 : ∀ i, Φ i ∈ IsManifold.maximalAtlas I 1 M := fun i ↦
    IsManifold.maximalAtlas_subset_of_le h12 (hΦ i)
  have hCi : ∀ i : ι, ∃ Cᵢ > (0 : ℝ), ∀ (f g : (x : M) → TangentSpace I x),
      ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)) →
      ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)) →
      (∀ y ∉ K₀, g y = f y) →
      ∀ {ε₁ : ℝ}, IsC1CloseOnChart I e K₀ ε₁ f g →
        IsC1CloseOnChart I (Φ i) (K i) (Cᵢ * ε₁) f g := by
    intro i
    set τ := I.extendCoordChange (Φ i) e
    set σ := I.extendCoordChange e (Φ i)
    set U := τ.source
    have hU : IsOpen U := I.isOpen_extendCoordChange_source
    have hσ_c2 : ContDiffOn ℝ 2 σ σ.source := I.contDiffOn_extendCoordChange he (hΦ i)
    have hτ_c2 : ContDiffOn ℝ 2 τ U := I.contDiffOn_extendCoordChange (hΦ i) he
    let L : E → E →L[ℝ] E := fun y ↦ fderiv ℝ σ (τ y)
    have hL_c1 : ContDiffOn ℝ 1 L U := by
      have hσ_fderiv : ContDiffOn ℝ 1 (fderiv ℝ σ) σ.source :=
        hσ_c2.fderiv_of_isOpen I.isOpen_extendCoordChange_source (by norm_cast)
      exact hσ_fderiv.comp (hτ_c2.of_le h12) fun z hz ↦ by
        dsimp only [τ, σ]
        rw [← ModelWithCorners.extendCoordChange_symm (I := I), PartialEquiv.symm_source]
        exact τ.map_source hz
    have hK₀i_comp : IsCompact (K₀ ∩ K i) := hK₀_comp.inter_right (hK_comp i).isClosed
    have hcont_ext : ContinuousOn ((Φ i).extend I) (Φ i).source := by
      simpa only [(Φ i).extend_source] using
        ((Φ i).contMDiffOn_extend (I := I) (hΦ1 i)).continuousOn
    have hCᵢ_comp : IsCompact ((Φ i).extend I '' (K₀ ∩ K i)) :=
      hK₀i_comp.image_of_continuousOn
        (hcont_ext.mono (inter_subset_right.trans (hK_sub i)))
    have hCᵢ_sub : (Φ i).extend I '' (K₀ ∩ K i) ⊆ U := by
      rintro _ ⟨y, ⟨hy0, hyi⟩, rfl⟩
      change (Φ i).extend I y ∈ (I.extendCoordChange (Φ i) e).source
      simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
        PartialEquiv.symm_source, e.extend_source, (Φ i).extend_target]
      refine ⟨?_, ?_⟩
      · have hmem : y ∈ ((Φ i).extend I).source := by
          rw [(Φ i).extend_source]; exact hK_sub i hyi
        simpa [(Φ i).extend_target] using ((Φ i).extend I).map_source hmem
      · change ((Φ i).extend I).symm ((Φ i).extend I y) ∈ e.source
        rw [((Φ i).extend I).left_inv (by rw [(Φ i).extend_source]; exact hK_sub i hyi)]
        exact hK₀_sub hy0
    obtain ⟨B₁, hB₁_nonneg, hB₁⟩ :=
      hL_c1.exists_nonneg_bound_iteratedFDeriv_of_isOpen hU hCᵢ_comp hCᵢ_sub
    obtain ⟨B₂, hB₂_nonneg, hB₂⟩ :=
      (hτ_c2.of_le h12).exists_nonneg_bound_iteratedFDeriv_of_isOpen hU hCᵢ_comp hCᵢ_sub
    have hCᵢ_pos : 0 < max B₁ (B₁ + B₁ * B₂) + 1 :=
      add_pos_of_nonneg_of_pos (le_max_of_le_left hB₁_nonneg) zero_lt_one
    refine ⟨max B₁ (B₁ + B₁ * B₂) + 1, hCᵢ_pos, fun f g hf hg hfg {ε₁} hclose ↦ ?_⟩
    have hε₁ : 0 ≤ ε₁ := hclose.1
    refine ⟨mul_nonneg hCᵢ_pos.le hε₁, fun z' hz' ↦ ?_⟩
    obtain ⟨y, hyK, rfl⟩ := hz'
    have hy_src : y ∈ (Φ i).source := hK_sub i hyK
    by_cases hy0 : y ∈ K₀
    · have hz'_mem : (Φ i).extend I y ∈ (Φ i).extend I '' (K₀ ∩ K i) :=
        ⟨y, ⟨hy0, hyK⟩, rfl⟩
      have hz'_U : (Φ i).extend I y ∈ U := hCᵢ_sub hz'_mem
      have hτy : τ ((Φ i).extend I y) = e.extend I y := by
        simp only [τ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply]
        rw [((Φ i).extend I).left_inv (by rwa [(Φ i).extend_source])]
      have hτy_mem : τ ((Φ i).extend I y) ∈ e.extend I '' K₀ := hτy ▸ ⟨y, hy0, rfl⟩
      obtain ⟨hw_0, hw_1⟩ := hclose.2 (τ ((Φ i).extend I y)) hτy_mem
      have hL_norm : ‖L ((Φ i).extend I y)‖ ≤ B₁ := by
        simpa [norm_iteratedFDeriv_zero] using hB₁ 0 (by norm_num) _ hz'_mem
      have hdL_norm : ‖fderiv ℝ L ((Φ i).extend I y)‖ ≤ B₁ := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact hB₁ 1 le_rfl _ hz'_mem
      have hdτ_norm : ‖fderiv ℝ τ ((Φ i).extend I y)‖ ≤ B₂ := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact hB₂ 1 le_rfl _ hz'_mem
      let wDiff : E → E := fun p ↦ chartVecField e g p - chartVecField e f p
      have hwe_c1 : ContDiffOn ℝ 1 wDiff (e.extend I).target :=
        (contDiffOn_chartVecField le_rfl h22 he hg).sub
          (contDiffOn_chartVecField le_rfl h22 he hf)
      have hτy_tgt : τ ((Φ i).extend I y) ∈ (e.extend I).target := by
        rw [hτy]
        exact (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hK₀_sub hy0)
      have hwe_diff : DifferentiableAt ℝ wDiff (τ ((Φ i).extend I y)) :=
        ((hwe_c1 _ hτy_tgt).differentiableWithinAt one_ne_zero).differentiableAt
          ((isOpen_extend_target I e).mem_nhds hτy_tgt)
      have hτ_diff : DifferentiableAt ℝ τ ((Φ i).extend I y) :=
        (((hτ_c2.of_le h12) _ hz'_U).differentiableWithinAt one_ne_zero).differentiableAt
          (hU.mem_nhds hz'_U)
      have hL_diff : DifferentiableAt ℝ L ((Φ i).extend I y) :=
        ((hL_c1 _ hz'_U).differentiableWithinAt one_ne_zero).differentiableAt (hU.mem_nhds hz'_U)
      have hval_pt : ∀ w ∈ U, chartVecField (Φ i) g w - chartVecField (Φ i) f w =
          L w (wDiff (τ w)) := fun w hw ↦ by
        rw [chartVecField_coordChange_eq he (hΦ i) g hw,
          chartVecField_coordChange_eq he (hΦ i) f hw, ← map_sub]
      have hev :
          (fun w ↦ chartVecField (Φ i) g w - chartVecField (Φ i) f w) =ᶠ[𝓝 ((Φ i).extend I y)]
            fun w ↦ L w (wDiff (τ w)) := by
        filter_upwards [hU.mem_nhds hz'_U] with w hw
        exact hval_pt w hw
      have hcomp_diff : HasFDerivAt (fun w ↦ wDiff (τ w))
          ((fderiv ℝ wDiff (τ ((Φ i).extend I y))).comp
            (fderiv ℝ τ ((Φ i).extend I y))) ((Φ i).extend I y) :=
        hwe_diff.hasFDerivAt.comp ((Φ i).extend I y) hτ_diff.hasFDerivAt
      have hclm := (hL_diff.hasFDerivAt.clm_apply hcomp_diff).congr_of_eventuallyEq hev
      refine ⟨?_, ?_⟩
      · rw [hval_pt _ hz'_U]
        calc ‖L ((Φ i).extend I y) (wDiff (τ ((Φ i).extend I y)))‖
            ≤ ‖L ((Φ i).extend I y)‖ * ‖wDiff (τ ((Φ i).extend I y))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ B₁ * ε₁ := mul_le_mul hL_norm hw_0 (norm_nonneg _) hB₁_nonneg
          _ ≤ (max B₁ (B₁ + B₁ * B₂) + 1) * ε₁ := by
              gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      · rw [hclm.fderiv]
        have h1_term : ‖(fderiv ℝ L ((Φ i).extend I y)).flip
            (wDiff (τ ((Φ i).extend I y)))‖ ≤ B₁ * ε₁ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB₁_nonneg hε₁) fun v ↦ ?_
          calc ‖(fderiv ℝ L ((Φ i).extend I y)).flip (wDiff (τ ((Φ i).extend I y))) v‖
              = ‖fderiv ℝ L ((Φ i).extend I y) v (wDiff (τ ((Φ i).extend I y)))‖ := rfl
            _ ≤ ‖fderiv ℝ L ((Φ i).extend I y)‖ * ‖v‖ * ‖wDiff (τ ((Φ i).extend I y))‖ :=
                (fderiv ℝ L ((Φ i).extend I y)).le_opNorm₂ v _
            _ ≤ B₁ * ‖v‖ * ε₁ := by gcongr
            _ = B₁ * ε₁ * ‖v‖ := by ring
        have h2_term : ‖(L ((Φ i).extend I y)).comp
            ((fderiv ℝ wDiff (τ ((Φ i).extend I y))).comp
              (fderiv ℝ τ ((Φ i).extend I y)))‖ ≤ (B₁ * B₂) * ε₁ := by
          calc _ ≤ ‖L ((Φ i).extend I y)‖ *
                (‖fderiv ℝ wDiff (τ ((Φ i).extend I y))‖ *
                  ‖fderiv ℝ τ ((Φ i).extend I y)‖) :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                    (norm_nonneg _))
            _ ≤ B₁ * (ε₁ * B₂) := by gcongr
            _ = (B₁ * B₂) * ε₁ := by ring
        calc ‖(L ((Φ i).extend I y)).comp _ + (fderiv ℝ L ((Φ i).extend I y)).flip _‖
            ≤ ‖(L ((Φ i).extend I y)).comp _‖ + ‖(fderiv ℝ L ((Φ i).extend I y)).flip _‖ :=
              norm_add_le _ _
          _ ≤ (B₁ * B₂) * ε₁ + B₁ * ε₁ := add_le_add h2_term h1_term
          _ = (B₁ + B₁ * B₂) * ε₁ := by ring
          _ ≤ (max B₁ (B₁ + B₁ * B₂) + 1) * ε₁ :=
              mul_le_mul_of_nonneg_right
                ((le_max_right B₁ (B₁ + B₁ * B₂)).trans (le_add_of_nonneg_right zero_le_one))
                hε₁
    · have hz'_zero :
          (fun w ↦ chartVecField (Φ i) g w - chartVecField (Φ i) f w) =ᶠ[𝓝 ((Φ i).extend I y)]
            fun _ ↦ 0 := by
        have hmem_open : (Φ i).extend I '' ((Φ i).source \ K₀) ∈ 𝓝 ((Φ i).extend I y) := by
          have hsub : (Φ i).extend I '' ((Φ i).source \ K₀) =
              ((Φ i).extend I).target ∩ ((Φ i).extend I).symm ⁻¹' ((Φ i).source \ K₀) := by
            ext w; constructor
            · rintro ⟨p, hp, rfl⟩
              have hp_src : p ∈ ((Φ i).extend I).source := by
                rw [(Φ i).extend_source]; exact hp.1
              refine ⟨((Φ i).extend I).map_source hp_src, ?_⟩
              rwa [mem_preimage, ((Φ i).extend I).left_inv hp_src]
            · rintro ⟨hw_tgt, hw_mem⟩
              exact ⟨((Φ i).extend I).symm w, hw_mem, ((Φ i).extend I).right_inv hw_tgt⟩
          rw [hsub]
          have hopen2 : IsOpen (((Φ i).extend I).target ∩
              ((Φ i).extend I).symm ⁻¹' ((Φ i).source \ K₀)) := by
            have hcont : ContinuousOn ((Φ i).extend I).symm ((Φ i).extend I).target := by
              rw [extend_target_eq_image I (Φ i)]
              exact (contMDiffOn_extend_symm (hΦ1 i)).continuousOn
            exact hcont.isOpen_inter_preimage (isOpen_extend_target I (Φ i))
              ((Φ i).open_source.sdiff hK₀_comp.isClosed)
          refine hopen2.mem_nhds ⟨?_, ?_⟩
          · exact ((Φ i).extend I).map_source (by rwa [(Φ i).extend_source])
          · rw [mem_preimage, ((Φ i).extend I).left_inv (by rwa [(Φ i).extend_source])]
            exact ⟨hy_src, hy0⟩
        filter_upwards [hmem_open] with w hw
        obtain ⟨p, hp, rfl⟩ := hw
        have hgp : g p = f p := hfg p hp.2
        have hpsrc : p ∈ ((Φ i).extend I).source := by rw [(Φ i).extend_source]; exact hp.1
        have hp_tgt : (Φ i).extend I p ∈ ((Φ i).extend I).target :=
          ((Φ i).extend I).map_source hpsrc
        simp only [sub_eq_zero]
        rw [chartVecField_eq_mfderiv (hΦ1 i) g hp_tgt, chartVecField_eq_mfderiv (hΦ1 i) f hp_tgt,
          ((Φ i).extend I).left_inv hpsrc, hgp]
      have h0 : chartVecField (Φ i) g ((Φ i).extend I y) -
          chartVecField (Φ i) f ((Φ i).extend I y) = 0 := hz'_zero.eq_of_nhds
      have h1 : fderiv ℝ (fun w ↦ chartVecField (Φ i) g w - chartVecField (Φ i) f w)
          ((Φ i).extend I y) = 0 := by
        rw [hz'_zero.fderiv_eq, fderiv_const_apply]
      rw [h0, h1, norm_zero, norm_zero]
      exact ⟨mul_nonneg hCᵢ_pos.le hε₁, mul_nonneg hCᵢ_pos.le hε₁⟩
  choose Cᵢ hCᵢ_pos hCᵢ using hCi
  have hC_pos : 0 < ∑ i, Cᵢ i + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hCᵢ_pos i).le) zero_lt_one
  refine ⟨∑ i, Cᵢ i + 1, hC_pos, fun f g hf hg hfg {ε₁} hclose ↦ ?_⟩
  have hε₁ : 0 ≤ ε₁ := hclose.1
  refine ⟨mul_nonneg hC_pos.le hε₁, fun i ↦ ?_⟩
  refine (hCᵢ i f g hf hg hfg hclose).mono Subset.rfl ?_
  have hle : Cᵢ i ≤ ∑ j, Cᵢ j + 1 :=
    (Finset.single_le_sum (fun j _ ↦ (hCᵢ_pos j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  exact mul_le_mul_of_nonneg_right hle hε₁

end CoordChangeInvariance

/-! #### Completeness preservation under compactly supported perturbations -/

section Completeness

variable [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]

/-- If `f` is a complete `C¹` vector field and `g` is a `C¹` vector field agreeing with `f`
outside a compact set `K`, then `g` is also complete. -/
theorem isCompleteVectorField_of_eqOn_of_isCompact
    {f g : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (hg : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f) {K : Set M} (hK : IsCompact K)
    (hfg : ∀ y ∉ K, g y = f y) :
    TauCeti.IsCompleteVectorField g := by
  rw [TauCeti.isCompleteVectorField_iff_maximalIntegralCurveInterval]
  intro x
  set J := maximalIntegralCurveInterval g x
  set γ := maximalIntegralCurve g x
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (hg x)
  have hup : ¬ BddAbove J := fun hbdd ↦ by
    have hb : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0⟩ hbdd
    obtain ⟨a, ha0, hb0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hb
    have hesc := eventually_notMem_nhdsLT_maximalIntegralCurve hg hb hK
    obtain ⟨c, hcb, hc⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hb0).1 hesc
    set t₀ := max 0 c
    have ht₀b : t₀ < sSup J := max_lt hb0 hcb
    obtain ⟨t₁, ht₁_lo, ht₁_hi⟩ := exists_between ht₀b
    have ht₀_neg : t₀ - t₁ < 0 := sub_neg.2 ht₁_lo
    let δ : ℝ → M := γ ∘ (· + t₁)
    have hδ_int : IsMIntegralCurveOn δ f (Ioo (t₀ - t₁) (sSup J - t₁)) := by
      have hγ_g : IsMIntegralCurveOn γ g (Ioo t₀ (sSup J)) :=
        (isMIntegralCurveOn_maximalIntegralCurve hg).mono fun s hs ↦
          hsub ⟨ha0.trans ((le_max_left 0 c).trans_lt hs.1), hs.2⟩
      have hγ_f : IsMIntegralCurveOn γ f (Ioo t₀ (sSup J)) := fun s hs ↦ by
        have hgs := hγ_g s hs
        have hnotK : γ s ∉ K := hc ⟨(le_max_right 0 c).trans_lt hs.1, hs.2⟩
        have heq := hfg (γ s) hnotK
        simpa [heq] using hgs
      convert hγ_f.comp_add t₁ using 1
      ext s; simp [mem_Ioo, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
    have hδ_eq : EqOn δ (TauCeti.globalFlow f hf hfc · (γ t₁)) (Ioo (t₀ - t₁) (sSup J - t₁)) := by
      intro s hs
      have hmax := hδ_int.eqOn_maximalIntegralCurve hf ⟨ht₀_neg, sub_pos.2 ht₁_hi⟩ rfl hs
      change δ s = TauCeti.globalFlow f hf hfc s (γ t₁)
      rw [TauCeti.globalFlow_apply, show γ t₁ = δ 0 by simp [δ], hmax]
    have hlim :
        Tendsto γ (𝓝[<] sSup J) (𝓝 (TauCeti.globalFlow f hf hfc (sSup J - t₁) (γ t₁))) := by
      have hcont : ContinuousAt (fun t ↦ TauCeti.globalFlow f hf hfc (t - t₁) (γ t₁)) (sSup J) :=
        ((TauCeti.globalFlow f hf hfc).continuous (continuous_id.sub continuous_const)
          continuous_const).continuousAt
      refine hcont.continuousWithinAt.tendsto.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀b] with t ht
      have hmem : t - t₁ ∈ Ioo (t₀ - t₁) (sSup J - t₁) :=
        ⟨sub_lt_sub_right ht.1 _, sub_lt_sub_right ht.2 _⟩
      exact (hδ_eq hmem).symm.trans (by simp [δ])
    exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hg hb _ hlim.mapClusterPt
  have hlow : ¬ BddBelow J := fun hbdd ↦ by
    have ha : IsGLB J (sInf J) := isGLB_csInf ⟨0, h0⟩ hbdd
    obtain ⟨b, hb0, ha0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB ha
    have hesc := eventually_notMem_nhdsGT_maximalIntegralCurve hg ha hK
    obtain ⟨c, hac, hc⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ha0).1 hesc
    set t₀ := min 0 c
    have hat₀ : sInf J < t₀ := lt_min ha0 hac
    obtain ⟨t₁, ht₁_lo, ht₁_hi⟩ := exists_between hat₀
    have ht₀_pos : 0 < t₀ - t₁ := sub_pos.2 ht₁_hi
    let δ : ℝ → M := γ ∘ (· + t₁)
    have hδ_int : IsMIntegralCurveOn δ f (Ioo (sInf J - t₁) (t₀ - t₁)) := by
      have hγ_g : IsMIntegralCurveOn γ g (Ioo (sInf J) t₀) :=
        (isMIntegralCurveOn_maximalIntegralCurve hg).mono fun s hs ↦
          hsub ⟨hs.1, hs.2.trans_le ((min_le_left 0 c).trans hb0.le)⟩
      have hγ_f : IsMIntegralCurveOn γ f (Ioo (sInf J) t₀) := fun s hs ↦ by
        have hgs := hγ_g s hs
        have hnotK : γ s ∉ K := hc ⟨hs.1, hs.2.trans_le (min_le_right 0 c)⟩
        have heq := hfg (γ s) hnotK
        simpa [heq] using hgs
      convert hγ_f.comp_add t₁ using 1
      ext s; simp [mem_Ioo, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
    have hδ_eq : EqOn δ (TauCeti.globalFlow f hf hfc · (γ t₁)) (Ioo (sInf J - t₁) (t₀ - t₁)) := by
      intro s hs
      have hmax := hδ_int.eqOn_maximalIntegralCurve hf ⟨sub_neg.2 ht₁_lo, ht₀_pos⟩ rfl hs
      change δ s = TauCeti.globalFlow f hf hfc s (γ t₁)
      rw [TauCeti.globalFlow_apply, show γ t₁ = δ 0 by simp [δ], hmax]
    have hlim :
        Tendsto γ (𝓝[>] sInf J) (𝓝 (TauCeti.globalFlow f hf hfc (sInf J - t₁) (γ t₁))) := by
      have hcont : ContinuousAt (fun t ↦ TauCeti.globalFlow f hf hfc (t - t₁) (γ t₁)) (sInf J) :=
        ((TauCeti.globalFlow f hf hfc).continuous (continuous_id.sub continuous_const)
          continuous_const).continuousAt
      refine hcont.continuousWithinAt.tendsto.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hat₀] with t ht
      have hmem : t - t₁ ∈ Ioo (sInf J - t₁) (t₀ - t₁) :=
        ⟨sub_lt_sub_right ht.1 _, sub_lt_sub_right ht.2 _⟩
      exact (hδ_eq hmem).symm.trans (by simp [δ])
    exact not_mapClusterPt_nhdsGT_maximalIntegralCurve hg ha _ hlim.mapClusterPt
  exact maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow hup hlow

end Completeness

end ChartVectorFields

end Dynamics.ClosingLemma
