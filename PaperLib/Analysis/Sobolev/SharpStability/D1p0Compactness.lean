module

public import PaperLib.Analysis.Sobolev.Duality.Basic
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Functional Analysis, Smooth Cutoffs, and Local Compactness in `D^{1,p}_0`

This module provides the domain-agnostic functional-analytic, measure-theoretic, and local
compactness infrastructure for homogeneous Sobolev spaces `D^{1,p}_0(E)` over a
finite-dimensional real inner product space `E` with an additive Haar measure `μ`:

1. **Kadec--Klee (Radon--Riesz) property and weak lower semicontinuity of the norm**:
   in any uniformly convex real normed space, weak convergence together with convergence of norms
   implies strong convergence (`TauCeti.tendsto_of_tendsto_toWeakSpace_of_tendsto_norm`). Uniform
   convexity and weak sequential compactness of `D^{1,p}_0(Ω)` for `1 < p < ∞` are re-exported
   from `PaperLib.Analysis.Sobolev.Duality.Basic`.
2. **Vague compactness and measure comparisons**:
   uniformly mass-bounded Borel measures on a finite-dimensional real normed space admit vaguely
   convergent subsequences (`TauCeti.exists_subseq_vague_limit_of_mass_le`), absolute continuity
   of Lebesgue integrals (`TauCeti.exists_pos_setIntegral_lt_of_integrable`), and Radon measure
   order testing against compactly supported continuous functions
   (`TauCeti.measure_le_of_forall_integral_compactlySupported_le`).
3. **Smooth compactly supported cutoffs and local Rellich compactness in `D^{1,p}_0`**:
   multiplying `u ∈ D^{1,p}_0(E)` by a smooth compactly supported function `ψ` stays in
   `D^{1,p}_0(E)` with Leibniz gradient `ψ ∇u + u ∇ψ`
   (`TauCeti.D1p0.exists_contDiff_mul_of_hasCompactSupport`), and weak convergence in
   `D^{1,p}_0(E)` implies strong local `L^p` convergence on compact sets and almost-everywhere
   convergence along a subsequence (`TauCeti.D1p0.exists_subseq_local_lp_and_ae_tendsto`).

## Main declarations

* `TauCeti.tendsto_of_tendsto_toWeakSpace_of_tendsto_norm`: Kadec--Klee theorem in uniformly convex
  real normed spaces.
* `TauCeti.norm_le_of_tendsto_toWeakSpace`,
  `TauCeti.norm_le_of_tendsto_toWeakSpace_of_eventually_le`: weak lower semicontinuity of norm.
* `TauCeti.exists_subseq_vague_limit_of_mass_le`, `TauCeti.exists_pos_setIntegral_lt_of_integrable`,
  `TauCeti.measure_le_of_forall_integral_compactlySupported_le`: vague compactness and Radon
  measure helpers.
* `TauCeti.sobolev_exp_props`: algebraic consequences of `pstar⁻¹ + n⁻¹ = p⁻¹`.
* `TauCeti.D1p0.exists_contDiff_mul_of_hasCompactSupport`: smooth compactly supported cutoff
  multiplication and Leibniz rule in `D^{1,p}_0(E)`.
* `TauCeti.D1p0.exists_subseq_local_lp_and_ae_tendsto`: local Rellich compactness and a.e.
  convergence along a subsequence for weakly convergent sequences in `D^{1,p}_0(E)`.
* `TauCeti.D1p0.cutoff_sharpSobolev_le`, `TauCeti.D1p0.compl_cutoff_sharpSobolev_le`: localized
  interior and exterior sharp Sobolev inequalities for `ψ * u` and `(1 - ψ) * u` in `D^{1,p}_0(E)`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient NNReal

namespace TauCeti

/-! ### 1. Kadec--Klee property, `D^{1,p}_0` reflexivity, and vague measure compactness -/

section FunctionalAnalysis

/-- **Kadec--Klee (Radon--Riesz) property**: in a uniformly convex real normed space, weak
convergence together with convergence of norms implies strong (norm) convergence. -/
theorem tendsto_of_tendsto_toWeakSpace_of_tendsto_norm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [UniformConvexSpace X] {u : ℕ → X} {x : X}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hnorm : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 ‖x‖)) :
    Tendsto u atTop (𝓝 x) := by
  by_cases hx : x = 0
  · subst hx
    rw [norm_zero] at hnorm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlsc : LowerSemicontinuous (fun w : WeakSpace ℝ X ↦ ‖(toWeakSpace ℝ X).symm w‖) :=
    (convexOn_univ_norm (E := X)).quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
      continuous_norm.lowerSemicontinuous
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ :=
    exists_forall_closed_ball_dist_add_le_two_mul_sub X (half_pos hε) ‖x‖
  let y : ℕ → X := fun k ↦ (‖x‖ / ‖u k‖) • u k
  have hy_sub : Tendsto (fun k ↦ ‖y k - u k‖) atTop (𝓝 0) := by
    have h1 : ∀ᶠ k in atTop, ‖y k - u k‖ = |‖x‖ - ‖u k‖| := by
      filter_upwards [hnorm.eventually (Ioi_mem_nhds hx_pos)] with k hk
      have hk0 : 0 < ‖u k‖ := hk
      have hsub : y k - u k = (‖x‖ / ‖u k‖ - 1) • u k := by
        dsimp only [y]
        rw [sub_smul, one_smul]
      have hmul : (‖x‖ / ‖u k‖ - 1) * ‖u k‖ = ‖x‖ - ‖u k‖ := by
        rw [sub_mul, div_mul_cancel₀ _ hk0.ne', one_mul]
      calc ‖y k - u k‖ = |‖x‖ / ‖u k‖ - 1| * ‖u k‖ := by rw [hsub, norm_smul, Real.norm_eq_abs]
        _ = |‖x‖ / ‖u k‖ - 1| * |‖u k‖| := by rw [abs_of_pos hk0]
        _ = |(‖x‖ / ‖u k‖ - 1) * ‖u k‖| := (abs_mul _ _).symm
        _ = |‖x‖ - ‖u k‖| := by rw [hmul]
    refine (tendsto_congr' h1).mpr ?_
    have hcont : Continuous (fun t : ℝ ↦ |‖x‖ - t|) := (continuous_const.sub continuous_id).abs
    simpa only [Function.comp_def, sub_self, abs_zero] using
      hcont.continuousAt.tendsto.comp hnorm
  have hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ X (y k)) atTop (𝓝 (toWeakSpace ℝ X x)) := by
    have hdiff : Tendsto (fun k ↦ toWeakSpace ℝ X (y k - u k)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ y k - u k) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hy_sub
      have h1 := ((toWeakSpaceCLM ℝ X).continuous.tendsto 0).comp h0
      simpa only [Function.comp_def, map_zero, toWeakSpaceCLM_eq_toWeakSpace] using h1
    have hadd := hdiff.add hweak
    simp only [zero_add, ← map_add, sub_add_cancel] at hadd
    exact hadd
  have hy_add_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ X (y k + x)) atTop (𝓝 (toWeakSpace ℝ X (x + x))) := by
    simpa only [map_add] using hy_weak.add tendsto_const_nhds
  have h2x_norm : ‖(toWeakSpace ℝ X).symm (toWeakSpace ℝ X (x + x))‖ = 2 * ‖x‖ := by
    rw [LinearEquiv.symm_apply_apply, ← two_smul ℝ x, norm_smul,
      Real.norm_of_nonneg (by positivity)]
  have hlow : ∀ᶠ k in atTop, 2 * ‖x‖ - δ < ‖y k + x‖ := by
    have hopen := hlsc (toWeakSpace ℝ X (x + x)) (2 * ‖x‖ - δ) (by linarith)
    filter_upwards [hy_add_weak.eventually hopen] with k hk
    simpa only [LinearEquiv.symm_apply_apply] using hk
  have hynorm : ∀ᶠ k in atTop, ‖y k‖ = ‖x‖ := by
    filter_upwards [hnorm.eventually (Ioi_mem_nhds hx_pos)] with k hk
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hx_pos.le hk.le), div_mul_cancel₀ _ hk.ne']
  have hysmall : ∀ᶠ k in atTop, ‖y k - u k‖ < ε / 2 :=
    hy_sub.eventually (Iio_mem_nhds (half_pos hε))
  filter_upwards [hlow, hynorm, hysmall] with k hk_low hk_norm hk_small
  have hyx : ‖y k - x‖ < ε / 2 := by
    by_contra hge
    push Not at hge
    have hle := huc hk_norm.le le_rfl hge
    linarith
  rw [dist_eq_norm]
  calc ‖u k - x‖ = ‖(u k - y k) + (y k - x)‖ := by abel_nf
    _ ≤ ‖u k - y k‖ + ‖y k - x‖ := norm_add_le _ _
    _ = ‖y k - u k‖ + ‖y k - x‖ := by rw [norm_sub_rev]
    _ < ε / 2 + ε / 2 := add_lt_add hk_small hyx
    _ = ε := add_halves ε

/-- Weak lower semicontinuity of the norm on a real normed space along a weakly convergent
sequence: if `u k ⇀ x` weakly and `‖u k‖ → L`, then `‖x‖ ≤ L`. -/
theorem norm_le_of_tendsto_toWeakSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℕ → X} {x : X} {L : ℝ}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hlim : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 L)) : ‖x‖ ≤ L := by
  have hlsc : LowerSemicontinuous (fun w : WeakSpace ℝ X ↦ ‖(toWeakSpace ℝ X).symm w‖) :=
    (convexOn_univ_norm (E := X)).quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
      continuous_norm.lowerSemicontinuous
  by_contra hlt
  push Not at hlt
  let c : ℝ := (L + ‖x‖) / 2
  have hc1 : L < c := by dsimp only [c]; linarith
  have hc2 : c < ‖(toWeakSpace ℝ X).symm (toWeakSpace ℝ X x)‖ := by
    rw [LinearEquiv.symm_apply_apply]; dsimp only [c]; linarith
  have h1 : ∀ᶠ k in atTop, c < ‖u k‖ := by
    filter_upwards [hweak.eventually (hlsc _ c hc2)] with k hk
    simpa only [LinearEquiv.symm_apply_apply] using hk
  have h2 : ∀ᶠ k in atTop, ‖u k‖ < c := hlim.eventually (Iio_mem_nhds hc1)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  linarith

/-- Weak lower semicontinuity of the norm along a weakly convergent sequence bounded in norm:
if `u k ⇀ x` weakly and `‖u k‖ ≤ M` eventually, then `‖x‖ ≤ M`. -/
theorem norm_le_of_tendsto_toWeakSpace_of_eventually_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {u : ℕ → X} {x : X} {M : ℝ}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hbound : ∀ᶠ k in atTop, ‖u k‖ ≤ M) : ‖x‖ ≤ M := by
  have hlsc : LowerSemicontinuous (fun w : WeakSpace ℝ X ↦ ‖(toWeakSpace ℝ X).symm w‖) :=
    (convexOn_univ_norm (E := X)).quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
      continuous_norm.lowerSemicontinuous
  by_contra hlt
  push Not at hlt
  let c : ℝ := (M + ‖x‖) / 2
  have hc1 : M < c := by dsimp only [c]; linarith
  have hc2 : c < ‖(toWeakSpace ℝ X).symm (toWeakSpace ℝ X x)‖ := by
    rw [LinearEquiv.symm_apply_apply]; dsimp only [c]; linarith
  have h1 : ∀ᶠ k in atTop, c < ‖u k‖ := by
    filter_upwards [hweak.eventually (hlsc _ c hc2)] with k hk
    simpa only [LinearEquiv.symm_apply_apply] using hk
  obtain ⟨k, hk1, hk2⟩ := (h1.and hbound).exists
  linarith

section VagueCompactness

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Vague sequential compactness for uniformly mass-bounded Borel measures**: any sequence of
Borel measures on a finite-dimensional real normed space `E` with `σ k univ ≤ C` has a
subsequence converging against every compactly supported continuous function to a finite Borel
measure `μ` with `μ univ ≤ C`. -/
theorem exists_subseq_vague_limit_of_mass_le (σ : ℕ → Measure E) (C : ℝ≥0)
    (hmass : ∀ k, σ k univ ≤ (C : ℝ≥0∞)) :
    ∃ (μ : Measure E) (φ : ℕ → ℕ), IsFiniteMeasure μ ∧ μ univ ≤ (C : ℝ≥0∞) ∧ StrictMono φ ∧
      ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x, f x ∂σ (φ k)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let w : E → ℝ≥0 := fun x ↦ ⟨(1 + ‖x‖ ^ 2)⁻¹, by positivity⟩
  have hw_cont : Continuous w :=
    Continuous.subtype_mk
      ((continuous_const.add (continuous_norm.pow 2)).inv₀ fun x ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)).ne') _
  have hw_pos : ∀ x : E, 0 < w x := fun x ↦ by
    change (0 : ℝ) < (1 + ‖x‖ ^ 2)⁻¹
    positivity
  have hw_le_one : ∀ x : E, (w x : ℝ≥0∞) ≤ 1 := fun x ↦ by
    have h1 : (w x : ℝ) ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖x‖])
    exact_mod_cast h1
  have hmass_w : ∀ k, ((σ k).withDensity fun x ↦ (w x : ℝ≥0∞)) univ ≤ (C : ℝ≥0∞) := fun k ↦ by
    rw [withDensity_apply _ MeasurableSet.univ]
    calc ∫⁻ x in univ, (w x : ℝ≥0∞) ∂σ k
        ≤ ∫⁻ _ in univ, (1 : ℝ≥0∞) ∂σ k := setLIntegral_mono' MeasurableSet.univ
            fun x _ ↦ hw_le_one x
      _ = σ k univ := by simp
      _ ≤ (C : ℝ≥0∞) := hmass k
  have htight : IsTightMeasureSet (range fun k ↦ (σ k).withDensity fun x ↦ (w x : ℝ≥0∞)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne C 0 with rfl | hC0
    · refine ⟨∅, isCompact_empty, ?_⟩
      rintro _ ⟨k, rfl⟩
      have h0 : ((σ k).withDensity fun x ↦ (w x : ℝ≥0∞)) univ = 0 :=
        le_antisymm (by simpa using hmass_w k) zero_le
      have hle : ((σ k).withDensity fun x ↦ (w x : ℝ≥0∞)) (∅ᶜ : Set E) ≤
          ((σ k).withDensity fun x ↦ (w x : ℝ≥0∞)) univ := measure_mono (subset_univ _)
      rw [h0] at hle
      exact hle.trans zero_le
    · rcases eq_or_ne ε ⊤ with rfl | hε_top
      · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
      · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
        have hC_pos : 0 < (C : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC0)
        set R : ℝ := Real.sqrt ((C : ℝ) / ε.toReal)
        have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
        refine ⟨closedBall (0 : E) R, isCompact_closedBall 0 R, ?_⟩
        rintro _ ⟨k, rfl⟩
        rw [withDensity_apply _ isClosed_closedBall.measurableSet.compl]
        have hbound : ∀ x ∈ (closedBall (0 : E) R)ᶜ,
            (w x : ℝ≥0∞) ≤ ENNReal.ofReal (ε.toReal / (C : ℝ)) := by
          intro x hx
          rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
          have hsq : (C : ℝ) / ε.toReal < ‖x‖ ^ 2 := by
            have h1 := sq_lt_sq' (by linarith) hx
            rwa [Real.sq_sqrt (by positivity)] at h1
          have hinv : (1 + ‖x‖ ^ 2)⁻¹ ≤ ε.toReal / (C : ℝ) := by
            rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
            linarith
          calc (w x : ℝ≥0∞) = ENNReal.ofReal (1 + ‖x‖ ^ 2)⁻¹ := by
                rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
            _ ≤ ENNReal.ofReal (ε.toReal / (C : ℝ)) := ENNReal.ofReal_le_ofReal hinv
        calc ∫⁻ x in (closedBall (0 : E) R)ᶜ, (w x : ℝ≥0∞) ∂σ k
            ≤ ∫⁻ _ in (closedBall (0 : E) R)ᶜ, ENNReal.ofReal (ε.toReal / (C : ℝ)) ∂σ k :=
              setLIntegral_mono' isClosed_closedBall.measurableSet.compl hbound
          _ = ENNReal.ofReal (ε.toReal / (C : ℝ)) * σ k (closedBall (0 : E) R)ᶜ := by simp
          _ ≤ ENNReal.ofReal (ε.toReal / (C : ℝ)) * (C : ℝ≥0∞) :=
              mul_le_mul_right ((measure_mono (subset_univ _)).trans (hmass k)) _
          _ = ε := by
              rw [← ENNReal.ofReal_coe_nnreal,
                ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hC_pos.ne',
                ENNReal.ofReal_toReal hε_top]
  obtain ⟨μ, φ, hloc, hφ, hlim⟩ :=
    exists_subseq_tendsto_integral_of_withDensity σ w hw_cont hw_pos C hmass_w htight
  have : IsLocallyFiniteMeasure μ := hloc
  have hμ_ball (m : ℕ) : μ (closedBall (0 : E) (m : ℝ)) ≤ (C : ℝ≥0∞) :=
    (isCompact_closedBall (0 : E) (m : ℝ)).measure_le_of_tendsto_integral isOpen_univ
      (subset_univ _) (Eventually.of_forall fun k ↦ hmass (φ k)) hlim
  have hUnion : (⋃ m : ℕ, closedBall (0 : E) (m : ℝ)) = univ := by
    ext x
    simp only [mem_iUnion, mem_closedBall_zero_iff, mem_univ, iff_true]
    exact exists_nat_ge ‖x‖
  have hmono : Monotone (fun m : ℕ ↦ closedBall (0 : E) (m : ℝ)) :=
    fun a b hab ↦ closedBall_subset_closedBall (Nat.cast_le.mpr hab)
  have hμ_univ : μ univ ≤ (C : ℝ≥0∞) := by
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hUnion] at ht
    exact le_of_tendsto ht (Eventually.of_forall hμ_ball)
  exact ⟨μ, φ, ⟨hμ_univ.trans_lt ENNReal.coe_lt_top⟩, hμ_univ, hφ, hlim⟩

/-- Absolute continuity of the Lebesgue integral of a nonnegative integrable function:
for every `ε > 0`, there is `δ > 0` such that `μ A < δ` implies `∫ x in A, g x ∂μ < ε`. -/
theorem exists_pos_setIntegral_lt_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ A : Set Ω, MeasurableSet A → μ A < δ → ∫ x in A, g x ∂μ < ε := by
  let tail : ℕ → Ω → ℝ := fun M x ↦ if (M : ℝ) < g x then g x else 0
  have htail_meas (M : ℕ) : AEStronglyMeasurable (tail M) μ := by
    have hset : MeasurableSet {x : Ω | (M : ℝ) < hg.1.mk g x} :=
      measurableSet_lt measurable_const hg.1.measurable_mk
    refine (hg.1.indicator hset).congr ?_
    filter_upwards [hg.1.ae_eq_mk] with x hx
    by_cases h : (M : ℝ) < hg.1.mk g x
    · simp only [Set.indicator, Set.mem_ofPred_eq, tail, hx, h, ↓reduceIte]
    · simp only [Set.indicator, Set.mem_ofPred_eq, tail, hx, h, ↓reduceIte]
  have htail_bound (M : ℕ) : ∀ᵐ x ∂μ, ‖tail M x‖ ≤ g x :=
    Eventually.of_forall fun x ↦ by
      dsimp only [tail]
      split_ifs
      · rw [Real.norm_of_nonneg (hg0 x)]
      · rw [norm_zero]; exact hg0 x
  have htail_lim : ∀ᵐ x ∂μ, Tendsto (fun M : ℕ ↦ tail M x) atTop (𝓝 0) :=
    Eventually.of_forall fun x ↦ by
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge (g x)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
      have hle : g x ≤ (M : ℝ) := hM₀.trans (Nat.cast_le.mpr hM)
      simp [tail, not_lt.mpr hle]
  have hlim : Tendsto (fun M : ℕ ↦ ∫ x, tail M x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence g htail_meas hg htail_bound htail_lim
  obtain ⟨M, hM⟩ := (hlim.eventually (Iio_mem_nhds (half_pos hε))).exists
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  refine ⟨ENNReal.ofReal (ε / (2 * ((M : ℝ) + 1))), ENNReal.ofReal_pos.mpr (by positivity),
    fun A hA hAδ ↦ ?_⟩
  have hA_fin : μ A ≠ ⊤ := (hAδ.trans ENNReal.ofReal_lt_top).ne
  have hA_real : (μ A).toReal < ε / (2 * ((M : ℝ) + 1)) := by
    have := (ENNReal.toReal_lt_toReal hA_fin ENNReal.ofReal_ne_top).mpr hAδ
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hsplit : ∀ x ∈ A, g x ≤ ((M : ℝ) + 1) + tail M x := fun x _ ↦ by
    dsimp only [tail]
    split_ifs with h
    · linarith
    · linarith
  have hconst_int : IntegrableOn (fun _ : Ω ↦ (M : ℝ) + 1) A μ :=
    integrableOn_const (hs := hA_fin)
  have htail_int : Integrable (tail M) μ :=
    hg.mono' (htail_meas M) (htail_bound M)
  have htail_nonneg : 0 ≤ᵐ[μ] tail M :=
    Eventually.of_forall fun x ↦ by
      dsimp only [tail]
      split_ifs
      · exact hg0 x
      · exact le_rfl
  have hle : ∫ x in A, g x ∂μ ≤
      ((M : ℝ) + 1) * (μ A).toReal + ∫ x, tail M x ∂μ := by
    calc ∫ x in A, g x ∂μ
        ≤ ∫ x in A, (((M : ℝ) + 1) + tail M x) ∂μ :=
          setIntegral_mono_on hg.integrableOn (hconst_int.add htail_int.integrableOn) hA hsplit
      _ = (∫ _ in A, ((M : ℝ) + 1) ∂μ) + ∫ x in A, tail M x ∂μ :=
          integral_add hconst_int htail_int.integrableOn
      _ = ((M : ℝ) + 1) * (μ A).toReal + ∫ x in A, tail M x ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
      _ ≤ ((M : ℝ) + 1) * (μ A).toReal + ∫ x, tail M x ∂μ :=
          add_le_add_right (setIntegral_le_integral htail_int htail_nonneg) _
  have h1 : ((M : ℝ) + 1) * (μ A).toReal < ε / 2 := by
    calc ((M : ℝ) + 1) * (μ A).toReal
        < ((M : ℝ) + 1) * (ε / (2 * ((M : ℝ) + 1))) := mul_lt_mul_of_pos_left hA_real hM1
      _ = ε / 2 := by field_simp [hM1.ne']
  linarith

/-- If two finite Borel measures on a finite-dimensional real normed space satisfy
`∫ φ ∂μ₁ ≤ ∫ φ ∂μ₂` for every nonnegative compactly supported continuous function `φ`,
then `μ₁ ≤ μ₂`. -/
theorem measure_le_of_forall_integral_compactlySupported_le {μ₁ μ₂ : Measure E}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ φ : C_c(E, ℝ), (∀ x, 0 ≤ φ x) → ∫ x, φ x ∂μ₁ ≤ ∫ x, φ x ∂μ₂) :
    μ₁ ≤ μ₂ := by
  have hKU : ∀ {K U : Set E}, IsCompact K → IsOpen U → K ⊆ U → μ₁ K ≤ μ₂ U := by
    intro K U hK hU hKU
    obtain ⟨f, hfK, hfc, hfU, hfr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
    let φ : C_c(E, ℝ) := ⟨f, hfc⟩
    have h1 : μ₁ K ≤ ENNReal.ofReal (∫ x, φ x ∂μ₁) :=
      φ.integrable.measure_le_integral (ae_of_all _ fun x ↦ (hfr x).1)
        fun x hx ↦ (hfK hx).ge
    have h2 : ENNReal.ofReal (∫ x, φ x ∂μ₁) ≤ ENNReal.ofReal (∫ x, φ x ∂μ₂) :=
      ENNReal.ofReal_le_ofReal (h φ fun x ↦ (hfr x).1)
    have h3 : ENNReal.ofReal (∫ x, φ x ∂μ₂) ≤ μ₂ U :=
      integral_le_measure (fun x _ ↦ (hfr x).2) fun x hx ↦
        le_of_eq (image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hfU hmem))
    exact h1.trans (h2.trans h3)
  have hU : ∀ U : Set E, IsOpen U → μ₁ U ≤ μ₂ U := fun U hU_open ↦ by
    rw [hU_open.measure_eq_iSup_isCompact μ₁]
    exact iSup₂_le fun K hKU_sub ↦ iSup_le fun hK ↦ hKU hK hU_open hKU_sub
  refine Measure.le_iff.mpr fun A _ ↦ ?_
  rw [A.measure_eq_iInf_isOpen μ₂]
  exact le_iInf₂ fun U hAU ↦ le_iInf fun hUo ↦ (measure_mono hAU).trans (hU U hUo)

end VagueCompactness

end FunctionalAnalysis

/-! ### 2. Smooth compactly supported cutoffs and local Rellich compactness in `D^{1,p}_0` -/

section D1p0CutoffsAndCompactness

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Algebraic exponent consequences of the critical Sobolev relation
`pstar⁻¹ + (finrank ℝ E)⁻¹ = p⁻¹` with `1 < p` and `pstar ≠ ⊤`. -/
theorem sobolev_exp_props {p pstar : ℝ≥0∞} (hp : 1 < p) (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    p ≠ 0 ∧ p ≠ ⊤ ∧ pstar ≠ 0 ∧ p < pstar ∧ 1 ≤ finrank ℝ E ∧
      1 < p.toReal ∧ p.toReal < pstar.toReal ∧
      (pstar.toReal)⁻¹ + (finrank ℝ E : ℝ)⁻¹ = (p.toReal)⁻¹ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_inv_lt_top : p⁻¹ < ⊤ := by
    rw [ENNReal.inv_lt_top]
    exact zero_lt_one.trans hp
  have hn_inv_lt_top : (finrank ℝ E : ℝ≥0∞)⁻¹ < ⊤ :=
    lt_of_le_of_lt (hexp ▸ le_add_self) hp_inv_lt_top
  have hn_ne_zero : (finrank ℝ E : ℝ≥0∞) ≠ 0 := by
    rwa [ENNReal.inv_lt_top, pos_iff_ne_zero] at hn_inv_lt_top
  have hn_pos : 1 ≤ finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hn_ne_zero)
  have hpstar_inv_pos : 0 < pstar⁻¹ := ENNReal.inv_pos.mpr hpstar
  have hn_inv_pos : 0 < (finrank ℝ E : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hp_inv_pos : 0 < p⁻¹ := hexp ▸ (lt_of_lt_of_le hpstar_inv_pos le_self_add)
  have hp_top : p ≠ ⊤ := by rwa [ENNReal.inv_pos] at hp_inv_pos
  have hpstar_inv_lt_top : pstar⁻¹ < ⊤ := lt_of_le_of_lt (hexp ▸ le_self_add) hp_inv_lt_top
  have hpstar0 : pstar ≠ 0 := by rwa [ENNReal.inv_lt_top, pos_iff_ne_zero] at hpstar_inv_lt_top
  have hpstar_inv_lt : pstar⁻¹ < p⁻¹ := by
    rw [← hexp]
    exact ENNReal.lt_add_right hpstar_inv_lt_top.ne hn_inv_pos.ne'
  have hp_lt_pstar : p < pstar := ENNReal.inv_lt_inv.mp hpstar_inv_lt
  have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hp_lt_pstar_real : p.toReal < pstar.toReal :=
    ENNReal.toReal_strict_mono hpstar hp_lt_pstar
  have hexp_real : (pstar.toReal)⁻¹ + (finrank ℝ E : ℝ)⁻¹ = (p.toReal)⁻¹ := by
    have h := congrArg ENNReal.toReal hexp
    rw [ENNReal.toReal_add hpstar_inv_lt_top.ne hn_inv_lt_top.ne, ENNReal.toReal_inv,
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
    exact h
  exact ⟨hp0, hp_top, hpstar0, hp_lt_pstar, hn_pos, hp_real, hp_lt_pstar_real, hexp_real⟩

omit [mu.IsAddHaarMeasure] in
/-- Pointwise-to-`L^p` bound on `tsupport ψ` for `f • ∇ψ` when `‖∇ψ x‖ ≤ M` (`0 ≤ M`). -/
private theorem eLpNorm_smul_gradient_restrict_le {p : ℝ≥0∞} {f : E → ℝ} {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hfK : AEStronglyMeasurable f (mu.restrict (tsupport ψ)))
    {M : ℝ} (hM0 : 0 ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M) :
    eLpNorm (fun x ↦ f x • ∇ ψ x) p (mu.restrict (tsupport ψ)) ≤
      ENNReal.ofReal M * eLpNorm f p (mu.restrict (tsupport ψ)) := by
  have haesm : AEStronglyMeasurable (fun x ↦ f x • ∇ ψ x) (mu.restrict (tsupport ψ)) :=
    hfK.smul (hψ.continuous_gradient (by simp)).aestronglyMeasurable
  calc eLpNorm (fun x ↦ f x • ∇ ψ x) p (mu.restrict (tsupport ψ))
      ≤ eLpNorm (M • fun x ↦ ‖f x‖) p (mu.restrict (tsupport ψ)) :=
        eLpNorm_mono_ae haesm (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Pi.smul_apply, smul_eq_mul,
            Real.norm_of_nonneg (mul_nonneg hM0 (norm_nonneg _)), mul_comm]
          exact mul_le_mul_of_nonneg_right (hgM x) (norm_nonneg _))
    _ = ENNReal.ofReal M * eLpNorm f p (mu.restrict (tsupport ψ)) := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
        exact congrArg _ (eLpNorm_norm f hfK)

/-- If `f ∈ L^{p*}(mu)` (`p ≤ p*`) and `ψ` is smooth with compact support, then
`f • ∇ψ ∈ L^p(mu)`. -/
private theorem memLp_smul_gradient_of_hasCompactSupport {p pstar : ℝ≥0∞}
    (hp_le : p ≤ pstar) {f : E → ℝ} (hf : MemLp f pstar mu)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ) :
    MemLp (fun x ↦ f x • ∇ ψ x) p mu := by
  obtain ⟨M, hM0, -, hgM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψ_cpt
  set K : Set E := tsupport ψ
  have hK_meas : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
  have hK_cpt : IsCompact K := hψ_cpt
  have : IsFiniteMeasure (mu.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_cpt.measure_lt_top⟩
  have hfK : MemLp f p (mu.restrict K) :=
    (hf.mono_measure Measure.restrict_le_self).mono_exponent hp_le
  rw [memLp_iff]
  have h1 : eLpNorm (fun x ↦ f x • ∇ ψ x) p mu =
      eLpNorm (K.indicator fun x ↦ f x • ∇ ψ x) p mu := by
    refine eLpNorm_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp [hx]
    · have h0 : ∇ ψ x = 0 := by rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
      simp [hx, h0]
  rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hK_meas.nullMeasurableSet]
  exact (eLpNorm_smul_gradient_restrict_le hψ hfK.aestronglyMeasurable hM0 hgM).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfK.eLpNorm_lt_top)

/-- **Smooth compactly supported cutoff multiplication in `D^{1,p}_0(E)`**:
if `ψ : E → ℝ` is smooth with compact support and `u ∈ D^{1,p}_0(E)` (`1 < p < ∞`,
`pstar⁻¹ + n⁻¹ = p⁻¹`, `pstar ≠ ∞`), then `ψ * u` is represented by an element `v ∈ D^{1,p}_0(E)`
with Sobolev embedding `ψ * u` and gradient `ψ • ∇u + u • ∇ψ`. -/
theorem D1p0.exists_contDiff_mul_of_hasCompactSupport {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ) (u : D1p0 mu ⊤ p) :
    ∃ v : D1p0 mu ⊤ p,
      (D1p0.sobolevEmbeddingL hexp v : E → ℝ) =ᵐ[mu.restrict (⊤ : Opens E)]
        (fun x ↦ ψ x * D1p0.sobolevEmbeddingL hexp u x) ∧
      (v : Lp E p (mu.restrict (⊤ : Opens E))) =ᵐ[mu.restrict (⊤ : Opens E)]
        (fun x ↦ ψ x • (u : Lp E p (mu.restrict (⊤ : Opens E))) x +
          D1p0.sobolevEmbeddingL hexp u x • ∇ ψ x) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨hp0, hp_top, hpstar0, hp_lt_pstar, -, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hp hpstar hexp
  -- Bounds on `|ψ|` and `‖∇ψ‖`, and compact support `K := tsupport ψ`.
  obtain ⟨M, hM0, hψM, hgM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψ_cpt
  set K : Set E := tsupport ψ
  have hK_cpt : IsCompact K := hψ_cpt
  have hK_meas : MeasurableSet K := isClosed_tsupport ψ |>.measurableSet
  have hK_fin : mu K ≠ ⊤ := hK_cpt.measure_lt_top.ne
  -- Approximate `u` by test functions `φ_k : 𝓓(⊤, ℝ)`.
  have happrox : ∀ k : ℕ, ∃ φ : 𝓓((⊤ : Opens E), ℝ),
      ‖D1p0.ofTestFunctionₗ mu ⊤ p φ - u‖ < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨φ, hdist⟩ :=
      Metric.denseRange_iff.mp (D1p0.denseRange_ofTestFunctionₗ (mu := mu) (Omega := ⊤) (p := p))
        u (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨φ, by rwa [dist_comm, dist_eq_norm] at hdist⟩
  choose φ hφ_dist using happrox
  have hφ_tend : Tendsto (fun k ↦ D1p0.ofTestFunctionₗ mu ⊤ p (φ k)) atTop (𝓝 u) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact eventually_atTop.mpr ⟨N, fun k hk ↦ by
      rw [dist_eq_norm]
      exact (hφ_dist k).trans_le ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le)⟩
  -- Multiply each test function `φ k` by `ψ`.
  have hmul_exists (k : ℕ) : ∃ Φ : 𝓓((⊤ : Opens E), ℝ),
      (Φ : E → ℝ) = fun x ↦ ψ x * (φ k : E → ℝ) x := by
    obtain ⟨Φ, hΦ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn (hψ.contDiffOn) (φ k)
    exact ⟨Φ, funext fun x ↦ by simpa [smul_eq_mul] using congrFun hΦ x⟩
  choose Φ hΦ using hmul_exists
  -- Check `MemLp` of target value and gradient.
  set f : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp u)
  set g : E → E := ⇑(u : Lp E p (mu.restrict (⊤ : Opens E)))
  have hf_mem : MemLp f pstar (mu.restrict (⊤ : Opens E)) := Lp.memLp _
  have hg_mem : MemLp g p (mu.restrict (⊤ : Opens E)) := Lp.memLp _
  have hψf_mem : MemLp (fun x ↦ ψ x * f x) pstar (mu.restrict (⊤ : Opens E)) :=
    (hf_mem.norm.const_mul M).mono'
      (hψ.continuous.aestronglyMeasurable.mul hf_mem.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hψM x) (abs_nonneg _))
  have hψg_mem : MemLp (fun x ↦ ψ x • g x) p (mu.restrict (⊤ : Opens E)) :=
    (hg_mem.norm.const_mul M).mono'
      (hψ.continuous.aestronglyMeasurable.smul hg_mem.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψM x) (norm_nonneg _))
  have hgradψ_zero : ∀ x, x ∉ K → ∇ ψ x = 0 := fun x hx ↦ by
    rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
  have hfgψ_mem : MemLp (fun x ↦ f x • ∇ ψ x) p (mu.restrict (⊤ : Opens E)) := by
    have hf_mu : MemLp f pstar mu := by
      have h := hf_mem; rwa [Opens.coe_top, Measure.restrict_univ] at h
    have h := memLp_smul_gradient_of_hasCompactSupport hp_lt_pstar.le hf_mu hψ hψ_cpt
    rwa [Opens.coe_top, Measure.restrict_univ]
  -- `L^{p*}` convergence of `Φ k` to `ψ * f`.
  have hφ_emb_tend :
      Tendsto (fun k ↦ D1p0.sobolevEmbeddingL hexp (D1p0.ofTestFunctionₗ mu ⊤ p (φ k)))
        atTop (𝓝 (D1p0.sobolevEmbeddingL hexp u)) :=
    ((D1p0.sobolevEmbeddingL hexp).continuous.tendsto u).comp hφ_tend
  have hφ_pstar : Tendsto (fun k ↦ eLpNorm ((φ k : E → ℝ) - f) pstar (mu.restrict (⊤ : Opens E)))
      atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hφ_emb_tend
    refine h.congr fun k ↦ eLpNorm_congr_ae ?_
    rw [D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp]
    filter_upwards [testFunctionLp_apply_ae (mu := mu) pstar (φ k)] with x hx
    simp [f, hx]
  have hΦ_fun : Tendsto (fun k ↦ eLpNorm ((Φ k : E → ℝ) - fun x ↦ ψ x * f x)
      pstar (mu.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ ENNReal.ofReal M * eLpNorm ((φ k : E → ℝ) - f) pstar
        (mu.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hφ_pstar (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
      fun k ↦ ?_
    have haesm_k : AEStronglyMeasurable ((Φ k : E → ℝ) - fun x ↦ ψ x * f x)
        (mu.restrict (⊤ : Opens E)) :=
      (Φ k).contDiff.continuous.aestronglyMeasurable.sub hψf_mem.aestronglyMeasurable
    calc eLpNorm ((Φ k : E → ℝ) - fun x ↦ ψ x * f x) pstar (mu.restrict (⊤ : Opens E))
        ≤ eLpNorm (M • ((φ k : E → ℝ) - f)) pstar (mu.restrict (⊤ : Opens E)) :=
          eLpNorm_mono_ae haesm_k (Eventually.of_forall fun x ↦ by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hΦ k, ← mul_sub,
              Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
            exact mul_le_mul_of_nonneg_right (hψM x) (abs_nonneg _))
      _ = ENNReal.ofReal M * eLpNorm ((φ k : E → ℝ) - f) pstar (mu.restrict (⊤ : Opens E)) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
  -- `L^p` convergence of `∇(Φ k)` to `ψ • g + f • ∇ψ`.
  have hφ_grad : Tendsto (fun k ↦ eLpNorm (∇ (φ k : E → ℝ) - g) p (mu.restrict (⊤ : Opens E)))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ (D1p0.ofTestFunctionₗ mu ⊤ p (φ k) :
        Lp E p (mu.restrict (⊤ : Opens E)))) atTop (𝓝 (u : Lp E p (mu.restrict (⊤ : Opens E)))) :=
      (continuous_subtype_val.tendsto u).comp hφ_tend
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hsub
    refine h.congr fun k ↦ eLpNorm_congr_ae ?_
    rw [D1p0.coe_ofTestFunctionₗ]
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) p (φ k)] with x hx
    simp [g, hx]
  have hgradΦ_eq (k : ℕ) (x : E) :
      ∇ (Φ k : E → ℝ) x = ψ x • ∇ (φ k : E → ℝ) x + (φ k : E → ℝ) x • ∇ ψ x := by
    rw [hΦ k]
    have hd1 : DifferentiableAt ℝ ψ x := (hψ.differentiable (by simp)) x
    have hd2 : DifferentiableAt ℝ (φ k : E → ℝ) x := ((φ k).contDiff.differentiable (by simp)) x
    have hf1 := hd1.hasGradientAt.hasFDerivAt
    have hf2 := hd2.hasGradientAt.hasFDerivAt
    have hprod : HasFDerivAt (fun y ↦ ψ y * (φ k : E → ℝ) y)
        (toDual ℝ E (ψ x • ∇ (φ k : E → ℝ) x + (φ k : E → ℝ) x • ∇ ψ x)) x := by
      have h0 := hf1.mul hf2
      convert h0 using 1
      ext v
      simp [map_add, map_smul, smul_eq_mul]
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hprod.hasGradientAt.gradient
  have hterm1 : Tendsto (fun k ↦ eLpNorm (fun x ↦ ψ x • (∇ (φ k : E → ℝ) x - g x))
      p (mu.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ ENNReal.ofReal M * eLpNorm (∇ (φ k : E → ℝ) - g) p
        (mu.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hφ_grad (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
      fun k ↦ ?_
    have haesm1 : AEStronglyMeasurable (fun x ↦ ψ x • (∇ (φ k : E → ℝ) x - g x))
        (mu.restrict (⊤ : Opens E)) :=
      hψ.continuous.aestronglyMeasurable.smul
        (((φ k).contDiff.continuous_gradient (by simp)).aestronglyMeasurable.sub
          hg_mem.aestronglyMeasurable)
    calc eLpNorm (fun x ↦ ψ x • (∇ (φ k : E → ℝ) x - g x)) p (mu.restrict (⊤ : Opens E))
        ≤ eLpNorm (M • (∇ (φ k : E → ℝ) - g)) p (mu.restrict (⊤ : Opens E)) :=
          eLpNorm_mono_ae haesm1 (Eventually.of_forall fun x ↦ by
            simp only [Pi.smul_apply, Pi.sub_apply, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hM0]
            exact mul_le_mul_of_nonneg_right (hψM x) (norm_nonneg _))
      _ = ENNReal.ofReal M * eLpNorm (∇ (φ k : E → ℝ) - g) p (mu.restrict (⊤ : Opens E)) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
  have hterm2 : Tendsto (fun k ↦ eLpNorm (fun x ↦ ((φ k : E → ℝ) x - f x) • ∇ ψ x)
      p (mu.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
    set C_K : ℝ≥0∞ := ENNReal.ofReal M * (mu K) ^ (1 / p.toReal - 1 / pstar.toReal)
    have hCK_top : C_K ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le
          (zero_lt_one.trans hp_real) hp_lt_pstar_real.le)) hK_fin)
    have hmul : Tendsto (fun k ↦ C_K * eLpNorm ((φ k : E → ℝ) - f) pstar
        (mu.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hφ_pstar (Or.inr hCK_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
      fun k ↦ ?_
    rw [Opens.coe_top, Measure.restrict_univ]
    have h1 : eLpNorm (fun x ↦ ((φ k : E → ℝ) x - f x) • ∇ ψ x) p mu =
        eLpNorm (K.indicator (fun x ↦ ((φ k : E → ℝ) x - f x) • ∇ ψ x)) p mu := by
      refine eLpNorm_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, hgradψ_zero x hx]
    rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hK_meas.nullMeasurableSet]
    have haesm_diff : AEStronglyMeasurable ((φ k : E → ℝ) - f) (mu.restrict K) :=
      ((φ k).contDiff.continuous.aestronglyMeasurable.sub hf_mem.aestronglyMeasurable).mono_measure
        (by rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)
    calc eLpNorm (fun x ↦ ((φ k : E → ℝ) x - f x) • ∇ ψ x) p (mu.restrict K)
        ≤ ENNReal.ofReal M * eLpNorm ((φ k : E → ℝ) - f) p (mu.restrict K) :=
          eLpNorm_smul_gradient_restrict_le hψ haesm_diff hM0 hgM
      _ ≤ ENNReal.ofReal M * (eLpNorm ((φ k : E → ℝ) - f) pstar (mu.restrict K) *
            (mu.restrict K univ) ^ (1 / p.toReal - 1 / pstar.toReal)) := by
          gcongr
          exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_lt_pstar.le haesm_diff
      _ ≤ C_K * eLpNorm ((φ k : E → ℝ) - f) pstar mu := by
          rw [Measure.restrict_apply_univ]
          dsimp only [C_K]
          rw [mul_left_comm, mul_comm (eLpNorm _ _ (mu.restrict K))]
          gcongr
          exact Measure.restrict_le_self
  have hΦ_grad : Tendsto (fun k ↦ eLpNorm (∇ (Φ k : E → ℝ) - fun x ↦ ψ x • g x + f x • ∇ ψ x)
      p (mu.restrict (⊤ : Opens E))) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦
        eLpNorm (fun x ↦ ψ x • (∇ (φ k : E → ℝ) x - g x)) p (mu.restrict (⊤ : Opens E)) +
        eLpNorm (fun x ↦ ((φ k : E → ℝ) x - f x) • ∇ ψ x) p (mu.restrict (⊤ : Opens E)))
        atTop (𝓝 0) := by
      simpa using hterm1.add hterm2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
      fun k ↦ ?_
    have hsplit : (∇ (Φ k : E → ℝ) - fun x ↦ ψ x • g x + f x • ∇ ψ x) =
        (fun x ↦ ψ x • (∇ (φ k : E → ℝ) x - g x)) +
        (fun x ↦ ((φ k : E → ℝ) x - f x) • ∇ ψ x) := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, hgradΦ_eq k x, smul_sub, sub_smul]
      abel
    rw [hsplit]
    exact eLpNorm_add_le Fact.out
  exact D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto hpstar hexp hψf_mem
    (hψg_mem.add hfgψ_mem) Φ hΦ_fun hΦ_grad

/-- Restriction of `D^{1,p}_0(E)` to a bounded open set `Ω` as a continuous linear map into
`W^{1,p}(Ω)`, via Hölder's inequality for the value component. -/
private def D1p0.toW1pL {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (Omega : Opens E) (hOmega : IsBounded (Omega : Set E)) :
    D1p0 mu ⊤ p →L[ℝ] W1p mu Omega p :=
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  let _ : IsFiniteMeasure (mu.restrict (Omega : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hOmega.measure_lt_top⟩
  have hprops := sobolev_exp_props (E := E) hp hpstar hexp
  have hp_le : p ≤ pstar := hprops.2.2.2.1.le
  have hmem_val (u : D1p0 mu ⊤ p) :
      MemLp (D1p0.sobolevEmbeddingL hexp u) p (mu.restrict (Omega : Set E)) :=
    ((Lp.memLp (D1p0.sobolevEmbeddingL hexp u)).mono_measure (by
      rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)).mono_exponent
      hp_le
  have hmem_grad (u : D1p0 mu ⊤ p) :
      MemLp (u : Lp E p (mu.restrict (⊤ : Opens E))) p (mu.restrict (Omega : Set E)) :=
    (Lp.memLp (u : Lp E p (mu.restrict (⊤ : Opens E)))).mono_measure (by
      rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)
  have hweak (u : D1p0 mu ⊤ p) :
      HasWeakFDerivOn mu Omega ((hmem_val u).toLp _)
        (fun x ↦ innerSL ℝ (((hmem_grad u).toLp _) x)) := by
    have h0 := (D1p0.hasWeakFDerivOn_sobolevEmbeddingL hpstar hexp u).mono (le_top : Omega ≤ ⊤)
    refine (h0.congr_ae (hmem_val u).coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [(hmem_grad u).coeFn_toLp] with x hx
    rw [hx]
  let f : D1p0 mu ⊤ p →ₗ[ℝ] W1p mu Omega p :=
    { toFun := fun u ↦ W1p.mk ((hmem_val u).toLp _) ((hmem_grad u).toLp _) (hweak u)
      map_add' := fun u₁ u₂ ↦ by
        apply W1p.ext_value
        apply Lp.ext
        let w₁ := W1p.mk ((hmem_val u₁).toLp _) ((hmem_grad u₁).toLp _) (hweak u₁)
        let w₂ := W1p.mk ((hmem_val u₂).toLp _) ((hmem_grad u₂).toLp _) (hweak u₂)
        filter_upwards [W1p.value_add_ae w₁ w₂,
          (hmem_val (u₁ + u₂)).coeFn_toLp, (hmem_val u₁).coeFn_toLp, (hmem_val u₂).coeFn_toLp,
          (Lp.coeFn_add (D1p0.sobolevEmbeddingL hexp u₁)
            (D1p0.sobolevEmbeddingL hexp u₂)).filter_mono (ae_mono (by
              rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self))]
          with x hv h12 h1 h2 hadd
        simp only [w₁, w₂, W1p.value_mk, map_add] at hv h12 ⊢
        rw [hv, h12, Pi.add_apply, h1, h2, hadd, Pi.add_apply]
      map_smul' := fun c u ↦ by
        apply W1p.ext_value
        apply Lp.ext
        let w := W1p.mk ((hmem_val u).toLp _) ((hmem_grad u).toLp _) (hweak u)
        filter_upwards [W1p.value_smul_ae c w,
          (hmem_val (c • u)).coeFn_toLp, (hmem_val u).coeFn_toLp,
          (Lp.coeFn_smul c (D1p0.sobolevEmbeddingL hexp u)).filter_mono (ae_mono (by
            rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self))]
          with x hv hcu hu hsm
        simp only [w, W1p.value_mk, map_smul, RingHom.id_apply] at hv hcu ⊢
        rw [hv, hcu, Pi.smul_apply, hu, hsm, Pi.smul_apply] }
  let C_val : ℝ :=
    (mu Omega).toReal ^ (1 / p.toReal - 1 / pstar.toReal) *
      ‖D1p0.sobolevEmbeddingL (mu := mu) (Omega := ⊤) (p := p) hexp‖
  f.mkContinuous (C_val + 1) fun u ↦ by
    have hval_le : ‖W1p.value (f u)‖ ≤ C_val * ‖u‖ := by
      have hval_eq : W1p.value (f u) = (hmem_val u).toLp _ := W1p.value_mk _ _ _
      rw [hval_eq, Lp.norm_toLp]
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_le (hmem_val u).aestronglyMeasurable
      have hres_ne : eLpNorm (D1p0.sobolevEmbeddingL hexp u) pstar
          (mu.restrict (Omega : Set E)) ≠ ⊤ :=
        ((Lp.memLp (D1p0.sobolevEmbeddingL hexp u)).mono_measure (by
          rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)).eLpNorm_ne_top
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top hres_ne
          (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le
            (zero_lt_one.trans hprops.2.2.2.2.2.1) hprops.2.2.2.2.2.2.1.le))
            (by rw [Measure.restrict_apply_univ]; exact hOmega.measure_lt_top.ne))) h1
      rw [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow] at h2
      have h3 : (eLpNorm (D1p0.sobolevEmbeddingL hexp u) pstar
          (mu.restrict (Omega : Set E))).toReal ≤ ‖D1p0.sobolevEmbeddingL hexp u‖ := by
        rw [Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ (by
          rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self))
      have h4 := (D1p0.sobolevEmbeddingL (mu := mu) (Omega := ⊤) (p := p) hexp).le_opNorm u
      have hmu_nonneg : 0 ≤ (mu Omega).toReal ^ (1 / p.toReal - 1 / pstar.toReal) :=
        Real.rpow_nonneg ENNReal.toReal_nonneg _
      calc (eLpNorm (D1p0.sobolevEmbeddingL hexp u) p (mu.restrict (Omega : Set E))).toReal
          ≤ (eLpNorm (D1p0.sobolevEmbeddingL hexp u) pstar (mu.restrict (Omega : Set E))).toReal *
              (mu Omega).toReal ^ (1 / p.toReal - 1 / pstar.toReal) := h2
        _ ≤ (‖D1p0.sobolevEmbeddingL hexp‖ * ‖u‖) *
              (mu Omega).toReal ^ (1 / p.toReal - 1 / pstar.toReal) :=
            mul_le_mul_of_nonneg_right (h3.trans h4) hmu_nonneg
        _ = C_val * ‖u‖ := by dsimp only [C_val]; ring
    have hgrad_le : ‖W1p.gradient (f u)‖ ≤ ‖u‖ := by
      have hgrad_eq : W1p.gradient (f u) = (hmem_grad u).toLp _ := W1p.gradient_mk _ _ _
      rw [hgrad_eq, Lp.norm_toLp, ← Submodule.norm_coe, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ (by
        rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self))
    have hnorm := W1p.norm_le_norm_value_add_norm_gradient (f u)
    linarith

private theorem D1p0.value_toW1pL_ae {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (Omega : Opens E) (hOmega : IsBounded (Omega : Set E)) (u : D1p0 mu ⊤ p) :
    (W1p.value (D1p0.toW1pL hp hpstar hexp Omega hOmega u) : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)]
      (D1p0.sobolevEmbeddingL hexp u : E → ℝ) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  dsimp only [D1p0.toW1pL]
  rw [LinearMap.mkContinuous_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [W1p.value_mk]
  exact MemLp.coeFn_toLp _

/-- If `v_k ⇀ v` weakly in `D^{1,p}_0(E)`, then `sobolevEmbeddingL (v_k) → sobolevEmbeddingL v`
strongly in `L^p(K)` on every compact set `K ⊆ E`, and a subsequence converges `mu`-a.e. -/
theorem D1p0.exists_subseq_local_lp_and_ae_tendsto {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {v : ℕ → D1p0 mu ⊤ p} {v₀ : D1p0 mu ⊤ p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (D1p0 mu ⊤ p) (v k))
      atTop (𝓝 (toWeakSpace ℝ (D1p0 mu ⊤ p) v₀))) :
    (∀ K : Set E, IsCompact K →
      Tendsto (fun k ↦ eLpNorm ((D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) -
        (D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ)) p (mu.restrict K)) atTop (𝓝 0)) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂mu,
      Tendsto (fun k ↦ (D1p0.sobolevEmbeddingL hexp (v (φ k)) : E → ℝ) x)
        atTop (𝓝 ((D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ) x))) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨hp0, hp_top, -, -, -, hp_real, -, -⟩ := sobolev_exp_props (E := E) hp hpstar hexp
  have hball_tend : ∀ m : ℕ,
      Tendsto (fun k ↦ eLpNorm ((D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) -
        (D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ)) p (mu.restrict (ball (0 : E) ((m : ℝ) + 1))))
        atTop (𝓝 0) := by
    intro m
    let V : Opens E := ⟨ball (0 : E) ((m : ℝ) + 1), isOpen_ball⟩
    let Ω : Opens E := ⟨ball (0 : E) ((m : ℝ) + 2), isOpen_ball⟩
    have hV_cl : closure (V : Set E) ⊆ (Ω : Set E) := by
      refine closure_minimal (ball_subset_closedBall) isClosed_closedBall |>.trans ?_
      exact closedBall_subset_ball (by linarith)
    have hV_cpt : IsCompact (closure (V : Set E)) :=
      (isCompact_closedBall (0 : E) ((m : ℝ) + 1)).of_isClosed_subset isClosed_closure
        (closure_minimal ball_subset_closedBall isClosed_closedBall)
    have hVΩ : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hV_cl)
    let T : D1p0 mu ⊤ p →L[ℝ] Lp ℝ p (mu.restrict (V : Set E)) :=
      ((W1p.valueL (mu := mu) (Omega := V) (p := p)).comp (W1p.restrictL hVΩ)).comp
        (D1p0.toW1pL hp hpstar hexp Ω isBounded_ball)
    have hT_cpt : IsCompactOperator T :=
      (W1p.isCompactOperator_valueL_restrictL hV_cpt hV_cl).comp_clm _
    have hT_tend : Tendsto (fun k ↦ T (v k)) atTop (𝓝 (T v₀)) :=
      ContinuousLinearMap.isDunfordPettis_def.mp hT_cpt.isDunfordPettis hweak
    have hT_coe (u : D1p0 mu ⊤ p) :
        (T u : E → ℝ) =ᵐ[mu.restrict (V : Set E)] (D1p0.sobolevEmbeddingL hexp u : E → ℝ) := by
      have h0 : T u =
          W1p.value (W1p.restrictL hVΩ (D1p0.toW1pL hp hpstar hexp Ω isBounded_ball u)) := by
        simp only [T, ContinuousLinearMap.comp_apply, W1p.valueL_apply]
      rw [h0]
      have h1 := W1p.value_restrictL_ae hVΩ (D1p0.toW1pL hp hpstar hexp Ω isBounded_ball u)
      have h2 := D1p0.value_toW1pL_ae hp hpstar hexp Ω isBounded_ball u
      exact h1.trans (h2.filter_mono (ae_mono (Measure.restrict_mono_set mu hVΩ)))
    have h_eLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k ↦ T (v k)) (T v₀)).mp hT_tend
    refine h_eLp.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [hT_coe (v k), hT_coe v₀] with x hx1 hx2
    simp [hx1, hx2]
  have hK_tend : ∀ K : Set E, IsCompact K →
      Tendsto (fun k ↦ eLpNorm ((D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) -
        (D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ)) p (mu.restrict K)) atTop (𝓝 0) := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E)
    obtain ⟨m, hm⟩ := exists_nat_ge R
    have hKm : K ⊆ ball (0 : E) ((m : ℝ) + 1) :=
      hR.trans (ball_subset_ball (by linarith))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hball_tend m)
      (fun _ ↦ zero_le) fun k ↦ eLpNorm_mono_measure _ (Measure.restrict_mono hKm le_rfl)
  refine ⟨hK_tend, ?_⟩
  -- Extract a subsequence `φ` with `eLpNorm (f (φ k) - f₀) p (ball 0 (k + 1)) < 2⁻¹ ^ k`.
  have hstep : ∀ (k n : ℕ), ∃ m > n,
      eLpNorm ((D1p0.sobolevEmbeddingL hexp (v m) : E → ℝ) -
        (D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ)) p (mu.restrict (ball (0 : E) ((k : ℝ) + 1))) <
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := fun k n ↦ by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hball_tend k).eventually (Iio_mem_nhds hpos))
    exact ⟨max (n + 1) N, by omega, hN _ (le_max_right _ _)⟩
  let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose fun k prev ↦ (hstep (k + 1) prev).choose
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep (k + 1) (φ k)).choose_spec.1
  have hφ_bound (k : ℕ) :
      eLpNorm ((D1p0.sobolevEmbeddingL hexp (v (φ k)) : E → ℝ) -
        (D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ)) p (mu.restrict (ball (0 : E) ((k : ℝ) + 1))) <
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
    cases k with
    | zero => exact (hstep 0 0).choose_spec.2
    | succ k => exact (hstep (k + 1) (φ k)).choose_spec.2
  -- On each ball `B(0, m + 1)`, `∑' k, ∫_{B} |f (φ (k + m)) - f₀|^p < ∞`, hence a.e. convergence.
  have hae_ball (m : ℕ) : ∀ᵐ x ∂(mu.restrict (ball (0 : E) ((m : ℝ) + 1))),
      Tendsto (fun k ↦ (D1p0.sobolevEmbeddingL hexp (v (φ k)) : E → ℝ) x)
        atTop (𝓝 ((D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ) x)) := by
    let g_k : ℕ → E → ℝ≥0∞ := fun k x ↦
      ‖(D1p0.sobolevEmbeddingL hexp (v (φ (k + m))) : E → ℝ) x -
        (D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ) x‖ₑ ^ p.toReal
    have haesm_diff (k : ℕ) : AEStronglyMeasurable
        ((D1p0.sobolevEmbeddingL hexp (v (φ (k + m))) : E → ℝ) -
          (D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ))
        (mu.restrict (ball (0 : E) ((m : ℝ) + 1))) :=
      ((Lp.aestronglyMeasurable (D1p0.sobolevEmbeddingL hexp (v (φ (k + m))))).sub
        (Lp.aestronglyMeasurable (D1p0.sobolevEmbeddingL hexp v₀))).mono_measure
        (by rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)
    have hg_meas (k : ℕ) : AEMeasurable (g_k k) (mu.restrict (ball (0 : E) ((m : ℝ) + 1))) :=
      (haesm_diff k).eNorm.pow_const p.toReal
    have hlint_lt : ∫⁻ x, (∑' k : ℕ, g_k k x) ∂(mu.restrict (ball (0 : E) ((m : ℝ) + 1))) < ⊤ := by
      rw [lintegral_tsum hg_meas]
      have hterm (k : ℕ) :
          ∫⁻ x, g_k k x ∂(mu.restrict (ball (0 : E) ((m : ℝ) + 1))) ≤
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
        have hsub : ball (0 : E) ((m : ℝ) + 1) ⊆ ball (0 : E) (((k + m : ℕ) : ℝ) + 1) :=
          ball_subset_ball (by gcongr; exact_mod_cast Nat.le_add_left m k)
        have hle1 : eLpNorm ((D1p0.sobolevEmbeddingL hexp (v (φ (k + m))) : E → ℝ) -
            (D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ)) p (mu.restrict (ball (0 : E) ((m : ℝ) + 1))) ≤
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + m)) :=
          (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (hφ_bound (k + m)).le
        have hpow := ENNReal.rpow_le_rpow hle1 (zero_le_one.trans hp_real.le)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (haesm_diff k), ← ENNReal.rpow_mul,
          one_div_mul_cancel (zero_lt_one.trans hp_real).ne', ENNReal.rpow_one] at hpow
        have hr1 : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + m)) ^ p.toReal ≤
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + m))
            (zero_le_one.trans hp_real.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ((2 : ℝ)⁻¹ ^ (k + m)) ^ p.toReal
              ≤ (2 : ℝ)⁻¹ ^ (k + m) := Real.rpow_le_self_of_le_one (by positivity)
                (pow_le_one₀ (by positivity) (by norm_num)) hp_real.le
            _ ≤ (2 : ℝ)⁻¹ ^ k := pow_le_pow_of_le_one (by positivity) (by norm_num)
                (Nat.le_add_right k m)
        exact hpow.trans hr1
      calc (∑' k : ℕ, ∫⁻ x, g_k k x ∂(mu.restrict (ball (0 : E) ((m : ℝ) + 1))))
          ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := tsum_le_tsum hterm
        _ < ⊤ := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              (summable_geometric_of_lt_one (by positivity) (by norm_num))]
            exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hg_meas) hlint_lt.ne] with x hx
    have h0 : Tendsto (fun k ↦ g_k k x) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    have h0' : Tendsto (fun k ↦ (g_k k x) ^ (1 / p.toReal)) atTop (𝓝 0) := by
      have hcont := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp h0
      simpa only [Function.comp_def,
        ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / p.toReal)] using hcont
    have hdist : Tendsto (fun k ↦ ‖(D1p0.sobolevEmbeddingL hexp (v (φ (k + m))) : E → ℝ) x -
        (D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ) x‖ₑ) atTop (𝓝 0) := by
      refine h0'.congr fun k ↦ ?_
      dsimp only [g_k]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (zero_lt_one.trans hp_real).ne', ENNReal.rpow_one]
    have hshift : Tendsto (fun k ↦ (D1p0.sobolevEmbeddingL hexp (v (φ (k + m))) : E → ℝ) x)
        atTop (𝓝 ((D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ) x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have htoReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hdist
      simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_eNorm] using htoReal
    exact (tendsto_add_atTop_iff_nat m).mp hshift
  refine ⟨φ, hφ_strict, ?_⟩
  have hUnion : (⋃ m : ℕ, ball (0 : E) ((m : ℝ) + 1)) = univ := by
    ext x
    simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact ⟨m, by linarith⟩
  have h_ae : ∀ᵐ x ∂(mu.restrict (⋃ m : ℕ, ball (0 : E) ((m : ℝ) + 1))),
      Tendsto (fun k ↦ (D1p0.sobolevEmbeddingL hexp (v (φ k)) : E → ℝ) x)
        atTop (𝓝 ((D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ) x)) :=
    (ae_restrict_iUnion_iff _ _).mpr hae_ball
  rwa [hUnion, Measure.restrict_univ] at h_ae

/-- **Localized sharp Sobolev inequality for `ψ * u`**:
for any smooth compactly supported `ψ : E → ℝ` and `u ∈ D^{1,p}_0(E)`, if
`‖sobolevEmbeddingL u'‖ ≤ S * ‖u'‖` (`0 ≤ S`) for all `u' ∈ D^{1,p}_0(E)`, then
`(∫ |ψ|^{p*} |u|^{p*} ∂mu)^(1/p*) ≤ S * ((∫ |ψ|^p ‖∇u‖^p ∂mu)^(1/p) + ‖u • ∇ψ‖_{L^p(mu)})`. -/
theorem D1p0.cutoff_sharpSobolev_le {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {S : ℝ} (hS : 0 ≤ S)
    (hSob : ∀ u' : D1p0 mu ⊤ p, ‖D1p0.sobolevEmbeddingL hexp u'‖ ≤ S * ‖u'‖)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ) (u : D1p0 mu ⊤ p) :
    (∫ x, |ψ x| ^ pstar.toReal *
      |(D1p0.sobolevEmbeddingL hexp u : E → ℝ) x| ^ pstar.toReal ∂mu) ^ (1 / pstar.toReal) ≤
      S * ((∫ x, |ψ x| ^ p.toReal *
          ‖(u : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal) +
        (eLpNorm (fun x ↦ (D1p0.sobolevEmbeddingL hexp u : E → ℝ) x • ∇ ψ x) p mu).toReal) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨hp0, hp_top, hpstar0, hp_lt_pstar, -, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hp hpstar hexp
  have hp₀_pos : 0 < p.toReal := zero_lt_one.trans hp_real
  have hq₀_pos : 0 < pstar.toReal := hp₀_pos.trans hp_lt_pstar_real
  obtain ⟨M, -, hψM, -⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψ_cpt
  obtain ⟨w, hw_val, hw_grad⟩ :=
    D1p0.exists_contDiff_mul_of_hasCompactSupport hp hpstar hexp hψ hψ_cpt u
  let f : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp u)
  let g : E → E := ⇑(u : Lp E p (mu.restrict (⊤ : Opens E)))
  let f_w : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp w)
  have hw_val' : f_w =ᵐ[mu] fun x ↦ ψ x * f x := by
    have h : f_w =ᵐ[mu.restrict (⊤ : Opens E)] fun x ↦ ψ x * f x := hw_val
    rwa [Opens.coe_top, Measure.restrict_univ] at h
  have hLHS : ‖D1p0.sobolevEmbeddingL hexp w‖ =
      (∫ x, |ψ x| ^ pstar.toReal * |f x| ^ pstar.toReal ∂mu) ^ (1 / pstar.toReal) := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpstar0 hpstar (D1p0.sobolevEmbeddingL hexp w)
    have h1' : ∫ x, ‖f_w x‖ ^ pstar.toReal ∂mu =
        ‖D1p0.sobolevEmbeddingL hexp w‖ ^ pstar.toReal := by
      rw [← h1]
      change _ = ∫ x, ‖f_w x‖ ^ pstar.toReal ∂(mu.restrict (⊤ : Opens E))
      rw [Opens.coe_top, Measure.restrict_univ]
    have h2 : ∫ x, ‖f_w x‖ ^ pstar.toReal ∂mu =
        ∫ x, |ψ x| ^ pstar.toReal * |f x| ^ pstar.toReal ∂mu :=
      integral_congr_ae (hw_val'.mono fun x hx ↦ by
        dsimp only
        rw [hx, Real.norm_eq_abs, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)])
    have h3 : (‖D1p0.sobolevEmbeddingL hexp w‖ ^ pstar.toReal) ^ (1 / pstar.toReal) =
        (∫ x, |ψ x| ^ pstar.toReal * |f x| ^ pstar.toReal ∂mu) ^ (1 / pstar.toReal) :=
      congrArg (· ^ (1 / pstar.toReal)) (h1'.symm.trans h2)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq₀_pos.ne', Real.rpow_one] at h3
  have hRHS : ‖w‖ ≤
      (∫ x, |ψ x| ^ p.toReal * ‖g x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal) +
      (eLpNorm (fun x ↦ f x • ∇ ψ x) p mu).toReal := by
    rw [← Submodule.norm_coe, Lp.norm_def, eLpNorm_congr_ae hw_grad]
    change (eLpNorm (fun x ↦ ψ x • g x + f x • ∇ ψ x) p (mu.restrict (⊤ : Opens E))).toReal ≤ _
    rw [Opens.coe_top, Measure.restrict_univ]
    let g₁ : E → E := fun x ↦ ψ x • g x
    let g₂ : E → E := fun x ↦ f x • ∇ ψ x
    change (eLpNorm (g₁ + g₂) p mu).toReal ≤ _
    have hg₁_mem : MemLp g₁ p mu := by
      have hm : MemLp g p mu := by
        have h : MemLp g p (mu.restrict (⊤ : Opens E)) := Lp.memLp _
        rwa [Opens.coe_top, Measure.restrict_univ] at h
      exact (hm.norm.const_mul M).mono'
        (hψ.continuous.aestronglyMeasurable.smul hm.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hψM x) (norm_nonneg _))
    have hg₂_mem : MemLp g₂ p mu := by
      have hf_mu : MemLp f pstar mu := by
        have h : MemLp f pstar (mu.restrict (⊤ : Opens E)) := Lp.memLp _
        rwa [Opens.coe_top, Measure.restrict_univ] at h
      exact memLp_smul_gradient_of_hasCompactSupport hp_lt_pstar.le hf_mu hψ hψ_cpt
    have htri := eLpNorm_add_le (f := g₁) (g := g₂) (μ := mu) (Fact.out : 1 ≤ p)
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hg₁_mem.eLpNorm_ne_top, hg₂_mem.eLpNorm_ne_top⟩) htri
    rw [ENNReal.toReal_add hg₁_mem.eLpNorm_ne_top hg₂_mem.eLpNorm_ne_top] at htoReal
    have hg₁_eq : (eLpNorm g₁ p mu).toReal =
        (∫ x, |ψ x| ^ p.toReal * ‖g x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal) := by
      rw [← Lp.norm_toLp g₁ hg₁_mem]
      have h1 := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (hg₁_mem.toLp g₁)
      have h2 : ∫ x, ‖(hg₁_mem.toLp g₁) x‖ ^ p.toReal ∂mu =
          ∫ x, |ψ x| ^ p.toReal * ‖g x‖ ^ p.toReal ∂mu :=
        integral_congr_ae (hg₁_mem.coeFn_toLp.mono fun x hx ↦ by
          dsimp only
          rw [hx]; dsimp only [g₁]
          rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)])
      have h3 : (‖hg₁_mem.toLp g₁‖ ^ p.toReal) ^ (1 / p.toReal) =
          (∫ x, |ψ x| ^ p.toReal * ‖g x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal) :=
        congrArg (· ^ (1 / p.toReal)) (h1.symm.trans h2)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp₀_pos.ne', Real.rpow_one] at h3
    rw [← hg₁_eq]
    exact htoReal
  rw [← hLHS]
  exact (hSob w).trans (mul_le_mul_of_nonneg_left hRHS hS)

/-- **Exterior localized sharp Sobolev inequality for `(1 - ψ) * u`**:
for any smooth compactly supported `ψ : E → ℝ` and `u ∈ D^{1,p}_0(E)` (`u - ψ u ∈ D^{1,p}_0(E)`),
`(∫ |1 - ψ|^{p*} |u|^{p*} ∂mu)^(1/p*) ≤
  S * ((∫ |1 - ψ|^p ‖∇u‖^p ∂mu)^(1/p) + ‖u • ∇ψ‖_{L^p(mu)})`. -/
theorem D1p0.compl_cutoff_sharpSobolev_le {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {S : ℝ} (hS : 0 ≤ S)
    (hSob : ∀ u' : D1p0 mu ⊤ p, ‖D1p0.sobolevEmbeddingL hexp u'‖ ≤ S * ‖u'‖)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ) (u : D1p0 mu ⊤ p) :
    (∫ x, |1 - ψ x| ^ pstar.toReal *
      |(D1p0.sobolevEmbeddingL hexp u : E → ℝ) x| ^ pstar.toReal ∂mu) ^ (1 / pstar.toReal) ≤
      S * ((∫ x, |1 - ψ x| ^ p.toReal *
          ‖(u : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal) +
        (eLpNorm (fun x ↦ (D1p0.sobolevEmbeddingL hexp u : E → ℝ) x • ∇ ψ x) p mu).toReal) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨hp0, hp_top, hpstar0, hp_lt_pstar, -, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hp hpstar hexp
  have hp₀_pos : 0 < p.toReal := zero_lt_one.trans hp_real
  have hq₀_pos : 0 < pstar.toReal := hp₀_pos.trans hp_lt_pstar_real
  obtain ⟨M, -, hψM, -⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψ_cpt
  obtain ⟨w, hw_val, hw_grad⟩ :=
    D1p0.exists_contDiff_mul_of_hasCompactSupport hp hpstar hexp hψ hψ_cpt u
  let z : D1p0 mu ⊤ p := u - w
  let f : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp u)
  let g : E → E := ⇑(u : Lp E p (mu.restrict (⊤ : Opens E)))
  let f_w : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp w)
  let g_w : E → E := ⇑(w : Lp E p (mu.restrict (⊤ : Opens E)))
  let f_z : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp z)
  let g_z : E → E := ⇑(z : Lp E p (mu.restrict (⊤ : Opens E)))
  have hz_val : f_z =ᵐ[mu] fun x ↦ (1 - ψ x) * f x := by
    have hsub : f_z =ᵐ[mu.restrict (⊤ : Opens E)] f - f_w := by
      dsimp only [f_z, f, f_w, z]
      rw [map_sub]
      exact Lp.coeFn_sub _ _
    have hw_val' : f_w =ᵐ[mu.restrict (⊤ : Opens E)] fun x ↦ ψ x * f x := hw_val
    rw [Opens.coe_top, Measure.restrict_univ] at hsub hw_val'
    filter_upwards [hsub, hw_val'] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
    ring
  have hz_grad : g_z =ᵐ[mu] fun x ↦ (1 - ψ x) • g x - f x • ∇ ψ x := by
    have hsub : g_z =ᵐ[mu.restrict (⊤ : Opens E)] g - g_w := by
      dsimp only [g_z, g, g_w, z]
      rw [Submodule.coe_sub]
      exact Lp.coeFn_sub _ _
    have hw_grad' : g_w =ᵐ[mu.restrict (⊤ : Opens E)] fun x ↦ ψ x • g x + f x • ∇ ψ x := hw_grad
    rw [Opens.coe_top, Measure.restrict_univ] at hsub hw_grad'
    filter_upwards [hsub, hw_grad'] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2, sub_smul, one_smul]
    abel
  have hLHS : ‖D1p0.sobolevEmbeddingL hexp z‖ =
      (∫ x, |1 - ψ x| ^ pstar.toReal * |f x| ^ pstar.toReal ∂mu) ^ (1 / pstar.toReal) := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpstar0 hpstar (D1p0.sobolevEmbeddingL hexp z)
    have h1' : ∫ x, ‖f_z x‖ ^ pstar.toReal ∂mu =
        ‖D1p0.sobolevEmbeddingL hexp z‖ ^ pstar.toReal := by
      rw [← h1]
      change _ = ∫ x, ‖f_z x‖ ^ pstar.toReal ∂(mu.restrict (⊤ : Opens E))
      rw [Opens.coe_top, Measure.restrict_univ]
    have h2 : ∫ x, ‖f_z x‖ ^ pstar.toReal ∂mu =
        ∫ x, |1 - ψ x| ^ pstar.toReal * |f x| ^ pstar.toReal ∂mu :=
      integral_congr_ae (hz_val.mono fun x hx ↦ by
        dsimp only
        rw [hx, Real.norm_eq_abs, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)])
    have h3 : (‖D1p0.sobolevEmbeddingL hexp z‖ ^ pstar.toReal) ^ (1 / pstar.toReal) =
        (∫ x, |1 - ψ x| ^ pstar.toReal * |f x| ^ pstar.toReal ∂mu) ^ (1 / pstar.toReal) :=
      congrArg (· ^ (1 / pstar.toReal)) (h1'.symm.trans h2)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq₀_pos.ne', Real.rpow_one] at h3
  have hRHS : ‖z‖ ≤
      (∫ x, |1 - ψ x| ^ p.toReal * ‖g x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal) +
      (eLpNorm (fun x ↦ f x • ∇ ψ x) p mu).toReal := by
    have hnorm_z : ‖z‖ = (eLpNorm g_z p mu).toReal := by
      rw [← Submodule.norm_coe, Lp.norm_def]
      change (eLpNorm g_z p (mu.restrict (⊤ : Opens E))).toReal = _
      rw [Opens.coe_top, Measure.restrict_univ]
    rw [hnorm_z, eLpNorm_congr_ae hz_grad]
    let g₁ : E → E := fun x ↦ (1 - ψ x) • g x
    let g₂ : E → E := fun x ↦ -(f x • ∇ ψ x)
    change (eLpNorm (fun x ↦ (1 - ψ x) • g x - f x • ∇ ψ x) p mu).toReal ≤ _
    have hg_eq : (fun x ↦ (1 - ψ x) • g x - f x • ∇ ψ x) = g₁ + g₂ := by
      funext x; simp [g₁, g₂, sub_eq_add_neg]
    rw [hg_eq]
    have hg₁_mem : MemLp g₁ p mu := by
      have hm : MemLp g p mu := by
        have h : MemLp g p (mu.restrict (⊤ : Opens E)) := Lp.memLp _
        rwa [Opens.coe_top, Measure.restrict_univ] at h
      exact (hm.norm.const_mul (1 + M)).mono'
        ((continuous_const.sub hψ.continuous).aestronglyMeasurable.smul hm.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc |1 - ψ x| ≤ |(1 : ℝ)| + |ψ x| := abs_sub _ _
            _ ≤ 1 + M := by rw [abs_one]; linarith [hψM x])
    have hg₂_pos_mem : MemLp (fun x ↦ f x • ∇ ψ x) p mu := by
      have hf_mu : MemLp f pstar mu := by
        have h : MemLp f pstar (mu.restrict (⊤ : Opens E)) := Lp.memLp _
        rwa [Opens.coe_top, Measure.restrict_univ] at h
      exact memLp_smul_gradient_of_hasCompactSupport hp_lt_pstar.le hf_mu hψ hψ_cpt
    have hg₂_mem : MemLp g₂ p mu := hg₂_pos_mem.neg
    have htri := eLpNorm_add_le (f := g₁) (g := g₂) (μ := mu) (Fact.out : 1 ≤ p)
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hg₁_mem.eLpNorm_ne_top, hg₂_mem.eLpNorm_ne_top⟩) htri
    rw [ENNReal.toReal_add hg₁_mem.eLpNorm_ne_top hg₂_mem.eLpNorm_ne_top,
      show eLpNorm g₂ p mu = eLpNorm (fun x ↦ f x • ∇ ψ x) p mu from eLpNorm_neg _ _ _] at htoReal
    have hg₁_eq : (eLpNorm g₁ p mu).toReal =
        (∫ x, |1 - ψ x| ^ p.toReal * ‖g x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal) := by
      rw [← Lp.norm_toLp g₁ hg₁_mem]
      have h1 := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (hg₁_mem.toLp g₁)
      have h2 : ∫ x, ‖(hg₁_mem.toLp g₁) x‖ ^ p.toReal ∂mu =
          ∫ x, |1 - ψ x| ^ p.toReal * ‖g x‖ ^ p.toReal ∂mu :=
        integral_congr_ae (hg₁_mem.coeFn_toLp.mono fun x hx ↦ by
          dsimp only
          rw [hx]; dsimp only [g₁]
          rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)])
      have h3 : (‖hg₁_mem.toLp g₁‖ ^ p.toReal) ^ (1 / p.toReal) =
          (∫ x, |1 - ψ x| ^ p.toReal * ‖g x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal) :=
        congrArg (· ^ (1 / p.toReal)) (h1.symm.trans h2)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp₀_pos.ne', Real.rpow_one] at h3
    rw [← hg₁_eq]
    exact htoReal
  rw [← hLHS]
  exact (hSob z).trans (mul_le_mul_of_nonneg_left hRHS hS)

end D1p0CutoffsAndCompactness

/-! ### 3. Concrete `[Nontrivial]` non-vacuity witness -/

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` for `D^{1,2}_0(ℝ³)` uniform convexity and
the Kadec--Klee convergence criterion along a concrete nonzero sequence `(1 + 1/(k+1)) • x₀`. -/
theorem d1p0_kadecKlee_euclideanSpace_fin_three_witness :
    UniformConvexSpace (D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2) ∧
    ∃ (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℕ → EuclideanSpace ℝ (Fin 3)),
      x₀ ≠ 0 ∧ (∀ k, u k ≠ x₀) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 3)) (u k))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 3)) x₀)) ∧
      Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 ‖x₀‖) ∧
      Tendsto u atTop (𝓝 x₀) := by
  refine ⟨D1p0.uniformConvexSpace (by norm_num) (by norm_num), ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hx₀ : x₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [x₀] at h0
  let u : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ (1 + 1 / ((k : ℝ) + 1)) • x₀
  have hu_ne (k : ℕ) : u k ≠ x₀ := by
    intro h
    have h1 : (1 + 1 / ((k : ℝ) + 1) - 1) • x₀ = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact h
    rw [add_sub_cancel_left] at h1
    rcases smul_eq_zero.mp h1 with hc | hx
    · exact (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).ne' hc
    · exact hx₀ hx
  have hstrong : Tendsto u atTop (𝓝 x₀) := by
    have hc : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [u] using hc.smul_const x₀
  have hweak : Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 3)) (u k))
      atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 3)) x₀)) := by
    have h := ((toWeakSpaceCLM ℝ (EuclideanSpace ℝ (Fin 3))).continuous.tendsto x₀).comp hstrong
    simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using h
  have hnorm : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 ‖x₀‖) := hstrong.norm
  exact ⟨x₀, u, hx₀, hu_ne, hweak, hnorm,
    tendsto_of_tendsto_toWeakSpace_of_tendsto_norm hweak hnorm⟩

end TauCeti

