module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaCauchy

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mollified Solutions, Uniqueness, and Strong `H^s` Continuity for Kato–Majda Systems

This module constructs global-in-`[0, T_unif]` mollified ODE solutions via Picard–Lindelöf
continuation, establishes weak convergence, lower semicontinuity of the weighted `H^s` energy,
and weak-plus-energy strong `H^s` convergence, and proves uniqueness for bounded and continuous
`H^s` solutions of global Kato–Majda systems. It then extracts the `ε → 0⁺` limit curve `U`
with uniform `L²` and intermediate `H^r` (`0 ≤ r < s`) convergence and establishes strong right-
and left-continuity of `U` in `H^s` via mollified comparison and time reversal.
-/

open scoped ENNReal NNReal InnerProductSpace FourierTransform ComplexOrder BesselPotentialSpace
  ZeroAtInfty
open MeasureTheory Filter Topology Real Complex BesselPotentialSpace

namespace TauCeti

public section

section MollifiedExistence

variable {d M : ℕ}

/-- Piecewise gluing of `HasDerivWithinAt` across `[a, b] ∪ [b, c] = [a, c]` when values and
derivatives agree at the junction point `b`. -/
theorem hasDerivWithinAt_piecewise_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {u v : ℝ → E} {du dv : ℝ → E}
    (hmatch : u b = v b) (hderiv_match : du b = dv b)
    (hu : ∀ t ∈ Set.Icc a b, HasDerivWithinAt u (du t) (Set.Icc a b) t)
    (hv : ∀ t ∈ Set.Icc b c, HasDerivWithinAt v (dv t) (Set.Icc b c) t) :
    ∀ t ∈ Set.Icc a c,
      HasDerivWithinAt (fun τ ↦ if τ ≤ b then u τ else v τ)
        (if t ≤ b then du t else dv t) (Set.Icc a c) t := by
  intro t ht
  set w : ℝ → E := fun τ ↦ if τ ≤ b then u τ else v τ
  have hw_left : ∀ τ ∈ Set.Icc a b, w τ = u τ := fun τ hτ ↦ by simp [w, hτ.2]
  have hw_right : ∀ τ ∈ Set.Icc b c, w τ = v τ := fun τ hτ ↦ by
    by_cases hle : τ ≤ b
    · have hEq : τ = b := le_antisymm hle hτ.1
      simp [w, hEq, hmatch]
    · simp [w, hle]
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · simp only [hlt.le, ↓reduceIte]
    have hmem : Set.Icc a b ∈ 𝓝[Set.Icc a c] t := by
      refine mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, hlt, ?_⟩
      rintro τ ⟨hτ1, hτ2⟩; exact ⟨hτ2.1, le_of_lt hτ1⟩
    have h1 := (hu t ⟨ht.1, hlt.le⟩).congr hw_left (hw_left t ⟨ht.1, hlt.le⟩)
    exact h1.mono_of_mem_nhdsWithin hmem
  · simp only [le_refl, ↓reduceIte]
    have h1 := (hu t ⟨ht.1, le_rfl⟩).congr hw_left (hw_left t ⟨ht.1, le_rfl⟩)
    have h2 := (hv t ⟨le_rfl, ht.2⟩).congr hw_right (hw_right t ⟨le_rfl, ht.2⟩)
    rw [← hderiv_match] at h2
    have hun := h1.union h2
    rwa [Set.Icc_union_Icc_eq_Icc hab hbc] at hun
  · simp only [not_le.mpr hgt, ↓reduceIte]
    have hmem : Set.Icc b c ∈ 𝓝[Set.Icc a c] t := by
      refine mem_nhdsWithin.mpr ⟨Set.Ioi b, isOpen_Ioi, hgt, ?_⟩
      rintro τ ⟨hτ1, hτ2⟩; exact ⟨le_of_lt hτ1, hτ2.2⟩
    have h2 := (hv t ⟨hgt.le, ht.2⟩).congr hw_right (hw_right t ⟨hgt.le, ht.2⟩)
    exact h2.mono_of_mem_nhdsWithin hmem

/-- Single Picard–Lindelöf step of length `≤ (R₂ - R₁) / (Mr + 1)` for the mollified ODE on
`closedBall 0 R₂`. -/
private lemma km_mollified_ode_step (S : KmGlobalCoeff d M) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) {ε : ℝ} (hε : 0 < ε)
    {R₁ R₂ Mr : ℝ} {L : ℝ≥0} (hR₁₂ : R₁ < R₂) (hMr : 0 ≤ Mr)
    (hbd : ∀ U ∈ Metric.closedBall (0 : Fin M → H^{s}(CoordinateSpace d, ℂ)) R₂,
      ‖kmMollRhs S hs ε hε U‖ ≤ Mr)
    (hlip : LipschitzOnWith L (kmMollRhs S hs ε hε)
      (Metric.closedBall (0 : Fin M → H^{s}(CoordinateSpace d, ℂ)) R₂))
    {T₀ T₁ : ℝ} (hT₀₁ : T₀ ≤ T₁) (hstep : T₁ - T₀ ≤ (R₂ - R₁) / (Mr + 1))
    {u₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)} (hu₀ : ‖u₀‖ ≤ R₁) :
    ∃ v : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
      v T₀ = u₀ ∧
      ∀ t ∈ Set.Icc T₀ T₁,
        HasDerivWithinAt v (kmMollRhs S hs ε hε (v t)) (Set.Icc T₀ T₁) t := by
  let a_nn : ℝ≥0 := ⟨R₂ - R₁, by linarith⟩
  let Mr_nn : ℝ≥0 := ⟨Mr, hMr⟩
  have hsub : Metric.closedBall u₀ (a_nn : ℝ) ⊆
      Metric.closedBall (0 : Fin M → H^{s}(CoordinateSpace d, ℂ)) R₂ := by
    intro U hU
    rw [Metric.mem_closedBall, dist_eq_norm] at hU
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖U‖ ≤ ‖U - u₀‖ + ‖u₀‖ := norm_le_norm_sub_add U u₀
    have ha_val : (a_nn : ℝ) = R₂ - R₁ := rfl
    linarith
  have hpl : IsPicardLindelof (fun _ ↦ kmMollRhs S hs ε hε)
      (⟨T₀, ⟨le_rfl, hT₀₁⟩⟩ : Set.Icc T₀ T₁) u₀ a_nn 0 Mr_nn L := by
    refine IsPicardLindelof.of_time_independent
      (fun U hU ↦ hbd U (hsub hU)) (hlip.mono hsub) ?_
    simp only [sub_self, max_eq_left (sub_nonneg.mpr hT₀₁), NNReal.coe_zero, sub_zero]
    have h1 : (Mr_nn : ℝ) * (T₁ - T₀) ≤ Mr * ((R₂ - R₁) / (Mr + 1)) :=
      mul_le_mul_of_nonneg_left hstep hMr
    have h2 : Mr * ((R₂ - R₁) / (Mr + 1)) ≤ R₂ - R₁ := by
      rw [mul_div_left_comm]
      have hdiv : Mr / (Mr + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith
    exact h1.trans h2
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Global-in-`[0, T_unif]` existence of the mollified ODE solution for every `ε > 0`, staying
inside the uniform `H^s` bootstrap ball `∑ α, ‖u t α‖² ≤ Rsq / 2`. -/
theorem exists_km_mollified_solution (S : KmGlobalCoeff d M) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    ∃ (Rsq Φ T_unif : ℝ), 0 < Rsq ∧ 0 < Φ ∧ 0 < T_unif ∧
      ∀ (ε : ℝ) (hε : 0 < ε),
        ∃ u : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
          u 0 = U₀ ∧ ContinuousOn u (Set.Icc 0 T_unif) ∧
          (∀ t ∈ Set.Icc 0 T_unif, ∀ α,
            HasDerivWithinAt (fun τ ↦ u τ α) (kmMollRhs S hs ε hε (u t) α)
              (Set.Icc 0 T_unif) t) ∧
          ∀ t ∈ Set.Icc 0 T_unif,
            (∑ α : Fin M, ‖u t α‖ ^ 2) ≤ Rsq / 2 ∧
            kmHsEnergy S hs (u t) ≤ kmHsEnergy S hs U₀ + Φ * t := by
  obtain ⟨Rsq, Φ, T_unif, hRsq, hΦ, hT_unif, hU₀_lt, hboot⟩ :=
    exists_km_mollified_hs_bootstrap S hs U₀
  refine ⟨Rsq, Φ, T_unif, hRsq, hΦ, hT_unif, fun ε hε ↦ ?_⟩
  set R₁ : ℝ := Real.sqrt (Rsq / 2)
  set R₂ : ℝ := Real.sqrt Rsq
  have hR₁_nn : 0 ≤ R₁ := Real.sqrt_nonneg _
  have hR₂_nn : 0 ≤ R₂ := Real.sqrt_nonneg _
  have hR₁₂ : R₁ < R₂ := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  obtain ⟨Mr, L, hMr, hbd, hlip⟩ := exists_lipschitzOn_kmMollRhs S hs ε hε hR₂_nn
  set δ : ℝ := (R₂ - R₁) / (Mr + 1)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hR₁₂) (by positivity)
  have hnorm_le_R₁ : ∀ U : Fin M → H^{s}(CoordinateSpace d, ℂ),
      (∑ α : Fin M, ‖U α‖ ^ 2) ≤ Rsq / 2 → ‖U‖ ≤ R₁ := by
    intro U hsum
    rw [pi_norm_le_iff_of_nonneg hR₁_nn]
    intro α
    have hsq : ‖U α‖ ^ 2 ≤ Rsq / 2 :=
      (Finset.single_le_sum (fun β _ ↦ sq_nonneg ‖U β‖) (Finset.mem_univ α)).trans hsum
    rw [← Real.sqrt_sq (norm_nonneg (U α))]
    exact Real.sqrt_le_sqrt hsq
  have hstep_ind : ∀ n : ℕ,
      ∃ u : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
        u 0 = U₀ ∧
        (∀ t ∈ Set.Icc 0 (min ((n : ℝ) * δ) T_unif),
          HasDerivWithinAt u (kmMollRhs S hs ε hε (u t))
            (Set.Icc 0 (min ((n : ℝ) * δ) T_unif)) t) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ U₀, rfl, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul, min_eq_left hT_unif.le, Set.Icc_self,
        Set.mem_singleton_iff] at ht ⊢
      subst ht
      rw [hasDerivWithinAt_iff_tendsto_slope]
      simp
    | succ n ih =>
      obtain ⟨u, hu0, hu_deriv⟩ := ih
      set T_n : ℝ := min ((n : ℝ) * δ) T_unif
      set T_next : ℝ := min (((n + 1 : ℕ) : ℝ) * δ) T_unif
      have hT_n0 : 0 ≤ T_n := le_min (by positivity) hT_unif.le
      have hT_n_le : T_n ≤ T_unif := min_le_right _ _
      have hT_n_next : T_n ≤ T_next := by
        apply min_le_min_right
        push_cast; nlinarith
      have hdiff_le : T_next - T_n ≤ δ := by
        rcases le_total (((n + 1 : ℕ) : ℝ) * δ) T_unif with h1 | h1
        · have h2 : (n : ℝ) * δ ≤ T_unif := by push_cast at h1; nlinarith
          simp only [T_n, T_next, min_eq_left h1, min_eq_left h2]
          push_cast; linarith
        · rcases le_total ((n : ℝ) * δ) T_unif with h2 | h2
          · simp only [T_n, T_next, min_eq_right h1, min_eq_left h2]
            push_cast at h1; linarith
          · simp only [T_n, T_next, min_eq_right h1, min_eq_right h2, sub_self]; exact hδ_pos.le
      have hu_cont : ContinuousOn u (Set.Icc 0 T_n) :=
        HasDerivWithinAt.continuousOn hu_deriv
      have hu_comp : ∀ t ∈ Set.Icc 0 T_n, ∀ α,
          HasDerivWithinAt (fun τ ↦ u τ α)
            (kmMollRhs S hs ε hε (u t) α) (Set.Icc 0 T_n) t := by
        intro t ht α
        exact ((ContinuousLinearMap.proj (R := ℝ) α).hasFDerivAt.comp_hasDerivWithinAt t
          (hu_deriv t ht))
      have hu_Tn_bd : (∑ α : Fin M, ‖u T_n α‖ ^ 2) ≤ Rsq / 2 :=
        (hboot ε hε T_n hT_n0 hT_n_le u hu0 hu_cont hu_comp T_n ⟨hT_n0, le_rfl⟩).1
      obtain ⟨v, hv_eq, hv_deriv⟩ := km_mollified_ode_step S hs hε hR₁₂ hMr hbd hlip
        hT_n_next hdiff_le (hnorm_le_R₁ (u T_n) hu_Tn_bd)
      let w : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) :=
        fun τ ↦ if τ ≤ T_n then u τ else v τ
      refine ⟨w, by simp [w, hT_n0, hu0], fun t ht ↦ ?_⟩
      have hglue := hasDerivWithinAt_piecewise_Icc hT_n0 hT_n_next hv_eq.symm
        (by rw [hv_eq]) hu_deriv hv_deriv t ht
      refine hglue.congr_deriv ?_
      by_cases hle : t ≤ T_n <;> simp [w, hle]
  obtain ⟨N, hN⟩ := exists_nat_gt (T_unif / δ)
  have hNT : T_unif ≤ (N : ℝ) * δ := by
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  obtain ⟨u, hu0, hu_deriv⟩ := hstep_ind N
  rw [min_eq_right hNT] at hu_deriv
  have hu_cont : ContinuousOn u (Set.Icc 0 T_unif) := HasDerivWithinAt.continuousOn hu_deriv
  have hu_comp : ∀ t ∈ Set.Icc 0 T_unif, ∀ α,
      HasDerivWithinAt (fun τ ↦ u τ α)
        (kmMollRhs S hs ε hε (u t) α) (Set.Icc 0 T_unif) t := by
    intro t ht α
    exact ((ContinuousLinearMap.proj (R := ℝ) α).hasFDerivAt.comp_hasDerivWithinAt t
      (hu_deriv t ht))
  exact ⟨u, hu0, hu_cont, hu_comp, hboot ε hε T_unif hT_unif.le le_rfl u hu0 hu_cont hu_comp⟩

end MollifiedExistence

section WeakAndEnergyConvergence

variable {d M : ℕ}

/-- **Weak `H^s` convergence from `L²` convergence and uniform `H^s` bound** along any filter `l`:
for every `φ ∈ L²`, `⟪φ, (u i).toLp⟫_ℂ → ⟪φ, u₀.toLp⟫_ℂ`. -/
theorem tendsto_inner_toLp_of_tendsto_l2_norm_le {ι : Type*} {l : Filter ι} {s R : ℝ}
    (hs0 : 0 ≤ s) (hR : 0 ≤ R) {u : ι → H^{s}(CoordinateSpace d, ℂ)}
    {u₀ : H^{s}(CoordinateSpace d, ℂ)}
    (hbd : ∀ᶠ i in l, ‖u i‖ ≤ R) (hu₀_bd : ‖u₀‖ ≤ R)
    (hl2 : Tendsto (fun i ↦ (inclusion hs0 (u i)).toLp) l (𝓝 (inclusion hs0 u₀).toLp))
    (φ : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    Tendsto (fun i ↦ ⟪φ, (u i).toLp⟫_ℂ) l (𝓝 ⟪φ, u₀.toLp⟫_ℂ) := by
  let E := CoordinateSpace d
  let Fφ : Lp ℂ 2 (volume : Measure E) := 𝓕 φ
  have hind_tend : Tendsto (fun N : ℕ ↦
      ∫ ξ : E, ‖((Fφ : E → ℂ) ξ -
        Set.indicator (Metric.closedBall (0 : E) (N : ℝ)) (Fφ : E → ℂ) ξ)‖ ^ 2)
      atTop (𝓝 0) := by
    have hdom : Integrable (fun ξ : E ↦ ‖(Fφ : E → ℂ) ξ‖ ^ 2) volume :=
      (Lp.memLp Fφ).norm.integrable_sq
    have hmeas (N : ℕ) : AEStronglyMeasurable (fun ξ : E ↦
        ‖(Fφ : E → ℂ) ξ -
          Set.indicator (Metric.closedBall (0 : E) (N : ℝ)) (Fφ : E → ℂ) ξ‖ ^ 2) volume :=
      ((Lp.aestronglyMeasurable Fφ).sub
        ((Lp.aestronglyMeasurable Fφ).indicator measurableSet_closedBall)).norm.pow 2
    have hle (N : ℕ) : ∀ᵐ ξ : E ∂volume,
        ‖‖(Fφ : E → ℂ) ξ -
          Set.indicator (Metric.closedBall (0 : E) (N : ℝ)) (Fφ : E → ℂ) ξ‖ ^ 2‖ ≤
          ‖(Fφ : E → ℂ) ξ‖ ^ 2 := by
      refine .of_forall fun ξ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hξ : ξ ∈ Metric.closedBall (0 : E) (N : ℝ)
      · simp [Set.indicator_of_mem hξ]
      · simp [Set.indicator_of_notMem hξ]
    have hpt : ∀ᵐ ξ : E ∂volume, Tendsto (fun N : ℕ ↦
        ‖(Fφ : E → ℂ) ξ -
          Set.indicator (Metric.closedBall (0 : E) (N : ℝ)) (Fφ : E → ℂ) ξ‖ ^ 2)
        atTop (𝓝 0) := by
      refine .of_forall fun ξ ↦ ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖ξ‖
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
      have hmem : ξ ∈ Metric.closedBall (0 : E) (N : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hN₀.trans (Nat.cast_le.mpr hN)
      simp [Set.indicator_of_mem hmem]
    simpa using tendsto_integral_of_dominated_convergence _ hmeas hdom hle hpt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < (ε / (4 * R + 1)) ^ 2 := by positivity
  obtain ⟨N, hN_int⟩ := (Metric.tendsto_nhds.mp hind_tend ((ε / (4 * R + 1)) ^ 2) hδ).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hN_int
  let B : Set E := Metric.closedBall (0 : E) (N : ℝ)
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hmem_ind : MemLp (Set.indicator B (Fφ : E → ℂ)) 2 volume :=
    (Lp.memLp Fφ).indicator hB_meas.nullMeasurableSet
  let φN : Lp ℂ 2 (volume : Measure E) := hmem_ind.toLp _
  have hnorm_tail : ‖Fφ - φN‖ ≤ ε / (4 * R + 1) := by
    have hsq : ‖Fφ - φN‖ ^ 2 ≤ (ε / (4 * R + 1)) ^ 2 := by
      have hsq_eq : ‖Fφ - φN‖ ^ 2 =
          ∫ ξ : E, ‖((Fφ - φN : Lp ℂ 2 volume) : E → ℂ) ξ‖ ^ 2 := by
        have hre := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Fφ - φN))
        simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
        rw [← hre, L2.inner_def, ← RCLike.re_eq_complex_re,
          ← integral_re (L2.integrable_inner (Fφ - φN) (Fφ - φN))]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        have h := congrArg Complex.re
          (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
            (((Fφ - φN : Lp ℂ 2 volume) : E → ℂ) ξ))
        simpa only [RCLike.re_eq_complex_re, Complex.coe_algebraMap, ← Complex.ofReal_pow,
          Complex.ofReal_re] using h
      rw [hsq_eq]
      have hae : (fun ξ : E ↦
            ‖((Fφ - φN : Lp ℂ 2 volume) : E → ℂ) ξ‖ ^ 2) =ᵐ[volume]
          fun ξ : E ↦ ‖(Fφ : E → ℂ) ξ - Set.indicator B (Fφ : E → ℂ) ξ‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub Fφ φN, hmem_ind.coeFn_toLp] with ξ h1 h2
        rw [h1, Pi.sub_apply, h2]
      rw [integral_congr_ae hae]
      exact hN_int.le
    nlinarith [norm_nonneg (Fφ - φN), div_nonneg hε.le (by positivity : (0 : ℝ) ≤ 4 * R + 1)]
  let wB : E → ℂ :=
    Set.indicator B (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
  have hw_cont : Continuous (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const
        fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')
  have hmem_w : MemLp (fun ξ : E ↦ wB ξ * (Fφ : E → ℂ) ξ) 2 volume := by
    refine ((Lp.memLp Fφ).norm.const_mul ((1 + (N : ℝ) ^ 2) ^ (s / 2))).mono'
      ((hw_cont.aestronglyMeasurable.indicator hB_meas).mul (Lp.aestronglyMeasurable Fφ)) ?_
    refine .of_forall fun ξ ↦ ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hξ : ξ ∈ B
    · dsimp only [wB]
      rw [Set.indicator_of_mem hξ, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      rw [Metric.mem_closedBall, dist_zero_right] at hξ
      have hsq_le : 1 + ‖ξ‖ ^ 2 ≤ 1 + (N : ℝ) ^ 2 := by nlinarith [norm_nonneg ξ]
      exact Real.rpow_le_rpow (by positivity) hsq_le (by linarith [hs0])
    · simp only [wB, Set.indicator_of_notMem hξ, norm_zero]
      exact Real.rpow_nonneg (by positivity) _
  let wN : Lp ℂ 2 (volume : Measure E) := hmem_w.toLp _
  have hpair (v : H^{s}(E, ℂ)) :
      ⟪φN, 𝓕 v.toLp⟫_ℂ = ⟪wN, 𝓕 (inclusion hs0 v).toLp⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem_ind.coeFn_toLp, hmem_w.coeFn_toLp,
      fourier_toLp_ae_eq_weight_mul_fourier_inclusion hs0 v] with ξ h1 h2 h3
    rw [h1, h2, h3]
    by_cases hξ : ξ ∈ B
    · simp only [wB, Set.indicator_of_mem hξ, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    · simp [wB, Set.indicator_of_notMem hξ]
  have hlow : Tendsto (fun i ↦ ⟪wN, 𝓕 (inclusion hs0 (u i)).toLp⟫_ℂ) l
      (𝓝 ⟪wN, 𝓕 (inclusion hs0 u₀).toLp⟫_ℂ) := by
    have hF : Tendsto (fun i ↦ 𝓕 (inclusion hs0 (u i)).toLp) l
        (𝓝 (𝓕 (inclusion hs0 u₀).toLp)) :=
      ((Lp.fourierTransformₗᵢ E ℂ).continuous.tendsto _).comp hl2
    exact (continuous_const.inner continuous_id |>.tendsto _).comp hF
  have hlow_ev := Metric.tendsto_nhds.mp hlow (ε / 2) (half_pos hε)
  filter_upwards [hbd, hlow_ev] with i hi_bd hi_low
  rw [Complex.dist_eq] at hi_low ⊢
  have hpl : ⟪φ, (u i).toLp⟫_ℂ - ⟪φ, u₀.toLp⟫_ℂ =
      ⟪Fφ - φN, 𝓕 (u i).toLp - 𝓕 u₀.toLp⟫_ℂ +
        (⟪wN, 𝓕 (inclusion hs0 (u i)).toLp⟫_ℂ -
          ⟪wN, 𝓕 (inclusion hs0 u₀).toLp⟫_ℂ) := by
    rw [← hpair (u i), ← hpair u₀, ← Lp.inner_fourier_eq φ (u i).toLp,
      ← Lp.inner_fourier_eq φ u₀.toLp]
    simp only [Fφ, inner_sub_left, inner_sub_right]
    ring
  rw [hpl]
  refine (norm_add_le _ _).trans_lt ?_
  have htail_bd : ‖⟪Fφ - φN, 𝓕 (u i).toLp - 𝓕 u₀.toLp⟫_ℂ‖ < ε / 2 := by
    have h1 : ‖𝓕 (u i).toLp - 𝓕 u₀.toLp‖ ≤ 2 * R := by
      calc ‖𝓕 (u i).toLp - 𝓕 u₀.toLp‖
          ≤ ‖𝓕 (u i).toLp‖ + ‖𝓕 u₀.toLp‖ := norm_sub_le _ _
        _ = ‖u i‖ + ‖u₀‖ := by
            rw [Lp.norm_fourier_eq, Lp.norm_fourier_eq,
              BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.norm_toLp_eq]
        _ ≤ R + R := add_le_add hi_bd hu₀_bd
        _ = 2 * R := by ring
    have h2 : ‖⟪Fφ - φN, 𝓕 (u i).toLp - 𝓕 u₀.toLp⟫_ℂ‖ ≤
        (ε / (4 * R + 1)) * (2 * R) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul hnorm_tail h1 (norm_nonneg _) (by positivity))
    have h3 : (ε / (4 * R + 1)) * (2 * R) < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    exact h2.trans_lt h3
  linarith

/-- Convergence of the `C₀` coefficient matrix `toZeroAtInftyCLM (kmMatBessel₀ S ...)` under
`L²` convergence plus uniform `H^s` bound (`s > d / 2 + 1`). -/
theorem tendsto_kmMatBessel₀_toZeroAtInfty_of_tendsto_l2_norm_le {ι : Type*} {l : Filter ι}
    (S : KmGlobalCoeff d M) {s R : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {u : ι → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {u₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hbd : ∀ᶠ i in l, ∀ α, ‖u i α‖ ≤ R) (hu₀_bd : ∀ α, ‖u₀ α‖ ≤ R)
    (hl2 : ∀ α, Tendsto
      (fun i ↦ (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s)
        (u i α)).toLp) l
      (𝓝 (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s) (u₀ α)).toLp))
    (α β : Fin M) :
    have hs0 : (d : ℝ) / 2 < s := by linarith
    have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
      rw [finrank_euclideanSpace_fin]; linarith
    Tendsto (fun i ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (u i) α β)) l
      (𝓝 (toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 u₀ α β))) := by
  intro hs0 hs'
  have hs_pos : 0 < s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hs_nn : 0 ≤ s := hs_pos.le
  set r : ℝ := (s + (d : ℝ) / 2) / 2
  have hr0 : 0 ≤ r := by positivity
  have hrs : r ≤ s := by dsimp only [r]; linarith
  have hr_gt : (d : ℝ) / 2 < r := by dsimp only [r]; linarith
  have hr' : Module.finrank ℝ (CoordinateSpace d) < 2 * r := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hhr_tend (γ : Fin M) :
      Tendsto (fun i ↦ inclusion hrs (u i γ)) l (𝓝 (inclusion hrs (u₀ γ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero'
      (g := fun i ↦ ‖inclusion hs_nn (u i γ - u₀ γ)‖ ^ (1 - r / s) * (2 * R) ^ (r / s))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hbd.mono fun i hi ↦ ?_) ?_
    · rw [← map_sub]
      refine (norm_inclusion_le_rpow_mul_rpow hr0 hrs hs_pos (u i γ - u₀ γ)).trans ?_
      have hsub_bd : ‖u i γ - u₀ γ‖ ≤ 2 * R := by
        calc ‖u i γ - u₀ γ‖ ≤ ‖u i γ‖ + ‖u₀ γ‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add (hi γ) (hu₀_bd γ)
          _ = 2 * R := by ring
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hsub_bd (by positivity))
        (Real.rpow_nonneg (norm_nonneg (inclusion hs_nn (u i γ - u₀ γ))) _)
    · have hl2_norm : Tendsto (fun i ↦ ‖inclusion hs_nn (u i γ - u₀ γ)‖) l (𝓝 0) := by
        have h := tendsto_iff_norm_sub_tendsto_zero.mp (hl2 γ)
        refine h.congr fun i ↦ ?_
        rw [← BesselPotentialSpace.toLp_sub, ← map_sub, BesselPotentialSpace.norm_toLp_eq]
      have hpow : Tendsto (fun i ↦ ‖inclusion hs_nn (u i γ - u₀ γ)‖ ^ (1 - r / s))
          l (𝓝 0) := by
        have hexp : 0 < 1 - r / s := by
          rw [sub_pos, div_lt_one hs_pos]; dsimp only [r]; linarith
        simpa only [Function.comp_def, Real.zero_rpow hexp.ne'] using
          (Real.continuous_rpow_const hexp.le |>.tendsto 0).comp hl2_norm
      simpa using hpow.mul_const ((2 * R) ^ (r / s))
  let L : ℝ := SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β)
  let Ceq : ℝ := ‖(kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M)‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun i ↦ L * (Ceq * ∑ γ : Fin M,
      ‖toZeroAtInftyCLM hr' (inclusion hrs (u i γ)) -
        toZeroAtInftyCLM hr' (inclusion hrs (u₀ γ))‖))
    (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) ?_
  · refine norm_zeroAtInfty_le (by positivity) fun x ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply,
      toZeroAtInftyCLM_kmMatBessel₀_apply]
    have hmvt : ‖S.G₀ α β (kmStateEquiv M (kmRep hs0 (u i) x)) -
        S.G₀ α β (kmStateEquiv M (kmRep hs0 u₀ x))‖ ≤
        L * ‖kmStateEquiv M (kmRep hs0 (u i) x) - kmStateEquiv M (kmRep hs0 u₀ x)‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun w _ ↦ (S.G₀ α β).differentiableAt)
        (fun w _ ↦ by
          simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using
            SchwartzMap.le_seminorm ℝ 0 1 (S.G₀ α β) w)
        convex_univ (Set.mem_univ _) (Set.mem_univ _)
    refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _))
    rw [← map_sub]
    refine ((kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    intro γ
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ γ))
    have heq_γ : kmRep hs0 (u i) x γ - kmRep hs0 u₀ x γ =
        (toZeroAtInftyCLM hr' (inclusion hrs (u i γ)) -
          toZeroAtInftyCLM hr' (inclusion hrs (u₀ γ))) x := by
      simp [kmRep_apply, toZeroAtInftyCLM_inclusion hr' hrs]
    rw [Pi.sub_apply, heq_γ]
    exact norm_zeroAtInfty_apply_le _ x
  · have hsum : Tendsto (fun i ↦ ∑ γ : Fin M,
        ‖toZeroAtInftyCLM hr' (inclusion hrs (u i γ)) -
          toZeroAtInftyCLM hr' (inclusion hrs (u₀ γ))‖) l (𝓝 0) := by
      have hterm (γ : Fin M) : Tendsto (fun i ↦
          ‖toZeroAtInftyCLM hr' (inclusion hrs (u i γ)) -
            toZeroAtInftyCLM hr' (inclusion hrs (u₀ γ))‖) l (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp
          (((toZeroAtInftyCLM hr').continuous.tendsto _).comp (hhr_tend γ))
      simpa using tendsto_finsetSum Finset.univ fun γ _ ↦ hterm γ
    simpa using (hsum.const_mul Ceq).const_mul L

/-- Difference of `kmWeightedEnergy` with two `C₀` coefficient matrices on the same vector. -/
private lemma abs_kmWeightedEnergy_sub_le (Ac : Matrix (Fin M) (Fin M) ℂ)
    (B₁ B₂ : Fin M → Fin M → C₀(CoordinateSpace d, ℂ))
    (v : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    |kmWeightedEnergy Ac B₁ v - kmWeightedEnergy Ac B₂ v| ≤
      ∑ α : Fin M, ∑ β : Fin M, ‖B₁ α β - B₂ α β‖ * ‖v α‖ * ‖v β‖ := by
  have heq : kmWeightedEnergy Ac B₁ v - kmWeightedEnergy Ac B₂ v =
      ∑ α : Fin M, ∑ β : Fin M,
        (⟪v α, c0MulLp (B₁ α β - B₂ α β) (v β)⟫_ℂ).re := by
    simp only [kmWeightedEnergy_apply, kmMatMulLp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Complex.sub_re, ← inner_sub_right, ← Finset.sum_sub_distrib,
      inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    congr 2
    rw [add_sub_add_left_eq_sub, map_sub, sub_apply]
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_))
  calc |(⟪v α, c0MulLp (B₁ α β - B₂ α β) (v β)⟫_ℂ).re|
      ≤ ‖⟪v α, c0MulLp (B₁ α β - B₂ α β) (v β)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v α‖ * ‖c0MulLp (B₁ α β - B₂ α β) (v β)‖ := norm_inner_le_norm _ _
    _ ≤ ‖v α‖ * (‖B₁ α β - B₂ α β‖ * ‖v β‖) :=
        mul_le_mul_of_nonneg_left (norm_c0MulLp_le _ _) (norm_nonneg _)
    _ = ‖B₁ α β - B₂ α β‖ * ‖v α‖ * ‖v β‖ := by ring

/-- Quadratic expansion of `kmWeightedEnergy` on a difference `v - w`. -/
private lemma kmWeightedEnergy_sub_eq (Ac : Matrix (Fin M) (Fin M) ℂ)
    (B : Fin M → Fin M → C₀(CoordinateSpace d, ℂ))
    (hHerm : ∀ x : CoordinateSpace d, (Matrix.of fun α β ↦ Ac α β + B α β x).IsHermitian)
    (v w : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    kmWeightedEnergy Ac B (fun α ↦ v α - w α) =
      kmWeightedEnergy Ac B v -
        2 * (∑ α : Fin M, (⟪kmMatMulLp Ac B w α, v α⟫_ℂ).re) +
        kmWeightedEnergy Ac B w := by
  have hlin (α : Fin M) : kmMatMulLp Ac B (fun β ↦ v β - w β) α =
      kmMatMulLp Ac B v α - kmMatMulLp Ac B w α := by
    simp only [kmMatMulLp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [smul_sub, map_sub]
    abel
  have h1 : kmWeightedEnergy Ac B (fun α ↦ v α - w α) =
      kmWeightedEnergy Ac B v -
        (∑ α : Fin M, (⟪v α, kmMatMulLp Ac B w α⟫_ℂ).re) -
        (∑ α : Fin M, (⟪w α, kmMatMulLp Ac B v α⟫_ℂ).re) +
        kmWeightedEnergy Ac B w := by
    simp only [kmWeightedEnergy_apply, hlin, inner_sub_left, inner_sub_right, Complex.sub_re,
      Finset.sum_sub_distrib]
    ring
  have hsymm := kmWeightedInner_symm Ac B hHerm v w
  have hconj : ∑ α : Fin M, (⟪v α, kmMatMulLp Ac B w α⟫_ℂ).re =
      ∑ α : Fin M, (⟪kmMatMulLp Ac B w α, v α⟫_ℂ).re := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← inner_conj_symm, Complex.conj_re]
  linarith

/-- Shared setup for energy semicontinuity and strong `H^s` convergence: hermiticity and coercivity
of `A₀(u₀)`, convergence of frozen-coefficient energy differences, and weak cross-term limit. -/
private lemma tendsto_kmWeightedEnergy_diff_and_weak {ι : Type*} {l : Filter ι}
    (S : KmGlobalCoeff d M) {s R : ℝ} (hs : (d : ℝ) / 2 + 1 < s) (hR : 0 ≤ R)
    {u : ι → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {u₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hbd : ∀ᶠ i in l, ∀ α, ‖u i α‖ ≤ R) (hu₀_bd : ∀ α, ‖u₀ α‖ ≤ R)
    (hl2 : ∀ α, Tendsto
      (fun i ↦ (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s)
        (u i α)).toLp) l
      (𝓝 (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s) (u₀ α)).toLp)) :
    let hs0 : (d : ℝ) / 2 < s := by linarith
    let hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
      rw [finrank_euclideanSpace_fin]; linarith
    let B₀ : Fin M → Fin M → C₀(CoordinateSpace d, ℂ) :=
      fun α β ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 u₀ α β)
    (∀ x : CoordinateSpace d,
      (Matrix.of fun α β ↦ S.a0Const α β + B₀ α β x).IsHermitian) ∧
    (∀ (x : CoordinateSpace d) (w : Fin M → ℂ),
      S.c₀ * ∑ α : Fin M, ‖w α‖ ^ 2 ≤
        (dotProduct (star w)
          ((Matrix.of fun α β ↦ S.a0Const α β + B₀ α β x).mulVec w)).re) ∧
    Tendsto (fun i ↦
      |kmWeightedEnergy S.a0Const B₀ (fun α ↦ (u i α).toLp) -
        kmHsEnergy S hs (u i)|) l (𝓝 0) ∧
    Tendsto (fun i ↦
      ∑ α : Fin M,
        (⟪kmMatMulLp S.a0Const B₀ (fun β ↦ (u₀ β).toLp) α, (u i α).toLp⟫_ℂ).re)
      l (𝓝 (kmHsEnergy S hs u₀)) := by
  intro hs0 hs' B₀
  have hs_nn : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  let B : ι → Fin M → Fin M → C₀(CoordinateSpace d, ℂ) :=
    fun i α β ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (u i) α β)
  have hMat₀ (x : CoordinateSpace d) :
      (Matrix.of fun α β ↦ S.a0Const α β + B₀ α β x) = S.mat₀ (kmRep hs0 u₀ x) := by
    ext α β
    simp only [Matrix.of_apply, KmGlobalCoeff.mat₀_apply, B₀]
    rw [toZeroAtInftyCLM_kmMatBessel₀_apply]
  refine ⟨fun x ↦ by rw [hMat₀ x]; exact S.hHerm₀ _,
    fun x w ↦ by rw [hMat₀ x]; exact (S.hCoerc _ w).1, ?_, ?_⟩
  · refine squeeze_zero'
      (g := fun i ↦ ∑ α : Fin M, ∑ β : Fin M, ‖B i α β - B₀ α β‖ * R * R)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hbd.mono fun i hi ↦ ?_) ?_
    · refine (abs_kmWeightedEnergy_sub_le S.a0Const B₀ (B i) (fun α ↦ (u i α).toLp)).trans ?_
      refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ ?_
      have h1 : ‖(u i α).toLp‖ ≤ R := by rw [BesselPotentialSpace.norm_toLp_eq]; exact hi α
      have h2 : ‖(u i β).toLp‖ ≤ R := by rw [BesselPotentialSpace.norm_toLp_eq]; exact hi β
      calc ‖B₀ α β - B i α β‖ * ‖(u i α).toLp‖ * ‖(u i β).toLp‖
          ≤ ‖B₀ α β - B i α β‖ * R * R := by gcongr
        _ = ‖B i α β - B₀ α β‖ * R * R := by rw [norm_sub_rev]
    · have ht (α β : Fin M) :
          Tendsto (fun i ↦ ‖B i α β - B₀ α β‖ * R * R) l (𝓝 0) := by
        have h := tendsto_iff_norm_sub_tendsto_zero.mp
          (tendsto_kmMatBessel₀_toZeroAtInfty_of_tendsto_l2_norm_le
            S hs hbd hu₀_bd hl2 α β)
        simpa only [B, B₀, zero_mul] using (h.mul_const R).mul_const R
      simpa using tendsto_finsetSum Finset.univ fun α _ ↦
        tendsto_finsetSum Finset.univ fun β _ ↦ ht α β
  · have hterm (α : Fin M) : Tendsto (fun i ↦
        (⟪kmMatMulLp S.a0Const B₀ (fun β ↦ (u₀ β).toLp) α, (u i α).toLp⟫_ℂ).re) l
        (𝓝 (⟪kmMatMulLp S.a0Const B₀
          (fun β ↦ (u₀ β).toLp) α, (u₀ α).toLp⟫_ℂ).re) :=
      (Complex.continuous_re.tendsto _).comp (tendsto_inner_toLp_of_tendsto_l2_norm_le hs_nn hR
        (hbd.mono fun i hi ↦ hi α) (hu₀_bd α) (hl2 α) _)
    have hsum := tendsto_finsetSum Finset.univ fun α _ ↦ hterm α
    have hEq : ∑ α : Fin M,
        (⟪kmMatMulLp S.a0Const B₀ (fun β ↦ (u₀ β).toLp) α, (u₀ α).toLp⟫_ℂ).re =
        kmHsEnergy S hs u₀ := by
      simp only [kmHsEnergy_apply, kmWeightedEnergy_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← inner_conj_symm, Complex.conj_re]
    rwa [hEq] at hsum

/-- **Lower semicontinuity of `kmHsEnergy`** under `L²` convergence and uniform `H^s` bound along
any non-bot filter `l`: if `kmHsEnergy S hs (u i) ≤ E` eventually, then
`kmHsEnergy S hs u₀ ≤ E`. -/
theorem kmHsEnergy_le_of_tendsto_l2_norm_le {ι : Type*} {l : Filter ι} [l.NeBot]
    (S : KmGlobalCoeff d M) {s R E : ℝ} (hs : (d : ℝ) / 2 + 1 < s) (hR : 0 ≤ R)
    {u : ι → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {u₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hbd : ∀ᶠ i in l, ∀ α, ‖u i α‖ ≤ R) (hu₀_bd : ∀ α, ‖u₀ α‖ ≤ R)
    (hl2 : ∀ α, Tendsto
      (fun i ↦ (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s)
        (u i α)).toLp) l
      (𝓝 (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s) (u₀ α)).toLp))
    (hE : ∀ᶠ i in l, kmHsEnergy S hs (u i) ≤ E) :
    kmHsEnergy S hs u₀ ≤ E := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; linarith
  let B₀ : Fin M → Fin M → C₀(CoordinateSpace d, ℂ) :=
    fun α β ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 u₀ α β)
  obtain ⟨hHerm₀, hCoerc₀, hB_diff, hweak⟩ :=
    tendsto_kmWeightedEnergy_diff_and_weak S hs hR hbd hu₀_bd hl2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := Metric.tendsto_nhds.mp hB_diff (ε / 2) (half_pos hε)
  have h2 := Metric.tendsto_nhds.mp hweak (ε / 4) (by positivity)
  have hev : ∀ᶠ i in l, kmHsEnergy S hs u₀ ≤ E + ε := by
    filter_upwards [hE, h1, h2] with i hiE hi1 hi2
    rw [Real.dist_eq, sub_zero, abs_abs] at hi1
    rw [Real.dist_eq] at hi2
    have hnn : 0 ≤ kmWeightedEnergy S.a0Const B₀ (fun α ↦ (u i α).toLp - (u₀ α).toLp) :=
      le_trans (mul_nonneg S.hc₀.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (le_kmWeightedEnergy S.a0Const B₀ hCoerc₀ _)
    rw [kmWeightedEnergy_sub_eq S.a0Const B₀ hHerm₀] at hnn
    have hdiff_le : kmWeightedEnergy S.a0Const B₀ (fun α ↦ (u i α).toLp) ≤ E + ε / 2 := by
      linarith [(abs_le.mp hi1.le).2]
    have hcross_le : kmHsEnergy S hs u₀ - ε / 4 ≤
        ∑ α : Fin M,
          (⟪kmMatMulLp S.a0Const B₀ (fun β ↦ (u₀ β).toLp) α,
            (u i α).toLp⟫_ℂ).re := by
      linarith [(abs_le.mp hi2.le).1]
    have hu0_eq :
        kmWeightedEnergy S.a0Const B₀ (fun α ↦ (u₀ α).toLp) = kmHsEnergy S hs u₀ := rfl
    linarith
  exact hev.exists.choose_spec

/-- **Strong `H^s` convergence from `L²` convergence, uniform `H^s` bound, and upper energy
semicontinuity** along any filter `l`. -/
theorem tendsto_hs_of_tendsto_l2_and_energy {ι : Type*} {l : Filter ι}
    (S : KmGlobalCoeff d M) {s R : ℝ} (hs : (d : ℝ) / 2 + 1 < s) (hR : 0 ≤ R)
    {u : ι → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {u₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hbd : ∀ᶠ i in l, ∀ α, ‖u i α‖ ≤ R) (hu₀_bd : ∀ α, ‖u₀ α‖ ≤ R)
    (hl2 : ∀ α, Tendsto
      (fun i ↦ (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s)
        (u i α)).toLp) l
      (𝓝 (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s) (u₀ α)).toLp))
    (hE_up : ∀ ε > 0, ∀ᶠ i in l, kmHsEnergy S hs (u i) ≤ kmHsEnergy S hs u₀ + ε) :
    Tendsto u l (𝓝 u₀) := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; linarith
  let B₀ : Fin M → Fin M → C₀(CoordinateSpace d, ℂ) :=
    fun α β ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 u₀ α β)
  obtain ⟨hHerm₀, hCoerc₀, hB_diff, hweak⟩ :=
    tendsto_kmWeightedEnergy_diff_and_weak S hs hR hbd hu₀_bd hl2
  rw [tendsto_pi_nhds]
  intro γ
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := S.c₀ * ε ^ 2
  have hδ : 0 < δ := mul_pos S.hc₀ (sq_pos_of_pos hε)
  have h1 := Metric.tendsto_nhds.mp hB_diff (δ / 3) (by positivity)
  have h2 := Metric.tendsto_nhds.mp hweak (δ / 6) (by positivity)
  have h3 := hE_up (δ / 3) (by positivity)
  filter_upwards [h1, h2, h3] with i hi1 hi2 hi3
  rw [Real.dist_eq, sub_zero, abs_abs] at hi1
  rw [Real.dist_eq] at hi2
  have hcoerc :=
    le_kmWeightedEnergy S.a0Const B₀ hCoerc₀ (fun α ↦ (u i α).toLp - (u₀ α).toLp)
  rw [kmWeightedEnergy_sub_eq S.a0Const B₀ hHerm₀] at hcoerc
  have hu0_eq :
      kmWeightedEnergy S.a0Const B₀ (fun α ↦ (u₀ α).toLp) = kmHsEnergy S hs u₀ := rfl
  have hsq_sum : S.c₀ * ∑ α : Fin M, ‖(u i α).toLp - (u₀ α).toLp‖ ^ 2 < δ := by
    linarith [(abs_lt.mp hi1).2, (abs_lt.mp hi2).1]
  have hsingle : ‖u i γ - u₀ γ‖ ^ 2 < ε ^ 2 := by
    have hle_sum : ‖u i γ - u₀ γ‖ ^ 2 ≤
        ∑ α : Fin M, ‖(u i α).toLp - (u₀ α).toLp‖ ^ 2 := by
      have heq_γ : ‖u i γ - u₀ γ‖ = ‖(u i γ).toLp - (u₀ γ).toLp‖ := by
        rw [← BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.toLp_sub]
      rw [heq_γ]
      exact Finset.single_le_sum (f := fun α ↦ ‖(u i α).toLp - (u₀ α).toLp‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ γ)
    have hmul : S.c₀ * ‖u i γ - u₀ γ‖ ^ 2 < S.c₀ * ε ^ 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle_sum S.hc₀.le) hsq_sum
    exact lt_of_mul_lt_mul_left hmul S.hc₀.le
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (u i γ - u₀ γ)]

end WeakAndEnergyConvergence

section TimeReversal

variable {d M : ℕ}

/-- Time reversal preserves `kmHsEnergy` identically. -/
theorem kmHsEnergy_timeReverse (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    kmHsEnergy S.timeReverse hs U = kmHsEnergy S hs U := by
  simp only [kmHsEnergy_apply, kmMatBessel₀_apply, KmGlobalCoeff.timeReverse_a0Const,
    KmGlobalCoeff.timeReverse_G₀]

/-- Time reversal negates the mollified ODE right-hand side `kmMollRhs`. -/
theorem kmMollRhs_timeReverse (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {ε : ℝ} (hε : 0 < ε) (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    kmMollRhs S.timeReverse hs ε hε U = -kmMollRhs S hs ε hε U := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; linarith
  funext α
  rw [Pi.neg_apply, kmMollRhs_apply, kmMollRhs_apply]
  have hF (β : Fin M) : kmVecBesselF S.timeReverse hs0 U β = -kmVecBesselF S hs0 U β := by
    refine toZeroAtInftyCLM_injective hs' (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
    rw [map_neg, FunLike.coe_neg, Pi.neg_apply,
      toZeroAtInftyCLM_kmVecBesselF_apply, toZeroAtInftyCLM_kmVecBesselF_apply,
      KmGlobalCoeff.timeReverse_gF, neg_apply]
  have hFlux (β : Fin M) :
      kmMollFlux S.timeReverse hs ε hε U β = -kmMollFlux S hs ε hε U β := by
    rw [kmMollFlux_apply, kmMollFlux_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_neg]
    congr 1
    refine toZeroAtInftyCLM_injective hs' (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
    rw [map_neg, FunLike.coe_neg, Pi.neg_apply,
      toZeroAtInftyCLM_kmApplyMatBessel_apply, toZeroAtInftyCLM_kmApplyMatBessel_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [toZeroAtInftyCLM_kmMatBessel_apply, toZeroAtInftyCLM_kmMatBessel_apply,
      KmGlobalCoeff.timeReverse_aConst, KmGlobalCoeff.timeReverse_G, Matrix.neg_apply, neg_apply]
    ring
  have hV : (fun β ↦ kmVecBesselF S.timeReverse hs0 U β -
        kmMollFlux S.timeReverse hs ε hε U β) =
      fun β ↦ -(kmVecBesselF S hs0 U β - kmMollFlux S hs ε hε U β) := by
    funext β; rw [hF β, hFlux β]; abel
  rw [hV]
  refine toZeroAtInftyCLM_injective hs' (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  rw [map_neg, FunLike.coe_neg, Pi.neg_apply,
    toZeroAtInftyCLM_kmApplyMatBessel_apply, toZeroAtInftyCLM_kmApplyMatBessel_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [toZeroAtInftyCLM_kmMatBesselInv_apply, toZeroAtInftyCLM_kmMatBesselInv_apply,
    map_neg, FunLike.coe_neg, Pi.neg_apply, KmGlobalCoeff.timeReverse_a0InvConst,
    KmGlobalCoeff.timeReverse_gInv]
  ring

end TimeReversal

section GlobalSolution

variable {d M : ℕ}

/-- Injectivity of the Bessel potential embedding `H^r(ℝ^d, ℂ) → H^0(ℝ^d, ℂ)` for `0 ≤ r`. -/
theorem km_inclusion_injective {r : ℝ} (hr : 0 ≤ r) :
    Function.Injective (inclusion (E := CoordinateSpace d) (G := ℂ) (p := 2) hr) := by
  intro u v huv
  have hsub : inclusion hr (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hF0 : (𝓕 (inclusion hr (u - v)).toLp :
      Lp ℂ 2 (volume : Measure (CoordinateSpace d))) = 0 := by
    rw [hsub, ← BesselPotentialSpace.toLpₗᵢ_apply, map_zero]
    exact (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).map_zero
  have hF : (𝓕 (u - v).toLp : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) = 0 := by
    apply Lp.ext
    filter_upwards [fourier_toLp_ae_eq_weight_mul_fourier_inclusion hr (u - v),
      Lp.coeFn_zero ℂ 2 (volume : Measure (CoordinateSpace d))] with ξ h1 h0
    rw [hF0] at h1
    rw [h1, h0, Pi.zero_apply, mul_zero]
  have htoLp : (u - v).toLp = 0 :=
    (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).injective (by
      rw [(Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).map_zero]; exact hF)
  have huv0 : u - v = 0 :=
    (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ r 2).injective (by
      rw [BesselPotentialSpace.toLpₗᵢ_apply, map_zero]; exact htoLp)
  exact sub_eq_zero.mp huv0

/-- Fundamental theorem of calculus on a compact interval `Icc a b` for a continuous function
into a Banach space: `u ↦ ∫ τ in a..u, f τ` has derivative `f t` within `Icc a b` at every
`t ∈ Icc a b`. -/
theorem hasDerivWithinAt_intervalIntegral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ τ in a..u, f τ) (f t) (Set.Icc a b) t := by
  let g : ℝ → E := fun τ ↦ f (Set.projIcc a b hab τ : ℝ)
  have hg_cont : Continuous g :=
    hf.comp_continuous (continuous_subtype_val.comp
      (continuous_projIcc (a := a) (b := b) (h := hab))) (fun τ ↦ (Set.projIcc a b hab τ).2)
  have hderiv : HasDerivWithinAt (fun u ↦ ∫ τ in a..u, g τ) (g t) (Set.Icc a b) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable a t)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).hasDerivWithinAt
  have hgt : g t = f t := by
    simp only [g, congrArg Subtype.val (Set.projIcc_of_mem hab ht)]
  rw [hgt] at hderiv
  refine hderiv.congr (fun u hu ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Set.Icc a b := by
      rw [Set.uIcc_of_le hu.1] at hτ
      exact ⟨hτ.1, hτ.2.trans hu.2⟩
    simp only [g, congrArg Subtype.val (Set.projIcc_of_mem hab hτ_mem)]
  · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Set.Icc a b := by
      rw [Set.uIcc_of_le ht.1] at hτ
      exact ⟨hτ.1, hτ.2.trans ht.2⟩
    simp only [g, congrArg Subtype.val (Set.projIcc_of_mem hab hτ_mem)]

/-- Uniqueness for bounded `H^s` solutions of the globalized quasilinear system on `[0, T]`. -/
theorem km_global_unique_of_bound (S : KmGlobalCoeff d M) {s T R : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (hR : 0 ≤ R) {u v : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {du dv : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)}
    (hbd : ∀ t ∈ Set.Icc 0 T, ∀ α, ‖u t α‖ ≤ R ∧ ‖v t α‖ ≤ R)
    (h0 : u 0 = v 0)
    (hderiv_u : ∀ t ∈ Set.Icc 0 T, ∀ α,
      HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (u τ α))
        (du t α) (Set.Icc 0 T) t)
    (hderiv_v : ∀ t ∈ Set.Icc 0 T, ∀ α,
      HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (v τ α))
        (dv t α) (Set.Icc 0 T) t)
    (hpde_u : ∀ t ∈ Set.Icc 0 T, ∀ α,
      kmApplyMatBessel (by linarith) S.a0Const
          (kmMatBessel₀ S (by linarith)
            (fun β ↦ inclusion (sub_le_self s zero_le_one) (u t β)))
          (du t) α =
        kmVecBesselF S (by linarith)
          (fun β ↦ inclusion (sub_le_self s zero_le_one) (u t β)) α -
        kmMollFluxSub1 S hs 0 (u t) α)
    (hpde_v : ∀ t ∈ Set.Icc 0 T, ∀ α,
      kmApplyMatBessel (by linarith) S.a0Const
          (kmMatBessel₀ S (by linarith)
            (fun β ↦ inclusion (sub_le_self s zero_le_one) (v t β)))
          (dv t) α =
        kmVecBesselF S (by linarith)
          (fun β ↦ inclusion (sub_le_self s zero_le_one) (v t β)) α -
        kmMollFluxSub1 S hs 0 (v t) α) :
    ∀ t ∈ Set.Icc 0 T, u t = v t := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hσ_pos : 0 < min (s - 1) 1 :=
    lt_min (by linarith [Nat.cast_nonneg (α := ℝ) d]) zero_lt_one
  obtain ⟨C, _, hC⟩ := exists_km_l2_diff_estimate S hs (T := T) hR
  have hdiff := hC 0 0 le_rfl le_rfl u v du dv hbd
    (fun t ht α ↦ ⟨hderiv_u t ht α, hderiv_v t ht α⟩) hpde_u hpde_v
  intro t ht
  have hle0 : (∑ α : Fin M, ‖inclusion hs0 (u t α - v t α)‖ ^ 2) ≤ 0 := by
    have h1 := hdiff t ht
    rw [h0, Real.zero_rpow hσ_pos.ne'] at h1
    simpa only [sub_self, map_zero, norm_zero, sq, mul_zero,
      Finset.sum_const_zero, add_zero] using h1
  funext α
  have hα_sq : ‖inclusion hs0 (u t α - v t α)‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun β ↦ ‖inclusion hs0 (u t β - v t β)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)).trans hle0
  have hα_zero : inclusion hs0 (u t α - v t α) = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg (inclusion hs0 (u t α - v t α))]
  exact sub_eq_zero.mp (km_inclusion_injective hs0 (by rw [hα_zero, map_zero]))

/-- Uniqueness for continuous `H^s` solutions of the globalized quasilinear system on `[0, T]`. -/
theorem km_global_unique (S : KmGlobalCoeff d M) {s T : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {u v : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {du dv : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)}
    (hu_cont : ContinuousOn u (Set.Icc 0 T)) (hv_cont : ContinuousOn v (Set.Icc 0 T))
    (h0 : u 0 = v 0)
    (hderiv_u : ∀ t ∈ Set.Icc 0 T, ∀ α,
      HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (u τ α))
        (du t α) (Set.Icc 0 T) t)
    (hderiv_v : ∀ t ∈ Set.Icc 0 T, ∀ α,
      HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (v τ α))
        (dv t α) (Set.Icc 0 T) t)
    (hpde_u : ∀ t ∈ Set.Icc 0 T, ∀ α,
      kmApplyMatBessel (by linarith) S.a0Const
          (kmMatBessel₀ S (by linarith)
            (fun β ↦ inclusion (sub_le_self s zero_le_one) (u t β)))
          (du t) α =
        kmVecBesselF S (by linarith)
          (fun β ↦ inclusion (sub_le_self s zero_le_one) (u t β)) α -
        kmMollFluxSub1 S hs 0 (u t) α)
    (hpde_v : ∀ t ∈ Set.Icc 0 T, ∀ α,
      kmApplyMatBessel (by linarith) S.a0Const
          (kmMatBessel₀ S (by linarith)
            (fun β ↦ inclusion (sub_le_self s zero_le_one) (v t β)))
          (dv t) α =
        kmVecBesselF S (by linarith)
          (fun β ↦ inclusion (sub_le_self s zero_le_one) (v t β)) α -
        kmMollFluxSub1 S hs 0 (v t) α) :
    ∀ t ∈ Set.Icc 0 T, u t = v t := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  set R : ℝ := max (max R₁ R₂) 0
  have hbd : ∀ t ∈ Set.Icc 0 T, ∀ α, ‖u t α‖ ≤ R ∧ ‖v t α‖ ≤ R := fun t ht α ↦
    ⟨((norm_le_pi_norm (u t) α).trans (hR₁ t ht)).trans
        ((le_max_left R₁ R₂).trans (le_max_left _ _)),
     ((norm_le_pi_norm (v t) α).trans (hR₂ t ht)).trans
        ((le_max_right R₁ R₂).trans (le_max_left _ _))⟩
  exact km_global_unique_of_bound S hs (le_max_right _ _) hbd h0
    hderiv_u hderiv_v hpde_u hpde_v

/-- Mollified approximation sequence `u n` (at `ε_n = 1/(n+1)`) and its uniform-in-`L²` limit `U`
on `[0, T_unif]`, together with the `H^s` ball bound, upper `kmHsEnergy` bound, and explicit
`O((n+1)^{-σ})` uniform `L²` convergence rate. -/
theorem km_mollified_limit_seq (S : KmGlobalCoeff d M) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    ∃ (R Φ T_unif : ℝ) (u : ℕ → ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
      (U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)),
      0 ≤ R ∧ 0 < Φ ∧ 0 < T_unif ∧ U 0 = U₀ ∧
      (∀ n, u n 0 = U₀ ∧ ContinuousOn (u n) (Set.Icc 0 T_unif) ∧
        (∀ t ∈ Set.Icc 0 T_unif, ∀ α,
          HasDerivWithinAt (fun τ ↦ u n τ α)
            (kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity) (u n t) α)
            (Set.Icc 0 T_unif) t) ∧
        (∀ t ∈ Set.Icc 0 T_unif, ∀ α, ‖u n t α‖ ≤ R)) ∧
      (∀ t ∈ Set.Icc 0 T_unif, ∀ α, ‖U t α‖ ≤ R) ∧
      (∀ t ∈ Set.Icc 0 T_unif, kmHsEnergy S hs (U t) ≤ kmHsEnergy S hs U₀ + Φ * t) ∧
      ∃ C_rate : ℝ, 0 ≤ C_rate ∧ ∀ n, ∀ t ∈ Set.Icc 0 T_unif, ∀ α,
        ‖inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s)
          (u n t α - U t α)‖ ≤ C_rate * (1 / ((n : ℝ) + 1)) ^ min (s - 1) 1 := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  set σ : ℝ := min (s - 1) 1
  have hσ_pos : 0 < σ := lt_min (by linarith [Nat.cast_nonneg (α := ℝ) d]) zero_lt_one
  obtain ⟨Rsq, Φ, T_unif, hRsq, hΦ, hT_unif, hmoll⟩ := exists_km_mollified_solution S hs U₀
  set R : ℝ := Real.sqrt (Rsq / 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  choose u hu0 hu_cont hu_deriv hu_bd using fun n : ℕ ↦ hmoll (ε n) (hε_pos n)
  have hu_norm (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 T_unif) (α : Fin M) :
      ‖u n t α‖ ≤ R := by
    have hsq : ‖u n t α‖ ^ 2 ≤ Rsq / 2 :=
      (Finset.single_le_sum (f := fun β ↦ ‖u n t β‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)).trans (hu_bd n t ht).1
    rw [← Real.sqrt_sq (norm_nonneg (u n t α))]
    exact Real.sqrt_le_sqrt hsq
  obtain ⟨C_diff, hC_diff0, hdiff⟩ := exists_km_l2_diff_estimate S hs (T := T_unif) hR
  have hpair (n m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 T_unif) (α : Fin M) :
      ‖(inclusion hs0 (u n t α)).toLp - (inclusion hs0 (u m t α)).toLp‖ ≤
        Real.sqrt C_diff * ((ε n) ^ σ + (ε m) ^ σ) := by
    have hderiv_sub (k : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc 0 T_unif) (β : Fin M) :
        HasDerivWithinAt (fun r ↦ inclusion hle (u k r β))
          (inclusion hle (kmMollRhs S hs (ε k) (hε_pos k) (u k τ) β)) (Set.Icc 0 T_unif) τ :=
      (inclusion (E := CoordinateSpace d) (G := ℂ) hle).restrictScalars ℝ
        |>.hasFDerivAt.comp_hasDerivWithinAt τ (hu_deriv k τ hτ β)
    have hpde_sub (k : ℕ) (τ : ℝ) (_ : τ ∈ Set.Icc 0 T_unif) (β : Fin M) :
        kmApplyMatBessel (by linarith) S.a0Const
            (kmMatBessel₀ S (by linarith) (fun γ ↦ inclusion hle (u k τ γ)))
            (fun γ ↦ inclusion hle (kmMollRhs S hs (ε k) (hε_pos k) (u k τ) γ)) β =
          kmVecBesselF S (by linarith) (fun γ ↦ inclusion hle (u k τ γ)) β -
          kmMollFluxSub1 S hs (ε k) (u k τ) β :=
      kmApplyMatBessel_mat₀_inclusion_kmMollRhs S hs (ε k) (hε_pos k) (u k τ) β
    have h1 := hdiff (ε n) (ε m) (hε_pos n).le (hε_pos m).le (u n) (u m)
      (fun τ β ↦ inclusion hle (kmMollRhs S hs (ε n) (hε_pos n) (u n τ) β))
      (fun τ β ↦ inclusion hle (kmMollRhs S hs (ε m) (hε_pos m) (u m τ) β))
      (fun τ hτ β ↦ ⟨hu_norm n τ hτ β, hu_norm m τ hτ β⟩)
      (fun τ hτ β ↦ ⟨hderiv_sub n τ hτ β, hderiv_sub m τ hτ β⟩)
      (hpde_sub n) (hpde_sub m) t ht
    rw [hu0 n, hu0 m] at h1
    simp only [sub_self, map_zero, norm_zero, sq, mul_zero, Finset.sum_const_zero, zero_add] at h1
    have hsq_le : ‖inclusion hs0 (u n t α - u m t α)‖ ^ 2 ≤
        (Real.sqrt C_diff * ((ε n) ^ σ + (ε m) ^ σ)) ^ 2 := by
      calc ‖inclusion hs0 (u n t α - u m t α)‖ ^ 2
          ≤ ∑ β : Fin M, ‖inclusion hs0 (u n t β - u m t β)‖ ^ 2 :=
            Finset.single_le_sum (f := fun β ↦ ‖inclusion hs0 (u n t β - u m t β)‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
        _ ≤ C_diff * ((ε n) ^ σ + (ε m) ^ σ) ^ 2 := by simpa only [sq] using h1
        _ = (Real.sqrt C_diff * ((ε n) ^ σ + (ε m) ^ σ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hC_diff0]
    have hnorm_le : ‖inclusion hs0 (u n t α - u m t α)‖ ≤
        Real.sqrt C_diff * ((ε n) ^ σ + (ε m) ^ σ) := by
      have hnn : 0 ≤ Real.sqrt C_diff * ((ε n) ^ σ + (ε m) ^ σ) :=
        mul_nonneg (Real.sqrt_nonneg _)
          (add_nonneg (Real.rpow_nonneg (hε_pos n).le σ) (Real.rpow_nonneg (hε_pos m).le σ))
      nlinarith [norm_nonneg (inclusion hs0 (u n t α - u m t α))]
    rwa [← BesselPotentialSpace.norm_toLp_eq, map_sub, BesselPotentialSpace.toLp_sub] at hnorm_le
  have hpow_tend : Tendsto (fun n : ℕ ↦ (ε n) ^ σ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ ↦ (ε n) ^ σ) atTop (𝓝 ((0 : ℝ) ^ σ)) :=
      (Real.continuousAt_rpow_const 0 σ (Or.inr hσ_pos.le)).tendsto.comp h1
    rwa [Real.zero_rpow hσ_pos.ne'] at h2
  have hex_U (t : ℝ) (ht : t ∈ Set.Icc 0 T_unif) (α : Fin M) :
      ∃ U_val : H^{s}(CoordinateSpace d, ℂ),
        ‖U_val‖ ≤ R ∧
        Tendsto (fun n ↦ (inclusion hs0 (u n t α)).toLp) atTop
          (𝓝 (inclusion hs0 U_val).toLp) ∧
        ∀ n, ‖inclusion hs0 (u n t α - U_val)‖ ≤ Real.sqrt C_diff * (ε n) ^ σ := by
    have hcauchy : CauchySeq (fun n ↦ (inclusion hs0 (u n t α)).toLp) := by
      rw [Metric.cauchySeq_iff]
      intro η hη
      have hsc_tend : Tendsto (fun n ↦ Real.sqrt C_diff * (ε n) ^ σ) atTop (𝓝 0) := by
        simpa only [mul_zero] using hpow_tend.const_mul (Real.sqrt C_diff)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsc_tend) (η / 2) (half_pos hη)
      refine ⟨N, fun n hn m hm ↦ ?_⟩
      rw [dist_eq_norm]
      have hn' : Real.sqrt C_diff * (ε n) ^ σ < η / 2 := by
        have h := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (Real.rpow_nonneg (hε_pos n).le σ))] at h
        exact h
      have hm' : Real.sqrt C_diff * (ε m) ^ σ < η / 2 := by
        have h := hN m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (Real.rpow_nonneg (hε_pos m).le σ))] at h
        exact h
      calc ‖(inclusion hs0 (u n t α)).toLp - (inclusion hs0 (u m t α)).toLp‖
          ≤ Real.sqrt C_diff * ((ε n) ^ σ + (ε m) ^ σ) := hpair n m t ht α
        _ = Real.sqrt C_diff * (ε n) ^ σ + Real.sqrt C_diff * (ε m) ^ σ := by ring
        _ < η / 2 + η / 2 := add_lt_add hn' hm'
        _ = η := add_halves η
    obtain ⟨v_lim, hv_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
    obtain ⟨U_val, hU_lp, hU_norm⟩ := exists_bessel_of_tendsto_l2_norm_le hs0 hR
      (fun n ↦ u n t α) (fun n ↦ hu_norm n t ht α) v_lim hv_tend
    refine ⟨U_val, hU_norm, hU_lp.symm ▸ hv_tend, fun n ↦ ?_⟩
    rw [← BesselPotentialSpace.norm_toLp_eq, map_sub, BesselPotentialSpace.toLp_sub, hU_lp]
    have hlhs : Tendsto (fun m ↦ ‖(inclusion hs0 (u n t α)).toLp -
        (inclusion hs0 (u m t α)).toLp‖) atTop
        (𝓝 ‖(inclusion hs0 (u n t α)).toLp - v_lim‖) :=
      ((continuous_const.sub continuous_id).norm.tendsto v_lim).comp hv_tend
    have hrhs : Tendsto (fun m ↦ Real.sqrt C_diff * ((ε n) ^ σ + (ε m) ^ σ))
        atTop (𝓝 (Real.sqrt C_diff * (ε n) ^ σ)) := by
      simpa only [add_zero] using (hpow_tend.const_add ((ε n) ^ σ)).const_mul (Real.sqrt C_diff)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun m ↦ hpair n m t ht α)
  let U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) := fun t α ↦
    if ht : t ∈ Set.Icc 0 T_unif then (hex_U t ht α).choose else U₀ α
  have hU_spec (t : ℝ) (ht : t ∈ Set.Icc 0 T_unif) (α : Fin M) :
      ‖U t α‖ ≤ R ∧
      Tendsto (fun n ↦ (inclusion hs0 (u n t α)).toLp) atTop
        (𝓝 (inclusion hs0 (U t α)).toLp) ∧
      ∀ n, ‖inclusion hs0 (u n t α - U t α)‖ ≤ Real.sqrt C_diff * (ε n) ^ σ := by
    simp only [U, ht, ↓reduceDIte]
    exact (hex_U t ht α).choose_spec
  have hU0 : U 0 = U₀ := by
    funext α
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T_unif := ⟨le_rfl, hT_unif.le⟩
    have h1 := (hU_spec 0 h0_mem α).2.1
    have h2 : Tendsto (fun n ↦ (inclusion hs0 (u n 0 α)).toLp) atTop
        (𝓝 (inclusion hs0 (U₀ α)).toLp) := by
      simp only [hu0]; exact tendsto_const_nhds
    have hlp_eq : (inclusion hs0 (U 0 α)).toLp = (inclusion hs0 (U₀ α)).toLp :=
      tendsto_nhds_unique h1 h2
    have hinc_eq : inclusion hs0 (U 0 α) = inclusion hs0 (U₀ α) :=
      (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ 0 2).injective (by
        rw [BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLpₗᵢ_apply]
        exact hlp_eq)
    exact km_inclusion_injective hs0 hinc_eq
  refine ⟨R, Φ, T_unif, u, U, hR, hΦ, hT_unif, hU0,
    fun n ↦ ⟨hu0 n, hu_cont n, hu_deriv n, hu_norm n⟩,
    fun t ht α ↦ (hU_spec t ht α).1,
    fun t ht ↦ kmHsEnergy_le_of_tendsto_l2_norm_le S hs hR
      (Eventually.of_forall fun n α ↦ hu_norm n t ht α)
      (fun α ↦ (hU_spec t ht α).1)
      (fun α ↦ (hU_spec t ht α).2.1)
      (Eventually.of_forall fun n ↦ (hu_bd n t ht).2),
    Real.sqrt C_diff, Real.sqrt_nonneg _, fun n t ht α ↦ (hU_spec t ht α).2.2 n⟩

/-- Uniform `H^r` convergence and `H^r` continuity of the limit curve `U` on `[0, T]` for every
intermediate Sobolev regularity `0 ≤ r < s`. -/
theorem km_limit_continuousOn_lower {s T R C_rate : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (hR : 0 ≤ R) (hC : 0 ≤ C_rate)
    {u : ℕ → ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hu_cont : ∀ n, ContinuousOn (u n) (Set.Icc 0 T))
    (hu_bd : ∀ n, ∀ t ∈ Set.Icc 0 T, ∀ α, ‖u n t α‖ ≤ R)
    (hU_bd : ∀ t ∈ Set.Icc 0 T, ∀ α, ‖U t α‖ ≤ R)
    (hrate : ∀ n, ∀ t ∈ Set.Icc 0 T, ∀ α,
      ‖inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s)
        (u n t α - U t α)‖ ≤ C_rate * (1 / ((n : ℝ) + 1)) ^ min (s - 1) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hrs : r < s) :
    (∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 T, ∀ α,
      ‖inclusion hrs.le (u n t α - U t α)‖ < η) ∧
    ∀ α : Fin M, ContinuousOn (fun t ↦ inclusion hrs.le (U t α)) (Set.Icc 0 T) := by
  have hs_pos : 0 < s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  set σ : ℝ := min (s - 1) 1
  have hσ_pos : 0 < σ := lt_min (by linarith [Nat.cast_nonneg (α := ℝ) d]) zero_lt_one
  have hθ_pos : 0 < 1 - r / s := sub_pos.mpr ((div_lt_one hs_pos).mpr hrs)
  have hbound (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (α : Fin M) :
      ‖inclusion hrs.le (u n t α - U t α)‖ ≤
        (C_rate * (1 / ((n : ℝ) + 1)) ^ σ) ^ (1 - r / s) * (2 * R) ^ (r / s) := by
    have hsub_le : ‖u n t α - U t α‖ ≤ 2 * R := by
      calc ‖u n t α - U t α‖ ≤ ‖u n t α‖ + ‖U t α‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hu_bd n t ht α) (hU_bd t ht α)
        _ = 2 * R := by ring
    refine (norm_inclusion_le_rpow_mul_rpow hr0 hrs.le hs_pos (u n t α - U t α)).trans ?_
    exact mul_le_mul
      (Real.rpow_le_rpow (norm_nonneg _) (hrate n t ht α) hθ_pos.le)
      (Real.rpow_le_rpow (norm_nonneg _) hsub_le (div_nonneg hr0 hs_pos.le))
      (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (mul_nonneg hC (Real.rpow_nonneg (by positivity) σ)) _)
  have hunif : ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 T, ∀ α,
      ‖inclusion hrs.le (u n t α - U t α)‖ < η := by
    intro η hη
    have hpow : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ σ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (Real.continuousAt_rpow_const 0 σ (Or.inr hσ_pos.le)).tendsto.comp h1
      rwa [Real.zero_rpow hσ_pos.ne'] at h2
    have hseq : Tendsto (fun n : ℕ ↦
        (C_rate * (1 / ((n : ℝ) + 1)) ^ σ) ^ (1 - r / s) *
          (2 * R) ^ (r / s)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ C_rate * (1 / ((n : ℝ) + 1)) ^ σ) atTop (𝓝 0) := by
        simpa only [mul_zero] using hpow.const_mul C_rate
      have h2 := (Real.continuousAt_rpow_const 0 (1 - r / s) (Or.inr hθ_pos.le)).tendsto.comp h1
      rw [Real.zero_rpow hθ_pos.ne'] at h2
      simpa only [Function.comp_def, zero_mul] using h2.mul_const ((2 * R) ^ (r / s))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hseq) η hη
    refine ⟨N, fun n hn t ht α ↦ (hbound n t ht α).trans_lt ?_⟩
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (mul_nonneg hC (Real.rpow_nonneg (by positivity) σ)) _)
      (Real.rpow_nonneg (by positivity) _))] at h
    exact h
  refine ⟨hunif, fun α t₀ ht₀ ↦ Metric.continuousWithinAt_iff.mpr fun η hη ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (η / 3) (by positivity)
  have hcontN : ContinuousWithinAt (fun t ↦ inclusion hrs.le (u N t α)) (Set.Icc 0 T) t₀ :=
    ((inclusion (E := CoordinateSpace d) (G := ℂ) hrs.le).continuous.continuousAt
      |>.comp_continuousWithinAt
      ((continuous_apply α).continuousAt.comp_continuousWithinAt (hu_cont N t₀ ht₀)))
  obtain ⟨δ, hδ, hδ_le⟩ := Metric.continuousWithinAt_iff.mp hcontN (η / 3) (by positivity)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖inclusion hrs.le (U t α) - inclusion hrs.le (u N t α)‖ < η / 3 := by
    rw [norm_sub_rev, ← map_sub]
    exact hN N le_rfl t ht α
  have h2 : ‖inclusion hrs.le (u N t α) - inclusion hrs.le (u N t₀ α)‖ < η / 3 := by
    simpa only [dist_eq_norm] using hδ_le ht hdist
  have h3 : ‖inclusion hrs.le (u N t₀ α) - inclusion hrs.le (U t₀ α)‖ < η / 3 := by
    rw [← map_sub]
    exact hN N le_rfl t₀ ht₀ α
  have htri : ‖inclusion hrs.le (U t α) - inclusion hrs.le (U t₀ α)‖ ≤
      ‖inclusion hrs.le (U t α) - inclusion hrs.le (u N t α)‖ +
      ‖inclusion hrs.le (u N t α) - inclusion hrs.le (u N t₀ α)‖ +
      ‖inclusion hrs.le (u N t₀ α) - inclusion hrs.le (U t₀ α)‖ := by
    have heq : inclusion hrs.le (U t α) - inclusion hrs.le (U t₀ α) =
        (inclusion hrs.le (U t α) - inclusion hrs.le (u N t α)) +
        (inclusion hrs.le (u N t α) - inclusion hrs.le (u N t₀ α)) +
        (inclusion hrs.le (u N t₀ α) - inclusion hrs.le (U t₀ α)) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- If two sequences of mollified solutions of the same global system `S` converge in `L²`
pointwise on `[0, δ]` and share the same limit at `0`, their limits coincide on `[0, δ]`. -/
private lemma km_mollified_seq_eq_of_l2_tendsto (S : KmGlobalCoeff d M) {s δ R : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hR : 0 ≤ R)
    {a b : ℕ → ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {A B : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (ha_deriv : ∀ n, ∀ τ ∈ Set.Icc 0 δ, ∀ α,
      HasDerivWithinAt (fun r ↦ a n r α)
        (kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity) (a n τ) α) (Set.Icc 0 δ) τ)
    (hb_deriv : ∀ n, ∀ τ ∈ Set.Icc 0 δ, ∀ α,
      HasDerivWithinAt (fun r ↦ b n r α)
        (kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity) (b n τ) α) (Set.Icc 0 δ) τ)
    (ha_bd : ∀ n, ∀ τ ∈ Set.Icc 0 δ, ∀ α, ‖a n τ α‖ ≤ R)
    (hb_bd : ∀ n, ∀ τ ∈ Set.Icc 0 δ, ∀ α, ‖b n τ α‖ ≤ R)
    (ha_lim : ∀ τ ∈ Set.Icc 0 δ, ∀ α,
      Tendsto (fun n ↦ (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s)
          (a n τ α)).toLp) atTop
        (𝓝 (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s) (A τ α)).toLp))
    (hb_lim : ∀ τ ∈ Set.Icc 0 δ, ∀ α,
      Tendsto (fun n ↦ (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s)
          (b n τ α)).toLp) atTop
        (𝓝 (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s) (B τ α)).toLp))
    (h0 : A 0 = B 0) :
    ∀ τ ∈ Set.Icc 0 δ, A τ = B τ := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  set σ : ℝ := min (s - 1) 1
  have hσ_pos : 0 < σ := lt_min (by linarith [Nat.cast_nonneg (α := ℝ) d]) zero_lt_one
  obtain ⟨C, _, hdiff⟩ := exists_km_l2_diff_estimate S hs (T := δ) hR
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  intro τ hτ
  have hbound (n : ℕ) :
      (∑ α : Fin M, ‖inclusion hs0 (a n τ α - b n τ α)‖ ^ 2) ≤
        C * ((∑ α : Fin M, ‖inclusion hs0 (a n 0 α - b n 0 α)‖ ^ 2) +
          ((ε n) ^ σ + (ε n) ^ σ) ^ 2) := by
    have hderiv_sub (f : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
        (hf : ∀ r ∈ Set.Icc 0 δ, ∀ α,
          HasDerivWithinAt (fun t ↦ f t α) (kmMollRhs S hs (ε n) (hε_pos n) (f r) α)
            (Set.Icc 0 δ) r) (r : ℝ) (hr : r ∈ Set.Icc 0 δ) (α : Fin M) :
        HasDerivWithinAt (fun t ↦ inclusion hle (f t α))
          (inclusion hle (kmMollRhs S hs (ε n) (hε_pos n) (f r) α)) (Set.Icc 0 δ) r :=
      (inclusion (E := CoordinateSpace d) (G := ℂ) hle).restrictScalars ℝ
        |>.hasFDerivAt.comp_hasDerivWithinAt r (hf r hr α)
    exact hdiff (ε n) (ε n) (hε_pos n).le (hε_pos n).le (a n) (b n)
      (fun r β ↦ inclusion hle (kmMollRhs S hs (ε n) (hε_pos n) (a n r) β))
      (fun r β ↦ inclusion hle (kmMollRhs S hs (ε n) (hε_pos n) (b n r) β))
      (fun r hr β ↦ ⟨ha_bd n r hr β, hb_bd n r hr β⟩)
      (fun r hr β ↦
        ⟨hderiv_sub (a n) (ha_deriv n) r hr β, hderiv_sub (b n) (hb_deriv n) r hr β⟩)
      (fun r _ β ↦
        kmApplyMatBessel_mat₀_inclusion_kmMollRhs S hs (ε n) (hε_pos n) (a n r) β)
      (fun r _ β ↦
        kmApplyMatBessel_mat₀_inclusion_kmMollRhs S hs (ε n) (hε_pos n) (b n r) β) τ hτ
  have hsum_tend (r : ℝ) (hr : r ∈ Set.Icc 0 δ) :
      Tendsto (fun n ↦ ∑ α : Fin M, ‖inclusion hs0 (a n r α - b n r α)‖ ^ 2) atTop
        (𝓝 (∑ α : Fin M, ‖inclusion hs0 (A r α - B r α)‖ ^ 2)) := by
    refine tendsto_finsetSum Finset.univ fun α _ ↦ ?_
    have hsub := (ha_lim r hr α).sub (hb_lim r hr α)
    have hnorm := hsub.norm.pow 2
    refine hnorm.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans ?_
    · rw [← BesselPotentialSpace.toLp_sub, ← map_sub, BesselPotentialSpace.norm_toLp_eq]
    · rw [← BesselPotentialSpace.toLp_sub, ← map_sub, BesselPotentialSpace.norm_toLp_eq]
  have hrhs_tend : Tendsto (fun n ↦
      C * ((∑ α : Fin M, ‖inclusion hs0 (a n 0 α - b n 0 α)‖ ^ 2) +
        ((ε n) ^ σ + (ε n) ^ σ) ^ 2)) atTop (𝓝 0) := by
    have h0_tend : Tendsto (fun n ↦ ∑ α : Fin M, ‖inclusion hs0 (a n 0 α - b n 0 α)‖ ^ 2)
        atTop (𝓝 0) := by
      have h := hsum_tend 0 ⟨le_rfl, hτ.1.trans hτ.2⟩
      rw [h0] at h
      simpa only [sub_self, map_zero, norm_zero, sq, mul_zero, Finset.sum_const_zero] using h
    have hpow : Tendsto (fun n : ℕ ↦ (ε n) ^ σ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (Real.continuousAt_rpow_const 0 σ (Or.inr hσ_pos.le)).tendsto.comp h1
      rwa [Real.zero_rpow hσ_pos.ne'] at h2
    have hsq : Tendsto (fun n ↦ ((ε n) ^ σ + (ε n) ^ σ) ^ 2) atTop (𝓝 0) := by
      simpa only [add_zero, sq, mul_zero] using (hpow.add hpow).pow 2
    simpa only [add_zero, mul_zero] using (h0_tend.add hsq).const_mul C
  have hle0 : (∑ α : Fin M, ‖inclusion hs0 (A τ α - B τ α)‖ ^ 2) ≤ 0 :=
    le_of_tendsto_of_tendsto (hsum_tend τ hτ) hrhs_tend (Eventually.of_forall hbound)
  funext α
  have hα_sq : ‖inclusion hs0 (A τ α - B τ α)‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun β ↦ ‖inclusion hs0 (A τ β - B τ β)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)).trans hle0
  have hα_zero : inclusion hs0 (A τ α - B τ α) = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg (inclusion hs0 (A τ α - B τ α))]
  exact sub_eq_zero.mp (km_inclusion_injective hs0 (by rw [hα_zero, map_zero]))

/-- Any sequence satisfying the `O((n+1)^{-σ})` `L²` convergence rate converges in `Lp ℂ 2`. -/
private lemma tendsto_l2_of_rate {s C_rate : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {u : ℕ → H^{s}(CoordinateSpace d, ℂ)} {U : H^{s}(CoordinateSpace d, ℂ)}
    (hrate : ∀ n,
      ‖inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s) (u n - U)‖ ≤
        C_rate * (1 / ((n : ℝ) + 1)) ^ min (s - 1) 1) :
    Tendsto (fun n ↦ (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s)
        (u n)).toLp) atTop
      (𝓝 (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s) U).toLp) := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  set σ : ℝ := min (s - 1) 1
  have hσ_pos : 0 < σ := lt_min (by linarith [Nat.cast_nonneg (α := ℝ) d]) zero_lt_one
  have hpow : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ σ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (Real.continuousAt_rpow_const 0 σ (Or.inr hσ_pos.le)).tendsto.comp h1
    rwa [Real.zero_rpow hσ_pos.ne'] at h2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (g := fun n : ℕ ↦ C_rate * (1 / ((n : ℝ) + 1)) ^ σ)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_)
  · rw [← BesselPotentialSpace.toLp_sub, ← map_sub, BesselPotentialSpace.norm_toLp_eq]
    exact hrate n
  · simpa only [mul_zero] using hpow.const_mul C_rate

/-- Strong `H^s` continuity of the mollified limit curve `U` on `[0, T]` via right/left energy
semicontinuity, restarting from `U t₀` forward (with `S`) and backward (with `S.timeReverse`). -/
theorem km_limit_continuousOn_hs (S : KmGlobalCoeff d M) {s T R : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hR : 0 ≤ R)
    {u : ℕ → ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hu_deriv : ∀ n, ∀ t ∈ Set.Icc 0 T, ∀ α,
      HasDerivWithinAt (fun τ ↦ u n τ α)
        (kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity) (u n t) α) (Set.Icc 0 T) t)
    (hu_bd : ∀ n, ∀ t ∈ Set.Icc 0 T, ∀ α, ‖u n t α‖ ≤ R)
    (hU_bd : ∀ t ∈ Set.Icc 0 T, ∀ α, ‖U t α‖ ≤ R)
    (hl2_cont : ∀ α : Fin M, ContinuousOn
      (fun t ↦ (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s) (U t α)).toLp)
      (Set.Icc 0 T))
    (hl2_tend : ∀ t ∈ Set.Icc 0 T, ∀ α,
      Tendsto (fun n ↦ (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s)
          (u n t α)).toLp) atTop
        (𝓝 (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s) (U t α)).toLp)) :
    ContinuousOn U (Set.Icc 0 T) := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  intro t₀ ht₀
  have hright : ContinuousWithinAt U (Set.Icc t₀ T) t₀ := by
    rcases eq_or_lt_of_le ht₀.2 with rfl | ht₀_lt
    · rw [Set.Icc_self]; exact continuousWithinAt_singleton
    · obtain ⟨R_V, Φ_V, T_V, v, V, hRV, hΦV, hTV, hV0, hv_spec, _, hV_E, C_V, _,
        hV_rate⟩ := km_mollified_limit_seq S hs (U t₀)
      set δ : ℝ := min T_V (T - t₀)
      have hδ_pos : 0 < δ := lt_min hTV (sub_pos.mpr ht₀_lt)
      have hmap : Set.MapsTo (fun τ ↦ t₀ + τ) (Set.Icc 0 δ) (Set.Icc 0 T) := fun τ hτ ↦
        ⟨by linarith [ht₀.1, hτ.1], by linarith [hτ.2, min_le_right T_V (T - t₀)]⟩
      have hsub_V : Set.Icc 0 δ ⊆ Set.Icc 0 T_V := Set.Icc_subset_Icc_right (min_le_left _ _)
      have hUV : ∀ τ ∈ Set.Icc 0 δ, U (t₀ + τ) = V τ := by
        refine km_mollified_seq_eq_of_l2_tendsto S hs (le_trans hR (le_max_left _ _))
          (a := fun n τ ↦ u n (t₀ + τ)) (b := v) (A := fun τ ↦ U (t₀ + τ)) (B := V)
          (fun n τ hτ α ↦ ?_)
          (fun n τ hτ α ↦ ((hv_spec n).2.2.1 τ (hsub_V hτ) α).mono hsub_V)
          (fun n τ hτ α ↦ (hu_bd n (t₀ + τ) (hmap hτ) α).trans (le_max_left _ _))
          (fun n τ hτ α ↦ ((hv_spec n).2.2.2 τ (hsub_V hτ) α).trans (le_max_right _ _))
          (fun τ hτ α ↦ hl2_tend (t₀ + τ) (hmap hτ) α)
          (fun τ hτ α ↦ tendsto_l2_of_rate hs fun n ↦ hV_rate n τ (hsub_V hτ) α)
          (by simp [hV0])
        have haff : HasDerivWithinAt (fun r : ℝ ↦ t₀ + r) 1 (Set.Icc 0 δ) τ :=
          ((hasDerivAt_id τ).const_add t₀).hasDerivWithinAt
        simpa only [Function.comp_def, one_smul] using
          (hu_deriv n (t₀ + τ) (hmap hτ) α).scomp τ haff hmap
      have hsub_I : Set.Icc t₀ T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left ht₀.1
      refine tendsto_hs_of_tendsto_l2_and_energy S hs hR
        (eventually_nhdsWithin_of_forall fun t ht ↦ hU_bd t (hsub_I ht))
        (hU_bd t₀ ht₀)
        (fun α ↦ (hl2_cont α t₀ ht₀).mono hsub_I) (fun η hη ↦ ?_)
      have hmem : Set.Iio (t₀ + min δ (η / Φ_V)) ∈ 𝓝 t₀ :=
        Iio_mem_nhds (by linarith [lt_min hδ_pos (div_pos hη hΦV)])
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht_lt ht_mem
      have hτ_mem : t - t₀ ∈ Set.Icc 0 δ :=
        ⟨sub_nonneg.mpr ht_mem.1, by linarith [ht_lt.out, min_le_left δ (η / Φ_V)]⟩
      have hEq : U t = V (t - t₀) := by simpa only [add_sub_cancel] using hUV (t - t₀) hτ_mem
      have hΦ_le : Φ_V * (t - t₀) ≤ η := by
        have h1 : t - t₀ ≤ η / Φ_V := by linarith [ht_lt.out, min_le_right δ (η / Φ_V)]
        exact (mul_le_mul_of_nonneg_left h1 hΦV.le).trans_eq (mul_div_cancel₀ η hΦV.ne')
      rw [hEq]
      exact (hV_E (t - t₀) (hsub_V hτ_mem)).trans (by linarith)
  have hleft : ContinuousWithinAt U (Set.Icc 0 t₀) t₀ := by
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
    · rw [Set.Icc_self]; exact continuousWithinAt_singleton
    · obtain ⟨R_W, Φ_W, T_W, w, W, hRW, hΦW, hTW, hW0, hw_spec, _, hW_E, C_W, _,
        hW_rate⟩ := km_mollified_limit_seq S.timeReverse hs (U t₀)
      set δ : ℝ := min T_W t₀
      have hδ_pos : 0 < δ := lt_min hTW ht₀_pos
      have hmap : Set.MapsTo (fun τ ↦ t₀ - τ) (Set.Icc 0 δ) (Set.Icc 0 T) := fun τ hτ ↦
        ⟨by linarith [hτ.2, min_le_right T_W t₀], by linarith [ht₀.2, hτ.1]⟩
      have hsub_W : Set.Icc 0 δ ⊆ Set.Icc 0 T_W := Set.Icc_subset_Icc_right (min_le_left _ _)
      have hUW : ∀ τ ∈ Set.Icc 0 δ, U (t₀ - τ) = W τ := by
        refine km_mollified_seq_eq_of_l2_tendsto S.timeReverse hs (le_trans hR (le_max_left _ _))
          (a := fun n τ ↦ u n (t₀ - τ)) (b := w) (A := fun τ ↦ U (t₀ - τ)) (B := W)
          (fun n τ hτ α ↦ ?_)
          (fun n τ hτ α ↦ ((hw_spec n).2.2.1 τ (hsub_W hτ) α).mono hsub_W)
          (fun n τ hτ α ↦ (hu_bd n (t₀ - τ) (hmap hτ) α).trans (le_max_left _ _))
          (fun n τ hτ α ↦ ((hw_spec n).2.2.2 τ (hsub_W hτ) α).trans (le_max_right _ _))
          (fun τ hτ α ↦ hl2_tend (t₀ - τ) (hmap hτ) α)
          (fun τ hτ α ↦ tendsto_l2_of_rate hs fun n ↦ hW_rate n τ (hsub_W hτ) α)
          (by simp [hW0])
        have haff : HasDerivWithinAt (fun r : ℝ ↦ t₀ - r) (-1) (Set.Icc 0 δ) τ :=
          ((hasDerivAt_id τ).const_sub t₀).hasDerivWithinAt
        have hcomp := (hu_deriv n (t₀ - τ) (hmap hτ) α).scomp τ haff hmap
        have hrhs : (-1 : ℝ) • kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity)
            (u n (t₀ - τ)) α = kmMollRhs S.timeReverse hs (1 / ((n : ℝ) + 1)) (by positivity)
              (u n (t₀ - τ)) α := by
          rw [kmMollRhs_timeReverse, Pi.neg_apply]
          exact neg_one_smul ℝ _
        exact hcomp.congr_deriv hrhs
      have hsub_I : Set.Icc 0 t₀ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₀.2
      refine tendsto_hs_of_tendsto_l2_and_energy S hs hR
        (eventually_nhdsWithin_of_forall fun t ht ↦ hU_bd t (hsub_I ht))
        (hU_bd t₀ ht₀)
        (fun α ↦ (hl2_cont α t₀ ht₀).mono hsub_I) (fun η hη ↦ ?_)
      have hmem : Set.Ioi (t₀ - min δ (η / Φ_W)) ∈ 𝓝 t₀ :=
        Ioi_mem_nhds (by linarith [lt_min hδ_pos (div_pos hη hΦW)])
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht_gt ht_mem
      have hτ_mem : t₀ - t ∈ Set.Icc 0 δ :=
        ⟨sub_nonneg.mpr ht_mem.2, by linarith [ht_gt.out, min_le_left δ (η / Φ_W)]⟩
      have hEq : U t = W (t₀ - t) := by simpa only [sub_sub_cancel] using hUW (t₀ - t) hτ_mem
      have hΦ_le : Φ_W * (t₀ - t) ≤ η := by
        have h1 : t₀ - t ≤ η / Φ_W := by linarith [ht_gt.out, min_le_right δ (η / Φ_W)]
        exact (mul_le_mul_of_nonneg_left h1 hΦW.le).trans_eq (mul_div_cancel₀ η hΦW.ne')
      rw [hEq, ← kmHsEnergy_timeReverse S hs (W (t₀ - t)),
        ← kmHsEnergy_timeReverse S hs (U t₀)]
      exact (hW_E (t₀ - t) (hsub_W hτ_mem)).trans (by linarith)
  rw [← Set.Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
  exact hleft.union hright

end GlobalSolution

end

end TauCeti

