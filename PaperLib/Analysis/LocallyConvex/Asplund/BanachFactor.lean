/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Asplund.Defs
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Finsupp.Encodable
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Namioka–Phelps Banach Equivalence and Finite Asplund Banach Products

This module establishes the Namioka–Phelps duality equivalence for Asplund Banach spaces,
automatic $G_\delta$ regularity of Fréchet differentiability loci of continuous convex functions on
normed spaces, continuous linear equivalence invariance of `VariationalAnalysis.IsAsplundSpace`,
and finite-family product permanence for `VariationalAnalysis.IsAsplundSpace`.
Corollaries for finite and arbitrary Banach products, finite-dimensional and Hilbert Asplund TVSs,
and the $\ell^1(\mathbb{N})$ separation of weak Asplund from Asplund spaces are established in
`PaperLib.Analysis.LocallyConvex.Asplund.OpenSurjectionFactor`.

## Main declarations

- `exists_lipschitzOnWith_ball_of_continuousOn_convexOn`,
  `isGδ_setOf_differentiableAt_convexOn`, `isGδ_setOf_bornDifferentiableAt_convexOn`,
  `IsAsplundTVS.of_isFrechetDiffTVS`, `isAsplundTVS_iff_isFrechetDiffTVS`.
- `VariationalAnalysis.isAsplundSpace_of_forall_continuous_seminorm_exists_differentiableAt`,
  `VariationalAnalysis.IsAsplundSpace.of_isFrechetDiffTVS`,
  `VariationalAnalysis.IsAsplundSpace.of_isAsplundTVS`,
  `IsAsplundTVS.of_isAsplundSpace`, `isAsplundTVS_iff_isAsplundSpace`,
  `isFrechetDiffTVS_iff_isAsplundSpace`, `isAsplundTVS_iff_forall_continuous_seminorm`.
- `ContinuousLinearEquiv.isAsplundSpace`, `ContinuousLinearEquiv.isAsplundSpace_iff`,
  `VariationalAnalysis.IsAsplundSpace.pi`.
-/

@[expose] public section

open Filter Asymptotics Set Metric ContinuousLinearMap Topology
open scoped Pointwise NNReal

/-! ### Section 1: $G_\delta$ differentiability locus and normed $\mathrm{FDS} \iff \mathrm{ASP}$ -/

section NormedGDelta

/-- Every continuous convex function `f : E → ℝ` on an open subset `D` of a real normed space is
Lipschitz on an open ball around each `x₀ ∈ D`. -/
theorem exists_lipschitzOnWith_ball_of_continuousOn_convexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {f : E → ℝ} {x₀ : E}
    (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hf_cont : ContinuousOn f D) (hf_conv : ConvexOn ℝ D f) :
    ∃ (r : ℝ) (L : ℝ≥0), 0 < r ∧ Metric.ball x₀ r ⊆ D ∧
      LipschitzOnWith L f (Metric.ball x₀ r) := by
  obtain ⟨L, t, ht, hLip⟩ := ((hf_conv.locallyLipschitzOn_iff_continuousOn hD).mpr hf_cont) hx₀
  rw [hD.nhdsWithin_eq hx₀] at ht
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht (hD.mem_nhds hx₀))
  exact ⟨r, L, hr, fun y hy ↦ (hsub hy).2, hLip.mono fun y hy ↦ (hsub hy).1⟩

private lemma convex_symm_quotient_mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {f : E → ℝ} (hf_conv : ConvexOn ℝ D f) {x v : E} {t δ : ℝ}
    (hx : x ∈ D) (hxp : x + δ • v ∈ D) (hxm : x - δ • v ∈ D) (ht : 0 < t) (htδ : t ≤ δ) :
    (f (x + t • v) + f (x - t • v) - 2 * f x) / t ≤
      (f (x + δ • v) + f (x - δ • v) - 2 * f x) / δ := by
  have hδ : 0 < δ := ht.trans_le htδ
  have ha : 0 ≤ t / δ := div_nonneg ht.le hδ.le
  have hb : 0 ≤ 1 - t / δ := sub_nonneg.mpr ((div_le_one hδ).mpr htδ)
  have hab : t / δ + (1 - t / δ) = 1 := add_sub_cancel _ _
  have hx_sum : (t / δ) • x + (1 - t / δ) • x = x := by rw [← add_smul, hab, one_smul]
  have hc1 := hf_conv.2 hxp hx ha hb hab
  have hc2 := hf_conv.2 hxm hx ha hb hab
  have hcomb1 : (t / δ) • (x + δ • v) + (1 - t / δ) • x = x + t • v := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hδ.ne', add_right_comm ((t / δ) • x), hx_sum]
  have hcomb2 : (t / δ) • (x - δ • v) + (1 - t / δ) • x = x - t • v := by
    rw [sub_eq_add_neg, smul_add, smul_neg, smul_smul, div_mul_cancel₀ _ hδ.ne',
      add_right_comm ((t / δ) • x), hx_sum, ← sub_eq_add_neg]
  rw [hcomb1] at hc1; rw [hcomb2] at hc2; simp only [smul_eq_mul] at hc1 hc2
  rw [div_le_iff₀ ht]
  have hrew : (t / δ * f (x + δ • v) + (1 - t / δ) * f x) +
      (t / δ * f (x - δ • v) + (1 - t / δ) * f x) - 2 * f x =
      (f (x + δ • v) + f (x - δ • v) - 2 * f x) / δ * t := by field_simp [hδ.ne']; ring
  linarith

private lemma exists_subgradient_of_continuousOn_convexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {f : E → ℝ} {x₀ : E}
    (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hf_cont : ContinuousOn f D) (hf_conv : ConvexOn ℝ D f) :
    ∃ L : StrongDual ℝ E, ∀ u ∈ D, L (u - x₀) ≤ f u - f x₀ := by
  let S : Set (E × ℝ) := {p : E × ℝ | p.1 ∈ D ∧ f p.1 < p.2}
  have hS_conv : Convex ℝ S := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
    refine ⟨hf_conv.1 hp₁.1 hp₂.1 ha hb hab, (hf_conv.2 hp₁.1 hp₂.1 ha hb hab).trans_lt ?_⟩
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; linarith [hp₂.2]
    · nlinarith [hp₁.2, hp₂.2]
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun ⟨u₀, r₀⟩ ⟨hu₀, hlt⟩ ↦ by
    let m : ℝ := (f u₀ + r₀) / 2
    have hU₁ : {u : E | u ∈ D ∧ f u < m} ∈ 𝓝 u₀ := Filter.inter_mem (hD.mem_nhds hu₀)
      ((hf_cont.continuousAt (hD.mem_nhds hu₀)).eventually (gt_mem_nhds (by dsimp [m]; linarith)))
    rw [nhds_prod_eq]
    exact Filter.mem_of_superset (Filter.prod_mem_prod hU₁ (Ioi_mem_nhds (by dsimp [m]; linarith)))
      fun ⟨u, r⟩ ⟨hu, hr⟩ ↦ ⟨hu.1, hu.2.trans (mem_Ioi.mp hr)⟩
  obtain ⟨Φ, hΦ⟩ := geometric_hahn_banach_open_point hS_conv hS_open
    (fun h : (x₀, f x₀) ∈ S ↦ lt_irrefl (f x₀) h.2)
  have hdecomp : ∀ (u : E) (s : ℝ), Φ (u, s) = Φ (u, 0) + s * Φ (0, 1) := fun u s ↦ by
    have heq : ((u, s) : E × ℝ) = (u, 0) + s • (0, 1) := by ext <;> simp
    rw [heq, map_add, map_smul, smul_eq_mul]
  have hc_neg : Φ (0, 1) < 0 := by
    have h1 := hΦ (x₀, f x₀ + 1) ⟨hx₀, by linarith⟩
    rw [hdecomp x₀ (f x₀ + 1), hdecomp x₀ (f x₀)] at h1; linarith
  let c : ℝ := -Φ (0, 1)
  have hc_pos : 0 < c := neg_pos.mpr hc_neg
  refine ⟨c⁻¹ • Φ.comp (ContinuousLinearMap.inl ℝ E ℝ), fun u hu ↦
    le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  have hlt := hΦ (u, f u + ε) ⟨hu, by linarith⟩
  rw [hdecomp u (f u + ε), hdecomp x₀ (f x₀)] at hlt
  have hsub : Φ (u - x₀, 0) = Φ (u, 0) - Φ (x₀, 0) := by rw [← map_sub]; congr 1; ext <;> simp
  change c⁻¹ * Φ (u - x₀, 0) < f u - f x₀ + ε
  exact (inv_mul_lt_iff₀ hc_pos).mpr (by rw [hsub]; dsimp [c]; linarith)

private def frechetRegOpen {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (f : E → ℝ) (n : ℕ) : Set D :=
  {x : D | ∃ δ > 0, Metric.ball x.1 (2 * δ) ⊆ D ∧ ∃ c < 1 / ((n : ℝ) + 1),
    ∀ v ∈ Metric.closedBall (0 : E) 1,
      (f (x.1 + δ • v) + f (x.1 - δ • v) - 2 * f x.1) / δ ≤ c}

private lemma isOpen_frechetRegOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {f : E → ℝ} (hD : IsOpen D) (hf_cont : ContinuousOn f D)
    (hf_conv : ConvexOn ℝ D f) (n : ℕ) : IsOpen (frechetRegOpen D f n) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨δ, hδ, hball, c, hc_lt, hquot⟩
  obtain ⟨r, L, hr, hrD, hLip⟩ :=
    exists_lipschitzOnWith_ball_of_continuousOn_convexOn hD x.2 hf_cont hf_conv
  let δ' : ℝ := min δ (r / 4)
  have hδ'_pos : 0 < δ' := lt_min hδ (by positivity)
  have hδ'_le_r4 : δ' ≤ r / 4 := min_le_right _ _
  have hquot' : ∀ v ∈ Metric.closedBall (0 : E) 1,
      (f (x.1 + δ' • v) + f (x.1 - δ' • v) - 2 * f x.1) / δ' ≤ c := fun v hv ↦ by
    have hv_norm : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    have hxp : x.1 + δ • v ∈ D := hball <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
      nlinarith
    have hxm : x.1 - δ • v ∈ D := hball <| by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ.le]; nlinarith
    exact (convex_symm_quotient_mono hf_conv x.2 hxp hxm hδ'_pos (min_le_left _ _)).trans
      (hquot v hv)
  let c' : ℝ := (c + 1 / ((n : ℝ) + 1)) / 2
  have hc'_lt : c' < 1 / ((n : ℝ) + 1) := by dsimp [c']; linarith
  have hgap : 0 < c' - c := by dsimp [c']; linarith
  let η : ℝ := min (r / 4) (δ' * (c' - c) / (4 * (L : ℝ) + 1))
  refine ⟨η, lt_min (by positivity) (div_pos (mul_pos hδ'_pos hgap) (by positivity)), fun y hy ↦ ?_⟩
  have hyx : ‖y.1 - x.1‖ < η := by simpa [Subtype.dist_eq, dist_eq_norm] using hy
  have hyx_r4 : ‖y.1 - x.1‖ < r / 4 := lt_of_lt_of_le hyx (min_le_left _ _)
  have hy_ball_r : Metric.ball y.1 (2 * δ') ⊆ Metric.ball x.1 r := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have htri : ‖z - x.1‖ ≤ ‖z - y.1‖ + ‖y.1 - x.1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - y.1) (y.1 - x.1)
    linarith
  refine ⟨δ', hδ'_pos, hy_ball_r.trans hrD, c', hc'_lt, fun v hv ↦ ?_⟩
  have hv_norm : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  have hδ'v : ‖δ' • v‖ ≤ r / 4 := by
    rw [norm_smul, Real.norm_of_nonneg hδ'_pos.le]; nlinarith [norm_nonneg v]
  have hx_in : x.1 ∈ Metric.ball x.1 r := Metric.mem_ball_self hr
  have hy_in : y.1 ∈ Metric.ball x.1 r := by rw [mem_ball, dist_eq_norm]; linarith
  have hxp_in : x.1 + δ' • v ∈ Metric.ball x.1 r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  have hxm_in : x.1 - δ' • v ∈ Metric.ball x.1 r := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
  have hyp_in : y.1 + δ' • v ∈ Metric.ball x.1 r := by
    rw [mem_ball, dist_eq_norm]
    have := norm_add_le (y.1 - x.1) (δ' • v); rw [add_sub_right_comm] at ⊢; linarith
  have hym_in : y.1 - δ' • v ∈ Metric.ball x.1 r := by
    rw [mem_ball, dist_eq_norm]
    have : y.1 - δ' • v - x.1 = (y.1 - x.1) - δ' • v := by abel
    rw [this]; linarith [norm_sub_le (y.1 - x.1) (δ' • v)]
  have hlip_p : |f (y.1 + δ' • v) - f (x.1 + δ' • v)| ≤ (L : ℝ) * ‖y.1 - x.1‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul _ hyp_in _ hxp_in
  have hlip_m : |f (y.1 - δ' • v) - f (x.1 - δ' • v)| ≤ (L : ℝ) * ‖y.1 - x.1‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul _ hym_in _ hxm_in
  have hlip_0 : |f y.1 - f x.1| ≤ (L : ℝ) * ‖y.1 - x.1‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul _ hy_in _ hx_in
  have h4L : 4 * (L : ℝ) * ‖y.1 - x.1‖ ≤ δ' * (c' - c) := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (L : ℝ) + 1)).mp
      (lt_of_lt_of_le hyx (min_le_right _ _))
    nlinarith [norm_nonneg (y.1 - x.1), L.coe_nonneg]
  rw [div_le_iff₀ hδ'_pos]
  linarith [(div_le_iff₀ hδ'_pos).mp (hquot' v hv),
    (abs_le.mp hlip_p).2, (abs_le.mp hlip_m).2, (abs_le.mp hlip_0).1]

private lemma differentiableAt_iff_mem_iInter_frechetRegOpen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {f : E → ℝ}
    (hD : IsOpen D) (hf_cont : ContinuousOn f D) (hf_conv : ConvexOn ℝ D f) (x : D) :
    DifferentiableAt ℝ f x.1 ↔ x ∈ ⋂ n : ℕ, frechetRegOpen D f n := by
  refine ⟨fun hdiff ↦ mem_iInter.mpr fun n ↦ ?_, fun hx ↦ ?_⟩
  · have hborn : HasBornFDerivAt f (fderiv ℝ f x.1) x.1 :=
      hasBornFDerivAt_iff_hasFDerivAt.mpr hdiff.hasFDerivAt
    obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := hasBornFDerivAt_real_iff.mp hborn
      (Metric.closedBall (0 : E) 1) (NormedSpace.isVonNBounded_closedBall ℝ E 1)
      (1 / (4 * ((n : ℝ) + 1))) (by positivity)
    obtain ⟨r₀, hr₀, hr₀D⟩ := Metric.isOpen_iff.mp hD x.1 x.2
    let δ : ℝ := min (δ₀ / 2) (r₀ / 3)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by positivity)
    have hball : Metric.ball x.1 (2 * δ) ⊆ D :=
      (Metric.ball_subset_ball (by have : δ ≤ r₀ / 3 := min_le_right _ _; linarith)).trans hr₀D
    refine ⟨δ, hδ_pos, hball, 1 / (2 * ((n : ℝ) + 1)), ?_, fun v hv ↦ ?_⟩
    · rw [div_lt_div_iff₀ (by positivity) (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
    · have hδ_lt : |δ| < δ₀ := by
        rw [abs_of_pos hδ_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ₀)
      have hnv : -v ∈ Metric.closedBall (0 : E) 1 := by
        simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hv
      have h1 := (abs_lt.mp (hδ₀_spec δ (abs_pos.mpr hδ_pos.ne') hδ_lt v hv)).2
      have h2 := (abs_lt.mp (hδ₀_spec δ (abs_pos.mpr hδ_pos.ne') hδ_lt (-v) hnv)).2
      simp only [smul_neg, ← sub_eq_add_neg, map_neg] at h2
      have hsum : (f (x.1 + δ • v) + f (x.1 - δ • v) - 2 * f x.1) / δ =
          ((f (x.1 + δ • v) - f x.1) / δ - (fderiv ℝ f x.1) v) +
            ((f (x.1 - δ • v) - f x.1) / δ - -(fderiv ℝ f x.1) v) := by ring
      have htwo : 1 / (4 * ((n : ℝ) + 1)) + 1 / (4 * ((n : ℝ) + 1)) =
          1 / (2 * ((n : ℝ) + 1)) := by field_simp; ring
      linarith
  · obtain ⟨L, hL⟩ := exists_subgradient_of_continuousOn_convexOn hD x.2 hf_cont hf_conv
    refine ⟨L, hasFDerivAt_iff_isLittleO_nhds_zero.mpr
      (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨δ, hδ, hball, c, hc_lt, hquot⟩ := mem_iInter.mp hx n
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {h} hh ↦ ?_⟩
    have hh_lt : ‖h‖ < δ := by simpa [dist_zero_right] using hh
    by_cases hh0 : h = 0
    · simp [hh0]
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      let v : E := ‖h‖⁻¹ • h
      have hv_mem : v ∈ Metric.closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le),
          inv_mul_cancel₀ hh_pos.ne']
      have htv : ‖h‖ • v = h := smul_inv_smul₀ hh_pos.ne' h
      have hxp : x.1 + h ∈ D :=
        hball (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)
      have hxm : x.1 - h ∈ D :=
        hball (by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith)
      have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv_mem
      have hδp : x.1 + δ • v ∈ D := hball <| by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
        nlinarith
      have hδm : x.1 - δ • v ∈ D := hball <| by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hδ.le]; nlinarith
      have hsub_p : 0 ≤ f (x.1 + h) - f x.1 - L h := by
        have := hL (x.1 + h) hxp; rw [add_sub_cancel_left] at this; linarith
      have hsub_m : f (x.1 + h) - f x.1 - L h ≤ f (x.1 + h) + f (x.1 - h) - 2 * f x.1 := by
        have := hL (x.1 - h) hxm
        rw [show x.1 - h - x.1 = -h by abel, map_neg] at this; linarith
      have hsec := (convex_symm_quotient_mono hf_conv x.2 hδp hδm hh_pos hh_lt.le).trans
        ((hquot v hv_mem).trans (hc_lt.le.trans hn.le))
      rw [htv, div_le_iff₀ hh_pos] at hsec
      rw [Real.norm_of_nonneg hsub_p]; exact hsub_m.trans hsec

/-- On a real normed space `E`, the Fréchet differentiability locus of any continuous convex
function `f : E → ℝ` on an open convex set `D ⊆ E` is automatically a $G_\delta$ subset of `D`. -/
theorem isGδ_setOf_differentiableAt_convexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {f : E → ℝ}
    (hD : IsOpen D) (hf_cont : ContinuousOn f D) (hf_conv : ConvexOn ℝ D f) :
    IsGδ {x : D | DifferentiableAt ℝ f x.1} := by
  have heq : {x : D | DifferentiableAt ℝ f x.1} = ⋂ n : ℕ, frechetRegOpen D f n :=
    Set.ext fun x ↦ differentiableAt_iff_mem_iInter_frechetRegOpen hD hf_cont hf_conv x
  exact heq ▸ IsGδ.iInter_of_isOpen fun n ↦ isOpen_frechetRegOpen hD hf_cont hf_conv n

/-- On a real normed space `E`, the bornological Fréchet differentiability locus of any continuous
convex function `f : E → ℝ` on an open convex set `D ⊆ E` is a $G_\delta$ subset of `D`. -/
theorem isGδ_setOf_bornDifferentiableAt_convexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {f : E → ℝ}
    (hD : IsOpen D) (hf_cont : ContinuousOn f D) (hf_conv : ConvexOn ℝ D f) :
    IsGδ {x : D | BornDifferentiableAt ℝ f x.1} := by
  have heq : {x : D | BornDifferentiableAt ℝ f x.1} = {x : D | DifferentiableAt ℝ f x.1} :=
    Set.ext fun _ ↦ bornDifferentiableAt_iff_differentiableAt
  exact heq ▸ isGδ_setOf_differentiableAt_convexOn hD hf_cont hf_conv

/-- Every normed Fréchet differentiability space ($\mathrm{FDS}$) is an Asplund space
($\mathrm{ASP}$). -/
theorem IsAsplundTVS.of_isFrechetDiffTVS (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFrechetDiffTVS E] : IsAsplundTVS E where
  exists_dense_isGδ_bornDifferentiableAt D hDo hDne hDc f hf_cont hf_conv :=
    ⟨{x : D | BornDifferentiableAt ℝ f x.1},
      isGδ_setOf_bornDifferentiableAt_convexOn hDo hf_cont hf_conv,
      IsFrechetDiffTVS.dense_bornDifferentiableAt hDo hDne hDc hf_cont hf_conv, fun _ hx ↦ hx⟩

/-- On any real normed space `E`, `IsAsplundTVS E` ($\mathrm{ASP}$) is equivalent to
`IsFrechetDiffTVS E` ($\mathrm{FDS}$). -/
theorem isAsplundTVS_iff_isFrechetDiffTVS (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsAsplundTVS E ↔ IsFrechetDiffTVS E :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ IsAsplundTVS.of_isFrechetDiffTVS E⟩

end NormedGDelta

/-! ### Section 2: Namioka–Phelps equivalence on Banach spaces -/

section NamiokaPhelps

section ForwardDirection

private lemma abs_apply_le_norm_of_le_one {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : StrongDual ℝ Y} (hφ : ‖φ‖ ≤ 1) (y : Y) : |φ y| ≤ ‖y‖ :=
  (Real.norm_eq_abs (φ y)).symm.le.trans
    ((φ.le_opNorm y).trans (by simpa using mul_le_mul_of_nonneg_right hφ (norm_nonneg y)))

private lemma exists_uncountable_separated_closedBall_strongDual
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hnot : ¬ TopologicalSpace.SeparableSpace (StrongDual ℝ Y)) :
    ∃ (ε : ℝ) (A₀ : Set (StrongDual ℝ Y)), 0 < ε ∧ A₀ ⊆ Metric.closedBall 0 1 ∧ ¬ A₀.Countable ∧
      ∀ φ ∈ A₀, ∀ ψ ∈ A₀, φ ≠ ψ → 2 * ε ≤ ‖φ - ψ‖ := by
  by_contra hno; push Not at hno
  let Bstar : Set (StrongDual ℝ Y) := Metric.closedBall 0 1
  have hnet : ∀ m : ℕ, ∃ N : Set (StrongDual ℝ Y), N ⊆ Bstar ∧ N.Countable ∧
      ∀ φ ∈ Bstar, ∃ ψ ∈ N, dist φ ψ < 1 / ((m : ℝ) + 1) := fun m ↦ by
    let sep : ℝ := 1 / ((m : ℝ) + 1)
    have hsep_pos : 0 < sep := by dsimp [sep]; positivity
    let Fam : Set (Set (StrongDual ℝ Y)) :=
      {S | S ⊆ Bstar ∧ S.Pairwise fun φ ψ ↦ sep ≤ dist φ ψ}
    obtain ⟨N, hN_max⟩ := zorn_subset Fam fun c hc hchain ↦
      ⟨⋃₀ c, ⟨fun φ ⟨S, hSc, hφS⟩ ↦ (hc hSc).1 hφS,
        fun φ ⟨S₁, hS₁, hφ⟩ ψ ⟨S₂, hS₂, hψ⟩ hne ↦
          (hchain.total hS₁ hS₂).elim (fun hle ↦ (hc hS₂).2 (hle hφ) hψ hne)
            fun hle ↦ (hc hS₁).2 hφ (hle hψ) hne⟩, fun S hSc ↦ subset_sUnion_of_mem hSc⟩
    have hN_cnt : N.Countable := by
      by_contra hN_uncnt
      obtain ⟨φ, hφN, ψ, hψN, hne, hlt⟩ :=
        hno (sep / 2) N (half_pos hsep_pos) hN_max.prop.1 hN_uncnt
      have hge : sep ≤ ‖φ - ψ‖ := by simpa [dist_eq_norm] using hN_max.prop.2 hφN hψN hne
      linarith
    refine ⟨N, hN_max.prop.1, hN_cnt, fun φ hφB ↦ ?_⟩
    by_contra hall; push Not at hall
    have hφ_notMem : φ ∉ N := fun hφN ↦ by have := hall φ hφN; rw [dist_self] at this; linarith
    have hins : insert φ N ∈ Fam := ⟨insert_subset hφB hN_max.prop.1,
      pairwise_insert.mpr ⟨hN_max.prop.2, fun ψ hψN _ ↦
        ⟨hall ψ hψN, dist_comm φ ψ ▸ hall ψ hψN⟩⟩⟩
    exact hφ_notMem (hN_max.eq_of_subset hins (subset_insert φ N) ▸ mem_insert φ N)
  choose N _ hN_cnt hN_approx using hnet
  let Dset : Set (StrongDual ℝ Y) :=
    Set.image2 (fun (q : ℚ) (ψ : StrongDual ℝ Y) ↦ (q : ℝ) • ψ) Set.univ (⋃ m : ℕ, N m)
  refine hnot ⟨⟨Dset, countable_univ.image2 (countable_iUnion hN_cnt) _,
    Metric.dense_iff.mpr fun f r hr ↦ ?_⟩⟩
  obtain ⟨q, hq_gt⟩ := exists_rat_gt ‖f‖
  have hq_pos : 0 < (q : ℝ) := (norm_nonneg f).trans_lt hq_gt
  have hscaled_mem : (q : ℝ)⁻¹ • f ∈ Bstar := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
    exact (inv_mul_le_iff₀ hq_pos).mpr (by simpa using hq_gt.le)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hr hq_pos)
  obtain ⟨ψ, hψN, hψ_dist⟩ := hN_approx m ((q : ℝ)⁻¹ • f) hscaled_mem
  refine ⟨(q : ℝ) • ψ, ?_, ⟨q, mem_univ q, ψ, mem_iUnion.mpr ⟨m, hψN⟩, rfl⟩⟩
  rw [mem_ball, dist_comm, dist_eq_norm, show f - (q : ℝ) • ψ = (q : ℝ) • ((q : ℝ)⁻¹ • f - ψ) by
    rw [smul_sub, smul_inv_smul₀ hq_pos.ne'], norm_smul, Real.norm_of_nonneg hq_pos.le]
  exact (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hψ_dist.trans hm) hq_pos).trans_eq
    (mul_div_cancel₀ r hq_pos.ne')

private lemma exists_condensation_subset_strongDual
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace.SeparableSpace Y]
    {ε : ℝ} {A₀ : Set (StrongDual ℝ Y)}
    (hA₀_sub : A₀ ⊆ Metric.closedBall 0 1) (hA₀_uncnt : ¬ A₀.Countable)
    (hA₀_sep : ∀ φ ∈ A₀, ∀ ψ ∈ A₀, φ ≠ ψ → 2 * ε ≤ ‖φ - ψ‖) :
    ∃ K : Set (StrongDual ℝ Y), K.Nonempty ∧ (∀ φ ∈ K, ‖φ‖ ≤ 1) ∧
      (∀ (φ₁ : StrongDual ℝ Y), φ₁ ∈ K → ∀ (S : Finset Y) (δ : ℝ), 0 < δ →
        ∃ ψ₁ ∈ K, ∃ ψ₂ ∈ K, 2 * ε ≤ ‖ψ₁ - ψ₂‖ ∧
          (∀ z ∈ S, |ψ₁ z - φ₁ z| < δ) ∧ (∀ z ∈ S, |ψ₂ z - φ₁ z| < δ)) := by
  have : Nonempty Y := ⟨0⟩
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq Y
  let Idx := ℕ × ℚ × ℚ
  let W : Idx → Set (StrongDual ℝ Y) := fun idx ↦
    {ψ | |ψ (u idx.1) - (idx.2.1 : ℝ)| < (idx.2.2 : ℝ)}
  let K : Set (StrongDual ℝ Y) :=
    {φ ∈ A₀ | ∀ T : Finset Idx, (∀ idx ∈ T, φ ∈ W idx) → ¬ (A₀ ∩ ⋂ idx ∈ T, W idx).Countable}
  have hdiff_cnt : (A₀ \ K).Countable := by
    let CIdx := {T : Finset Idx // (A₀ ∩ ⋂ idx ∈ T, W idx).Countable}
    refine (countable_iUnion fun c : CIdx ↦ c.2).mono fun φ ⟨hφA₀, hφnK⟩ ↦ ?_
    have hnot : ¬ ∀ T : Finset Idx, (∀ idx ∈ T, φ ∈ W idx) →
        ¬ (A₀ ∩ ⋂ idx ∈ T, W idx).Countable := fun h ↦ hφnK ⟨hφA₀, h⟩
    push Not at hnot; obtain ⟨T, hφT, hcnt⟩ := hnot
    exact mem_iUnion.mpr ⟨⟨T, hcnt⟩, hφA₀, mem_iInter₂.mpr hφT⟩
  have hK_uncnt : ¬ K.Countable := fun hK_cnt ↦ hA₀_uncnt <| (hdiff_cnt.union hK_cnt).mono
    fun φ hφ ↦ by by_cases h : φ ∈ K; exacts [Or.inr h, Or.inl ⟨hφ, h⟩]
  have hK_ne : K.Nonempty := nonempty_iff_ne_empty.mpr fun hEq ↦ hK_uncnt (hEq ▸ countable_empty)
  have hK_norm : ∀ φ ∈ K, ‖φ‖ ≤ 1 := fun φ hφ ↦ mem_closedBall_zero_iff.mp (hA₀_sub hφ.1)
  refine ⟨K, hK_ne, hK_norm, fun φ₁ hφ₁ S δ hδ ↦ ?_⟩
  have hcoord : ∀ z : Y, ∃ idx : Idx, ‖z - u idx.1‖ < δ / 4 ∧ 0 < (idx.2.2 : ℝ) ∧
      (idx.2.2 : ℝ) < δ / 4 ∧ |φ₁ (u idx.1) - (idx.2.1 : ℝ)| < (idx.2.2 : ℝ) := fun z ↦ by
    obtain ⟨j, hj⟩ := hu_dense.exists_mem_open Metric.isOpen_ball
      ⟨z, Metric.mem_ball_self (by positivity : 0 < δ / 4)⟩
    have huj : ‖z - u j‖ < δ / 4 := by simpa [mem_ball, dist_comm, dist_eq_norm] using hj
    obtain ⟨r, hr0, hr_lt⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < δ / 4)
    have hr0' : (0 : ℝ) < (r : ℝ) := by simpa using hr0
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : φ₁ (u j) - (r : ℝ) < φ₁ (u j) + (r : ℝ))
    exact ⟨(j, q, r), huj, hr0', hr_lt, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose idx hidx_u hidx_r0 hidx_r4 hidx_φ₁ using hcoord
  let T : Finset Idx := S.image idx
  have hφ₁T : ∀ id ∈ T, φ₁ ∈ W id := by
    intro id hid
    obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp hid
    exact hidx_φ₁ z
  have hKT_uncnt : ¬ (K ∩ ⋂ id ∈ T, W id).Countable := fun hcnt ↦ hφ₁.2 T hφ₁T <|
    (hdiff_cnt.union hcnt).mono fun ψ ⟨hψA, hψT⟩ ↦ by
      by_cases hψK : ψ ∈ K; exacts [Or.inr ⟨hψK, hψT⟩, Or.inl ⟨hψA, hψK⟩]
  have hnot_sub : ¬ (K ∩ ⋂ id ∈ T, W id).Subsingleton := fun hsub ↦ hKT_uncnt hsub.countable
  rw [Set.not_subsingleton_iff] at hnot_sub
  obtain ⟨ψ₁, ⟨hψ₁K, hψ₁T⟩, ψ₂, ⟨hψ₂K, hψ₂T⟩, hne⟩ := hnot_sub
  have hnear : ∀ ψ ∈ K, (∀ id ∈ T, ψ ∈ W id) → ∀ z ∈ S, |ψ z - φ₁ z| < δ :=
    fun ψ hψK hψT z hzS ↦ by
      have hzT : idx z ∈ T := Finset.mem_image_of_mem idx hzS
      have hψW : |ψ (u (idx z).1) - ((idx z).2.1 : ℝ)| < ((idx z).2.2 : ℝ) := hψT (idx z) hzT
      have h1 : |ψ (z - u (idx z).1)| ≤ ‖z - u (idx z).1‖ :=
        abs_apply_le_norm_of_le_one (hK_norm ψ hψK) (z - u (idx z).1)
      have h2 : |φ₁ (z - u (idx z).1)| ≤ ‖z - u (idx z).1‖ :=
        abs_apply_le_norm_of_le_one (hK_norm φ₁ hφ₁) (z - u (idx z).1)
      have h3 := hidx_u z
      have h4 := hidx_r4 z
      have h5 := hidx_φ₁ z
      rw [show ψ z - φ₁ z = ψ (z - u (idx z).1) +
        ((ψ (u (idx z).1) - ((idx z).2.1 : ℝ)) - (φ₁ (u (idx z).1) - ((idx z).2.1 : ℝ))) -
        φ₁ (z - u (idx z).1) by simp only [map_sub]; ring]
      linarith [abs_sub (ψ (z - u (idx z).1) +
        ((ψ (u (idx z).1) - ((idx z).2.1 : ℝ)) - (φ₁ (u (idx z).1) - ((idx z).2.1 : ℝ))))
        (φ₁ (z - u (idx z).1)), abs_add_le (ψ (z - u (idx z).1))
        ((ψ (u (idx z).1) - ((idx z).2.1 : ℝ)) - (φ₁ (u (idx z).1) - ((idx z).2.1 : ℝ))),
        abs_sub (ψ (u (idx z).1) - ((idx z).2.1 : ℝ)) (φ₁ (u (idx z).1) - ((idx z).2.1 : ℝ))]
  exact ⟨ψ₁, hψ₁K, ψ₂, hψ₂K, hA₀_sep ψ₁ hψ₁K.1 ψ₂ hψ₂K.1 hne,
    hnear ψ₁ hψ₁K (mem_iInter₂.mp hψ₁T), hnear ψ₂ hψ₂K (mem_iInter₂.mp hψ₂T)⟩

private noncomputable def roughDualSup {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : Set (StrongDual ℝ Y)) (y : Y) : ℝ :=
  sSup ((fun φ : StrongDual ℝ Y ↦ |φ y|) '' K)

private lemma roughDualSup_props {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set (StrongDual ℝ Y)} (hK_ne : K.Nonempty) (hK_norm : ∀ φ ∈ K, ‖φ‖ ≤ 1) :
    roughDualSup K 0 = 0 ∧ (∀ y, 0 ≤ roughDualSup K y) ∧ (∀ y, roughDualSup K y ≤ ‖y‖) ∧
      (∀ (φ : StrongDual ℝ Y), φ ∈ K → ∀ y, |φ y| ≤ roughDualSup K y) ∧
      (∀ y₁ y₂, roughDualSup K (y₁ + y₂) ≤ roughDualSup K y₁ + roughDualSup K y₂) ∧
      (∀ (c : ℝ) (y : Y), roughDualSup K (c • y) = |c| * roughDualSup K y) := by
  have hbdd : ∀ y : Y, BddAbove ((fun φ : StrongDual ℝ Y ↦ |φ y|) '' K) := fun y ↦
    ⟨‖y‖, forall_mem_image.mpr fun φ hφ ↦ abs_apply_le_norm_of_le_one (hK_norm φ hφ) y⟩
  have hne : ∀ y : Y, ((fun φ : StrongDual ℝ Y ↦ |φ y|) '' K).Nonempty := fun _ ↦ hK_ne.image _
  have hle : ∀ φ ∈ K, ∀ y, |φ y| ≤ roughDualSup K y := fun φ hφ y ↦
    le_csSup (hbdd y) (mem_image_of_mem _ hφ)
  have hnn : ∀ y, 0 ≤ roughDualSup K y := fun y ↦
    let ⟨φ₀, hφ₀⟩ := hK_ne; (abs_nonneg (φ₀ y)).trans (hle φ₀ hφ₀ y)
  have hnorm : ∀ y, roughDualSup K y ≤ ‖y‖ := fun y ↦
    csSup_le (hne y) (forall_mem_image.mpr fun φ hφ ↦ abs_apply_le_norm_of_le_one (hK_norm φ hφ) y)
  have h0 : roughDualSup K 0 = 0 := le_antisymm (by simpa using hnorm 0) (hnn 0)
  have hadd : ∀ y₁ y₂, roughDualSup K (y₁ + y₂) ≤ roughDualSup K y₁ + roughDualSup K y₂ :=
    fun y₁ y₂ ↦ csSup_le (hne _) (forall_mem_image.mpr fun φ hφ ↦
      (map_add φ y₁ y₂ ▸ abs_add_le _ _).trans (add_le_add (hle φ hφ y₁) (hle φ hφ y₂)))
  have hsmul_le : ∀ (c : ℝ) (y : Y), roughDualSup K (c • y) ≤ |c| * roughDualSup K y :=
    fun c y ↦ csSup_le (hne _) (forall_mem_image.mpr fun φ hφ ↦ by
      rw [map_smul, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hle φ hφ y) (abs_nonneg c))
  have hsmul : ∀ (c : ℝ) (y : Y), roughDualSup K (c • y) = |c| * roughDualSup K y := fun c y ↦ by
    by_cases hc : c = 0
    · simp [hc, h0]
    · refine le_antisymm (hsmul_le c y) ?_
      have hinv := mul_le_mul_of_nonneg_left (hsmul_le c⁻¹ (c • y)) (abs_nonneg c)
      rwa [inv_smul_smul₀ hc, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc),
        one_mul] at hinv
  exact ⟨h0, hnn, hnorm, hle, hadd, hsmul⟩

private noncomputable def roughDualSeminorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (StrongDual ℝ E)} (hK_ne : K.Nonempty) (hK_norm : ∀ φ ∈ K, ‖φ‖ ≤ 1) :
    Seminorm ℝ E := by
  obtain ⟨hp0, _, _, _, hpadd, hpsmul⟩ := roughDualSup_props hK_ne hK_norm
  exact Seminorm.ofSMulLE (roughDualSup K) hp0 hpadd fun r x ↦ by
    simpa [Real.norm_eq_abs] using (hpsmul r x).le

private lemma continuous_roughDualSeminorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (StrongDual ℝ E)} (hK_ne : K.Nonempty) (hK_norm : ∀ φ ∈ K, ‖φ‖ ≤ 1) :
    Continuous (roughDualSeminorm hK_ne hK_norm) := by
  let P := roughDualSeminorm hK_ne hK_norm
  obtain ⟨_, _, hpnorm, _, _, _⟩ := roughDualSup_props hK_ne hK_norm
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x z ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  have hp : roughDualSeminorm hK_ne hK_norm (x - z) ≤ ‖x - z‖ := hpnorm (x - z)
  have h1 := map_add_le_add (roughDualSeminorm hK_ne hK_norm) (x - z) z
  rw [sub_add_cancel] at h1
  have h2 := map_add_le_add (roughDualSeminorm hK_ne hK_norm) (z - x) x
  rw [sub_add_cancel, ← neg_sub x z, map_neg_eq_map] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma opNorm_sub_le_of_unit_ball {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : StrongDual ℝ Y} {r : ℝ} (hr : 0 ≤ r)
    (hunit : ∀ h : Y, ‖h‖ ≤ 1 → |g h| ≤ r) : ‖g‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound g hr fun w ↦ ?_
  by_cases hw : w = 0
  · simp [hw]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hu : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    simpa [Real.norm_eq_abs, map_smul, smul_eq_mul, abs_mul, abs_of_pos hw_pos,
      mul_inv_cancel_left₀ hw_pos.ne', mul_comm] using
      mul_le_mul_of_nonneg_left (hunit (‖w‖⁻¹ • w) hu) hw_pos.le

private lemma not_differentiableAt_roughDualSeminorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) {K : Set (StrongDual ℝ E)} (hK_ne : K.Nonempty)
    (hK_norm : ∀ φ ∈ K, ‖φ‖ ≤ 1)
    (hK_slice : ∀ (φ₁ : StrongDual ℝ E), φ₁ ∈ K → ∀ (s : ℝ) (y : E) (α : ℝ), |s| = 1 →
      α < s * φ₁ y → ∃ ψ₁ ∈ K, ∃ ψ₂ ∈ K, 2 * ε ≤ ‖ψ₁ - ψ₂‖ ∧ α < s * ψ₁ y ∧ α < s * ψ₂ y)
    (x₀ : E) : ¬ DifferentiableAt ℝ (roughDualSeminorm hK_ne hK_norm) x₀ := by
  intro hdiff
  let P := roughDualSeminorm hK_ne hK_norm
  obtain ⟨_, _, _, hple, hpadd, hpsmul⟩ := roughDualSup_props hK_ne hK_norm
  let L : StrongDual ℝ E := fderiv ℝ P x₀
  have hborn : HasBornFDerivAt P L x₀ := hasBornFDerivAt_iff_hasFDerivAt.mpr hdiff.hasFDerivAt
  obtain ⟨δ, hδ, hδ_spec⟩ := hasBornFDerivAt_real_iff.mp hborn
    (Metric.closedBall (0 : E) 1) (NormedSpace.isVonNBounded_closedBall ℝ E 1)
    (ε / 4) (by positivity)
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  have ht_spec : ∀ v : E, ‖v‖ ≤ 1 → |(P (x₀ + t • v) - P x₀) / t - L v| < ε / 4 := fun v hv ↦
    hδ_spec t (abs_pos.mpr ht_pos.ne') (by rw [abs_of_pos ht_pos]; exact half_lt_self hδ) v
      (mem_closedBall_zero_iff.mpr hv)
  have hp_step : ∀ h : E, ‖h‖ ≤ 1 →
      t * L h - (3 * ε / 8) * t < roughDualSup K (x₀ + t • h) - roughDualSup K x₀ := fun h hh ↦ by
    have hderiv := (abs_lt.mp (ht_spec h hh)).1
    have h1 : (L h - ε / 4) * t < P (x₀ + t • h) - P x₀ :=
      (lt_div_iff₀ ht_pos).mp (by linarith)
    have hmul : t * L h - (ε / 4) * t < P (x₀ + t • h) - P x₀ := by
      linarith [show (L h - ε / 4) * t = t * L h - (ε / 4) * t by ring]
    have hεt : 0 < (ε / 8) * t := mul_pos (by positivity) ht_pos
    change t * L h - (3 * ε / 8) * t < P (x₀ + t • h) - P x₀
    linarith [show (3 * ε / 8) * t = (ε / 4) * t + (ε / 8) * t by ring]
  by_cases hsmall : roughDualSup K x₀ ≤ (ε / 16) * t
  · obtain ⟨φ₁, hφ₁⟩ := hK_ne
    obtain ⟨ψ₁, hψ₁, ψ₂, hψ₂, hsep, -, -⟩ := hK_slice φ₁ hφ₁ 1 0 (-1) (by norm_num) (by simp)
    have hlt_norm : (3 / 2) * ε < ‖ψ₁ - ψ₂‖ := by linarith
    have hw_ex : ∃ w : E, ‖w‖ ≤ 1 ∧ (3 / 2) * ε < |(ψ₁ - ψ₂) w| := by
      by_contra hall; push Not at hall
      have hle_op : ‖ψ₁ - ψ₂‖ ≤ (3 / 2) * ε := opNorm_sub_le_of_unit_ball (by positivity) hall
      linarith
    obtain ⟨w, hw, hw_gt⟩ := hw_ex
    have hp_w : (3 / 4) * ε < roughDualSup K w := by
      have habs : |(ψ₁ - ψ₂) w| ≤ roughDualSup K w + roughDualSup K w := by
        calc |(ψ₁ - ψ₂) w| = |ψ₁ w - ψ₂ w| := rfl
          _ ≤ |ψ₁ w| + |ψ₂ w| := abs_sub _ _
          _ ≤ roughDualSup K w + roughDualSup K w := add_le_add (hple ψ₁ hψ₁ w) (hple ψ₂ hψ₂ w)
      linarith
    have hlow : ∀ u : E, ‖u‖ ≤ 1 → (3 / 4) * ε < roughDualSup K u →
        (5 / 8) * ε * t < P (x₀ + t • u) - P x₀ := fun u hu hpu ↦ by
      have htri : roughDualSup K (t • u) ≤ roughDualSup K (x₀ + t • u) + roughDualSup K x₀ := by
        have hnegx : roughDualSup K (-x₀) = roughDualSup K x₀ := by
          simpa using hpsmul (-1) x₀
        calc roughDualSup K (t • u)
            = roughDualSup K ((x₀ + t • u) + -x₀) := by congr 1; abel
          _ ≤ roughDualSup K (x₀ + t • u) + roughDualSup K (-x₀) := hpadd _ _
          _ = roughDualSup K (x₀ + t • u) + roughDualSup K x₀ := by rw [hnegx]
      have htu : t * ((3 / 4) * ε) < roughDualSup K (t • u) := by
        rw [hpsmul t u, abs_of_pos ht_pos]
        exact mul_lt_mul_of_pos_left hpu ht_pos
      change (5 / 8) * ε * t < roughDualSup K (x₀ + t • u) - roughDualSup K x₀
      linarith [show (5 / 8) * ε * t = t * ((3 / 4) * ε) - 2 * ((ε / 16) * t) by ring]
    have hplus := hlow w hw hp_w
    have hminus := hlow (-w) (by simpa using hw) (by
      have hneg : roughDualSup K (-w) = roughDualSup K w := by
        simpa using hpsmul (-1) w
      rwa [hneg])
    have hup1 : P (x₀ + t • w) - P x₀ < t * L w + (ε / 4) * t := by
      have h1 : P (x₀ + t • w) - P x₀ < (L w + ε / 4) * t :=
        (div_lt_iff₀ ht_pos).mp (by linarith [(abs_lt.mp (ht_spec w hw)).2])
      linarith [show (L w + ε / 4) * t = t * L w + (ε / 4) * t by ring]
    have hup2 : P (x₀ + t • (-w)) - P x₀ < -t * L w + (ε / 4) * t := by
      have h1 : P (x₀ + t • (-w)) - P x₀ < (L (-w) + ε / 4) * t :=
        (div_lt_iff₀ ht_pos).mp (by linarith [(abs_lt.mp (ht_spec (-w) (by simpa using hw))).2])
      have h2 : P (x₀ + t • (-w)) - P x₀ < t * L (-w) + (ε / 4) * t := by
        linarith [show (L (-w) + ε / 4) * t = t * L (-w) + (ε / 4) * t by ring]
      simpa [map_neg] using h2
    have hεt : 0 < ε * t := mul_pos hε ht_pos
    linarith [show (5 / 8) * ε * t + (5 / 8) * ε * t = (5 / 4) * (ε * t) by ring,
      show (ε / 4) * t + (ε / 4) * t = (1 / 2) * (ε * t) by ring]
  · push Not at hsmall
    have hne_sup : ((fun φ : StrongDual ℝ E ↦ |φ x₀|) '' K).Nonempty := hK_ne.image _
    obtain ⟨_, ⟨φ₁, hφ₁K, rfl⟩, hφ₁_gt⟩ := exists_lt_of_lt_csSup hne_sup
      (show roughDualSup K x₀ - (ε / 16) * t < roughDualSup K x₀ by
        linarith [mul_pos (by positivity : 0 < ε / 16) ht_pos])
    dsimp only at hφ₁_gt
    let s : ℝ := if 0 ≤ φ₁ x₀ then 1 else -1
    have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hs_eq : s * φ₁ x₀ = |φ₁ x₀| := by
      dsimp [s]; split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
    obtain ⟨ψ₁, hψ₁K, ψ₂, hψ₂K, hsep, hψ₁_gt, hψ₂_gt⟩ :=
      hK_slice φ₁ hφ₁K s x₀ (roughDualSup K x₀ - (ε / 16) * t) hs_abs (hs_eq ▸ hφ₁_gt)
    have hclose : ∀ φ ∈ K, roughDualSup K x₀ - (ε / 16) * t < s * φ x₀ →
        ‖s • φ - L‖ ≤ ε / 2 := fun φ hφK hφ_gt ↦ by
      refine opNorm_sub_le_of_unit_ball (by positivity) fun h hh ↦ ?_
      have hone : ∀ w : E, ‖w‖ ≤ 1 → (s • φ - L) w ≤ ε / 2 := fun w hw ↦ by
        have h1 : s * φ (x₀ + t • w) ≤ P (x₀ + t • w) :=
          (le_abs_self (s * φ (x₀ + t • w))).trans <|
            (by rw [abs_mul, hs_abs, one_mul] : |s * φ (x₀ + t • w)| = |φ (x₀ + t • w)|).le.trans
              (hple φ hφK (x₀ + t • w))
        have h2 : t * (s * φ w) = s * φ (x₀ + t • w) - s * φ x₀ := by
          rw [map_add, map_smul, smul_eq_mul]; ring
        have h3 : P (x₀ + t • w) - P x₀ < t * L w + (ε / 4) * t := by
          have h3a : P (x₀ + t • w) - P x₀ < (L w + ε / 4) * t :=
            (div_lt_iff₀ ht_pos).mp (by linarith [(abs_lt.mp (ht_spec w hw)).2])
          linarith [show (L w + ε / 4) * t = t * L w + (ε / 4) * t by ring]
        have hφ_gt' : P x₀ - (ε / 16) * t < s * φ x₀ := hφ_gt
        have hring : (ε / 2) * t = (3 * ε / 8) * t + (ε / 16) * t + (ε / 16) * t := by ring
        have hεt : 0 < (ε / 16) * t := mul_pos (by positivity) ht_pos
        have hlt : t * (s * φ w - L w) < t * (ε / 2) := by
          rw [mul_sub, mul_comm t (ε / 2)]
          change t * (s * φ w) - t * L w < (ε / 2) * t
          linarith [h1, h2, h3, hφ_gt', hring, hεt]
        exact ((mul_lt_mul_iff_right₀ ht_pos).mp hlt).le
      refine abs_le.mpr ⟨?_, hone h hh⟩
      have hneg := hone (-h) (by simpa using hh); simp only [map_neg] at hneg; linarith
    have hnorm_s : ‖s • ψ₁ - s • ψ₂‖ = ‖ψ₁ - ψ₂‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, hs_abs, one_mul]
    have htri : ‖s • ψ₁ - s • ψ₂‖ ≤ ‖s • ψ₁ - L‖ + ‖s • ψ₂ - L‖ := by
      rw [show s • ψ₁ - s • ψ₂ = (s • ψ₁ - L) - (s • ψ₂ - L) by abel]
      exact norm_sub_le _ _
    linarith [hclose ψ₁ hψ₁K hψ₁_gt, hclose ψ₂ hψ₂K hψ₂_gt]

private lemma exists_minimal_weakStar_lift_condensation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : Submodule ℝ E)
    {ε : ℝ} {KY₀ : Set (StrongDual ℝ Y)} (hKY₀_ne : KY₀.Nonempty)
    (hKY₀_norm : ∀ φ ∈ KY₀, ‖φ‖ ≤ 1)
    (hKY₀_slice : ∀ (φ₁ : StrongDual ℝ Y), φ₁ ∈ KY₀ → ∀ (S : Finset Y) (δ : ℝ), 0 < δ →
      ∃ ψ₁ ∈ KY₀, ∃ ψ₂ ∈ KY₀, 2 * ε ≤ ‖ψ₁ - ψ₂‖ ∧
        (∀ z ∈ S, |ψ₁ z - φ₁ z| < δ) ∧ (∀ z ∈ S, |ψ₂ z - φ₁ z| < δ)) :
    ∃ K : Set (StrongDual ℝ E), K.Nonempty ∧ (∀ φ ∈ K, ‖φ‖ ≤ 1) ∧
      (∀ (φ₁ : StrongDual ℝ E), φ₁ ∈ K → ∀ (s : ℝ) (y : E) (α : ℝ), |s| = 1 → α < s * φ₁ y →
        ∃ ψ₁ ∈ K, ∃ ψ₂ ∈ K, 2 * ε ≤ ‖ψ₁ - ψ₂‖ ∧ α < s * ψ₁ y ∧ α < s * ψ₂ y) := by
  let BE : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  let BY : Set (WeakDual ℝ Y) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hBE_comp : IsCompact BE := WeakDual.isCompact_closedBall 0 1
  have hBY_comp : IsCompact BY := WeakDual.isCompact_closedBall 0 1
  let KY : Set (WeakDual ℝ Y) := closure (WeakDual.toStrongDual ⁻¹' KY₀)
  have hKY_sub_BY : KY ⊆ BY := hBY_comp.isClosed.closure_subset_iff.mpr fun w hw ↦
    mem_closedBall_zero_iff.mpr (hKY₀_norm w.toStrongDual hw)
  let res : WeakDual ℝ E → WeakDual ℝ Y := fun w ↦
    StrongDual.toWeakDual (w.toStrongDual.comp Y.subtypeL)
  have hres_apply : ∀ (w : WeakDual ℝ E) (y : Y), res w y = w y.1 := fun _ _ ↦ rfl
  have hres_cont : Continuous res := by
    rw [continuous_iff_continuousAt]
    intro w
    rw [ContinuousAt, tendsto_iff_forall_eval_tendsto_topDualPairing]
    intro y
    change Tendsto (fun i ↦ res i y) (𝓝 w) (𝓝 (res w y))
    simpa only [hres_apply] using (WeakDual.eval_continuous y.1).tendsto w
  have hres_surj : KY ⊆ res '' BE := fun yStar hyStar ↦ by
    have hy_norm : ‖yStar.toStrongDual‖ ≤ 1 := mem_closedBall_zero_iff.mp (hKY_sub_BY hyStar)
    obtain ⟨ψ, hψ_apply, hψ_norm⟩ := exists_extension_norm_eq Y yStar.toStrongDual
    refine ⟨StrongDual.toWeakDual ψ, mem_closedBall_zero_iff.mpr (hψ_norm.trans_le hy_norm), ?_⟩
    refine DFunLike.ext _ _ fun y ↦ ?_
    change (StrongDual.toWeakDual ψ).toStrongDual y.1 = yStar y
    rw [StrongDual.toStrongDual_toWeakDual, hψ_apply]
    rfl
  let Fam : Set (Set (WeakDual ℝ E)) := {F | F ⊆ BE ∧ IsClosed F ∧ KY ⊆ res '' F}
  have hBE_mem : BE ∈ Fam := ⟨Subset.rfl, hBE_comp.isClosed, hres_surj⟩
  obtain ⟨Fmin, _, hFmin_min⟩ := zorn_superset_nonempty Fam (fun C hC_sub hC_chain hC_ne ↦ by
    obtain ⟨F₁, hF₁C⟩ := hC_ne
    refine ⟨⋂₀ C, ⟨(sInter_subset_of_mem hF₁C).trans (hC_sub hF₁C).1,
      isClosed_sInter fun F hFC ↦ (hC_sub hFC).2.1, fun yStar hyStar ↦ ?_⟩,
      fun F hFC ↦ sInter_subset_of_mem hFC⟩
    have : Nonempty C := ⟨⟨F₁, hF₁C⟩⟩
    have hdir : Directed (· ⊇ ·) (fun F : C ↦ F.1 ∩ res ⁻¹' {yStar}) := fun A B ↦ by
      rcases hC_chain.total A.2 B.2 with hAB | hBA
      · exact ⟨A, inter_subset_inter_left _ Subset.rfl, inter_subset_inter_left _ hAB⟩
      · exact ⟨B, inter_subset_inter_left _ hBA, inter_subset_inter_left _ Subset.rfl⟩
    have hne_i : ∀ F : C, (F.1 ∩ res ⁻¹' {yStar}).Nonempty := fun F ↦ by
      obtain ⟨w, hwF, hwy⟩ := (hC_sub F.2).2.2 hyStar
      exact ⟨w, hwF, hwy⟩
    have hcomp_i : ∀ F : C, IsCompact (F.1 ∩ res ⁻¹' {yStar}) := fun F ↦
      hBE_comp.of_isClosed_subset
        ((hC_sub F.2).2.1.inter (isClosed_singleton.preimage hres_cont))
        (inter_subset_left.trans (hC_sub F.2).1)
    obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun F : C ↦ F.1 ∩ res ⁻¹' {yStar}) hdir hne_i hcomp_i
      fun F : C ↦ (hC_sub F.2).2.1.inter (isClosed_singleton.preimage hres_cont)
    rw [mem_iInter] at hw
    exact ⟨w, mem_sInter.mpr fun F hFC ↦ (hw ⟨F, hFC⟩).1, (hw ⟨F₁, hF₁C⟩).2⟩)
    BE hBE_mem
  obtain ⟨hFmin_sub, hFmin_closed, hFmin_surj⟩ := hFmin_min.1
  let K : Set (StrongDual ℝ E) := WeakDual.toStrongDual ⁻¹' (Fmin ∩ res ⁻¹' KY)
  have hK_ne : K.Nonempty := by
    obtain ⟨φ₀, hφ₀⟩ := hKY₀_ne
    have hy₀ : StrongDual.toWeakDual φ₀ ∈ KY := subset_closure hφ₀
    obtain ⟨w, hwF, hwy⟩ := hFmin_surj hy₀
    exact ⟨w.toStrongDual, by
      change StrongDual.toWeakDual w.toStrongDual ∈ Fmin ∩ res ⁻¹' KY
      have hw_eq : StrongDual.toWeakDual w.toStrongDual = w :=
        StrongDual.toWeakDual.apply_symm_apply w
      rw [hw_eq]
      exact ⟨hwF, show res w ∈ KY by rw [hwy]; exact hy₀⟩⟩
  have hK_norm : ∀ φ ∈ K, ‖φ‖ ≤ 1 := fun φ hφ ↦ mem_closedBall_zero_iff.mp (hFmin_sub hφ.1)
  refine ⟨K, hK_ne, hK_norm, fun φ₁ hφ₁K s y α hs hα ↦ ?_⟩
  let V : Set (WeakDual ℝ E) := {w | α < s * w y}
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const (continuous_const.mul (WeakDual.eval_continuous y))
  have hφ₁V : StrongDual.toWeakDual φ₁ ∈ V := by
    change α < s * (StrongDual.toWeakDual φ₁) y
    simpa [StrongDual.coe_toWeakDual] using hα
  have hnot_sub : ¬ (KY ⊆ res '' (Fmin \ V)) := fun hsub ↦ by
    have hmem : Fmin \ V ∈ Fam :=
      ⟨sdiff_subset.trans hFmin_sub, hFmin_closed.sdiff hV_open, hsub⟩
    exact (hFmin_min.2 hmem sdiff_subset hφ₁K.1).2 hφ₁V
  rw [not_subset] at hnot_sub
  obtain ⟨y₁, hy₁KY, hy₁_not⟩ := hnot_sub
  have hcomp_diff : IsCompact (Fmin \ V) :=
    hBE_comp.of_isClosed_subset (hFmin_closed.sdiff hV_open) (sdiff_subset.trans hFmin_sub)
  have hclosed_im : IsClosed (res '' (Fmin \ V)) := (hcomp_diff.image hres_cont).isClosed
  have hU_open : IsOpen (res '' (Fmin \ V))ᶜ := hclosed_im.isOpen_compl
  obtain ⟨w₀, hw₀U, hw₀KY₀⟩ := mem_closure_iff.mp hy₁KY (res '' (Fmin \ V))ᶜ hU_open hy₁_not
  have hw₀_diff : ∀ w ∈ Fmin, res w = w₀ → w ∈ V := fun w hwF hwy ↦ by
    by_contra hnV
    exact hw₀U ⟨w, ⟨hwF, hnV⟩, hwy⟩
  obtain ⟨w₁, hw₁F, hw₁_res⟩ := hFmin_surj (subset_closure hw₀KY₀)
  have hw₁V : w₁ ∈ V := hw₀_diff w₁ hw₁F hw₁_res
  let gap : ℝ := s * w₁ y - α
  have hgap : 0 < gap := sub_pos.mpr hw₁V
  let V₀ : Set (WeakDual ℝ E) := {w | |w y - w₁ y| < gap / 2}
  have hV₀_open : IsOpen V₀ := isOpen_lt
    ((WeakDual.eval_continuous y).sub continuous_const).abs continuous_const
  have hw₁V₀ : w₁ ∈ V₀ := by simp [V₀, hgap]
  have hnot_sub₀ : ¬ (KY ⊆ res '' (Fmin \ V₀)) := fun hsub ↦ by
    have hmem : Fmin \ V₀ ∈ Fam :=
      ⟨sdiff_subset.trans hFmin_sub, hFmin_closed.sdiff hV₀_open, hsub⟩
    exact (hFmin_min.2 hmem sdiff_subset hw₁F).2 hw₁V₀
  rw [not_subset] at hnot_sub₀
  obtain ⟨y₂, hy₂KY, hy₂_not⟩ := hnot_sub₀
  have hclosed_im₀ : IsClosed (res '' (Fmin \ V₀)) :=
    ((hBE_comp.of_isClosed_subset (hFmin_closed.sdiff hV₀_open)
      (sdiff_subset.trans hFmin_sub)).image hres_cont).isClosed
  have hU₀_open : IsOpen (res '' (Fmin \ V₀))ᶜ := hclosed_im₀.isOpen_compl
  obtain ⟨w₂, hw₂U₀, hw₂KY₀⟩ :=
    mem_closure_iff.mp hy₂KY (res '' (Fmin \ V₀))ᶜ hU₀_open hy₂_not
  obtain ⟨O, hO_open, hO_pre⟩ := isOpen_induced_iff.mp hU₀_open
  have hw₂O : (fun z : Y ↦ w₂ z) ∈ O := (Set.ext_iff.mp hO_pre w₂).mpr hw₂U₀
  obtain ⟨S, u, hu, hSu⟩ := isOpen_pi_iff.mp hO_open (fun z : Y ↦ w₂ z) hw₂O
  have hball : ∀ z : Y, ∃ r > 0, (z ∈ S → Metric.ball (w₂ z) r ⊆ u z) := fun z ↦ by
    by_cases hzS : z ∈ S
    · obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp (hu z hzS).1 (w₂ z) (hu z hzS).2
      exact ⟨r, hr, fun _ ↦ hru⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hzS h).elim⟩
  choose r hr_pos hr_sub using hball
  let δ : ℝ := if hS : S.Nonempty then S.inf' hS r else 1
  have hδ : 0 < δ := by
    dsimp [δ]; split_ifs with hS
    · exact (Finset.lt_inf'_iff hS).mpr fun z _ ↦ hr_pos z
    · exact zero_lt_one
  obtain ⟨φY₁, hφY₁, φY₂, hφY₂, hsepY, hnear₁, hnear₂⟩ :=
    hKY₀_slice w₂.toStrongDual hw₂KY₀ S δ hδ
  have lift_near : ∀ φY ∈ KY₀, (∀ z ∈ S, |φY z - w₂.toStrongDual z| < δ) →
      ∃ ψ ∈ K, (∀ z : Y, ψ z.1 = φY z) ∧ α < s * ψ y := fun φY hφY hnear ↦ by
    have hmemU₀ : StrongDual.toWeakDual φY ∈ (res '' (Fmin \ V₀))ᶜ := by
      refine (Set.ext_iff.mp hO_pre (StrongDual.toWeakDual φY)).mp ?_
      refine hSu fun z hzS ↦ hr_sub z (Finset.mem_coe.mp hzS) ?_
      rw [Metric.mem_ball, Real.dist_eq]
      have hz_lt : |φY z - w₂.toStrongDual z| < δ := hnear z (Finset.mem_coe.mp hzS)
      have hδ_le : δ ≤ r z := by
        have hS : S.Nonempty := ⟨z, Finset.mem_coe.mp hzS⟩
        dsimp [δ]; split_ifs
        exact Finset.inf'_le r (Finset.mem_coe.mp hzS)
      have hlt_r : |((topDualPairing ℝ Y) (StrongDual.toWeakDual φY)) z - w₂ z| < r z :=
        hz_lt.trans_le hδ_le
      exact hlt_r
    obtain ⟨w, hwF, hwy⟩ := hFmin_surj (subset_closure hφY)
    have hwV₀ : w ∈ V₀ := by
      by_contra hnV₀
      exact hmemU₀ ⟨w, ⟨hwF, hnV₀⟩, hwy⟩
    have hwV : w ∈ V := by
      change α < s * w y
      have hdiff_s : |s * w y - s * w₁ y| < gap / 2 := by
        rw [← mul_sub, abs_mul, hs, one_mul]; exact hwV₀
      linarith [(abs_lt.mp hdiff_s).1]
    refine ⟨w.toStrongDual, ?_, fun z ↦ ?_, ?_⟩
    · change StrongDual.toWeakDual w.toStrongDual ∈ Fmin ∩ res ⁻¹' KY
      have hw_eq : StrongDual.toWeakDual w.toStrongDual = w :=
        StrongDual.toWeakDual.apply_symm_apply w
      rw [hw_eq]
      exact ⟨hwF, show res w ∈ KY by rw [hwy]; exact subset_closure hφY⟩
    · have hres_z : res w z = (StrongDual.toWeakDual φY) z := congrArg (fun f ↦ f z) hwy
      simpa [hres_apply, StrongDual.coe_toWeakDual] using hres_z
    · simpa [V] using hwV
  obtain ⟨ψ₁, hψ₁K, hψ₁_res, hψ₁_gt⟩ := lift_near φY₁ hφY₁ hnear₁
  obtain ⟨ψ₂, hψ₂K, hψ₂_res, hψ₂_gt⟩ := lift_near φY₂ hφY₂ hnear₂
  have hsepE : 2 * ε ≤ ‖ψ₁ - ψ₂‖ := by
    have hsub : ‖φY₁ - φY₂‖ ≤ ‖ψ₁ - ψ₂‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
      have heq : (φY₁ - φY₂) z = (ψ₁ - ψ₂) z.1 := by
        simp [hψ₁_res, hψ₂_res]
      rw [heq]
      exact ((ψ₁ - ψ₂).le_opNorm z.1).trans_eq (by simp)
    exact hsepY.trans hsub
  exact ⟨ψ₁, hψ₁K, ψ₂, hψ₂K, hsepE, hψ₁_gt, hψ₂_gt⟩

/-- If every continuous seminorm on a real normed space `E` admits at least one Fréchet
differentiability point, then every separable subspace of `E` has separable strong dual. -/
theorem VariationalAnalysis.isAsplundSpace_of_forall_continuous_seminorm_exists_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hsem : ∀ p : Seminorm ℝ E, Continuous p → ∃ x : E, DifferentiableAt ℝ p x) :
    VariationalAnalysis.IsAsplundSpace E := fun Y _ ↦ by
  by_contra hnot
  obtain ⟨ε, A₀, hε, hA₀_sub, hA₀_uncnt, hA₀_sep⟩ :=
    exists_uncountable_separated_closedBall_strongDual hnot
  obtain ⟨KY₀, hKY₀_ne, hKY₀_norm, hKY₀_slice⟩ :=
    exists_condensation_subset_strongDual hA₀_sub hA₀_uncnt hA₀_sep
  obtain ⟨K, hK_ne, hK_norm, hK_slice⟩ :=
    exists_minimal_weakStar_lift_condensation Y hKY₀_ne hKY₀_norm hKY₀_slice
  obtain ⟨x₀, hx₀⟩ := hsem (roughDualSeminorm hK_ne hK_norm)
    (continuous_roughDualSeminorm hK_ne hK_norm)
  exact not_differentiableAt_roughDualSeminorm hε hK_ne hK_norm hK_slice x₀ hx₀

/-- Every normed Fréchet differentiability space satisfies `VariationalAnalysis.IsAsplundSpace`. -/
theorem VariationalAnalysis.IsAsplundSpace.of_isFrechetDiffTVS
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsFrechetDiffTVS E] :
    VariationalAnalysis.IsAsplundSpace E :=
  VariationalAnalysis.isAsplundSpace_of_forall_continuous_seminorm_exists_differentiableAt
    fun p hp ↦ by
      have hd := IsFrechetDiffTVS.dense_bornDifferentiableAt isOpen_univ ⟨(0 : E), mem_univ 0⟩
        convex_univ hp.continuousOn p.convexOn
      obtain ⟨x, -, hx⟩ := hd.inter_open_nonempty univ isOpen_univ ⟨⟨0, mem_univ 0⟩, mem_univ _⟩
      exact ⟨x.1, bornDifferentiableAt_iff_differentiableAt.mp hx⟩

/-- Every normed Asplund TVS satisfies `VariationalAnalysis.IsAsplundSpace`. -/
theorem VariationalAnalysis.IsAsplundSpace.of_isAsplundTVS
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsAsplundTVS E] :
    VariationalAnalysis.IsAsplundSpace E :=
  VariationalAnalysis.IsAsplundSpace.of_isFrechetDiffTVS

end ForwardDirection

section ReverseDirection

private lemma exists_ball_rough_quotient_of_not_isFrechetDiffTVS
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hnot : ¬ IsFrechetDiffTVS E) :
    ∃ (D : Set E) (f : E → ℝ) (xStar z₀ : E) (r ρ₀ ε₀ : ℝ) (Klip : ℝ≥0),
      IsOpen D ∧ Convex ℝ D ∧ ContinuousOn f D ∧ ConvexOn ℝ D f ∧
      0 < r ∧ 0 < ρ₀ ∧ ρ₀ ≤ r / 2 ∧ 0 < ε₀ ∧
      Metric.ball xStar (3 * r) ⊆ D ∧ LipschitzOnWith Klip f (Metric.ball xStar (3 * r)) ∧
      Metric.ball z₀ ρ₀ ⊆ Metric.ball xStar r ∧
      (∀ x ∈ Metric.ball z₀ ρ₀, ∀ δ : ℝ, 0 < δ → δ ≤ r / 2 →
        ∃ v ∈ Metric.closedBall (0 : E) 1,
          ε₀ / 2 < (f (x + δ • v) + f (x - δ • v) - 2 * f x) / δ) := by
  rw [isFrechetDiffTVS_iff] at hnot; push Not at hnot
  obtain ⟨D, hDo, hDne, hDc, f, hf_cont, hf_conv, hnot_dense⟩ := hnot
  rw [dense_iff_inter_open] at hnot_dense; push Not at hnot_dense
  obtain ⟨W, hWo, ⟨x₀, hx₀W⟩, hW_empty⟩ := hnot_dense
  obtain ⟨rW, hrW, hrW_sub⟩ := Metric.isOpen_iff.mp (hDo.isOpenMap_subtype_val W hWo)
    x₀.1 (mem_image_of_mem _ hx₀W)
  obtain ⟨rL, Klip, hrL, hrLD, hLip⟩ :=
    exists_lipschitzOnWith_ball_of_continuousOn_convexOn hDo x₀.2 hf_cont hf_conv
  let r : ℝ := min (rL / 4) (rW / 2)
  have hr : 0 < r := lt_min (by positivity) (half_pos hrW)
  have h3r_sub : Metric.ball x₀.1 (3 * r) ⊆ Metric.ball x₀.1 rL :=
    Metric.ball_subset_ball (by have : r ≤ rL / 4 := min_le_left _ _; linarith)
  let B₀ : Set E := Metric.ball x₀.1 r
  have hB₀_D : B₀ ⊆ D := (Metric.ball_subset_ball (by linarith)).trans (h3r_sub.trans hrLD)
  have hB₀_nodiff : ∀ x ∈ B₀, ¬ DifferentiableAt ℝ f x := fun x hxB hdiff ↦ by
    obtain ⟨y, hyW, rfl⟩ := hrW_sub
      (Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hrW.le)) hxB)
    exact eq_empty_iff_forall_notMem.mp hW_empty y
      ⟨hyW, bornDifferentiableAt_iff_differentiableAt.mpr hdiff⟩
  let incl : B₀ → D := fun z ↦ ⟨z.1, hB₀_D z.2⟩
  let U : ℕ → Set B₀ := fun n ↦ incl ⁻¹' frechetRegOpen D f n
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    (isOpen_frechetRegOpen hDo hf_cont hf_conv n).preimage (continuous_subtype_val.subtype_mk _)
  have : BaireSpace B₀ := Metric.isOpen_ball.baireSpace
  have hnot_all_dense : ¬ ∀ n, Dense (U n) := fun hall ↦ by
    obtain ⟨z, -, hz⟩ := (dense_iInter_of_isOpen_nat hU_open hall).inter_open_nonempty univ
      isOpen_univ ⟨⟨x₀.1, Metric.mem_ball_self hr⟩, mem_univ _⟩
    exact hB₀_nodiff z.1 z.2 ((differentiableAt_iff_mem_iInter_frechetRegOpen hDo hf_cont hf_conv
      (incl z)).mpr (mem_iInter.mpr fun n ↦ mem_iInter.mp hz n))
  push Not at hnot_all_dense; obtain ⟨n₀, hn₀⟩ := hnot_all_dense
  rw [dense_iff_inter_open] at hn₀; push Not at hn₀
  obtain ⟨O, hOo, ⟨z₀Sub, hz₀O⟩, hO_disj⟩ := hn₀
  obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.isOpenMap_subtype_val O hOo)
    z₀Sub.1 (mem_image_of_mem _ hz₀O)
  let ρ₀ : ℝ := min (ρ₁ / 2) (r / 2)
  have hρ₀ : 0 < ρ₀ := lt_min (half_pos hρ₁) (half_pos hr)
  have hball_z₀_O : Metric.ball z₀Sub.1 ρ₀ ⊆ Subtype.val '' O :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hρ₁.le))).trans hρ₁_sub
  let ε₀ : ℝ := 1 / ((n₀ : ℝ) + 1)
  refine ⟨D, f, x₀.1, z₀Sub.1, r, ρ₀, ε₀, Klip, hDo, hDc, hf_cont, hf_conv,
    hr, hρ₀, min_le_right _ _, by positivity, h3r_sub.trans hrLD, hLip.mono h3r_sub,
    hball_z₀_O.trans (Subtype.coe_image_subset B₀ O), fun x hx δ hδ_pos hδ_le ↦ ?_⟩
  obtain ⟨xSub, hxO, rfl⟩ := hball_z₀_O hx
  have hx_notU : xSub ∉ U n₀ := fun hU ↦ eq_empty_iff_forall_notMem.mp hO_disj xSub ⟨hxO, hU⟩
  have h2δ_D : Metric.ball xSub.1 (2 * δ) ⊆ D := (Subset.trans (fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have hxB : ‖xSub.1 - x₀.1‖ < r := by simpa only [B₀, mem_ball, dist_eq_norm] using xSub.2
    have htri : ‖w - x₀.1‖ ≤ ‖w - xSub.1‖ + ‖xSub.1 - x₀.1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (w - xSub.1) (xSub.1 - x₀.1)
    linarith) (h3r_sub.trans hrLD))
  by_contra hno; push Not at hno
  exact hx_notU ⟨δ, hδ_pos, h2δ_D, ε₀ / 2, half_lt_self (by dsimp [ε₀]; positivity), hno⟩

private lemma separableSpace_closure_span {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Countable ι] (v : ι → E) :
    TopologicalSpace.SeparableSpace ((Submodule.span ℝ (Set.range v)).topologicalClosure) := by
  classical
  let Y : Submodule ℝ E := (Submodule.span ℝ (Set.range v)).topologicalClosure
  let evalQ : (ι →₀ ℚ) → Y := fun c ↦
    ⟨c.sum fun i q ↦ (q : ℝ) • v i, Submodule.le_topologicalClosure _ <| Submodule.sum_mem _
      fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  refine TopologicalSpace.SeparableSpace.of_denseRange evalQ (Metric.denseRange_iff.mpr ?_)
  intro ⟨x, hx⟩ ε hε
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_span
  let η : ℝ := (ε / 2) / ((c.support.card : ℝ) + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  have happrox : ∀ i : ι, ∃ q : ℚ, |((q : ℝ) - c i)| * ‖v i‖ < η := fun i ↦ by
    by_cases hvi : ‖v i‖ = 0
    · exact ⟨0, by simp [hvi, hη]⟩
    · have hpos : 0 < ‖v i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvi)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (c i) (div_pos hη hpos))
      exact ⟨q, (lt_div_iff₀ hpos).mp (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  choose q hq using happrox
  let qf : ι →₀ ℚ := Finsupp.onFinset c.support (fun i ↦ if i ∈ c.support then q i else 0)
    fun i hi ↦ by by_contra h; simp [h] at hi
  refine ⟨qf, (dist_triangle x (c.sum fun i r ↦ r • v i) _).trans_lt ?_⟩
  have hsub : (qf.sum fun i r ↦ (r : ℝ) • v i) - (c.sum fun i r ↦ r • v i) =
      ∑ i ∈ c.support, (((q i : ℝ) - c i) • v i) := by
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp),
      Finsupp.sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp only [Finsupp.onFinset_apply, hi, ↓reduceIte, sub_smul]
  have hdiff : dist (c.sum fun i r ↦ r • v i) (qf.sum fun i r ↦ (r : ℝ) • v i) < ε / 2 := by
    rw [dist_comm, dist_eq_norm, hsub]
    have hnorm : ‖∑ i ∈ c.support, ((q i : ℝ) - c i) • v i‖ ≤
        ∑ i ∈ c.support, |(q i : ℝ) - c i| * ‖v i‖ :=
      (norm_sum_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])
    have hsum : ∑ i ∈ c.support, |(q i : ℝ) - c i| * ‖v i‖ ≤ (c.support.card : ℝ) * η := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ c.support) ↦ (hq i).le
    have hlt : (c.support.card : ℝ) * η < ((c.support.card : ℝ) + 1) * η := by nlinarith
    exact (hnorm.trans hsum).trans_lt (hlt.trans_eq (by dsimp [η]; field_simp))
  linarith

private noncomputable def roughIterSeq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z₀ : E) (roughDir : E → ℕ → E) (enumQ : ℕ → ℕ →₀ ℚ) : ℕ → ℕ → E
  | 0, _ => z₀
  | k + 1, n =>
    if n % 2 = 0 then roughIterSeq z₀ roughDir enumQ k (n / 2)
    else roughDir
      ((enumQ (n / 2).unpair.1).sum fun i q ↦ (q : ℝ) • roughIterSeq z₀ roughDir enumQ k i)
      (n / 2).unpair.2

private lemma finsupp_sum_finset_single {E α : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset α) (idx : α → ℕ) (q : α → ℚ) (s : ℕ → E) :
    ((S.sum fun p ↦ Finsupp.single (idx p) (q p)).sum fun i r ↦ (r : ℝ) • s i) =
      ∑ p ∈ S, (q p : ℝ) • s (idx p) := by
  classical
  let φ : (ℕ →₀ ℚ) →+ E :=
    { toFun := fun f ↦ f.sum fun i r ↦ (r : ℝ) • s i
      map_zero' := by simp
      map_add' := fun f g ↦ Finsupp.sum_add_index'
        (fun _ ↦ by simp) (fun i a b ↦ by push_cast; rw [add_smul]) }
  change φ (S.sum fun p ↦ Finsupp.single (idx p) (q p)) = ∑ p ∈ S, (q p : ℝ) • s (idx p)
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    change (Finsupp.single (idx p) (q p)).sum (fun i (r : ℚ) ↦ (r : ℝ) • s i) = _
    rw [Finsupp.sum_single_index (by simp)]

private lemma exists_separable_submodule_nowhere_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xStar z₀ : E} {r ρ₀ ε₀ : ℝ} {Klip : ℝ≥0}
    (hr : 0 < r) (_hρ₀ : 0 < ρ₀) (hε₀ : 0 < ε₀)
    (hLip : LipschitzOnWith Klip f (Metric.ball xStar (3 * r)))
    (hz₀_sub : Metric.ball z₀ ρ₀ ⊆ Metric.ball xStar r)
    (hrough : ∀ x ∈ Metric.ball z₀ ρ₀, ∀ δ : ℝ, 0 < δ → δ ≤ r / 2 →
      ∃ v ∈ Metric.closedBall (0 : E) 1,
        ε₀ / 2 < (f (x + δ • v) + f (x - δ • v) - 2 * f x) / δ) :
    ∃ (Y : Submodule ℝ E) (zY : Y), zY.1 = z₀ ∧ CompleteSpace Y ∧
      TopologicalSpace.SeparableSpace Y ∧
      ∀ y ∈ Metric.ball zY ρ₀, ¬ DifferentiableAt ℝ (fun w : Y ↦ f w.1) y := by
  classical
  let δSeq : ℕ → ℝ := fun m ↦ (r / 2) / ((m : ℝ) + 1)
  have hδSeq_pos : ∀ m, 0 < δSeq m := fun _ ↦ div_pos (half_pos hr) (by positivity)
  have hδSeq_le : ∀ m, δSeq m ≤ r / 2 := fun m ↦
    div_le_self (half_pos hr).le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hpick : ∀ (x : E) (m : ℕ), ∃ v : E, ‖v‖ ≤ 1 ∧
      (x ∈ Metric.ball z₀ ρ₀ →
        ε₀ / 2 < (f (x + δSeq m • v) + f (x - δSeq m • v) - 2 * f x) / δSeq m) := fun x m ↦ by
    by_cases hx : x ∈ Metric.ball z₀ ρ₀
    · obtain ⟨v, hv_mem, hv_gt⟩ := hrough x hx (δSeq m) (hδSeq_pos m) (hδSeq_le m)
      exact ⟨v, mem_closedBall_zero_iff.mp hv_mem, fun _ ↦ hv_gt⟩
    · exact ⟨0, by simp, fun h ↦ (hx h).elim⟩
  choose roughDir hrough_norm hrough_gt using hpick
  have : Encodable (ℕ →₀ ℚ) := inferInstance
  have : Countable (ℕ →₀ ℚ) := Encodable.countable
  have : Nonempty (ℕ →₀ ℚ) := ⟨0⟩
  obtain ⟨enumQ, henumQ⟩ := exists_surjective_nat (ℕ →₀ ℚ)
  let seq := roughIterSeq z₀ roughDir enumQ
  let qComb : (ℕ → E) → ℕ → E := fun s j ↦ (enumQ j).sum fun i q ↦ (q : ℝ) • s i
  have hseq_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ i : ℕ, ∃ i' : ℕ, seq k₂ i' = seq k₁ i := by
    intro k₁ k₂ hk; induction hk with
    | refl => exact fun i ↦ ⟨i, rfl⟩
    | step _ ih =>
      intro i; obtain ⟨i', hi'⟩ := ih i
      exact ⟨2 * i', by simp [seq, roughIterSeq, hi']⟩
  let allSeq : ℕ × ℕ → E := fun p ↦ seq p.1 p.2
  let Y : Submodule ℝ E := (Submodule.span ℝ (Set.range allSeq)).topologicalClosure
  have hz₀Y : z₀ ∈ Y := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(0, 0), rfl⟩)
  have hrough_mem : ∀ k j m, roughDir (qComb (seq k) j) m ∈ Y := fun k j m ↦ by
    refine Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨(k + 1, 2 * Nat.pair j m + 1), ?_⟩)
    have hmod : (2 * Nat.pair j m + 1) % 2 = 1 := by omega
    have hdiv : (2 * Nat.pair j m + 1) / 2 = Nat.pair j m := by omega
    simp [allSeq, seq, roughIterSeq, qComb, hmod, hdiv]
  have hqComb_dense : ∀ (y : Y) (η : ℝ), 0 < η → ∃ k j : ℕ, ‖y.1 - qComb (seq k) j‖ < η := by
    intro y η hη
    obtain ⟨w, hw_span, hw_dist⟩ := Metric.mem_closure_iff.mp y.2 (η / 2) (half_pos hη)
    rw [dist_eq_norm] at hw_dist
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw_span
    let K : ℕ := c.support.sup Prod.fst
    have hlift : ∀ p : ℕ × ℕ, ∃ idx : ℕ, (p ∈ c.support → seq K idx = allSeq p) := fun p ↦ by
      by_cases hp : p ∈ c.support
      · obtain ⟨idx, hidx⟩ := hseq_mono (Finset.le_sup hp) p.2; exact ⟨idx, fun _ ↦ hidx⟩
      · exact ⟨0, fun h ↦ (hp h).elim⟩
    choose idx hidx using hlift
    let τ : ℝ := (η / 2) / ((c.support.card : ℝ) + 1)
    have hτ : 0 < τ := div_pos (half_pos hη) (by positivity)
    have hrat : ∀ p : ℕ × ℕ, ∃ q : ℚ, |((q : ℝ) - c p)| * ‖allSeq p‖ < τ := fun p ↦ by
      by_cases hn0 : ‖allSeq p‖ = 0
      · exact ⟨0, by simp [hn0, hτ]⟩
      · have hpos : 0 < ‖allSeq p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn0)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (c p) (div_pos hτ hpos))
        exact ⟨q, (lt_div_iff₀ hpos).mp (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
    choose q hq using hrat
    obtain ⟨j, hj⟩ := henumQ (c.support.sum fun p ↦ Finsupp.single (idx p) (q p))
    refine ⟨K, j, ?_⟩
    have hqComb_eq : qComb (seq K) j = ∑ p ∈ c.support, (q p : ℝ) • allSeq p := by
      dsimp only [qComb]; rw [hj, finsupp_sum_finset_single]
      exact Finset.sum_congr rfl fun p hp ↦ congrArg ((q p : ℝ) • ·) (hidx p hp)
    rw [hqComb_eq]
    have hdiff_w : ‖(c.sum fun p r ↦ r • allSeq p) - ∑ p ∈ c.support, (q p : ℝ) • allSeq p‖ <
        η / 2 := by
      rw [Finsupp.sum, ← Finset.sum_sub_distrib]
      have hnorm : ‖∑ p ∈ c.support, (c p • allSeq p - (q p : ℝ) • allSeq p)‖ ≤
          ∑ p ∈ c.support, |(q p : ℝ) - c p| * ‖allSeq p‖ :=
        (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun p _ ↦ by
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
      have hsum : ∑ p ∈ c.support, |(q p : ℝ) - c p| * ‖allSeq p‖ ≤ (c.support.card : ℝ) * τ := by
        simpa using Finset.sum_le_sum fun p (_ : p ∈ c.support) ↦ (hq p).le
      have hlt : (c.support.card : ℝ) * τ < ((c.support.card : ℝ) + 1) * τ := by nlinarith
      exact (hnorm.trans hsum).trans_lt (hlt.trans_eq (by dsimp [τ]; field_simp))
    have htri : ‖y.1 - ∑ p ∈ c.support, (q p : ℝ) • allSeq p‖ ≤
        ‖y.1 - (c.sum fun p r ↦ r • allSeq p)‖ +
          ‖(c.sum fun p r ↦ r • allSeq p) - ∑ p ∈ c.support, (q p : ℝ) • allSeq p‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y.1 - (c.sum fun p r ↦ r • allSeq p))
        ((c.sum fun p r ↦ r • allSeq p) - ∑ p ∈ c.support, (q p : ℝ) • allSeq p)
    linarith
  refine ⟨Y, ⟨z₀, hz₀Y⟩, rfl, (Submodule.isClosed_topologicalClosure _).completeSpace_coe,
    separableSpace_closure_span allSeq, fun y hy hdiff ↦ ?_⟩
  have hy_ball : y.1 ∈ Metric.ball z₀ ρ₀ := by simpa [Subtype.dist_eq] using hy
  let L : StrongDual ℝ Y := fderiv ℝ (fun w : Y ↦ f w.1) y
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := hasBornFDerivAt_real_iff.mp
    (hasBornFDerivAt_iff_hasFDerivAt.mpr hdiff.hasFDerivAt)
    (Metric.closedBall (0 : Y) 1) (NormedSpace.isVonNBounded_closedBall ℝ Y 1)
    (ε₀ / 8) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt ((r / 2) / δ₀)
  have hδm_lt : δSeq m < δ₀ := by
    dsimp [δSeq]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    linarith [(div_lt_iff₀ hδ₀).mp hm]
  obtain ⟨r_y, hr_y, hr_y_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y.1 hy_ball
  let η : ℝ := min (r_y / 2) (δSeq m * (ε₀ / 4) / (4 * (Klip : ℝ) + 1))
  obtain ⟨k, j, hkj⟩ := hqComb_dense y η
    (lt_min (half_pos hr_y) (div_pos (mul_pos (hδSeq_pos m) (by positivity)) (by positivity)))
  let xq : E := qComb (seq k) j
  have hxq_ball : xq ∈ Metric.ball z₀ ρ₀ := hr_y_sub <| by
    rw [mem_ball, dist_comm, dist_eq_norm]
    exact lt_trans (lt_of_lt_of_le hkj (min_le_left _ _)) (half_lt_self hr_y)
  let v : E := roughDir xq m
  let vY : Y := ⟨v, hrough_mem k j m⟩
  have hv_norm : ‖v‖ ≤ 1 := hrough_norm xq m
  have hvY_mem : vY ∈ Metric.closedBall (0 : Y) 1 := mem_closedBall_zero_iff.mpr hv_norm
  have hin3r : ∀ w ∈ Metric.ball z₀ ρ₀, ∀ s : ℝ, |s| ≤ r / 2 →
      w + s • v ∈ Metric.ball xStar (3 * r) := fun w hw s hs ↦ by
    have hw_r : ‖w - xStar‖ < r := by simpa [mem_ball, dist_eq_norm] using hz₀_sub hw
    have hsv : ‖s • v‖ ≤ r / 2 := by rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg v]
    rw [mem_ball, dist_eq_norm]
    have := norm_add_le (w - xStar) (s • v); rw [add_sub_right_comm] at ⊢; linarith
  have hy_in : y.1 ∈ Metric.ball xStar (3 * r) := by
    simpa only [zero_smul, add_zero] using hin3r y.1 hy_ball 0 (by rw [abs_zero]; positivity)
  have hxq_in : xq ∈ Metric.ball xStar (3 * r) := by
    simpa only [zero_smul, add_zero] using hin3r xq hxq_ball 0 (by rw [abs_zero]; positivity)
  have hyp_in : y.1 + δSeq m • v ∈ Metric.ball xStar (3 * r) :=
    hin3r y.1 hy_ball (δSeq m) (by rw [abs_of_pos (hδSeq_pos m)]; exact hδSeq_le m)
  have hym_in : y.1 - δSeq m • v ∈ Metric.ball xStar (3 * r) := by
    simpa [sub_eq_add_neg, neg_smul] using
      hin3r y.1 hy_ball (-δSeq m) (by rw [abs_neg, abs_of_pos (hδSeq_pos m)]; exact hδSeq_le m)
  have hxqp_in : xq + δSeq m • v ∈ Metric.ball xStar (3 * r) :=
    hin3r xq hxq_ball (δSeq m) (by rw [abs_of_pos (hδSeq_pos m)]; exact hδSeq_le m)
  have hxqm_in : xq - δSeq m • v ∈ Metric.ball xStar (3 * r) := by
    simpa [sub_eq_add_neg, neg_smul] using
      hin3r xq hxq_ball (-δSeq m) (by rw [abs_neg, abs_of_pos (hδSeq_pos m)]; exact hδSeq_le m)
  have hlip_p : |f (y.1 + δSeq m • v) - f (xq + δSeq m • v)| ≤ (Klip : ℝ) * ‖y.1 - xq‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul _ hyp_in _ hxqp_in
  have hlip_m : |f (y.1 - δSeq m • v) - f (xq - δSeq m • v)| ≤ (Klip : ℝ) * ‖y.1 - xq‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul _ hym_in _ hxqm_in
  have hlip_0 : |f y.1 - f xq| ≤ (Klip : ℝ) * ‖y.1 - xq‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul _ hy_in _ hxq_in
  have h4K : 4 * (Klip : ℝ) * ‖y.1 - xq‖ < δSeq m * (ε₀ / 4) := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Klip : ℝ) + 1)).mp
      (lt_of_lt_of_le hkj (min_le_right _ _))
    nlinarith [norm_nonneg (y.1 - xq), Klip.coe_nonneg]
  have hy_gt : ε₀ / 4 < (f (y.1 + δSeq m • v) + f (y.1 - δSeq m • v) - 2 * f y.1) / δSeq m := by
    have hxq_mul := (lt_div_iff₀ (hδSeq_pos m)).mp (hrough_gt xq m hxq_ball)
    rw [lt_div_iff₀ (hδSeq_pos m)]
    linarith [(abs_le.mp hlip_p).1, (abs_le.mp hlip_m).1, (abs_le.mp hlip_0).2]
  have hd1 := (abs_lt.mp (hδ₀_spec (δSeq m) (abs_pos.mpr (hδSeq_pos m).ne')
    (by rw [abs_of_pos (hδSeq_pos m)]; exact hδm_lt) vY hvY_mem)).2
  have hd2 := (abs_lt.mp (hδ₀_spec (δSeq m) (abs_pos.mpr (hδSeq_pos m).ne')
    (by rw [abs_of_pos (hδSeq_pos m)]; exact hδm_lt) (-vY) (by simpa using hvY_mem))).2
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_neg, ← sub_eq_add_neg,
    Submodule.coe_sub, map_neg] at hd1 hd2
  have hsum : (f (y.1 + δSeq m • v) + f (y.1 - δSeq m • v) - 2 * f y.1) / δSeq m =
      ((f (y.1 + δSeq m • v) - f y.1) / δSeq m - L vY) +
        ((f (y.1 - δSeq m • v) - f y.1) / δSeq m - -L vY) := by ring
  linarith

private lemma exists_differentiableAt_ball_of_separableSpace_strongDual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : Submodule ℝ E)
    [CompleteSpace Y] [TopologicalSpace.SeparableSpace (StrongDual ℝ Y)]
    {f : E → ℝ} {zY : Y} {ρ₀ : ℝ} {Klip : ℝ≥0} (hρ₀ : 0 < ρ₀)
    (hf_conv : ConvexOn ℝ (Metric.ball zY.1 ρ₀) f)
    (hLip : LipschitzOnWith Klip f (Metric.ball zY.1 ρ₀)) :
    ∃ yBar ∈ Metric.ball zY ρ₀, DifferentiableAt ℝ (fun w : Y ↦ f w.1) yBar := by
  classical
  obtain ⟨N, c₁, c₂, hc₁, hc₂, hN_equiv, hN_zero, hN_smul, hN_add, -, hN_diff⟩ :=
    VariationalAnalysis.exists_frechetSmooth_equiv_norm_of_separableSpace_strongDual (Y := Y)
  have hN_neg : ∀ y : Y, N (-y) = N y := fun y ↦ by simpa using hN_smul (-1) y
  let C : Set Y := Metric.closedBall zY (ρ₀ / 2)
  have hC_sub_ball : ∀ y ∈ C, y.1 ∈ Metric.ball zY.1 ρ₀ := fun y hy ↦ by
    have hd : dist y.1 zY.1 ≤ ρ₀ / 2 := by simpa [Subtype.dist_eq] using Metric.mem_closedBall.mp hy
    exact mem_ball.mpr (hd.trans_lt (half_lt_self hρ₀))
  have hzY_ball : zY.1 ∈ Metric.ball zY.1 ρ₀ := Metric.mem_ball_self hρ₀
  have hf_bound : ∀ y ∈ C, |f y.1 - f zY.1| ≤ (Klip : ℝ) * (ρ₀ / 2) := fun y hy ↦ by
    have hd : dist y.1 zY.1 ≤ ρ₀ / 2 := by simpa [Subtype.dist_eq] using Metric.mem_closedBall.mp hy
    have h1 : |f y.1 - f zY.1| ≤ (Klip : ℝ) * dist y.1 zY.1 := by
      simpa [Real.dist_eq] using hLip.dist_le_mul _ (hC_sub_ball y hy) _ hzY_ball
    exact h1.trans (mul_le_mul_of_nonneg_left hd Klip.coe_nonneg)
  let Φ : Y → EReal := fun y ↦ if y ∈ C then ((-f y.1 : ℝ) : EReal) else ⊤
  have hΦ_lsc : LowerSemicontinuous Φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
    cases a with
    | top => simp
    | bot =>
      have heq : Φ ⁻¹' Iic ⊥ = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
        rw [mem_preimage, mem_Iic] at hy; dsimp only [Φ] at hy
        split_ifs at hy
        · exact (not_le_of_gt (EReal.bot_lt_coe _)) hy
        · exact (not_le_of_gt (EReal.coe_lt_top 0 |>.trans_le' (EReal.bot_lt_coe 0).le)) hy
      exact heq ▸ isClosed_empty
    | coe s =>
      let gC : C → ℝ := fun y ↦ -f y.1.1
      have hgC_cont : Continuous gC :=
        (hLip.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun y ↦ hC_sub_ball y.1 y.2).neg
      have heq : Φ ⁻¹' Iic (s : EReal) = Subtype.val '' (gC ⁻¹' Iic s) := by
        ext y; constructor
        · intro h; rw [mem_preimage, mem_Iic] at h; dsimp only [Φ] at h
          by_cases hyC : y ∈ C
          · rw [ite_eq_left hyC, EReal.coe_le_coe_iff] at h; exact ⟨⟨y, hyC⟩, h, rfl⟩
          · simp [hyC] at h
        · rintro ⟨⟨w, hwC⟩, hws, rfl⟩
          rw [mem_preimage, mem_Iic]; dsimp only [Φ]
          rw [ite_eq_left hwC, EReal.coe_le_coe_iff]; exact hws
      rw [heq]
      exact Metric.isClosed_closedBall.isClosedEmbedding_subtypeVal.isClosedMap _
        (isClosed_Iic.preimage hgC_cont)
  have hΦ_bdd : ∃ m₀ : ℝ, ∀ y : Y, (m₀ : EReal) ≤ Φ y := by
    refine ⟨-f zY.1 - (Klip : ℝ) * ρ₀, fun y ↦ ?_⟩
    dsimp only [Φ]; split_ifs with hyC
    · exact EReal.coe_le_coe_iff.mpr
        (by linarith [(abs_le.mp (hf_bound y hyC)).2, mul_nonneg Klip.coe_nonneg hρ₀.le])
    · exact le_top
  let ε : ℝ := (Klip : ℝ) * ρ₀ + 1
  have hε : 0 < ε := by dsimp [ε]; positivity
  let lam : ℝ := c₁ * (ρ₀ / 4)
  have hlam : 0 < lam := mul_pos hc₁ (by positivity)
  have hzY_C : zY ∈ C := Metric.mem_closedBall_self (by positivity)
  have hΦ_min : ∀ y : Y, Φ zY ≤ Φ y + (ε : EReal) := fun y ↦ by
    dsimp only [Φ]; rw [ite_eq_left hzY_C]; split_ifs with hyC
    · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hK_nonneg : 0 ≤ (Klip : ℝ) * ρ₀ := mul_nonneg Klip.coe_nonneg hρ₀.le
      have hbd : f y.1 - f zY.1 ≤ (Klip : ℝ) * (ρ₀ / 2) := (abs_le.mp (hf_bound y hyC)).2
      have hhalf : (Klip : ℝ) * (ρ₀ / 2) ≤ (Klip : ℝ) * ρ₀ := by linarith
      dsimp only [ε]; linarith [hbd, hhalf]
    · simp
  obtain ⟨yBar, ψ, g, hN_bar, -, -, hbar_min, hψ_deriv, -⟩ :=
    VariationalAnalysis.exists_borwein_preiss_min hc₁ hc₂ hN_equiv hN_zero hN_neg hN_add hN_diff
      hΦ_lsc hΦ_bdd hε hlam (by simp [Φ, hzY_C]) hΦ_min
  have hyBar_dist : ‖yBar - zY‖ ≤ ρ₀ / 4 :=
    (mul_le_mul_iff_right₀ hc₁).mp ((hN_equiv (yBar - zY)).1.trans hN_bar)
  have hyBar_C : yBar ∈ C := by rw [mem_closedBall, dist_eq_norm]; linarith
  refine ⟨yBar, by rw [mem_ball, dist_eq_norm]; linarith, g,
    hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun η hη ↦ ?_)⟩
  obtain ⟨δψ, hδψ, hδψ_spec⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hψ_deriv).def hη)
  refine Metric.eventually_nhds_iff.mpr
    ⟨min (ρ₀ / 4) δψ, lt_min (by positivity) hδψ, fun {h} hh ↦ ?_⟩
  have hh_norm : ‖h‖ < min (ρ₀ / 4) δψ := by simpa [dist_zero_right] using hh
  have hh_ρ : ‖h‖ < ρ₀ / 4 := lt_of_lt_of_le hh_norm (min_le_left _ _)
  have hh_δ : ‖h‖ < δψ := lt_of_lt_of_le hh_norm (min_le_right _ _)
  have hp_C : yBar + h ∈ C := by
    rw [mem_closedBall, dist_eq_norm]
    have := norm_add_le (yBar - zY) h; rw [add_sub_right_comm] at ⊢; linarith
  have hm_C : yBar - h ∈ C := by
    rw [mem_closedBall, dist_eq_norm]
    rw [show yBar - h - zY = (yBar - zY) - h by abel]; linarith [norm_sub_le (yBar - zY) h]
  have hmin_p : f (yBar + h).1 - f yBar.1 ≤ ψ (yBar + h) - ψ yBar := by
    have hm1 := hbar_min (yBar + h)
    simp only [Φ, hyBar_C, hp_C, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm1; linarith
  have hmin_m : f (yBar - h).1 - f yBar.1 ≤ ψ (yBar - h) - ψ yBar := by
    have hm1 := hbar_min (yBar - h)
    simp only [Φ, hyBar_C, hm_C, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm1; linarith
  have hmid : 0 ≤ f (yBar + h).1 + f (yBar - h).1 - 2 * f yBar.1 := by
    have hc := hf_conv.2 (hC_sub_ball _ hp_C) (hC_sub_ball _ hm_C)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • (yBar + h).1 + (1 / 2 : ℝ) • (yBar - h).1 = yBar.1 := by
      rw [Submodule.coe_add, Submodule.coe_sub, sub_eq_add_neg, smul_add, smul_add, smul_neg]
      have hx1 : (1 / 2 : ℝ) • yBar.1 + (1 / 2 : ℝ) • yBar.1 = yBar.1 := by
        rw [← add_smul]; norm_num
      exact (by abel : (1 / 2 : ℝ) • yBar.1 + (1 / 2 : ℝ) • h.1 +
        ((1 / 2 : ℝ) • yBar.1 + -((1 / 2 : ℝ) • h.1)) =
        (1 / 2 : ℝ) • yBar.1 + (1 / 2 : ℝ) • yBar.1).trans hx1
    rw [hcomb] at hc; simp only [smul_eq_mul] at hc; linarith
  have hb_p : |ψ (yBar + h) - ψ yBar - g h| ≤ η * ‖h‖ := by
    simpa [Real.norm_eq_abs] using hδψ_spec (by simpa [dist_zero_right] using hh_δ)
  have hb_m : |ψ (yBar - h) - ψ yBar + g h| ≤ η * ‖h‖ := by
    simpa [Real.norm_eq_abs, ← sub_eq_add_neg, sub_neg_eq_add] using
      hδψ_spec (y := -h) (by simpa [dist_zero_right] using hh_δ)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hb_m).2], by linarith [(abs_le.mp hb_p).2]⟩

/-- **Namioka–Phelps theorem (converse direction)**: every real Banach space satisfying
`VariationalAnalysis.IsAsplundSpace` (every separable subspace has separable strong dual) is an
Asplund TVS (`IsAsplundTVS`). -/
theorem IsAsplundTVS.of_isAsplundSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hAsp : VariationalAnalysis.IsAsplundSpace E) : IsAsplundTVS E := by
  rw [isAsplundTVS_iff_isFrechetDiffTVS]; by_contra hnot
  obtain ⟨D, f, xStar, z₀, r, ρ₀, ε₀, Klip, -, -, -, hf_conv, hr, hρ₀, -, hε₀, h3r_D,
    hLip, hz₀_sub, hrough⟩ := exists_ball_rough_quotient_of_not_isFrechetDiffTVS hnot
  obtain ⟨Y, zY, hzY_eq, hY_comp, hY_sep, hY_nodiff⟩ :=
    exists_separable_submodule_nowhere_differentiableAt hr hρ₀ hε₀ hLip hz₀_sub hrough
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ Y) := hAsp Y hY_sep
  have hsub_zY : Metric.ball zY.1 ρ₀ ⊆ Metric.ball xStar (3 * r) := fun w hw ↦ by
    rw [hzY_eq] at hw
    have hw_r : ‖w - xStar‖ < r := by simpa [mem_ball, dist_eq_norm] using hz₀_sub hw
    rw [mem_ball, dist_eq_norm]; linarith
  obtain ⟨yBar, hyBar_ball, hyBar_diff⟩ :=
    exists_differentiableAt_ball_of_separableSpace_strongDual Y hρ₀
      (hf_conv.subset (hsub_zY.trans h3r_D) (convex_ball _ _)) (hLip.mono hsub_zY)
  exact hY_nodiff yBar hyBar_ball hyBar_diff

/-- **Namioka–Phelps equivalence**: a real Banach space `E` is an Asplund TVS (`IsAsplundTVS E`) if
and only if every separable subspace of `E` has separable strong dual
(`VariationalAnalysis.IsAsplundSpace E`). -/
theorem isAsplundTVS_iff_isAsplundSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : IsAsplundTVS E ↔ VariationalAnalysis.IsAsplundSpace E :=
  ⟨fun _ ↦ VariationalAnalysis.IsAsplundSpace.of_isAsplundTVS, IsAsplundTVS.of_isAsplundSpace⟩

/-- On a real Banach space `E`, `IsFrechetDiffTVS E` is equivalent to
`VariationalAnalysis.IsAsplundSpace E`. -/
theorem isFrechetDiffTVS_iff_isAsplundSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : IsFrechetDiffTVS E ↔ VariationalAnalysis.IsAsplundSpace E :=
  (isAsplundTVS_iff_isFrechetDiffTVS E).symm.trans (isAsplundTVS_iff_isAsplundSpace E)

/-- A real Banach space `E` is an Asplund TVS if and only if every continuous seminorm on `E` is
Fréchet differentiable on a dense $G_\delta$ subset of `E`. -/
theorem isAsplundTVS_iff_forall_continuous_seminorm (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    IsAsplundTVS E ↔ ∀ p : Seminorm ℝ E, Continuous p →
      ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, DifferentiableAt ℝ p x := by
  refine ⟨fun _ p hp ↦ ?_, fun hsem ↦ ?_⟩
  · obtain ⟨G', hG'δ, hG'd, hG'⟩ := IsAsplundTVS.exists_dense_isGδ_bornDifferentiableAt
      isOpen_univ ⟨(0 : E), mem_univ 0⟩ convex_univ hp.continuousOn p.convexOn
    let e := Homeomorph.Set.univ E
    exact ⟨e.symm ⁻¹' G', hG'δ.preimage e.symm.continuous, hG'd.preimage e.symm.isOpenMap,
      fun x hx ↦ bornDifferentiableAt_iff_differentiableAt.mp (hG' (e.symm x) hx)⟩
  · refine IsAsplundTVS.of_isAsplundSpace <|
      VariationalAnalysis.isAsplundSpace_of_forall_continuous_seminorm_exists_differentiableAt
        fun p hp ↦ ?_
    obtain ⟨G, -, hGd, hG⟩ := hsem p hp
    obtain ⟨x, -, hx⟩ := hGd.inter_open_nonempty univ isOpen_univ ⟨0, mem_univ 0⟩
    exact ⟨x, hG x hx⟩

end ReverseDirection

end NamiokaPhelps

/-! ### Section 3: Equivalence invariance and finite-family product permanence -/

section BanachProductsAndWitnesses

private lemma separableSpace_strongDual_of_surjective_precomp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ F)] (L : E →L[ℝ] F)
    (hsurj : Function.Surjective (fun f : StrongDual ℝ F ↦ f.comp L)) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ E) :=
  hsurj.denseRange.separableSpace <|
    (LipschitzWith.of_dist_le_mul (K := ⟨‖L‖, norm_nonneg L⟩) fun f g ↦ by
      change dist (f.comp L) (g.comp L) ≤ ‖L‖ * dist f g
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_comp, mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le (f - g) L).continuous

/-- Transfer of `VariationalAnalysis.IsAsplundSpace` along a continuous linear equivalence. -/
theorem ContinuousLinearEquiv.isAsplundSpace {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (hE : VariationalAnalysis.IsAsplundSpace E) :
    VariationalAnalysis.IsAsplundSpace F := fun Z _ ↦ by
  let Y : Submodule ℝ E := Z.map e.symm.toLinearMap
  have hYZ : ∀ y : Y, e y.1 ∈ Z := fun y ↦ by rcases y.2 with ⟨z, hz, hEq⟩; simpa [← hEq] using hz
  let eZY : Z ≃L[ℝ] Y :=
    { toLinearEquiv :=
        { toFun := fun z ↦ ⟨e.symm z.1, z.1, z.2, rfl⟩
          invFun := fun y ↦ ⟨e y.1, hYZ y⟩
          left_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.1)
          right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1)
          map_add' := fun _ _ ↦ Subtype.ext (map_add e.symm _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul e.symm _ _) }
      continuous_toFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk
        fun z ↦ ⟨z.1, z.2, rfl⟩
      continuous_invFun := (e.continuous.comp continuous_subtype_val).subtype_mk hYZ }
  have hY_sep : TopologicalSpace.SeparableSpace Y :=
    eZY.surjective.denseRange.separableSpace eZY.continuous
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ Y) := hE Y hY_sep
  exact separableSpace_strongDual_of_surjective_precomp (eZY : Z →L[ℝ] Y) fun g ↦
    ⟨g.comp (eZY.symm : Y →L[ℝ] Z), by ext z; simp⟩

/-- Invariance of `VariationalAnalysis.IsAsplundSpace` across `e : E ≃L[ℝ] F`. -/
theorem ContinuousLinearEquiv.isAsplundSpace_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) : VariationalAnalysis.IsAsplundSpace E ↔ VariationalAnalysis.IsAsplundSpace F :=
  ⟨e.isAsplundSpace, e.symm.isAsplundSpace⟩

/-- Finite product permanence for `VariationalAnalysis.IsAsplundSpace`. -/
theorem VariationalAnalysis.IsAsplundSpace.pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (hE : ∀ i, VariationalAnalysis.IsAsplundSpace (E i)) :
    VariationalAnalysis.IsAsplundSpace (∀ i, E i) := fun Z _ ↦ by
  classical
  let Y : ∀ i, Submodule ℝ (E i) := fun i ↦ Z.map (LinearMap.proj i)
  have hY_sep : ∀ i, TopologicalSpace.SeparableSpace (Y i) := fun i ↦ by
    let p : Z → Y i := fun z ↦ ⟨z.1 i, z.1, z.2, rfl⟩
    have hp_surj : Function.Surjective p := fun ⟨_, z, hz, hEq⟩ ↦ ⟨⟨z, hz⟩, Subtype.ext hEq⟩
    exact hp_surj.denseRange.separableSpace
      (((continuous_apply i).comp continuous_subtype_val).subtype_mk _)
  have : ∀ i, TopologicalSpace.SeparableSpace (StrongDual ℝ (Y i)) := fun i ↦ hE i (Y i) (hY_sep i)
  let sumL : (∀ i, StrongDual ℝ (Y i)) →L[ℝ] StrongDual ℝ (∀ i, Y i) :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ ∑ i : ι, (φ i).comp (ContinuousLinearMap.proj i)
        map_add' := fun φ ψ ↦ by ext u; simp [Finset.sum_add_distrib]
        map_smul' := fun c φ ↦ by ext u; simp [Finset.mul_sum] } (Fintype.card ι)
      fun φ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
        change ‖(∑ i : ι, (φ i).comp (ContinuousLinearMap.proj i)) u‖ ≤
          (Fintype.card ι : ℝ) * ‖φ‖ * ‖u‖
        rw [FunLike.coe_sum, Finset.sum_apply]
        have hsum : ‖∑ i : ι, (φ i).comp (ContinuousLinearMap.proj i) u‖ ≤
            ∑ _i : ι, ‖φ‖ * ‖u‖ :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
            ((φ i).le_opNorm (u i)).trans (mul_le_mul (norm_le_pi_norm φ i) (norm_le_pi_norm u i)
              (norm_nonneg _) (norm_nonneg _))
        simpa [mul_assoc] using hsum
  have hsum_surj : Function.Surjective sumL := fun G ↦ by
    let singleL : ∀ i : ι, Y i →L[ℝ] ∀ j : ι, Y j := fun i ↦
      LinearMap.mkContinuous
        { toFun := fun y ↦ Pi.single i y
          map_add' := fun y₁ y₂ ↦ funext fun j ↦ by
            by_cases h : j = i
            · subst h; simp
            · simp [h]
          map_smul' := fun c y ↦ funext fun j ↦ by
            by_cases h : j = i
            · subst h; simp
            · simp [h] } 1 fun y ↦ by
        rw [one_mul]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun j ↦ ?_
        by_cases h : j = i
        · subst h; simp
        · simp [h]
    refine ⟨fun i ↦ G.comp (singleL i), ?_⟩
    ext u; dsimp [sumL]
    change (∑ i : ι, (G.comp (singleL i)).comp (ContinuousLinearMap.proj i)) u = G u
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rw [← map_sum]
    refine congrArg G (funext fun j ↦ ?_)
    rw [Finset.sum_apply]
    have hpt : ∀ i : ι, singleL i (u i) j = if i = j then u j else 0 := fun i ↦ by
      change (@Pi.single ι (fun k ↦ Y k) _ _ i (u i)) j = _
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hpt]; simp
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (∀ i, Y i)) :=
    hsum_surj.denseRange.separableSpace sumL.continuous
  let emb : Z →ₗᵢ[ℝ] ∀ i, Y i :=
    { toLinearMap :=
        { toFun := fun z i ↦ ⟨z.1 i, z.1, z.2, rfl⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      norm_map' := fun _ ↦ rfl }
  refine separableSpace_strongDual_of_surjective_precomp emb.toContinuousLinearMap fun g ↦ ?_
  let M : Submodule ℝ (∀ i, Y i) := LinearMap.range emb.toLinearMap
  let eqv := LinearEquiv.ofInjective emb.toLinearMap emb.injective
  let gM : StrongDual ℝ M := LinearMap.mkContinuous (g.toLinearMap.comp eqv.symm.toLinearMap) ‖g‖
    fun m ↦ by
      have hm : emb (eqv.symm m) = m.1 := congrArg Subtype.val (eqv.apply_symm_apply m)
      have hnorm : ‖eqv.symm m‖ = ‖m‖ := (emb.norm_map _).symm.trans (congrArg norm hm)
      exact (g.le_opNorm (eqv.symm m)).trans_eq (by rw [hnorm])
  obtain ⟨G, hG, -⟩ := exists_extension_norm_eq M gM
  exact ⟨G, ContinuousLinearMap.ext fun z ↦
    (hG ⟨emb z, z, rfl⟩).trans (congrArg g (eqv.symm_apply_apply z))⟩

end BanachProductsAndWitnesses
