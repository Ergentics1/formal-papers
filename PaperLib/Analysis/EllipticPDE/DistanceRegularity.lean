/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundaryGreen.DistanceCollar
public import PaperLib.Analysis.Convex.OrientedDistance

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Tubular `C²` Regularity of the Signed Distance Function on `C²` Domains

This module establishes the classical Gilbarg–Trudinger tubular regularity theorem for the inward
signed distance function `Metric.inwardSignedDist Ω` on bounded `C²` domains `Ω ⊆ ℝⁿ` (`n ≥ 1`),
its interior collar specialization for `x ↦ Metric.infDist x Ωᶜ`, and explicit positive witnesses
on Euclidean unit balls.

## Main declarations

* `PaperLib.PDE.exists_tubular_c2_inwardSignedDist_of_isC2Domain`: on every bounded `C²` domain
  `Ω ⊆ ℝⁿ` (`n ≥ 1`), there exists `μ > 0` such that `Metric.inwardSignedDist Ω` is `C²` on the
  tubular neighborhood `{x | |Metric.inwardSignedDist Ω x| < μ}`, has unit gradient there,
  satisfies `gradient (Metric.inwardSignedDist Ω) x = c1InnerNormal hn Ω x` on `frontier Ω`, and
  has uniformly bounded second Fréchet derivative on `{x | |Metric.inwardSignedDist Ω x| < μ / 2}`.
* `PaperLib.PDE.exists_collar_c2_infDist_compl_of_isC2Domain`: interior collar specialization for
  `x ↦ Metric.infDist x Ωᶜ` on `{x ∈ Ω | Metric.infDist x Ωᶜ < μ}`.
* `PaperLib.PDE.inwardSignedDist_unitBall_eq`,
  `PaperLib.PDE.contDiffOn_two_inwardSignedDist_unitBall`: explicit signed distance formula and
  maximal tubular `C²` witness on the open unit ball `Metric.ball 0 1` in `ℝⁿ` (`n ≥ 1`).

## References

* R. L. Foote, *Regularity of the distance function*, Proc. Amer. Math. Soc. **92** (1984),
  153–155.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001 (§14.6).
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Metric Set TauCeti.PDE
open scoped ContDiff Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 1: Coordinate projections, local chart geometry, and nearest boundary points -/

section Helpers

variable {n : ℕ}

private def coord0CLM (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

private def e0Vec (hn : 0 < n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, hn⟩ 1

private def hyperplaneProjCLM (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _ - (coord0CLM hn).smulRight (e0Vec hn)

private def chartInnerNormal (hn : 0 < n)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖∇ (fun w ↦ Φ w ⟨0, hn⟩) z‖⁻¹ • ∇ (fun w ↦ Φ w ⟨0, hn⟩) z

private lemma e0Vec_apply_zero (hn : 0 < n) : e0Vec hn ⟨0, hn⟩ = 1 := by simp [e0Vec]

private lemma norm_e0Vec (hn : 0 < n) : ‖e0Vec hn‖ = 1 := by simp [e0Vec, PiLp.norm_single]

private lemma hyperplaneProjCLM_apply_zero (hn : 0 < n) (v : EuclideanSpace ℝ (Fin n)) :
    hyperplaneProjCLM hn v ⟨0, hn⟩ = 0 := by simp [hyperplaneProjCLM, coord0CLM, e0Vec_apply_zero]

private lemma hyperplaneProjCLM_eq_self_of_zero (hn : 0 < n) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ⟨0, hn⟩ = 0) : hyperplaneProjCLM hn v = v := by simp [hyperplaneProjCLM, coord0CLM, hv]

private lemma hyperplaneProjCLM_add_smul_e0Vec (hn : 0 < n) (w : EuclideanSpace ℝ (Fin n))
    (t : ℝ) : hyperplaneProjCLM hn (w + t • e0Vec hn) = hyperplaneProjCLM hn w := by
  ext i; simp [hyperplaneProjCLM, coord0CLM, e0Vec_apply_zero, add_smul]

private lemma hyperplaneProjCLM_add_coord0_e0Vec (hn : 0 < n) (v : EuclideanSpace ℝ (Fin n)) :
    hyperplaneProjCLM hn v + (v ⟨0, hn⟩) • e0Vec hn = v := by simp [hyperplaneProjCLM, coord0CLM]

private lemma eq_or_eq_neg_of_unit_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (horth : ∀ τ : E, ⟪τ, v⟫_ℝ = 0 → ⟪u, τ⟫_ℝ = 0) :
    u = v ∨ u = -v := by
  have hτu : ⟪u, u - ⟪u, v⟫_ℝ • v⟫_ℝ = 0 := horth _ (by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; ring)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at hτu
  rcases mul_eq_zero.mp (by nlinarith : (⟪u, v⟫_ℝ - 1) * (⟪u, v⟫_ℝ + 1) = 0) with h1 | hm1
  · left; exact sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_sub_sq_real, hu, hv]; linarith
  · right; exact eq_neg_of_add_eq_zero_left <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_add_sq_real, hu, hv]; linarith

private lemma chart_frontier_iff {hn : 0 < n} {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΩ_open : IsOpen Ω)
    (hU : IsOpen U) (hV : IsOpen V) (hΦUV : MapsTo Φ U V) (hL : LeftInvOn Ψ Φ U)
    (hR : RightInvOn Ψ Φ V) (hΦc : ContinuousOn Φ U) (hΨc : ContinuousOn Ψ V)
    (hchart : ∀ z ∈ U, z ∈ Ω ↔ 0 < Φ z ⟨0, hn⟩) {z : EuclideanSpace ℝ (Fin n)} (hzU : z ∈ U) :
    z ∈ frontier Ω ↔ Φ z ⟨0, hn⟩ = 0 := by
  have hcl : z ∈ closure Ω ↔ 0 ≤ Φ z ⟨0, hn⟩ := by
    constructor
    · intro hzcl; by_contra hlt; push Not at hlt
      let W := U ∩ (fun w ↦ Φ w ⟨0, hn⟩) ⁻¹' Iio 0
      have hW : IsOpen W := ((coord0CLM hn).continuous.comp_continuousOn hΦc).isOpen_inter_preimage
        hU isOpen_Iio
      obtain ⟨w, hwW, hwΩ⟩ := _root_.mem_closure_iff.mp hzcl W hW ⟨hzU, hlt⟩
      linarith [(hchart w hwW.1).mp hwΩ, show Φ w ⟨0, hn⟩ < 0 from hwW.2]
    · intro hge; rw [_root_.mem_closure_iff]; intro W hW hzW
      have hΨ_at := hΨc.continuousAt (hV.mem_nhds (hΦUV hzU))
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem (hV.mem_nhds (hΦUV hzU))
        (hΨ_at.preimage_mem_nhds ((hW.inter hU).mem_nhds (by rw [hL hzU]; exact ⟨hzW, hzU⟩)))
      let y₁ := Φ z + (ε / 2) • e0Vec hn
      obtain ⟨hy₁V, hΨy₁W, hΨy₁U⟩ := hball (by
        rw [mem_ball, dist_eq_norm, show y₁ - Φ z = (ε / 2) • e0Vec hn by simp [y₁],
          norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2), norm_e0Vec, mul_one]
        linarith)
      refine ⟨Ψ y₁, hΨy₁W, (hchart (Ψ y₁) hΨy₁U).mpr ?_⟩
      rw [hR hy₁V]; have : y₁ ⟨0, hn⟩ = Φ z ⟨0, hn⟩ + ε / 2 := by simp [y₁, e0Vec_apply_zero]
      linarith
  rw [frontier, Set.mem_sdiff, hΩ_open.interior_eq, hcl, hchart z hzU, not_lt]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

private lemma chart_fderiv_inv_and_grad_ne_zero {hn : 0 < n} {U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hU : IsOpen U) (hV : IsOpen V)
    (hΦUV : MapsTo Φ U V) (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V)
    (hΦcd : ContDiffOn ℝ 1 Φ U) (hΨcd : ContDiffOn ℝ 1 Ψ V)
    {z : EuclideanSpace ℝ (Fin n)} (hzU : z ∈ U) :
    (fderiv ℝ Ψ (Φ z)).comp (fderiv ℝ Φ z) = ContinuousLinearMap.id ℝ _ ∧
    (fderiv ℝ Φ z).comp (fderiv ℝ Ψ (Φ z)) = ContinuousLinearMap.id ℝ _ ∧
    ∇ (fun w ↦ Φ w ⟨0, hn⟩) z ≠ 0 := by
  have hΦ := ((hΦcd.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero).hasFDerivAt
  have hΨ := ((hΨcd.contDiffAt (hV.mem_nhds (hΦUV hzU))).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp1 : (fderiv ℝ Ψ (Φ z)).comp (fderiv ℝ Φ z) = ContinuousLinearMap.id ℝ _ :=
    ((hΨ.comp z hΦ).congr_of_eventuallyEq
      (Eventually.mono (hU.mem_nhds hzU) fun w hw ↦ (hL hw).symm)).unique (hasFDerivAt_id z)
  have hcomp2 : (fderiv ℝ Φ z).comp (fderiv ℝ Ψ (Φ z)) = ContinuousLinearMap.id ℝ _ := by
    have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (Ψ (Φ z))) (Ψ (Φ z)) := by rwa [hL hzU]
    have h := ((hΦ'.comp (Φ z) hΨ).congr_of_eventuallyEq
      (Eventually.mono (hV.mem_nhds (hΦUV hzU)) fun y hy ↦ (hR hy).symm)).unique
      (hasFDerivAt_id (Φ z))
    rwa [hL hzU] at h
  refine ⟨hcomp1, hcomp2, fun hgrad0 ↦ zero_ne_one (α := ℝ) ?_⟩
  have h0 : HasFDerivAt (fun w ↦ Φ w ⟨0, hn⟩) ((coord0CLM hn).comp (fderiv ℝ Φ z)) z :=
    (coord0CLM hn).hasFDerivAt.comp z hΦ
  have hinner : ⟪∇ (fun w ↦ Φ w ⟨0, hn⟩) z, fderiv ℝ Ψ (Φ z) (e0Vec hn)⟫_ℝ = 1 := by
    rw [gradient, InnerProductSpace.toDual_symm_apply, h0.fderiv, ContinuousLinearMap.comp_apply]
    have hv : fderiv ℝ Φ z (fderiv ℝ Ψ (Φ z) (e0Vec hn)) = e0Vec hn := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T (e0Vec hn)) hcomp2
    rw [hv]; exact e0Vec_apply_zero hn
  rwa [hgrad0, inner_zero_left] at hinner

private lemma abs_inwardSignedDist_eq_infDist_frontier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}
    (hΩne : Ω.Nonempty) (hΩcne : Ωᶜ.Nonempty) (x : E) :
    |Metric.inwardSignedDist Ω x| = infDist x (frontier Ω) := by
  by_cases hx : x ∈ closure Ω
  · rw [abs_of_nonneg ((Metric.inwardSignedDist_nonneg_iff_mem_closure hΩne).mpr hx)]
    exact Metric.inwardSignedDist_eq_infDist_frontier_of_mem_closure hΩne hΩcne hx
  · have hneg := (Metric.inwardSignedDist_neg_iff_notMem_closure hΩne).mpr hx
    have hEq := Metric.inwardSignedDist_eq_infDist_frontier_of_mem_closure hΩcne
      (by simpa only [compl_compl] using hΩne) (subset_closure fun h ↦ hx (subset_closure h))
    rw [Metric.inwardSignedDist_compl, frontier_compl] at hEq
    rw [abs_of_neg hneg, hEq]

private lemma exists_nearest_frontier_normal_rep {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1Domain hn Ω) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ q ∈ frontier Ω,
      dist x q = |Metric.inwardSignedDist Ω x| ∧
      x = q + Metric.inwardSignedDist Ω x • c1InnerNormal hn Ω q := by
  obtain ⟨q₀, hq₀⟩ := isC1Domain_frontier_nonempty hΩ
  have hΩcne : Ωᶜ.Nonempty := ⟨q₀, by simpa [hΩ.isOpen.interior_eq] using hq₀.2⟩
  obtain ⟨q, hq, hq_dist⟩ :=
    hΩ.isCompact_frontier.exists_infDist_eq_dist (isC1Domain_frontier_nonempty hΩ) x
  have hdist : dist x q = |Metric.inwardSignedDist Ω x| := by
    rw [← hq_dist, abs_inwardSignedDist_eq_infDist_frontier hΩ.nonempty hΩcne]
  refine ⟨q, hq, hdist, ?_⟩
  by_cases hxfr : x ∈ frontier Ω
  · have hd0 : Metric.inwardSignedDist Ω x = 0 :=
      (Metric.inwardSignedDist_eq_zero_iff_mem_frontier hΩ.nonempty hΩcne).mpr hxfr
    rw [hd0, abs_zero] at hdist
    have hxq : x = q := dist_eq_zero.mp hdist
    rw [hd0, zero_smul, add_zero, hxq]
  · have hd_ne : Metric.inwardSignedDist Ω x ≠ 0 := fun h0 ↦
      hxfr ((Metric.inwardSignedDist_eq_zero_iff_mem_frontier hΩ.nonempty hΩcne).mp h0)
    set r : ℝ := |Metric.inwardSignedDist Ω x|
    have hr_pos : 0 < r := abs_pos.mpr hd_ne
    have hxq_norm : ‖x - q‖ = r := by rwa [← dist_eq_norm]
    let u := r⁻¹ • (x - q)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hxq_norm,
        inv_mul_cancel₀ hr_pos.ne']
    have hxq_eq : x - q = r • u := by simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    have horth : ∀ τ, ⟪τ, c1InnerNormal hn Ω q⟫_ℝ = 0 → ⟪u, τ⟫_ℝ = 0 := fun τ hτ ↦ by
      have hτ_out : ⟪τ, c1OutwardNormal hn Ω q⟫_ℝ = 0 := by
        simpa [c1InnerNormal_apply, inner_neg_right] using hτ
      obtain ⟨γ, hγ0, hγd, hγf⟩ := exists_c1_boundary_curve hΩ hq hτ_out
      have hmin : IsLocalMin (fun t : ℝ ↦ ‖x - γ t‖ ^ 2) 0 := by
        filter_upwards [hγf] with t ht
        have hle : r ≤ ‖x - γ t‖ := by
          rw [← dist_eq_norm, ← hdist, ← hq_dist]; exact infDist_le_dist_of_mem ht
        rw [hγ0, hxq_norm]; exact pow_le_pow_left₀ hr_pos.le hle 2
      have hsub : HasDerivAt (fun t : ℝ ↦ x - γ t) (-τ) 0 :=
        ((hasDerivAt_const (0 : ℝ) x).sub hγd).congr_deriv (zero_sub τ)
      have hsq : HasDerivAt (fun t : ℝ ↦ ‖x - γ t‖ ^ 2) (-2 * ⟪x - q, τ⟫_ℝ) 0 := by
        have h2 := hsub.inner ℝ hsub
        rw [show (fun t : ℝ ↦ ⟪x - γ t, x - γ t⟫_ℝ) = fun t ↦ ‖x - γ t‖ ^ 2 from
          funext fun t ↦ real_inner_self_eq_norm_sq _] at h2
        exact h2.congr_deriv (by rw [hγ0, inner_neg_left, inner_neg_right, real_inner_comm]; ring)
      have h0 : -2 * ⟪x - q, τ⟫_ℝ = 0 := hmin.hasDerivAt_eq_zero hsq
      simp [u, real_inner_smul_left, show ⟪x - q, τ⟫_ℝ = 0 by linarith]
    obtain ⟨ε, hε, hspec⟩ :=
      (isBoundaryOutwardNormal_iff.mp (isBoundaryOutwardNormal_c1OutwardNormal hΩ)).2.1 q hq
    let t := min r ε / 2
    have ht_pos : 0 < t := by positivity
    have ht_r : t < r :=
      (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two).trans_lt (half_lt_self hr_pos)
    have ht_ε : t < ε :=
      (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans_lt (half_lt_self hε)
    have hmem_ball : q + t • u ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, show q + t • u - x = -(r - t) • u by
        rw [show x = q + r • u by rw [← hxq_eq]; abel]; simp [sub_smul],
        norm_smul, norm_neg, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
      linarith
    rcases eq_or_eq_neg_of_unit_orth hu_norm (norm_c1InnerNormal hΩ hq) horth with hu_eq | hu_neg
    · rcases lt_or_gt_of_ne hd_ne with hneg | hpos
      · exfalso
        have hsc0 : infDist x Ωᶜ = 0 := infDist_zero_of_mem fun hxΩ ↦
          not_lt.mpr ((Metric.inwardSignedDist_nonneg_iff_mem_closure hΩ.nonempty).mpr
            (subset_closure hxΩ)) hneg
        have hr_eq : r = infDist x Ω := by
          rw [show r = -Metric.inwardSignedDist Ω x from abs_of_neg hneg,
            Metric.inwardSignedDist_apply, hsc0, zero_sub, neg_neg]
        have hmem_Ω : q + t • u ∈ Ω := by
          have h1 := (hspec t ⟨ht_pos, ht_ε⟩).1
          rwa [hu_eq, c1InnerNormal_apply, smul_neg, ← sub_eq_add_neg]
        have hlt : dist x (q + t • u) < infDist x Ω := by
          rw [← hr_eq, dist_comm]; exact mem_ball.mp hmem_ball
        exact not_le_of_gt hlt (infDist_le_dist_of_mem hmem_Ω)
      · have hd_eq : Metric.inwardSignedDist Ω x = r := (abs_of_pos hpos).symm
        rw [hd_eq, ← hu_eq, ← hxq_eq]; abel
    · rcases lt_or_gt_of_ne hd_ne with hneg | hpos
      · have hd_eq : Metric.inwardSignedDist Ω x = -r := by
          rw [show r = -Metric.inwardSignedDist Ω x from abs_of_neg hneg, neg_neg]
        rw [hd_eq, neg_smul, ← smul_neg, ← hu_neg, ← hxq_eq]; abel
      · exfalso
        have hxΩ : x ∈ Ω := by
          simpa [hΩ.isOpen.interior_eq] using
            (Metric.inwardSignedDist_pos_iff_mem_interior hΩcne).mp hpos
        have hr_eq : r = infDist x Ωᶜ := by
          rw [show r = Metric.inwardSignedDist Ω x from abs_of_pos hpos,
            Metric.inwardSignedDist_apply, infDist_zero_of_mem hxΩ, sub_zero]
        have hnot_cl : q + t • u ∉ closure Ω := by
          have h2 := (hspec t ⟨ht_pos, ht_ε⟩).2
          rwa [hu_neg, c1InnerNormal_apply, neg_neg]
        exact hnot_cl (subset_closure (Metric.ball_infDist_compl_subset (hr_eq ▸ hmem_ball)))

end Helpers

/-! ### Section 2: Local tubular charts and global injectivity of the normal map -/

section TubularCharts

variable {n : ℕ}

/-- Local `C¹` tubular diffeomorphism at a boundary point `x₀ ∈ frontier Ω` of a `C²` domain. -/
private structure LocalTubularChart {hn : 0 < n} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) where
  (U V O₀ : Set (EuclideanSpace ℝ (Fin n)))
  (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  eF : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  r : ℝ
  (hr : 0 < r) (hU : IsOpen U) (hV : IsOpen V) (hO₀ : IsOpen O₀) (hx₀U : x₀ ∈ U)
  (hΦUV : MapsTo Φ U V) (hΨVU : MapsTo Ψ V U) (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V)
  (hΦcd : ContDiffOn ℝ 2 Φ U) (hΨcd : ContDiffOn ℝ 2 Ψ V)
  (hν_cd : ContDiffOn ℝ 1 (chartInnerNormal hn Φ) U)
  (hν_norm : ∀ z ∈ U, ‖chartInnerNormal hn Φ z‖ = 1)
  (hν_eq : ∀ z ∈ U, z ∈ frontier Ω → chartInnerNormal hn Φ z = c1InnerNormal hn Ω z)
  (hfr : ∀ z ∈ U, z ∈ frontier Ω ↔ Φ z ⟨0, hn⟩ = 0)
  (hF_eq : ∀ y, eF y = Ψ (hyperplaneProjCLM hn y) +
    (y ⟨0, hn⟩) • chartInnerNormal hn Φ (Ψ (hyperplaneProjCLM hn y)))
  (hO₀_cd : ContDiffOn ℝ 1 eF.symm O₀) (hballV : ball (Φ x₀) r ⊆ V)
  (hS_src : {y | |y ⟨0, hn⟩| < r ∧ hyperplaneProjCLM hn y ∈ ball (Φ x₀) r} ⊆ eF.source)
  (hS_tgt : ∀ y, |y ⟨0, hn⟩| < r → hyperplaneProjCLM hn y ∈ ball (Φ x₀) r → eF y ∈ O₀)

private lemma exists_local_tubular_chart {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2Domain hn Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) :
    Nonempty (LocalTubularChart (hn := hn) Ω x₀) := by
  obtain ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ :=
    ((isC2Domain_iff hn Ω).mp hΩ).2.2.2 x₀ hx₀
  have hΦ1 : ContDiffOn ℝ 1 Φ U := hΦcd.of_le (by norm_num)
  have hΨ1 : ContDiffOn ℝ 1 Ψ V := hΨcd.of_le (by norm_num)
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ Φ w ⟨0, hn⟩
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w ↦ ∇ ρ w
  let ν := chartInnerNormal hn Φ
  have hfr : ∀ z ∈ U, z ∈ frontier Ω ↔ Φ z ⟨0, hn⟩ = 0 := fun z hzU ↦
    chart_frontier_iff hΩ.isOpen hU hV hΦUV hL hR hΦ1.continuousOn hΨ1.continuousOn hchart hzU
  have hg_ne : ∀ z ∈ U, g z ≠ 0 := fun z hzU ↦
    (chart_fderiv_inv_and_grad_ne_zero hU hV hΦUV hL hR hΦ1 hΨ1 hzU).2.2
  have hg_cd : ContDiffOn ℝ 1 g U :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
      (((coord0CLM hn).contDiff.comp_contDiffOn hΦcd).fderiv_of_isOpen hU (m := 1) (by norm_num))
  have hν_cd : ContDiffOn ℝ 1 ν U :=
    ((hg_cd.norm ℝ hg_ne).inv fun z hzU ↦ norm_ne_zero_iff.mpr (hg_ne z hzU)).smul hg_cd
  have hν_norm : ∀ z ∈ U, ‖ν z‖ = 1 := fun z hzU ↦ by
    have hpos : 0 < ‖g z‖ := norm_pos_iff.mpr (hg_ne z hzU)
    change ‖‖g z‖⁻¹ • g z‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hν_eq : ∀ z ∈ U, z ∈ frontier Ω → ν z = c1InnerNormal hn Ω z := fun z hzU hzf ↦
    (c1InnerNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦ1 hΨ1 hchart hzU hzf).symm
  let P₀ := hyperplaneProjCLM hn
  let V₀ : Set (EuclideanSpace ℝ (Fin n)) := P₀ ⁻¹' V
  have hV₀_open : IsOpen V₀ := hV.preimage P₀.continuous
  let y₀ := Φ x₀
  have hy₀_0 : y₀ ⟨0, hn⟩ = 0 := (hfr x₀ hx₀U).mp hx₀
  have hP₀y₀ : P₀ y₀ = y₀ := hyperplaneProjCLM_eq_self_of_zero hn hy₀_0
  have hy₀V : y₀ ∈ V := hΦUV hx₀U
  have hy₀V₀ : y₀ ∈ V₀ := by simpa [V₀, hP₀y₀] using hy₀V
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ Ψ (P₀ y) + (y ⟨0, hn⟩) • ν (Ψ (P₀ y))
  have hΨP_cd : ContDiffOn ℝ 1 (fun y ↦ Ψ (P₀ y)) V₀ :=
    hΨ1.comp P₀.contDiff.contDiffOn fun _ hy ↦ hy
  have hνΨP_cd : ContDiffOn ℝ 1 (fun y ↦ ν (Ψ (P₀ y))) V₀ :=
    hν_cd.comp hΨP_cd fun _ hy ↦ hΨVU hy
  have hF_cd_y₀ : ContDiffAt ℝ 1 F y₀ :=
    (hΨP_cd.add ((coord0CLM hn).contDiff.contDiffOn.smul hνΨP_cd)).contDiffAt
      (hV₀_open.mem_nhds hy₀V₀)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (fderiv ℝ Ψ y₀).comp P₀ + (coord0CLM hn).smulRight (ν x₀)
  have hF_deriv : HasFDerivAt F L y₀ := by
    have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (P₀ y₀)) (P₀ y₀) := by
      rw [hP₀y₀]
      exact ((hΨ1.contDiffAt (hV.mem_nhds hy₀V)).differentiableAt one_ne_zero).hasFDerivAt
    have h1 : HasFDerivAt (fun y ↦ Ψ (P₀ y)) ((fderiv ℝ Ψ y₀).comp P₀) y₀ := by
      have hc := hΨd.comp y₀ P₀.hasFDerivAt
      rw [hP₀y₀] at hc
      exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h2_d : HasFDerivAt (fun y ↦ ν (Ψ (P₀ y))) (fderiv ℝ (fun y ↦ ν (Ψ (P₀ y))) y₀) y₀ :=
      ((hνΨP_cd.contDiffAt (hV₀_open.mem_nhds hy₀V₀)).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ (y ⟨0, hn⟩) • ν (Ψ (P₀ y)))
        ((coord0CLM hn).smulRight (ν x₀)) y₀ := by
      have hsm := (coord0CLM hn).hasFDerivAt.smul h2_d
      refine (hsm.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      have hval : ν (Ψ (P₀ y₀)) = ν x₀ := by rw [hP₀y₀, hL hx₀U]
      ext v
      simp [coord0CLM, hy₀_0, hval]
    exact h1.add h2
  have hL_inj : Function.Injective L := by
    intro v₁ v₂ hEq
    set v := v₁ - v₂
    have hv : L v = 0 := by rw [map_sub, hEq, sub_self]
    have hcomp2 := (chart_fderiv_inv_and_grad_ne_zero (hn := hn) hU hV hΦUV hL hR hΦ1 hΨ1 hx₀U).2.1
    have hρ_d : HasFDerivAt ρ ((coord0CLM hn).comp (fderiv ℝ Φ x₀)) x₀ :=
      (coord0CLM hn).hasFDerivAt.comp x₀
        ((hΦ1.contDiffAt (hU.mem_nhds hx₀U)).differentiableAt one_ne_zero).hasFDerivAt
    have hinner1 : ⟪g x₀, fderiv ℝ Ψ y₀ (P₀ v)⟫_ℝ = 0 := by
      rw [show g x₀ = ∇ ρ x₀ from rfl, gradient, InnerProductSpace.toDual_symm_apply, hρ_d.fderiv,
        ContinuousLinearMap.comp_apply]
      have hcancel : fderiv ℝ Φ x₀ (fderiv ℝ Ψ y₀ (P₀ v)) = P₀ v := by
        simpa [y₀, ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T (P₀ v)) hcomp2
      rw [hcancel]; exact hyperplaneProjCLM_apply_zero hn v
    have hinner2 : ⟪g x₀, (v ⟨0, hn⟩) • ν x₀⟫_ℝ = (v ⟨0, hn⟩) * ‖g x₀‖ := by
      rw [real_inner_smul_right, show ν x₀ = ‖g x₀‖⁻¹ • g x₀ from rfl, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr (hg_ne x₀ hx₀U)]
    have h0 : ⟪g x₀, L v⟫_ℝ = 0 := by rw [hv, inner_zero_right]
    have hv0 : v ⟨0, hn⟩ = 0 := by
      have hsum : (v ⟨0, hn⟩) * ‖g x₀‖ = 0 := by
        simpa [L, coord0CLM, inner_add_right, hinner1, hinner2] using h0
      exact (mul_eq_zero.mp hsum).resolve_right (norm_ne_zero_iff.mpr (hg_ne x₀ hx₀U))
    have hP0 : fderiv ℝ Ψ y₀ (P₀ v) = 0 := by simpa [L, coord0CLM, hv0] using hv
    have hPv : P₀ v = 0 := by
      have hcancel := congrArg (fderiv ℝ Φ x₀) hP0; rw [map_zero] at hcancel
      simpa [y₀, ContinuousLinearMap.comp_apply] using
        (congrArg (fun T ↦ T (P₀ v)) hcomp2).symm.trans hcancel
    have hv_zero : v = 0 := by
      rw [← hyperplaneProjCLM_add_coord0_e0Vec hn v, hv0, zero_smul, add_zero]
      exact hPv
    exact sub_eq_zero.mp hv_zero
  let eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective L.toLinearMap
      ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩).toContinuousLinearEquiv
  have hF_deriv_eL : HasFDerivAt F (eL : EuclideanSpace ℝ (Fin n) →L[ℝ] _) y₀ := hF_deriv
  let eF := hF_cd_y₀.toOpenPartialHomeomorph F hF_deriv_eL one_ne_zero
  have hFx₀ : F y₀ = x₀ := by simp [F, hP₀y₀, hy₀_0, y₀, hL hx₀U]
  have hsymm_at : ContDiffAt ℝ 1 eF.symm x₀ := by
    have hinv := hF_cd_y₀.to_localInverse hF_deriv_eL one_ne_zero; rwa [hFx₀] at hinv
  obtain ⟨O₁, hO₁_sub, hO₁_open, hx₀O₁⟩ :=
    _root_.mem_nhds_iff.mp (hsymm_at.eventually (by simp))
  let O₀ := O₁ ∩ eF.target
  have hO₀_open : IsOpen O₀ := hO₁_open.inter eF.open_target
  have hx₀O₀ : x₀ ∈ O₀ := ⟨hx₀O₁,
    hFx₀ ▸ hF_cd_y₀.image_mem_toOpenPartialHomeomorph_target hF_deriv_eL one_ne_zero⟩
  let D := (eF.source ∩ eF ⁻¹' O₀) ∩ V₀ ∩ V
  have hD_open : IsOpen D :=
    ((eF.continuousOn.isOpen_inter_preimage eF.open_source hO₀_open).inter hV₀_open).inter hV
  have hy₀D : y₀ ∈ D :=
    ⟨⟨⟨hF_cd_y₀.mem_toOpenPartialHomeomorph_source hF_deriv_eL one_ne_zero, by
      change F y₀ ∈ O₀; rwa [hFx₀]⟩, hy₀V₀⟩, hy₀V⟩
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_ball⟩ := Metric.isOpen_iff.mp hD_open y₀ hy₀D
  have hmemD : ∀ y, |y ⟨0, hn⟩| < ρ₀ / 2 → P₀ y ∈ ball y₀ (ρ₀ / 2) → y ∈ D := fun y hy1 hy2 ↦
    hρ₀_ball <| by
      have hdecomp : y - y₀ = (P₀ y - y₀) + (y ⟨0, hn⟩) • e0Vec hn := by
        have hsum := hyperplaneProjCLM_add_coord0_e0Vec hn y
        change P₀ y + (y ⟨0, hn⟩) • e0Vec hn = y at hsum
        calc y - y₀ = (P₀ y + (y ⟨0, hn⟩) • e0Vec hn) - y₀ := by rw [hsum]
          _ = (P₀ y - y₀) + (y ⟨0, hn⟩) • e0Vec hn := by abel
      rw [mem_ball, dist_eq_norm, hdecomp]
      have h1 : ‖P₀ y - y₀‖ < ρ₀ / 2 := by simpa [dist_eq_norm] using mem_ball.mp hy2
      have h2 : ‖(y ⟨0, hn⟩) • e0Vec hn‖ < ρ₀ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, norm_e0Vec, mul_one]; exact hy1
      linarith [norm_add_le (P₀ y - y₀) ((y ⟨0, hn⟩) • e0Vec hn)]
  exact ⟨⟨U, V, O₀, Φ, Ψ, eF, ρ₀ / 2, half_pos hρ₀_pos, hU, hV, hO₀_open, hx₀U,
    hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hν_cd, hν_norm, hν_eq, hfr, fun _ ↦ rfl,
    hO₀_open.contDiffOn_iff.mpr fun z hz ↦ hO₁_sub hz.1,
    (ball_subset_ball (half_lt_self hρ₀_pos).le).trans (hρ₀_ball.trans inter_subset_right),
    fun y hy ↦ (hmemD y hy.1 hy.2).1.1.1, fun y hy1 hy2 ↦ (hmemD y hy1 hy2).1.1.2⟩⟩

/-- Open boundary-chart neighborhood `W = U ∩ Φ⁻¹(ball (Φ x₀) r)` of a local tubular chart. -/
private lemma LocalTubularChart.isOpen_core {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : LocalTubularChart (hn := hn) Ω x₀) :
    IsOpen (C.U ∩ C.Φ ⁻¹' ball (C.Φ x₀) C.r) :=
  C.hΦcd.continuousOn.isOpen_inter_preimage C.hU isOpen_ball

private lemma LocalTubularChart.mem_core {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : LocalTubularChart (hn := hn) Ω x₀) :
    x₀ ∈ C.U ∩ C.Φ ⁻¹' ball (C.Φ x₀) C.r := by
  refine ⟨C.hx₀U, ?_⟩
  rw [Set.mem_preimage, Metric.mem_ball, dist_self]
  exact C.hr

/-- On the core neighborhood `W = U ∩ Φ⁻¹(ball (Φ x₀) r)` of a local tubular chart, the normal map
`(q, t) ↦ q + t • c1InnerNormal hn Ω q` is injective for `|t| < C.r`. -/
private lemma LocalTubularChart.normal_inj {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : LocalTubularChart (hn := hn) Ω x₀)
    {q₁ q₂ : EuclideanSpace ℝ (Fin n)} {t₁ t₂ : ℝ}
    (hq₁ : q₁ ∈ frontier Ω) (hq₂ : q₂ ∈ frontier Ω)
    (hq₁W : q₁ ∈ C.U ∩ C.Φ ⁻¹' ball (C.Φ x₀) C.r)
    (hq₂W : q₂ ∈ C.U ∩ C.Φ ⁻¹' ball (C.Φ x₀) C.r)
    (ht₁ : |t₁| < C.r) (ht₂ : |t₂| < C.r)
    (hEq : q₁ + t₁ • c1InnerNormal hn Ω q₁ = q₂ + t₂ • c1InnerNormal hn Ω q₂) :
    q₁ = q₂ ∧ t₁ = t₂ := by
  let y₁ := C.Φ q₁ + t₁ • e0Vec hn
  let y₂ := C.Φ q₂ + t₂ • e0Vec hn
  have hy₁0 : C.Φ q₁ ⟨0, hn⟩ = 0 := (C.hfr _ hq₁W.1).mp hq₁
  have hy₂0 : C.Φ q₂ ⟨0, hn⟩ = 0 := (C.hfr _ hq₂W.1).mp hq₂
  have hP₁ : hyperplaneProjCLM hn y₁ = C.Φ q₁ := by
    rw [hyperplaneProjCLM_add_smul_e0Vec, hyperplaneProjCLM_eq_self_of_zero hn hy₁0]
  have hP₂ : hyperplaneProjCLM hn y₂ = C.Φ q₂ := by
    rw [hyperplaneProjCLM_add_smul_e0Vec, hyperplaneProjCLM_eq_self_of_zero hn hy₂0]
  have hy₁_0 : y₁ ⟨0, hn⟩ = t₁ := by simp [y₁, hy₁0, e0Vec_apply_zero]
  have hy₂_0 : y₂ ⟨0, hn⟩ = t₂ := by simp [y₂, hy₂0, e0Vec_apply_zero]
  have hy_eq : y₁ = y₂ := by
    have h1 : y₁ ∈ C.eF.source := C.hS_src ⟨by rwa [hy₁_0], by rw [hP₁]; exact hq₁W.2⟩
    have h2 : y₂ ∈ C.eF.source := C.hS_src ⟨by rwa [hy₂_0], by rw [hP₂]; exact hq₂W.2⟩
    have hEqF : C.eF y₁ = C.eF y₂ := by
      rw [C.hF_eq, C.hF_eq, hP₁, hP₂, hy₁_0, hy₂_0, C.hL hq₁W.1, C.hL hq₂W.1,
        C.hν_eq _ hq₁W.1 hq₁, C.hν_eq _ hq₂W.1 hq₂]
      exact hEq
    exact C.eF.injOn h1 h2 hEqF
  refine ⟨?_, ?_⟩
  · have hΦ_eq : C.Φ q₁ = C.Φ q₂ := by
      have := congrArg (hyperplaneProjCLM hn) hy_eq; rwa [hP₁, hP₂] at this
    calc q₁ = C.Ψ (C.Φ q₁) := (C.hL hq₁W.1).symm
      _ = C.Ψ (C.Φ q₂) := by rw [hΦ_eq]
      _ = q₂ := C.hL hq₂W.1
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) hy_eq
    rwa [hy₁_0, hy₂_0] at this

/-- Global injectivity of `(q, t) ↦ q + t • c1InnerNormal hn Ω q` on `frontier Ω × (-μ₁, μ₁)`. -/
private lemma exists_global_normal_injective_radius {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2Domain hn Ω) :
    ∃ μ₁ > 0, ∀ q₁ ∈ frontier Ω, ∀ q₂ ∈ frontier Ω, ∀ t₁ t₂ : ℝ,
      |t₁| < μ₁ → |t₂| < μ₁ →
      q₁ + t₁ • c1InnerNormal hn Ω q₁ = q₂ + t₂ • c1InnerNormal hn Ω q₂ →
      q₁ = q₂ ∧ t₁ = t₂ := by
  by_contra h; push Not at h
  have hseq : ∀ k : ℕ, ∃ q₁ ∈ frontier Ω, ∃ q₂ ∈ frontier Ω, ∃ t₁ t₂ : ℝ,
      |t₁| < (k + 1 : ℝ)⁻¹ ∧ |t₂| < (k + 1 : ℝ)⁻¹ ∧
      q₁ + t₁ • c1InnerNormal hn Ω q₁ = q₂ + t₂ • c1InnerNormal hn Ω q₂ ∧
      ¬ (q₁ = q₂ ∧ t₁ = t₂) := fun k ↦ by
    obtain ⟨q₁, hq₁, q₂, hq₂, t₁, t₂, ht₁, ht₂, hEq, hne⟩ := h (k + 1 : ℝ)⁻¹ (by positivity)
    exact ⟨q₁, hq₁, q₂, hq₂, t₁, t₂, ht₁, ht₂, hEq, fun hp ↦ hne hp.1 hp.2⟩
  choose q₁ hq₁ q₂ hq₂ t₁ t₂ ht₁ ht₂ hEq hne using hseq
  obtain ⟨qLim, hqLim, φ, hφ_mono, hq₁_lim⟩ := hΩ.isCompact_frontier.tendsto_subseq hq₁
  have hinv_lim : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
  have ht₁_lim : Tendsto (t₁ ∘ φ) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using (ht₁ (φ k)).le) hinv_lim
  have ht₂_lim : Tendsto (t₂ ∘ φ) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using (ht₂ (φ k)).le) hinv_lim
  have hq₂_lim : Tendsto (q₂ ∘ φ) atTop (𝓝 qLim) := by
    have hdiff : Tendsto (fun k ↦ q₂ (φ k) - q₁ (φ k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using hinv_lim.add hinv_lim)
      have hsub : q₂ (φ k) - q₁ (φ k) =
          t₁ (φ k) • c1InnerNormal hn Ω (q₁ (φ k)) -
          t₂ (φ k) • c1InnerNormal hn Ω (q₂ (φ k)) := by
        have hk := hEq (φ k)
        calc q₂ (φ k) - q₁ (φ k)
            = (q₂ (φ k) + t₂ (φ k) • c1InnerNormal hn Ω (q₂ (φ k))) -
              t₂ (φ k) • c1InnerNormal hn Ω (q₂ (φ k)) - q₁ (φ k) := by abel
          _ = (q₁ (φ k) + t₁ (φ k) • c1InnerNormal hn Ω (q₁ (φ k))) -
              t₂ (φ k) • c1InnerNormal hn Ω (q₂ (φ k)) - q₁ (φ k) := by rw [← hk]
          _ = _ := by abel
      rw [hsub]
      calc ‖t₁ (φ k) • c1InnerNormal hn Ω (q₁ (φ k)) -
            t₂ (φ k) • c1InnerNormal hn Ω (q₂ (φ k))‖
          ≤ ‖t₁ (φ k) • c1InnerNormal hn Ω (q₁ (φ k))‖ +
            ‖t₂ (φ k) • c1InnerNormal hn Ω (q₂ (φ k))‖ := norm_sub_le _ _
        _ = |t₁ (φ k)| + |t₂ (φ k)| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              norm_c1InnerNormal hΩ.isC1Domain (hq₁ (φ k)),
              norm_c1InnerNormal hΩ.isC1Domain (hq₂ (φ k)), mul_one, mul_one]
        _ ≤ ((φ k : ℝ) + 1)⁻¹ + ((φ k : ℝ) + 1)⁻¹ := add_le_add (ht₁ (φ k)).le (ht₂ (φ k)).le
    have hsum := hq₁_lim.add hdiff
    rw [add_zero] at hsum
    exact hsum.congr fun k ↦ add_sub_cancel (q₁ (φ k)) (q₂ (φ k))
  obtain ⟨C⟩ := exists_local_tubular_chart hΩ hqLim
  have hW_mem : C.U ∩ C.Φ ⁻¹' ball (C.Φ qLim) C.r ∈ 𝓝 qLim :=
    C.isOpen_core.mem_nhds C.mem_core
  have hball0 : ball (0 : ℝ) C.r ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds (0 : ℝ) C.hr
  have hev1 : ∀ᶠ k in atTop, q₁ (φ k) ∈ C.U ∩ C.Φ ⁻¹' ball (C.Φ qLim) C.r :=
    hq₁_lim.eventually hW_mem
  have hev2 : ∀ᶠ k in atTop, q₂ (φ k) ∈ C.U ∩ C.Φ ⁻¹' ball (C.Φ qLim) C.r :=
    hq₂_lim.eventually hW_mem
  have hev3 : ∀ᶠ k in atTop, |t₁ (φ k)| < C.r :=
    (ht₁_lim.eventually hball0).mono fun k hk ↦ by simpa [Real.dist_eq] using hk
  have hev4 : ∀ᶠ k in atTop, |t₂ (φ k)| < C.r :=
    (ht₂_lim.eventually hball0).mono fun k hk ↦ by simpa [Real.dist_eq] using hk
  obtain ⟨k, hq₁W, hq₂W, ht₁r, ht₂r⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
  exact hne (φ k) (C.normal_inj (hq₁ (φ k)) (hq₂ (φ k)) hq₁W hq₂W ht₁r ht₂r (hEq (φ k)))

/-- Gradient identity in a tubular chart: if `d (eF w) = w ⟨0, hn⟩` near `y = eF.symm z`, then
`gradient d z = chartInnerNormal hn Φ (Ψ (hyperplaneProjCLM hn y))`. -/
private lemma gradient_eq_normal_of_tubular_chart {hn : 0 < n}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {eF : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hV : IsOpen V) (hΦUV : MapsTo Φ U V)
    (hΨVU : MapsTo Ψ V U) (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V)
    (hΦcd : ContDiffOn ℝ 2 Φ U) (hΨcd : ContDiffOn ℝ 2 Ψ V)
    (hν_cd : ContDiffOn ℝ 1 (chartInnerNormal hn Φ) U)
    (hν_norm : ∀ z ∈ U, ‖chartInnerNormal hn Φ z‖ = 1)
    (hF_eq : ∀ y, eF y = Ψ (hyperplaneProjCLM hn y) +
      (y ⟨0, hn⟩) • chartInnerNormal hn Φ (Ψ (hyperplaneProjCLM hn y)))
    {z : EuclideanSpace ℝ (Fin n)} (hz_tgt : z ∈ eF.target)
    (hPyV : hyperplaneProjCLM hn (eF.symm z) ∈ V)
    (hd_diff : DifferentiableAt ℝ d z) (hG_diff : DifferentiableAt ℝ eF.symm z)
    (hd_comp : (fun w ↦ d (eF w)) =ᶠ[𝓝 (eF.symm z)] fun w ↦ w ⟨0, hn⟩) :
    gradient d z = chartInnerNormal hn Φ (Ψ (hyperplaneProjCLM hn (eF.symm z))) := by
  let P₀ := hyperplaneProjCLM hn
  let y := eF.symm z
  let q' := Ψ (P₀ y)
  let ν := chartInnerNormal hn Φ
  have hq'U : q' ∈ U := hΨVU hPyV
  have hΦ1 : ContDiffOn ℝ 1 Φ U := hΦcd.of_le (by norm_num)
  have hΨ1 : ContDiffOn ℝ 1 Ψ V := hΨcd.of_le (by norm_num)
  have hV₀_open : IsOpen (P₀ ⁻¹' V) := hV.preimage P₀.continuous
  have hΨP_d : HasFDerivAt (fun w ↦ Ψ (P₀ w)) ((fderiv ℝ Ψ (P₀ y)).comp P₀) y :=
    (((hΨ1.contDiffAt (hV.mem_nhds hPyV)).differentiableAt one_ne_zero).hasFDerivAt).comp y
      P₀.hasFDerivAt
  have hνΨP_cd : ContDiffOn ℝ 1 (fun w ↦ ν (Ψ (P₀ w))) (P₀ ⁻¹' V) :=
    hν_cd.comp (hΨ1.comp P₀.contDiff.contDiffOn fun _ hw ↦ hw) fun _ hw ↦ hΨVU hw
  have hνΨP_d : HasFDerivAt (fun w ↦ ν (Ψ (P₀ w))) (fderiv ℝ (fun w ↦ ν (Ψ (P₀ w))) y) y :=
    ((hνΨP_cd.contDiffAt (hV₀_open.mem_nhds hPyV)).differentiableAt one_ne_zero).hasFDerivAt
  have hF_d : HasFDerivAt eF
      ((fderiv ℝ Ψ (P₀ y)).comp P₀ +
        ((y ⟨0, hn⟩) • fderiv ℝ (fun w ↦ ν (Ψ (P₀ w))) y + (coord0CLM hn).smulRight (ν q'))) y :=
    (hΨP_d.add ((coord0CLM hn).hasFDerivAt.smul hνΨP_d)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ hF_eq w)
  have hFG_id : (fderiv ℝ eF y).comp (fderiv ℝ eF.symm z) = ContinuousLinearMap.id ℝ _ := by
    have hev : id =ᶠ[𝓝 z] (eF ∘ eF.symm) :=
      Eventually.mono (eF.open_target.mem_nhds hz_tgt) fun w hw ↦ (eF.right_inv hw).symm
    exact ((hF_d.differentiableAt.hasFDerivAt.comp z hG_diff.hasFDerivAt).congr_of_eventuallyEq
      hev).unique (hasFDerivAt_id z)
  have hcomp_d : (fderiv ℝ d z).comp (fderiv ℝ eF y) = coord0CLM hn := by
    have hd_at : HasFDerivAt d (fderiv ℝ d z) (eF y) := by
      rw [eF.right_inv hz_tgt]; exact hd_diff.hasFDerivAt
    exact ((hd_at.comp y hF_d.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
      hd_comp.symm).unique (coord0CLM hn).hasFDerivAt
  have horth_norm : ∀ v, ⟪ν q', fderiv ℝ (fun w ↦ ν (Ψ (P₀ w))) y v⟫_ℝ = 0 := fun v ↦ by
    have hconst : (fun _ ↦ (1 : ℝ)) =ᶠ[𝓝 y] fun w ↦ ⟪ν (Ψ (P₀ w)), ν (Ψ (P₀ w))⟫_ℝ :=
      Eventually.mono (hV₀_open.mem_nhds hPyV) fun w hw ↦ by
        dsimp only; rw [real_inner_self_eq_norm_sq, hν_norm (Ψ (P₀ w)) (hΨVU hw), one_pow]
    have h0 := ((hνΨP_d.inner ℝ hνΨP_d).congr_of_eventuallyEq hconst).unique
      (hasFDerivAt_const (1 : ℝ) y)
    have hv0 := congrArg (fun T ↦ T v) h0
    simp only [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply] at hv0
    change ⟪ν q', fderiv ℝ (fun w ↦ ν (Ψ (P₀ w))) y v⟫_ℝ +
      ⟪fderiv ℝ (fun w ↦ ν (Ψ (P₀ w))) y v, ν q'⟫_ℝ = 0 at hv0
    rw [real_inner_comm (ν q') (fderiv ℝ (fun w ↦ ν (Ψ (P₀ w))) y v)] at hv0
    linarith
  have horth_tan : ∀ v, ⟪ν q', fderiv ℝ Ψ (P₀ y) (P₀ v)⟫_ℝ = 0 := fun v ↦ by
    have hcomp2 :=
      (chart_fderiv_inv_and_grad_ne_zero (hn := hn) hU hV hΦUV hL hR hΦ1 hΨ1 hq'U).2.1
    have hρ_d : HasFDerivAt (fun w ↦ Φ w ⟨0, hn⟩) ((coord0CLM hn).comp (fderiv ℝ Φ q')) q' :=
      (coord0CLM hn).hasFDerivAt.comp q'
        ((hΦ1.contDiffAt (hU.mem_nhds hq'U)).differentiableAt one_ne_zero).hasFDerivAt
    have hinner : ⟪∇ (fun w ↦ Φ w ⟨0, hn⟩) q', fderiv ℝ Ψ (P₀ y) (P₀ v)⟫_ℝ = 0 := by
      rw [gradient, InnerProductSpace.toDual_symm_apply, hρ_d.fderiv,
        ContinuousLinearMap.comp_apply]
      have hcancel : fderiv ℝ Φ q' (fderiv ℝ Ψ (P₀ y) (P₀ v)) = P₀ v := by
        rw [← hR hPyV]
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T (P₀ v)) hcomp2
      rw [hcancel]; exact hyperplaneProjCLM_apply_zero hn v
    change ⟪‖∇ (fun w ↦ Φ w ⟨0, hn⟩) q'‖⁻¹ • ∇ (fun w ↦ Φ w ⟨0, hn⟩) q',
      fderiv ℝ Ψ (P₀ y) (P₀ v)⟫_ℝ = 0
    rw [real_inner_smul_left, hinner, mul_zero]
  refine ext_inner_right ℝ fun w ↦ ?_
  let v := fderiv ℝ eF.symm z w
  have hv : fderiv ℝ eF y v = w := by
    simpa [v, ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T w) hFG_id
  rw [← hv]
  have hlhs : ⟪gradient d z, fderiv ℝ eF y v⟫_ℝ = v ⟨0, hn⟩ := by
    rw [inner_gradient_left]
    simpa [ContinuousLinearMap.comp_apply, coord0CLM] using congrArg (fun T ↦ T v) hcomp_d
  have hrhs : ⟪ν q', fderiv ℝ eF y v⟫_ℝ = v ⟨0, hn⟩ := by
    rw [hF_d.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, inner_add_right, real_inner_smul_right,
      horth_tan, horth_norm, real_inner_self_eq_norm_sq]
    have hnorm1 : ‖ν q'‖ = 1 := hν_norm q' hq'U
    change 0 + (y ⟨0, hn⟩ * 0 + v ⟨0, hn⟩ * ‖ν q'‖ ^ 2) = v ⟨0, hn⟩
    rw [hnorm1]; ring
  rw [hlhs, hrhs]

private lemma isOpen_coord0_box (hn : 0 < n) (c : EuclideanSpace ℝ (Fin n)) (μ r : ℝ) :
    IsOpen {y : EuclideanSpace ℝ (Fin n) |
      |y ⟨0, hn⟩| < μ ∧ hyperplaneProjCLM hn y ∈ ball c r} := by
  rw [Metric.isOpen_iff]
  rintro y ⟨hy1, hy2⟩
  rw [Metric.mem_ball] at hy2
  set m := min (μ - |y ⟨0, hn⟩|) (r - dist (hyperplaneProjCLM hn y) c)
  have _hm_pos : 0 < m := lt_min (sub_pos.mpr hy1) (sub_pos.mpr hy2)
  have hm1 : m ≤ μ - |y ⟨0, hn⟩| := min_le_left _ _
  have hm2 : m ≤ r - dist (hyperplaneProjCLM hn y) c := min_le_right _ _
  refine ⟨m / 4, by positivity, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hz0 : |z ⟨0, hn⟩ - y ⟨0, hn⟩| ≤ ‖z - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (z - y) ⟨0, hn⟩
  have hP : ‖hyperplaneProjCLM hn z - hyperplaneProjCLM hn y‖ ≤ 2 * ‖z - y‖ := by
    rw [← map_sub]
    calc ‖hyperplaneProjCLM hn (z - y)‖
        = ‖(z - y) - ((z - y) ⟨0, hn⟩) • e0Vec hn‖ := rfl
      _ ≤ ‖z - y‖ + ‖((z - y) ⟨0, hn⟩) • e0Vec hn‖ := norm_sub_le _ _
      _ = ‖z - y‖ + |z ⟨0, hn⟩ - y ⟨0, hn⟩| := by
          rw [norm_smul, Real.norm_eq_abs, norm_e0Vec, mul_one, PiLp.sub_apply]
      _ ≤ 2 * ‖z - y‖ := by linarith
  refine ⟨?_, ?_⟩
  · have htri : |z ⟨0, hn⟩| ≤ |y ⟨0, hn⟩| + |z ⟨0, hn⟩ - y ⟨0, hn⟩| := by
      simpa using abs_add_le (y ⟨0, hn⟩) (z ⟨0, hn⟩ - y ⟨0, hn⟩)
    linarith
  · rw [Metric.mem_ball]
    have htri := dist_triangle (hyperplaneProjCLM hn z) (hyperplaneProjCLM hn y) c
    rw [dist_eq_norm (hyperplaneProjCLM hn z) (hyperplaneProjCLM hn y)] at htri
    linarith

private def LocalTubularChart.tubePatch {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : LocalTubularChart (hn := hn) Ω x₀) (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (C.eF '' {y | |y ⟨0, hn⟩| < μ ∧ hyperplaneProjCLM hn y ∈ ball (C.Φ x₀) C.r}) ∩
    {z | |Metric.inwardSignedDist Ω z| < μ}

private lemma LocalTubularChart.tubePatch_spec {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2Domain hn Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : LocalTubularChart (hn := hn) Ω x₀) {μ₁ μ : ℝ}
    (hglob : ∀ q₁ ∈ frontier Ω, ∀ q₂ ∈ frontier Ω, ∀ t₁ t₂ : ℝ,
      |t₁| < μ₁ → |t₂| < μ₁ →
      q₁ + t₁ • c1InnerNormal hn Ω q₁ = q₂ + t₂ • c1InnerNormal hn Ω q₂ →
      q₁ = q₂ ∧ t₁ = t₂)
    (hμ_le1 : μ ≤ μ₁) (hμ_ler : μ ≤ C.r) :
    IsOpen (C.tubePatch μ) ∧ C.tubePatch μ ⊆ C.O₀ ∧ C.tubePatch μ ⊆ C.eF.target ∧
    (∀ z ∈ C.tubePatch μ, hyperplaneProjCLM hn (C.eF.symm z) ∈ ball (C.Φ x₀) C.r) ∧
    (∀ z ∈ C.tubePatch μ, Metric.inwardSignedDist Ω z = C.eF.symm z ⟨0, hn⟩) := by
  let P₀ := hyperplaneProjCLM hn
  let Sμ : Set (EuclideanSpace ℝ (Fin n)) := {y | |y ⟨0, hn⟩| < μ ∧ P₀ y ∈ ball (C.Φ x₀) C.r}
  have hSμ_open : IsOpen Sμ := isOpen_coord0_box hn (C.Φ x₀) μ C.r
  have hSμ_src : Sμ ⊆ C.eF.source := fun y hy ↦ C.hS_src ⟨lt_of_lt_of_le hy.1 hμ_ler, hy.2⟩
  have hT_open : IsOpen {z | |Metric.inwardSignedDist Ω z| < μ} :=
    isOpen_Iio.preimage (continuous_abs.comp (Metric.continuous_inwardSignedDist Ω))
  have hN_open : IsOpen (C.tubePatch μ) :=
    (C.eF.isOpen_image_of_subset_source hSμ_open hSμ_src).inter hT_open
  have hN_symm_Sμ : ∀ z ∈ C.tubePatch μ, C.eF.symm z ∈ Sμ := fun z hz ↦ by
    rcases hz.1 with ⟨y, hySμ, rfl⟩; rwa [C.eF.left_inv (hSμ_src hySμ)]
  have hN_sub_O₀ : C.tubePatch μ ⊆ C.O₀ := fun z hz ↦ by
    rcases hz.1 with ⟨y, hySμ, rfl⟩; exact C.hS_tgt y (lt_of_lt_of_le hySμ.1 hμ_ler) hySμ.2
  have hN_sub_tgt : C.tubePatch μ ⊆ C.eF.target := fun z hz ↦ by
    rcases hz.1 with ⟨y, hySμ, rfl⟩; exact C.eF.map_source (hSμ_src hySμ)
  refine ⟨hN_open, hN_sub_O₀, hN_sub_tgt, fun z hz ↦ (hN_symm_Sμ z hz).2, fun z hz ↦ ?_⟩
  set y := C.eF.symm z
  have hySμ : y ∈ Sμ := hN_symm_Sμ z hz
  have hPyV : P₀ y ∈ C.V := C.hballV hySμ.2
  have hq'U : C.Ψ (P₀ y) ∈ C.U := C.hΨVU hPyV
  have hq'fr : C.Ψ (P₀ y) ∈ frontier Ω :=
    (C.hfr _ hq'U).mpr (by rw [C.hR hPyV]; exact hyperplaneProjCLM_apply_zero hn y)
  obtain ⟨qz, hqz, _, hzq⟩ := exists_nearest_frontier_normal_rep hΩ.isC1Domain z
  have hEq : C.Ψ (P₀ y) + (y ⟨0, hn⟩) • c1InnerNormal hn Ω (C.Ψ (P₀ y)) =
      qz + Metric.inwardSignedDist Ω z • c1InnerNormal hn Ω qz := by
    calc C.Ψ (P₀ y) + (y ⟨0, hn⟩) • c1InnerNormal hn Ω (C.Ψ (P₀ y))
        = C.eF y := by rw [← C.hν_eq _ hq'U hq'fr, ← C.hF_eq y]
      _ = z := C.eF.right_inv (hN_sub_tgt hz)
      _ = qz + Metric.inwardSignedDist Ω z • c1InnerNormal hn Ω qz := hzq
  exact ((hglob _ hq'fr qz hqz (y ⟨0, hn⟩) (Metric.inwardSignedDist Ω z)
    (lt_of_lt_of_le hySμ.1 hμ_le1) (lt_of_lt_of_le hz.2 hμ_le1) hEq).2).symm

private lemma LocalTubularChart.c2_at_point {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2Domain hn Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : LocalTubularChart (hn := hn) Ω x₀) {μ₁ μ : ℝ}
    (hglob : ∀ q₁ ∈ frontier Ω, ∀ q₂ ∈ frontier Ω, ∀ t₁ t₂ : ℝ,
      |t₁| < μ₁ → |t₂| < μ₁ →
      q₁ + t₁ • c1InnerNormal hn Ω q₁ = q₂ + t₂ • c1InnerNormal hn Ω q₂ →
      q₁ = q₂ ∧ t₁ = t₂)
    (hμ_le1 : μ ≤ μ₁) (hμ_ler : μ ≤ C.r) {x q : EuclideanSpace ℝ (Fin n)}
    (hxT : |Metric.inwardSignedDist Ω x| < μ)
    (hqW : q ∈ C.U ∩ C.Φ ⁻¹' ball (C.Φ x₀) C.r) (hq : q ∈ frontier Ω)
    (hxq : x = q + Metric.inwardSignedDist Ω x • c1InnerNormal hn Ω q) :
    ContDiffAt ℝ 2 (Metric.inwardSignedDist Ω) x ∧
    ‖gradient (Metric.inwardSignedDist Ω) x‖ = 1 ∧
    (x ∈ frontier Ω → gradient (Metric.inwardSignedDist Ω) x = c1InnerNormal hn Ω x) := by
  obtain ⟨hN_open, hN_sub_O₀, hN_sub_tgt, hN_Pball, hd_eq_N⟩ :=
    C.tubePatch_spec hΩ hglob hμ_le1 hμ_ler
  let d := Metric.inwardSignedDist Ω
  let N := C.tubePatch μ
  let P₀ := hyperplaneProjCLM hn
  let yx := C.Φ q + d x • e0Vec hn
  have hΦq0 : C.Φ q ⟨0, hn⟩ = 0 := (C.hfr q hqW.1).mp hq
  have hPyx : P₀ yx = C.Φ q := by
    rw [hyperplaneProjCLM_add_smul_e0Vec, hyperplaneProjCLM_eq_self_of_zero hn hΦq0]
  have hyx0 : yx ⟨0, hn⟩ = d x := by simp [yx, hΦq0, e0Vec_apply_zero]
  have hyx_src : yx ∈ C.eF.source :=
    C.hS_src ⟨by rw [hyx0]; exact lt_of_lt_of_le hxT hμ_ler, by rw [hPyx]; exact hqW.2⟩
  have heFyx : C.eF yx = x := by
    rw [C.hF_eq, hPyx, hyx0, C.hL hqW.1, C.hν_eq q hqW.1 hq]; exact hxq.symm
  have hxN : x ∈ N :=
    ⟨⟨yx, ⟨by rw [hyx0]; exact hxT, by rw [hPyx]; exact hqW.2⟩, heFyx⟩, hxT⟩
  have hd_cd1 : ContDiffOn ℝ 1 d N :=
    ((coord0CLM hn).contDiff.comp_contDiffOn (C.hO₀_cd.mono hN_sub_O₀)).congr hd_eq_N
  have hgrad_eq : ∀ z ∈ N, gradient d z = chartInnerNormal hn C.Φ (C.Ψ (P₀ (C.eF.symm z))) :=
    fun z hz ↦ by
      have hcomp_ev : (fun w ↦ d (C.eF w)) =ᶠ[𝓝 (C.eF.symm z)] fun w ↦ w ⟨0, hn⟩ := by
        have hpre : C.eF.source ∩ C.eF ⁻¹' N ∈ 𝓝 (C.eF.symm z) :=
          (C.eF.continuousOn.isOpen_inter_preimage C.eF.open_source hN_open).mem_nhds
            ⟨C.eF.map_target (hN_sub_tgt hz), by simpa [C.eF.right_inv (hN_sub_tgt hz)] using hz⟩
        filter_upwards [hpre] with w hw
        dsimp only [d]; rw [hd_eq_N (C.eF w) hw.2, C.eF.left_inv hw.1]
      exact gradient_eq_normal_of_tubular_chart C.hU C.hV C.hΦUV C.hΨVU C.hL C.hR C.hΦcd C.hΨcd
        C.hν_cd C.hν_norm C.hF_eq (hN_sub_tgt hz) (C.hballV (hN_Pball z hz))
        ((hd_cd1.contDiffAt (hN_open.mem_nhds hz)).differentiableAt one_ne_zero)
        ((C.hO₀_cd.contDiffAt (C.hO₀.mem_nhds (hN_sub_O₀ hz))).differentiableAt one_ne_zero)
        hcomp_ev
  have hgrad_cd1 : ContDiffOn ℝ 1 (gradient d) N := by
    have h1 : ContDiffOn ℝ 1 (fun z ↦ P₀ (C.eF.symm z)) N :=
      P₀.contDiff.comp_contDiffOn (C.hO₀_cd.mono hN_sub_O₀)
    have h1_maps : MapsTo (fun z ↦ P₀ (C.eF.symm z)) N C.V :=
      fun z hz ↦ C.hballV (hN_Pball z hz)
    have h2 : ContDiffOn ℝ 1 (fun z ↦ C.Ψ (P₀ (C.eF.symm z))) N :=
      (C.hΨcd.of_le (by norm_num)).comp h1 h1_maps
    exact (C.hν_cd.comp h2 fun z hz ↦ C.hΨVU (h1_maps hz)).congr hgrad_eq
  have hfderiv_cd1 : ContDiffOn ℝ 1 (fderiv ℝ d) N :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).contDiff.comp_contDiffOn
      hgrad_cd1).congr fun z _ ↦ by simp [gradient]
  have hd_cd2 : ContDiffOn ℝ 2 d N := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hN_open]
    exact ⟨hd_cd1.differentiableOn one_ne_zero, fun h ↦ absurd h (by simp), hfderiv_cd1⟩
  refine ⟨hd_cd2.contDiffAt (hN_open.mem_nhds hxN), ?_, ?_⟩
  · rw [hgrad_eq x hxN]; exact C.hν_norm _ (C.hΨVU (C.hballV (hN_Pball x hxN)))
  · intro hxfr
    obtain ⟨q₀, hq₀⟩ := hΩ.frontier_nonempty
    have hΩcne : Ωᶜ.Nonempty := ⟨q₀, by simpa [hΩ.isOpen.interior_eq] using hq₀.2⟩
    have hdx0 : d x = 0 :=
      (Metric.inwardSignedDist_eq_zero_iff_mem_frontier hΩ.nonempty hΩcne).mpr hxfr
    have hxq_eq : x = q := by rw [hxq, show Metric.inwardSignedDist Ω x = 0 from hdx0, zero_smul,
      add_zero]
    have hGx : C.eF.symm x = yx := by rw [← heFyx, C.eF.left_inv hyx_src]
    rw [hgrad_eq x hxN, hGx, hPyx, C.hL hqW.1, C.hν_eq q hqW.1 hq, hxq_eq]

end TubularCharts

/-! ### Section 3: Tubular `C²` regularity and interior collar corollary -/

section DistanceRegularity

variable {n : ℕ}

/-- **Tubular `C²` regularity of the signed distance function**: for every bounded `C²` domain
`Ω ⊆ ℝⁿ` (`n ≥ 1`), there exists `μ > 0` such that on the open tubular neighborhood
`{x | |Metric.inwardSignedDist Ω x| < μ}`:
1. `Metric.inwardSignedDist Ω` is twice continuously differentiable (`ContDiffOn ℝ 2`);
2. `‖gradient (Metric.inwardSignedDist Ω) x‖ = 1` at every point in the tube;
3. `gradient (Metric.inwardSignedDist Ω) x = c1InnerNormal hn Ω x` at every `x ∈ frontier Ω`;
4. `‖iteratedFDeriv ℝ 2 (Metric.inwardSignedDist Ω) x‖` is uniformly bounded on
   `{x | |Metric.inwardSignedDist Ω x| < μ / 2}`. -/
theorem exists_tubular_c2_inwardSignedDist_of_isC2Domain
    {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2Domain hn Ω) :
    ∃ μ > 0,
      ContDiffOn ℝ 2 (Metric.inwardSignedDist Ω)
        {x : EuclideanSpace ℝ (Fin n) | |Metric.inwardSignedDist Ω x| < μ} ∧
      (∀ x, |Metric.inwardSignedDist Ω x| < μ →
        ‖gradient (Metric.inwardSignedDist Ω) x‖ = 1) ∧
      (∀ x ∈ frontier Ω, gradient (Metric.inwardSignedDist Ω) x = c1InnerNormal hn Ω x) ∧
      ∃ M : ℝ, ∀ x, |Metric.inwardSignedDist Ω x| < μ / 2 →
        ‖iteratedFDeriv ℝ 2 (Metric.inwardSignedDist Ω) x‖ ≤ M := by
  obtain ⟨μ₁, hμ₁_pos, hglob⟩ := exists_global_normal_injective_radius hΩ
  let C : ∀ x₀ : frontier Ω, LocalTubularChart (hn := hn) Ω x₀ :=
    fun x₀ ↦ Classical.choice (exists_local_tubular_chart hΩ x₀.2)
  let W : frontier Ω → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ (C i).U ∩ (C i).Φ ⁻¹' ball ((C i).Φ i) (C i).r
  have hW_cov : frontier Ω ⊆ ⋃ i : frontier Ω, W i := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, (C ⟨x, hx⟩).mem_core⟩
  obtain ⟨I, hI_cov⟩ := hΩ.isCompact_frontier.elim_finite_subcover W
    (fun i ↦ (C i).isOpen_core) hW_cov
  have hI_ne : I.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hΩ.frontier_nonempty
    obtain ⟨i, hiI, _⟩ := mem_iUnion₂.mp (hI_cov hq₀)
    exact ⟨i, hiI⟩
  let μ : ℝ := min μ₁ (I.inf' hI_ne fun i ↦ (C i).r)
  have hμ_pos : 0 < μ := lt_min hμ₁_pos ((Finset.lt_inf'_iff hI_ne).mpr fun i _ ↦ (C i).hr)
  let d := Metric.inwardSignedDist Ω
  let T : Set (EuclideanSpace ℝ (Fin n)) := {x | |d x| < μ}
  have hT_open : IsOpen T :=
    isOpen_Iio.preimage (continuous_abs.comp (Metric.continuous_inwardSignedDist Ω))
  have hlocal : ∀ x ∈ T, ContDiffAt ℝ 2 d x ∧ ‖gradient d x‖ = 1 ∧
      (x ∈ frontier Ω → gradient d x = c1InnerNormal hn Ω x) := fun x hxT ↦ by
    obtain ⟨q, hq, _, hxq⟩ := exists_nearest_frontier_normal_rep hΩ.isC1Domain x
    obtain ⟨i, hiI, hqW⟩ := mem_iUnion₂.mp (hI_cov hq)
    exact (C i).c2_at_point hΩ hglob (min_le_left _ _)
      ((min_le_right _ _).trans (Finset.inf'_le (fun j ↦ (C j).r) hiI)) hxT hqW hq hxq
  have hd_cd2_T : ContDiffOn ℝ 2 d T := hT_open.contDiffOn_iff.mpr fun x hx ↦ (hlocal x hx).1
  refine ⟨μ, hμ_pos, hd_cd2_T, fun x hx ↦ (hlocal x hx).2.1, fun x hxfr ↦ ?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hΩ.frontier_nonempty
    have hΩcne : Ωᶜ.Nonempty := ⟨q₀, by simpa [hΩ.isOpen.interior_eq] using hq₀.2⟩
    have hdx0 : d x = 0 :=
      (Metric.inwardSignedDist_eq_zero_iff_mem_frontier hΩ.nonempty hΩcne).mpr hxfr
    exact (hlocal x (by change |d x| < μ; rw [hdx0, abs_zero]; exact hμ_pos)).2.2 hxfr
  · let K : Set (EuclideanSpace ℝ (Fin n)) := {x | |d x| ≤ μ / 2}
    have hK_sub_T : K ⊆ T := fun x hx ↦ lt_of_le_of_lt hx (half_lt_self hμ_pos)
    have hK_closed : IsClosed K := isClosed_Iic.preimage (Metric.continuous_inwardSignedDist Ω).abs
    have hK_bdd : Bornology.IsBounded K := by
      obtain ⟨R, hR⟩ := hΩ.isCompact_frontier.isBounded.subset_closedBall
        (0 : EuclideanSpace ℝ (Fin n))
      refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := μ / 2 + R)).subset
        fun x hx ↦ ?_
      obtain ⟨q, hq, hdist, _⟩ := exists_nearest_frontier_normal_rep hΩ.isC1Domain x
      rw [mem_closedBall]
      calc dist x 0 ≤ dist x q + dist q 0 := dist_triangle x q 0
        _ ≤ μ / 2 + R := add_le_add (by rwa [hdist]) (mem_closedBall.mp (hR hq))
    have hcont2 : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ 2 d x‖) T :=
      ((hd_cd2_T.continuousOn_iteratedFDerivWithin (m := 2) le_rfl hT_open.uniqueDiffOn).congr
        fun x hx ↦ (iteratedFDerivWithin_of_isOpen 2 hT_open hx).symm).norm
    obtain ⟨M, hM⟩ :=
      (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd).exists_bound_of_continuousOn
        (hcont2.mono hK_sub_T)
    exact ⟨M, fun x hx ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM x (le_of_lt hx)⟩

/-- **Interior collar `C²` regularity of the boundary distance function**: on every bounded `C²`
domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), there exist `μ > 0` and `M : ℝ` such that `x ↦ Metric.infDist x Ωᶜ` is
`C²`, has unit gradient, and has second Fréchet derivative norm bounded by `M` throughout the
interior collar `{x ∈ Ω | Metric.infDist x Ωᶜ < μ}`. -/
theorem exists_collar_c2_infDist_compl_of_isC2Domain
    {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2Domain hn Ω) :
    ∃ μ > 0, ∃ M : ℝ,
      ContDiffOn ℝ 2 (fun x ↦ Metric.infDist x Ωᶜ) {x ∈ Ω | Metric.infDist x Ωᶜ < μ} ∧
      (∀ x ∈ Ω, Metric.infDist x Ωᶜ < μ →
        ‖gradient (fun z ↦ Metric.infDist z Ωᶜ) x‖ = 1) ∧
      (∀ x ∈ Ω, Metric.infDist x Ωᶜ < μ →
        ‖iteratedFDeriv ℝ 2 (fun z ↦ Metric.infDist z Ωᶜ) x‖ ≤ M) := by
  obtain ⟨μ₀, hμ₀_pos, hcd2, hgrad1, _, M, hM⟩ :=
    exists_tubular_c2_inwardSignedDist_of_isC2Domain hΩ
  let μ := μ₀ / 2
  have heq_on : ∀ x ∈ Ω, Metric.inwardSignedDist Ω x = Metric.infDist x Ωᶜ := fun x hx ↦ by
    rw [Metric.inwardSignedDist_apply, Metric.infDist_zero_of_mem hx, sub_zero]
  have hev_eq : ∀ x ∈ Ω,
      (fun z ↦ Metric.infDist z Ωᶜ) =ᶠ[𝓝 x] Metric.inwardSignedDist Ω := fun x hx ↦
    Eventually.mono (hΩ.isOpen.mem_nhds hx) fun z hz ↦ (heq_on z hz).symm
  let C : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω | Metric.infDist x Ωᶜ < μ}
  have hC_sub_half : ∀ x ∈ C, |Metric.inwardSignedDist Ω x| < μ₀ / 2 := fun x hx ↦ by
    rw [heq_on x hx.1, abs_of_nonneg Metric.infDist_nonneg]; exact hx.2
  have hC_sub_tube : C ⊆ {x | |Metric.inwardSignedDist Ω x| < μ₀} := fun x hx ↦
    lt_trans (hC_sub_half x hx) (half_lt_self hμ₀_pos)
  refine ⟨μ, half_pos hμ₀_pos, M,
    (hcd2.mono hC_sub_tube).congr fun x hx ↦ (heq_on x hx.1).symm, ?_, ?_⟩
  · intro x hxΩ hxlt
    have hfeq : fderiv ℝ (fun z ↦ Metric.infDist z Ωᶜ) x =
        fderiv ℝ (Metric.inwardSignedDist Ω) x := (hev_eq x hxΩ).fderiv_eq
    rw [show gradient (fun z ↦ Metric.infDist z Ωᶜ) x = gradient (Metric.inwardSignedDist Ω) x
      by simp [gradient, hfeq]]
    exact hgrad1 x (hC_sub_tube ⟨hxΩ, hxlt⟩)
  · intro x hxΩ hxlt
    have h2eq : iteratedFDeriv ℝ 2 (fun z ↦ Metric.infDist z Ωᶜ) x =
        iteratedFDeriv ℝ 2 (Metric.inwardSignedDist Ω) x := by
      rw [← iteratedFDerivWithin_of_isOpen 2 hΩ.isOpen hxΩ,
        ← iteratedFDerivWithin_of_isOpen 2 hΩ.isOpen hxΩ]
      exact iteratedFDerivWithin_congr (f₁ := fun z ↦ Metric.infDist z Ωᶜ)
        (f := Metric.inwardSignedDist Ω) (fun z hz ↦ (heq_on z hz).symm) hxΩ 2
    rw [h2eq]
    exact hM x (hC_sub_half x ⟨hxΩ, hxlt⟩)

end DistanceRegularity

/-! ### Section 4: Positive witnesses on Euclidean unit balls -/

section UnitBallWitness

variable {n : ℕ}

/-- Explicit formula for the inward signed distance to the open Euclidean unit ball `ball 0 1` in
`ℝⁿ` (`n ≥ 1`): `Metric.inwardSignedDist (Metric.ball 0 1) x = 1 - ‖x‖`. -/
theorem inwardSignedDist_unitBall_eq (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    Metric.inwardSignedDist (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) x = 1 - ‖x‖ := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  have hBne : B.Nonempty := ⟨0, mem_ball_self one_pos⟩
  have he0Bc : e0Vec hn ∈ Bᶜ := by simp [B, mem_ball, dist_zero_right, norm_e0Vec]
  have hBcne : Bᶜ.Nonempty := ⟨e0Vec hn, he0Bc⟩
  rw [Metric.inwardSignedDist_apply]
  by_cases hx : ‖x‖ < 1
  · have hxB : x ∈ B := by simpa [B, mem_ball, dist_zero_right] using hx
    rw [infDist_zero_of_mem hxB, sub_zero]
    refine le_antisymm ?_ ?_
    · by_cases hx0 : x = 0
      · subst hx0
        simpa [dist_zero_left, norm_e0Vec] using
          infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin n))) he0Bc
      · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let y := ‖x‖⁻¹ • x
        have hy_norm : ‖y‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
        refine (infDist_le_dist_of_mem (by simp [B, mem_ball, dist_zero_right, hy_norm] :
          y ∈ Bᶜ)).trans_eq ?_
        rw [dist_eq_norm, show x - y = (1 - ‖x‖⁻¹) • x by simp [y, sub_smul], norm_smul,
          Real.norm_eq_abs, abs_of_nonpos (by linarith [(one_le_inv₀ hpos).mpr hx.le])]
        field_simp [hpos.ne']; ring
    · refine (le_infDist hBcne).mpr fun y hy ↦ ?_
      have hy1 : 1 ≤ ‖y‖ := by simpa [B, mem_ball, dist_zero_right, not_lt] using hy
      have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
      rw [dist_eq_norm, norm_sub_rev]; linarith
  · push Not at hx
    have hxBc : x ∈ Bᶜ := by simpa [B, mem_ball, dist_zero_right, not_lt] using hx
    rw [infDist_zero_of_mem hxBc, zero_sub]
    suffices h : infDist x B = ‖x‖ - 1 by linarith
    refine le_antisymm ?_ ?_
    · rw [← infDist_closure, closure_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero]
      have hpos : 0 < ‖x‖ := lt_of_lt_of_le one_pos hx
      let y := ‖x‖⁻¹ • x
      have hy_norm : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      refine (infDist_le_dist_of_mem (by simp [mem_closedBall, dist_zero_right, hy_norm] :
        y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).trans_eq ?_
      rw [dist_eq_norm, show x - y = (1 - ‖x‖⁻¹) • x by simp [y, sub_smul], norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [inv_le_one_of_one_le₀ hx])]
      field_simp [hpos.ne']
    · refine (le_infDist hBne).mpr fun y hy ↦ ?_
      have hy1 : ‖y‖ < 1 := by simpa [B, mem_ball, dist_zero_right] using hy
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
      rw [dist_eq_norm]; linarith

/-- Positive tubular `C²` witness on the open Euclidean unit ball `ball 0 1` in `ℝⁿ` (`n ≥ 1`):
`Metric.inwardSignedDist (Metric.ball 0 1)` is `C²` on the maximal tubular neighborhood
`{x | |Metric.inwardSignedDist (Metric.ball 0 1) x| < 1}` (equivalently `0 < ‖x‖ < 2`). -/
theorem contDiffOn_two_inwardSignedDist_unitBall (hn : 0 < n) :
    ContDiffOn ℝ 2 (Metric.inwardSignedDist (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
      {x : EuclideanSpace ℝ (Fin n) |
        |Metric.inwardSignedDist (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) x| < 1} := by
  have hfun : Metric.inwardSignedDist (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      fun x ↦ 1 - ‖x‖ := funext (inwardSignedDist_unitBall_eq hn)
  rw [hfun]
  exact contDiffOn_const.sub (contDiffOn_id.norm ℝ fun x hx hx0 ↦ by
    have hx' : x = 0 := hx0
    simp [hx'] at hx)

end UnitBallWitness

end PaperLib.PDE
