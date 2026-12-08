/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth Bounded Domains, `C^{2,α}` Charts, and Smooth Outward Normal Extensions

Bridges smooth bounded Euclidean domains (`TauCeti.PDE.IsSmoothBoundedDomain` and
`TauCeti.PDE.IsSmoothConnectedDomain`) in `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`) to `C^{2,α}`
boundary-flattening domains (`TauCeti.PDE.IsC2AlphaDomain`) for every `α ≤ 1`, and identifies the
canonical outward unit normal field `TauCeti.PDE.c1OutwardNormal` with `-gradient ψ` for any global
smooth defining function `ψ`.

## Main declarations

* `TauCeti.PDE.IsSmoothBoundedDomain.toIsC2AlphaDomain`: every nonempty smooth bounded domain in
  `ℝⁿ` (`n ≥ 2`) is a bounded `C^{2,α}` domain for all `α ≤ 1`.
* `TauCeti.PDE.IsSmoothConnectedDomain.toIsC2AlphaDomain`,
  `TauCeti.PDE.IsSmoothConnectedDomain.isC1Domain`: connected smooth bounded domains are `C^{2,α}`
  and `C¹` domains.
* `TauCeti.PDE.c1OutwardNormal_eq_neg_gradient_of_definingFunction`: on a smooth bounded nonempty
  domain `Ω ⊆ ℝⁿ`, the canonical outward unit normal agrees with `-gradient ψ` along `frontier Ω`
  for any smooth global defining function `ψ` whose gradient gives the inward unit normal.
* `PaperLib.Analysis.FreeBoundary.exists_smoothOutwardNormalExtension`: existence of a global
  smooth defining function `ψ` and smooth ambient vector field `ν_ext = -gradient ψ` extending
  `c1OutwardNormal` from `frontier Ω` to `ℝⁿ`.
* `TauCeti.PDE.isSmoothConnectedDomain_unitBall`,
  `TauCeti.PDE.isC2AlphaDomain_unitBall_of_smooth`: positive witnesses on the open unit Euclidean
  ball.
* `TauCeti.PDE.not_isSmoothBoundedDomain_univ`: negative witness showing `Set.univ` is not a
  smooth bounded domain.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Private Helpers -/

section Helpers

private lemma affineIsometryEquiv_eq_add {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (y : P) :
    e y = e.linearIsometryEquiv y + e 0 := by
  have h := e.map_vadd (0 : P) y
  rw [vadd_eq_add, add_zero, vadd_eq_add] at h
  exact h

private lemma affineIsometryEquiv_contDiff {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) : ContDiff ℝ ∞ e := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add
    contDiff_const

private lemma exists_lipschitzOnWith_ball_of_contDiffOn_one
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {s : Set E} {x : E} {r : ℝ}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (hsub : closedBall x r ⊆ s) :
    ∃ K : ℝ≥0, LipschitzOnWith K g (ball x r) := by
  have hcont : ContinuousOn (fun y ↦ ‖fderiv ℝ g y‖) (closedBall x r) :=
    ((hg.fderiv_of_isOpen hs (m := 0) (by norm_num)).continuousOn.mono hsub).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hcont
  refine ⟨M.toNNReal, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun y hy ↦ (hg.contDiffAt (hs.mem_nhds (hsub (ball_subset_closedBall hy)))).differentiableAt
      one_ne_zero)
    (fun y hy ↦ ?_) (convex_ball x r)⟩
  have hle : ‖fderiv ℝ g y‖ ≤ M := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hM y (ball_subset_closedBall hy)
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact hle.trans (Real.le_coe_toNNReal M)

private lemma exists_holderOnWith_iteratedFDeriv_two_ball_of_contDiff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) (r : ℝ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 f) (ball x r) := by
  have hf2 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 f) univ :=
    (hf.iteratedFDeriv_right (m := 1) (by simp)).contDiffOn
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_ball_of_contDiffOn_one isOpen_univ hf2 (subset_univ _)
  refine ⟨L * ((2 * r).toNNReal) ^ ((1 : ℝ≥0) - α : ℝ), ?_⟩
  refine hL.holderOnWith.of_le (D := (2 * r).toNNReal) (fun y hy z hz ↦ ?_) hα
  rw [edist_dist]
  have hdist : dist y z ≤ 2 * r := by
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = dist y x + dist z x := by rw [dist_comm x z]
      _ ≤ r + r := add_le_add (mem_ball.mp hy).le (mem_ball.mp hz).le
      _ = 2 * r := by ring
  calc ENNReal.ofReal (dist y z)
      ≤ ENNReal.ofReal ((2 * r).toNNReal : ℝ) :=
        ENNReal.ofReal_le_ofReal (hdist.trans (Real.le_coe_toNNReal _))
    _ = ((2 * r).toNNReal : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

private lemma holderOnWith_mono_const {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K₁ K₂ α : ℝ≥0} {f : X → Y} {s : Set X} (hK : K₁ ≤ K₂) (hf : HolderOnWith K₁ α f s) :
    HolderOnWith K₂ α f s := fun x hx y hy ↦
  (hf x hx y hy).trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr hK) zero_le)

private lemma eq_or_eq_neg_of_unit_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (horth : ∀ τ : E, ⟪τ, v⟫_ℝ = 0 → ⟪u, τ⟫_ℝ = 0) :
    u = v ∨ u = -v := by
  have hτu : ⟪u - ⟪u, v⟫_ℝ • v, v⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    ring
  have h0 : ⟪u, u - ⟪u, v⟫_ℝ • v⟫_ℝ = 0 := horth _ hτu
  have hnorm_sq : ‖u - ⟪u, v⟫_ℝ • v‖ ^ 2 = 0 := by
    have hv1 : ⟪v, u - ⟪u, v⟫_ℝ • v⟫_ℝ = 0 := by rw [real_inner_comm, hτu]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, real_inner_smul_left, h0, hv1, mul_zero,
      sub_zero]
  have hu_eq : u = ⟪u, v⟫_ℝ • v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  have hc_abs : |⟪u, v⟫_ℝ| = 1 := by
    have hnu := congrArg norm hu_eq
    rw [hu, norm_smul, Real.norm_eq_abs, hv, mul_one] at hnu
    exact hnu.symm
  rcases abs_eq zero_le_one |>.mp hc_abs with hc1 | hcm1
  · left; rwa [hc1, one_smul] at hu_eq
  · right; rwa [hcm1, neg_one_smul] at hu_eq

end Helpers

/-! ### `C^{2,α}` Charts and Smooth Outward Normal Identification -/

section SmoothToC2Alpha

/-- Every nonempty smooth bounded open domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) is a bounded `C^{2,α}` domain
for every Hölder exponent `α ≤ 1`. -/
theorem IsSmoothBoundedDomain.toIsC2AlphaDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) (hne : Ω.Nonempty)
    {α : ℝ≥0} (hα : α ≤ 1) :
    IsC2AlphaDomain (by omega : 0 < n) Ω α := by
  refine (isC2AlphaDomain_iff (by omega : 0 < n) Ω α).mpr
    ⟨hΩ.isOpen, hΩ.isBounded, hne, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨W, φ, hW, hx₀W, hφ, hφ0, hgrad, hchart⟩ :=
    (isSmoothBoundedDomain_iff.mp hΩ).2.2 x₀ hx₀
  obtain ⟨e, g, a, b, hex₀, -, ha, hb, hg_cd, -, -, -, hcyl_W, -, hmem_Ω, -, -⟩ :=
    exists_smoothGraphChart_of_definingFunction hn hΩ.isOpen hW hx₀W hφ hφ0 hgrad hchart
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  let split := euclidSplitEquiv hn
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    split.symm (WithLp.toLp 2 ((WithLp.ofLp (e x)).1 - g (WithLp.ofLp (e x)).2,
      (WithLp.ofLp (e x)).2))
  let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    e.symm (WithLp.toLp 2 ((WithLp.ofLp (split y)).1 + g (WithLp.ofLp (split y)).2,
      (WithLp.ofLp (split y)).2))
  have hΦ_cd : ContDiff ℝ ∞ Φ := by
    have he_cd : ContDiff ℝ ∞ e := affineIsometryEquiv_contDiff e
    have hf_cd : ContDiff ℝ ∞ (fun x ↦ (WithLp.ofLp (e x)).1) :=
      (WithLp.fstL 2 ℝ ℝ E').contDiff.comp he_cd
    have hs_cd : ContDiff ℝ ∞ (fun x ↦ (WithLp.ofLp (e x)).2) :=
      (WithLp.sndL 2 ℝ ℝ E').contDiff.comp he_cd
    have hpair : ContDiff ℝ ∞ (fun x ↦ WithLp.toLp 2
        ((WithLp.ofLp (e x)).1 - g (WithLp.ofLp (e x)).2, (WithLp.ofLp (e x)).2)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E').symm.contDiff.comp
        ((hf_cd.sub (hg_cd.comp hs_cd)).prodMk hs_cd)
    exact split.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hpair
  have hΨ_cd : ContDiff ℝ ∞ Ψ := by
    have hsp_cd : ContDiff ℝ ∞ split :=
      split.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    have hf_cd : ContDiff ℝ ∞ (fun y ↦ (WithLp.ofLp (split y)).1) :=
      (WithLp.fstL 2 ℝ ℝ E').contDiff.comp hsp_cd
    have hs_cd : ContDiff ℝ ∞ (fun y ↦ (WithLp.ofLp (split y)).2) :=
      (WithLp.sndL 2 ℝ ℝ E').contDiff.comp hsp_cd
    have hpair : ContDiff ℝ ∞ (fun y ↦ WithLp.toLp 2
        ((WithLp.ofLp (split y)).1 + g (WithLp.ofLp (split y)).2, (WithLp.ofLp (split y)).2)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E').symm.contDiff.comp
        ((hf_cd.add (hg_cd.comp hs_cd)).prodMk hs_cd)
    exact (affineIsometryEquiv_contDiff e.symm).comp hpair
  have hLeft_all : ∀ x, Ψ (Φ x) = x := fun x ↦ by
    dsimp only [Ψ, Φ]
    rw [split.apply_symm_apply]
    have hin : WithLp.toLp 2 ((WithLp.ofLp (e x)).1 - g (WithLp.ofLp (e x)).2 +
        g (WithLp.ofLp (e x)).2, (WithLp.ofLp (e x)).2) = e x :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp) rfl)
    rw [show WithLp.toLp 2 ((WithLp.ofLp (WithLp.toLp 2
      ((WithLp.ofLp (e x)).1 - g (WithLp.ofLp (e x)).2, (WithLp.ofLp (e x)).2))).1 +
      g (WithLp.ofLp (WithLp.toLp 2
        ((WithLp.ofLp (e x)).1 - g (WithLp.ofLp (e x)).2, (WithLp.ofLp (e x)).2))).2,
      (WithLp.ofLp (WithLp.toLp 2
        ((WithLp.ofLp (e x)).1 - g (WithLp.ofLp (e x)).2, (WithLp.ofLp (e x)).2))).2) = e x from
      hin]
    exact e.symm_apply_apply x
  have hRight_all : ∀ y, Φ (Ψ y) = y := fun y ↦ by
    dsimp only [Φ, Ψ]
    rw [e.apply_symm_apply]
    have hin : WithLp.toLp 2 ((WithLp.ofLp (split y)).1 + g (WithLp.ofLp (split y)).2 -
        g (WithLp.ofLp (split y)).2, (WithLp.ofLp (split y)).2) = split y :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp) rfl)
    rw [show WithLp.toLp 2 ((WithLp.ofLp (WithLp.toLp 2
      ((WithLp.ofLp (split y)).1 + g (WithLp.ofLp (split y)).2, (WithLp.ofLp (split y)).2))).1 -
      g (WithLp.ofLp (WithLp.toLp 2
        ((WithLp.ofLp (split y)).1 + g (WithLp.ofLp (split y)).2, (WithLp.ofLp (split y)).2))).2,
      (WithLp.ofLp (WithLp.toLp 2
        ((WithLp.ofLp (split y)).1 + g (WithLp.ofLp (split y)).2,
          (WithLp.ofLp (split y)).2))).2) = split y from hin]
    exact split.symm_apply_apply y
  have hdom_open : IsOpen (e.symm '' normalCylinder a b) :=
    e.symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder a b)
  have hx₀_dom : x₀ ∈ e.symm '' normalCylinder a b :=
    ⟨0, zero_mem_normalCylinder ha hb, by rw [← hex₀, e.symm_apply_apply]⟩
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hdom_open x₀ hx₀_dom
  let U : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ r
  let V : Set (EuclideanSpace ℝ (Fin n)) := Ψ ⁻¹' U
  have hV_open : IsOpen V := isOpen_ball.preimage hΨ_cd.continuous
  have hΦ_maps : MapsTo Φ U V := fun x hx ↦ by
    change Ψ (Φ x) ∈ U
    rwa [hLeft_all x]
  have hΨ_maps : MapsTo Ψ V U := fun y hy ↦ hy
  have hV_bdd : ∃ R > 0, V ⊆ ball (Φ x₀) R := by
    have hV_eq : V = Φ '' U := Subset.antisymm
      (fun y hy ↦ ⟨Ψ y, hy, hRight_all y⟩)
      (fun y ⟨x, hx, hxy⟩ ↦ hxy ▸ hΦ_maps hx)
    have hcmp : IsCompact (Φ '' closedBall x₀ r) :=
      (isCompact_closedBall x₀ r).image hΦ_cd.continuous
    obtain ⟨R₀, hR₀⟩ := hcmp.isBounded.subset_ball (Φ x₀)
    refine ⟨max R₀ 1, by positivity, fun y hy ↦ ?_⟩
    rw [hV_eq] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ball_subset_ball (le_max_left _ _) (hR₀ ⟨x, ball_subset_closedBall hx, rfl⟩)
  obtain ⟨R, -, hV_ball⟩ := hV_bdd
  obtain ⟨K₁, hΦ_hol⟩ := exists_holderOnWith_iteratedFDeriv_two_ball_of_contDiff hΦ_cd x₀ r hα
  obtain ⟨K₂, hΨ_hol⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_ball_of_contDiff hΨ_cd (Φ x₀) R hα
  let K : ℝ≥0 := max K₁ K₂
  refine ⟨U, V, Φ, Ψ, K, isOpen_ball, hV_open, mem_ball_self hr, hΦ_maps, hΨ_maps,
    fun x _ ↦ hLeft_all x, fun y _ ↦ hRight_all y,
    (hΦ_cd.of_le (by norm_num)).contDiffOn, (hΨ_cd.of_le (by norm_num)).contDiffOn,
    holderOnWith_mono_const (le_max_left _ _) hΦ_hol,
    (holderOnWith_mono_const (le_max_right _ _) hΨ_hol).mono hV_ball,
    fun x hxU ↦ ?_⟩
  obtain ⟨z, hz_cyl, rfl⟩ := hr_sub hxU
  have hcyl_mem : e (e.symm z) ∈ normalCylinder a b := by rwa [e.apply_symm_apply]
  have h0_eq : Φ (e.symm z) ⟨0, by omega⟩ = (WithLp.ofLp z).1 - g (WithLp.ofLp z).2 := by
    have hf : (Φ (e.symm z)) ⟨0, by omega⟩ = (split (Φ (e.symm z))).fst :=
      (euclidSplitEquiv_fst hn (Φ (e.symm z))).symm
    rw [hf]
    dsimp only [Φ, split]
    rw [e.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [h0_eq, sub_pos]
  exact hmem_Ω z hz_cyl

/-- Every smooth connected bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) is a bounded `C^{2,α}` domain for
every `α ≤ 1`. -/
theorem IsSmoothConnectedDomain.toIsC2AlphaDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConnectedDomain Ω)
    {α : ℝ≥0} (hα : α ≤ 1) :
    IsC2AlphaDomain (by omega : 0 < n) Ω α :=
  hΩ.isSmoothBoundedDomain.toIsC2AlphaDomain hn hΩ.nonempty hα

/-- Every smooth connected bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) is a bounded `C¹` domain. -/
theorem IsSmoothConnectedDomain.isC1Domain {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConnectedDomain Ω) :
    IsC1Domain (by omega : 0 < n) Ω :=
  (hΩ.toIsC2AlphaDomain hn le_rfl).isC11Domain.isC1Domain

/-- Identification of the canonical `C¹` outward unit normal with the negative gradient of any
global smooth defining function whose gradient along `frontier Ω` is the inward unit normal. -/
theorem c1OutwardNormal_eq_neg_gradient_of_definingFunction {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1Domain (by omega : 0 < n) Ω)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_fr : ∀ x ∈ frontier Ω, ψ x = 0)
    (hψ_in : ∀ x ∈ frontier Ω, HasInwardUnitNormalAt Ω (gradient ψ x) x)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    c1OutwardNormal (by omega : 0 < n) Ω x = -gradient ψ x := by
  obtain ⟨-, hgrad_norm, ⟨ε₁, hε₁, hray⟩, -⟩ := hasInwardUnitNormalAt_iff.mp (hψ_in x hx)
  have hν_norm : ‖c1OutwardNormal (by omega : 0 < n) Ω x‖ = 1 := norm_c1OutwardNormal hΩ hx
  have hψ_diff : DifferentiableAt ℝ ψ x := hψ_cd.differentiable (by simp) x
  have horth : ∀ τ : EuclideanSpace ℝ (Fin n),
      ⟪τ, c1OutwardNormal (by omega : 0 < n) Ω x⟫_ℝ = 0 → ⟪gradient ψ x, τ⟫_ℝ = 0 := by
    intro τ hτ
    obtain ⟨γ, hγ0, hγd, hγfr⟩ := exists_c1_boundary_curve hΩ hx hτ
    have hev : (fun t ↦ ψ (γ t)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 :=
      hγfr.mono fun t ht ↦ hψ_fr (γ t) ht
    have hcomp : HasDerivAt (fun t ↦ ψ (γ t)) ⟪gradient ψ x, τ⟫_ℝ 0 := by
      have hψ_at : HasFDerivAt ψ (InnerProductSpace.toDual ℝ _ (gradient ψ x)) (γ 0) := by
        rw [hγ0]
        exact hasGradientAt_iff_hasFDerivAt.mp hψ_diff.hasGradientAt
      exact (hψ_at.comp_hasDerivAt 0 hγd).congr_deriv (by simp)
    have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const 0 (0 : ℝ)
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique hzero
  rcases eq_or_eq_neg_of_unit_orth hgrad_norm hν_norm horth with hpos | hneg
  · exfalso
    obtain ⟨-, hout, -⟩ :=
      isBoundaryOutwardNormal_iff.mp (isBoundaryOutwardNormal_c1OutwardNormal hΩ)
    obtain ⟨ε₂, hε₂, hspec⟩ := hout x hx
    let t : ℝ := min ε₁ ε₂ / 2
    have ht₁ : t ∈ Ioo 0 ε₁ := ⟨by positivity,
      (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two).trans_lt (half_lt_self hε₁)⟩
    have ht₂ : t ∈ Ioo 0 ε₂ := ⟨by positivity,
      (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans_lt (half_lt_self hε₂)⟩
    have hin : x + t • gradient ψ x ∈ Ω := hray t ht₁
    have hnot : x + t • c1OutwardNormal (by omega : 0 < n) Ω x ∉ closure Ω := (hspec t ht₂).2
    rw [hpos] at hin
    exact hnot (subset_closure hin)
  · rw [hneg, neg_neg]

end SmoothToC2Alpha

/-! ### Positive and Negative Smooth-Domain Witnesses -/

section Witnesses

/-- Positive witness: the open unit Euclidean ball `ball 0 1 ⊆ ℝⁿ` (`n : ℕ`) is a smooth connected
bounded domain. -/
theorem isSmoothConnectedDomain_unitBall {n : ℕ} :
    IsSmoothConnectedDomain (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isSmoothConnectedDomain_ball 0 zero_lt_one

/-- Positive witness: for `n ≥ 2` and `α ≤ 1`, the open unit Euclidean ball is a `C^{2,α}` domain
via `IsSmoothConnectedDomain.toIsC2AlphaDomain`. -/
theorem isC2AlphaDomain_unitBall_of_smooth {n : ℕ} (hn : 2 ≤ n) {α : ℝ≥0} (hα : α ≤ 1) :
    IsC2AlphaDomain (by omega : 0 < n) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) α :=
  isSmoothConnectedDomain_unitBall.toIsC2AlphaDomain hn hα

/-- Negative witness: the whole space `ℝⁿ` (`n ≥ 1`) is unbounded and hence not a smooth bounded
domain. -/
theorem not_isSmoothBoundedDomain_univ {n : ℕ} (hn : 0 < n) :
    ¬ IsSmoothBoundedDomain (univ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro h
  obtain ⟨R, hR⟩ := h.isBounded.subset_closedBall 0
  let e : EuclideanSpace ℝ (Fin n) := (max R 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR (mem_univ e)
  have he_norm : ‖e‖ = max R 0 + 1 := by
    simp [e, norm_smul, PiLp.norm_single,
      Real.norm_of_nonneg (by positivity : 0 ≤ max R 0 + 1)]
  linarith [le_max_left R 0]

end Witnesses

end TauCeti.PDE

/-! ### Smooth Outward Normal Extensions -/

namespace PaperLib.Analysis.FreeBoundary

open Set TauCeti.PDE
open scoped ContDiff ENNReal Gradient

/-- Every smooth bounded nonempty domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) admits a global smooth defining
function `ψ ∈ C^∞(ℝⁿ)` together with a globally smooth vector field `ν_ext = -gradient ψ`
agreeing with `c1OutwardNormal` on `frontier Ω`. -/
theorem exists_smoothOutwardNormalExtension {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) (hne : Ω.Nonempty) :
    ∃ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
      (ν_ext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ν_ext ∧
      (∀ x ∈ Ω, 0 < ψ x) ∧ (∀ x ∈ frontier Ω, ψ x = 0) ∧ (∀ x ∈ (closure Ω)ᶜ, ψ x < 0) ∧
      (∀ x ∈ frontier Ω, ν_ext x = c1OutwardNormal (by omega : 0 < n) Ω x) ∧
      (∀ x ∈ frontier Ω, ν_ext x = -gradient ψ x) := by
  obtain ⟨ψ, hψ_cd, hψ_pos, hψ_fr, hψ_neg, hψ_in⟩ := exists_globalSmoothDefiningFunction hn hΩ
  have hC1 : IsC1Domain (by omega : 0 < n) Ω :=
    (hΩ.toIsC2AlphaDomain hn hne le_rfl).isC11Domain.isC1Domain
  let ν_ext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ -gradient ψ x
  have hν_cd : ContDiff ℝ ∞ ν_ext :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hψ_cd.fderiv_right (m := ∞) (by simp))).neg
  refine ⟨ψ, ν_ext, hψ_cd, hν_cd, hψ_pos, hψ_fr, hψ_neg, fun x hx ↦ ?_, fun _ _ ↦ rfl⟩
  have hgrad_in : HasInwardUnitNormalAt Ω (gradient ψ x) x :=
    (hψ_in x hx).2 (gradient ψ x) |>.mpr rfl
  exact (c1OutwardNormal_eq_neg_gradient_of_definingFunction hn hC1 hψ_cd hψ_fr
    (fun y hy ↦ (hψ_in y hy).2 (gradient ψ y) |>.mpr rfl) hx).symm

end PaperLib.Analysis.FreeBoundary

end
