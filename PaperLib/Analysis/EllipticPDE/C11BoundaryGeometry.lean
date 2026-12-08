/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# `C¹` and `C^{1,1}` Boundary Geometry, Outward Normals, and Convexity

Foundational first-order boundary geometry for bounded `C¹` and `C^{1,1}` domains in
`EuclideanSpace ℝ (Fin n)` (`n ≥ 1`): `IsC1Domain`, chart-independent `c1OutwardNormal` (with
`IsBoundaryOutwardNormal`, continuity/Lipschitz regularity, local `C¹` boundary curves, and ball
witnesses), `IsSupportingHyperplane` and `IsStrictlyConvexDomain` (Hahn–Banach existence, tangent
hyperplane uniqueness, and strict-negativity equivalence), and geometric uniform convexity
(`IsUniformlyConvexC1Domain`, `IsUniformlyConvexC11Domain`, with ball and cube witnesses).

## Main declarations

* `TauCeti.PDE.IsC1Domain`, `TauCeti.PDE.IsC11Domain.isC1Domain`,
  `TauCeti.PDE.IsC1Domain.interior_closure_eq`
* `TauCeti.PDE.c1OutwardNormal`, `TauCeti.PDE.c1OutwardNormal_eq_of_chart`,
  `TauCeti.PDE.isBoundaryOutwardNormal_c1OutwardNormal`,
  `TauCeti.PDE.continuousOn_c1OutwardNormal`,
  `TauCeti.PDE.exists_lipschitzOnWith_c1OutwardNormal`,
  `TauCeti.PDE.exists_c1_boundary_curve`, `TauCeti.PDE.c1OutwardNormal_ball`
* `TauCeti.PDE.IsSupportingHyperplane`, `TauCeti.PDE.IsStrictlyConvexDomain`,
  `TauCeti.PDE.exists_isSupportingHyperplane_of_convex`,
  `TauCeti.PDE.existsUnique_isSupportingHyperplane_of_isC1Domain`,
  `TauCeti.PDE.inner_c1OutwardNormal_nonpos_of_convex`,
  `TauCeti.PDE.isStrictlyConvexDomain_iff_inner_c1OutwardNormal_neg`
* `TauCeti.PDE.IsUniformlyConvexC1Domain`, `TauCeti.PDE.IsUniformlyConvexC11Domain`,
  `TauCeti.PDE.isUniformlyConvexC11Domain_ball`,
  `TauCeti.PDE.not_isUniformlyConvexC1Domain_empty`,
  `TauCeti.PDE.not_isUniformlyConvexC1Domain_cube`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 1: Bounded `C¹` domains -/

section C1Domain

variable {n : ℕ}

/-- A bounded nonempty open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is of class `C¹` if every boundary point
`x₀ ∈ frontier Ω` admits a local `C¹` boundary-flattening diffeomorphism `(Φ, Ψ)` between open
neighborhoods `U ∋ x₀` and `V` mapping `Ω ∩ U` onto `{y ∈ V | 0 < y₀}`. -/
def IsC1Domain (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧ ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩

/-- Unfolding equality for `TauCeti.PDE.IsC1Domain`. -/
theorem isC1Domain_def (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC1Domain hn Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
            (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
            IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
            LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
            ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧ ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩) := by
  rw [IsC1Domain]

@[simp, grind =]
theorem isC1Domain_iff (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC1Domain hn Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
            (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
            IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
            LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
            ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧ ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩ := by
  rw [IsC1Domain]

/-- Every `C^{1,1}` domain is a `C¹` domain. -/
theorem IsC11Domain.isC1Domain {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn Ω) : IsC1Domain hn Ω := by
  obtain ⟨hopen, hbdd, hne, hcharts⟩ := (isC11Domain_iff hn Ω).1 hΩ
  refine ⟨hopen, hbdd, hne, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨U, V, Φ, Ψ, _, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, _, _, hchart⟩ :=
    hcharts x₀ hx₀
  exact ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩

/-- A `C¹` domain is open. -/
theorem IsC1Domain.isOpen {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1Domain hn Ω) : IsOpen Ω := hΩ.1

/-- A `C¹` domain is bounded. -/
theorem IsC1Domain.isBounded {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1Domain hn Ω) : Bornology.IsBounded Ω := hΩ.2.1

/-- A `C¹` domain is nonempty. -/
theorem IsC1Domain.nonempty {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1Domain hn Ω) : Ω.Nonempty := hΩ.2.2.1

/-- The closure of a `C¹` domain is compact. -/
theorem IsC1Domain.isCompact_closure {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1Domain hn Ω) : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure

/-- The frontier of a `C¹` domain is compact. -/
theorem IsC1Domain.isCompact_frontier {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1Domain hn Ω) : IsCompact (frontier Ω) :=
  hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

private def IsLocalC1ChartAt {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (U V : Set (EuclideanSpace ℝ (Fin n)))
    (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧ LeftInvOn Ψ Φ U ∧
  RightInvOn Ψ Φ V ∧ ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧ ∀ z ∈ U, z ∈ Ω ↔ 0 < Φ z ⟨0, hn⟩

private lemma chart_frontier_and_closure_iff {n : ℕ} {hn : 0 < n}
    {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hch : IsLocalC1ChartAt hn Ω x₀ U V Φ Ψ) :
    (∀ z ∈ U, z ∈ closure Ω ↔ 0 ≤ Φ z ⟨0, hn⟩) ∧ (∀ z ∈ U, z ∈ frontier Ω ↔ Φ z ⟨0, hn⟩ = 0) := by
  rcases hch with ⟨hU, hV, _, hΦUV, _, hL, hR, hΦcd, hΨcd, hchart⟩
  have hcl : ∀ z ∈ U, z ∈ closure Ω ↔ 0 ≤ Φ z ⟨0, hn⟩ := fun z hzU ↦ by
    constructor
    · intro hzcl; by_contra hlt; push Not at hlt
      let W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ (fun w ↦ Φ w ⟨0, hn⟩) ⁻¹' Iio 0
      have hW : IsOpen W := ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp_continuousOn
        hΦcd.continuousOn).isOpen_inter_preimage hU isOpen_Iio
      obtain ⟨w, hwW, hwΩ⟩ := _root_.mem_closure_iff.mp hzcl W hW ⟨hzU, hlt⟩
      linarith [(hchart w hwW.1).mp hwΩ, show Φ w ⟨0, hn⟩ < 0 from hwW.2]
    · intro hge; rw [_root_.mem_closure_iff]; intro W hW hzW
      have hΨ_c := hΨcd.continuousOn.continuousAt (hV.mem_nhds (hΦUV hzU))
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem (hV.mem_nhds (hΦUV hzU))
        (hΨ_c.preimage_mem_nhds ((hW.inter hU).mem_nhds (by rw [hL hzU]; exact ⟨hzW, hzU⟩)))
      let y₁ : EuclideanSpace ℝ (Fin n) := Φ z + (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1
      obtain ⟨hy₁V, hΨy₁W, hΨy₁U⟩ := hball (by
        rw [mem_ball, dist_eq_norm, show y₁ - Φ z = (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1 by
          simp [y₁], norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2),
          PiLp.norm_single, norm_one, mul_one]; linarith)
      refine ⟨Ψ y₁, hΨy₁W, (hchart (Ψ y₁) hΨy₁U).mpr ?_⟩
      rw [hR hy₁V]; have : y₁ ⟨0, hn⟩ = Φ z ⟨0, hn⟩ + ε / 2 := by simp [y₁]
      linarith
  refine ⟨hcl, fun z hzU ↦ ?_⟩
  rw [frontier, Set.mem_sdiff, hΩ_open.interior_eq, hcl z hzU, hchart z hzU, not_lt]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Every `C¹` domain is regular open: `interior (closure Ω) = Ω`. -/
theorem IsC1Domain.interior_closure_eq {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1Domain hn Ω) : interior (closure Ω) = Ω := by
  refine Subset.antisymm (fun x₀ hx₀ ↦ ?_) (interior_maximal subset_closure hΩ.isOpen)
  by_contra hx₀_not
  have hx₀_f : x₀ ∈ frontier Ω := ⟨interior_subset hx₀, by rwa [hΩ.isOpen.interior_eq]⟩
  obtain ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ := hΩ.2.2.2 x₀ hx₀_f
  have ⟨hcl, hfr⟩ := chart_frontier_and_closure_iff hΩ.isOpen
    ⟨hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩
  have hy₀ : Φ x₀ ⟨0, hn⟩ = 0 := (hfr x₀ hx₀U).mp hx₀_f
  have hΨ_c : ContinuousAt Ψ (Φ x₀) := hΨcd.continuousOn.continuousAt (hV.mem_nhds (hΦUV hx₀U))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem (hV.mem_nhds (hΦUV hx₀U))
    (hΨ_c.preimage_mem_nhds ((isOpen_interior.inter hU).mem_nhds (by
      rw [hL hx₀U]; exact ⟨hx₀, hx₀U⟩)))
  let y₁ : EuclideanSpace ℝ (Fin n) := Φ x₀ - (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1
  obtain ⟨hy₁V, hΨy₁_int, hΨy₁_U⟩ := hball (by
    rw [mem_ball, dist_eq_norm, show y₁ - Φ x₀ = -((ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1) by
      simp [y₁], norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2),
      PiLp.norm_single, norm_one, mul_one]; linarith)
  have hge := (hcl (Ψ y₁) hΨy₁_U).mp (interior_subset hΨy₁_int)
  rw [hR hy₁V] at hge; have : y₁ ⟨0, hn⟩ = -ε / 2 := by simp [y₁, hy₀]; ring
  linarith

/-- Positive witness: every open Euclidean ball `ball c R` (`R > 0`) is a `C¹` domain. -/
theorem isC1Domain_ball (hn : 0 < n) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IsC1Domain hn (ball c R) := (isC11Domain_ball hn c hR).isC1Domain

/-- Negative witness: the empty set is not a `C¹` domain. -/
theorem not_isC1Domain_empty (hn : 0 < n) :
    ¬ IsC1Domain hn (∅ : Set (EuclideanSpace ℝ (Fin n))) := fun h ↦ by simpa using h.nonempty

/-- Negative witness: the whole space `ℝⁿ` (`n ≥ 1`) is unbounded and hence not a `C¹` domain. -/
theorem not_isC1Domain_univ (hn : 0 < n) :
    ¬ IsC1Domain hn (univ : Set (EuclideanSpace ℝ (Fin n))) := fun h ↦ by
  obtain ⟨C, hC⟩ := h.isBounded.subset_closedBall 0
  let x : EuclideanSpace ℝ (Fin n) := (max C 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hx : ‖x‖ ≤ C := by simpa [mem_closedBall, dist_zero_right] using hC (mem_univ x)
  have hnx : ‖x‖ = max C 0 + 1 := by
    simp [x, norm_smul, PiLp.norm_single,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ max C 0 + 1)]
  linarith [le_max_left C 0]

end C1Domain

/-! ### Section 2: Canonical outward unit normal and local `C¹` boundary curves -/

section OutwardNormal

private def coord0CLM {n : ℕ} (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

private lemma hasDerivAt_affine_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (t₀ : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • v) v t₀ :=
  ((hasDerivAt_id t₀).smul_const v).const_add x |>.congr_deriv (one_smul ℝ v)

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

private lemma not_outward_spec_neg {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {Ω : Set E} {z u : E} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hin : ∀ t ∈ Ioo 0 ε₁, z - t • (-u) ∈ Ω)
    (hout : ∀ t ∈ Ioo 0 ε₂, z + t • u ∉ closure Ω) : False := by
  let t : ℝ := min ε₁ ε₂ / 2
  have h1 := hin t ⟨by positivity,
    (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two).trans_lt (half_lt_self hε₁)⟩
  rw [smul_neg, sub_neg_eq_add] at h1
  exact hout t ⟨by positivity,
    (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans_lt (half_lt_self hε₂)⟩
    (subset_closure h1)

private lemma deriv_eq_zero_of_nonpos_nhds {f : ℝ → ℝ} {d : ℝ}
    (hf0 : f 0 = 0) (hd : HasDerivAt f d 0) (hle : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ 0) : d = 0 := by
  refine le_antisymm (le_of_tendsto hd.tendsto_slope_zero_right ?_)
    (ge_of_tendsto hd.tendsto_slope_zero_left ?_)
  · filter_upwards [nhdsWithin_le_nhds hle, self_mem_nhdsWithin] with t ht ht0
    simp only [zero_add, hf0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (mem_Ioi.mp ht0).le) ht
  · filter_upwards [nhdsWithin_le_nhds hle, self_mem_nhdsWithin] with t ht ht0
    simp only [zero_add, hf0, sub_zero, smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (mem_Iio.mp ht0).le) ht

private lemma chart_fderiv_inv_and_grad_ne_zero {n : ℕ} {hn : 0 < n}
    {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hch : IsLocalC1ChartAt hn Ω x₀ U V Φ Ψ) {z : EuclideanSpace ℝ (Fin n)} (hzU : z ∈ U) :
    (fderiv ℝ Ψ (Φ z)).comp (fderiv ℝ Φ z) = ContinuousLinearMap.id ℝ _ ∧
    (fderiv ℝ Φ z).comp (fderiv ℝ Ψ (Φ z)) = ContinuousLinearMap.id ℝ _ ∧
    ∇ (fun w ↦ Φ w ⟨0, hn⟩) z ≠ 0 := by
  rcases hch with ⟨hU, hV, _, hΦUV, _, hL, hR, hΦcd, hΨcd, _⟩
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
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have h0 : HasFDerivAt (fun w ↦ Φ w ⟨0, hn⟩) ((coord0CLM hn).comp (fderiv ℝ Φ z)) z :=
    (coord0CLM hn).hasFDerivAt.comp z hΦ
  have hinner : ⟪∇ (fun w ↦ Φ w ⟨0, hn⟩) z, fderiv ℝ Ψ (Φ z) e0⟫_ℝ = 1 := by
    rw [gradient, InnerProductSpace.toDual_symm_apply, h0.fderiv, ContinuousLinearMap.comp_apply]
    have hv : fderiv ℝ Φ z (fderiv ℝ Ψ (Φ z) e0) = e0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T e0) hcomp2
    rw [hv]; change e0 ⟨0, hn⟩ = 1; simp [e0]
  rwa [hgrad0, inner_zero_left] at hinner

private lemma chart_normal_outward_spec {n : ℕ} {hn : 0 < n}
    {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ z : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hch : IsLocalC1ChartAt hn Ω x₀ U V Φ Ψ)
    (hzU : z ∈ U) (hzf : z ∈ frontier Ω) :
    ‖-(‖∇ (fun w ↦ Φ w ⟨0, hn⟩) z‖⁻¹ • ∇ (fun w ↦ Φ w ⟨0, hn⟩) z)‖ = 1 ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
        z - t • -(‖∇ (fun w ↦ Φ w ⟨0, hn⟩) z‖⁻¹ • ∇ (fun w ↦ Φ w ⟨0, hn⟩) z) ∈ Ω ∧
        z + t • -(‖∇ (fun w ↦ Φ w ⟨0, hn⟩) z‖⁻¹ • ∇ (fun w ↦ Φ w ⟨0, hn⟩) z) ∉ closure Ω := by
  have hg_pos : 0 < ‖∇ (fun w ↦ Φ w ⟨0, hn⟩) z‖ :=
    norm_pos_iff.mpr (chart_fderiv_inv_and_grad_ne_zero hch hzU).2.2
  have ⟨hcl, hfr⟩ := chart_frontier_and_closure_iff hΩ_open hch
  rcases hch with ⟨hU, _, _, _, _, _, _, hΦcd, _, hchart⟩
  set g := ∇ (fun w ↦ Φ w ⟨0, hn⟩) z; set ν := -(‖g‖⁻¹ • g)
  have hΦz0 : Φ z ⟨0, hn⟩ = 0 := (hfr z hzU).mp hzf
  have hΦ0_d : DifferentiableAt ℝ (fun w ↦ Φ w ⟨0, hn⟩) z := (coord0CLM hn).differentiableAt.comp z
    ((hΦcd.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero)
  have hd_dir : ∀ v : EuclideanSpace ℝ (Fin n),
      HasDerivAt (fun t : ℝ ↦ Φ (z + t • v) ⟨0, hn⟩) ⟪g, v⟫_ℝ 0 := fun v ↦ by
    have hf0 : HasFDerivAt (fun w ↦ Φ w ⟨0, hn⟩) (fderiv ℝ (fun w ↦ Φ w ⟨0, hn⟩) z)
        (z + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact hΦ0_d.hasFDerivAt
    exact (hf0.comp_hasDerivAt 0 (hasDerivAt_affine_line z v 0)).congr_deriv
      (by rw [← inner_gradient_left])
  have hgν : ⟪g, ν⟫_ℝ = -‖g‖ := by
    simp only [ν, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hg_pos.ne']
  have hd_in : HasDerivAt (fun t : ℝ ↦ Φ (z - t • ν) ⟨0, hn⟩) ‖g‖ 0 := by
    simpa [sub_eq_add_neg, smul_neg, inner_neg_right, hgν] using hd_dir (-ν)
  have hd_out : HasDerivAt (fun t : ℝ ↦ Φ (z + t • ν) ⟨0, hn⟩) (-‖g‖) 0 := by
    simpa [hgν] using hd_dir ν
  have hev_in : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < Φ (z - t • ν) ⟨0, hn⟩ := by
    filter_upwards [hd_in.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hg_pos),
      self_mem_nhdsWithin] with t ht ht0
    simp only [zero_add, zero_smul, sub_zero, hΦz0, smul_eq_mul] at ht
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr (mem_Ioi.mp ht0))).mp ht
  have hev_out : ∀ᶠ t : ℝ in 𝓝[>] 0, Φ (z + t • ν) ⟨0, hn⟩ < 0 := by
    filter_upwards [hd_out.tendsto_slope_zero_right.eventually
      (Iio_mem_nhds (neg_lt_zero.mpr hg_pos)), self_mem_nhdsWithin] with t ht ht0
    rw [mem_Ioi] at ht0
    simp only [zero_add, zero_smul, add_zero, hΦz0, sub_zero, smul_eq_mul] at ht
    have hmul := mul_lt_mul_of_pos_left ht ht0
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
  have hev_U1 : ∀ᶠ t : ℝ in 𝓝[>] 0, z - t • ν ∈ U :=
    nhdsWithin_le_nhds (((continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
      (x := (0 : ℝ))).preimage_mem_nhds (by simpa using hU.mem_nhds hzU))
  have hev_U2 : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • ν ∈ U :=
    nhdsWithin_le_nhds (((continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      (x := (0 : ℝ))).preimage_mem_nhds (by simpa using hU.mem_nhds hzU))
  obtain ⟨ε, hε, hmem⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hev_in.and (hev_out.and (hev_U1.and hev_U2))))
  refine ⟨by simp [ν, norm_smul, inv_mul_cancel₀ hg_pos.ne'], ε, hε, fun t ht ↦ ?_⟩
  obtain ⟨hpos, hneg, hU1, hU2⟩ :=
    hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2) ht.1
  exact ⟨(hchart _ hU1).mpr hpos, fun hcl_m ↦ not_lt.mpr ((hcl _ hU2).mp hcl_m) hneg⟩

private lemma exists_c1_curve_of_chart {n : ℕ} {hn : 0 < n}
    {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ z : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hch : IsLocalC1ChartAt hn Ω x₀ U V Φ Ψ)
    (hzU : z ∈ U) (hzf : z ∈ frontier Ω)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : ⟪∇ (fun w ↦ Φ w ⟨0, hn⟩) z, τ⟫_ℝ = 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      γ 0 = z ∧ HasDerivAt γ τ 0 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω) := by
  have ⟨hcomp1, _, _⟩ := chart_fderiv_inv_and_grad_ne_zero hch hzU
  have ⟨_, hfr⟩ := chart_frontier_and_closure_iff hΩ_open hch
  rcases hch with ⟨hU, hV, _, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, _⟩
  let y₀ := Φ z; let w := fderiv ℝ Φ z τ
  have hΦz0 : y₀ ⟨0, hn⟩ = 0 := (hfr z hzU).mp hzf
  have hw0 : w ⟨0, hn⟩ = 0 := by
    have h0 := (coord0CLM hn).hasFDerivAt.comp z
      ((hΦcd.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero).hasFDerivAt
    change ((coord0CLM hn).comp (fderiv ℝ Φ z)) τ = 0; rwa [← h0.fderiv, ← inner_gradient_left]
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Ψ (y₀ + t • w)
  have hΨ : HasFDerivAt Ψ (fderiv ℝ Ψ y₀) (y₀ + (0 : ℝ) • w) := by
    have hd := ((hΨcd.contDiffAt (hV.mem_nhds (hΦUV hzU))).differentiableAt one_ne_zero).hasFDerivAt
    simpa [y₀] using hd
  have hcont_line : ContinuousAt (fun t : ℝ ↦ y₀ + t • w) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  refine ⟨γ, by simp [γ, y₀, hL hzU],
    (hΨ.comp_hasDerivAt 0 (hasDerivAt_affine_line y₀ w 0)).congr_deriv (by
      simpa [w, y₀, ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T τ) hcomp1), ?_⟩
  filter_upwards [hcont_line.preimage_mem_nhds
    (by simpa [y₀] using hV.mem_nhds (hΦUV hzU))] with t htV
  rw [hfr (γ t) (hΨVU htV)]; simp [γ, hR htV, hΦz0, hw0]

private lemma chart_normal_unique {n : ℕ} {hn : 0 < n}
    {Ω U₁ V₁ U₂ V₂ : Set (EuclideanSpace ℝ (Fin n))}
    {Φ₁ Ψ₁ Φ₂ Ψ₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₁ x₂ z : EuclideanSpace ℝ (Fin n)} (hΩ_open : IsOpen Ω)
    (hch₁ : IsLocalC1ChartAt hn Ω x₁ U₁ V₁ Φ₁ Ψ₁) (hch₂ : IsLocalC1ChartAt hn Ω x₂ U₂ V₂ Φ₂ Ψ₂)
    (hz₁ : z ∈ U₁) (hz₂ : z ∈ U₂) (hzf : z ∈ frontier Ω) :
    -(‖∇ (fun w ↦ Φ₁ w ⟨0, hn⟩) z‖⁻¹ • ∇ (fun w ↦ Φ₁ w ⟨0, hn⟩) z) =
      -(‖∇ (fun w ↦ Φ₂ w ⟨0, hn⟩) z‖⁻¹ • ∇ (fun w ↦ Φ₂ w ⟨0, hn⟩) z) := by
  have ⟨hν₁_n, ε₁, hε₁, hspec₁⟩ := chart_normal_outward_spec hΩ_open hch₁ hz₁ hzf
  have ⟨hν₂_n, ε₂, hε₂, hspec₂⟩ := chart_normal_outward_spec hΩ_open hch₂ hz₂ hzf
  have hg₁_ne := (chart_fderiv_inv_and_grad_ne_zero hch₁ hz₁).2.2
  set g₁ := ∇ (fun w ↦ Φ₁ w ⟨0, hn⟩) z; set g₂ := ∇ (fun w ↦ Φ₂ w ⟨0, hn⟩) z
  set ν₁ := -(‖g₁‖⁻¹ • g₁); set ν₂ := -(‖g₂‖⁻¹ • g₂)
  have horth : ∀ τ, ⟪τ, ν₁⟫_ℝ = 0 → ⟪ν₂, τ⟫_ℝ = 0 := fun τ hτ ↦ by
    have hτg₁ : ⟪g₁, τ⟫_ℝ = 0 := by
      have hg₁_eq : g₁ = -(‖g₁‖ • ν₁) := by
        simp [ν₁, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg₁_ne)]
      rw [hg₁_eq, inner_neg_left, real_inner_smul_left, real_inner_comm, hτ, mul_zero, neg_zero]
    obtain ⟨γ, hγ0, hγd, hγf⟩ := exists_c1_curve_of_chart hΩ_open hch₁ hz₁ hzf hτg₁
    have ⟨_, hfr₂⟩ := chart_frontier_and_closure_iff hΩ_open hch₂
    have hΦ₂d : DifferentiableAt ℝ (fun w ↦ Φ₂ w ⟨0, hn⟩) z :=
      (coord0CLM hn).differentiableAt.comp z
        ((hch₂.2.2.2.2.2.2.2.1.contDiffAt (hch₂.1.mem_nhds hz₂)).differentiableAt one_ne_zero)
    have hcomp : HasDerivAt (fun t ↦ Φ₂ (γ t) ⟨0, hn⟩) ⟪g₂, τ⟫_ℝ 0 := by
      have hd0 : HasFDerivAt (fun w ↦ Φ₂ w ⟨0, hn⟩) (fderiv ℝ (fun w ↦ Φ₂ w ⟨0, hn⟩) z) (γ 0) := by
        rw [hγ0]; exact hΦ₂d.hasFDerivAt
      exact (hd0.comp_hasDerivAt 0 hγd).congr_deriv (by rw [← inner_gradient_left])
    have hev0 : (fun t ↦ Φ₂ (γ t) ⟨0, hn⟩) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [hγf, hγd.continuousAt.preimage_mem_nhds
        (by rw [hγ0]; exact hch₂.1.mem_nhds hz₂)] with t htf htU₂
      exact (hfr₂ (γ t) htU₂).mp htf
    have hg₂0 : ⟪g₂, τ⟫_ℝ = 0 :=
      (hcomp.congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_const 0 0)
    simp [ν₂, inner_neg_left, real_inner_smul_left, hg₂0]
  rcases eq_or_eq_neg_of_unit_orth hν₂_n hν₁_n horth with heq | hneg
  · exact heq.symm
  · exact (not_outward_spec_neg hε₁ hε₂ (fun t ht ↦ by simpa [hneg] using (hspec₁ t ht).1)
      fun t ht ↦ (hspec₂ t ht).2).elim

/-- Canonical outward unit normal field `ν : ℝⁿ → ℝⁿ` on a `C¹` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), defined
on `frontier Ω` via `-‖∇ (fun z ↦ Φ z 0) x‖⁻¹ • ∇ (fun z ↦ Φ z 0) x` for any local `C¹`
boundary-flattening chart `(U, V, Φ, Ψ)` around `x`, and `0` outside `frontier Ω`. -/
def c1OutwardNormal {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : x ∈ frontier Ω ∧
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧ LeftInvOn Ψ Φ U ∧
        RightInvOn Ψ Φ V ∧ ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧
        ∀ z ∈ U, z ∈ Ω ↔ 0 < Φ z ⟨0, hn⟩ then
    -(‖∇ (fun z ↦ h.2.choose_spec.choose_spec.choose z ⟨0, hn⟩) x‖⁻¹ •
      ∇ (fun z ↦ h.2.choose_spec.choose_spec.choose z ⟨0, hn⟩) x)
  else 0

/-- Unfolding equality for `TauCeti.PDE.c1OutwardNormal`. -/
theorem c1OutwardNormal_def {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    c1OutwardNormal hn Ω x = by
      classical
      exact if h : x ∈ frontier Ω ∧
          ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
            (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
            IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧ LeftInvOn Ψ Φ U ∧
            RightInvOn Ψ Φ V ∧ ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧
            ∀ z ∈ U, z ∈ Ω ↔ 0 < Φ z ⟨0, hn⟩ then
        -(‖∇ (fun z ↦ h.2.choose_spec.choose_spec.choose z ⟨0, hn⟩) x‖⁻¹ •
          ∇ (fun z ↦ h.2.choose_spec.choose_spec.choose z ⟨0, hn⟩) x)
      else 0 := by
  rw [c1OutwardNormal]

@[simp, grind =]
theorem c1OutwardNormal_of_notMem_frontier {n : ℕ} (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) :
    c1OutwardNormal hn Ω x = 0 := by
  rw [c1OutwardNormal]; exact dite_eq_right_of_eq_false (eq_false fun h ↦ hx h.1)

/-- Chart-independence formula for `c1OutwardNormal`. -/
theorem c1OutwardNormal_eq_of_chart {n : ℕ} {hn : 0 < n}
    {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΩ_open : IsOpen Ω)
    (hU : IsOpen U) (hV : IsOpen V) (hΦUV : MapsTo Φ U V) (hΨVU : MapsTo Ψ V U)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V) (hΦcd : ContDiffOn ℝ 1 Φ U)
    (hΨcd : ContDiffOn ℝ 1 Ψ V) (hchart : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩)
    {z : EuclideanSpace ℝ (Fin n)} (hzU : z ∈ U) (hzf : z ∈ frontier Ω) :
    c1OutwardNormal hn Ω z = -(‖∇ (fun w ↦ Φ w ⟨0, hn⟩) z‖⁻¹ • ∇ (fun w ↦ Φ w ⟨0, hn⟩) z) := by
  have hch : IsLocalC1ChartAt hn Ω z U V Φ Ψ :=
    ⟨hU, hV, hzU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩
  have hex : z ∈ frontier Ω ∧
      ∃ (U' V' : Set (EuclideanSpace ℝ (Fin n)))
        (Φ' Ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsOpen U' ∧ IsOpen V' ∧ z ∈ U' ∧ MapsTo Φ' U' V' ∧ MapsTo Ψ' V' U' ∧ LeftInvOn Ψ' Φ' U' ∧
        RightInvOn Ψ' Φ' V' ∧ ContDiffOn ℝ 1 Φ' U' ∧ ContDiffOn ℝ 1 Ψ' V' ∧
        ∀ x ∈ U', x ∈ Ω ↔ 0 < Φ' x ⟨0, hn⟩ := ⟨hzf, U, V, Φ, Ψ, hch⟩
  rw [c1OutwardNormal, dite_eq_left_of_eq_true (eq_true hex)]
  have hch' : IsLocalC1ChartAt hn Ω z hex.2.choose hex.2.choose_spec.choose
      hex.2.choose_spec.choose_spec.choose hex.2.choose_spec.choose_spec.choose_spec.choose :=
    hex.2.choose_spec.choose_spec.choose_spec.choose_spec
  exact chart_normal_unique hΩ_open hch' hch hch'.2.2.1 hzU hzf

/-- On any `C¹` domain `Ω`, `c1OutwardNormal hn Ω` satisfies
`TauCeti.PDE.IsBoundaryOutwardNormal`. -/
theorem isBoundaryOutwardNormal_c1OutwardNormal {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1Domain hn Ω) :
    IsBoundaryOutwardNormal Ω (c1OutwardNormal hn Ω) := by
  rw [isBoundaryOutwardNormal_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx τ hτ ↦ ?_⟩
  · obtain ⟨U, V, Φ, Ψ, hU, hV, hxU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ := hΩ.2.2.2 x hx
    rw [c1OutwardNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hxU hx]
    exact (chart_normal_outward_spec hΩ.isOpen
      ⟨hU, hV, hxU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ hxU hx).1
  · obtain ⟨U, V, Φ, Ψ, hU, hV, hxU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ := hΩ.2.2.2 x hx
    rw [c1OutwardNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hxU hx]
    exact (chart_normal_outward_spec hΩ.isOpen
      ⟨hU, hV, hxU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ hxU hx).2
  · obtain ⟨U, V, Φ, Ψ, hU, hV, hxU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ := hΩ.2.2.2 x hx
    have hch : IsLocalC1ChartAt hn Ω x U V Φ Ψ :=
      ⟨hU, hV, hxU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩
    rw [c1OutwardNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hxU hx,
      real_inner_comm, inner_neg_left, real_inner_smul_left, neg_eq_zero, mul_eq_zero] at hτ
    exact exists_c1_curve_of_chart hΩ.isOpen hch hxU hx (hτ.resolve_left (inv_ne_zero
      (norm_ne_zero_iff.mpr (chart_fderiv_inv_and_grad_ne_zero hch hxU).2.2)))

/-- On any `C¹` domain `Ω`, `c1OutwardNormal hn Ω` has unit norm at every `x ∈ frontier Ω`. -/
theorem norm_c1OutwardNormal {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1Domain hn Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    ‖c1OutwardNormal hn Ω x‖ = 1 :=
  (isBoundaryOutwardNormal_iff.mp (isBoundaryOutwardNormal_c1OutwardNormal hΩ)).1 x hx

/-- On any `C¹` domain `Ω`, `c1OutwardNormal hn Ω` is continuous on `frontier Ω`. -/
theorem continuousOn_c1OutwardNormal {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1Domain hn Ω) :
    ContinuousOn (c1OutwardNormal hn Ω) (frontier Ω) := fun x hx ↦ by
  obtain ⟨U, V, Φ, Ψ, hU, hV, hxU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ := hΩ.2.2.2 x hx
  have hgc : ContinuousAt (fun w ↦ ∇ (fun z ↦ Φ z ⟨0, hn⟩) w) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (((coord0CLM hn).contDiff.comp_contDiffOn hΦcd).continuousOn_fderiv_of_isOpen hU
        le_rfl)).continuousAt (hU.mem_nhds hxU)
  have hne : ‖∇ (fun z ↦ Φ z ⟨0, hn⟩) x‖ ≠ 0 := norm_ne_zero_iff.mpr
    (chart_fderiv_inv_and_grad_ne_zero
      ⟨hU, hV, hxU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ hxU).2.2
  refine ((hgc.norm.inv₀ hne).smul hgc).neg.continuousWithinAt.congr_of_eventuallyEq ?_
    (c1OutwardNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hxU hx)
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin] with w hwU hwf
  exact c1OutwardNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hwU hwf

private lemma lipschitzOnWith_neg_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) :
    LipschitzOnWith (2 / c).toNNReal (fun v : E ↦ -(‖v‖⁻¹ • v)) {v : E | c ≤ ‖v‖} := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hu0 : 0 < ‖u‖ := lt_of_lt_of_le hc hu; have hv0 : 0 < ‖v‖ := lt_of_lt_of_le hc hv
  rw [show -(‖u‖⁻¹ • u) - -(‖v‖⁻¹ • v) = ‖u‖⁻¹ • (v - u) + (‖v‖⁻¹ - ‖u‖⁻¹) • v by
    rw [neg_sub_neg, smul_sub, sub_smul]; abel]
  have h1 : ‖‖u‖⁻¹ • (v - u)‖ ≤ c⁻¹ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hu) (norm_nonneg _)
  have h2 : ‖(‖v‖⁻¹ - ‖u‖⁻¹) • v‖ ≤ c⁻¹ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖v‖⁻¹ - ‖u‖⁻¹ = (‖u‖ - ‖v‖) / (‖u‖ * ‖v‖) by
      field_simp [hu0.ne', hv0.ne'], abs_div, abs_of_pos (mul_pos hu0 hv0)]
    calc |‖u‖ - ‖v‖| / (‖u‖ * ‖v‖) * ‖v‖ = |‖u‖ - ‖v‖| * ‖u‖⁻¹ := by field_simp [hv0.ne']
      _ ≤ ‖u - v‖ * c⁻¹ := mul_le_mul (abs_norm_sub_norm_le u v) (inv_anti₀ hc hu)
          (inv_nonneg.mpr hu0.le) (norm_nonneg _)
      _ = c⁻¹ * ‖u - v‖ := mul_comm _ _
  calc _ ≤ c⁻¹ * ‖u - v‖ + c⁻¹ * ‖u - v‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 2 / c * ‖u - v‖ := by ring

/-- On any `C^{1,1}` domain `Ω`, `c1OutwardNormal hn Ω` is globally Lipschitz on `frontier Ω`. -/
theorem exists_lipschitzOnWith_c1OutwardNormal {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC11Domain hn Ω) :
    ∃ K : ℝ≥0, LipschitzOnWith K (c1OutwardNormal hn Ω) (frontier Ω) := by
  have hC1 := hΩ.isC1Domain
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hC1.isCompact_frontier fun x hx ↦ ?_
  obtain ⟨U, V, Φ, Ψ, K, hU, hV, hxU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hΦlip, _, hchart⟩ :=
    (isC11Domain_iff hn Ω).1 hΩ |>.2.2.2 x hx
  set g := fun w ↦ ∇ (fun z ↦ Φ z ⟨0, hn⟩) w
  have hg_pos : 0 < ‖g x‖ := norm_pos_iff.mpr (chart_fderiv_inv_and_grad_ne_zero
    ⟨hU, hV, hxU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ hxU).2.2
  have hg_lip : LipschitzOnWith (‖coord0CLM hn‖₊ * K) g U := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    have hfa : HasFDerivAt (fun z ↦ Φ z ⟨0, hn⟩) ((coord0CLM hn).comp (fderiv ℝ Φ a)) a :=
      (coord0CLM hn).hasFDerivAt.comp a
        ((hΦcd.contDiffAt (hU.mem_nhds ha)).differentiableAt one_ne_zero).hasFDerivAt
    have hfb : HasFDerivAt (fun z ↦ Φ z ⟨0, hn⟩) ((coord0CLM hn).comp (fderiv ℝ Φ b)) b :=
      (coord0CLM hn).hasFDerivAt.comp b
        ((hΦcd.contDiffAt (hU.mem_nhds hb)).differentiableAt one_ne_zero).hasFDerivAt
    change dist ((InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ a))
      ((InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ b)) ≤ _
    rw [LinearIsometryEquiv.dist_map, hfa.fderiv, hfb.fderiv, dist_eq_norm,
      ← ContinuousLinearMap.comp_sub]
    calc ‖(coord0CLM hn).comp (fderiv ℝ Φ a - fderiv ℝ Φ b)‖
        ≤ ‖coord0CLM hn‖ * ‖fderiv ℝ Φ a - fderiv ℝ Φ b‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖coord0CLM hn‖ * ((K : ℝ) * dist a b) := by
          gcongr; rw [← dist_eq_norm]; exact hΦlip.dist_le_mul a ha b hb
      _ = ((‖coord0CLM hn‖₊ * K : ℝ≥0) : ℝ) * dist a b := by push_cast; ring
  have hnhds : U ∩ {w | ‖g x‖ / 2 ≤ ‖g w‖} ∈ 𝓝 x := Filter.inter_mem (hU.mem_nhds hxU)
    ((hg_lip.continuousOn.continuousAt (hU.mem_nhds hxU)).norm.eventually
      (Ici_mem_nhds (half_lt_self hg_pos)))
  refine ⟨(2 / (‖g x‖ / 2)).toNNReal * (‖coord0CLM hn‖₊ * K),
    frontier Ω ∩ (U ∩ {w | ‖g x‖ / 2 ≤ ‖g w‖}),
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hnhds),
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  rw [c1OutwardNormal_eq_of_chart hC1.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart ha.2.1 ha.1,
    c1OutwardNormal_eq_of_chart hC1.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hb.2.1 hb.1]
  exact ((lipschitzOnWith_neg_normalize (E := EuclideanSpace ℝ (Fin n)) (half_pos hg_pos)).comp
    (hg_lip.mono inter_subset_left) inter_subset_right).dist_le_mul a ha.2 b hb.2

/-- Existence of a local `C¹` boundary curve through `x ∈ frontier Ω` with velocity `τ ⊥ ν x`. -/
theorem exists_c1_boundary_curve {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1Domain hn Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : ⟪τ, c1OutwardNormal hn Ω x⟫_ℝ = 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      γ 0 = x ∧ HasDerivAt γ τ 0 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω) := by
  obtain ⟨U, V, Φ, Ψ, hU, hV, hxU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ := hΩ.2.2.2 x hx
  have hch : IsLocalC1ChartAt hn Ω x U V Φ Ψ :=
    ⟨hU, hV, hxU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩
  rw [c1OutwardNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hxU hx,
    real_inner_comm, inner_neg_left, real_inner_smul_left, neg_eq_zero, mul_eq_zero] at hτ
  exact exists_c1_curve_of_chart hΩ.isOpen hch hxU hx (hτ.resolve_left (inv_ne_zero
    (norm_ne_zero_iff.mpr (chart_fderiv_inv_and_grad_ne_zero hch hxU).2.2)))

/-- Explicit computation on Euclidean balls: `c1OutwardNormal hn (ball c R) x = R⁻¹ • (x - c)`. -/
theorem c1OutwardNormal_ball {n : ℕ} (hn : 0 < n) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (ball c R)) :
    c1OutwardNormal hn (ball c R) x = R⁻¹ • (x - c) := by
  have hC1 := isC1Domain_ball hn c hR
  have hx_n : ‖x - c‖ = R := by rwa [frontier_ball c hR.ne', mem_sphere, dist_eq_norm] at hx
  let u : EuclideanSpace ℝ (Fin n) := R⁻¹ • (x - c)
  have hu_n : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hx_n, inv_mul_cancel₀ hR.ne']
  have horth : ∀ τ, ⟪τ, c1OutwardNormal hn (ball c R) x⟫_ℝ = 0 → ⟪u, τ⟫_ℝ = 0 := fun τ hτ ↦ by
    obtain ⟨γ, hγ0, hγd, hγf⟩ := exists_c1_boundary_curve hC1 hx hτ
    have hsq : HasDerivAt (fun t : ℝ ↦ ‖γ t - c‖ ^ 2) (2 * ⟪x - c, τ⟫_ℝ) 0 := by
      have h2 := (hγd.sub_const c).inner ℝ (hγd.sub_const c)
      rw [show (fun t : ℝ ↦ ⟪γ t - c, γ t - c⟫_ℝ) = fun t ↦ ‖γ t - c‖ ^ 2 from
        funext fun t ↦ real_inner_self_eq_norm_sq _] at h2
      exact h2.congr_deriv (by rw [hγ0, real_inner_comm τ (x - c)]; ring)
    have hev : (fun t : ℝ ↦ ‖γ t - c‖ ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ R ^ 2 :=
      hγf.mono fun t ht ↦ by
        rw [frontier_ball c hR.ne', mem_sphere, dist_eq_norm] at ht; dsimp only; rw [ht]
    have h0 : 2 * ⟪x - c, τ⟫_ℝ = 0 :=
      (hsq.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const 0 (R ^ 2))
    simp [u, real_inner_smul_left, show ⟪x - c, τ⟫_ℝ = 0 by linarith]
  rcases eq_or_eq_neg_of_unit_orth hu_n (norm_c1OutwardNormal hC1 hx) horth with heq | hneg
  · exact heq.symm
  · obtain ⟨ε₁, hε₁, hspec₁⟩ :=
      (isBoundaryOutwardNormal_iff.mp (isBoundaryOutwardNormal_c1OutwardNormal hC1)).2.1 x hx
    obtain ⟨ε₂, hε₂, hspec₂⟩ :=
      (isBoundaryOutwardNormal_iff.mp (isBoundaryOutwardNormal_ball hR c)).2.1 x hx
    exact (not_outward_spec_neg hε₁ hε₂
      (fun t ht ↦ by simpa [show c1OutwardNormal hn (ball c R) x = -u by rw [hneg, neg_neg]] using
        (hspec₁ t ht).1)
      fun t ht ↦ (hspec₂ t ht).2).elim

end OutwardNormal

/-! ### Section 3: Supporting hyperplanes and strict convexity -/

section SupportingHyperplanes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An affine hyperplane `H ⊆ E` is a *supporting hyperplane* of `F ⊆ E` if `H = {z | ⟪q, z⟫ = α}`
for some `q ≠ 0` and `α ∈ ℝ`, with `F ⊆ {z | ⟪q, z⟫ ≤ α}` and `(F ∩ H).Nonempty`. -/
def IsSupportingHyperplane (F H : Set E) : Prop :=
  ∃ (q : E) (α : ℝ), q ≠ 0 ∧ H = {z : E | ⟪q, z⟫_ℝ = α} ∧
    (∀ z ∈ F, ⟪q, z⟫_ℝ ≤ α) ∧ (F ∩ H).Nonempty

/-- Unfolding equality for `TauCeti.PDE.IsSupportingHyperplane`. -/
theorem isSupportingHyperplane_def (F H : Set E) :
    IsSupportingHyperplane F H =
      (∃ (q : E) (α : ℝ), q ≠ 0 ∧ H = {z : E | ⟪q, z⟫_ℝ = α} ∧
        (∀ z ∈ F, ⟪q, z⟫_ℝ ≤ α) ∧ (F ∩ H).Nonempty) := by rw [IsSupportingHyperplane]

@[simp, grind =]
theorem isSupportingHyperplane_iff (F H : Set E) :
    IsSupportingHyperplane F H ↔
      ∃ (q : E) (α : ℝ), q ≠ 0 ∧ H = {z : E | ⟪q, z⟫_ℝ = α} ∧
        (∀ z ∈ F, ⟪q, z⟫_ℝ ≤ α) ∧ (F ∩ H).Nonempty := by rw [IsSupportingHyperplane]

/-- An open convex set `Ω ⊆ E` is *strictly convex* if every supporting hyperplane of `closure Ω`
intersects `closure Ω` at a unique point. -/
def IsStrictlyConvexDomain (Ω : Set E) : Prop :=
  IsOpen Ω ∧ Convex ℝ Ω ∧
    ∀ H : Set E, IsSupportingHyperplane (closure Ω) H → ∃! x : E, x ∈ closure Ω ∩ H

/-- Unfolding equality for `TauCeti.PDE.IsStrictlyConvexDomain`. -/
theorem isStrictlyConvexDomain_def (Ω : Set E) :
    IsStrictlyConvexDomain Ω =
      (IsOpen Ω ∧ Convex ℝ Ω ∧
        ∀ H : Set E, IsSupportingHyperplane (closure Ω) H → ∃! x : E, x ∈ closure Ω ∩ H) := by
  rw [IsStrictlyConvexDomain]

@[simp, grind =]
theorem isStrictlyConvexDomain_iff (Ω : Set E) :
    IsStrictlyConvexDomain Ω ↔
      IsOpen Ω ∧ Convex ℝ Ω ∧
        ∀ H : Set E, IsSupportingHyperplane (closure Ω) H → ∃! x : E, x ∈ closure Ω ∩ H := by
  rw [IsStrictlyConvexDomain]

/-- Hahn–Banach existence of a supporting hyperplane at every boundary point of a nonempty open
convex set in a Hilbert space. -/
theorem exists_isSupportingHyperplane_of_convex [CompleteSpace E]
    {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty)
    {x : E} (hx : x ∈ frontier Ω) :
    ∃ H : Set E, IsSupportingHyperplane (closure Ω) H ∧ x ∈ H := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv hopen
    (by have h2 := hx.2; rwa [hopen.interior_eq] at h2)
  let q : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfq : ∀ z : E, f z = ⟪q, z⟫_ℝ := fun z ↦
    (InnerProductSpace.toDual_symm_apply (x := z) (y := f)).symm
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    rcases hne with ⟨y₀, hy₀⟩
    have hlt := hf y₀ hy₀; rw [hfq, hfq, h0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  refine ⟨{z : E | ⟪q, z⟫_ℝ = ⟪q, x⟫_ℝ},
    ⟨q, ⟪q, x⟫_ℝ, hq_ne, rfl, fun z hz ↦ ?_, ⟨x, frontier_subset_closure hx, rfl⟩⟩, rfl⟩
  exact closure_minimal (fun w hw ↦ by
    change ⟪q, w⟫_ℝ ≤ ⟪q, x⟫_ℝ; rw [← hfq w, ← hfq x]; exact (hf w hw).le)
    (isClosed_le (innerSL ℝ q).continuous continuous_const) hz

private lemma mem_frontier_of_mem_supportingHyperplane {Ω H : Set E}
    (hopen : IsOpen Ω) (hH : IsSupportingHyperplane (closure Ω) H)
    {x : E} (hx : x ∈ closure Ω ∩ H) : x ∈ frontier Ω := by
  refine ⟨hx.1, ?_⟩; rw [hopen.interior_eq]; intro hxΩ
  rcases hH with ⟨q, α, hq_ne, rfl, hle, _⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hxΩ
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
  have ht : 0 < ε / (2 * ‖q‖) := div_pos hε (mul_pos two_pos hq_pos)
  have h1 := hle (x + (ε / (2 * ‖q‖)) • q) (subset_closure (hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    calc ε / (2 * ‖q‖) * ‖q‖ = ε / 2 := by field_simp [hq_pos.ne']
      _ < ε := half_lt_self hε)))
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    show ⟪q, x⟫_ℝ = α from hx.2] at h1
  linarith [mul_pos ht (sq_pos_of_pos hq_pos)]

private lemma normalized_supporting_normal_eq_c1OutwardNormal {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1Domain hn Ω)
    {x q₀ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) (hq₀_ne : q₀ ≠ 0)
    (hle : ∀ y ∈ closure Ω, ⟪q₀, y - x⟫_ℝ ≤ 0) :
    ‖q₀‖⁻¹ • q₀ = c1OutwardNormal hn Ω x := by
  let q := ‖q₀‖⁻¹ • q₀; set ν := c1OutwardNormal hn Ω x
  have hq_n : ‖q‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq₀_ne)]
  have hq_le : ∀ y ∈ closure Ω, ⟪q, y - x⟫_ℝ ≤ 0 := fun y hy ↦ by
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hle y hy)
  have horth : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ⟪q, τ⟫_ℝ = 0 := fun τ hτ ↦ by
    obtain ⟨γ, hγ0, hγd, hγf⟩ := exists_c1_boundary_curve hΩ hx hτ
    exact deriv_eq_zero_of_nonpos_nhds (by simp [hγ0])
      ((innerSL ℝ q).hasFDerivAt.comp_hasDerivAt 0 (hγd.sub_const x))
      (hγf.mono fun t ht ↦ hq_le (γ t) (frontier_subset_closure ht))
  rcases eq_or_eq_neg_of_unit_orth hq_n (norm_c1OutwardNormal hΩ hx) horth with heq | hneg
  · exact heq
  · exfalso
    obtain ⟨ε, hε, hspec⟩ :=
      (isBoundaryOutwardNormal_iff.mp (isBoundaryOutwardNormal_c1OutwardNormal hΩ)).2.1 x hx
    have hle_in := hq_le (x - (ε / 2) • ν)
      (subset_closure (hspec (ε / 2) ⟨half_pos hε, half_lt_self hε⟩).1)
    rw [hneg, sub_sub_cancel_left, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_c1OutwardNormal hΩ hx] at hle_in
    linarith [half_pos hε]

/-- For a bounded convex `C¹` domain `Ω ⊆ ℝⁿ`, `⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ 0` for all
`x ∈ frontier Ω` and `y ∈ closure Ω`. -/
theorem inner_c1OutwardNormal_nonpos_of_convex {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1Domain hn Ω) (hconv : Convex ℝ Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    ∀ y ∈ closure Ω, ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ 0 := by
  obtain ⟨H, ⟨q₀, α₀, hq₀_ne, rfl, hle₀, _⟩, hxH⟩ :=
    exists_isSupportingHyperplane_of_convex hΩ.isOpen hconv hΩ.nonempty hx
  have hle : ∀ y ∈ closure Ω, ⟪q₀, y - x⟫_ℝ ≤ 0 := fun y hy ↦ by
    rw [inner_sub_right, show ⟪q₀, x⟫_ℝ = α₀ from hxH]; linarith [hle₀ y hy]
  rw [← normalized_supporting_normal_eq_c1OutwardNormal hΩ hx hq₀_ne hle]
  exact fun y hy ↦ by
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hle y hy)

private lemma tangentHyperplane_isSupporting {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1Domain hn Ω) (hconv : Convex ℝ Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    IsSupportingHyperplane (closure Ω) {y | ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ = 0} := by
  have hν_ne : c1OutwardNormal hn Ω x ≠ 0 := fun h0 ↦ by
    have := norm_c1OutwardNormal hΩ hx; rw [h0, norm_zero] at this; norm_num at this
  refine ⟨c1OutwardNormal hn Ω x, ⟪c1OutwardNormal hn Ω x, x⟫_ℝ, hν_ne,
    by ext y; simp [inner_sub_right, sub_eq_zero], fun y hy ↦ ?_,
    ⟨x, frontier_subset_closure hx, by simp⟩⟩
  have := inner_c1OutwardNormal_nonpos_of_convex hΩ hconv hx y hy
  rw [inner_sub_right] at this; linarith

/-- Uniqueness of the supporting hyperplane on a bounded convex `C¹` domain. -/
theorem existsUnique_isSupportingHyperplane_of_isC1Domain {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1Domain hn Ω) (hconv : Convex ℝ Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    ∃! H : Set (EuclideanSpace ℝ (Fin n)), IsSupportingHyperplane (closure Ω) H ∧ x ∈ H := by
  refine ⟨{y | ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ = 0},
    ⟨tangentHyperplane_isSupporting hΩ hconv hx, by simp⟩, fun H ⟨hH, hxH⟩ ↦ ?_⟩
  rcases hH with ⟨q₀, α₀, hq₀_ne, rfl, hle₀, _⟩
  have hx_eq : ⟪q₀, x⟫_ℝ = α₀ := hxH
  have hq_eq := normalized_supporting_normal_eq_c1OutwardNormal hΩ hx hq₀_ne fun y hy ↦ by
    rw [inner_sub_right, hx_eq]; linarith [hle₀ y hy]
  have hq₀_eq : q₀ = ‖q₀‖ • c1OutwardNormal hn Ω x := by
    rw [← hq_eq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq₀_ne), one_smul]
  ext y; change ⟪q₀, y⟫_ℝ = α₀ ↔ ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ = 0
  rw [← hx_eq, ← sub_eq_zero, ← inner_sub_right, hq₀_eq, real_inner_smul_left, mul_eq_zero,
    or_iff_right (norm_ne_zero_iff.mpr hq₀_ne)]

/-- Supporting-hyperplane characterization of strict convexity for bounded convex `C¹` domains. -/
theorem isStrictlyConvexDomain_iff_inner_c1OutwardNormal_neg {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1Domain hn Ω) (hconv : Convex ℝ Ω) :
    IsStrictlyConvexDomain Ω ↔
      ∀ x ∈ frontier Ω, ∀ y ∈ closure Ω, y ≠ x → ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ < 0 := by
  constructor
  · intro hsc x hx y hy hyx
    refine lt_of_le_of_ne (inner_c1OutwardNormal_nonpos_of_convex hΩ hconv hx y hy) fun heq ↦ hyx ?_
    obtain ⟨z₀, _, hz₀⟩ := hsc.2.2 _ (tangentHyperplane_isSupporting hΩ hconv hx)
    exact (hz₀ y ⟨hy, heq⟩).trans (hz₀ x ⟨frontier_subset_closure hx, by simp⟩).symm
  · intro hneg
    refine ⟨hΩ.isOpen, hconv, fun H hH ↦ ?_⟩
    rcases (isSupportingHyperplane_iff _ _).mp hH with ⟨_, _, _, _, _, x, hxcl, hxH⟩
    have hxf := mem_frontier_of_mem_supportingHyperplane hΩ.isOpen hH ⟨hxcl, hxH⟩
    obtain ⟨_, _, huniq⟩ := existsUnique_isSupportingHyperplane_of_isC1Domain hΩ hconv hxf
    have hH_eq : H = {z | ⟪c1OutwardNormal hn Ω x, z - x⟫_ℝ = 0} :=
      (huniq H ⟨hH, hxH⟩).trans
        (huniq _ ⟨tangentHyperplane_isSupporting hΩ hconv hxf, by simp⟩).symm
    refine ⟨x, ⟨hxcl, hxH⟩, fun y ⟨hycl, hyH⟩ ↦ ?_⟩
    by_contra hyx; rw [hH_eq] at hyH; exact (hneg x hxf y hycl hyx).ne hyH

private lemma inner_c1OutwardNormal_ball_le {n : ℕ} (hn : 0 < n) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (ball c R)) (hy : y ∈ closure (ball c R)) :
    ⟪c1OutwardNormal hn (ball c R) x, y - x⟫_ℝ ≤ -(2 * R)⁻¹ * ‖y - x‖ ^ 2 := by
  rw [c1OutwardNormal_ball hn c hR hx, real_inner_smul_left]
  rw [frontier_ball c hR.ne', mem_sphere, dist_eq_norm] at hx
  rw [closure_ball c hR.ne', mem_closedBall, dist_eq_norm] at hy
  have hsq : ‖y - c‖ ^ 2 = ‖x - c‖ ^ 2 + 2 * ⟪x - c, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    rw [show y - c = (x - c) + (y - x) by abel, norm_add_sq_real]
  have hle : ‖y - c‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (y - c)]
  have h1 : 2 * ⟪x - c, y - x⟫_ℝ ≤ -(‖y - x‖ ^ 2) := by rw [hx] at hsq; linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (mul_pos two_pos hR).le)
  have hlhs : (2 * R)⁻¹ * (2 * ⟪x - c, y - x⟫_ℝ) = R⁻¹ * ⟪x - c, y - x⟫_ℝ := by
    field_simp [hR.ne']
  linarith

/-- Positive witness: every open Euclidean ball `ball c R` (`R > 0`, `n ≥ 1`) is a strictly convex
domain. -/
theorem isStrictlyConvexDomain_ball {n : ℕ} (hn : 0 < n) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) : IsStrictlyConvexDomain (ball c R) := by
  rw [isStrictlyConvexDomain_iff_inner_c1OutwardNormal_neg
    (isC1Domain_ball hn c hR) (convex_ball c R)]
  intro x hx y hy hyx
  have hpos : 0 < (2 * R)⁻¹ * ‖y - x‖ ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx)))
  linarith [inner_c1OutwardNormal_ball_le hn c hR hx hy]

/-- Negative witness: the open unit square `(0, 1)² ⊆ ℝ²` is not a strictly convex domain. -/
theorem not_isStrictlyConvexDomain_cube :
    ¬ IsStrictlyConvexDomain
      ({x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}
  intro hsc
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {z | ⟪e0, z⟫_ℝ = 1}
  have hQ_sub : ∀ z ∈ closure Q, z 0 ≤ 1 := fun z hz ↦
    (closure_minimal (s := Q) (t := {w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Icc (0 : ℝ) 1})
      (fun w hw ↦ Ioo_subset_Icc_self (hw 0))
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)) hz).2
  have hmem_cl : ∀ b ∈ Ioo (0 : ℝ) 1,
      (WithLp.toLp 2 ![1, b] : EuclideanSpace ℝ (Fin 2)) ∈ closure Q := fun b hb ↦ by
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ := min (ε / 2) (1 / 2); have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have ha' : 1 - δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith⟩
    refine ⟨WithLp.toLp 2 ![1 - δ, b], fun i ↦ by fin_cases i; exacts [ha', hb], ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 ![1, b] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![1 - δ, b]‖ ^ 2 = δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, abs_of_pos hδ]
    nlinarith [min_le_left (ε / 2) (1 / 2),
      norm_nonneg ((WithLp.toLp 2 ![1, b] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![1 - δ, b])]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 4]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3 / 4]
  have hp₁ : p₁ ∈ closure Q ∩ H :=
    ⟨hmem_cl (1 / 4) (by norm_num), by simp [H, e0, p₁, EuclideanSpace.inner_single_left]⟩
  have hp₂ : p₂ ∈ closure Q ∩ H :=
    ⟨hmem_cl (3 / 4) (by norm_num), by simp [H, e0, p₂, EuclideanSpace.inner_single_left]⟩
  have hH_supp : IsSupportingHyperplane (closure Q) H :=
    ⟨e0, 1, fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [e0] at this,
      rfl, fun z hz ↦ by rw [EuclideanSpace.inner_single_left]; simpa using hQ_sub z hz,
      ⟨p₁, hp₁⟩⟩
  obtain ⟨z₀, _, hz₀⟩ := hsc.2.2 H hH_supp
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
    ((hz₀ p₁ hp₁).trans (hz₀ p₂ hp₂).symm)
  simp [p₁, p₂] at hc; norm_num at hc

end SupportingHyperplanes

/-! ### Section 4: Geometric uniform convexity -/

section UniformlyConvex

variable {n : ℕ}

/-- A bounded `C¹` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is *geometrically uniformly convex* if there exists
`κ > 0` such that `⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ -κ * ‖y - x‖ ^ 2` for all
`x ∈ frontier Ω` and `y ∈ closure Ω`. -/
def IsUniformlyConvexC1Domain (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsC1Domain hn Ω ∧
    ∃ κ > 0, ∀ x ∈ frontier Ω, ∀ y ∈ closure Ω,
      ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ -κ * ‖y - x‖ ^ 2

/-- Unfolding equality for `TauCeti.PDE.IsUniformlyConvexC1Domain`. -/
theorem isUniformlyConvexC1Domain_def (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsUniformlyConvexC1Domain hn Ω =
      (IsC1Domain hn Ω ∧ ∃ κ > 0, ∀ x ∈ frontier Ω, ∀ y ∈ closure Ω,
        ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ -κ * ‖y - x‖ ^ 2) := by rw [IsUniformlyConvexC1Domain]

@[simp, grind =]
theorem isUniformlyConvexC1Domain_iff (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsUniformlyConvexC1Domain hn Ω ↔
      IsC1Domain hn Ω ∧ ∃ κ > 0, ∀ x ∈ frontier Ω, ∀ y ∈ closure Ω,
        ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ -κ * ‖y - x‖ ^ 2 := by rw [IsUniformlyConvexC1Domain]

/-- A bounded `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is *uniformly convex* if there exists `κ > 0`
such that `⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ -κ * ‖y - x‖ ^ 2` for all `x ∈ frontier Ω` and
`y ∈ closure Ω`. -/
def IsUniformlyConvexC11Domain (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsC11Domain hn Ω ∧
    ∃ κ > 0, ∀ x ∈ frontier Ω, ∀ y ∈ closure Ω,
      ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ -κ * ‖y - x‖ ^ 2

/-- Unfolding equality for `TauCeti.PDE.IsUniformlyConvexC11Domain`. -/
theorem isUniformlyConvexC11Domain_def (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsUniformlyConvexC11Domain hn Ω =
      (IsC11Domain hn Ω ∧ ∃ κ > 0, ∀ x ∈ frontier Ω, ∀ y ∈ closure Ω,
        ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ -κ * ‖y - x‖ ^ 2) := by rw [IsUniformlyConvexC11Domain]

@[simp, grind =]
theorem isUniformlyConvexC11Domain_iff (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsUniformlyConvexC11Domain hn Ω ↔
      IsC11Domain hn Ω ∧ ∃ κ > 0, ∀ x ∈ frontier Ω, ∀ y ∈ closure Ω,
        ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ -κ * ‖y - x‖ ^ 2 := by rw [IsUniformlyConvexC11Domain]

/-- Every uniformly convex `C^{1,1}` domain is a uniformly convex `C¹` domain. -/
theorem IsUniformlyConvexC11Domain.isUniformlyConvexC1Domain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexC11Domain hn Ω) :
    IsUniformlyConvexC1Domain hn Ω := ⟨hΩ.1.isC1Domain, hΩ.2⟩

/-- Positive witness: every open Euclidean ball `ball c R` (`R > 0`) is a uniformly convex
`C^{1,1}` domain. -/
theorem isUniformlyConvexC11Domain_ball (hn : 0 < n) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) : IsUniformlyConvexC11Domain hn (ball c R) :=
  ⟨isC11Domain_ball hn c hR, (2 * R)⁻¹, by positivity,
    fun _ hx _ hy ↦ inner_c1OutwardNormal_ball_le hn c hR hx hy⟩

/-- Negative witness: the empty set is not a uniformly convex `C¹` domain. -/
theorem not_isUniformlyConvexC1Domain_empty (hn : 0 < n) :
    ¬ IsUniformlyConvexC1Domain hn (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ not_isC1Domain_empty hn h.1

/-- Negative witness: the open unit square `(0, 1)² ⊆ ℝ²` is not a uniformly convex `C¹` domain. -/
theorem not_isUniformlyConvexC1Domain_cube :
    ¬ IsUniformlyConvexC1Domain (by omega : 0 < 2)
      ({x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}) := fun h ↦ by
  have hconv : Convex ℝ ({x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}) :=
    fun _ hx _ hy _ _ ha hb hab i ↦ convex_Ioo 0 1 (hx i) (hy i) ha hb hab
  refine not_isStrictlyConvexDomain_cube ((isStrictlyConvexDomain_iff_inner_c1OutwardNormal_neg
    h.1 hconv).mpr fun x hx y hy hyx ↦ ?_)
  rcases h.2 with ⟨κ, hκ, hbound⟩
  linarith [hbound x hx y hy, mul_pos hκ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx)))]

end UniformlyConvex

end TauCeti.PDE
