/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.EllipticPDE.DomainGeometry

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Plain `C²` Domains, Boundary Collars, and Local Tubular Diffeomorphisms

This module introduces the plain `C²` bounded open domain predicate `EllipticPDE.IsC2Domain`
(proving its equivalence with `TauCeti.PDE.IsC2AlphaDomain hn Ω 0`), interior boundary collars
`EllipticPDE.boundaryCollar` with basic distance properties, local `C¹` inward-normal tubular
coordinate maps `EllipticPDE.tubularMap` on standardized `C^{2,0}` boundary charts via the
inverse function theorem, and the inward-normal nearest-point ray identity
`EllipticPDE.eq_add_infDist_smul_inwardNormal`.

## Main declarations

* `EllipticPDE.IsC2Domain`, `EllipticPDE.isC2Domain_def`, `EllipticPDE.isC2Domain_iff`,
  `EllipticPDE.isC2Domain_iff_isC2AlphaDomain_zero`, `EllipticPDE.IsC2Domain.isC11Domain`,
  `EllipticPDE.IsC2Domain.interior_closure_eq`, `EllipticPDE.isC2Domain_ball`,
  `EllipticPDE.not_isC2Domain_empty`, `EllipticPDE.not_isC2Domain_univ`:
  plain `C²` bounded domains and their equivalence with `C^{2,0}` domains.
* `EllipticPDE.boundaryCollar`, `EllipticPDE.boundaryCollar_def`,
  `EllipticPDE.mem_boundaryCollar_iff`, `EllipticPDE.isOpen_boundaryCollar`,
  `EllipticPDE.boundaryCollar_subset`, `EllipticPDE.boundaryCollar_mono`,
  `EllipticPDE.continuous_infDist_frontier`,
  `EllipticPDE.infDist_frontier_eq_zero_of_mem_frontier`,
  `EllipticPDE.infDist_frontier_pos_of_mem_isOpen_isBounded`,
  `EllipticPDE.frontier_nonempty_of_isOpen_isBounded`:
  interior boundary collar neighborhoods and basic boundary distance properties.
* `EllipticPDE.zeroFirstCoord`, `EllipticPDE.chartInwardNormal`, `EllipticPDE.tubularMap`,
  `EllipticPDE.norm_chartInwardNormal`, `EllipticPDE.chartInwardNormal_eq_neg_c1OutwardNormal`,
  `EllipticPDE.contDiffOn_chartInwardNormal`, `EllipticPDE.contDiffOn_tubularMap`,
  `EllipticPDE.exists_tubular_local_diffeo`:
  local `C¹` tubular normal-coordinate diffeomorphisms on boundary charts.
* `EllipticPDE.eq_add_infDist_smul_inwardNormal`:
  first-order nearest-point orthogonality and inward-normal ray representation.
-/

public section

noncomputable section

namespace EllipticPDE

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Plain `C²` Domains and Equivalence with `C^{2,0}` Domains -/

section C2Domain

private lemma shrink_chart_to_balls
    {E : Type*} [NormedAddCommGroup E]
    {U V : Set E} {Φ Ψ : E → E} {x₀ : E} {r ρ : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hr : 0 < r) (hρ : 0 < ρ)
    (hsubU : ball x₀ r ⊆ U) (hsubV : ball (Φ x₀) ρ ⊆ V)
    (hΦc : ContinuousOn Φ U) (hΨc : ContinuousOn Ψ V)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V) :
    ∃ U' V' : Set E,
      IsOpen U' ∧ IsOpen V' ∧ x₀ ∈ U' ∧ U' ⊆ ball x₀ r ∧ V' ⊆ ball (Φ x₀) ρ ∧
      MapsTo Φ U' V' ∧ MapsTo Ψ V' U' ∧ LeftInvOn Ψ Φ U' ∧ RightInvOn Ψ Φ V' := by
  let U' : Set E := ball x₀ r ∩ Φ ⁻¹' ball (Φ x₀) ρ
  let V' : Set E := ball (Φ x₀) ρ ∩ Ψ ⁻¹' U'
  have hU'_open : IsOpen U' := by
    have heq : U' = ball x₀ r ∩ (U ∩ Φ ⁻¹' ball (Φ x₀) ρ) :=
      Subset.antisymm (fun _ hx ↦ ⟨hx.1, hsubU hx.1, hx.2⟩) (fun _ hx ↦ ⟨hx.1, hx.2.2⟩)
    rw [heq]
    exact isOpen_ball.inter (hΦc.isOpen_inter_preimage hU isOpen_ball)
  have hV'_open : IsOpen V' := by
    have heq : V' = ball (Φ x₀) ρ ∩ (V ∩ Ψ ⁻¹' U') :=
      Subset.antisymm (fun _ hy ↦ ⟨hy.1, hsubV hy.1, hy.2⟩) (fun _ hy ↦ ⟨hy.1, hy.2.2⟩)
    rw [heq]
    exact isOpen_ball.inter (hΨc.isOpen_inter_preimage hV hU'_open)
  refine ⟨U', V', hU'_open, hV'_open, ⟨mem_ball_self hr, mem_ball_self hρ⟩,
    inter_subset_left, inter_subset_left, ?_, fun _ hy ↦ hy.2,
    hL.mono (inter_subset_left.trans hsubU), hR.mono (inter_subset_left.trans hsubV)⟩
  intro x hx
  refine ⟨hx.2, ?_⟩
  simpa [Set.mem_preimage, hL (hsubU hx.1)] using hx

private lemma exists_holderOnWith_zero_iteratedFDeriv_two_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} {x : E} {r : ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (hsub : closedBall x r ⊆ s) :
    ∃ K : ℝ≥0, HolderOnWith K 0 (iteratedFDeriv ℝ 2 f) (ball x r) := by
  have hcont : ContinuousOn (iteratedFDeriv ℝ 2 f) (closedBall x r) :=
    ((hf.continuousOn_iteratedFDerivWithin le_rfl hs.uniqueDiffOn).congr fun y hy ↦
      (iteratedFDerivWithin_of_isOpen 2 hs hy).symm).mono hsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hcont
  set K : ℝ≥0 := (2 * max M 0).toNNReal
  refine ⟨K, fun y hy z hz ↦ ?_⟩
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  have hyM : ‖iteratedFDeriv ℝ 2 f y‖ ≤ max M 0 :=
    (hM y (ball_subset_closedBall hy)).trans (le_max_left M 0)
  have hzM : ‖iteratedFDeriv ℝ 2 f z‖ ≤ max M 0 :=
    (hM z (ball_subset_closedBall hz)).trans (le_max_left M 0)
  have hdist : dist (iteratedFDeriv ℝ 2 f y) (iteratedFDeriv ℝ 2 f z) ≤ (K : ℝ) := by
    rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    calc ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f z‖
        ≤ ‖iteratedFDeriv ℝ 2 f y‖ + ‖iteratedFDeriv ℝ 2 f z‖ := norm_sub_le _ _
      _ ≤ 2 * max M 0 := by linarith
  rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hdist

/-- A bounded nonempty open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is of class `C²` if every boundary point
`x₀ ∈ frontier Ω` admits a local `C²` boundary-flattening diffeomorphism `(Φ, Ψ)` between open
neighborhoods `U ∋ x₀` and `V` mapping `Ω ∩ U` onto `{y ∈ V | 0 < y₀}`. -/
def IsC2Domain {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
        ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩

/-- Unfolding equality for `EllipticPDE.IsC2Domain`. -/
theorem isC2Domain_def {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC2Domain hn Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
            (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
            IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
            LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
            ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
            ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩) := by
  rw [IsC2Domain]

/-- Logical equivalence characterization of `EllipticPDE.IsC2Domain`. -/
@[simp, grind =]
theorem isC2Domain_iff {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC2Domain hn Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
            (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
            IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
            LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
            ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
            ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩ := by
  rw [IsC2Domain]

/-- Every `C²` domain is open. -/
theorem IsC2Domain.isOpen {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2Domain hn Ω) : IsOpen Ω := hΩ.1

/-- Every `C²` domain is bounded. -/
theorem IsC2Domain.isBounded {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2Domain hn Ω) : Bornology.IsBounded Ω := hΩ.2.1

/-- Every `C²` domain is nonempty. -/
theorem IsC2Domain.nonempty {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2Domain hn Ω) : Ω.Nonempty := hΩ.2.2.1

/-- The closure of every `C²` domain is compact. -/
theorem IsC2Domain.isCompact_closure {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2Domain hn Ω) : IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure

/-- The frontier of every `C²` domain is compact. -/
theorem IsC2Domain.isCompact_frontier {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2Domain hn Ω) : IsCompact (frontier Ω) :=
  hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- A bounded open domain is of class `C²` if and only if it is of class `C^{2,0}`. -/
theorem isC2Domain_iff_isC2AlphaDomain_zero {n : ℕ} (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC2Domain hn Ω ↔ TauCeti.PDE.IsC2AlphaDomain hn Ω 0 := by
  rw [isC2Domain_iff, TauCeti.PDE.isC2AlphaDomain_iff]
  constructor
  · rintro ⟨hopen, hbdd, hne, hcharts⟩
    refine ⟨hopen, hbdd, hne, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, _, hL, hR, hΦcd, hΨcd, hchart⟩ := hcharts x₀ hx₀
    obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.isOpen_iff.mp hV (Φ x₀) (hΦUV hx₀U)
    have hcU : closedBall x₀ (δ₁ / 2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hδ₁)).trans hB₁
    have hcV : closedBall (Φ x₀) (δ₂ / 2) ⊆ V :=
      (closedBall_subset_ball (half_lt_self hδ₂)).trans hB₂
    obtain ⟨K₁, hK₁⟩ := exists_holderOnWith_zero_iteratedFDeriv_two_ball hU hΦcd hcU
    obtain ⟨K₂, hK₂⟩ := exists_holderOnWith_zero_iteratedFDeriv_two_ball hV hΨcd hcV
    obtain ⟨U', V', hU', hV', hx₀U', hU'sub, hV'sub, hΦ', hΨ', hL', hR'⟩ :=
      shrink_chart_to_balls hU hV (half_pos hδ₁) (half_pos hδ₂)
        (ball_subset_closedBall.trans hcU) (ball_subset_closedBall.trans hcV)
        hΦcd.continuousOn hΨcd.continuousOn hL hR
    refine ⟨U', V', Φ, Ψ, max K₁ K₂, hU', hV', hx₀U', hΦ', hΨ', hL', hR',
      hΦcd.mono (hU'sub.trans (ball_subset_closedBall.trans hcU)),
      hΨcd.mono (hV'sub.trans (ball_subset_closedBall.trans hcV)),
      (hK₁.mono hU'sub).mono_const (le_max_left K₁ K₂),
      (hK₂.mono hV'sub).mono_const (le_max_right K₁ K₂),
      fun x hx ↦ hchart x (hcU (ball_subset_closedBall (hU'sub hx)))⟩
  · rintro ⟨hopen, hbdd, hne, hcharts⟩
    refine ⟨hopen, hbdd, hne, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨U, V, Φ, Ψ, _, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, _, _, hchart⟩ :=
      hcharts x₀ hx₀
    exact ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩

/-- Every `C²` domain is a `C^{1,1}` domain. -/
theorem IsC2Domain.isC11Domain {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2Domain hn Ω) : TauCeti.PDE.IsC11Domain hn Ω :=
  ((isC2Domain_iff_isC2AlphaDomain_zero hn Ω).mp hΩ).isC11Domain

/-- Every `C²` domain is regular open: `interior (closure Ω) = Ω`. -/
theorem IsC2Domain.interior_closure_eq {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2Domain hn Ω) : interior (closure Ω) = Ω :=
  hΩ.isC11Domain.interior_closure_eq

/-- Every open Euclidean ball of positive radius in `ℝⁿ` (`n ≥ 1`) is a `C²` domain. -/
theorem isC2Domain_ball {n : ℕ} (hn : 0 < n) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) : IsC2Domain hn (ball c R) :=
  (isC2Domain_iff_isC2AlphaDomain_zero hn (ball c R)).mpr
    (TauCeti.PDE.isC2AlphaDomain_ball hn c hR zero_le_one)

/-- The empty set is not a `C²` domain. -/
theorem not_isC2Domain_empty {n : ℕ} (hn : 0 < n) :
    ¬ IsC2Domain hn (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ by simpa using h.nonempty

/-- The whole space `ℝⁿ` (`n ≥ 1`) is unbounded and hence not a `C²` domain. -/
theorem not_isC2Domain_univ {n : ℕ} (hn : 0 < n) :
    ¬ IsC2Domain hn (univ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ TauCeti.PDE.not_isC2AlphaDomain_univ hn 0
    ((isC2Domain_iff_isC2AlphaDomain_zero hn univ).mp h)

end C2Domain

/-! ### Section 2: Boundary Collar Neighborhoods and Basic Distance Properties -/

section BoundaryCollar

/-- The interior `δ`-boundary collar `{x ∈ Ω | infDist x (frontier Ω) < δ}` of a set `Ω`. -/
def boundaryCollar {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (δ : ℝ) : Set E :=
  {x ∈ Ω | Metric.infDist x (frontier Ω) < δ}

/-- Unfolding equality for `EllipticPDE.boundaryCollar`. -/
theorem boundaryCollar_def {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (δ : ℝ) :
    boundaryCollar Ω δ = {x ∈ Ω | Metric.infDist x (frontier Ω) < δ} := by
  rw [boundaryCollar]

/-- Membership characterization of `EllipticPDE.boundaryCollar`. -/
@[simp, grind =]
theorem mem_boundaryCollar_iff {E : Type*} [PseudoMetricSpace E] {Ω : Set E} {δ : ℝ} {x : E} :
    x ∈ boundaryCollar Ω δ ↔ x ∈ Ω ∧ Metric.infDist x (frontier Ω) < δ :=
  Iff.rfl

/-- Every interior boundary collar of `Ω` is contained in `Ω`. -/
theorem boundaryCollar_subset {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (δ : ℝ) :
    boundaryCollar Ω δ ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `boundaryCollar Ω δ` in the collar width `δ`. -/
theorem boundaryCollar_mono {E : Type*} [PseudoMetricSpace E] {Ω : Set E} {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : boundaryCollar Ω δ₁ ⊆ boundaryCollar Ω δ₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans_le hδ⟩

/-- The distance function `x ↦ Metric.infDist x (frontier Ω)` is continuous. -/
theorem continuous_infDist_frontier {E : Type*} [PseudoMetricSpace E] (Ω : Set E) :
    Continuous (fun x : E ↦ Metric.infDist x (frontier Ω)) :=
  Metric.continuous_infDist_pt (frontier Ω)

/-- The interior `δ`-boundary collar of an open set is open. -/
theorem isOpen_boundaryCollar {E : Type*} [PseudoMetricSpace E] {Ω : Set E}
    (hΩ : IsOpen Ω) (δ : ℝ) : IsOpen (boundaryCollar Ω δ) :=
  hΩ.inter (isOpen_lt (continuous_infDist_frontier Ω) continuous_const)

/-- The distance to `frontier Ω` vanishes at every point of `frontier Ω`. -/
theorem infDist_frontier_eq_zero_of_mem_frontier {E : Type*} [PseudoMetricSpace E]
    {Ω : Set E} {x : E} (hx : x ∈ frontier Ω) :
    Metric.infDist x (frontier Ω) = 0 :=
  Metric.infDist_zero_of_mem hx

/-- Every nonempty bounded open subset of a nontrivial real normed space has nonempty frontier. -/
theorem frontier_nonempty_of_isOpen_isBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {Ω : Set E} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    (frontier Ω).Nonempty := by
  by_contra hfr_e
  rw [not_nonempty_iff_eq_empty] at hfr_e
  have hcl : IsClosed Ω := closure_subset_iff_isClosed.mp fun x hx ↦ by
    by_contra hxΩ
    have hxfr : x ∈ frontier Ω := by rw [frontier, hopen.interior_eq]; exact ⟨hx, hxΩ⟩
    rw [hfr_e] at hxfr
    exact hxfr
  have huniv : Ω = univ := IsClopen.eq_univ ⟨hcl, hopen⟩ hne
  rw [huniv] at hbdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hle := hR (((|R| + 1) / ‖v‖) • v) (mem_univ _)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne'] at hle
  linarith [le_abs_self R]

/-- At every point of a bounded open set `Ω` in a nontrivial real normed space, the distance to
`frontier Ω` is strictly positive. -/
theorem infDist_frontier_pos_of_mem_isOpen_isBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {Ω : Set E} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {x : E} (hx : x ∈ Ω) :
    0 < Metric.infDist x (frontier Ω) := by
  have hne : (frontier Ω).Nonempty := frontier_nonempty_of_isOpen_isBounded hopen hbdd ⟨x, hx⟩
  refine (isClosed_frontier.notMem_iff_infDist_pos hne).mp ?_
  intro hfr
  have hnot := hfr.2
  rw [hopen.interior_eq] at hnot
  exact hnot hx

end BoundaryCollar

/-! ### Section 3: Local Tubular Coordinates and Nearest-Point Normal Ray -/

section TubularCoordinates

private def coord0CLM {n : ℕ} (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

private lemma coord0CLM_apply {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    coord0CLM hn y = y ⟨0, hn⟩ := rfl

/-- Orthogonal projection `y ↦ y - y₀ e₀` onto the hyperplane `{y | y₀ = 0}` in `ℝⁿ` (`n ≥ 1`). -/
def zeroFirstCoord {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
    (coord0CLM hn).smulRight (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))

/-- Evaluation formula for `EllipticPDE.zeroFirstCoord`. -/
theorem zeroFirstCoord_apply {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    zeroFirstCoord hn y = y - (y ⟨0, hn⟩) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) := by
  rw [zeroFirstCoord]
  rfl

/-- The zeroth coordinate of `zeroFirstCoord hn y` always vanishes. -/
@[simp, grind =]
theorem zeroFirstCoord_apply_zero {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    zeroFirstCoord hn y ⟨0, hn⟩ = 0 := by
  simp [zeroFirstCoord, coord0CLM_apply]

/-- `zeroFirstCoord hn` fixes every vector whose zeroth coordinate vanishes. -/
theorem zeroFirstCoord_of_apply_zero {n : ℕ} (hn : 0 < n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ⟨0, hn⟩ = 0) : zeroFirstCoord hn y = y := by
  simp [zeroFirstCoord, coord0CLM_apply, hy]

/-- `zeroFirstCoord hn` annihilates the zeroth standard basis vector. -/
@[simp]
theorem zeroFirstCoord_single_zero {n : ℕ} (hn : 0 < n) :
    zeroFirstCoord hn (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) = 0 := by
  simp [zeroFirstCoord, coord0CLM_apply]

/-- `zeroFirstCoord hn` is nonexpansive: `‖zeroFirstCoord hn y‖ ≤ ‖y‖`. -/
theorem norm_zeroFirstCoord_le {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    ‖zeroFirstCoord hn y‖ ≤ ‖y‖ := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hsum : zeroFirstCoord hn y + (y ⟨0, hn⟩) • e₀ = y := by
    simp [zeroFirstCoord, coord0CLM_apply, e₀]
  have horth : ⟪zeroFirstCoord hn y, (y ⟨0, hn⟩) • e₀⟫_ℝ = 0 := by
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp [zeroFirstCoord_apply_zero]
  have hsq : ‖zeroFirstCoord hn y + (y ⟨0, hn⟩) • e₀‖ ^ 2 =
      ‖zeroFirstCoord hn y‖ ^ 2 + ‖(y ⟨0, hn⟩) • e₀‖ ^ 2 := by
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  rw [hsum] at hsq
  nlinarith [norm_nonneg y, norm_nonneg (zeroFirstCoord hn y), sq_nonneg ‖(y ⟨0, hn⟩) • e₀‖]

/-- `zeroFirstCoord hn` maps every open ball centered at `0` into itself. -/
theorem zeroFirstCoord_mapsTo_ball {n : ℕ} (hn : 0 < n) (r : ℝ) :
    MapsTo (zeroFirstCoord hn) (ball (0 : EuclideanSpace ℝ (Fin n)) r) (ball 0 r) := fun y hy ↦ by
  rw [mem_ball, dist_zero_right] at hy ⊢
  exact (norm_zeroFirstCoord_le hn y).trans_lt hy

/-- Local inward unit normal field `‖∇(Φ₀)‖⁻¹ • ∇(Φ₀)` associated with a `C^{2,0}` boundary
chart `c`. -/
def chartInwardNormal {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (c : TauCeti.PDE.C2AlphaChart hn Ω 0)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖∇ (fun w ↦ c.Φ w ⟨0, hn⟩) z‖⁻¹ • ∇ (fun w ↦ c.Φ w ⟨0, hn⟩) z

/-- Unfolding equality for `EllipticPDE.chartInwardNormal`. -/
theorem chartInwardNormal_def {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (c : TauCeti.PDE.C2AlphaChart hn Ω 0)
    (z : EuclideanSpace ℝ (Fin n)) :
    chartInwardNormal c z =
      ‖∇ (fun w ↦ c.Φ w ⟨0, hn⟩) z‖⁻¹ • ∇ (fun w ↦ c.Φ w ⟨0, hn⟩) z := by
  rw [chartInwardNormal]

/-- Local normal-coordinate tubular map `y ↦ Ψ(zeroFirstCoord y) + y₀ • N_c(Ψ(zeroFirstCoord y))`
on a standardized `C^{2,0}` boundary chart `c`. -/
def tubularMap {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (c : TauCeti.PDE.C2AlphaChart hn Ω 0)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  c.Ψ (zeroFirstCoord hn y) + (y ⟨0, hn⟩) • chartInwardNormal c (c.Ψ (zeroFirstCoord hn y))

/-- Evaluation formula for `EllipticPDE.tubularMap`. -/
theorem tubularMap_apply {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (c : TauCeti.PDE.C2AlphaChart hn Ω 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    tubularMap c y =
      c.Ψ (zeroFirstCoord hn y) +
        (y ⟨0, hn⟩) • chartInwardNormal c (c.Ψ (zeroFirstCoord hn y)) := by
  rw [tubularMap]

private lemma chart_fderiv_inv_and_grad_ne_zero {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (c : TauCeti.PDE.C2AlphaChart hn Ω 0)
    {z : EuclideanSpace ℝ (Fin n)} (hzU : z ∈ c.U) :
    (fderiv ℝ c.Ψ (c.Φ z)).comp (fderiv ℝ c.Φ z) = ContinuousLinearMap.id ℝ _ ∧
    (fderiv ℝ c.Φ z).comp (fderiv ℝ c.Ψ (c.Φ z)) = ContinuousLinearMap.id ℝ _ ∧
    ∇ (fun w ↦ c.Φ w ⟨0, hn⟩) z ≠ 0 := by
  have hΦ := ((c.hΦ_cd.contDiffAt (c.hU.mem_nhds hzU)).differentiableAt two_ne_zero).hasFDerivAt
  have hΨ := ((c.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds (c.hΦ_maps hzU))).differentiableAt
    two_ne_zero).hasFDerivAt
  have hcomp1 : (fderiv ℝ c.Ψ (c.Φ z)).comp (fderiv ℝ c.Φ z) = ContinuousLinearMap.id ℝ _ :=
    ((hΨ.comp z hΦ).congr_of_eventuallyEq
      (Eventually.mono (c.hU.mem_nhds hzU) fun w hw ↦ (c.hLeft hw).symm)).unique
      (hasFDerivAt_id z)
  have hcomp2 : (fderiv ℝ c.Φ z).comp (fderiv ℝ c.Ψ (c.Φ z)) = ContinuousLinearMap.id ℝ _ := by
    have hΦ' : HasFDerivAt c.Φ (fderiv ℝ c.Φ (c.Ψ (c.Φ z))) (c.Ψ (c.Φ z)) := by
      rwa [c.hLeft hzU]
    have h := ((hΦ'.comp (c.Φ z) hΨ).congr_of_eventuallyEq
      (Eventually.mono (isOpen_ball.mem_nhds (c.hΦ_maps hzU)) fun y hy ↦ (c.hRight hy).symm))
      |>.unique (hasFDerivAt_id (c.Φ z))
    rwa [c.hLeft hzU] at h
  refine ⟨hcomp1, hcomp2, fun hgrad0 ↦ zero_ne_one (α := ℝ) ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have h0 : HasFDerivAt (fun w ↦ c.Φ w ⟨0, hn⟩) ((coord0CLM hn).comp (fderiv ℝ c.Φ z)) z :=
    (coord0CLM hn).hasFDerivAt.comp z hΦ
  have hinner : ⟪∇ (fun w ↦ c.Φ w ⟨0, hn⟩) z, fderiv ℝ c.Ψ (c.Φ z) e₀⟫_ℝ = 1 := by
    rw [gradient, InnerProductSpace.toDual_symm_apply, h0.fderiv, ContinuousLinearMap.comp_apply]
    have hv : fderiv ℝ c.Φ z (fderiv ℝ c.Ψ (c.Φ z) e₀) = e₀ := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T e₀) hcomp2
    rw [hv]
    change e₀ ⟨0, hn⟩ = 1
    simp [e₀]
  rwa [hgrad0, inner_zero_left] at hinner

/-- The local inward normal field `chartInwardNormal c` has unit norm everywhere on `c.U`. -/
theorem norm_chartInwardNormal {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (c : TauCeti.PDE.C2AlphaChart hn Ω 0)
    {z : EuclideanSpace ℝ (Fin n)} (hzU : z ∈ c.U) :
    ‖chartInwardNormal c z‖ = 1 := by
  have hne : ‖∇ (fun w ↦ c.Φ w ⟨0, hn⟩) z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (chart_fderiv_inv_and_grad_ne_zero c hzU).2.2
  simp [chartInwardNormal, norm_smul, inv_mul_cancel₀ hne]

/-- At boundary points inside `c.U`, `chartInwardNormal c` equals the negative canonical outward
unit normal `-c1OutwardNormal hn Ω`. -/
theorem chartInwardNormal_eq_neg_c1OutwardNormal {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (c : TauCeti.PDE.C2AlphaChart hn Ω 0)
    {z : EuclideanSpace ℝ (Fin n)} (hzU : z ∈ c.U) (hzf : z ∈ frontier Ω) :
    chartInwardNormal c z = -TauCeti.PDE.c1OutwardNormal hn Ω z := by
  have h := TauCeti.PDE.c1OutwardNormal_eq_of_chart hΩ c.hU isOpen_ball c.hΦ_maps c.hΨ_maps
    c.hLeft c.hRight (c.hΦ_cd.of_le (by norm_num)) (c.hΨ_cd.of_le (by norm_num)) c.hmem hzU hzf
  rw [h, neg_neg]
  rfl

/-- The local inward unit normal field `chartInwardNormal c` is `C¹` on `c.U`. -/
theorem contDiffOn_chartInwardNormal {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (c : TauCeti.PDE.C2AlphaChart hn Ω 0) :
    ContDiffOn ℝ 1 (chartInwardNormal c) c.U := by
  rw [c.hU.contDiffOn_iff]
  intro z hz
  have hf : ContDiffAt ℝ 2 (fun w ↦ c.Φ w ⟨0, hn⟩) z :=
    (coord0CLM hn).contDiff.contDiffAt.comp z (c.hΦ_cd.contDiffAt (c.hU.mem_nhds hz))
  have hg : ContDiffAt ℝ 1 (∇ (fun w ↦ c.Φ w ⟨0, hn⟩)) z :=
    hf.gradient_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hne : ∇ (fun w ↦ c.Φ w ⟨0, hn⟩) z ≠ 0 :=
    (chart_fderiv_inv_and_grad_ne_zero c hz).2.2
  exact ((hg.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hg

/-- The local tubular map `tubularMap c` is `C¹` on `ball 0 (2 * c.ρ)`. -/
theorem contDiffOn_tubularMap {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (c : TauCeti.PDE.C2AlphaChart hn Ω 0) :
    ContDiffOn ℝ 1 (tubularMap c) (ball 0 (2 * c.ρ)) := by
  have hΨ1 : ContDiffOn ℝ 1 (fun y ↦ c.Ψ (zeroFirstCoord hn y)) (ball 0 (2 * c.ρ)) :=
    (c.hΨ_cd.of_le (by norm_num)).comp (zeroFirstCoord hn).contDiff.contDiffOn
      (zeroFirstCoord_mapsTo_ball hn (2 * c.ρ))
  have hN1 : ContDiffOn ℝ 1 (fun y ↦ chartInwardNormal c (c.Ψ (zeroFirstCoord hn y)))
      (ball 0 (2 * c.ρ)) :=
    (contDiffOn_chartInwardNormal c).comp hΨ1 fun y hy ↦
      c.hΨ_maps (zeroFirstCoord_mapsTo_ball hn (2 * c.ρ) hy)
  exact hΨ1.add ((coord0CLM hn).contDiff.contDiffOn.smul hN1)

/-- Local `C¹` inverse function theorem for `tubularMap c` at `0`: there exist an
`OpenPartialHomeomorph` `e` with `e = tubularMap c` and a radius `r ∈ (0, c.ρ]` such that
`ball 0 r ⊆ e.source` and `e.symm` is `C¹` on `e '' ball 0 r`. -/
theorem exists_tubular_local_diffeo {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (c : TauCeti.PDE.C2AlphaChart hn Ω 0) :
    ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
      (r : ℝ),
      0 < r ∧ r ≤ c.ρ ∧ ball 0 r ⊆ e.source ∧
      (∀ y, e y = tubularMap c y) ∧
      ContDiffOn ℝ 1 e.symm (e '' ball 0 r) := by
  have h0b : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * c.ρ) :=
    mem_ball_self (by linarith [c.hρ])
  have hT_cd : ContDiffAt ℝ 1 (tubularMap c) 0 :=
    (contDiffOn_tubularMap c).contDiffAt (isOpen_ball.mem_nhds h0b)
  have hA : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ c.Ψ (zeroFirstCoord hn y))
      ((fderiv ℝ c.Ψ 0).comp (zeroFirstCoord hn)) 0 := by
    have hΨd : HasFDerivAt c.Ψ (fderiv ℝ c.Ψ 0) (zeroFirstCoord hn 0) := by
      rw [map_zero]
      exact ((c.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds h0b)).differentiableAt
        two_ne_zero).hasFDerivAt
    exact hΨd.comp (0 : EuclideanSpace ℝ (Fin n)) (zeroFirstCoord hn).hasFDerivAt
  have hB_diff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin n) ↦ chartInwardNormal c (c.Ψ (zeroFirstCoord hn y))) 0 := by
    have hN0 : DifferentiableAt ℝ (chartInwardNormal c) (c.Ψ (zeroFirstCoord hn 0)) := by
      rw [map_zero, c.hΨ0]
      exact ((contDiffOn_chartInwardNormal c).contDiffAt
        (c.hU.mem_nhds c.hx₀U)).differentiableAt one_ne_zero
    exact DifferentiableAt.comp (0 : EuclideanSpace ℝ (Fin n))
      (g := chartInwardNormal c) (f := fun y ↦ c.Ψ (zeroFirstCoord hn y)) hN0 hA.differentiableAt
  have hS : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (y ⟨0, hn⟩) • chartInwardNormal c (c.Ψ (zeroFirstCoord hn y)))
      ((coord0CLM hn).smulRight (chartInwardNormal c c.x₀)) 0 := by
    have hsmul := ((coord0CLM hn).hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin n)))).smul
      hB_diff.hasFDerivAt
    have hL_eq : (coord0CLM hn 0) •
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
          chartInwardNormal c (c.Ψ (zeroFirstCoord hn y))) 0 +
        (coord0CLM hn).smulRight (chartInwardNormal c (c.Ψ (zeroFirstCoord hn 0))) =
        (coord0CLM hn).smulRight (chartInwardNormal c c.x₀) := by
      ext v
      simp [c.hΨ0]
    rw [hL_eq] at hsmul
    exact hsmul
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (fderiv ℝ c.Ψ 0).comp (zeroFirstCoord hn) +
      (coord0CLM hn).smulRight (chartInwardNormal c c.x₀)
  have hTL : HasFDerivAt (tubularMap c) L 0 := hA.add hS
  have hL_inj : Function.Injective L := by
    intro v₁ v₂ hv
    have hdiff : L (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    set v := v₁ - v₂
    have hcomp := chart_fderiv_inv_and_grad_ne_zero c c.hx₀U
    rw [c.hΦx₀] at hcomp
    have hΦd : HasFDerivAt (fun w ↦ c.Φ w ⟨0, hn⟩)
        ((coord0CLM hn).comp (fderiv ℝ c.Φ c.x₀)) c.x₀ :=
      (coord0CLM hn).hasFDerivAt.comp c.x₀
        ((c.hΦ_cd.contDiffAt (c.hU.mem_nhds c.hx₀U)).differentiableAt two_ne_zero).hasFDerivAt
    have hterm1 : (coord0CLM hn)
        (fderiv ℝ c.Φ c.x₀ (fderiv ℝ c.Ψ 0 (zeroFirstCoord hn v))) = 0 := by
      have h1 :
          fderiv ℝ c.Φ c.x₀ (fderiv ℝ c.Ψ 0 (zeroFirstCoord hn v)) = zeroFirstCoord hn v := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun T ↦ T (zeroFirstCoord hn v)) hcomp.2.1
      rw [h1, coord0CLM_apply, zeroFirstCoord_apply_zero]
    have hterm2 : (coord0CLM hn) (fderiv ℝ c.Φ c.x₀ ((v ⟨0, hn⟩) • chartInwardNormal c c.x₀)) =
        v ⟨0, hn⟩ * ‖∇ (fun w ↦ c.Φ w ⟨0, hn⟩) c.x₀‖ := by
      have happ : ((coord0CLM hn).comp (fderiv ℝ c.Φ c.x₀))
          ((v ⟨0, hn⟩) • chartInwardNormal c c.x₀) =
          ⟪∇ (fun w ↦ c.Φ w ⟨0, hn⟩) c.x₀, (v ⟨0, hn⟩) • chartInwardNormal c c.x₀⟫_ℝ := by
        rw [← hΦd.fderiv, ← inner_gradient_left]
      change ((coord0CLM hn).comp (fderiv ℝ c.Φ c.x₀))
        ((v ⟨0, hn⟩) • chartInwardNormal c c.x₀) = _
      rw [happ, chartInwardNormal, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hne : ‖∇ (fun w ↦ c.Φ w ⟨0, hn⟩) c.x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hcomp.2.2
      field_simp [hne]
    have hzero : (coord0CLM hn) (fderiv ℝ c.Φ c.x₀ (L v)) = 0 := by
      rw [hdiff, map_zero, map_zero]
    have hLexpand : L v =
        fderiv ℝ c.Ψ 0 (zeroFirstCoord hn v) + (v ⟨0, hn⟩) • chartInwardNormal c c.x₀ := rfl
    rw [hLexpand, map_add, map_add, hterm1, zero_add, hterm2] at hzero
    have hv0 : v ⟨0, hn⟩ = 0 :=
      (mul_eq_zero.mp hzero).resolve_right (norm_ne_zero_iff.mpr hcomp.2.2)
    have hLv : fderiv ℝ c.Ψ 0 v = 0 := by
      rw [hLexpand, hv0, zero_smul, add_zero, zeroFirstCoord_of_apply_zero hn hv0] at hdiff
      exact hdiff
    have hv_zero : v = 0 := by
      have h1 : fderiv ℝ c.Φ c.x₀ (fderiv ℝ c.Ψ 0 v) = v := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T v) hcomp.2.1
      rw [← h1, hLv, map_zero]
    exact sub_eq_zero.mp hv_zero
  let eL_lin : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofInjectiveEndo L.toLinearMap hL_inj
  let eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.equivOfInverse L eL_lin.symm.toLinearMap.toContinuousLinearMap
      eL_lin.left_inv eL_lin.right_inv
  have hTeL : HasFDerivAt (tubularMap c) (eL : EuclideanSpace ℝ (Fin n) →L[ℝ] _) 0 := hTL
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    hT_cd.toOpenPartialHomeomorph (tubularMap c) hTeL one_ne_zero
  have hsymm_cd : ContDiffAt ℝ 1 e.symm (tubularMap c 0) :=
    hT_cd.to_localInverse hTeL one_ne_zero
  obtain ⟨W₀, hW₀_nhds, hW₀_cd⟩ := hsymm_cd.contDiffOn le_rfl (by simp)
  have h0_nhds : e.source ∩ ball (0 : EuclideanSpace ℝ (Fin n)) c.ρ ∩ (tubularMap c) ⁻¹' W₀ ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
    Filter.inter_mem
      (Filter.inter_mem (e.open_source.mem_nhds (hT_cd.mem_toOpenPartialHomeomorph_source hTeL
        one_ne_zero)) (isOpen_ball.mem_nhds (mem_ball_self c.hρ)))
      (hT_cd.continuousAt.preimage_mem_nhds hW₀_nhds)
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp h0_nhds
  set r' : ℝ := min r c.ρ
  have hr' : 0 < r' := lt_min hr c.hρ
  have hr'_sub : ball (0 : EuclideanSpace ℝ (Fin n)) r' ⊆
      e.source ∩ ball (0 : EuclideanSpace ℝ (Fin n)) c.ρ ∩ (tubularMap c) ⁻¹' W₀ :=
    (ball_subset_ball (min_le_left r c.ρ)).trans hr_sub
  refine ⟨e, r', hr', min_le_right r c.ρ,
    hr'_sub.trans (inter_subset_left.trans inter_subset_left), fun _ ↦ rfl, ?_⟩
  refine hW₀_cd.mono ?_
  rintro w ⟨y, hy, rfl⟩
  exact (hr'_sub hy).2

private lemma eq_or_eq_neg_of_unit_orth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (horth : ∀ τ : E, ⟪τ, v⟫_ℝ = 0 → ⟪u, τ⟫_ℝ = 0) :
    u = v ∨ u = -v := by
  have hτu : ⟪u, u - ⟪u, v⟫_ℝ • v⟫_ℝ = 0 := horth _ (by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; ring)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at hτu
  rcases mul_eq_zero.mp (by nlinarith : (⟪u, v⟫_ℝ - 1) * (⟪u, v⟫_ℝ + 1) = 0) with h1 | hm1
  · left
    exact sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_sub_sq_real, hu, hv]; linarith
  · right
    exact eq_neg_of_add_eq_zero_left <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_add_sq_real, hu, hv]; linarith

/-- Every nearest boundary point `p ∈ frontier Ω` to an interior point `x ∈ Ω` of a `C^{2,0}`
domain lies on the inward normal ray from `p`:
`x = p + Metric.infDist x (frontier Ω) • (-TauCeti.PDE.c1OutwardNormal hn Ω p)`. -/
theorem eq_add_infDist_smul_inwardNormal {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsC2AlphaDomain hn Ω 0)
    {x p : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hp : p ∈ frontier Ω)
    (hdist : Metric.infDist x (frontier Ω) = dist x p) :
    x = p + Metric.infDist x (frontier Ω) • (-TauCeti.PDE.c1OutwardNormal hn Ω p) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hd_pos : 0 < Metric.infDist x (frontier Ω) :=
    infDist_frontier_pos_of_mem_isOpen_isBounded hΩ.isOpen hΩ.isBounded hx
  have hnorm_xp : ‖x - p‖ = Metric.infDist x (frontier Ω) := by
    rw [hdist, dist_eq_norm]
  have hxp_ne : x - p ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_xp
    linarith
  obtain ⟨c, hcx₀⟩ := TauCeti.PDE.exists_c2AlphaChart hΩ hp
  have hpU : p ∈ c.U := hcx₀ ▸ c.hx₀U
  have hN_eq : chartInwardNormal c p = -TauCeti.PDE.c1OutwardNormal hn Ω p :=
    chartInwardNormal_eq_neg_c1OutwardNormal hΩ.isOpen c hpU hp
  let N : EuclideanSpace ℝ (Fin n) := chartInwardNormal c p
  let u : EuclideanSpace ℝ (Fin n) := ‖x - p‖⁻¹ • (x - p)
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxp_ne)]
  have hN_norm : ‖N‖ = 1 := norm_chartInwardNormal c hpU
  have horth : ∀ τ : EuclideanSpace ℝ (Fin n), ⟪τ, N⟫_ℝ = 0 → ⟪u, τ⟫_ℝ = 0 := fun τ hτ ↦ by
    have hg_ne : ∇ (fun w ↦ c.Φ w ⟨0, hn⟩) p ≠ 0 :=
      (chart_fderiv_inv_and_grad_ne_zero c hpU).2.2
    have hτg : ⟪∇ (fun w ↦ c.Φ w ⟨0, hn⟩) p, τ⟫_ℝ = 0 := by
      have hg_eq : ∇ (fun w ↦ c.Φ w ⟨0, hn⟩) p = ‖∇ (fun w ↦ c.Φ w ⟨0, hn⟩) p‖ • N := by
        simp [N, chartInwardNormal, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg_ne)]
      rw [hg_eq, real_inner_smul_left, real_inner_comm, hτ, mul_zero]
    let y₀ : EuclideanSpace ℝ (Fin n) := c.Φ p
    let w : EuclideanSpace ℝ (Fin n) := fderiv ℝ c.Φ p τ
    have hy₀_ball : y₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * c.ρ) := c.hΦ_maps hpU
    have hy₀0 : y₀ ⟨0, hn⟩ = 0 := (c.mem_frontier_iff_Φ_eq_zero hΩ.isOpen hpU).mp hp
    have hw0 : w ⟨0, hn⟩ = 0 := by
      have hΦ0 : HasFDerivAt (fun z ↦ c.Φ z ⟨0, hn⟩) ((coord0CLM hn).comp (fderiv ℝ c.Φ p)) p :=
        (coord0CLM hn).hasFDerivAt.comp p
          ((c.hΦ_cd.contDiffAt (c.hU.mem_nhds hpU)).differentiableAt two_ne_zero).hasFDerivAt
      change ((coord0CLM hn).comp (fderiv ℝ c.Φ p)) τ = 0
      rwa [← hΦ0.fderiv, ← inner_gradient_left]
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ c.Ψ (y₀ + t • w)
    have hγ0 : γ 0 = p := by simp [γ, y₀, c.hLeft hpU]
    have hline : HasDerivAt (fun t : ℝ ↦ y₀ + t • w) w 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y₀).congr_deriv (one_smul ℝ w)
    have hΨd : HasFDerivAt c.Ψ (fderiv ℝ c.Ψ y₀) (y₀ + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact ((c.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hy₀_ball)).differentiableAt
        two_ne_zero).hasFDerivAt
    have hγd : HasDerivAt γ τ 0 := by
      have hcomp := (chart_fderiv_inv_and_grad_ne_zero c hpU).1
      refine (hΨd.comp_hasDerivAt 0 hline).congr_deriv ?_
      simpa [w, y₀, ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T τ) hcomp
    have hγ_fr : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω := by
      filter_upwards [hline.continuousAt.preimage_mem_nhds
        (by simpa [y₀] using isOpen_ball.mem_nhds hy₀_ball)] with t ht
      rw [c.mem_frontier_iff_eq_zero hΩ.isOpen ht]
      change y₀ ⟨0, hn⟩ + t * w ⟨0, hn⟩ = 0
      rw [hy₀0, hw0, mul_zero, add_zero]
    have hmin : IsLocalMin (fun t : ℝ ↦ ‖γ t - x‖ ^ 2) 0 := by
      filter_upwards [hγ_fr] with t ht
      have hle : ‖x - p‖ ≤ ‖x - γ t‖ := by
        rw [hnorm_xp, ← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem ht
      have hsq : ‖γ 0 - x‖ ^ 2 ≤ ‖γ t - x‖ ^ 2 := by
        rw [hγ0, norm_sub_rev p x, norm_sub_rev (γ t) x]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      exact hsq
    have hderiv_sq : HasDerivAt (fun t : ℝ ↦ ‖γ t - x‖ ^ 2) (2 * ⟪p - x, τ⟫_ℝ) 0 := by
      have hg' := (TauCeti.hasGradientAt_norm_sq_sub x p).hasFDerivAt
      rw [← hγ0] at hg'
      have hcomp := hg'.comp_hasDerivAt 0 hγd
      refine hcomp.congr_deriv ?_
      rw [InnerProductSpace.toDual_apply_apply, hγ0, real_inner_smul_left]
    have hzero : 2 * ⟪p - x, τ⟫_ℝ = 0 := hderiv_sq.deriv ▸ hmin.deriv_eq_zero
    have hinner_px : ⟪x - p, τ⟫_ℝ = 0 := by
      have : ⟪p - x, τ⟫_ℝ = 0 := by linarith
      rw [← neg_sub, inner_neg_left] at this
      linarith
    simp [u, real_inner_smul_left, hinner_px]
  have hu_eq_or_neg : u = N ∨ u = -N := eq_or_eq_neg_of_unit_orth hu_norm hN_norm horth
  have hball_sub : ball x (Metric.infDist x (frontier Ω)) ⊆ Ω := by
    have hconn : IsPreconnected (ball x (Metric.infDist x (frontier Ω))) :=
      (convex_ball x _).isPreconnected
    have hdisj : Disjoint (ball x (Metric.infDist x (frontier Ω))) (frontier Ω) :=
      Metric.disjoint_ball_infDist
    have hcov : ball x (Metric.infDist x (frontier Ω)) ⊆ Ω ∪ (closure Ω)ᶜ := fun z hz ↦ by
      by_cases hzcl : z ∈ closure Ω
      · left
        by_contra hzΩ
        exact disjoint_left.mp hdisj hz
          (by rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hzcl, hzΩ⟩)
      · exact Or.inr hzcl
    have hsep := hconn Ω (closure Ω)ᶜ hΩ.isOpen isClosed_closure.isOpen_compl hcov
    intro z hz
    by_contra hzΩ
    have hz_compl : z ∈ (closure Ω)ᶜ := (hcov hz).resolve_left hzΩ
    have hmeet := hsep ⟨x, mem_ball_self hd_pos, hx⟩ ⟨z, hz, hz_compl⟩
    obtain ⟨w, -, hwΩ, hw_compl⟩ := hmeet
    exact hw_compl (subset_closure hwΩ)
  have hu_eq : u = N := by
    rcases hu_eq_or_neg with h1 | hneg
    · exact h1
    · exfalso
      have hout := (TauCeti.PDE.isBoundaryOutwardNormal_iff.mp
        (TauCeti.PDE.isBoundaryOutwardNormal_c1OutwardNormal hΩ.isC11Domain.isC1Domain)).2.1 p hp
      obtain ⟨ε, hε, hε_spec⟩ := hout
      set t : ℝ := min (Metric.infDist x (frontier Ω) / 2) (ε / 2)
      have ht_pos : 0 < t := lt_min (half_pos hd_pos) (half_pos hε)
      have ht_lt_d : t < Metric.infDist x (frontier Ω) :=
        (min_le_left _ _).trans_lt (half_lt_self hd_pos)
      have ht_lt_ε : t < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
      have hpt_not : p + t • (-N) ∉ closure Ω := by
        simpa only [N, hN_eq, neg_neg] using (hε_spec t ⟨ht_pos, ht_lt_ε⟩).2
      have hpt_ball : p + t • u ∈ ball x (Metric.infDist x (frontier Ω)) := by
        rw [mem_ball, dist_eq_norm]
        have heq : p + t • u - x = (t - Metric.infDist x (frontier Ω)) • u := by
          have hxp : x - p = Metric.infDist x (frontier Ω) • u := by
            simp [u, hnorm_xp, smul_smul, mul_inv_cancel₀ hd_pos.ne']
          calc p + t • u - x = t • u - (x - p) := by abel
            _ = t • u - Metric.infDist x (frontier Ω) • u := by rw [hxp]
            _ = (t - Metric.infDist x (frontier Ω)) • u := by rw [sub_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht_lt_d), hu_norm, mul_one]
        linarith
      rw [hneg] at hpt_ball
      exact hpt_not (subset_closure (hball_sub hpt_ball))
  rw [← hN_eq]
  have hxp : x - p = Metric.infDist x (frontier Ω) • N := by
    rw [← hu_eq]
    simp [u, hnorm_xp, smul_smul, mul_inv_cancel₀ hd_pos.ne']
  exact eq_add_of_sub_eq' hxp

end TubularCoordinates

end EllipticPDE
