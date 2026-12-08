/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FreeBoundary.SmoothDomain
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.HolderSpaces
public import Mathlib.Analysis.Normed.Group.Quotient

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Boundary Hölder Spaces and Smooth Tubular Collars

Constructs the intrinsic boundary Hölder Banach space `TauCeti.PDE.BoundaryCkAlphaSpace k α Ω₀`
as the quotient of `DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ` by functions vanishing on
`frontier Ω₀`, together with evaluation and order-lowering bounded linear operators and smooth
tubular collar coordinates `(tubularProj Ω₀, tubularSignedDist Ω₀)` over any smooth connected
bounded domain `Ω₀ ⊆ ℝⁿ` (`n ≥ 2`).

## Main declarations

* `TauCeti.PDE.domainBoundingRadius`, `TauCeti.PDE.domainBoundingOpen`: ambient enclosing open
  ball `B_R(0) ⊇ closure Ω₀`.
* `TauCeti.PDE.boundaryVanishingSubmodule`, `TauCeti.PDE.BoundaryCkAlphaSpace`: boundary vanishing
  closed subspace and quotient Banach space `C^{k,α}(frontier Ω₀)`.
* `TauCeti.PDE.boundaryEval`, `TauCeti.PDE.boundaryEvalCLM`,
  `TauCeti.PDE.boundaryInclusionOrderL`, `TauCeti.PDE.boundaryC1Norm`: boundary evaluation,
  order-lowering inclusion `C^{k+1,α}(∂Ω₀) →L[ℝ] C^{k,γ}(∂Ω₀)`, and `C^1` norm.
* `TauCeti.PDE.normalGraphSurface`: shifted normal graph `{z + ρ(z) ν₀(z) | z ∈ frontier Ω₀}`.
* `TauCeti.PDE.tubularCollarRadius`, `TauCeti.PDE.tubularCollar`, `TauCeti.PDE.tubularProj`,
  `TauCeti.PDE.tubularSignedDist`, `TauCeti.PDE.tubular_bijective_and_smooth`: canonical `C^∞`
  tubular collar coordinates over `frontier Ω₀`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Metric Set Topology
open PaperLib.PDE (DomainCkHolderSpace)
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Private Inverse Function Helper -/

section Helpers

private lemma exists_local_contDiffOn_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : WithTop ℕ∞} (hm : 1 ≤ m) (hm_ne : m ≠ 0)
    {U₀ : Set E} (hU₀ : IsOpen U₀) {Φ : E → E} (hΦ_cd : ContDiffOn ℝ m Φ U₀)
    {x₀ : E} (hx₀ : x₀ ∈ U₀) {D₀ : E ≃L[ℝ] E} (hD₀ : HasFDerivAt Φ (D₀ : E →L[ℝ] E) x₀) :
    ∃ (U V : Set E) (Ψ : E → E),
      IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ U ⊆ U₀ ∧
      MapsTo Φ U V ∧ MapsTo Ψ V U ∧ LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
      ContDiffOn ℝ m Ψ V := by
  have hΦ_at : ContDiffAt ℝ m Φ x₀ := hΦ_cd.contDiffAt (hU₀.mem_nhds hx₀)
  let e : OpenPartialHomeomorph E E := hΦ_at.toOpenPartialHomeomorph Φ hD₀ hm_ne
  have hx₀_src : x₀ ∈ e.source := hΦ_at.mem_toOpenPartialHomeomorph_source hD₀ hm_ne
  have hfd_cont : ContinuousOn (fderiv ℝ Φ) U₀ :=
    (hΦ_cd.fderiv_of_isOpen hU₀ (m := 0) (by simpa using hm)).continuousOn
  have hnhds_inv : {x : E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ Φ x} ∈ 𝓝 x₀ := by
    have hD₀_nhds := D₀.nhds
    rw [← hD₀.fderiv] at hD₀_nhds
    exact (hfd_cont.continuousAt (hU₀.mem_nhds hx₀)).preimage_mem_nhds hD₀_nhds
  obtain ⟨W, hW_sub, hW_open, hx₀W⟩ := _root_.mem_nhds_iff.mp hnhds_inv
  let U : Set E := e.source ∩ U₀ ∩ W
  have hU_open : IsOpen U := (e.open_source.inter hU₀).inter hW_open
  have hx₀U : x₀ ∈ U := ⟨⟨hx₀_src, hx₀⟩, hx₀W⟩
  let V : Set E := e.target ∩ e.symm ⁻¹' U
  have hV_open : IsOpen V := e.isOpen_inter_preimage_symm hU_open
  refine ⟨U, V, e.symm, hU_open, hV_open, hx₀U, fun _ hx ↦ hx.1.2,
    fun x hx ↦ ⟨e.map_source hx.1.1, by
      change e.symm (Φ x) ∈ U
      change e.symm (e x) ∈ U
      rwa [e.left_inv hx.1.1]⟩,
    fun _ hy ↦ hy.2,
    fun x hx ↦ e.left_inv hx.1.1,
    fun y hy ↦ e.right_inv hy.1,
    fun y hy ↦ ?_⟩
  have hy_src : e.symm y ∈ U := hy.2
  obtain ⟨L, hL⟩ := hW_sub hy_src.2
  have hdiff_at : HasFDerivAt Φ (L : E →L[ℝ] E) (e.symm y) := by
    rw [hL]
    exact ((hΦ_cd.contDiffAt (hU₀.mem_nhds hy_src.1.2)).differentiableAt hm_ne).hasFDerivAt
  have he_cd : ContDiffAt ℝ m e (e.symm y) :=
    hΦ_cd.contDiffAt (hU₀.mem_nhds hy_src.1.2)
  have hsymm_at : ContDiffAt ℝ m e.symm y :=
    e.contDiffAt_symm hy.1 hdiff_at he_cd
  exact hsymm_at.contDiffWithinAt

end Helpers

/-! ### Intrinsic Boundary Hölder Spaces -/

section QuotientSpace

/-- Radius `R > 0` of an open Euclidean ball centered at `0` enclosing `closure Ω₀`. -/
def domainBoundingRadius {n : ℕ} (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) : ℝ := by
  classical
  exact if h : ∃ R : ℝ, 0 < R ∧ closure Ω₀ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R
    then h.choose else 1

/-- The bounding ball radius is always strictly positive. -/
theorem domainBoundingRadius_pos {n : ℕ} (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :
    0 < domainBoundingRadius Ω₀ := by
  classical
  unfold domainBoundingRadius
  split_ifs with h
  · exact h.choose_spec.1
  · exact zero_lt_one

/-- Open Euclidean ball `B_R(0)` enclosing `closure Ω₀` when `Ω₀` is bounded. -/
def domainBoundingOpen {n : ℕ} (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨ball 0 (domainBoundingRadius Ω₀), isOpen_ball⟩

/-- Carrier set equality for `domainBoundingOpen`. -/
theorem coe_domainBoundingOpen {n : ℕ} (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :
    (domainBoundingOpen Ω₀ : Set (EuclideanSpace ℝ (Fin n))) =
      ball 0 (domainBoundingRadius Ω₀) := by
  unfold domainBoundingOpen
  rfl

/-- The enclosing ambient open ball `domainBoundingOpen Ω₀` is always bounded. -/
theorem domainBoundingOpen_isBounded {n : ℕ} (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :
    Bornology.IsBounded (domainBoundingOpen Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :=
  isBounded_ball

/-- The enclosing ambient open ball `domainBoundingOpen Ω₀` is convex. -/
theorem domainBoundingOpen_convex {n : ℕ} (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :
    Convex ℝ (domainBoundingOpen Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :=
  convex_ball 0 (domainBoundingRadius Ω₀)

/-- If `Ω₀` is bounded, then `closure Ω₀` lies inside `domainBoundingOpen Ω₀`. -/
theorem closure_subset_domainBoundingOpen {n : ℕ} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) :
    closure Ω₀ ⊆ (domainBoundingOpen Ω₀ : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  obtain ⟨R₀, hR₀⟩ := hΩ₀.closure.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  have hex : ∃ R : ℝ, 0 < R ∧ closure Ω₀ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R :=
    ⟨max R₀ 1, by positivity, hR₀.trans (ball_subset_ball (le_max_left R₀ 1))⟩
  change closure Ω₀ ⊆ ball 0 (domainBoundingRadius Ω₀)
  simp only [domainBoundingRadius, hex, ↓reduceDIte]
  exact hex.choose_spec.2

/-- If `Ω₀` is bounded, then `frontier Ω₀` lies inside `domainBoundingOpen Ω₀`. -/
theorem frontier_subset_domainBoundingOpen {n : ℕ} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) :
    frontier Ω₀ ⊆ (domainBoundingOpen Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :=
  frontier_subset_closure.trans (closure_subset_domainBoundingOpen hΩ₀)

/-- Closed linear subspace `𝒵^{k,α}(frontier Ω₀)` of `C^{k,α}(\overline{B_R(0)})` functions
vanishing identically along `frontier Ω₀`. -/
def boundaryVanishingSubmodule {n : ℕ} (k : ℕ) (α : ℝ≥0)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ) where
  carrier := {f | ∀ z, ∀ hz : z ∈ frontier Ω₀ ∩
      closure (domainBoundingOpen Ω₀ : Set (EuclideanSpace ℝ (Fin n))), f ⟨z, hz.2⟩ = 0}
  zero_mem' := by simp
  add_mem' := fun {f g} hf hg z hz ↦ by simp [hf z hz, hg z hz]
  smul_mem' := fun c {f} hf z hz ↦ by simp [hf z hz]

/-- Membership characterization for `boundaryVanishingSubmodule`. -/
theorem mem_boundaryVanishingSubmodule {n : ℕ} (k : ℕ) (α : ℝ≥0)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ) :
    f ∈ boundaryVanishingSubmodule k α Ω₀ ↔
      ∀ z, ∀ hz : z ∈ frontier Ω₀ ∩
        closure (domainBoundingOpen Ω₀ : Set (EuclideanSpace ℝ (Fin n))), f ⟨z, hz.2⟩ = 0 := by
  unfold boundaryVanishingSubmodule
  rfl

/-- `boundaryVanishingSubmodule k α Ω₀` is closed in `C^{k,α}(\overline{B_R(0)})`. -/
theorem isClosed_boundaryVanishingSubmodule {n : ℕ} (k : ℕ) (α : ℝ≥0)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (boundaryVanishingSubmodule k α Ω₀ :
      Set (DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ)) := by
  have hset : (boundaryVanishingSubmodule k α Ω₀ :
      Set (DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ)) =
      ⋂ z, ⋂ hz : z ∈ frontier Ω₀ ∩
        closure (domainBoundingOpen Ω₀ : Set (EuclideanSpace ℝ (Fin n))),
        (fun f : DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ ↦ f ⟨z, hz.2⟩) ⁻¹' {0} := by
    ext f
    simp [mem_boundaryVanishingSubmodule]
  rw [hset]
  refine isClosed_iInter fun z ↦ isClosed_iInter fun hz ↦ isClosed_singleton.preimage ?_
  exact continuous_of_linear_of_bound (𝕜 := ℝ)
    (fun f g ↦ congrFun (DomainCkHolderSpace.coe_add f g) ⟨z, hz.2⟩)
    (fun c f ↦ congrFun (DomainCkHolderSpace.coe_smul c f) ⟨z, hz.2⟩)
    (C := 1) fun f ↦ by simpa only [one_mul] using f.norm_apply_le ⟨z, hz.2⟩

/-- Intrinsic boundary Hölder space `C^{k,α}(frontier Ω₀)`, defined as the quotient Banach space
`C^{k,α}(\overline{B_R(0)}) ⧸ 𝒵^{k,α}(frontier Ω₀)`. -/
abbrev BoundaryCkAlphaSpace {n : ℕ} (k : ℕ) (α : ℝ≥0)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) : Type _ :=
  DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ ⧸ boundaryVanishingSubmodule k α Ω₀

namespace BoundaryCkAlphaSpace

variable {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}

/-- Quotient normed group instance on `BoundaryCkAlphaSpace k α Ω₀`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (BoundaryCkAlphaSpace k α Ω₀) :=
  @Submodule.Quotient.normedAddCommGroup _ _ _ _ _ _ (isClosed_boundaryVanishingSubmodule k α Ω₀)

/-- Quotient real normed vector space instance on `BoundaryCkAlphaSpace k α Ω₀`. -/
instance instNormedSpace : NormedSpace ℝ (BoundaryCkAlphaSpace k α Ω₀) :=
  Submodule.Quotient.normedSpace (boundaryVanishingSubmodule k α Ω₀) ℝ

/-- Quotient Banach completeness instance on `BoundaryCkAlphaSpace k α Ω₀`. -/
instance instCompleteSpace : CompleteSpace (BoundaryCkAlphaSpace k α Ω₀) :=
  Submodule.Quotient.completeSpace (boundaryVanishingSubmodule k α Ω₀)

end BoundaryCkAlphaSpace

/-- Quotient projection `C^{k,α}(\overline{B_R(0)}) → C^{k,α}(frontier Ω₀)`. -/
@[expose] def boundaryQuotientMk {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (f : DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ) : BoundaryCkAlphaSpace k α Ω₀ :=
  Submodule.Quotient.mk (p := boundaryVanishingSubmodule k α Ω₀) f

@[simp]
theorem boundaryQuotientMk_zero {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} :
    boundaryQuotientMk (0 : DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ) = 0 :=
  Submodule.Quotient.mk_zero _

@[simp]
theorem boundaryQuotientMk_add {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (f g : DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ) :
    boundaryQuotientMk (f + g) = boundaryQuotientMk f + boundaryQuotientMk g :=
  Submodule.Quotient.mk_add _

@[simp]
theorem boundaryQuotientMk_sub {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (f g : DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ) :
    boundaryQuotientMk (f - g) = boundaryQuotientMk f - boundaryQuotientMk g :=
  Submodule.Quotient.mk_sub _

@[simp]
theorem boundaryQuotientMk_neg {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (f : DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ) :
    boundaryQuotientMk (-f) = -boundaryQuotientMk f :=
  Submodule.Quotient.mk_neg _

@[simp]
theorem boundaryQuotientMk_smul {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (c : ℝ) (f : DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ) :
    boundaryQuotientMk (c • f) = c • boundaryQuotientMk f :=
  Submodule.Quotient.mk_smul _ _ _

/-- Quotient projection does not increase the `C^{k,α}` norm. -/
theorem norm_boundaryQuotientMk_le {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (f : DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ) :
    ‖boundaryQuotientMk f‖ ≤ ‖f‖ :=
  Submodule.Quotient.norm_mk_le (boundaryVanishingSubmodule k α Ω₀) f

/-- Every quotient element admits an ambient representative whose norm is within `ε` of the
quotient norm. -/
theorem exists_rep_norm_lt {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (ρ : BoundaryCkAlphaSpace k α Ω₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ,
      boundaryQuotientMk f = ρ ∧ ‖f‖ < ‖ρ‖ + ε :=
  Submodule.Quotient.norm_mk_lt ρ hε

/-- Surjectivity of `boundaryQuotientMk`: every boundary element lifts to an ambient `C^{k,α}`
representative. -/
theorem exists_boundaryQuotientMk_rep {n k : ℕ} {α : ℝ≥0}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (ρ : BoundaryCkAlphaSpace k α Ω₀) :
    ∃ f : DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ, boundaryQuotientMk f = ρ :=
  Quotient.exists_rep ρ

/-- Canonical pointwise evaluation of `ρ ∈ C^{k,α}(frontier Ω₀)` at `z ∈ ℝⁿ` (extended by `0`
off `frontier Ω₀`). -/
def boundaryEval {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) (ρ : BoundaryCkAlphaSpace k α Ω₀)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if hz : z ∈ frontier Ω₀ then
    Quotient.liftOn' ρ
      (fun f ↦ f ⟨z, subset_closure (frontier_subset_domainBoundingOpen hΩ₀ hz)⟩)
      (fun f g hfg ↦ by
        rw [Submodule.quotientRel_def] at hfg
        have hz' : z ∈ frontier Ω₀ ∩
            closure (domainBoundingOpen Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :=
          ⟨hz, subset_closure (frontier_subset_domainBoundingOpen hΩ₀ hz)⟩
        have hsub : (f - g) ⟨z, hz'.2⟩ + g ⟨z, hz'.2⟩ = f ⟨z, hz'.2⟩ := by
          rw [← Pi.add_apply, ← DomainCkHolderSpace.coe_add, sub_add_cancel]
        have hfg0 : (f - g) ⟨z, hz'.2⟩ = 0 := hfg z hz'
        linarith)
  else 0

@[simp]
theorem boundaryEval_of_notMem_frontier {n k : ℕ} {α : ℝ≥0}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : Bornology.IsBounded Ω₀)
    (ρ : BoundaryCkAlphaSpace k α Ω₀) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∉ frontier Ω₀) :
    boundaryEval hΩ₀ ρ z = 0 := by
  classical
  simp only [boundaryEval, hz, ↓reduceDIte]

@[simp]
theorem boundaryEval_mk {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) (f : DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω₀) :
    boundaryEval hΩ₀ (boundaryQuotientMk f) z =
      f ⟨z, subset_closure (frontier_subset_domainBoundingOpen hΩ₀ hz)⟩ := by
  classical
  simp only [boundaryEval, hz, ↓reduceDIte, boundaryQuotientMk]
  rfl

@[simp]
theorem boundaryEval_zero {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) (z : EuclideanSpace ℝ (Fin n)) :
    boundaryEval hΩ₀ (0 : BoundaryCkAlphaSpace k α Ω₀) z = 0 := by
  by_cases hz : z ∈ frontier Ω₀
  · rw [← boundaryQuotientMk_zero, boundaryEval_mk hΩ₀ 0 hz]
    simp
  · simp [hz]

@[simp]
theorem boundaryEval_add {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) (ρ₁ ρ₂ : BoundaryCkAlphaSpace k α Ω₀)
    (z : EuclideanSpace ℝ (Fin n)) :
    boundaryEval hΩ₀ (ρ₁ + ρ₂) z = boundaryEval hΩ₀ ρ₁ z + boundaryEval hΩ₀ ρ₂ z := by
  by_cases hz : z ∈ frontier Ω₀
  · obtain ⟨f₁, rfl⟩ := exists_boundaryQuotientMk_rep ρ₁
    obtain ⟨f₂, rfl⟩ := exists_boundaryQuotientMk_rep ρ₂
    rw [← boundaryQuotientMk_add, boundaryEval_mk hΩ₀ _ hz, boundaryEval_mk hΩ₀ _ hz,
      boundaryEval_mk hΩ₀ _ hz]
    simp
  · simp [hz]

@[simp]
theorem boundaryEval_smul {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) (c : ℝ) (ρ : BoundaryCkAlphaSpace k α Ω₀)
    (z : EuclideanSpace ℝ (Fin n)) :
    boundaryEval hΩ₀ (c • ρ) z = c * boundaryEval hΩ₀ ρ z := by
  by_cases hz : z ∈ frontier Ω₀
  · obtain ⟨f, rfl⟩ := exists_boundaryQuotientMk_rep ρ
    rw [← boundaryQuotientMk_smul, boundaryEval_mk hΩ₀ _ hz, boundaryEval_mk hΩ₀ _ hz]
    simp
  · simp [hz]

@[simp]
theorem boundaryEval_neg {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) (ρ : BoundaryCkAlphaSpace k α Ω₀)
    (z : EuclideanSpace ℝ (Fin n)) :
    boundaryEval hΩ₀ (-ρ) z = -boundaryEval hΩ₀ ρ z := by
  rw [← neg_one_smul ℝ ρ, boundaryEval_smul, neg_one_mul]

@[simp]
theorem boundaryEval_sub {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) (ρ₁ ρ₂ : BoundaryCkAlphaSpace k α Ω₀)
    (z : EuclideanSpace ℝ (Fin n)) :
    boundaryEval hΩ₀ (ρ₁ - ρ₂) z = boundaryEval hΩ₀ ρ₁ z - boundaryEval hΩ₀ ρ₂ z := by
  rw [sub_eq_add_neg, boundaryEval_add, boundaryEval_neg, ← sub_eq_add_neg]

/-- Pointwise boundary evaluation is bounded in absolute value by the quotient norm `‖ρ‖`. -/
theorem abs_boundaryEval_le_norm {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) (ρ : BoundaryCkAlphaSpace k α Ω₀)
    (z : EuclideanSpace ℝ (Fin n)) :
    |boundaryEval hΩ₀ ρ z| ≤ ‖ρ‖ := by
  by_cases hz : z ∈ frontier Ω₀
  · refine _root_.le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨f, rfl, hf⟩ := exists_rep_norm_lt ρ hε
    rw [boundaryEval_mk hΩ₀ f hz]
    have hnorm := f.norm_apply_le ⟨z, subset_closure (frontier_subset_domainBoundingOpen hΩ₀ hz)⟩
    rw [Real.norm_eq_abs] at hnorm
    linarith
  · simp [hz, norm_nonneg]

/-- Boundary evaluation as a continuous linear functional on `C^{k,α}(frontier Ω₀)`. -/
def boundaryEvalCLM {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) (z : EuclideanSpace ℝ (Fin n)) :
    BoundaryCkAlphaSpace k α Ω₀ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ρ ↦ boundaryEval hΩ₀ ρ z
      map_add' := fun ρ₁ ρ₂ ↦ boundaryEval_add hΩ₀ ρ₁ ρ₂ z
      map_smul' := fun c ρ ↦ boundaryEval_smul hΩ₀ c ρ z }
    1 fun ρ ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_boundaryEval_le_norm hΩ₀ ρ z

@[simp]
theorem boundaryEvalCLM_apply {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) (z : EuclideanSpace ℝ (Fin n))
    (ρ : BoundaryCkAlphaSpace k α Ω₀) :
    boundaryEvalCLM hΩ₀ z ρ = boundaryEval hΩ₀ ρ z := by
  rfl

/-- Each boundary evaluation linear functional has operator norm at most `1`. -/
theorem norm_boundaryEvalCLM_le_one {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) (z : EuclideanSpace ℝ (Fin n)) :
    ‖boundaryEvalCLM (k := k) (α := α) hΩ₀ z‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- For an ambient `C^{k,α}` representative `f`, boundary evaluation along `frontier Ω₀` agrees
with `f.toAmbientFun`. -/
theorem boundaryEval_mk_eq_toAmbientFun {n k : ℕ} {α : ℝ≥0}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : Bornology.IsBounded Ω₀)
    (f : DomainCkHolderSpace k α (domainBoundingOpen Ω₀) ℝ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω₀) :
    boundaryEval hΩ₀ (boundaryQuotientMk f) z = f.toAmbientFun z := by
  rw [boundaryEval_mk hΩ₀ f hz,
    f.toAmbientFun_of_mem (subset_closure (frontier_subset_domainBoundingOpen hΩ₀ hz))]
  rfl

/-- Pointwise evaluation of `ρ ∈ C^{k,α}(frontier Ω₀)` is continuous along `frontier Ω₀`. -/
theorem continuousOn_boundaryEval {n k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Bornology.IsBounded Ω₀) (ρ : BoundaryCkAlphaSpace k α Ω₀) :
    ContinuousOn (boundaryEval hΩ₀ ρ) (frontier Ω₀) := by
  obtain ⟨f, rfl⟩ := exists_boundaryQuotientMk_rep ρ
  have hcont : ContinuousOn f.toAmbientFun (frontier Ω₀) :=
    f.continuousOn_closure.mono fun _ hx ↦
      subset_closure (frontier_subset_domainBoundingOpen hΩ₀ hx)
  exact hcont.congr fun z hz ↦ boundaryEval_mk_eq_toAmbientFun hΩ₀ f hz

/-- Two boundary Hölder elements agreeing pointwise along `frontier Ω₀` are equal. -/
theorem eq_of_forall_mem_frontier_boundaryEval_eq {n k : ℕ} {α : ℝ≥0}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : Bornology.IsBounded Ω₀)
    {ρ₁ ρ₂ : BoundaryCkAlphaSpace k α Ω₀}
    (h : ∀ z ∈ frontier Ω₀, boundaryEval hΩ₀ ρ₁ z = boundaryEval hΩ₀ ρ₂ z) :
    ρ₁ = ρ₂ := by
  obtain ⟨f₁, rfl⟩ := exists_boundaryQuotientMk_rep ρ₁
  obtain ⟨f₂, rfl⟩ := exists_boundaryQuotientMk_rep ρ₂
  rw [← sub_eq_zero, ← boundaryQuotientMk_sub]
  change Submodule.Quotient.mk (p := boundaryVanishingSubmodule k α Ω₀) (f₁ - f₂) = 0
  rw [Submodule.Quotient.mk_eq_zero, mem_boundaryVanishingSubmodule]
  intro z hz
  have hz' := h z hz.1
  rw [boundaryEval_mk hΩ₀ f₁ hz.1, boundaryEval_mk hΩ₀ f₂ hz.1] at hz'
  have hsub : (f₁ - f₂) ⟨z, hz.2⟩ = f₁ ⟨z, hz.2⟩ - f₂ ⟨z, hz.2⟩ := by
    rw [sub_eq_add_neg, DomainCkHolderSpace.coe_add, Pi.add_apply,
      show ⇑(-f₂) = -⇑f₂ from by simpa using DomainCkHolderSpace.coe_smul (-1) f₂]
    simp [sub_eq_add_neg]
  rw [hsub]
  exact sub_eq_zero.mpr hz'

/-- Pointwise evaluation characterizes equality in `BoundaryCkAlphaSpace`. -/
theorem boundaryEval_eq_iff {n k : ℕ} {α : ℝ≥0}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : Bornology.IsBounded Ω₀)
    {ρ₁ ρ₂ : BoundaryCkAlphaSpace k α Ω₀} :
    boundaryEval hΩ₀ ρ₁ = boundaryEval hΩ₀ ρ₂ ↔ ρ₁ = ρ₂ :=
  ⟨fun h ↦ eq_of_forall_mem_frontier_boundaryEval_eq hΩ₀ fun z _ ↦ congrFun h z,
    fun h ↦ by rw [h]⟩

/-- Bounded linear inclusion `C^{k+1,α}(frontier Ω₀) →L[ℝ] C^{k,γ}(frontier Ω₀)` for `γ ≤ 1`. -/
def boundaryInclusionOrderL {n : ℕ} (k : ℕ) {α γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :
    BoundaryCkAlphaSpace (k + 1) α Ω₀ →L[ℝ] BoundaryCkAlphaSpace k γ Ω₀ :=
  let incAmbient := DomainCkHolderSpace.inclusionOrderL (k := k) (α := α) (γ := γ)
    (F := ℝ) (domainBoundingOpen_isBounded Ω₀) (domainBoundingOpen_convex Ω₀) hγ1
  let mapRaw : DomainCkHolderSpace (k + 1) α (domainBoundingOpen Ω₀) ℝ →ₗ[ℝ]
      BoundaryCkAlphaSpace k γ Ω₀ :=
    (boundaryVanishingSubmodule k γ Ω₀).mkQ.comp incAmbient.toLinearMap
  have hker : boundaryVanishingSubmodule (k + 1) α Ω₀ ≤ LinearMap.ker mapRaw := by
    intro f hf
    dsimp only [mapRaw]
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_boundaryVanishingSubmodule]
    intro z hz
    rw [DomainCkHolderSpace.inclusionOrderL_apply]
    exact (mem_boundaryVanishingSubmodule (k + 1) α Ω₀ f).mp hf z hz
  let lin : BoundaryCkAlphaSpace (k + 1) α Ω₀ →ₗ[ℝ] BoundaryCkAlphaSpace k γ Ω₀ :=
    (boundaryVanishingSubmodule (k + 1) α Ω₀).liftQ mapRaw hker
  LinearMap.mkContinuous lin ‖incAmbient‖ fun ρ ↦ by
    refine _root_.le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hnorm_pos : 0 < ‖incAmbient‖ + 1 := by positivity
    obtain ⟨f, rfl, hf⟩ := exists_rep_norm_lt ρ (div_pos hε hnorm_pos)
    have hlin : lin (boundaryQuotientMk f) = boundaryQuotientMk (incAmbient f) := by
      dsimp only [lin]
      exact Submodule.liftQ_apply _ _ _
    rw [hlin]
    calc ‖boundaryQuotientMk (incAmbient f)‖
        ≤ ‖incAmbient f‖ := norm_boundaryQuotientMk_le _
      _ ≤ ‖incAmbient‖ * ‖f‖ := incAmbient.le_opNorm f
      _ ≤ ‖incAmbient‖ * (‖boundaryQuotientMk f‖ + ε / (‖incAmbient‖ + 1)) :=
          mul_le_mul_of_nonneg_left hf.le (norm_nonneg _)
      _ = ‖incAmbient‖ * ‖boundaryQuotientMk f‖ + ‖incAmbient‖ / (‖incAmbient‖ + 1) * ε := by
          ring
      _ ≤ ‖incAmbient‖ * ‖boundaryQuotientMk f‖ + 1 * ε := by
          gcongr
          rw [div_le_one hnorm_pos]
          linarith
      _ = ‖incAmbient‖ * ‖boundaryQuotientMk f‖ + ε := by rw [one_mul]

/-- The order-lowering inclusion `boundaryInclusionOrderL` preserves pointwise boundary values. -/
@[simp]
theorem boundaryEval_boundaryInclusionOrderL {n : ℕ} (k : ℕ) {α γ : ℝ≥0} (hγ1 : γ ≤ 1)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : Bornology.IsBounded Ω₀)
    (ρ : BoundaryCkAlphaSpace (k + 1) α Ω₀) (z : EuclideanSpace ℝ (Fin n)) :
    boundaryEval hΩ₀ (boundaryInclusionOrderL k hγ1 Ω₀ ρ) z = boundaryEval hΩ₀ ρ z := by
  by_cases hz : z ∈ frontier Ω₀
  · obtain ⟨f, rfl⟩ := exists_boundaryQuotientMk_rep ρ
    have heq : boundaryInclusionOrderL k hγ1 Ω₀ (boundaryQuotientMk f) =
        boundaryQuotientMk (DomainCkHolderSpace.inclusionOrderL
          (domainBoundingOpen_isBounded Ω₀) (domainBoundingOpen_convex Ω₀) hγ1 f) := by
      unfold boundaryInclusionOrderL
      simp only [LinearMap.mkContinuous_apply]
      exact Submodule.liftQ_apply _ _ _
    rw [heq, boundaryEval_mk hΩ₀ _ hz, boundaryEval_mk hΩ₀ f hz,
      DomainCkHolderSpace.inclusionOrderL_apply]
  · simp [hz]

/-- Intrinsic `C¹` quotient norm `‖ρ‖_{C¹(frontier Ω₀)}` for `ρ ∈ C^{2,α}(frontier Ω₀)`. -/
def boundaryC1Norm {n : ℕ} {α : ℝ≥0} (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : BoundaryCkAlphaSpace 2 α Ω₀) : ℝ :=
  ‖boundaryInclusionOrderL 1 (zero_le_one : (0 : ℝ≥0) ≤ 1) Ω₀ ρ‖

@[simp]
theorem boundaryC1Norm_zero {n : ℕ} {α : ℝ≥0} (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :
    boundaryC1Norm Ω₀ (0 : BoundaryCkAlphaSpace 2 α Ω₀) = 0 := by
  simp [boundaryC1Norm]

/-- Unfolding equality for `TauCeti.PDE.boundaryC1Norm`. -/
theorem boundaryC1Norm_def {n : ℕ} {α : ℝ≥0} (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : BoundaryCkAlphaSpace 2 α Ω₀) :
    boundaryC1Norm Ω₀ ρ =
      ‖boundaryInclusionOrderL 1 (zero_le_one : (0 : ℝ≥0) ≤ 1) Ω₀ ρ‖ := by
  unfold boundaryC1Norm
  rfl

@[simp]
theorem boundaryC1Norm_smul {n : ℕ} {α : ℝ≥0} (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (ρ : BoundaryCkAlphaSpace 2 α Ω₀) :
    boundaryC1Norm Ω₀ (c • ρ) = |c| * boundaryC1Norm Ω₀ ρ := by
  simp only [boundaryC1Norm, map_smul, norm_smul, Real.norm_eq_abs]

@[simp]
theorem boundaryC1Norm_neg {n : ℕ} {α : ℝ≥0} (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : BoundaryCkAlphaSpace 2 α Ω₀) :
    boundaryC1Norm Ω₀ (-ρ) = boundaryC1Norm Ω₀ ρ := by
  simp only [boundaryC1Norm, map_neg, norm_neg]

/-- Triangle inequality for the intrinsic `C¹` boundary norm. -/
theorem boundaryC1Norm_add_le {n : ℕ} {α : ℝ≥0} (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (ρ₁ ρ₂ : BoundaryCkAlphaSpace 2 α Ω₀) :
    boundaryC1Norm Ω₀ (ρ₁ + ρ₂) ≤ boundaryC1Norm Ω₀ ρ₁ + boundaryC1Norm Ω₀ ρ₂ := by
  simpa only [boundaryC1Norm, map_add] using
    norm_add_le (boundaryInclusionOrderL 1 zero_le_one Ω₀ ρ₁)
      (boundaryInclusionOrderL 1 zero_le_one Ω₀ ρ₂)

/-- Continuity of the intrinsic `C¹` boundary norm on `BoundaryCkAlphaSpace 2 α Ω₀`. -/
theorem continuous_boundaryC1Norm {n : ℕ} {α : ℝ≥0} (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :
    Continuous (boundaryC1Norm (α := α) Ω₀) :=
  continuous_norm.comp (boundaryInclusionOrderL 1 zero_le_one Ω₀).continuous

/-- The intrinsic `C¹` boundary quotient norm is always nonnegative. -/
theorem boundaryC1Norm_nonneg {n : ℕ} {α : ℝ≥0} (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : BoundaryCkAlphaSpace 2 α Ω₀) :
    0 ≤ boundaryC1Norm Ω₀ ρ :=
  norm_nonneg _

/-- Pointwise evaluation of `ρ ∈ C^{2,α}(frontier Ω₀)` is bounded by `boundaryC1Norm Ω₀ ρ`. -/
theorem abs_boundaryEval_le_boundaryC1Norm {n : ℕ} {α : ℝ≥0}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : Bornology.IsBounded Ω₀)
    (ρ : BoundaryCkAlphaSpace 2 α Ω₀) (z : EuclideanSpace ℝ (Fin n)) :
    |boundaryEval hΩ₀ ρ z| ≤ boundaryC1Norm Ω₀ ρ := by
  rw [← boundaryEval_boundaryInclusionOrderL 1 zero_le_one hΩ₀ ρ z]
  exact abs_boundaryEval_le_norm hΩ₀ _ z

/-- The shifted normal graph `Γ_ρ = {z + ρ(z) ν₀(z) | z ∈ frontier Ω₀}`. -/
def normalGraphSurface {n : ℕ} {k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hΩ₀ : Bornology.IsBounded Ω₀) (ρ : BoundaryCkAlphaSpace k α Ω₀) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ z ∈ frontier Ω₀, y = z + boundaryEval hΩ₀ ρ z • c1OutwardNormal hn Ω₀ z}

/-- Unfolding equality for `TauCeti.PDE.normalGraphSurface`. -/
theorem normalGraphSurface_def {n : ℕ} {k : ℕ} {α : ℝ≥0} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hΩ₀ : Bornology.IsBounded Ω₀) (ρ : BoundaryCkAlphaSpace k α Ω₀) :
    normalGraphSurface hn hΩ₀ ρ =
      {y | ∃ z ∈ frontier Ω₀, y = z + boundaryEval hΩ₀ ρ z • c1OutwardNormal hn Ω₀ z} := by
  unfold normalGraphSurface
  rfl

/-- Membership characterization for the shifted normal graph `normalGraphSurface`. -/
@[simp]
theorem mem_normalGraphSurface_iff {n : ℕ} {k : ℕ} {α : ℝ≥0}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hΩ₀ : Bornology.IsBounded Ω₀)
    (ρ : BoundaryCkAlphaSpace k α Ω₀) {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ normalGraphSurface hn hΩ₀ ρ ↔
      ∃ z ∈ frontier Ω₀, y = z + boundaryEval hΩ₀ ρ z • c1OutwardNormal hn Ω₀ z := by
  unfold normalGraphSurface
  rfl

@[simp]
theorem normalGraphSurface_zero {n : ℕ} {k : ℕ} {α : ℝ≥0}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hΩ₀ : Bornology.IsBounded Ω₀) :
    normalGraphSurface (k := k) (α := α) hn hΩ₀ 0 = frontier Ω₀ := by
  ext y
  simp only [normalGraphSurface, mem_ofPred_eq, boundaryEval_zero, zero_smul, add_zero]
  exact ⟨fun ⟨z, hz, hy⟩ ↦ hy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩

end QuotientSpace

/-! ### Smooth Tubular Collar Coordinates -/

section TubularCollar

private lemma tubular_local_diffeo {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hC1 : IsC1Domain (by omega : 0 < n) Ω₀)
    {ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ν_ext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hψ_cd : ContDiff ℝ ∞ ψ₀) (hν_cd : ContDiff ℝ ∞ ν_ext)
    (hν_fr : ∀ x ∈ frontier Ω₀, ν_ext x = c1OutwardNormal (by omega : 0 < n) Ω₀ x)
    (hν_grad : ∀ x ∈ frontier Ω₀, ν_ext x = -gradient ψ₀ x)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ frontier Ω₀) :
    let E := EuclideanSpace ℝ (Fin n)
    let H : E × ℝ → E × ℝ := fun p ↦ (p.1 + p.2 • ν_ext p.1, ψ₀ p.1)
    ∃ (W : Set E) (r : ℝ) (V : Set (E × ℝ)) (inv : E × ℝ → E × ℝ),
      IsOpen W ∧ 0 < r ∧ z₀ ∈ W ∧ IsOpen V ∧
      MapsTo H (W ×ˢ Ioo (-r) r) V ∧ MapsTo inv V (W ×ˢ Ioo (-r) r) ∧
      LeftInvOn inv H (W ×ˢ Ioo (-r) r) ∧ RightInvOn inv H V ∧
      ContDiffOn ℝ ∞ inv V := by
  let E := EuclideanSpace ℝ (Fin n)
  let H : E × ℝ → E × ℝ := fun p ↦ (p.1 + p.2 • ν_ext p.1, ψ₀ p.1)
  have hH_cd : ContDiff ℝ ∞ H :=
    (contDiff_fst.add (contDiff_snd.smul (hν_cd.comp contDiff_fst))).prodMk
      (hψ_cd.comp contDiff_fst)
  let e₀ : E := c1OutwardNormal (by omega : 0 < n) Ω₀ z₀
  have he₀_norm : ‖e₀‖ = 1 := norm_c1OutwardNormal hC1 hz₀
  have hν_eq : ν_ext z₀ = e₀ := hν_fr z₀ hz₀
  have hgrad_eq : gradient ψ₀ z₀ = -e₀ := by
    have h := hν_grad z₀ hz₀
    rw [hν_eq] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  let L : (E × ℝ) →L[ℝ] (E × ℝ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℝ E ℝ + (ContinuousLinearMap.snd ℝ E ℝ).smulRight e₀)
      (-(InnerProductSpace.toDual ℝ E e₀).comp (ContinuousLinearMap.fst ℝ E ℝ))
  let Linv : (E × ℝ) →L[ℝ] (E × ℝ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℝ E ℝ -
        (ContinuousLinearMap.snd ℝ E ℝ +
          (InnerProductSpace.toDual ℝ E e₀).comp (ContinuousLinearMap.fst ℝ E ℝ)).smulRight e₀)
      (ContinuousLinearMap.snd ℝ E ℝ +
        (InnerProductSpace.toDual ℝ E e₀).comp (ContinuousLinearMap.fst ℝ E ℝ))
  let L_eqv : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse L Linv
      (fun ⟨h, τ⟩ ↦ by
        have hin : ⟪e₀, h + τ • e₀⟫_ℝ = ⟪e₀, h⟫_ℝ + τ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm,
            one_pow, mul_one]
        refine Prod.ext ?_ ?_ <;>
          simp only [L, Linv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', add_apply, sub_apply, neg_apply,
            InnerProductSpace.toDual_apply_apply]
        · rw [hin, show -⟪e₀, h⟫_ℝ + (⟪e₀, h⟫_ℝ + τ) = τ by ring, add_sub_cancel_right]
        · rw [hin]; ring)
      (fun ⟨u, c⟩ ↦ by
        refine Prod.ext ?_ ?_ <;>
          simp only [L, Linv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', add_apply, sub_apply, neg_apply,
            InnerProductSpace.toDual_apply_apply]
        · exact sub_add_cancel _ _
        · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm,
            one_pow, mul_one]
          ring)
  have hH_deriv : HasFDerivAt H (L_eqv : (E × ℝ) →L[ℝ] (E × ℝ)) (z₀, 0) := by
    have h1 : HasFDerivAt (fun p : E × ℝ ↦ p.1 + p.2 • ν_ext p.1)
        (ContinuousLinearMap.fst ℝ E ℝ + (ContinuousLinearMap.snd ℝ E ℝ).smulRight e₀)
        (z₀, 0) := by
      have hp1 : HasFDerivAt (fun p : E × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ E ℝ) (z₀, 0) :=
        ContinuousLinearMap.fst ℝ E ℝ |>.hasFDerivAt
      have hp2 : HasFDerivAt (fun p : E × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ E ℝ) (z₀, 0) :=
        ContinuousLinearMap.snd ℝ E ℝ |>.hasFDerivAt
      have hνp : HasFDerivAt (fun p : E × ℝ ↦ ν_ext p.1)
          ((fderiv ℝ ν_ext z₀).comp (ContinuousLinearMap.fst ℝ E ℝ)) (z₀, 0) :=
        (hν_cd.differentiable (by simp) z₀).hasFDerivAt.comp (z₀, 0) hp1
      have hsm : HasFDerivAt (fun p : E × ℝ ↦ p.2 • ν_ext p.1)
          ((0 : ℝ) • ((fderiv ℝ ν_ext z₀).comp (ContinuousLinearMap.fst ℝ E ℝ)) +
            (ContinuousLinearMap.snd ℝ E ℝ).smulRight (ν_ext z₀)) (z₀, 0) :=
        hp2.smul hνp
      rw [zero_smul, zero_add, hν_eq] at hsm
      exact hp1.add hsm
    have h2 : HasFDerivAt (fun p : E × ℝ ↦ ψ₀ p.1)
        (-((InnerProductSpace.toDual ℝ E e₀).comp (ContinuousLinearMap.fst ℝ E ℝ)))
        (z₀, 0) := by
      have hψ' : HasFDerivAt ψ₀ (-(InnerProductSpace.toDual ℝ E e₀)) z₀ := by
        rw [← map_neg, ← hgrad_eq]
        exact hasGradientAt_iff_hasFDerivAt.mp ((hψ_cd.differentiable (by simp) z₀).hasGradientAt)
      have hcomp := hψ'.comp (z₀, (0 : ℝ)) (ContinuousLinearMap.fst ℝ E ℝ |>.hasFDerivAt)
      rwa [ContinuousLinearMap.neg_comp] at hcomp
    dsimp only [L_eqv]
    rw [ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse]
    exact h1.prodMk h2
  obtain ⟨U₁, V₁, inv, hU₁_open, hV₁_open, hz₀U₁, -, hHV₁, -, hLeft₁, hRight₁, hinv_cd⟩ :=
    exists_local_contDiffOn_inverse (m := ∞) (by simp) (by simp)
      isOpen_univ hH_cd.contDiffOn (mem_univ (z₀, (0 : ℝ))) hH_deriv
  obtain ⟨W, v, hW_open, hv_open, hz₀W, h0v, hWv⟩ := isOpen_prod_iff.mp hU₁_open z₀ 0 hz₀U₁
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hv_open 0 h0v
  have hprod_sub : W ×ˢ Ioo (-r) r ⊆ U₁ := fun ⟨w, s⟩ ⟨hw, hs⟩ ↦
    hWv ⟨hw, hr_sub (by simpa [mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr hs)⟩
  let V : Set (E × ℝ) := V₁ ∩ inv ⁻¹' (W ×ˢ Ioo (-r) r)
  have hV_open : IsOpen V :=
    hinv_cd.continuousOn.isOpen_inter_preimage hV₁_open (hW_open.prod isOpen_Ioo)
  refine ⟨W, r, V, inv, hW_open, hr_pos, hz₀W, hV_open,
    fun p hp ↦ ⟨hHV₁ (hprod_sub hp), ?_⟩,
    fun p hp ↦ hp.2, hLeft₁.mono hprod_sub, hRight₁.mono inter_subset_left,
    hinv_cd.mono inter_subset_left⟩
  have hL_p : inv (H p) = p := hLeft₁ (hprod_sub hp)
  change inv (p.1 + p.2 • ν_ext p.1, ψ₀ p.1) ∈ W ×ˢ Ioo (-r) r
  change inv (H p) ∈ W ×ˢ Ioo (-r) r
  rwa [hL_p]

private lemma tubular_exists_inj_radius {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hC1 : IsC1Domain (by omega : 0 < n) Ω₀)
    (hfr_cmp : IsCompact (frontier Ω₀))
    {ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ν_ext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hψ_fr : ∀ x ∈ frontier Ω₀, ψ₀ x = 0)
    (hν_fr : ∀ x ∈ frontier Ω₀, ν_ext x = c1OutwardNormal (by omega : 0 < n) Ω₀ x)
    {ι : Type*} {t : Finset ι} {W : ι → Set (EuclideanSpace ℝ (Fin n))}
    {r : ι → ℝ} {inv : ι → EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ}
    (hW_open : ∀ i, IsOpen (W i)) (ht_cov : frontier Ω₀ ⊆ ⋃ i ∈ t, W i)
    {ht_ne : t.Nonempty} (hr₀_pos : 0 < t.inf' ht_ne r)
    (hL : ∀ i, LeftInvOn (inv i) (fun p ↦ (p.1 + p.2 • ν_ext p.1, ψ₀ p.1))
      (W i ×ˢ Ioo (-(r i)) (r i))) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ t.inf' ht_ne r ∧
      ∀ z₁ ∈ frontier Ω₀, ∀ s₁ ∈ Ioo (-δ₀) δ₀, ∀ z₂ ∈ frontier Ω₀, ∀ s₂ ∈ Ioo (-δ₀) δ₀,
        z₁ + s₁ • c1OutwardNormal (by omega : 0 < n) Ω₀ z₁ =
          z₂ + s₂ • c1OutwardNormal (by omega : 0 < n) Ω₀ z₂ →
        z₁ = z₂ ∧ s₁ = s₂ := by
  let E := EuclideanSpace ℝ (Fin n)
  let H : E × ℝ → E × ℝ := fun p ↦ (p.1 + p.2 • ν_ext p.1, ψ₀ p.1)
  let r₀ := t.inf' ht_ne r
  by_contra h_no
  push Not at h_no
  have hstep : ∀ k : ℕ, ∃ z₁ ∈ frontier Ω₀,
      ∃ s₁ ∈ Ioo (-(r₀ / ((k : ℝ) + 1))) (r₀ / ((k : ℝ) + 1)),
      ∃ z₂ ∈ frontier Ω₀, ∃ s₂ ∈ Ioo (-(r₀ / ((k : ℝ) + 1))) (r₀ / ((k : ℝ) + 1)),
        z₁ + s₁ • c1OutwardNormal (by omega : 0 < n) Ω₀ z₁ =
          z₂ + s₂ • c1OutwardNormal (by omega : 0 < n) Ω₀ z₂ ∧
        (z₁ ≠ z₂ ∨ s₁ ≠ s₂) := fun k ↦ by
    have hk_pos : 0 < r₀ / ((k : ℝ) + 1) := by positivity
    have hk_le : r₀ / ((k : ℝ) + 1) ≤ r₀ := div_le_self hr₀_pos.le (by linarith)
    obtain ⟨z₁, hz₁, s₁, hs₁, z₂, hz₂, s₂, hs₂, heq, hne⟩ :=
      h_no (r₀ / ((k : ℝ) + 1)) hk_pos hk_le
    exact ⟨z₁, hz₁, s₁, hs₁, z₂, hz₂, s₂, hs₂, heq, by tauto⟩
  choose z₁ hz₁ s₁ hs₁ z₂ hz₂ s₂ hs₂ heq hne using hstep
  obtain ⟨z_star, hz_star, φ₁, hφ₁_mono, hφ₁_tend⟩ := hfr_cmp.tendsto_subseq hz₁
  obtain ⟨z_star', hz_star', φ₂, hφ₂_mono, hφ₂_tend⟩ :=
    hfr_cmp.tendsto_subseq (fun k ↦ hz₂ (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hz₁_tend : Tendsto (z₁ ∘ φ) atTop (𝓝 z_star) := hφ₁_tend.comp hφ₂_mono.tendsto_atTop
  have hz₂_tend : Tendsto (z₂ ∘ φ) atTop (𝓝 z_star') := hφ₂_tend
  have hs_zero : ∀ s : ℕ → ℝ,
      (∀ k : ℕ, s k ∈ Ioo (-(r₀ / ((k : ℝ) + 1))) (r₀ / ((k : ℝ) + 1))) →
      Tendsto (s ∘ φ) atTop (𝓝 0) := fun s hs ↦ by
    have hden : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (1 : ℝ)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ_mono.tendsto_atTop)
    have hbound : Tendsto (fun k : ℕ ↦ r₀ / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds hden
    exact squeeze_zero_norm (fun k ↦ by
      rw [Real.norm_eq_abs]; exact (abs_lt.mpr (hs (φ k))).le) hbound
  have hsm_zero : ∀ (z : ℕ → E) (hz : ∀ k : ℕ, z k ∈ frontier Ω₀) (s : ℕ → ℝ),
      (∀ k : ℕ, s k ∈ Ioo (-(r₀ / ((k : ℝ) + 1))) (r₀ / ((k : ℝ) + 1))) →
      Tendsto (fun k ↦ s (φ k) • c1OutwardNormal (by omega : 0 < n) Ω₀ (z (φ k)))
        atTop (𝓝 0) := fun z hz s hs ↦ by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnorm : (fun k ↦ ‖s (φ k) • c1OutwardNormal (by omega : 0 < n) Ω₀ (z (φ k))‖) =
        (fun k ↦ ‖s (φ k)‖) := funext fun k ↦ by
      rw [norm_smul, norm_c1OutwardNormal hC1 (hz (φ k)), mul_one]
    rw [hnorm]
    simpa using (hs_zero s hs).norm
  have hL_tend : Tendsto
      (fun k ↦ z₁ (φ k) + s₁ (φ k) • c1OutwardNormal (by omega : 0 < n) Ω₀ (z₁ (φ k)))
      atTop (𝓝 (z_star + 0)) := hz₁_tend.add (hsm_zero z₁ hz₁ s₁ hs₁)
  have hR_tend : Tendsto
      (fun k ↦ z₂ (φ k) + s₂ (φ k) • c1OutwardNormal (by omega : 0 < n) Ω₀ (z₂ (φ k)))
      atTop (𝓝 (z_star' + 0)) := hz₂_tend.add (hsm_zero z₂ hz₂ s₂ hs₂)
  have hR_tend' : Tendsto
      (fun k ↦ z₁ (φ k) + s₁ (φ k) • c1OutwardNormal (by omega : 0 < n) Ω₀ (z₁ (φ k)))
      atTop (𝓝 (z_star' + 0)) := hR_tend.congr fun k ↦ (heq (φ k)).symm
  have hz_eq : z_star = z_star' := by simpa using tendsto_nhds_unique hL_tend hR_tend'
  subst hz_eq
  obtain ⟨i, hi, hz_Wi⟩ := mem_iUnion₂.mp (ht_cov hz_star)
  have hev₁ : ∀ᶠ k in atTop, z₁ (φ k) ∈ W i := hz₁_tend ((hW_open i).mem_nhds hz_Wi)
  have hev₂ : ∀ᶠ k in atTop, z₂ (φ k) ∈ W i := hz₂_tend ((hW_open i).mem_nhds hz_Wi)
  obtain ⟨k, hk₁, hk₂⟩ := (hev₁.and hev₂).exists
  have hri : r₀ / ((φ k : ℝ) + 1) ≤ r i :=
    (div_le_self hr₀_pos.le (by linarith)).trans (Finset.inf'_le r hi)
  have hp₁ : (z₁ (φ k), s₁ (φ k)) ∈ W i ×ˢ Ioo (-(r i)) (r i) :=
    ⟨hk₁, ⟨by linarith [(hs₁ (φ k)).1], by linarith [(hs₁ (φ k)).2]⟩⟩
  have hp₂ : (z₂ (φ k), s₂ (φ k)) ∈ W i ×ˢ Ioo (-(r i)) (r i) :=
    ⟨hk₂, ⟨by linarith [(hs₂ (φ k)).1], by linarith [(hs₂ (φ k)).2]⟩⟩
  have hH_eq : H (z₁ (φ k), s₁ (φ k)) = H (z₂ (φ k), s₂ (φ k)) := by
    simp only [H, hν_fr _ (hz₁ (φ k)), hν_fr _ (hz₂ (φ k)), hψ_fr _ (hz₁ (φ k)),
      hψ_fr _ (hz₂ (φ k)), heq (φ k)]
  have hpair : (z₁ (φ k), s₁ (φ k)) = (z₂ (φ k), s₂ (φ k)) :=
    (hL i hp₁).symm.trans ((congrArg (inv i) hH_eq).trans (hL i hp₂))
  rcases Prod.mk.inj hpair with ⟨hz_e, hs_e⟩
  rcases hne (φ k) with hz_ne | hs_ne
  · exact hz_ne hz_e
  · exact hs_ne hs_e

private lemma tubular_local_smooth_inverse {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    {ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ν_ext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hψ_zero_iff : ∀ w, ψ₀ w = 0 ↔ w ∈ frontier Ω₀)
    (hν_fr : ∀ x ∈ frontier Ω₀, ν_ext x = c1OutwardNormal (by omega : 0 < n) Ω₀ x)
    {δ₀ : ℝ} {ι : Type*} {t : Finset ι}
    {W : ι → Set (EuclideanSpace ℝ (Fin n))} {r : ι → ℝ}
    {V : ι → Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {inv : ι → EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ}
    (ht_cov : frontier Ω₀ ⊆ ⋃ i ∈ t, W i) {ht_ne : t.Nonempty}
    (hδ₀_r₀ : δ₀ ≤ t.inf' ht_ne r)
    (hV_open : ∀ i, IsOpen (V i))
    (hHV : ∀ i, MapsTo (fun p ↦ (p.1 + p.2 • ν_ext p.1, ψ₀ p.1))
      (W i ×ˢ Ioo (-(r i)) (r i)) (V i))
    (hL : ∀ i, LeftInvOn (inv i) (fun p ↦ (p.1 + p.2 • ν_ext p.1, ψ₀ p.1))
      (W i ×ˢ Ioo (-(r i)) (r i)))
    (hR : ∀ i, RightInvOn (inv i) (fun p ↦ (p.1 + p.2 • ν_ext p.1, ψ₀ p.1)) (V i))
    (hinv_cd : ∀ i, ContDiffOn ℝ ∞ (inv i) (V i))
    {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {N : Set (EuclideanSpace ℝ (Fin n))}
    (hN_def : N = {x | ∃ z ∈ frontier Ω₀, ∃ s ∈ Ioo (-δ₀) δ₀,
      x = z + s • c1OutwardNormal (by omega : 0 < n) Ω₀ z})
    (hN_char : ∀ x ∈ N, P x ∈ frontier Ω₀ ∧ d x ∈ Ioo (-δ₀) δ₀ ∧
      x = P x + d x • c1OutwardNormal (by omega : 0 < n) Ω₀ (P x))
    (hPd_eq : ∀ z ∈ frontier Ω₀, ∀ s ∈ Ioo (-δ₀) δ₀,
      P (z + s • c1OutwardNormal (by omega : 0 < n) Ω₀ z) = z ∧
      d (z + s • c1OutwardNormal (by omega : 0 < n) Ω₀ z) = s)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ N) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ N ∧ ContDiffOn ℝ ∞ P U ∧ ContDiffOn ℝ ∞ d U := by
  let E := EuclideanSpace ℝ (Fin n)
  let H : E × ℝ → E × ℝ := fun p ↦ (p.1 + p.2 • ν_ext p.1, ψ₀ p.1)
  obtain ⟨hz₀_fr, hs₀_Ioo, hx₀_eq⟩ := hN_char x₀ hx₀
  obtain ⟨i, hi, hz₀_Wi⟩ := mem_iUnion₂.mp (ht_cov hz₀_fr)
  have hδ₀_ri : δ₀ ≤ r i := hδ₀_r₀.trans (Finset.inf'_le r hi)
  have hz₀_prod : (P x₀, d x₀) ∈ W i ×ˢ Ioo (-(r i)) (r i) :=
    ⟨hz₀_Wi, ⟨by linarith [hs₀_Ioo.1], by linarith [hs₀_Ioo.2]⟩⟩
  have hH_x₀ : H (P x₀, d x₀) = (x₀, (0 : ℝ)) := by
    simp only [H, hν_fr _ hz₀_fr, (hψ_zero_iff _).mpr hz₀_fr, ← hx₀_eq]
  have hx₀_Vi : (x₀, (0 : ℝ)) ∈ V i := hH_x₀ ▸ hHV i hz₀_prod
  have hinv_x₀ : inv i (x₀, (0 : ℝ)) = (P x₀, d x₀) := hH_x₀ ▸ hL i hz₀_prod
  let j : E → E × ℝ := fun x ↦ (x, (0 : ℝ))
  have hj_cont : Continuous j := continuous_id.prodMk continuous_const
  have hj_cd : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
  let V0 : Set E := j ⁻¹' V i
  have hV0_open : IsOpen V0 := (hV_open i).preimage hj_cont
  let U : Set E := V0 ∩ (fun x ↦ (inv i (j x)).2) ⁻¹' Ioo (-δ₀) δ₀
  have hinv_cont : ContinuousOn (fun x ↦ (inv i (j x)).2) V0 :=
    continuous_snd.comp_continuousOn ((hinv_cd i).continuousOn.comp hj_cont.continuousOn
      fun _ hx ↦ hx)
  have hU_open : IsOpen U := hinv_cont.isOpen_inter_preimage hV0_open isOpen_Ioo
  have hx₀_U : x₀ ∈ U := ⟨hx₀_Vi, by simpa [j, hinv_x₀] using hs₀_Ioo⟩
  have hrecon : ∀ x ∈ U, (inv i (j x)).1 ∈ frontier Ω₀ ∧
      x = (inv i (j x)).1 +
        (inv i (j x)).2 • c1OutwardNormal (by omega : 0 < n) Ω₀ (inv i (j x)).1 := fun x hx ↦ by
    have hR_eq : H (inv i (j x)) = j x := hR i hx.1
    have hw_fr : (inv i (j x)).1 ∈ frontier Ω₀ := (hψ_zero_iff _).mp (congrArg Prod.snd hR_eq)
    have hfst := congrArg Prod.fst hR_eq
    dsimp only [H, j] at hfst
    rw [hν_fr _ hw_fr] at hfst
    exact ⟨hw_fr, hfst.symm⟩
  have hU_sub : U ⊆ N := fun x hx ↦ by
    obtain ⟨hw_fr, hx_eq⟩ := hrecon x hx
    rw [hN_def]
    exact ⟨_, hw_fr, _, hx.2, hx_eq⟩
  have hP_eq : EqOn P (fun x ↦ (inv i (j x)).1) U := fun x hx ↦ by
    obtain ⟨hw_fr, hx_eq⟩ := hrecon x hx
    have hpd := (hPd_eq _ hw_fr _ hx.2).1
    rwa [← hx_eq] at hpd
  have hd_eq : EqOn d (fun x ↦ (inv i (j x)).2) U := fun x hx ↦ by
    obtain ⟨hw_fr, hx_eq⟩ := hrecon x hx
    have hpd := (hPd_eq _ hw_fr _ hx.2).2
    rwa [← hx_eq] at hpd
  have hinvj_cd : ContDiffOn ℝ ∞ (fun x ↦ inv i (j x)) U :=
    (hinv_cd i).comp hj_cd.contDiffOn fun _ hx ↦ hx.1
  refine ⟨U, hU_open, hx₀_U, hU_sub,
    (contDiff_fst.comp_contDiffOn hinvj_cd).congr hP_eq,
    (contDiff_snd.comp_contDiffOn hinvj_cd).congr hd_eq⟩

private lemma tubular_ray_membership_sign {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    (hC1 : IsC1Domain (by omega : 0 < n) Ω₀)
    {ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ν_ext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hψ_cd : ContDiff ℝ ∞ ψ₀)
    (hψ_pos : ∀ x ∈ Ω₀, 0 < ψ₀ x) (hψ_fr : ∀ x ∈ frontier Ω₀, ψ₀ x = 0)
    (hψ_neg : ∀ x ∈ (closure Ω₀)ᶜ, ψ₀ x < 0)
    (hψ_zero_iff : ∀ w, ψ₀ w = 0 ↔ w ∈ frontier Ω₀)
    (hν_fr : ∀ x ∈ frontier Ω₀, ν_ext x = c1OutwardNormal (by omega : 0 < n) Ω₀ x)
    (hν_grad : ∀ x ∈ frontier Ω₀, ν_ext x = -gradient ψ₀ x)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hinj : ∀ z₁ ∈ frontier Ω₀, ∀ s₁ ∈ Ioo (-δ₀) δ₀, ∀ z₂ ∈ frontier Ω₀, ∀ s₂ ∈ Ioo (-δ₀) δ₀,
      z₁ + s₁ • c1OutwardNormal (by omega : 0 < n) Ω₀ z₁ =
        z₂ + s₂ • c1OutwardNormal (by omega : 0 < n) Ω₀ z₂ → z₁ = z₂ ∧ s₁ = s₂)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω₀) {s : ℝ} (hs : s ∈ Ioo (-δ₀) δ₀) :
    (s < 0 → z + s • c1OutwardNormal (by omega : 0 < n) Ω₀ z ∈ Ω₀) ∧
      (0 < s → z + s • c1OutwardNormal (by omega : 0 < n) Ω₀ z ∈ (closure Ω₀)ᶜ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let νz : E := c1OutwardNormal (by omega : 0 < n) Ω₀ z
  let g : ℝ → ℝ := fun t ↦ ψ₀ (z + t • νz)
  have hg_cont : Continuous g :=
    hψ_cd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hg_nz : ∀ t ∈ Ioo (-δ₀) δ₀, t ≠ 0 → g t ≠ 0 := fun t ht ht0 hg0 ↦ by
    have hfr_t : z + t • νz ∈ frontier Ω₀ := (hψ_zero_iff _).mp hg0
    have hpair := hinj (z + t • νz) hfr_t 0 ⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩ z hz t ht
      (by simp [νz])
    exact ht0 hpair.2.symm
  have hg_deriv : HasDerivAt g (-1) 0 := by
    have hψ' : HasFDerivAt ψ₀ (InnerProductSpace.toDual ℝ E (-νz)) z := by
      dsimp only [νz]
      rw [← hν_fr z hz, hν_grad z hz, neg_neg]
      exact hasGradientAt_iff_hasFDerivAt.mp ((hψ_cd.differentiable (by simp) z).hasGradientAt)
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • νz) νz 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const νz).const_add z
    have hψ0 : HasFDerivAt ψ₀ (InnerProductSpace.toDual ℝ E (-νz)) (z + (0 : ℝ) • νz) := by
      simpa only [zero_smul, add_zero] using hψ'
    have hcomp : HasDerivAt g (InnerProductSpace.toDual ℝ E (-νz) νz) 0 :=
      hψ0.comp_hasDerivAt 0 hline
    refine hcomp.congr_deriv ?_
    simp only [InnerProductSpace.toDual_apply_apply, inner_neg_left,
      real_inner_self_eq_norm_sq, νz, norm_c1OutwardNormal hC1 hz, one_pow]
  have htend : Tendsto (fun t : ℝ ↦ (g t - g 0) / (t - 0)) (𝓝[≠] 0) (𝓝 (-1)) :=
    hasDerivAt_iff_tendsto_slope.mp hg_deriv |>.congr fun t ↦ by simp [slope_def_field]
  have hev_neg : ∀ᶠ t in 𝓝[≠] 0, g t / t < 0 := by
    filter_upwards [htend (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with t ht
    simpa [g, hψ_fr z hz] using ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨ε, hε_pos, hε⟩ := hev_neg
  let t0 : ℝ := min ε δ₀ / 2
  have ht0_pos : 0 < t0 := by positivity
  have ht0_lt_ε : t0 < ε :=
    (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two).trans_lt (half_lt_self hε_pos)
  have ht0_lt_δ₀ : t0 < δ₀ :=
    (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans_lt (half_lt_self hδ₀_pos)
  have hg_t0 : g t0 < 0 := by
    have hratio := hε (by simpa [Real.dist_eq, abs_of_pos ht0_pos] using ht0_lt_ε) ht0_pos.ne'
    exact (div_neg_iff.mp hratio).elim (fun h ↦ absurd ht0_pos (not_lt.mpr h.2.le)) And.left
  have hg_mt0 : 0 < g (-t0) := by
    have hratio := hε
      (by simpa [Real.dist_eq, abs_neg, abs_of_pos ht0_pos] using ht0_lt_ε)
      (neg_ne_zero.mpr ht0_pos.ne')
    have hpos' : 0 < g (-t0) / t0 := by
      simpa [div_neg] using neg_pos.mpr (show g (-t0) / (-t0) < 0 from hratio)
    exact (div_pos_iff_of_pos_right ht0_pos).mp hpos'
  have hψ_pos_mem : ∀ y, 0 < ψ₀ y → y ∈ Ω₀ := fun y hy ↦ by
    by_contra hyΩ
    by_cases hycl : y ∈ closure Ω₀
    · exact hy.ne' (hψ_fr y ⟨hycl, by rwa [hΩ₀.isOpen.interior_eq]⟩)
    · linarith [hψ_neg y hycl]
  have hψ_neg_mem : ∀ y, ψ₀ y < 0 → y ∈ (closure Ω₀)ᶜ := fun y hy hycl ↦ by
    by_cases hyΩ : y ∈ Ω₀
    · linarith [hψ_pos y hyΩ]
    · exact hy.ne (hψ_fr y ⟨hycl, by rwa [hΩ₀.isOpen.interior_eq]⟩)
  refine ⟨fun hs_neg ↦ hψ_pos_mem _ ?_, fun hs_pos ↦ hψ_neg_mem _ ?_⟩
  · by_contra hle; rw [not_lt] at hle
    have hzero : ∃ c ∈ Icc (min s (-t0)) (max s (-t0)), g c = 0 := by
      rcases le_total s (-t0) with hst | hts
      · rw [min_eq_left hst, max_eq_right hst]
        exact intermediate_value_Icc hst hg_cont.continuousOn ⟨hle, hg_mt0.le⟩
      · rw [min_eq_right hts, max_eq_left hts]
        exact intermediate_value_Icc' hts hg_cont.continuousOn ⟨hle, hg_mt0.le⟩
    obtain ⟨c, hc, hgc⟩ := hzero
    exact hg_nz c ⟨lt_of_lt_of_le (lt_min hs.1 (by linarith)) hc.1,
      lt_of_le_of_lt hc.2 (max_lt hs.2 (by linarith))⟩
      (lt_of_le_of_lt hc.2 (max_lt hs_neg (neg_lt_zero.mpr ht0_pos))).ne hgc
  · by_contra hge; rw [not_lt] at hge
    have hzero : ∃ c ∈ Icc (min t0 s) (max t0 s), g c = 0 := by
      rcases le_total t0 s with hts | hst
      · rw [min_eq_left hts, max_eq_right hts]
        exact intermediate_value_Icc hts hg_cont.continuousOn ⟨hg_t0.le, hge⟩
      · rw [min_eq_right hst, max_eq_left hst]
        exact intermediate_value_Icc' hst hg_cont.continuousOn ⟨hg_t0.le, hge⟩
    obtain ⟨c, hc, hgc⟩ := hzero
    exact hg_nz c ⟨lt_of_lt_of_le (lt_min (by linarith) hs.1) hc.1,
      lt_of_le_of_lt hc.2 (max_lt ht0_lt_δ₀ hs.2)⟩
      (lt_of_lt_of_le (lt_min ht0_pos hs_pos) hc.1).ne' hgc

private theorem exists_smoothTubularCollar {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    ∃ (δ₀ : ℝ) (N : Set (EuclideanSpace ℝ (Fin n)))
      (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (d : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < δ₀ ∧ IsOpen N ∧
      N = {x | ∃ z ∈ frontier Ω₀, ∃ s ∈ Ioo (-δ₀) δ₀,
        x = z + s • c1OutwardNormal (by omega) Ω₀ z} ∧
      ContDiffOn ℝ ∞ P N ∧ ContDiffOn ℝ ∞ d N ∧
      (∀ z ∈ frontier Ω₀, ∀ s ∈ Ioo (-δ₀) δ₀,
        P (z + s • c1OutwardNormal (by omega) Ω₀ z) = z ∧
        d (z + s • c1OutwardNormal (by omega) Ω₀ z) = s) ∧
      (∀ x ∈ N, P x ∈ frontier Ω₀ ∧ d x ∈ Ioo (-δ₀) δ₀ ∧
        x = P x + d x • c1OutwardNormal (by omega) Ω₀ (P x)) ∧
      (∀ x ∈ N, (x ∈ Ω₀ ↔ d x < 0) ∧ (x ∈ frontier Ω₀ ↔ d x = 0) ∧
        (x ∈ (closure Ω₀)ᶜ ↔ 0 < d x)) := by
  have hC1 : IsC1Domain (by omega : 0 < n) Ω₀ := hΩ₀.isC1Domain hn
  obtain ⟨ψ₀, ν_ext, hψ_cd, hν_cd, hψ_pos, hψ_fr, hψ_neg, hν_fr, hν_grad⟩ :=
    PaperLib.Analysis.FreeBoundary.exists_smoothOutwardNormalExtension
      hn hΩ₀.isSmoothBoundedDomain hΩ₀.nonempty
  let E := EuclideanSpace ℝ (Fin n)
  have hfr_cmp : IsCompact (frontier Ω₀) :=
    hΩ₀.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_ne : (frontier Ω₀).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hcl_eq : closure Ω₀ = Ω₀ := Subset.antisymm (fun x hx ↦ by
      by_contra hxΩ
      have hxfr : x ∈ frontier Ω₀ := ⟨hx, by rwa [hΩ₀.isOpen.interior_eq]⟩
      rw [h_empty] at hxfr; exact hxfr) subset_closure
    have hclopen : IsClopen Ω₀ := ⟨hcl_eq ▸ isClosed_closure, hΩ₀.isOpen⟩
    have huniv : Ω₀ = univ := hclopen.eq_univ hΩ₀.nonempty
    exact absurd hΩ₀.isSmoothBoundedDomain (huniv ▸ not_isSmoothBoundedDomain_univ (by omega))
  choose W r V inv hW_open hr_pos hzW hV_open hHV _ hL hR hinv_cd using
    fun z : frontier Ω₀ ↦ tubular_local_diffeo hn hC1 hψ_cd hν_cd hν_fr hν_grad z.2
  obtain ⟨t, ht_cov⟩ := hfr_cmp.elim_finite_subcover W hW_open
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hzW ⟨x, hx⟩⟩
  have ht_ne : t.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hfr_ne
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht_cov hz₀)
    exact ⟨i, hi⟩
  have hr₀_pos : 0 < t.inf' ht_ne r := (Finset.lt_inf'_iff ht_ne).mpr fun i _ ↦ hr_pos i
  have hψ_zero_iff : ∀ w : E, ψ₀ w = 0 ↔ w ∈ frontier Ω₀ := fun w ↦ by
    refine ⟨fun hw0 ↦ ?_, hψ_fr w⟩
    by_cases hmem : w ∈ closure Ω₀
    · refine ⟨hmem, fun hw_int ↦ ?_⟩
      rw [hΩ₀.isOpen.interior_eq] at hw_int
      exact (hψ_pos w hw_int).ne' hw0
    · exact ((hψ_neg w hmem).ne hw0).elim
  obtain ⟨δ₀, hδ₀_pos, hδ₀_r₀, hinj⟩ :=
    tubular_exists_inj_radius hn hC1 hfr_cmp hψ_fr hν_fr hW_open ht_cov hr₀_pos hL
  let N : Set E := {x | ∃ z ∈ frontier Ω₀, ∃ s ∈ Ioo (-δ₀) δ₀,
    x = z + s • c1OutwardNormal (by omega : 0 < n) Ω₀ z}
  classical
  let P : E → E := fun x ↦ if hx : x ∈ N then hx.choose else 0
  let d : E → ℝ := fun x ↦ if hx : x ∈ N then hx.choose_spec.2.choose else 0
  have hN_char : ∀ x ∈ N, P x ∈ frontier Ω₀ ∧ d x ∈ Ioo (-δ₀) δ₀ ∧
      x = P x + d x • c1OutwardNormal (by omega : 0 < n) Ω₀ (P x) := fun x hx ↦ by
    have hspec := hx.choose_spec.2.choose_spec
    simpa only [P, d, hx, ↓reduceDIte] using ⟨hx.choose_spec.1, hspec.1, hspec.2⟩
  have hPd_eq : ∀ z ∈ frontier Ω₀, ∀ s ∈ Ioo (-δ₀) δ₀,
      P (z + s • c1OutwardNormal (by omega : 0 < n) Ω₀ z) = z ∧
      d (z + s • c1OutwardNormal (by omega : 0 < n) Ω₀ z) = s := fun z hz s hs ↦ by
    obtain ⟨hP_fr, hd_Ioo, hx_eq⟩ := hN_char _ ⟨z, hz, s, hs, rfl⟩
    exact hinj _ hP_fr _ hd_Ioo z hz s hs hx_eq.symm
  have hloc : ∀ x₀ ∈ N, ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ N ∧
      ContDiffOn ℝ ∞ P U ∧ ContDiffOn ℝ ∞ d U := fun x₀ hx₀ ↦
    tubular_local_smooth_inverse hn hψ_zero_iff hν_fr ht_cov hδ₀_r₀ hV_open hHV hL hR
      hinv_cd rfl hN_char hPd_eq hx₀
  refine ⟨δ₀, N, P, d, hδ₀_pos, isOpen_iff_mem_nhds.mpr fun x₀ hx₀ ↦ ?_, rfl,
    fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_, hPd_eq, hN_char, fun x hxN ↦ ?_⟩
  · obtain ⟨U, hU_open, hx₀U, hUN, -, -⟩ := hloc x₀ hx₀
    exact mem_nhds_iff.mpr ⟨U, hUN, hU_open, hx₀U⟩
  · obtain ⟨U, hU_open, hx₀U, -, hPU, -⟩ := hloc x₀ hx₀
    exact (hPU.contDiffAt (hU_open.mem_nhds hx₀U)).contDiffWithinAt
  · obtain ⟨U, hU_open, hx₀U, -, -, hdU⟩ := hloc x₀ hx₀
    exact (hdU.contDiffAt (hU_open.mem_nhds hx₀U)).contDiffWithinAt
  · obtain ⟨hz_fr, hs_Ioo, hx_eq⟩ := hN_char x hxN
    rcases tubular_ray_membership_sign hn hΩ₀ hC1 hψ_cd hψ_pos hψ_fr hψ_neg hψ_zero_iff
      hν_fr hν_grad hδ₀_pos hinj hz_fr hs_Ioo with ⟨hneg_mem, hpos_mem⟩
    have hx_lt : d x < 0 → x ∈ Ω₀ := fun h ↦ by rw [hx_eq]; exact hneg_mem h
    have hx_gt : 0 < d x → x ∈ (closure Ω₀)ᶜ := fun h ↦ by rw [hx_eq]; exact hpos_mem h
    have hx_eq0 : d x = 0 → x ∈ frontier Ω₀ := fun h ↦ by
      rw [hx_eq, h, zero_smul, add_zero]; exact hz_fr
    refine ⟨⟨fun hxΩ ↦ ?_, hx_lt⟩, ⟨fun hxfr ↦ ?_, hx_eq0⟩, ⟨fun hxout ↦ ?_, hx_gt⟩⟩
    · rcases lt_trichotomy (d x) 0 with h | h | h
      · exact h
      · exact absurd hxΩ fun hxΩ' ↦ (hx_eq0 h).2 (by rwa [hΩ₀.isOpen.interior_eq])
      · exact absurd (subset_closure hxΩ) (hx_gt h)
    · rcases lt_trichotomy (d x) 0 with h | h | h
      · exact absurd (by rw [hΩ₀.isOpen.interior_eq]; exact hx_lt h) hxfr.2
      · exact h
      · exact absurd hxfr.1 (hx_gt h)
    · rcases lt_trichotomy (d x) 0 with h | h | h
      · exact absurd (subset_closure (hx_lt h)) hxout
      · exact absurd (hx_eq0 h).1 hxout
      · exact h

/-- Canonical smooth tubular collar radius `δ₀ > 0` around `frontier Ω₀`. -/
def tubularCollarRadius {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) : ℝ :=
  (exists_smoothTubularCollar hn hΩ₀).choose

/-- Canonical open tubular collar `𝓝_{δ₀}(frontier Ω₀)`. -/
def tubularCollar {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (exists_smoothTubularCollar hn hΩ₀).choose_spec.choose

/-- Smooth nearest-boundary projection `P : 𝓝_{δ₀}(frontier Ω₀) → frontier Ω₀`. -/
def tubularProj {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  (exists_smoothTubularCollar hn hΩ₀).choose_spec.choose_spec.choose

/-- Smooth signed normal distance `d : 𝓝_{δ₀}(frontier Ω₀) → (-δ₀, δ₀)`. -/
def tubularSignedDist {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  (exists_smoothTubularCollar hn hΩ₀).choose_spec.choose_spec.choose_spec.choose

/-- **Smooth tubular collar diffeomorphism package**: `Θ(z, s) = z + s ν₀(z)` maps
`frontier Ω₀ × (-δ₀, δ₀)` bijectively onto `tubularCollar hn hΩ₀` with `C^∞` inverse `(P, d)` and
exact signed-distance characterization of `Ω₀`, `frontier Ω₀`, and `(closure Ω₀)ᶜ`. -/
theorem tubular_bijective_and_smooth {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    0 < tubularCollarRadius hn hΩ₀ ∧
    IsOpen (tubularCollar hn hΩ₀) ∧
    tubularCollar hn hΩ₀ =
      {x | ∃ z ∈ frontier Ω₀, ∃ s ∈ Ioo (-(tubularCollarRadius hn hΩ₀))
        (tubularCollarRadius hn hΩ₀),
        x = z + s • c1OutwardNormal (by omega) Ω₀ z} ∧
    ContDiffOn ℝ ∞ (tubularProj hn hΩ₀) (tubularCollar hn hΩ₀) ∧
    ContDiffOn ℝ ∞ (tubularSignedDist hn hΩ₀) (tubularCollar hn hΩ₀) ∧
    (∀ z ∈ frontier Ω₀, ∀ s ∈ Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀),
      tubularProj hn hΩ₀ (z + s • c1OutwardNormal (by omega) Ω₀ z) = z ∧
      tubularSignedDist hn hΩ₀ (z + s • c1OutwardNormal (by omega) Ω₀ z) = s) ∧
    (∀ x ∈ tubularCollar hn hΩ₀,
      tubularProj hn hΩ₀ x ∈ frontier Ω₀ ∧
      tubularSignedDist hn hΩ₀ x ∈ Ioo (-(tubularCollarRadius hn hΩ₀))
        (tubularCollarRadius hn hΩ₀) ∧
      x = tubularProj hn hΩ₀ x +
        tubularSignedDist hn hΩ₀ x •
          c1OutwardNormal (by omega) Ω₀ (tubularProj hn hΩ₀ x)) ∧
    (∀ x ∈ tubularCollar hn hΩ₀,
      (x ∈ Ω₀ ↔ tubularSignedDist hn hΩ₀ x < 0) ∧
      (x ∈ frontier Ω₀ ↔ tubularSignedDist hn hΩ₀ x = 0) ∧
      (x ∈ (closure Ω₀)ᶜ ↔ 0 < tubularSignedDist hn hΩ₀ x)) :=
  (exists_smoothTubularCollar hn hΩ₀).choose_spec.choose_spec.choose_spec.choose_spec

/-- The canonical smooth tubular collar radius is strictly positive. -/
theorem tubularCollarRadius_pos {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    0 < tubularCollarRadius hn hΩ₀ :=
  (tubular_bijective_and_smooth hn hΩ₀).1

/-- The canonical smooth tubular collar `tubularCollar hn hΩ₀` is an open subset of `ℝⁿ`. -/
theorem isOpen_tubularCollar {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    IsOpen (tubularCollar hn hΩ₀) :=
  (tubular_bijective_and_smooth hn hΩ₀).2.1

/-- Membership characterization for the open tubular collar around `frontier Ω₀`. -/
theorem mem_tubularCollar_iff {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ tubularCollar hn hΩ₀ ↔
      ∃ z ∈ frontier Ω₀, ∃ s ∈ Ioo (-(tubularCollarRadius hn hΩ₀))
        (tubularCollarRadius hn hΩ₀),
        x = z + s • c1OutwardNormal (by omega) Ω₀ z := by
  conv_lhs => rw [(tubular_bijective_and_smooth hn hΩ₀).2.2.1]
  rfl

/-- The boundary `frontier Ω₀` lies inside the open tubular collar `tubularCollar hn hΩ₀`. -/
theorem frontier_subset_tubularCollar {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    frontier Ω₀ ⊆ tubularCollar hn hΩ₀ := fun z hz ↦
  (mem_tubularCollar_iff hn hΩ₀).mpr ⟨z, hz, 0,
    ⟨neg_lt_zero.mpr (tubularCollarRadius_pos hn hΩ₀), tubularCollarRadius_pos hn hΩ₀⟩,
    by simp⟩

/-- The nearest-boundary projection `tubularProj hn hΩ₀` is `C^∞` on `tubularCollar hn hΩ₀`. -/
theorem contDiffOn_tubularProj {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    ContDiffOn ℝ ∞ (tubularProj hn hΩ₀) (tubularCollar hn hΩ₀) :=
  (tubular_bijective_and_smooth hn hΩ₀).2.2.2.1

/-- The signed normal distance `tubularSignedDist hn hΩ₀` is `C^∞` on `tubularCollar hn hΩ₀`. -/
theorem contDiffOn_tubularSignedDist {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    ContDiffOn ℝ ∞ (tubularSignedDist hn hΩ₀) (tubularCollar hn hΩ₀) :=
  (tubular_bijective_and_smooth hn hΩ₀).2.2.2.2.1

/-- The nearest-boundary projection of every collar point lies on `frontier Ω₀`. -/
theorem tubularProj_mem_frontier {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ tubularCollar hn hΩ₀) :
    tubularProj hn hΩ₀ x ∈ frontier Ω₀ :=
  ((tubular_bijective_and_smooth hn hΩ₀).2.2.2.2.2.2.1 x hx).1

/-- The signed normal distance of every collar point lies strictly inside `(-δ₀, δ₀)`. -/
theorem tubularSignedDist_mem_Ioo {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ tubularCollar hn hΩ₀) :
    tubularSignedDist hn hΩ₀ x ∈
      Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀) :=
  ((tubular_bijective_and_smooth hn hΩ₀).2.2.2.2.2.2.1 x hx).2.1

/-- Reconstruction of a collar point `x` from its tubular coordinates `(P x, d x)`. -/
theorem eq_tubularProj_add_smul {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ tubularCollar hn hΩ₀) :
    x = tubularProj hn hΩ₀ x +
      tubularSignedDist hn hΩ₀ x •
        c1OutwardNormal (by omega) Ω₀ (tubularProj hn hΩ₀ x) :=
  ((tubular_bijective_and_smooth hn hΩ₀).2.2.2.2.2.2.1 x hx).2.2

/-- Within the tubular collar, interior points of `Ω₀` are characterized by `d x < 0`. -/
theorem mem_domain_iff_tubularSignedDist_neg {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ tubularCollar hn hΩ₀) :
    x ∈ Ω₀ ↔ tubularSignedDist hn hΩ₀ x < 0 :=
  ((tubular_bijective_and_smooth hn hΩ₀).2.2.2.2.2.2.2 x hx).1

/-- Within the tubular collar, boundary points of `Ω₀` are characterized by `d x = 0`. -/
theorem mem_frontier_iff_tubularSignedDist_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ tubularCollar hn hΩ₀) :
    x ∈ frontier Ω₀ ↔ tubularSignedDist hn hΩ₀ x = 0 :=
  ((tubular_bijective_and_smooth hn hΩ₀).2.2.2.2.2.2.2 x hx).2.1

/-- Within the tubular collar, exterior points `(closure Ω₀)ᶜ` are characterized by `0 < d x`. -/
theorem mem_compl_closure_iff_tubularSignedDist_pos {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ tubularCollar hn hΩ₀) :
    x ∈ (closure Ω₀)ᶜ ↔ 0 < tubularSignedDist hn hΩ₀ x :=
  ((tubular_bijective_and_smooth hn hΩ₀).2.2.2.2.2.2.2 x hx).2.2

/-- Uniqueness of normal-collar coordinates `(z, s)` on `frontier Ω₀ × (-δ₀, δ₀)`. -/
theorem tubularCollar_inj {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {z₁ z₂ : EuclideanSpace ℝ (Fin n)} (hz₁ : z₁ ∈ frontier Ω₀) (hz₂ : z₂ ∈ frontier Ω₀)
    {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀))
    (hs₂ : s₂ ∈ Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀))
    (heq : z₁ + s₁ • c1OutwardNormal (by omega) Ω₀ z₁ =
      z₂ + s₂ • c1OutwardNormal (by omega) Ω₀ z₂) :
    z₁ = z₂ ∧ s₁ = s₂ := by
  have hp := congrArg (tubularProj hn hΩ₀) heq
  have hd := congrArg (tubularSignedDist hn hΩ₀) heq
  rw [((tubular_bijective_and_smooth hn hΩ₀).2.2.2.2.2.1 z₁ hz₁ s₁ hs₁).1,
    ((tubular_bijective_and_smooth hn hΩ₀).2.2.2.2.2.1 z₂ hz₂ s₂ hs₂).1] at hp
  rw [((tubular_bijective_and_smooth hn hΩ₀).2.2.2.2.2.1 z₁ hz₁ s₁ hs₁).2,
    ((tubular_bijective_and_smooth hn hΩ₀).2.2.2.2.2.1 z₂ hz₂ s₂ hs₂).2] at hd
  exact ⟨hp, hd⟩

@[simp]
theorem tubularProj_add_smul {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω₀)
    {s : ℝ} (hs : s ∈ Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀)) :
    tubularProj hn hΩ₀ (z + s • c1OutwardNormal (by omega) Ω₀ z) = z :=
  ((tubular_bijective_and_smooth hn hΩ₀).2.2.2.2.2.1 z hz s hs).1

@[simp]
theorem tubularSignedDist_add_smul {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω₀)
    {s : ℝ} (hs : s ∈ Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀)) :
    tubularSignedDist hn hΩ₀ (z + s • c1OutwardNormal (by omega) Ω₀ z) = s :=
  ((tubular_bijective_and_smooth hn hΩ₀).2.2.2.2.2.1 z hz s hs).2

@[simp]
theorem tubularProj_of_mem_frontier {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω₀) :
    tubularProj hn hΩ₀ z = z := by
  have h0 : (0 : ℝ) ∈ Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀) :=
    ⟨neg_lt_zero.mpr (tubularCollarRadius_pos hn hΩ₀), tubularCollarRadius_pos hn hΩ₀⟩
  simpa using tubularProj_add_smul hn hΩ₀ hz h0

@[simp]
theorem tubularSignedDist_of_mem_frontier {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω₀) :
    tubularSignedDist hn hΩ₀ z = 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀) :=
    ⟨neg_lt_zero.mpr (tubularCollarRadius_pos hn hΩ₀), tubularCollarRadius_pos hn hΩ₀⟩
  simpa using tubularSignedDist_add_smul hn hΩ₀ hz h0

end TubularCollar

end TauCeti.PDE

end
