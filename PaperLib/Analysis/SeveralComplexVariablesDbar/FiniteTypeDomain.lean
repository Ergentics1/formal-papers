module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Analysis.SeveralComplexVariablesDbar.FiniteTypeDomain.UnitBallSupportBumping

/-!
# Real-Analytic Finite-Type Domains, Normal Coordinate Splitting, and Support Bumping

Foundations (under standard Lean axioms) for real-analytic boundaries, local defining functions,
D'Angelo `1`-type,
bounded real-analytic pseudoconvex finite-type domains, the Siegel paraboloid, normal-tangential
coordinate splitting, and local / intermediate boundary support bumping in `namespace Complex`.

## Main declarations

* `Complex.IsComparableOn`: two-sided positive comparability with reflexivity, symmetry,
  transitivity, and subset restriction.
* `Complex.IsDefiningFunctionAt`, `Complex.HasRealAnalyticBoundary`: local `C^2` defining
  functions, real-analytic boundaries, and extraction of local defining functions.
* `Complex.HasDAngeloOneTypeAtMost`, `Complex.IsDAngeloType`,
  `Complex.IsBoundedRealAnalyticPseudoconvexDomain`,
  `Complex.IsBoundedRealAnalyticFiniteTypeDomain`: D'Angelo `1`-type via vanishing orders along
  nonconstant holomorphic disc germs, sharp global type, and bounded real-analytic domain classes.
* `Complex.euclideanTail`, `Complex.normalSplitCLE`, `Complex.normalSupportFn`,
  `Complex.siegelParaboloid`: normal-tangential splitting `ℂ^{m+1} ≃L[ℂ] ℂ × ℂ^m`, canonical
  normal support barrier, and unboundedness obstructions on the Siegel paraboloid.
* `Complex.IsBoundaryBumpingAt`, `Complex.IsLocallyBumpableAt`,
  `Complex.HasLocalSupportBumpingAt`, `Complex.HasUniformLocalSupportBumping`,
  `Complex.HasIntermediateSupportBumpingAt`, `Complex.HasUniformIntermediateSupportBumping`:
  pseudoconvex boundary bumping and nested intermediate support bumping interfaces.
* Unit-ball base cases and sharpness obstructions: real-analytic boundary, pseudoconvexity,
  sharp D'Angelo `1`-type `2` (`dim ≥ 2`), uniform intermediate support bumping, exterior-ball
  Kontinuitätssatz obstruction (`dim ≥ 2`), and Levi-flat half-space infinite-type obstruction.
-/

@[expose] public section

open Bornology Filter Metric Set
open scoped ContDiff Topology

namespace Complex

/-! ### Two-Sided Positive Comparability -/

section Comparability

/-- Two real-valued functions `f, g : α → ℝ` are **comparable on `S`** if there exist positive
constants `c₁, c₂ > 0` such that `c₁ * g x ≤ f x ≤ c₂ * g x` for all `x ∈ S`. -/
def IsComparableOn {α : Type*} (S : Set α) (f g : α → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x ∈ S, c₁ * g x ≤ f x ∧ f x ≤ c₂ * g x

/-- Explicit unfolding of `Complex.IsComparableOn`. -/
theorem isComparableOn_def {α : Type*} (S : Set α) (f g : α → ℝ) :
    IsComparableOn S f g =
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x ∈ S, c₁ * g x ≤ f x ∧ f x ≤ c₂ * g x := rfl

/-- Characterization of `IsComparableOn`. -/
@[simp, grind =] theorem isComparableOn_iff {α : Type*} {S : Set α} {f g : α → ℝ} :
    IsComparableOn S f g ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x ∈ S, c₁ * g x ≤ f x ∧ f x ≤ c₂ * g x := Iff.rfl

/-- Reflexivity of `Complex.IsComparableOn`. -/
theorem isComparableOn_refl {α : Type*} (S : Set α) (f : α → ℝ) : IsComparableOn S f f :=
  ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Symmetry of `Complex.IsComparableOn`. -/
theorem IsComparableOn.symm {α : Type*} {S : Set α} {f g : α → ℝ}
    (h : IsComparableOn S f g) : IsComparableOn S g f := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hfg⟩ := h
  refine ⟨c₂⁻¹, c₁⁻¹, inv_pos.mpr hc₂, inv_pos.mpr hc₁, fun x hx ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hfg x hx
  exact ⟨(inv_mul_le_iff₀ hc₂).mpr hhi, (le_inv_mul_iff₀ hc₁).mpr hlo⟩

/-- Transitivity of `Complex.IsComparableOn`. -/
theorem IsComparableOn.trans {α : Type*} {S : Set α} {f g h : α → ℝ}
    (hfg : IsComparableOn S f g) (hgh : IsComparableOn S g h) : IsComparableOn S f h := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h1⟩ := hfg; obtain ⟨d₁, d₂, hd₁, hd₂, h2⟩ := hgh
  refine ⟨c₁ * d₁, c₂ * d₂, mul_pos hc₁ hd₁, mul_pos hc₂ hd₂, fun x hx ↦ ?_⟩
  obtain ⟨hf_lo, hf_hi⟩ := h1 x hx; obtain ⟨hg_lo, hg_hi⟩ := h2 x hx
  exact ⟨by nlinarith, by nlinarith⟩

/-- Restriction of `Complex.IsComparableOn` to a subset. -/
theorem IsComparableOn.mono {α : Type*} {S₁ S₂ : Set α} {f g : α → ℝ}
    (h : IsComparableOn S₂ f g) (hS : S₁ ⊆ S₂) : IsComparableOn S₁ f g := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hfg⟩ := h
  exact ⟨c₁, c₂, hc₁, hc₂, fun x hx ↦ hfg x (hS hx)⟩

end Comparability

/-! ### Local Defining Functions and Real-Analytic Boundaries -/

section DefiningFunctions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A real-valued function `r : E → ℝ` is a **local `C^2` defining function** of `Ω ⊆ E` at
`p ∈ frontier Ω` on an open neighborhood `U ∋ p` if `r` is `C^2` on `U`, has `fderiv ℝ r p ≠ 0`,
and cuts out `Ω ∩ U = {z ∈ U | r z < 0}` and `frontier Ω ∩ U = {z ∈ U | r z = 0}`. -/
def IsDefiningFunctionAt (Ω : Set E) (p : E) (U : Set E) (r : E → ℝ) : Prop :=
  IsOpen U ∧ p ∈ frontier Ω ∧ p ∈ U ∧ ContDiffOn ℝ 2 r U ∧
    Ω ∩ U = {z ∈ U | r z < 0} ∧ frontier Ω ∩ U = {z ∈ U | r z = 0} ∧ fderiv ℝ r p ≠ 0

/-- Explicit unfolding of `Complex.IsDefiningFunctionAt`. -/
theorem isDefiningFunctionAt_def (Ω : Set E) (p : E) (U : Set E) (r : E → ℝ) :
    IsDefiningFunctionAt Ω p U r =
      (IsOpen U ∧ p ∈ frontier Ω ∧ p ∈ U ∧ ContDiffOn ℝ 2 r U ∧
        Ω ∩ U = {z ∈ U | r z < 0} ∧ frontier Ω ∩ U = {z ∈ U | r z = 0} ∧
        fderiv ℝ r p ≠ 0) := rfl

/-- Characterization of `IsDefiningFunctionAt`. -/
@[simp, grind =] theorem isDefiningFunctionAt_iff {Ω : Set E} {p : E} {U : Set E} {r : E → ℝ} :
    IsDefiningFunctionAt Ω p U r ↔
      IsOpen U ∧ p ∈ frontier Ω ∧ p ∈ U ∧ ContDiffOn ℝ 2 r U ∧
        Ω ∩ U = {z ∈ U | r z < 0} ∧ frontier Ω ∩ U = {z ∈ U | r z = 0} ∧
        fderiv ℝ r p ≠ 0 := Iff.rfl

/-- The neighborhood `U` of a local defining function is open. -/
theorem IsDefiningFunctionAt.isOpen {Ω : Set E} {p : E} {U : Set E} {r : E → ℝ}
    (h : IsDefiningFunctionAt Ω p U r) : IsOpen U := h.1

/-- The base point `p` of a local defining function lies on `frontier Ω`. -/
theorem IsDefiningFunctionAt.mem_frontier {Ω : Set E} {p : E} {U : Set E} {r : E → ℝ}
    (h : IsDefiningFunctionAt Ω p U r) : p ∈ frontier Ω := h.2.1

/-- The base point `p` belongs to the defining-function neighborhood `U`. -/
theorem IsDefiningFunctionAt.mem_nhd {Ω : Set E} {p : E} {U : Set E} {r : E → ℝ}
    (h : IsDefiningFunctionAt Ω p U r) : p ∈ U := h.2.2.1

/-- A local defining function `r` is `C²` over `ℝ` on `U`. -/
theorem IsDefiningFunctionAt.contDiffOn {Ω : Set E} {p : E} {U : Set E} {r : E → ℝ}
    (h : IsDefiningFunctionAt Ω p U r) : ContDiffOn ℝ 2 r U := h.2.2.2.1

/-- Inside `U`, `Ω` is the strict sublevel set `{z ∈ U | r z < 0}`. -/
theorem IsDefiningFunctionAt.inter_eq {Ω : Set E} {p : E} {U : Set E} {r : E → ℝ}
    (h : IsDefiningFunctionAt Ω p U r) : Ω ∩ U = {z ∈ U | r z < 0} := h.2.2.2.2.1

/-- Inside `U`, `frontier Ω` is the zero locus `{z ∈ U | r z = 0}`. -/
theorem IsDefiningFunctionAt.frontier_inter_eq {Ω : Set E} {p : E} {U : Set E} {r : E → ℝ}
    (h : IsDefiningFunctionAt Ω p U r) : frontier Ω ∩ U = {z ∈ U | r z = 0} := h.2.2.2.2.2.1

/-- The real Fréchet derivative of a local defining function is nonzero at `p`. -/
theorem IsDefiningFunctionAt.fderiv_ne_zero {Ω : Set E} {p : E} {U : Set E} {r : E → ℝ}
    (h : IsDefiningFunctionAt Ω p U r) : fderiv ℝ r p ≠ 0 := h.2.2.2.2.2.2

/-- For `z ∈ U`, membership `z ∈ Ω` is equivalent to `r z < 0`. -/
theorem IsDefiningFunctionAt.mem_inter_iff {Ω : Set E} {p : E} {U : Set E} {r : E → ℝ}
    (h : IsDefiningFunctionAt Ω p U r) {z : E} (hz : z ∈ U) : z ∈ Ω ↔ r z < 0 := by
  simpa [hz] using Set.ext_iff.mp h.inter_eq z

/-- For `z ∈ U`, membership `z ∈ frontier Ω` is equivalent to `r z = 0`. -/
theorem IsDefiningFunctionAt.mem_frontier_iff {Ω : Set E} {p : E} {U : Set E} {r : E → ℝ}
    (h : IsDefiningFunctionAt Ω p U r) {z : E} (hz : z ∈ U) : z ∈ frontier Ω ↔ r z = 0 := by
  simpa [hz] using Set.ext_iff.mp h.frontier_inter_eq z

/-- A local defining function vanishes at its base boundary point `p`. -/
theorem IsDefiningFunctionAt.apply_eq_zero {Ω : Set E} {p : E} {U : Set E} {r : E → ℝ}
    (h : IsDefiningFunctionAt Ω p U r) : r p = 0 :=
  (h.mem_frontier_iff h.mem_nhd).mp h.mem_frontier

/-- A local defining function `r` is real-differentiable at `p`. -/
theorem IsDefiningFunctionAt.differentiableAt {Ω : Set E} {p : E} {U : Set E} {r : E → ℝ}
    (h : IsDefiningFunctionAt Ω p U r) : DifferentiableAt ℝ r p :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds h.mem_nhd)).differentiableAt (by norm_num)

/-- Restricting a local defining function to a smaller open neighborhood of `p`. -/
theorem IsDefiningFunctionAt.shrink_nhd {Ω : Set E} {p : E} {U U' : Set E} {r : E → ℝ}
    (h : IsDefiningFunctionAt Ω p U r) (hU' : IsOpen U') (hpU' : p ∈ U') (hsub : U' ⊆ U) :
    IsDefiningFunctionAt Ω p U' r := by
  refine ⟨hU', h.mem_frontier, hpU', h.contDiffOn.mono hsub, ?_, ?_, h.fderiv_ne_zero⟩
  · ext z; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨hzΩ, hzU'⟩ ↦ ⟨hzU', (h.mem_inter_iff (hsub hzU')).mp hzΩ⟩,
      fun ⟨hzU', hrz⟩ ↦ ⟨(h.mem_inter_iff (hsub hzU')).mpr hrz, hzU'⟩⟩
  · ext z; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨hzF, hzU'⟩ ↦ ⟨hzU', (h.mem_frontier_iff (hsub hzU')).mp hzF⟩,
      fun ⟨hzU', hrz⟩ ↦ ⟨(h.mem_frontier_iff (hsub hzU')).mpr hrz, hzU'⟩⟩

/-- An open subset `Ω ⊆ E` **has real-analytic boundary** if every boundary point `p ∈ frontier Ω`
admits an open neighborhood `U ∋ p` and a real-analytic function `r : E → ℝ` on `U` with
`fderiv ℝ r p ≠ 0` cutting out `Ω ∩ U = {z ∈ U | r z < 0}`. -/
def HasRealAnalyticBoundary (Ω : Set E) : Prop :=
  IsOpen Ω ∧ ∀ p ∈ frontier Ω, ∃ (U : Set E) (r : E → ℝ),
    IsOpen U ∧ p ∈ U ∧ AnalyticOnNhd ℝ r U ∧ fderiv ℝ r p ≠ 0 ∧ Ω ∩ U = {z ∈ U | r z < 0}

/-- Explicit unfolding of `Complex.HasRealAnalyticBoundary`. -/
theorem hasRealAnalyticBoundary_def (Ω : Set E) :
    HasRealAnalyticBoundary Ω = (IsOpen Ω ∧ ∀ p ∈ frontier Ω, ∃ (U : Set E) (r : E → ℝ),
      IsOpen U ∧ p ∈ U ∧ AnalyticOnNhd ℝ r U ∧ fderiv ℝ r p ≠ 0 ∧
        Ω ∩ U = {z ∈ U | r z < 0}) := rfl

/-- Characterization of `HasRealAnalyticBoundary`. -/
@[simp, grind =] theorem hasRealAnalyticBoundary_iff {Ω : Set E} :
    HasRealAnalyticBoundary Ω ↔ IsOpen Ω ∧ ∀ p ∈ frontier Ω, ∃ (U : Set E) (r : E → ℝ),
      IsOpen U ∧ p ∈ U ∧ AnalyticOnNhd ℝ r U ∧ fderiv ℝ r p ≠ 0 ∧
        Ω ∩ U = {z ∈ U | r z < 0} := Iff.rfl

/-- A domain with a real-analytic boundary is open. -/
theorem HasRealAnalyticBoundary.isOpen {Ω : Set E} (h : HasRealAnalyticBoundary Ω) : IsOpen Ω :=
  h.1

/-- Every boundary point of an open set with real-analytic boundary admits a local real-analytic
`C^2` defining function cutting out both `Ω` and `frontier Ω`. -/
theorem HasRealAnalyticBoundary.exists_isDefiningFunctionAt {Ω : Set E}
    (hΩ : HasRealAnalyticBoundary Ω) {p : E} (hp : p ∈ frontier Ω) :
    ∃ (U : Set E) (r : E → ℝ), AnalyticOnNhd ℝ r U ∧ IsDefiningFunctionAt Ω p U r := by
  obtain ⟨U, r, hU_open, hpU, hr_an, hr_fderiv, hcut⟩ := hΩ.2 p hp
  have hr_cd : ContDiffOn ℝ 2 r U := hr_an.contDiffOn hU_open.uniqueDiffOn
  have hfd_cont : ContinuousOn (fderiv ℝ r) U :=
    (hr_cd.fderiv_of_isOpen hU_open (m := 1) (by norm_num)).continuousOn
  let U' : Set E := U ∩ {z | fderiv ℝ r z ≠ 0}
  have hU'_open : IsOpen U' := hfd_cont.isOpen_inter_preimage hU_open isOpen_ne
  have hsub : U' ⊆ U := inter_subset_left
  have hmem_iff (z : E) (hz : z ∈ U) : z ∈ Ω ↔ r z < 0 := by
    simpa [hz] using Set.ext_iff.mp hcut z
  refine ⟨U', r, hr_an.mono hsub, hU'_open, hp, ⟨hpU, hr_fderiv⟩, hr_cd.mono hsub, ?_, ?_,
    hr_fderiv⟩
  · ext z; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨hzΩ, hzU'⟩ ↦ ⟨hzU', (hmem_iff z (hsub hzU')).mp hzΩ⟩,
      fun ⟨hzU', hrz⟩ ↦ ⟨(hmem_iff z (hsub hzU')).mpr hrz, hzU'⟩⟩
  · ext z; simp only [mem_ofPred_eq]; constructor
    · rintro ⟨hzF, hzU'⟩
      refine ⟨hzU', le_antisymm ?_ ?_⟩
      · by_contra hpos; push Not at hpos
        have hopen_pos : IsOpen (U ∩ {w | 0 < r w}) :=
          hr_an.continuousOn.isOpen_inter_preimage hU_open isOpen_Ioi
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hzF.1 _ hopen_pos ⟨hsub hzU', hpos⟩
        exact not_lt_of_gt hw1.2 ((hmem_iff w hw1.1).mp hw2)
      · by_contra hneg; push Not at hneg
        exact hzF.2 (hΩ.isOpen.interior_eq.symm ▸ (hmem_iff z (hsub hzU')).mpr hneg)
    · rintro ⟨hzU', hrz⟩
      have hz_not : z ∉ Ω := fun hzΩ ↦ lt_irrefl (0 : ℝ) (hrz ▸ (hmem_iff z (hsub hzU')).mp hzΩ)
      refine ⟨⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, hΩ.isOpen.interior_eq.symm ▸ hz_not⟩,
        hzU'⟩
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, fderiv ℝ r z v₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hzU'.2 (ContinuousLinearMap.ext hall)
      let v : E := if fderiv ℝ r z v₀ < 0 then v₀ else -v₀
      have hv_neg : fderiv ℝ r z v < 0 := by
        dsimp only [v]; split_ifs with hlt
        · exact hlt
        · rw [map_neg]; exact neg_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hlt) hv₀.symm)
      have hline : HasDerivAt (fun t : ℝ ↦ r (z + t • v)) (fderiv ℝ r z v) 0 := by
        have hpath : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
        have hrf : HasFDerivAt r (fderiv ℝ r z) (z + (0 : ℝ) • v) := by
          simpa using (hr_an z (hsub hzU')).differentiableAt.hasFDerivAt
        exact hrf.comp_hasDerivAt 0 hpath
      have hratio : Tendsto (fun t : ℝ ↦ (r (z + t • v) - r z) / t) (𝓝[>] (0 : ℝ))
          (𝓝 (fderiv ℝ r z v)) := by
        have h := (hasDerivAt_iff_tendsto_slope.mp hline).mono_left
          (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun _ ht ↦ ne_of_gt ht))
        exact h.congr fun t ↦ by simp [slope_def_field]
      have hlt_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (r (z + t • v) - r z) / t < 0 :=
        hratio.eventually (Iio_mem_nhds hv_neg)
      have hU_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), z + t • v ∈ U := by
        have hc : ContinuousAt (fun t : ℝ ↦ z + t • v) 0 := by fun_prop
        exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (by simpa using hU_open.mem_nhds (hsub hzU'))
      have hdist_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), dist z (z + t • v) < ε := by
        have hc : ContinuousAt (fun t : ℝ ↦ dist z (z + t • v)) 0 := by fun_prop
        have hmem : Iio ε ∈ 𝓝 (dist z (z + (0 : ℝ) • v)) := by
          simpa [dist_self] using Iio_mem_nhds hε
        exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually hmem
      have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht_pos, ht_neg, ht_U, ht_dist⟩ :=
        (hpos_ev.and (hlt_ev.and (hU_ev.and hdist_ev))).exists
      rw [hrz, sub_zero] at ht_neg
      have hrt : r (z + t • v) < 0 :=
        (div_neg_iff.mp ht_neg).elim (fun h ↦ absurd h.2 (not_lt.mpr ht_pos.le)) (·.1)
      exact ⟨z + t • v, (hmem_iff _ ht_U).mpr hrt, ht_dist⟩

end DefiningFunctions

/-! ### D'Angelo `1`-Type and Bounded Real-Analytic Finite-Type Domains -/

section DAngeloType
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A subset `Ω ⊆ E` has **D'Angelo `1`-type at most `Δ` at `p`** if `Ω` admits a local `C^2`
defining function `r` at `p` on an open neighborhood `U` such that along every nonconstant
holomorphic disc germ `γ : (ℂ, 0) → (E, p)`, vanishing of `r ∘ γ` to order `k` at `0` implies
`(k : ℝ) ≤ Δ * (analyticOrderNatAt (fun ζ ↦ γ ζ - p) 0 : ℝ)`. -/
def HasDAngeloOneTypeAtMost (Ω : Set E) (p : E) (Δ : ℝ) : Prop :=
  ∃ (U : Set E) (r : E → ℝ), IsDefiningFunctionAt Ω p U r ∧
    ∀ γ : ℂ → E, AnalyticAt ℂ γ 0 → γ 0 = p → analyticOrderAt (fun ζ ↦ γ ζ - p) 0 ≠ ⊤ →
      ∀ k : ℕ, Asymptotics.IsBigO (𝓝 (0 : ℂ)) (r ∘ γ) (fun ζ : ℂ ↦ ‖ζ‖ ^ k) →
        (k : ℝ) ≤ Δ * (analyticOrderNatAt (fun ζ ↦ γ ζ - p) 0 : ℝ)

/-- Explicit unfolding of `Complex.HasDAngeloOneTypeAtMost`. -/
theorem hasDAngeloOneTypeAtMost_def (Ω : Set E) (p : E) (Δ : ℝ) :
    HasDAngeloOneTypeAtMost Ω p Δ =
      ∃ (U : Set E) (r : E → ℝ), IsDefiningFunctionAt Ω p U r ∧
        ∀ γ : ℂ → E, AnalyticAt ℂ γ 0 → γ 0 = p → analyticOrderAt (fun ζ ↦ γ ζ - p) 0 ≠ ⊤ →
          ∀ k : ℕ, Asymptotics.IsBigO (𝓝 (0 : ℂ)) (r ∘ γ) (fun ζ : ℂ ↦ ‖ζ‖ ^ k) →
            (k : ℝ) ≤ Δ * (analyticOrderNatAt (fun ζ ↦ γ ζ - p) 0 : ℝ) := rfl

/-- Characterization of `HasDAngeloOneTypeAtMost`. -/
@[simp, grind =] theorem hasDAngeloOneTypeAtMost_iff {Ω : Set E} {p : E} {Δ : ℝ} :
    HasDAngeloOneTypeAtMost Ω p Δ ↔
      ∃ (U : Set E) (r : E → ℝ), IsDefiningFunctionAt Ω p U r ∧
        ∀ γ : ℂ → E, AnalyticAt ℂ γ 0 → γ 0 = p → analyticOrderAt (fun ζ ↦ γ ζ - p) 0 ≠ ⊤ →
          ∀ k : ℕ, Asymptotics.IsBigO (𝓝 (0 : ℂ)) (r ∘ γ) (fun ζ : ℂ ↦ ‖ζ‖ ^ k) →
            (k : ℝ) ≤ Δ * (analyticOrderNatAt (fun ζ ↦ γ ζ - p) 0 : ℝ) := Iff.rfl

/-- Monotonicity of `Complex.HasDAngeloOneTypeAtMost` in the type upper bound `Δ`. -/
theorem HasDAngeloOneTypeAtMost.mono {Ω : Set E} {p : E} {Δ₁ Δ₂ : ℝ}
    (h : HasDAngeloOneTypeAtMost Ω p Δ₁) (hΔ : Δ₁ ≤ Δ₂) :
    HasDAngeloOneTypeAtMost Ω p Δ₂ := by
  obtain ⟨U, r, hdef, hbound⟩ := h
  exact ⟨U, r, hdef, fun γ hγ hγ0 hne k hk ↦
    (hbound γ hγ hγ0 hne k hk).trans (mul_le_mul_of_nonneg_right hΔ (Nat.cast_nonneg _))⟩

/-- A subset `Ω ⊆ E` has **sharp global D'Angelo `1`-type `Δ`** if `frontier Ω` is nonempty, every
`p ∈ frontier Ω` has D'Angelo `1`-type at most `Δ`, and `Δ` is the least such real upper bound. -/
def IsDAngeloType (Ω : Set E) (Δ : ℝ) : Prop :=
  (frontier Ω).Nonempty ∧ (∀ p ∈ frontier Ω, HasDAngeloOneTypeAtMost Ω p Δ) ∧
    (∀ Δ' : ℝ, (∀ p ∈ frontier Ω, HasDAngeloOneTypeAtMost Ω p Δ') → Δ ≤ Δ')

/-- Explicit unfolding of `Complex.IsDAngeloType`. -/
theorem isDAngeloType_def (Ω : Set E) (Δ : ℝ) :
    IsDAngeloType Ω Δ = ((frontier Ω).Nonempty ∧
      (∀ p ∈ frontier Ω, HasDAngeloOneTypeAtMost Ω p Δ) ∧
      (∀ Δ' : ℝ, (∀ p ∈ frontier Ω, HasDAngeloOneTypeAtMost Ω p Δ') → Δ ≤ Δ')) := rfl

/-- Characterization of `IsDAngeloType`. -/
@[simp, grind =] theorem isDAngeloType_iff {Ω : Set E} {Δ : ℝ} :
    IsDAngeloType Ω Δ ↔ (frontier Ω).Nonempty ∧
      (∀ p ∈ frontier Ω, HasDAngeloOneTypeAtMost Ω p Δ) ∧
      (∀ Δ' : ℝ, (∀ p ∈ frontier Ω, HasDAngeloOneTypeAtMost Ω p Δ') → Δ ≤ Δ') := Iff.rfl

/-- A domain of D'Angelo `1`-type `Δ` has nonempty boundary. -/
theorem IsDAngeloType.frontier_nonempty {Ω : Set E} {Δ : ℝ} (h : IsDAngeloType Ω Δ) :
    (frontier Ω).Nonempty := h.1

/-- Every boundary point of a domain of D'Angelo `1`-type `Δ` has `1`-type at most `Δ`. -/
theorem IsDAngeloType.le_at {Ω : Set E} {Δ : ℝ} (h : IsDAngeloType Ω Δ) {p : E}
    (hp : p ∈ frontier Ω) : HasDAngeloOneTypeAtMost Ω p Δ := h.2.1 p hp

/-- `IsDAngeloType Ω Δ` is the least uniform upper bound on boundary D'Angelo `1`-types. -/
theorem IsDAngeloType.le_of_forall {Ω : Set E} {Δ Δ' : ℝ} (h : IsDAngeloType Ω Δ)
    (h' : ∀ p ∈ frontier Ω, HasDAngeloOneTypeAtMost Ω p Δ') : Δ ≤ Δ' := h.2.2 Δ' h'

/-- Uniqueness of the sharp global D'Angelo `1`-type. -/
theorem IsDAngeloType.unique {Ω : Set E} {Δ₁ Δ₂ : ℝ}
    (h₁ : IsDAngeloType Ω Δ₁) (h₂ : IsDAngeloType Ω Δ₂) : Δ₁ = Δ₂ :=
  le_antisymm (h₁.le_of_forall h₂.2.1) (h₂.le_of_forall h₁.2.1)

/-- A subset `Ω ⊆ E` is a **bounded real-analytic pseudoconvex domain** if it is nonempty, bounded,
pseudoconvex (`Complex.IsPseudoconvex`), and has real-analytic boundary. -/
def IsBoundedRealAnalyticPseudoconvexDomain (Ω : Set E) : Prop :=
  Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ IsPseudoconvex Ω ∧ HasRealAnalyticBoundary Ω

/-- Explicit unfolding of `Complex.IsBoundedRealAnalyticPseudoconvexDomain`. -/
theorem isBoundedRealAnalyticPseudoconvexDomain_def (Ω : Set E) :
    IsBoundedRealAnalyticPseudoconvexDomain Ω =
      (Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ IsPseudoconvex Ω ∧ HasRealAnalyticBoundary Ω) := rfl

/-- Characterization of `IsBoundedRealAnalyticPseudoconvexDomain`. -/
@[simp, grind =] theorem isBoundedRealAnalyticPseudoconvexDomain_iff {Ω : Set E} :
    IsBoundedRealAnalyticPseudoconvexDomain Ω ↔
      Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ IsPseudoconvex Ω ∧ HasRealAnalyticBoundary Ω := Iff.rfl

/-- A bounded real-analytic pseudoconvex domain is nonempty. -/
theorem IsBoundedRealAnalyticPseudoconvexDomain.nonempty {Ω : Set E}
    (hΩ : IsBoundedRealAnalyticPseudoconvexDomain Ω) : Ω.Nonempty := hΩ.1

/-- A bounded real-analytic pseudoconvex domain is bounded. -/
theorem IsBoundedRealAnalyticPseudoconvexDomain.isBounded {Ω : Set E}
    (hΩ : IsBoundedRealAnalyticPseudoconvexDomain Ω) : Bornology.IsBounded Ω := hΩ.2.1

/-- A bounded real-analytic pseudoconvex domain is pseudoconvex. -/
theorem IsBoundedRealAnalyticPseudoconvexDomain.isPseudoconvex {Ω : Set E}
    (hΩ : IsBoundedRealAnalyticPseudoconvexDomain Ω) : IsPseudoconvex Ω := hΩ.2.2.1

/-- A bounded real-analytic pseudoconvex domain has a real-analytic boundary. -/
theorem IsBoundedRealAnalyticPseudoconvexDomain.hasRealAnalyticBoundary {Ω : Set E}
    (hΩ : IsBoundedRealAnalyticPseudoconvexDomain Ω) : HasRealAnalyticBoundary Ω := hΩ.2.2.2

/-- A bounded real-analytic pseudoconvex domain is open. -/
theorem IsBoundedRealAnalyticPseudoconvexDomain.isOpen {Ω : Set E}
    (hΩ : IsBoundedRealAnalyticPseudoconvexDomain Ω) : IsOpen Ω := hΩ.isPseudoconvex.isOpen

/-- On a proper complex normed space, every bounded real-analytic pseudoconvex domain has compact
closure. -/
theorem IsBoundedRealAnalyticPseudoconvexDomain.isCompact_closure [ProperSpace E] {Ω : Set E}
    (hΩ : IsBoundedRealAnalyticPseudoconvexDomain Ω) : IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure

/-- A subset `Ω ⊆ E` is a **bounded real-analytic finite-type domain** of sharp D'Angelo `1`-type
`Δ` if it is a bounded real-analytic pseudoconvex domain and satisfies `IsDAngeloType Ω Δ`. -/
def IsBoundedRealAnalyticFiniteTypeDomain (Ω : Set E) (Δ : ℝ) : Prop :=
  IsBoundedRealAnalyticPseudoconvexDomain Ω ∧ IsDAngeloType Ω Δ

/-- Explicit unfolding of `Complex.IsBoundedRealAnalyticFiniteTypeDomain`. -/
theorem isBoundedRealAnalyticFiniteTypeDomain_def (Ω : Set E) (Δ : ℝ) :
    IsBoundedRealAnalyticFiniteTypeDomain Ω Δ =
      (IsBoundedRealAnalyticPseudoconvexDomain Ω ∧ IsDAngeloType Ω Δ) := rfl

/-- Characterization of `IsBoundedRealAnalyticFiniteTypeDomain`. -/
@[simp, grind =] theorem isBoundedRealAnalyticFiniteTypeDomain_iff {Ω : Set E} {Δ : ℝ} :
    IsBoundedRealAnalyticFiniteTypeDomain Ω Δ ↔
      IsBoundedRealAnalyticPseudoconvexDomain Ω ∧ IsDAngeloType Ω Δ := Iff.rfl

/-- Forget the finite-type datum of a bounded real-analytic finite-type domain. -/
theorem IsBoundedRealAnalyticFiniteTypeDomain.toPseudoconvex {Ω : Set E} {Δ : ℝ}
    (hΩ : IsBoundedRealAnalyticFiniteTypeDomain Ω Δ) :
    IsBoundedRealAnalyticPseudoconvexDomain Ω := hΩ.1

/-- Extract `IsDAngeloType Ω Δ` from `IsBoundedRealAnalyticFiniteTypeDomain Ω Δ`. -/
theorem IsBoundedRealAnalyticFiniteTypeDomain.isDAngeloType {Ω : Set E} {Δ : ℝ}
    (hΩ : IsBoundedRealAnalyticFiniteTypeDomain Ω Δ) : IsDAngeloType Ω Δ := hΩ.2

/-- A bounded real-analytic finite-type domain is nonempty. -/
theorem IsBoundedRealAnalyticFiniteTypeDomain.nonempty {Ω : Set E} {Δ : ℝ}
    (hΩ : IsBoundedRealAnalyticFiniteTypeDomain Ω Δ) : Ω.Nonempty := hΩ.1.nonempty

/-- A bounded real-analytic finite-type domain is bounded. -/
theorem IsBoundedRealAnalyticFiniteTypeDomain.isBounded {Ω : Set E} {Δ : ℝ}
    (hΩ : IsBoundedRealAnalyticFiniteTypeDomain Ω Δ) : Bornology.IsBounded Ω := hΩ.1.isBounded

/-- A bounded real-analytic finite-type domain is open. -/
theorem IsBoundedRealAnalyticFiniteTypeDomain.isOpen {Ω : Set E} {Δ : ℝ}
    (hΩ : IsBoundedRealAnalyticFiniteTypeDomain Ω Δ) : IsOpen Ω := hΩ.1.isOpen

/-- A bounded real-analytic finite-type domain is pseudoconvex. -/
theorem IsBoundedRealAnalyticFiniteTypeDomain.isPseudoconvex {Ω : Set E} {Δ : ℝ}
    (hΩ : IsBoundedRealAnalyticFiniteTypeDomain Ω Δ) : IsPseudoconvex Ω := hΩ.1.isPseudoconvex

/-- A bounded real-analytic finite-type domain has a real-analytic boundary. -/
theorem IsBoundedRealAnalyticFiniteTypeDomain.hasRealAnalyticBoundary {Ω : Set E} {Δ : ℝ}
    (hΩ : IsBoundedRealAnalyticFiniteTypeDomain Ω Δ) : HasRealAnalyticBoundary Ω :=
  hΩ.1.hasRealAnalyticBoundary

/-- The closure of a bounded real-analytic finite-type domain is compact in a proper space. -/
theorem IsBoundedRealAnalyticFiniteTypeDomain.isCompact_closure [ProperSpace E] {Ω : Set E}
    {Δ : ℝ} (hΩ : IsBoundedRealAnalyticFiniteTypeDomain Ω Δ) : IsCompact (closure Ω) :=
  hΩ.1.isCompact_closure

end DAngeloType

/-! ### Normal Coordinate Splitting, Support Barrier, and Siegel Paraboloid -/

section NormalSplitAndSiegel

/-- Tangential tail projection `EuclideanSpace ℂ (Fin (m + 1)) → EuclideanSpace ℂ (Fin m)` dropping
the `0`-th (normal) coordinate. -/
def euclideanTail {m : ℕ} (w : EuclideanSpace ℂ (Fin (m + 1))) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ w.ofLp i.succ)

/-- Explicit unfolding of `Complex.euclideanTail`. -/
theorem euclideanTail_def {m : ℕ} (w : EuclideanSpace ℂ (Fin (m + 1))) :
    euclideanTail w = WithLp.toLp 2 (fun i : Fin m ↦ w.ofLp i.succ) := rfl

/-- Coordinate `i` of `euclideanTail w` is `w.ofLp i.succ`. -/
@[simp, grind =] theorem euclideanTail_apply {m : ℕ} (w : EuclideanSpace ℂ (Fin (m + 1)))
    (i : Fin m) : (euclideanTail w).ofLp i = w.ofLp i.succ := rfl

/-- `euclideanTail` maps `0` to `0`. -/
@[simp, grind =] theorem euclideanTail_zero {m : ℕ} :
    euclideanTail (0 : EuclideanSpace ℂ (Fin (m + 1))) = 0 := by ext i; rfl

/-- Additivity of `euclideanTail`. -/
@[simp, grind =] theorem euclideanTail_add {m : ℕ} (u v : EuclideanSpace ℂ (Fin (m + 1))) :
    euclideanTail (u + v) = euclideanTail u + euclideanTail v := by ext i; rfl

/-- `euclideanTail` preserves subtraction. -/
@[simp, grind =] theorem euclideanTail_sub {m : ℕ} (u v : EuclideanSpace ℂ (Fin (m + 1))) :
    euclideanTail (u - v) = euclideanTail u - euclideanTail v := by ext i; rfl

/-- `euclideanTail` preserves negation. -/
@[simp, grind =] theorem euclideanTail_neg {m : ℕ} (w : EuclideanSpace ℂ (Fin (m + 1))) :
    euclideanTail (-w) = -euclideanTail w := by ext i; rfl

/-- Complex scalar homogeneity of `euclideanTail`. -/
@[simp, grind =] theorem euclideanTail_smul {m : ℕ} (c : ℂ) (w : EuclideanSpace ℂ (Fin (m + 1))) :
    euclideanTail (c • w) = c • euclideanTail w := by ext i; rfl

/-- `euclideanTail` kills the normal coordinate basis vector `EuclideanSpace.single 0 c`. -/
@[simp, grind =] theorem euclideanTail_single_zero {m : ℕ} (c : ℂ) :
    euclideanTail (EuclideanSpace.single (0 : Fin (m + 1)) c) = 0 := by
  ext i; simp [euclideanTail_apply, Fin.succ_ne_zero]

/-- `euclideanTail` shifts a tangential basis vector `single i.succ c` to `single i c`. -/
@[simp, grind =] theorem euclideanTail_single_succ {m : ℕ} (i : Fin m) (c : ℂ) :
    euclideanTail (EuclideanSpace.single i.succ c) = EuclideanSpace.single i c := by
  ext j; simp only [euclideanTail_apply, PiLp.single_apply, Fin.succ_inj]

/-- Pythagorean decomposition `‖w‖ ^ 2 = ‖w.ofLp 0‖ ^ 2 + ‖euclideanTail w‖ ^ 2`. -/
theorem norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq {m : ℕ}
    (w : EuclideanSpace ℂ (Fin (m + 1))) :
    ‖w‖ ^ 2 = ‖w.ofLp 0‖ ^ 2 + ‖euclideanTail w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq w, EuclideanSpace.norm_sq_eq (euclideanTail w), Fin.sum_univ_succ]
  rfl

/-- Canonical continuous `ℂ`-linear equivalence separating the `0`-th normal coordinate from
`Complex.euclideanTail`. -/
noncomputable def normalSplitCLE (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1)) ≃L[ℂ] ℂ × EuclideanSpace ℂ (Fin m) :=
  let fwd : EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ] ℂ × EuclideanSpace ℂ (Fin m) :=
    (EuclideanSpace.proj (𝕜 := ℂ) 0).prod
      ((EuclideanSpace.equiv (Fin m) ℂ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin m ↦ EuclideanSpace.proj (𝕜 := ℂ) i.succ))
  let inv : (ℂ × EuclideanSpace ℂ (Fin m)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 1)) :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℂ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin (m + 1) ↦
        Fin.cases (ContinuousLinearMap.fst ℂ ℂ (EuclideanSpace ℂ (Fin m)))
          (fun i ↦ (EuclideanSpace.proj (𝕜 := ℂ) i).comp
            (ContinuousLinearMap.snd ℂ ℂ (EuclideanSpace ℂ (Fin m)))) j)
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun z ↦ by ext j; refine Fin.cases rfl (fun i ↦ ?_) j; simp [fwd, inv])
    (fun q ↦ Prod.ext rfl (by ext i; simp [fwd, inv]))

/-- Explicit unfolding of `Complex.normalSplitCLE`. -/
theorem normalSplitCLE_def (m : ℕ) (z : EuclideanSpace ℂ (Fin (m + 1))) :
    normalSplitCLE m z = (z.ofLp 0, euclideanTail z) := rfl

/-- Evaluation of `normalSplitCLE m` as `(z.ofLp 0, euclideanTail z)`. -/
@[simp, grind =] theorem normalSplitCLE_apply (m : ℕ) (z : EuclideanSpace ℂ (Fin (m + 1))) :
    normalSplitCLE m z = (z.ofLp 0, euclideanTail z) := rfl

/-- Coordinatewise evaluation of `(Complex.normalSplitCLE m).symm`. -/
theorem normalSplitCLE_symm_apply (m : ℕ) (q : ℂ × EuclideanSpace ℂ (Fin m)) (j : Fin (m + 1)) :
    ((normalSplitCLE m).symm q).ofLp j = Fin.cases q.1 (fun i ↦ q.2.ofLp i) j := by
  refine Fin.cases rfl (fun i ↦ ?_) j; simp [normalSplitCLE]

/-- The `0`-th coordinate of `(normalSplitCLE m).symm q` is `q.1`. -/
@[simp, grind =] theorem normalSplitCLE_symm_ofLp_zero (m : ℕ)
    (q : ℂ × EuclideanSpace ℂ (Fin m)) : ((normalSplitCLE m).symm q).ofLp 0 = q.1 := rfl

/-- The `i.succ`-th coordinate of `(normalSplitCLE m).symm q` is `q.2.ofLp i`. -/
@[simp, grind =] theorem normalSplitCLE_symm_ofLp_succ (m : ℕ)
    (q : ℂ × EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    ((normalSplitCLE m).symm q).ofLp i.succ = q.2.ofLp i := by simp [normalSplitCLE]

/-- `euclideanTail` of `(normalSplitCLE m).symm q` recovers `q.2`. -/
@[simp, grind =] theorem euclideanTail_normalSplitCLE_symm (m : ℕ)
    (q : ℂ × EuclideanSpace ℂ (Fin m)) : euclideanTail ((normalSplitCLE m).symm q) = q.2 := by
  ext i; simp

/-- Pythagorean norm identity for `Complex.normalSplitCLE`. -/
theorem norm_sq_normalSplitCLE (m : ℕ) (z : EuclideanSpace ℂ (Fin (m + 1))) :
    ‖(normalSplitCLE m z).1‖ ^ 2 + ‖(normalSplitCLE m z).2‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [normalSplitCLE_apply, norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq]

/-- Normal-form Cauchy–Fantappiè support barrier
`Φ_{A, F}(p, z) = (p_0 - z_0) - A * F(euclideanTail (p - z))` on `EuclideanSpace ℂ (Fin (m + 1))`
with scale parameter `A : ℝ` and tangential barrier `F : EuclideanSpace ℂ (Fin m) → ℝ`. -/
noncomputable def normalSupportFn {m : ℕ} (A : ℝ) (F : EuclideanSpace ℂ (Fin m) → ℝ)
    (p z : EuclideanSpace ℂ (Fin (m + 1))) : ℂ :=
  (p.ofLp 0 - z.ofLp 0) - ((A * F (euclideanTail (p - z)) : ℝ) : ℂ)

/-- Explicit unfolding of `Complex.normalSupportFn`. -/
theorem normalSupportFn_def {m : ℕ} (A : ℝ) (F : EuclideanSpace ℂ (Fin m) → ℝ)
    (p z : EuclideanSpace ℂ (Fin (m + 1))) :
    normalSupportFn A F p z =
      (p.ofLp 0 - z.ofLp 0) - ((A * F (euclideanTail (p - z)) : ℝ) : ℂ) := rfl

/-- Explicit formula for `normalSupportFn A F p z`. -/
@[simp, grind =] theorem normalSupportFn_apply {m : ℕ} (A : ℝ) (F : EuclideanSpace ℂ (Fin m) → ℝ)
    (p z : EuclideanSpace ℂ (Fin (m + 1))) :
    normalSupportFn A F p z =
      (p.ofLp 0 - z.ofLp 0) - ((A * F (euclideanTail (p - z)) : ℝ) : ℂ) := rfl

/-- When `F 0 = 0`, `normalSupportFn A F p p = 0`. -/
theorem normalSupportFn_self {m : ℕ} (A : ℝ) {F : EuclideanSpace ℂ (Fin m) → ℝ} (hF0 : F 0 = 0)
    (p : EuclideanSpace ℂ (Fin (m + 1))) : normalSupportFn A F p p = 0 := by
  simp [normalSupportFn, hF0]

/-- Real part of `Complex.normalSupportFn`. -/
@[grind =] theorem re_normalSupportFn {m : ℕ} (A : ℝ) (F : EuclideanSpace ℂ (Fin m) → ℝ)
    (p z : EuclideanSpace ℂ (Fin (m + 1))) :
    (normalSupportFn A F p z).re = (p.ofLp 0 - z.ofLp 0).re - A * F (euclideanTail (p - z)) := by
  simp [normalSupportFn]

/-- The **Siegel paraboloid** `{z ∈ ℂ^{n+1} | (z_0).re + ∑ i : Fin n, ‖z_{i+1}‖ ^ 2 < 0}`. -/
def siegelParaboloid (n : ℕ) : Set (EuclideanSpace ℂ (Fin (n + 1))) :=
  {z | (z.ofLp 0).re + ∑ i : Fin n, ‖z.ofLp i.succ‖ ^ 2 < 0}

/-- Explicit unfolding of `Complex.siegelParaboloid`. -/
theorem siegelParaboloid_def (n : ℕ) :
    siegelParaboloid n = {z | (z.ofLp 0).re + ∑ i : Fin n, ‖z.ofLp i.succ‖ ^ 2 < 0} := rfl

/-- Membership characterization for `siegelParaboloid n`. -/
@[simp, grind =] theorem mem_siegelParaboloid_iff {n : ℕ} {z : EuclideanSpace ℂ (Fin (n + 1))} :
    z ∈ siegelParaboloid n ↔ (z.ofLp 0).re + ∑ i : Fin n, ‖z.ofLp i.succ‖ ^ 2 < 0 := Iff.rfl

/-- Membership characterization of `Complex.siegelParaboloid` in terms of
`Complex.euclideanTail`. -/
theorem mem_siegelParaboloid_iff_euclideanTail {n : ℕ} {z : EuclideanSpace ℂ (Fin (n + 1))} :
    z ∈ siegelParaboloid n ↔ (z.ofLp 0).re + ‖euclideanTail z‖ ^ 2 < 0 := by
  rw [mem_siegelParaboloid_iff, EuclideanSpace.norm_sq_eq (euclideanTail z)]; rfl

/-- The Siegel paraboloid is open in `EuclideanSpace ℂ (Fin (n + 1))`. -/
theorem isOpen_siegelParaboloid (n : ℕ) : IsOpen (siegelParaboloid n) := by
  have hcont : Continuous fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦
      (z.ofLp 0).re + ∑ i : Fin n, ‖z.ofLp i.succ‖ ^ 2 := by fun_prop
  exact isOpen_Iio.preimage hcont

/-- The Siegel paraboloid is unbounded for every `n : ℕ`. -/
theorem not_isBounded_siegelParaboloid (n : ℕ) : ¬ Bornology.IsBounded (siegelParaboloid n) := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let r : ℝ := max R 0 + 1; have hr_pos : 0 < r := by positivity
  let z : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 ((-r : ℝ) : ℂ)
  have hz_mem : z ∈ siegelParaboloid n := by
    rw [mem_siegelParaboloid_iff_euclideanTail]; simp [z, hr_pos]
  have hz_ball := mem_ball_zero_iff.mp (hR hz_mem)
  have hz_norm : ‖z‖ = r := by simp [z, abs_of_pos hr_pos]
  rw [hz_norm] at hz_ball; linarith [le_max_left R 0]

/-- Negative witness: the Siegel paraboloid is not a bounded real-analytic pseudoconvex domain. -/
theorem not_isBoundedRealAnalyticPseudoconvexDomain_siegelParaboloid (n : ℕ) :
    ¬ IsBoundedRealAnalyticPseudoconvexDomain (siegelParaboloid n) :=
  fun h ↦ not_isBounded_siegelParaboloid n h.isBounded

/-- Negative witness: the Siegel paraboloid is not a bounded real-analytic finite-type domain for
any `Δ : ℝ`. -/
theorem not_isBoundedRealAnalyticFiniteTypeDomain_siegelParaboloid (n : ℕ) (Δ : ℝ) :
    ¬ IsBoundedRealAnalyticFiniteTypeDomain (siegelParaboloid n) Δ :=
  fun h ↦ not_isBounded_siegelParaboloid n h.isBounded

end NormalSplitAndSiegel

/-! ### Local and Intermediate Boundary Support Bumping -/

section BoundaryBumping
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A pseudoconvex set `Ω_star` is a **local boundary bumping** of `Ω` at `p ∈ frontier Ω` on an
open neighborhood `U ∋ p` if `p ∈ frontier Ω_star` and `(closure Ω \ {p}) ∩ U ⊆ Ω_star`. -/
def IsBoundaryBumpingAt (Ω : Set E) (p : E) (U Ω_star : Set E) : Prop :=
  p ∈ frontier Ω ∧ IsOpen U ∧ p ∈ U ∧ IsPseudoconvex Ω_star ∧ p ∈ frontier Ω_star ∧
    (closure Ω \ {p}) ∩ U ⊆ Ω_star

/-- Explicit unfolding of `Complex.IsBoundaryBumpingAt`. -/
theorem isBoundaryBumpingAt_def (Ω : Set E) (p : E) (U Ω_star : Set E) :
    IsBoundaryBumpingAt Ω p U Ω_star = (p ∈ frontier Ω ∧ IsOpen U ∧ p ∈ U ∧
      IsPseudoconvex Ω_star ∧ p ∈ frontier Ω_star ∧ (closure Ω \ {p}) ∩ U ⊆ Ω_star) := rfl

/-- Characterization of `IsBoundaryBumpingAt`. -/
@[simp, grind =] theorem isBoundaryBumpingAt_iff {Ω : Set E} {p : E} {U Ω_star : Set E} :
    IsBoundaryBumpingAt Ω p U Ω_star ↔ p ∈ frontier Ω ∧ IsOpen U ∧ p ∈ U ∧
      IsPseudoconvex Ω_star ∧ p ∈ frontier Ω_star ∧ (closure Ω \ {p}) ∩ U ⊆ Ω_star := Iff.rfl

/-- Shrinking the neighborhood `U` of a boundary bumping preserves `Complex.IsBoundaryBumpingAt`. -/
theorem IsBoundaryBumpingAt.shrink_nhd {Ω : Set E} {p : E} {U U' Ω_star : Set E}
    (h : IsBoundaryBumpingAt Ω p U Ω_star) (hU' : IsOpen U') (hpU' : p ∈ U') (hsub : U' ⊆ U) :
    IsBoundaryBumpingAt Ω p U' Ω_star :=
  ⟨h.1, hU', hpU', h.2.2.2.1, h.2.2.2.2.1, (inter_subset_inter_right _ hsub).trans h.2.2.2.2.2⟩

/-- A subset `Ω ⊆ E` is **locally bumpable at `p`** if it admits a local pseudoconvex boundary
bumping `(U, Ω_star)` at `p`. -/
def IsLocallyBumpableAt (Ω : Set E) (p : E) : Prop :=
  ∃ U Ω_star : Set E, IsBoundaryBumpingAt Ω p U Ω_star

/-- Explicit unfolding of `Complex.IsLocallyBumpableAt`. -/
theorem isLocallyBumpableAt_def (Ω : Set E) (p : E) :
    IsLocallyBumpableAt Ω p = ∃ U Ω_star : Set E, IsBoundaryBumpingAt Ω p U Ω_star := rfl

/-- Characterization of `IsLocallyBumpableAt`. -/
@[simp, grind =] theorem isLocallyBumpableAt_iff {Ω : Set E} {p : E} :
    IsLocallyBumpableAt Ω p ↔ ∃ U Ω_star : Set E, IsBoundaryBumpingAt Ω p U Ω_star := Iff.rfl

/-- A triple `(U, Ω_star, Φ)` is a **local support bumping** of `Ω` at `p` if `Ω_star` is a local
boundary bumping of `Ω` at `p` on `U`, `Φ : E → ℂ` is a smooth (`C^∞` over `ℝ`) support barrier
on `U` that is complex-differentiable at `p` with non-vanishing complex Fréchet derivative
`fderiv ℂ Φ p ≠ 0`, `‖Φ q‖` is comparable to `infDist q (frontier Ω_star)` on `frontier Ω ∩ U`,
and `Φ` vanishes on `closure Ω_star ∩ U` precisely at `{p}`. -/
def HasLocalSupportBumpingAt (Ω : Set E) (p : E) (U Ω_star : Set E) (Φ : E → ℂ) : Prop :=
  IsBoundaryBumpingAt Ω p U Ω_star ∧
    ContDiffOn ℝ ∞ Φ U ∧ DifferentiableAt ℂ Φ p ∧ fderiv ℂ Φ p ≠ 0 ∧
    IsComparableOn (frontier Ω ∩ U) (fun q ↦ ‖Φ q‖) (fun q ↦ infDist q (frontier Ω_star)) ∧
    {z ∈ closure Ω_star ∩ U | Φ z = 0} = {p}

/-- Explicit unfolding of `Complex.HasLocalSupportBumpingAt`. -/
theorem hasLocalSupportBumpingAt_def (Ω : Set E) (p : E) (U Ω_star : Set E) (Φ : E → ℂ) :
    HasLocalSupportBumpingAt Ω p U Ω_star Φ = (IsBoundaryBumpingAt Ω p U Ω_star ∧
      ContDiffOn ℝ ∞ Φ U ∧ DifferentiableAt ℂ Φ p ∧ fderiv ℂ Φ p ≠ 0 ∧
      IsComparableOn (frontier Ω ∩ U) (fun q ↦ ‖Φ q‖) (fun q ↦ infDist q (frontier Ω_star)) ∧
      {z ∈ closure Ω_star ∩ U | Φ z = 0} = {p}) := rfl

/-- Characterization of `HasLocalSupportBumpingAt`. -/
@[simp, grind =] theorem hasLocalSupportBumpingAt_iff {Ω : Set E} {p : E} {U Ω_star : Set E}
    {Φ : E → ℂ} : HasLocalSupportBumpingAt Ω p U Ω_star Φ ↔ IsBoundaryBumpingAt Ω p U Ω_star ∧
      ContDiffOn ℝ ∞ Φ U ∧ DifferentiableAt ℂ Φ p ∧ fderiv ℂ Φ p ≠ 0 ∧
      IsComparableOn (frontier Ω ∩ U) (fun q ↦ ‖Φ q‖) (fun q ↦ infDist q (frontier Ω_star)) ∧
      {z ∈ closure Ω_star ∩ U | Φ z = 0} = {p} := Iff.rfl

/-- Extract `IsBoundaryBumpingAt` from `HasLocalSupportBumpingAt`. -/
theorem HasLocalSupportBumpingAt.isBoundaryBumpingAt {Ω : Set E} {p : E} {U Ω_star : Set E}
    {Φ : E → ℂ} (h : HasLocalSupportBumpingAt Ω p U Ω_star Φ) :
    IsBoundaryBumpingAt Ω p U Ω_star := h.1

/-- Local support bumping at `p` implies `IsLocallyBumpableAt Ω p`. -/
theorem HasLocalSupportBumpingAt.isLocallyBumpableAt {Ω : Set E} {p : E} {U Ω_star : Set E}
    {Φ : E → ℂ} (h : HasLocalSupportBumpingAt Ω p U Ω_star Φ) :
    IsLocallyBumpableAt Ω p := ⟨U, Ω_star, h.1⟩

/-- Shrinking the neighborhood `U` preserves `Complex.HasLocalSupportBumpingAt`. -/
theorem HasLocalSupportBumpingAt.shrink_nhd {Ω : Set E} {p : E} {U U' Ω_star : Set E} {Φ : E → ℂ}
    (h : HasLocalSupportBumpingAt Ω p U Ω_star Φ) (hU' : IsOpen U') (hpU' : p ∈ U')
    (hsub : U' ⊆ U) : HasLocalSupportBumpingAt Ω p U' Ω_star Φ := by
  refine ⟨h.1.shrink_nhd hU' hpU' hsub, h.2.1.mono hsub, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1.mono (inter_subset_inter_right _ hsub), ?_⟩
  have hp_mem : p ∈ {z ∈ closure Ω_star ∩ U | Φ z = 0} := h.2.2.2.2.2.symm ▸ mem_singleton p
  ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨⟨hz_cl, hzU'⟩, hΦz⟩ ↦ ?_, ?_⟩
  · have hz_mem : z ∈ {w ∈ closure Ω_star ∩ U | Φ w = 0} := ⟨⟨hz_cl, hsub hzU'⟩, hΦz⟩
    rwa [h.2.2.2.2.2, mem_singleton_iff] at hz_mem
  · rintro rfl; exact ⟨⟨hp_mem.1.1, hpU'⟩, hp_mem.2⟩

/-- Global uniform local support bumping across `frontier Ω`: there exist a uniform neighborhood
radius `r > 0` and uniform comparability constants `c₁, c₂ > 0` independent of `p ∈ frontier Ω`
such that every boundary point `p` admits a local support bumping `(ball p r, Ω_star, Φ)` with
`c₁ * infDist q (frontier Ω_star) ≤ ‖Φ q‖ ≤ c₂ * infDist q (frontier Ω_star)` on
`frontier Ω ∩ ball p r`. -/
def HasUniformLocalSupportBumping (Ω : Set E) : Prop :=
  ∃ r c₁ c₂ : ℝ, 0 < r ∧ 0 < c₁ ∧ 0 < c₂ ∧
    ∀ p ∈ frontier Ω, ∃ (Ω_star : Set E) (Φ : E → ℂ),
      HasLocalSupportBumpingAt Ω p (ball p r) Ω_star Φ ∧
        ∀ q ∈ frontier Ω ∩ ball p r,
          c₁ * infDist q (frontier Ω_star) ≤ ‖Φ q‖ ∧
            ‖Φ q‖ ≤ c₂ * infDist q (frontier Ω_star)

/-- Explicit unfolding of `Complex.HasUniformLocalSupportBumping`. -/
theorem hasUniformLocalSupportBumping_def (Ω : Set E) :
    HasUniformLocalSupportBumping Ω =
      (∃ r c₁ c₂ : ℝ, 0 < r ∧ 0 < c₁ ∧ 0 < c₂ ∧
        ∀ p ∈ frontier Ω, ∃ (Ω_star : Set E) (Φ : E → ℂ),
          HasLocalSupportBumpingAt Ω p (ball p r) Ω_star Φ ∧
            ∀ q ∈ frontier Ω ∩ ball p r,
              c₁ * infDist q (frontier Ω_star) ≤ ‖Φ q‖ ∧
                ‖Φ q‖ ≤ c₂ * infDist q (frontier Ω_star)) := rfl

/-- Characterization of `HasUniformLocalSupportBumping`. -/
@[simp, grind =] theorem hasUniformLocalSupportBumping_iff {Ω : Set E} :
    HasUniformLocalSupportBumping Ω ↔
      ∃ r c₁ c₂ : ℝ, 0 < r ∧ 0 < c₁ ∧ 0 < c₂ ∧
        ∀ p ∈ frontier Ω, ∃ (Ω_star : Set E) (Φ : E → ℂ),
          HasLocalSupportBumpingAt Ω p (ball p r) Ω_star Φ ∧
            ∀ q ∈ frontier Ω ∩ ball p r,
              c₁ * infDist q (frontier Ω_star) ≤ ‖Φ q‖ ∧
                ‖Φ q‖ ≤ c₂ * infDist q (frontier Ω_star) := Iff.rfl

/-- Nested local intermediate support bumping `(U, Ω_half, Ω_star, Φ)` of `Ω` at `p ∈ frontier Ω`:
`(U, Ω_star, Φ)` is a local support bumping at `p`, `Ω_half` is a strictly intermediate
pseudoconvex boundary bumping of `Ω` at `p` on `U` (`IsBoundaryBumpingAt Ω p U Ω_half`,
`IsBoundaryBumpingAt Ω_half p U Ω_star`, `Ω_half ⊆ Ω_star`, and `p ∈ closure (Ω_star \ Ω_half)`),
and the boundary distances to `frontier Ω_half` and `frontier Ω_star` are comparable on
`frontier Ω ∩ U`. -/
def HasIntermediateSupportBumpingAt (Ω : Set E) (p : E) (U Ω_half Ω_star : Set E) (Φ : E → ℂ) :
    Prop :=
  HasLocalSupportBumpingAt Ω p U Ω_star Φ ∧ IsBoundaryBumpingAt Ω p U Ω_half ∧
    IsBoundaryBumpingAt Ω_half p U Ω_star ∧ Ω_half ⊆ Ω_star ∧
    p ∈ closure (Ω_star \ Ω_half) ∧
    IsComparableOn (frontier Ω ∩ U)
      (fun q ↦ infDist q (frontier Ω_half)) (fun q ↦ infDist q (frontier Ω_star))

/-- Explicit unfolding of `Complex.HasIntermediateSupportBumpingAt`. -/
theorem hasIntermediateSupportBumpingAt_def (Ω : Set E) (p : E) (U Ω_half Ω_star : Set E)
    (Φ : E → ℂ) : HasIntermediateSupportBumpingAt Ω p U Ω_half Ω_star Φ =
      (HasLocalSupportBumpingAt Ω p U Ω_star Φ ∧ IsBoundaryBumpingAt Ω p U Ω_half ∧
        IsBoundaryBumpingAt Ω_half p U Ω_star ∧ Ω_half ⊆ Ω_star ∧
        p ∈ closure (Ω_star \ Ω_half) ∧
        IsComparableOn (frontier Ω ∩ U)
          (fun q ↦ infDist q (frontier Ω_half)) (fun q ↦ infDist q (frontier Ω_star))) := rfl

/-- Characterization of `HasIntermediateSupportBumpingAt`. -/
@[simp, grind =] theorem hasIntermediateSupportBumpingAt_iff {Ω : Set E} {p : E}
    {U Ω_half Ω_star : Set E} {Φ : E → ℂ} :
    HasIntermediateSupportBumpingAt Ω p U Ω_half Ω_star Φ ↔
      HasLocalSupportBumpingAt Ω p U Ω_star Φ ∧ IsBoundaryBumpingAt Ω p U Ω_half ∧
        IsBoundaryBumpingAt Ω_half p U Ω_star ∧ Ω_half ⊆ Ω_star ∧
        p ∈ closure (Ω_star \ Ω_half) ∧
        IsComparableOn (frontier Ω ∩ U)
          (fun q ↦ infDist q (frontier Ω_half)) (fun q ↦ infDist q (frontier Ω_star)) := Iff.rfl

/-- Extract `HasLocalSupportBumpingAt` from `HasIntermediateSupportBumpingAt`. -/
theorem HasIntermediateSupportBumpingAt.hasLocalSupportBumpingAt {Ω : Set E} {p : E}
    {U Ω_half Ω_star : Set E} {Φ : E → ℂ}
    (h : HasIntermediateSupportBumpingAt Ω p U Ω_half Ω_star Φ) :
    HasLocalSupportBumpingAt Ω p U Ω_star Φ := h.1

/-- Derived comparability `‖Φ q‖ ≍ infDist q (frontier Ω_half)` on `frontier Ω ∩ U`. -/
theorem HasIntermediateSupportBumpingAt.isComparableOn_norm_infDist_half {Ω : Set E} {p : E}
    {U Ω_half Ω_star : Set E} {Φ : E → ℂ}
    (h : HasIntermediateSupportBumpingAt Ω p U Ω_half Ω_star Φ) :
    IsComparableOn (frontier Ω ∩ U) (fun q ↦ ‖Φ q‖) (fun q ↦ infDist q (frontier Ω_half)) :=
  h.1.2.2.2.2.1.trans h.2.2.2.2.2.symm

/-- Shrinking the neighborhood `U` preserves `Complex.HasIntermediateSupportBumpingAt`. -/
theorem HasIntermediateSupportBumpingAt.shrink_nhd {Ω : Set E} {p : E}
    {U U' Ω_half Ω_star : Set E} {Φ : E → ℂ}
    (h : HasIntermediateSupportBumpingAt Ω p U Ω_half Ω_star Φ) (hU' : IsOpen U') (hpU' : p ∈ U')
    (hsub : U' ⊆ U) : HasIntermediateSupportBumpingAt Ω p U' Ω_half Ω_star Φ :=
  ⟨h.1.shrink_nhd hU' hpU' hsub, h.2.1.shrink_nhd hU' hpU' hsub,
    h.2.2.1.shrink_nhd hU' hpU' hsub, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.mono (inter_subset_inter_right _ hsub)⟩

/-- Global uniform nested intermediate support bumping across `frontier Ω`: there exist a uniform
neighborhood radius `r > 0` and uniform comparability constants `c₁, c₂, d₁, d₂ > 0` independent
of `p ∈ frontier Ω` such that every boundary point `p` admits a nested intermediate support
bumping `(ball p r, Ω_half, Ω_star, Φ)` with uniform bounds
`c₁ * infDist q (frontier Ω_star) ≤ ‖Φ q‖ ≤ c₂ * infDist q (frontier Ω_star)` and
`d₁ * infDist q (frontier Ω_star) ≤ infDist q (frontier Ω_half) ≤ d₂ * infDist q (frontier Ω_star)`
on `frontier Ω ∩ ball p r`. -/
def HasUniformIntermediateSupportBumping (Ω : Set E) : Prop :=
  ∃ r c₁ c₂ d₁ d₂ : ℝ, 0 < r ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧
    ∀ p ∈ frontier Ω, ∃ (Ω_half Ω_star : Set E) (Φ : E → ℂ),
      HasIntermediateSupportBumpingAt Ω p (ball p r) Ω_half Ω_star Φ ∧
        (∀ q ∈ frontier Ω ∩ ball p r,
          c₁ * infDist q (frontier Ω_star) ≤ ‖Φ q‖ ∧
            ‖Φ q‖ ≤ c₂ * infDist q (frontier Ω_star)) ∧
        (∀ q ∈ frontier Ω ∩ ball p r,
          d₁ * infDist q (frontier Ω_star) ≤ infDist q (frontier Ω_half) ∧
            infDist q (frontier Ω_half) ≤ d₂ * infDist q (frontier Ω_star))

/-- Explicit unfolding of `Complex.HasUniformIntermediateSupportBumping`. -/
theorem hasUniformIntermediateSupportBumping_def (Ω : Set E) :
    HasUniformIntermediateSupportBumping Ω =
      (∃ r c₁ c₂ d₁ d₂ : ℝ, 0 < r ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧
        ∀ p ∈ frontier Ω, ∃ (Ω_half Ω_star : Set E) (Φ : E → ℂ),
          HasIntermediateSupportBumpingAt Ω p (ball p r) Ω_half Ω_star Φ ∧
            (∀ q ∈ frontier Ω ∩ ball p r,
              c₁ * infDist q (frontier Ω_star) ≤ ‖Φ q‖ ∧
                ‖Φ q‖ ≤ c₂ * infDist q (frontier Ω_star)) ∧
            (∀ q ∈ frontier Ω ∩ ball p r,
              d₁ * infDist q (frontier Ω_star) ≤ infDist q (frontier Ω_half) ∧
                infDist q (frontier Ω_half) ≤ d₂ * infDist q (frontier Ω_star))) := rfl

/-- Characterization of `HasUniformIntermediateSupportBumping`. -/
@[simp, grind =] theorem hasUniformIntermediateSupportBumping_iff {Ω : Set E} :
    HasUniformIntermediateSupportBumping Ω ↔
      ∃ r c₁ c₂ d₁ d₂ : ℝ, 0 < r ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧
        ∀ p ∈ frontier Ω, ∃ (Ω_half Ω_star : Set E) (Φ : E → ℂ),
          HasIntermediateSupportBumpingAt Ω p (ball p r) Ω_half Ω_star Φ ∧
            (∀ q ∈ frontier Ω ∩ ball p r,
              c₁ * infDist q (frontier Ω_star) ≤ ‖Φ q‖ ∧
                ‖Φ q‖ ≤ c₂ * infDist q (frontier Ω_star)) ∧
            (∀ q ∈ frontier Ω ∩ ball p r,
              d₁ * infDist q (frontier Ω_star) ≤ infDist q (frontier Ω_half) ∧
                infDist q (frontier Ω_half) ≤ d₂ * infDist q (frontier Ω_star)) := Iff.rfl

/-- Uniform intermediate support bumping implies uniform local support bumping. -/
theorem HasUniformIntermediateSupportBumping.hasUniformLocalSupportBumping {Ω : Set E}
    (h : HasUniformIntermediateSupportBumping Ω) : HasUniformLocalSupportBumping Ω := by
  obtain ⟨r, c₁, c₂, _, _, hr, hc₁, hc₂, _, _, hU⟩ := h
  refine ⟨r, c₁, c₂, hr, hc₁, hc₂, fun p hp ↦ ?_⟩
  obtain ⟨_, Ω_star, Φ, hB, hΦ, _⟩ := hU p hp
  exact ⟨Ω_star, Φ, hB.hasLocalSupportBumpingAt, hΦ⟩

end BoundaryBumping

/-! ### standard Lean axioms Unit-Ball Witnesses and Sharpness Obstructions -/

section UnitBallAndObstructions

private lemma analyticOnNhd_norm_sq_sub_one (n : ℕ) :
    AnalyticOnNhd ℝ (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2 - 1) univ := by
  let Lre : Fin n → EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ := fun j ↦
    Complex.reCLM.comp ((EuclideanSpace.proj j).restrictScalars ℝ)
  let Lim : Fin n → EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ := fun j ↦
    Complex.imCLM.comp ((EuclideanSpace.proj j).restrictScalars ℝ)
  have heq : (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2 - 1) =
      fun z ↦ (∑ i : Fin n, ((Lre i z) ^ 2 + (Lim i z) ^ 2)) - 1 := by
    ext z; rw [EuclideanSpace.norm_sq_eq]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Lre, Lim, sq]
  rw [heq]; intro p _
  have hsum : ∀ s : Finset (Fin n),
      AnalyticAt ℝ (fun w ↦ ∑ i ∈ s, ((Lre i w) ^ 2 + (Lim i w) ^ 2)) p := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using analyticAt_const
    | @insert a s ha ih =>
      have hfn : (fun w ↦ ∑ i ∈ insert a s, ((Lre i w) ^ 2 + (Lim i w) ^ 2)) =
          (fun w ↦ (Lre a w) ^ 2 + (Lim a w) ^ 2) +
            fun w ↦ ∑ i ∈ s, ((Lre i w) ^ 2 + (Lim i w) ^ 2) := by
        ext w; simp [Finset.sum_insert ha]
      rw [hfn]
      exact (((Lre a).analyticAt p).pow 2 |>.add (((Lim a).analyticAt p).pow 2)).add ih
  exact (hsum Finset.univ).sub analyticAt_const

private lemma isDefiningFunctionAt_unitBall {n : ℕ}
    {p : EuclideanSpace ℂ (Fin (n + 1))}
    (hp : p ∈ frontier (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)) :
    IsDefiningFunctionAt (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) p univ
      (fun z ↦ ‖z‖ ^ 2 - 1) := by
  have hp_norm : ‖p‖ = 1 := by
    rwa [frontier_ball (0 : EuclideanSpace ℂ (Fin (n + 1))) one_ne_zero,
      mem_sphere_zero_iff_norm] at hp
  have hc2 : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ ‖z‖ ^ 2 - 1) univ :=
    (analyticOnNhd_norm_sq_sub_one (n + 1)).contDiffOn uniqueDiffOn_univ
  have hfderiv : fderiv ℝ (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ ‖z‖ ^ 2 - 1) p ≠ 0 := by
    intro h0
    have hd : HasFDerivAt (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ ‖z‖ ^ 2 - 1)
        (2 • innerSL ℝ p - 0) p :=
      (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) p)
    rw [sub_zero] at hd
    have happ := DFunLike.congr_fun (hd.fderiv.symm.trans h0) p
    simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hp_norm, one_pow,
      zero_apply] at happ
    norm_num at happ
  refine ⟨isOpen_univ, hp, mem_univ p, hc2, ?_, ?_, hfderiv⟩
  · ext z
    simp only [mem_inter_iff, mem_univ, and_true, true_and, mem_ball_zero_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ sub_neg.mpr ((sq_lt_one_iff₀ (norm_nonneg z)).mpr h),
      fun h ↦ (sq_lt_one_iff₀ (norm_nonneg z)).mp (sub_neg.mp h)⟩
  · ext z
    simp only [mem_inter_iff, mem_univ, and_true, true_and,
      frontier_ball (0 : EuclideanSpace ℂ (Fin (n + 1))) one_ne_zero, mem_sphere_zero_iff_norm,
      mem_ofPred_eq]
    exact ⟨fun h ↦ by rw [h]; norm_num,
      fun h ↦ by have hsq : ‖z‖ ^ 2 = 1 := sub_eq_zero.mp h; nlinarith [norm_nonneg z]⟩

/-- Positive witness: the Euclidean unit ball `ball 0 1 ⊆ ℂ^{n+1}` has real-analytic boundary. -/
theorem hasRealAnalyticBoundary_unitBall (n : ℕ) :
    HasRealAnalyticBoundary (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) := by
  refine ⟨isOpen_ball, fun p hp ↦ ?_⟩
  have hdef := isDefiningFunctionAt_unitBall hp
  exact ⟨univ, fun z ↦ ‖z‖ ^ 2 - 1, isOpen_univ, mem_univ p,
    analyticOnNhd_norm_sq_sub_one (n + 1), hdef.fderiv_ne_zero, hdef.inter_eq⟩

/-- Positive witness: the Euclidean unit ball `ball 0 1 ⊆ ℂ^{n+1}` is a bounded real-analytic
pseudoconvex domain. -/
theorem isBoundedRealAnalyticPseudoconvexDomain_unitBall (n : ℕ) :
    IsBoundedRealAnalyticPseudoconvexDomain (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
  ⟨⟨0, mem_ball_self zero_lt_one⟩, isBounded_ball,
    isPseudoconvex_ball_euclideanSpace 0 zero_lt_one, hasRealAnalyticBoundary_unitBall n⟩

private lemma contact_order_le_two_mul_of_re_add_norm_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {φ : ℂ → ℝ} {H : ℂ → ℂ} {g : ℂ → E} {ν k : ℕ}
    (hH_an : AnalyticAt ℂ H 0) (hH0 : H 0 = 0) (hg_cont : ContinuousAt g 0) (hg0 : g 0 ≠ 0)
    (hφ_ev : ∀ᶠ ζ : ℂ in 𝓝 0, φ ζ = (H ζ).re + ‖ζ ^ ν • g ζ‖ ^ 2)
    (hk : Asymptotics.IsBigO (𝓝 (0 : ℂ)) φ (fun ζ : ℂ ↦ ‖ζ‖ ^ k)) : k ≤ 2 * ν := by
  by_contra hgt; have hk_ge : 2 * ν + 1 ≤ k := by omega
  obtain ⟨C, hC_ev⟩ := hk.bound
  let M : ℝ := max |C| 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg0_sq_pos : 0 < ‖g 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
  have hg_ev : ∀ᶠ ζ : ℂ in 𝓝 0, ‖g 0‖ ^ 2 / 2 ≤ ‖g ζ‖ ^ 2 :=
    ((hg_cont.norm).pow 2).eventually (Ici_mem_nhds (half_lt_self hg0_sq_pos))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hH_an.eventually_analyticAt.and (hφ_ev.and (hg_ev.and hC_ev)))
  let t : ℝ := min (min (δ / 2) 1) (‖g 0‖ ^ 2 / (4 * M))
  have ht_pos : 0 < t := lt_min (lt_min (half_pos hδ_pos) zero_lt_one)
    (div_pos hg0_sq_pos (by positivity))
  have ht_lt_δ : t < δ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_pos)
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have ht_le_M : t ≤ ‖g 0‖ ^ 2 / (4 * M) := min_le_right _ _
  have hH_diff : DiffContOnCl ℂ H (ball (0 : ℂ) |t|) := by
    rw [abs_of_pos ht_pos]
    have hcb : closedBall (0 : ℂ) t ⊆ ball (0 : ℂ) δ := closedBall_subset_ball ht_lt_δ
    have hdiff : DifferentiableOn ℂ H (closedBall (0 : ℂ) t) := fun ζ hζ ↦
      ((hδ (mem_ball.mp (hcb hζ))).1.differentiableAt).differentiableWithinAt
    exact ⟨hdiff.mono ball_subset_closedBall,
      (closure_ball (0 : ℂ) ht_pos.ne').symm ▸ hdiff.continuousOn⟩
  have hH_avg : Real.circleAverage (fun ζ ↦ (H ζ).re) 0 t = 0 := by
    have hci : CircleIntegrable H 0 t :=
      (hH_diff.continuousOn.mono (by
        rw [closure_ball (0 : ℂ) (abs_pos.mpr ht_pos.ne').ne']
        exact sphere_subset_closedBall)).circleIntegrable'
    change Real.circleAverage (Complex.reCLM ∘ H) 0 t = 0
    rw [Complex.reCLM.circleAverage_comp_comm hci, hH_diff.circleAverage, hH0]; simp
  have hH_re_ci : CircleIntegrable (fun ζ ↦ (H ζ).re) 0 t :=
    (Complex.continuous_re.comp_continuousOn (hH_diff.continuousOn.mono (by
      rw [closure_ball (0 : ℂ) (abs_pos.mpr ht_pos.ne').ne']
      exact sphere_subset_closedBall))).circleIntegrable'
  let f₁ : ℂ → ℝ := fun ζ ↦ (H ζ).re
  let f₂ : ℂ → ℝ := fun _ ↦ (‖g 0‖ ^ 2 / 2) * t ^ (2 * ν)
  have hlhs_ci : CircleIntegrable (f₁ + f₂) 0 t := hH_re_ci.add (circleIntegrable_const _ _ _)
  have hpointwise : ∀ ζ ∈ sphere (0 : ℂ) |t|, (f₁ + f₂) ζ ≤ M * t ^ k := by
    intro ζ hζ; rw [abs_of_pos ht_pos, mem_sphere_zero_iff_norm] at hζ
    obtain ⟨_, hφζ, hgζ, hCζ⟩ := hδ (show dist ζ 0 < δ by rw [dist_zero_right, hζ]; exact ht_lt_δ)
    have hnorm_smul : ‖ζ ^ ν • g ζ‖ ^ 2 = t ^ (2 * ν) * ‖g ζ‖ ^ 2 := by
      rw [norm_smul, norm_pow, hζ, mul_pow, ← pow_mul, mul_comm ν 2]
    have hφ_ge : (f₁ + f₂) ζ ≤ φ ζ := by
      dsimp only [Pi.add_apply, f₁, f₂]
      rw [hφζ, hnorm_smul]; have : 0 ≤ t ^ (2 * ν) := pow_nonneg ht_pos.le _; nlinarith
    have hφ_le : φ ζ ≤ M * t ^ k := by
      have h1 : φ ζ ≤ ‖φ ζ‖ := le_abs_self _
      have h2 : ‖φ ζ‖ ≤ |C| * t ^ k := by
        have := hCζ.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
        simpa [Real.norm_eq_abs, hζ, abs_of_pos ht_pos] using this
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg ht_pos.le _)))
    exact hφ_ge.trans hφ_le
  have havg_le := Real.circleAverage_mono hlhs_ci (circleIntegrable_const _ _ _) hpointwise
  rw [Real.circleAverage_add hH_re_ci (circleIntegrable_const _ _ _), hH_avg, zero_add,
    Real.circleAverage_const, Real.circleAverage_const] at havg_le
  have htk_le : t ^ k ≤ t ^ (2 * ν) * t := by
    rw [← pow_succ]; exact pow_le_pow_of_le_one ht_pos.le ht_le_one hk_ge
  have hstep : (‖g 0‖ ^ 2 / 2) * t ^ (2 * ν) ≤ (M * t) * t ^ (2 * ν) := by
    calc (‖g 0‖ ^ 2 / 2) * t ^ (2 * ν) ≤ M * t ^ k := havg_le
      _ ≤ M * (t ^ (2 * ν) * t) := mul_le_mul_of_nonneg_left htk_le hM_pos.le
      _ = (M * t) * t ^ (2 * ν) := by ring
  have hcancel : ‖g 0‖ ^ 2 / 2 ≤ M * t := le_of_mul_le_mul_right hstep (pow_pos ht_pos (2 * ν))
  have hMt : M * t ≤ ‖g 0‖ ^ 2 / 4 := by
    calc M * t ≤ M * (‖g 0‖ ^ 2 / (4 * M)) := mul_le_mul_of_nonneg_left ht_le_M hM_pos.le
      _ = ‖g 0‖ ^ 2 / 4 := by field_simp [hM_pos.ne']
  linarith

/-- Positive witness: every boundary point of the unit ball `ball 0 1 ⊆ ℂ^{n+1}` has D'Angelo
`1`-type at most `2`. -/
theorem hasDAngeloOneTypeAtMost_unitBall_two (n : ℕ) {p : EuclideanSpace ℂ (Fin (n + 1))}
    (hp : p ∈ frontier (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)) :
    HasDAngeloOneTypeAtMost (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) p 2 := by
  have hp_norm : ‖p‖ = 1 := by
    rwa [frontier_ball (0 : EuclideanSpace ℂ (Fin (n + 1))) one_ne_zero,
      mem_sphere_zero_iff_norm] at hp
  refine ⟨univ, fun z ↦ ‖z‖ ^ 2 - 1, isDefiningFunctionAt_unitBall hp,
    fun γ hγ_an hγ0 hne k hk ↦ ?_⟩
  let W : ℂ → EuclideanSpace ℂ (Fin (n + 1)) := fun ζ ↦ γ ζ - p
  have hW_an : AnalyticAt ℂ W 0 := hγ_an.sub analyticAt_const
  let ν := analyticOrderNatAt W 0
  obtain ⟨g, hg_an, hg0_ne, hγ_eq⟩ :=
    hW_an.analyticOrderAt_eq_natCast.mp (Nat.cast_analyticOrderNatAt hne).symm
  let L : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] ℂ := (2 : ℂ) • innerSL ℂ p
  have hH_an : AnalyticAt ℂ (L ∘ W) 0 := (L.analyticAt (W 0)).comp hW_an
  have hH0 : (L ∘ W) 0 = 0 := by simp [W, hγ0]
  have hφ_ev : ∀ᶠ ζ : ℂ in 𝓝 0,
      ((fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ ‖z‖ ^ 2 - 1) ∘ γ) ζ =
        ((L ∘ W) ζ).re + ‖ζ ^ ν • g ζ‖ ^ 2 := by
    filter_upwards [hγ_eq] with ζ hζ
    have hexp : ‖p + W ζ‖ ^ 2 = ‖p‖ ^ 2 + 2 * (inner ℂ p (W ζ)).re + ‖W ζ‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using norm_add_sq (𝕜 := ℂ) p (W ζ)
    have hadd : p + W ζ = γ ζ := add_sub_cancel p (γ ζ)
    rw [hadd, hp_norm, one_pow] at hexp
    have hH_re : (L (W ζ)).re = 2 * (inner ℂ p (W ζ)).re := by
      dsimp only [L]; simp [Complex.mul_re]
    have hsub : W ζ = ζ ^ ν • g ζ := by simpa only [sub_zero] using hζ
    dsimp only [Function.comp_apply]; rw [hH_re, ← hsub]; linarith
  have hk_le : k ≤ 2 * ν :=
    contact_order_le_two_mul_of_re_add_norm_sq hH_an hH0 hg_an.continuousAt hg0_ne hφ_ev hk
  exact_mod_cast hk_le

private lemma isBigO_sq_of_contDiffAt_zero_fderiv_zero {φ : ℂ → ℝ}
    (hφ : ContDiffAt ℝ 2 φ 0) (hφ0 : φ 0 = 0) (hfd0 : fderiv ℝ φ 0 = 0) :
    Asymptotics.IsBigO (𝓝 (0 : ℂ)) φ (fun ζ : ℂ ↦ ‖ζ‖ ^ 2) := by
  have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ φ) 0 := hφ.fderiv_right (by norm_num)
  obtain ⟨K, t, ht_mem, hlip⟩ := hfd_cd.exists_lipschitzOnWith
  have hdiff_ev : ∀ᶠ ζ : ℂ in 𝓝 (0 : ℂ), DifferentiableAt ℝ φ ζ :=
    (hφ.eventually (by norm_num)).mono fun _ hζ ↦ hζ.differentiableAt (by norm_num)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (Filter.Eventually.and ht_mem hdiff_ev)
  refine Asymptotics.isBigO_iff.mpr ⟨(K : ℝ), Metric.eventually_nhds_iff.mpr
    ⟨δ / 2, half_pos hδ_pos, fun ζ hζ ↦ ?_⟩⟩
  have hcb_sub : closedBall (0 : ℂ) ‖ζ‖ ⊆ ball (0 : ℂ) δ :=
    closedBall_subset_ball (by simpa [dist_zero_right] using hζ.trans (half_lt_self hδ_pos))
  have hmvt : ‖φ ζ - φ 0‖ ≤ ((K : ℝ) * ‖ζ‖) * ‖ζ - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hδ (mem_ball.mp (hcb_sub hw))).2) (fun w hw ↦ ?_)
      (convex_closedBall (0 : ℂ) ‖ζ‖) (mem_closedBall_self (norm_nonneg ζ))
      (mem_closedBall_zero_iff.mpr le_rfl)
    have h0t : (0 : ℂ) ∈ t := (hδ (by simpa using hδ_pos)).1
    have hwt : w ∈ t := (hδ (mem_ball.mp (hcb_sub hw))).1
    have h1 := hlip.norm_sub_le hwt h0t
    rw [hfd0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) K.coe_nonneg)
  simpa [hφ0, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ζ‖), sq, mul_assoc] using hmvt

private lemma fderiv_definingFn_unitBall_eq_zero_of_inner_zero {n : ℕ}
    {p w : EuclideanSpace ℂ (Fin (n + 1))} {U : Set (EuclideanSpace ℂ (Fin (n + 1)))}
    {r : EuclideanSpace ℂ (Fin (n + 1)) → ℝ}
    (hdef : IsDefiningFunctionAt (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) p U r)
    (horth : inner ℝ p w = 0) : fderiv ℝ r p w = 0 := by
  have hp_fr := hdef.mem_frontier
  have hp_norm : ‖p‖ = 1 := by
    rwa [frontier_ball (0 : EuclideanSpace ℂ (Fin (n + 1))) one_ne_zero,
      mem_sphere_zero_iff_norm] at hp_fr
  let q : ℝ → EuclideanSpace ℂ (Fin (n + 1)) := fun t ↦ p + t • w
  let s : ℝ → ℝ := fun t ↦ ‖q t‖ ^ 2
  let α : ℝ → EuclideanSpace ℂ (Fin (n + 1)) := fun t ↦ (Real.sqrt (s t))⁻¹ • q t
  have hq0 : q 0 = p := by simp [q]
  have hs0 : s 0 = 1 := by simp [s, hq0, hp_norm]
  have hα0 : α 0 = p := by simp [α, hs0, hq0]
  have hq_fderiv : HasFDerivAt q ((ContinuousLinearMap.id ℝ ℝ).smulRight w) 0 := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const w).const_add p
    simpa [q] using h1
  have hs_fderiv : HasFDerivAt (𝕜 := ℝ) s 0 0 := by
    have hnsq : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦ ‖x‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ (q 0)) (q 0) := by
      rw [hq0]; exact (hasStrictFDerivAt_norm_sq p).hasFDerivAt
    have hcomp := hnsq.comp (0 : ℝ) hq_fderiv
    have h0 : ((2 : ℕ) • innerSL ℝ (q 0)).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight w) = 0 := by
      ext; simp [hq0, horth]
    rw [h0] at hcomp
    exact hcomp
  have hinv_fderiv : HasFDerivAt (𝕜 := ℝ) (fun t : ℝ ↦ (Real.sqrt (s t))⁻¹) 0 0 := by
    have hsqrt := ((hasDerivAt_inv (by norm_num : (Real.sqrt 1) ≠ 0)).comp 1
      (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0))).hasFDerivAt
    rw [← hs0] at hsqrt
    have hcomp := hsqrt.comp (0 : ℝ) hs_fderiv
    rw [ContinuousLinearMap.comp_zero] at hcomp
    exact hcomp
  have hα_fderiv : HasFDerivAt α ((ContinuousLinearMap.id ℝ ℝ).smulRight w) 0 := by
    have hprod := hinv_fderiv.smul hq_fderiv
    convert hprod using 1
    ext t; simp [hs0, hq0]
  have hrα_fderiv : HasFDerivAt (r ∘ α)
      ((fderiv ℝ r p).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight w)) 0 := by
    have hrf : HasFDerivAt r (fderiv ℝ r p) (α 0) := by
      rw [hα0]; exact hdef.differentiableAt.hasFDerivAt
    exact hrf.comp (0 : ℝ) hα_fderiv
  have hrα_ev : (r ∘ α) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    have hU_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), α t ∈ U :=
      hα_fderiv.continuousAt.eventually (by rw [hα0]; exact hdef.isOpen.mem_nhds hdef.mem_nhd)
    have hq_ne_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), q t ≠ 0 :=
      hq_fderiv.continuousAt.eventually (by
        rw [hq0]
        exact isOpen_ne.mem_nhds (norm_ne_zero_iff.mp (by rw [hp_norm]; exact one_ne_zero)))
    filter_upwards [hU_ev, hq_ne_ev] with t htU hqt
    have hα_norm : ‖α t‖ = 1 := by
      dsimp only [α, s]
      rw [Real.sqrt_sq (norm_nonneg _), norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hqt)]
    exact (hdef.mem_frontier_iff htU).mp (by
      rw [frontier_ball (0 : EuclideanSpace ℂ (Fin (n + 1))) one_ne_zero, mem_sphere_zero_iff_norm]
      exact hα_norm)
  have hzero : HasFDerivAt (𝕜 := ℝ) (r ∘ α) 0 0 :=
    (hasFDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hrα_ev
  have heq := DFunLike.congr_fun (hrα_fderiv.unique hzero) (1 : ℝ)
  simpa using heq

private lemma two_le_of_hasDAngeloOneTypeAtMost_unitBall {n : ℕ}
    {p : EuclideanSpace ℂ (Fin (n + 2))} {Δ : ℝ}
    (h : HasDAngeloOneTypeAtMost (ball (0 : EuclideanSpace ℂ (Fin (n + 2))) 1) p Δ) :
    (2 : ℝ) ≤ Δ := by
  obtain ⟨U, r, hdef, hbound⟩ := h
  let v : EuclideanSpace ℂ (Fin (n + 2)) :=
    if p.ofLp 0 = 0 then EuclideanSpace.single 0 1
    else (-(star (p.ofLp 1))) • EuclideanSpace.single 0 1 +
      (star (p.ofLp 0)) • EuclideanSpace.single 1 1
  have hv_ne : v ≠ 0 := by
    dsimp only [v]; split_ifs with h0
    · intro hEq; have := congrArg (fun x : EuclideanSpace ℂ (Fin (n + 2)) ↦ x.ofLp 0) hEq
      simp at this
    · intro hEq; have := congrArg (fun x : EuclideanSpace ℂ (Fin (n + 2)) ↦ x.ofLp 1) hEq
      simp [h0] at this
  have hv_orthC : inner ℂ p v = 0 := by
    dsimp only [v]; split_ifs with h0
    · rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi; simp [h0]
      · simp [hi]
    · rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hsingle (j : Fin (n + 2)) :
          inner ℂ p (EuclideanSpace.single j (1 : ℂ)) = star (p.ofLp j) := by
        rw [PiLp.inner_apply, Finset.sum_eq_single j]
        · simp [inner]
        · intro i _ hij; simp [hij]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
      rw [hsingle 0, hsingle 1]; ring
  have hre_inner (w : EuclideanSpace ℂ (Fin (n + 2))) :
      inner ℝ p w = (inner ℂ p w).re := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.inner, RCLike.inner_apply]
  have horth1 : inner ℝ p v = 0 := by rw [hre_inner, hv_orthC, Complex.zero_re]
  have horth2 : inner ℝ p (Complex.I • v) = 0 := by
    rw [hre_inner, inner_smul_right, hv_orthC, mul_zero, Complex.zero_re]
  let γ : ℂ → EuclideanSpace ℂ (Fin (n + 2)) := fun ζ ↦ p + ζ • v
  have hγ_an : AnalyticAt ℂ γ 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hγ0 : γ 0 = p := by simp [γ]
  have hord : analyticOrderAt (fun ζ ↦ γ ζ - p) 0 = (1 : ℕ∞) :=
    (hγ_an.sub analyticAt_const).analyticOrderAt_eq_natCast.mpr
      ⟨fun _ ↦ v, analyticAt_const, hv_ne, Filter.Eventually.of_forall fun ζ ↦ by simp [γ]⟩
  have hne_top : analyticOrderAt (fun ζ ↦ γ ζ - p) 0 ≠ ⊤ := by
    rw [hord]; exact ENat.natCast_ne_top 1
  have hord_nat : analyticOrderNatAt (fun ζ ↦ γ ζ - p) 0 = 1 := by
    simp [analyticOrderNatAt, hord]
  have hγ_cd : ContDiffAt ℝ 2 γ 0 :=
    ((contDiff_const.add
      ((contDiff_id (𝕜 := ℂ)).smul contDiff_const)).restrict_scalars ℝ).contDiffAt
  have hφ_cd : ContDiffAt ℝ 2 (r ∘ γ) 0 :=
    (hdef.contDiffOn.contDiffAt
      (by rw [hγ0]; exact hdef.isOpen.mem_nhds hdef.mem_nhd)).comp 0 hγ_cd
  have hφ0 : (r ∘ γ) 0 = 0 := by simp [hγ0, hdef.apply_eq_zero]
  have hγ_fd : HasFDerivAt γ
      ((ContinuousLinearMap.id ℂ ℂ).smulRight v |>.restrictScalars ℝ) 0 := by
    have hC : HasFDerivAt γ ((ContinuousLinearMap.id ℂ ℂ).smulRight v) 0 := by
      simpa [γ] using ((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const v).const_add p
    exact hC.restrictScalars ℝ
  have hφ_fd : fderiv ℝ (r ∘ γ) 0 = 0 := by
    have hrf : HasFDerivAt r (fderiv ℝ r p) (γ 0) := by
      rw [hγ0]; exact hdef.differentiableAt.hasFDerivAt
    rw [(hrf.comp (0 : ℂ) hγ_fd).fderiv]
    ext ζ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, zero_apply]
    have hdecomp : ζ • v = ζ.re • v + ζ.im • (Complex.I • v) := by
      conv_lhs => rw [← Complex.re_add_im ζ]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    rw [hdecomp, map_add, map_smul, map_smul,
      fderiv_definingFn_unitBall_eq_zero_of_inner_zero hdef horth1,
      fderiv_definingFn_unitBall_eq_zero_of_inner_zero hdef horth2]
    simp
  have hle := hbound γ hγ_an hγ0 hne_top 2
    (isBigO_sq_of_contDiffAt_zero_fderiv_zero hφ_cd hφ0 hφ_fd)
  rw [hord_nat] at hle
  simpa using hle

/-- Negative witness: in complex dimension `n + 2 ≥ 2`, no point of `ℂ^{n+2}` has D'Angelo
`1`-type at most `1` for the Euclidean unit ball `ball 0 1 ⊆ ℂ^{n+2}`. -/
theorem not_hasDAngeloOneTypeAtMost_unitBall_one (n : ℕ) (p : EuclideanSpace ℂ (Fin (n + 2))) :
    ¬ HasDAngeloOneTypeAtMost (ball (0 : EuclideanSpace ℂ (Fin (n + 2))) 1) p 1 := fun h ↦ by
  have h2 := two_le_of_hasDAngeloOneTypeAtMost_unitBall h; norm_num at h2

/-- Positive witness: in complex dimension `n + 2 ≥ 2`, the Euclidean unit ball `ball 0 1 ⊆ ℂ^{n+2}`
has sharp global D'Angelo `1`-type `2`. -/
theorem isDAngeloType_unitBall_two (n : ℕ) :
    IsDAngeloType (ball (0 : EuclideanSpace ℂ (Fin (n + 2))) 1) 2 := by
  let p₀ : EuclideanSpace ℂ (Fin (n + 2)) := EuclideanSpace.single 0 1
  have hp₀ : p₀ ∈ frontier (ball (0 : EuclideanSpace ℂ (Fin (n + 2))) 1) := by
    rw [frontier_ball (0 : EuclideanSpace ℂ (Fin (n + 2))) one_ne_zero, mem_sphere_zero_iff_norm]
    simp [p₀]
  exact ⟨⟨p₀, hp₀⟩, fun p hp ↦ hasDAngeloOneTypeAtMost_unitBall_two (n + 1) hp,
    fun Δ' hΔ' ↦ two_le_of_hasDAngeloOneTypeAtMost_unitBall (hΔ' p₀ hp₀)⟩

/-- Positive witness: in complex dimension `n + 2 ≥ 2`, the Euclidean unit ball `ball 0 1 ⊆ ℂ^{n+2}`
is a bounded real-analytic finite-type domain of sharp D'Angelo `1`-type `2`. -/
theorem isBoundedRealAnalyticFiniteTypeDomain_unitBall_two (n : ℕ) :
    IsBoundedRealAnalyticFiniteTypeDomain (ball (0 : EuclideanSpace ℂ (Fin (n + 2))) 1) 2 :=
  ⟨isBoundedRealAnalyticPseudoconvexDomain_unitBall (n + 1), isDAngeloType_unitBall_two n⟩

/-- Negative witness: in complex dimension `n + 2 ≥ 2`, the Euclidean unit ball does not have sharp
D'Angelo `1`-type `1`. -/
theorem not_isBoundedRealAnalyticFiniteTypeDomain_unitBall_one (n : ℕ) :
    ¬ IsBoundedRealAnalyticFiniteTypeDomain (ball (0 : EuclideanSpace ℂ (Fin (n + 2))) 1) 1 := by
  intro h; have heq := h.isDAngeloType.unique (isDAngeloType_unitBall_two n); norm_num at heq

/-- Positive witness: the Euclidean unit ball `ball 0 1 ⊆ ℂ^{n+1}` satisfies uniform intermediate
support bumping, realized with uniform radius `1`, uniform comparability constants independent of
`p ∈ frontier (ball 0 1)`, strictly nested pseudoconvex sectorial/slit-cone bumped domains
`Ω_half ⊂ Ω_star`, and the entire holomorphic linear support function `Φ(z) = inner ℂ p (z - p)`. -/
theorem hasUniformIntermediateSupportBumping_unitBall (n : ℕ) :
    HasUniformIntermediateSupportBumping (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) := by
  refine ⟨1, 1, 100, 1 / 100, 100, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    by norm_num, fun p hp ↦ ?_⟩
  obtain ⟨hpsc_h, hpsc_s, hsub_hs, hp_fr_h, hp_fr_s, hcl_bh, hcl_hs, hp_diff, hΦ_cd, hΦ_da,
    hΦ_fd_ne, hcl_zero, hdist⟩ := unitBall_slitCone_bumping_data hp
  refine ⟨_, _, fun z ↦ inner ℂ p (z - p),
    ⟨⟨⟨hp, isOpen_ball, mem_ball_self zero_lt_one, hpsc_s, hp_fr_s,
        fun z hz ↦ hsub_hs (hcl_bh hz.1)⟩,
      hΦ_cd, hΦ_da, hΦ_fd_ne, ⟨1, 100, zero_lt_one, by norm_num, fun q ⟨hq, _⟩ ↦ ?_⟩, hcl_zero⟩,
      ⟨hp, isOpen_ball, mem_ball_self zero_lt_one, hpsc_h, hp_fr_h, fun z hz ↦ hcl_bh hz.1⟩,
      ⟨hp_fr_h, isOpen_ball, mem_ball_self zero_lt_one, hpsc_s, hp_fr_s, fun z hz ↦ hcl_hs hz.1⟩,
      hsub_hs, hp_diff, ⟨1 / 100, 100, by norm_num, by norm_num, fun q ⟨hq, _⟩ ↦ ?_⟩⟩,
    fun q ⟨hq, _⟩ ↦ ?_, fun q ⟨hq, _⟩ ↦ ?_⟩
  · obtain ⟨_, hlo_s, hhi_s⟩ := hdist q hq; exact ⟨by linarith, by linarith⟩
  · obtain ⟨⟨hlo_h, hhi_h⟩, ⟨hlo_s, hhi_s⟩⟩ := hdist q hq; exact ⟨by linarith, by linarith⟩
  · obtain ⟨_, hlo_s, hhi_s⟩ := hdist q hq; exact ⟨by linarith, by linarith⟩
  · obtain ⟨⟨hlo_h, hhi_h⟩, ⟨hlo_s, hhi_s⟩⟩ := hdist q hq; exact ⟨by linarith, by linarith⟩

/-- Negative witness (Kontinuitätssatz): in complex dimension `n + 2 ≥ 2`, the exterior of the
closed unit ball `(closedBall 0 1)ᶜ ⊆ ℂ^{n+2}` is not locally bumpable at `e₀ = single 0 1`. -/
theorem not_isLocallyBumpableAt_compl_closedBall (n : ℕ) :
    ¬ IsLocallyBumpableAt ((closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1)ᶜ)
        (EuclideanSpace.single 0 1) := by
  let p : EuclideanSpace ℂ (Fin (n + 2)) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin (n + 2)) := EuclideanSpace.single 1 1
  rintro ⟨U, Ω_star, _, hU_open, hpU, hpsc, hp_fr, hbump⟩
  obtain ⟨ε₀, hε₀_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open p hpU
  let ε : ℝ := min (ε₀ / 3) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have h2ε_lt : 2 * ε < ε₀ := by have : ε ≤ ε₀ / 3 := min_le_left _ _; linarith
  have hnorm_comb (a : ℝ) (ζ : ℂ) :
      ‖(a : ℂ) • p + (ε * ζ) • e₁‖ ^ 2 = a ^ 2 + (ε * ‖ζ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have htail : ∑ i : Fin n, ‖((a : ℂ) • p + (ε * ζ) • e₁).ofLp i.succ.succ‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : i.succ.succ ≠ 0 := Fin.succ_ne_zero _
      have h1 : i.succ.succ ≠ 1 := fun h ↦ Fin.succ_ne_zero i (Fin.succ_injective _ h)
      simp [p, e₁, h0, h1]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, htail, add_zero]
    simp [p, e₁, Complex.norm_real, Real.norm_of_nonneg hε_pos.le, sq_abs]
  have hdist_p (t : ℝ) (ζ : ℂ) (ht : 0 ≤ t) (ht_le : t ≤ ε) (hζ : ‖ζ‖ ≤ 1) :
      ((1 + t : ℝ) : ℂ) • p + (ε * ζ) • e₁ ∈ U := by
    apply hball_U; rw [mem_ball, dist_eq_norm]
    have hsub : ((1 + t : ℝ) : ℂ) • p + (ε * ζ) • e₁ - p = (t : ℂ) • p + (ε * ζ) • e₁ := by
      rw [Complex.ofReal_add, add_smul, Complex.ofReal_one, one_smul]; abel
    rw [hsub]
    have hle : ‖(t : ℂ) • p + (ε * ζ) • e₁‖ ^ 2 ≤ (2 * ε) ^ 2 := by
      rw [hnorm_comb]
      have h1 : t ^ 2 ≤ ε ^ 2 := by nlinarith
      have h2 : ε * ‖ζ‖ ≤ ε := by nlinarith
      have h3 : (ε * ‖ζ‖) ^ 2 ≤ ε ^ 2 := by nlinarith [mul_nonneg hε_pos.le (norm_nonneg ζ)]
      nlinarith
    have hlt : ‖(t : ℂ) • p + (ε * ζ) • e₁‖ ≤ 2 * ε := by
      nlinarith [norm_nonneg ((t : ℂ) • p + (ε * ζ) • e₁)]
    exact hlt.trans_lt h2ε_lt
  have hmem_star (t : ℝ) (ζ : ℂ) (ht : 0 ≤ t) (ht_le : t ≤ ε) (hζ : ‖ζ‖ ≤ 1)
      (hpos : 0 < t ∨ ‖ζ‖ = 1) : ((1 + t : ℝ) : ℂ) • p + (ε * ζ) • e₁ ∈ Ω_star := by
    apply hbump
    refine ⟨⟨subset_closure ?_, fun hEq ↦ ?_⟩, hdist_p t ζ ht ht_le hζ⟩
    · rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      have hsq_gt : 1 < ‖((1 + t : ℝ) : ℂ) • p + (ε * ζ) • e₁‖ ^ 2 := by
        rw [hnorm_comb]; rcases hpos with ht_pos | hζ1
        · nlinarith [sq_nonneg (ε * ‖ζ‖)]
        · rw [hζ1, mul_one]; nlinarith
      nlinarith [norm_nonneg (((1 + t : ℝ) : ℂ) • p + (ε * ζ) • e₁)]
    · have hnorm1 : ‖((1 + t : ℝ) : ℂ) • p + (ε * ζ) • e₁‖ ^ 2 = 1 := by rw [hEq]; simp
      rw [hnorm_comb] at hnorm1; rcases hpos with ht_pos | hζ1
      · nlinarith [sq_nonneg (ε * ‖ζ‖)]
      · rw [hζ1, mul_one] at hnorm1; nlinarith
  let K : Set (EuclideanSpace ℂ (Fin (n + 2))) :=
    (fun q : ℝ × ℂ ↦ ((1 + q.1 : ℝ) : ℂ) • p + (ε * q.2) • e₁) ''
      (Icc 0 (ε / 2) ×ˢ sphere (0 : ℂ) 1)
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)).image (by fun_prop)
  have hK_sub : K ⊆ Ω_star := by
    rintro _ ⟨⟨t, ζ⟩, ⟨⟨ht0, ht1⟩, hζ⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hζ
    exact hmem_star t ζ ht0 (ht1.trans (half_le_self hε_pos.le)) (le_of_eq hζ) (Or.inr hζ)
  have hcenter_hull (t : ℝ) (ht_pos : 0 < t) (ht_le : t ≤ ε / 2) :
      ((1 + t : ℝ) : ℂ) • p ∈ pshHull Ω_star K := by
    let zt : EuclideanSpace ℂ (Fin (n + 2)) := ((1 + t : ℝ) : ℂ) • p
    let v : EuclideanSpace ℂ (Fin (n + 2)) := (ε : ℂ) • e₁
    have hD : (fun ζ : ℂ ↦ zt + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ Ω_star := by
      rintro _ ⟨ζ, hζ, rfl⟩; dsimp only
      rw [show zt + ζ • v = ((1 + t : ℝ) : ℂ) • p + (ε * ζ) • e₁ by
        dsimp only [zt, v]; rw [smul_smul, mul_comm]]
      exact hmem_star t ζ ht_pos.le (ht_le.trans (half_le_self hε_pos.le))
        (mem_closedBall_zero_iff.mp hζ) (Or.inl ht_pos)
    have hzt_mem : zt ∈ Ω_star := hD ⟨0, mem_closedBall_self zero_le_one, by simp⟩
    refine mem_pshHull_iff.mpr ⟨hzt_mem, fun u huc hup c hc ↦
      (hup.le_circleAverage huc hzt_mem hD).trans ?_⟩
    have hci : CircleIntegrable (fun ζ : ℂ ↦ u (zt + ζ • v)) 0 1 :=
      (huc.comp (by fun_prop) fun ζ hζ ↦
        hD ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩).circleIntegrable'
    simpa [Real.circleAverage_const] using
      Real.circleAverage_mono hci continuousOn_const.circleIntegrable' fun ζ hζ ↦ by
        have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
        exact hc _ ⟨(t, ζ), ⟨⟨ht_pos.le, ht_le⟩, by simpa using hζ1⟩, by
          dsimp only [zt, v]; rw [smul_smul, mul_comm]⟩
  have hp_cl : p ∈ closure (pshHull Ω_star K) := Metric.mem_closure_iff.mpr fun δ hδ ↦ by
    let t : ℝ := min (ε / 2) (δ / 2); have ht_pos : 0 < t := lt_min (half_pos hε_pos) (half_pos hδ)
    refine ⟨((1 + t : ℝ) : ℂ) • p, hcenter_hull t ht_pos (min_le_left _ _), ?_⟩
    have hsub : p - ((1 + t : ℝ) : ℂ) • p = (-(t : ℂ)) • p := by
      rw [Complex.ofReal_add, add_smul, Complex.ofReal_one, one_smul, neg_smul]; abel
    rw [dist_eq_norm, hsub, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      show ‖p‖ = 1 by simp [p], mul_one]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hp_star : p ∈ Ω_star :=
    pshHull_subset Ω_star K ((hpsc.isPshConvex hK_sub hK_compact).isClosed.closure_eq ▸ hp_cl)
  exact hp_fr.2 (hpsc.isOpen.interior_eq.symm ▸ hp_star)

/-- Negative witness: in complex dimension `n + 2 ≥ 2`, the exterior of the closed unit ball
`(closedBall 0 1)ᶜ ⊆ ℂ^{n+2}` fails `Complex.HasUniformIntermediateSupportBumping`. -/
theorem not_hasUniformIntermediateSupportBumping_compl_closedBall (n : ℕ) :
    ¬ HasUniformIntermediateSupportBumping
        ((closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1)ᶜ) := by
  intro h
  let p : EuclideanSpace ℂ (Fin (n + 2)) := EuclideanSpace.single 0 1
  have hp : p ∈ frontier ((closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1)ᶜ) := by
    rw [frontier_compl, frontier_closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) one_ne_zero,
      mem_sphere_zero_iff_norm]
    simp [p]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hU⟩ := h
  obtain ⟨_, _, _, hB, _, _⟩ := hU p hp
  exact not_isLocallyBumpableAt_compl_closedBall n hB.hasLocalSupportBumpingAt.isLocallyBumpableAt

/-- Negative witness (infinite D'Angelo type): in complex dimension `n + 2 ≥ 2`, the Levi-flat
half-space `{z | (z.ofLp 0).re < 0}` contains the complex line `ζ ↦ ζ • e₁` in its boundary and
therefore fails `Complex.HasDAngeloOneTypeAtMost _ 0 Δ` for every `Δ : ℝ`. -/
theorem not_hasDAngeloOneTypeAtMost_leviFlatHalfSpace (n : ℕ) (Δ : ℝ) :
    ¬ HasDAngeloOneTypeAtMost {z : EuclideanSpace ℂ (Fin (n + 2)) | (z.ofLp 0).re < 0} 0 Δ := by
  let Ω : Set (EuclideanSpace ℂ (Fin (n + 2))) := {z | (z.ofLp 0).re < 0}
  rintro ⟨U, r, hdef, hbound⟩
  let e₀ : EuclideanSpace ℂ (Fin (n + 2)) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin (n + 2)) := EuclideanSpace.single 1 1
  let γ : ℂ → EuclideanSpace ℂ (Fin (n + 2)) := fun ζ ↦ ζ • e₁
  have hΩ_open : IsOpen Ω :=
    isOpen_Iio.preimage (Complex.continuous_re.comp (EuclideanSpace.proj (𝕜 := ℂ) 0).continuous)
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℂ (Fin (n + 2)) ↦ x.ofLp 1) h0; simp [e₁] at this
  have hγ_an : AnalyticAt ℂ γ 0 := analyticAt_id.smul analyticAt_const
  have hγ0 : γ 0 = 0 := zero_smul ℂ e₁
  have hord : analyticOrderAt (fun ζ ↦ γ ζ - 0) 0 = (1 : ℕ∞) :=
    (hγ_an.sub analyticAt_const).analyticOrderAt_eq_natCast.mpr
      ⟨fun _ ↦ e₁, analyticAt_const, he₁_ne, Filter.Eventually.of_forall fun ζ ↦ by simp [γ]⟩
  have hne_top : analyticOrderAt (fun ζ ↦ γ ζ - 0) 0 ≠ ⊤ := by
    rw [hord]; exact ENat.natCast_ne_top 1
  have hord_nat : analyticOrderNatAt (fun ζ ↦ γ ζ - 0) 0 = 1 := by
    rw [analyticOrderNatAt, hord]; rfl
  have hγ_fr (ζ : ℂ) : γ ζ ∈ frontier Ω := by
    have hre0 : ((γ ζ).ofLp 0).re = 0 := by simp [γ, e₁]
    have hnot : γ ζ ∉ Ω := by change ¬ ((γ ζ).ofLp 0).re < 0; rw [hre0]; exact lt_irrefl 0
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨γ ζ + (-(ε / 2 : ℝ) : ℂ) • e₀, ?_, ?_⟩,
      hΩ_open.interior_eq.symm ▸ hnot⟩
    · change ((γ ζ + (-(ε / 2 : ℝ) : ℂ) • e₀).ofLp 0).re < 0; simp [γ, e₀, e₁, hε]
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hε), show ‖e₀‖ = 1 by simp [e₀], mul_one]
      exact half_lt_self hε
  have hrγ_zero : (r ∘ γ) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hU_ev : ∀ᶠ ζ : ℂ in 𝓝 (0 : ℂ), γ ζ ∈ U :=
      hγ_an.continuousAt.eventually (by rw [hγ0]; exact hdef.isOpen.mem_nhds hdef.mem_nhd)
    filter_upwards [hU_ev] with ζ hζU; exact (hdef.mem_frontier_iff hζU).mp (hγ_fr ζ)
  obtain ⟨k, hk⟩ := exists_nat_gt Δ
  have hbigO : Asymptotics.IsBigO (𝓝 (0 : ℂ)) (r ∘ γ) (fun ζ : ℂ ↦ ‖ζ‖ ^ k) :=
    (Asymptotics.isBigO_zero (fun ζ : ℂ ↦ ‖ζ‖ ^ k) (𝓝 (0 : ℂ))).congr' hrγ_zero.symm
      Filter.EventuallyEq.rfl
  have hle := hbound γ hγ_an hγ0 hne_top k hbigO
  rw [hord_nat] at hle; simp only [Nat.cast_one, mul_one] at hle; linarith

end UnitBallAndObstructions

end Complex
