module

public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Viscosity
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.NumberTheory.Real.Irrational

/-!
# Smooth Bounded Euclidean Domains, Inward Normals, Parabolic Hölder Classes, and Compatibility

This module provides (under standard Lean axioms) geometric and analytic foundations on
`EuclideanSpace ℝ (Fin n)` for
boundary-value problems of nonlinear parabolic PDEs:

1. **Smooth bounded and smooth connected domains** (`TauCeti.PDE.IsSmoothBoundedDomain`,
   `TauCeti.PDE.IsSmoothConnectedDomain`): local `C^∞` defining functions, compact closure,
   positive finite Lebesgue measure, global smooth sublevel criterion, Euclidean balls,
   one-dimensional open intervals, disjoint-closure unions, and `[Nontrivial]` witnesses.
2. **Inward unit normals** (`TauCeti.PDE.HasInwardUnitNormalAt`): inward ray and orthogonal
   boundary-tangency formulation, verified on the unit Euclidean ball, plus the zero non-example.
3. **Coordinate Hessian, matrix partial derivatives, uniform parabolicity, parabolic `C^{2,β}`
   Hölder spaces, and corner compatibility** (`TauCeti.PDE.hessianMatrix`,
   `TauCeti.PDE.matrixPartialDeriv`, `TauCeti.PDE.IsUniformlyParabolicMatrix`,
   `TauCeti.PDE.parabolicDist`, `TauCeti.PDE.MemParabolicHolderC2Beta`,
   `TauCeti.PDE.SatisfiesNonlinearParabolicCompatibility`): Hessian algebra and Laplacian trace,
   linear/shifted matrix partial derivatives, exact bridge to `TauCeti.PDE.UniformlyEllipticOn`,
   parabolic `C^{2,β}` API, and infinite-order corner compatibility with local-solution and
   stationary witnesses.

## Main declarations

* `TauCeti.PDE.IsSmoothBoundedDomain`, `TauCeti.PDE.IsSmoothConnectedDomain`,
  `TauCeti.PDE.isSmoothBoundedDomain_of_sublevel`, `TauCeti.PDE.isSmoothBoundedDomain_ball`,
  `TauCeti.PDE.isSmoothConnectedDomain_ball`, `TauCeti.PDE.isSmoothConnectedDomain_Ioo_oneDim`,
  `TauCeti.PDE.isSmoothBoundedDomain_union_of_disjoint_closures`.
* `TauCeti.PDE.HasInwardUnitNormalAt`, `TauCeti.PDE.hasInwardUnitNormalAt_unitBall_basis`.
* `TauCeti.PDE.hessianMatrix`, `TauCeti.PDE.hessianMatrix_isSymm`,
  `TauCeti.PDE.sum_diag_hessianMatrix_eq_laplacian`,
  `TauCeti.PDE.trace_hessianMatrix_eq_laplacian`.
* `TauCeti.PDE.matrixPartialDeriv`, `TauCeti.PDE.matrixPartialDeriv_trace_mul`.
* `TauCeti.PDE.IsUniformlyParabolicMatrix`,
  `TauCeti.PDE.IsUniformlyParabolicMatrix.uniformlyEllipticOn_const`.
* `TauCeti.PDE.parabolicDist`, `TauCeti.PDE.MemParabolicHolderC2Beta`,
  `TauCeti.PDE.MemParabolicHolderC2Beta.contDiffAt_one`,
  `TauCeti.PDE.MemParabolicHolderC2Beta.contDiffAt_two_space`,
  `TauCeti.PDE.not_memParabolicHolderC2Beta_const_of_lt`,
  `TauCeti.PDE.not_memParabolicHolderC2Beta_indicator_time_zero`,
  `TauCeti.PDE.not_memParabolicHolderC2Beta_indicator_rat`.
* `TauCeti.PDE.SatisfiesNonlinearParabolicCompatibility`,
  `TauCeti.PDE.satisfiesNonlinearParabolicCompatibility_of_solution`,
  `TauCeti.PDE.satisfiesNonlinearParabolicCompatibility_stationary`,
  `TauCeti.PDE.not_satisfiesNonlinearParabolicCompatibility_of_ne`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Matrix
open scoped ContDiff Topology

/-! ### Smooth bounded and smooth connected Euclidean domains -/

section SmoothDomains

variable {n : ℕ}

/-- A subset `Ω` of `EuclideanSpace ℝ (Fin n)` is a smooth bounded domain if it is open, bounded,
and every `x₀ ∈ frontier Ω` admits an open neighborhood `V` and a smooth defining function
`φ : EuclideanSpace ℝ (Fin n) → ℝ` with `φ x₀ = 0`, `∇ φ x₀ ≠ 0`, and
`V ∩ Ω = V ∩ {x | φ x < 0}`. -/
def IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧ φ x₀ = 0 ∧
          gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0}

/-- Definitional unfolding of `IsSmoothBoundedDomain`. -/
theorem isSmoothBoundedDomain_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsSmoothBoundedDomain Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0}) := by
  rw [IsSmoothBoundedDomain]

/-- Equivalence characterization of `IsSmoothBoundedDomain` in terms of openness, boundedness,
and local smooth defining charts along `frontier Ω`. -/
@[grind =]
theorem isSmoothBoundedDomain_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsSmoothBoundedDomain Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0} := by
  rw [isSmoothBoundedDomain_def]

/-- A subset `Ω` of `EuclideanSpace ℝ (Fin n)` is a smooth connected domain if it is both a
smooth bounded domain and connected. -/
def IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsSmoothBoundedDomain Ω ∧ IsConnected Ω

/-- Definitional unfolding of `IsSmoothConnectedDomain`. -/
theorem isSmoothConnectedDomain_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsSmoothConnectedDomain Ω = (IsSmoothBoundedDomain Ω ∧ IsConnected Ω) := by
  rw [IsSmoothConnectedDomain]

/-- `Ω` is a smooth connected domain if and only if it is a smooth bounded domain and
connected. -/
@[simp, grind =]
theorem isSmoothConnectedDomain_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsSmoothConnectedDomain Ω ↔ IsSmoothBoundedDomain Ω ∧ IsConnected Ω := by
  rw [isSmoothConnectedDomain_def]

section Projections

variable {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- A smooth bounded domain is open. -/
theorem IsSmoothBoundedDomain.isOpen (hΩ : IsSmoothBoundedDomain Ω) : IsOpen Ω :=
  (isSmoothBoundedDomain_iff.mp hΩ).1

/-- A smooth bounded domain is bounded. -/
theorem IsSmoothBoundedDomain.isBounded (hΩ : IsSmoothBoundedDomain Ω) : Bornology.IsBounded Ω :=
  (isSmoothBoundedDomain_iff.mp hΩ).2.1

/-- The closure of a smooth bounded domain in Euclidean space is compact. -/
theorem IsSmoothBoundedDomain.isCompact_closure (hΩ : IsSmoothBoundedDomain Ω) :
    IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure

/-- Every smooth connected domain is a smooth bounded domain. -/
theorem IsSmoothConnectedDomain.isSmoothBoundedDomain (hΩ : IsSmoothConnectedDomain Ω) :
    IsSmoothBoundedDomain Ω :=
  (isSmoothConnectedDomain_iff.mp hΩ).1

/-- A smooth connected domain is connected. -/
theorem IsSmoothConnectedDomain.isConnected (hΩ : IsSmoothConnectedDomain Ω) : IsConnected Ω :=
  (isSmoothConnectedDomain_iff.mp hΩ).2

/-- A smooth connected domain is open. -/
theorem IsSmoothConnectedDomain.isOpen (hΩ : IsSmoothConnectedDomain Ω) : IsOpen Ω :=
  hΩ.isSmoothBoundedDomain.isOpen

/-- A smooth connected domain is bounded. -/
theorem IsSmoothConnectedDomain.isBounded (hΩ : IsSmoothConnectedDomain Ω) :
    Bornology.IsBounded Ω :=
  hΩ.isSmoothBoundedDomain.isBounded

/-- A smooth connected domain is nonempty. -/
theorem IsSmoothConnectedDomain.nonempty (hΩ : IsSmoothConnectedDomain Ω) : Ω.Nonempty :=
  hΩ.isConnected.nonempty

/-- A smooth connected domain has positive Lebesgue measure. -/
theorem IsSmoothConnectedDomain.measure_pos (hΩ : IsSmoothConnectedDomain Ω) :
    0 < MeasureTheory.volume Ω :=
  hΩ.isOpen.measure_pos MeasureTheory.volume hΩ.nonempty

/-- A smooth connected domain has finite Lebesgue measure. -/
theorem IsSmoothConnectedDomain.measure_lt_top (hΩ : IsSmoothConnectedDomain Ω) :
    MeasureTheory.volume Ω < ⊤ :=
  hΩ.isBounded.measure_lt_top

/-- Lebesgue measure restricted to a smooth connected domain is a finite measure. -/
theorem IsSmoothConnectedDomain.isFiniteMeasure_restrict (hΩ : IsSmoothConnectedDomain Ω) :
    MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict Ω) :=
  ⟨by simpa using hΩ.measure_lt_top⟩

end Projections

/-- Global smooth sublevel criterion: if `φ` is smooth, `{x | φ x < c}` is bounded, and every
point with `φ x = c` has nonzero gradient, then `{x | φ x < c}` is a smooth bounded domain. -/
theorem isSmoothBoundedDomain_of_sublevel {φ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hbdd : Bornology.IsBounded {x | φ x < c}) (hφ : ContDiff ℝ ∞ φ)
    (hreg : ∀ x, φ x = c → gradient φ x ≠ 0) :
    IsSmoothBoundedDomain {x | φ x < c} := by
  have hopen : IsOpen {x | φ x < c} := isOpen_lt hφ.continuous continuous_const
  refine isSmoothBoundedDomain_iff.mpr ⟨hopen, hbdd, fun x₀ hx₀ ↦ ?_⟩
  have hnot : ¬ φ x₀ < c := by simpa [frontier, hopen.interior_eq] using hx₀.2
  have hle : φ x₀ ≤ c :=
    closure_minimal (fun x hx ↦ show φ x ≤ c from le_of_lt hx)
      (isClosed_le hφ.continuous continuous_const) hx₀.1
  have hval : φ x₀ = c := le_antisymm hle (not_lt.mp hnot)
  refine ⟨Set.univ, fun x ↦ φ x - c, isOpen_univ, Set.mem_univ x₀, hφ.sub contDiff_const,
    sub_eq_zero.mpr hval, ?_, by ext x; simp⟩
  have hgrad : gradient (fun x ↦ φ x - c) x₀ = gradient φ x₀ := by
    have hsub : (fun x ↦ φ x - c) = φ - fun _ ↦ c := rfl
    rw [hsub, TauCeti.gradient_sub (hφ.differentiable (by simp) x₀) (differentiableAt_const c)]
    simp [gradient]
  rw [hgrad]
  exact hreg x₀ hval

/-- Every open Euclidean ball of positive radius is a smooth bounded domain. -/
theorem isSmoothBoundedDomain_ball (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IsSmoothBoundedDomain (Metric.ball x₀ R) := by
  have hball :
      Metric.ball x₀ R = {x : EuclideanSpace ℝ (Fin n) | ‖x - x₀‖ ^ 2 < R ^ 2} := by
    ext x
    simp only [Metric.mem_ball, dist_eq_norm, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (x - x₀)],
      fun h ↦ by nlinarith [norm_nonneg (x - x₀)]⟩
  rw [hball]
  refine isSmoothBoundedDomain_of_sublevel (hball ▸ Metric.isBounded_ball) ?_ fun x hx ↦ ?_
  · have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 2) =
        fun x ↦ inner ℝ (x - x₀) (x - x₀) := by
      ext x; exact (real_inner_self_eq_norm_sq (x - x₀)).symm
    rw [hfn]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  · rw [TauCeti.gradient_norm_sq_sub]
    refine smul_ne_zero two_ne_zero fun hzero ↦ ?_
    rw [hzero, norm_zero, zero_pow two_ne_zero] at hx
    nlinarith

/-- Every open Euclidean ball of positive radius is a smooth connected domain. -/
theorem isSmoothConnectedDomain_ball (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IsSmoothConnectedDomain (Metric.ball x₀ R) :=
  isSmoothConnectedDomain_iff.mpr
    ⟨isSmoothBoundedDomain_ball x₀ hR,
      (convex_ball x₀ R).isConnected (Metric.nonempty_ball.mpr hR)⟩

/-- Every nonempty bounded open interval `(a, b)` in `EuclideanSpace ℝ (Fin 1)` is a smooth
connected domain. -/
theorem isSmoothConnectedDomain_Ioo_oneDim {a b : ℝ} (hab : a < b) :
    IsSmoothConnectedDomain {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | a < x 0 ∧ x 0 < b}
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (p x - a) * (p x - b)
  have hS : S = {x | φ x < 0} := by
    ext x
    simp only [S, φ, p, EuclideanSpace.proj, PiLp.proj_apply, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hb⟩; exact mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr hb)
    · intro h
      rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨sub_pos.mp h1, sub_neg.mp h2⟩
      · linarith [sub_neg.mp h1, sub_pos.mp h2]
  have hbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max |a| |b|, fun x hx ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖x‖ = |x 0| := by
      have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
      nlinarith [norm_nonneg x, abs_nonneg (x 0)]
    rw [hnorm]
    exact abs_le.mpr ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
      by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
  have hsmooth : IsSmoothBoundedDomain S := by
    rw [hS]
    refine isSmoothBoundedDomain_of_sublevel (hS ▸ hbdd) ?_ fun x hx ↦ ?_
    · exact (p.contDiff.sub contDiff_const).mul (p.contDiff.sub contDiff_const)
    · have hfd : HasFDerivAt φ ((p x - a) • p + (p x - b) • p) x :=
        (p.hasFDerivAt.sub_const a).mul (p.hasFDerivAt.sub_const b)
      intro hgrad
      have heval : fderiv ℝ φ x (EuclideanSpace.single (0 : Fin 1) 1) = 0 := by
        rw [TauCeti.gradient_eq_zero_iff.mp hgrad]; rfl
      rw [hfd.fderiv] at heval
      simp only [add_apply, smul_apply, p, EuclideanSpace.proj, PiLp.proj_apply,
        PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one] at heval
      simp only [φ, p, EuclideanSpace.proj, PiLp.proj_apply] at hx
      rcases mul_eq_zero.mp hx with hxa | hxb <;> linarith
  have hconv : Convex ℝ S := by
    intro x hx y hy u v hu hv huv
    have hx1 : a < x 0 := hx.1; have hx2 : x 0 < b := hx.2
    have hy1 : a < y 0 := hy.1; have hy2 : y 0 < b := hy.2
    simp only [S, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hu0 : u = 0
    · subst hu0; have hv1 : v = 1 := by linarith
      subst hv1; exact ⟨by linarith, by linarith⟩
    · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have ha1 := mul_lt_mul_of_pos_left hx1 hu'
      have ha2 := mul_le_mul_of_nonneg_left hy1.le hv
      have hb1 := mul_lt_mul_of_pos_left hx2 hu'
      have hb2 := mul_le_mul_of_nonneg_left hy2.le hv
      have hva : u * a + v * a = a := by rw [← add_mul, huv, one_mul]
      have hvb : u * b + v * b = b := by rw [← add_mul, huv, one_mul]
      exact ⟨by linarith, by linarith⟩
  have hne : S.Nonempty := ⟨EuclideanSpace.single (0 : Fin 1) ((a + b) / 2), by
    simp only [S, Set.mem_ofPred_eq, PiLp.ofLp_single, Pi.single_eq_same]
    constructor <;> linarith⟩
  exact isSmoothConnectedDomain_iff.mpr ⟨hsmooth, hconv.isConnected hne⟩

/-- The union of two smooth bounded domains with disjoint closures is a smooth bounded domain. -/
theorem isSmoothBoundedDomain_union_of_disjoint_closures
    {Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsSmoothBoundedDomain Q₁) (h₂ : IsSmoothBoundedDomain Q₂)
    (hdisj : Disjoint (closure Q₁) (closure Q₂)) :
    IsSmoothBoundedDomain (Q₁ ∪ Q₂) := by
  have chart_of_left :
      ∀ {A B : Set (EuclideanSpace ℝ (Fin n))},
        IsSmoothBoundedDomain A → Disjoint (closure A) (closure B) →
        ∀ x₀ ∈ frontier A,
          ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ (A ∪ B) = V ∩ {x | φ x < 0} := by
    intro A B hA hAB x₀ hx₀
    obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      (isSmoothBoundedDomain_iff.mp hA).2.2 x₀ hx₀
    have hx₀notB : x₀ ∉ closure B := Set.disjoint_left.mp hAB hx₀.1
    refine ⟨V ∩ (closure B)ᶜ, φ, hV.inter isClosed_closure.isOpen_compl,
      ⟨hx₀V, hx₀notB⟩, hφ, hφ0, hgrad, ?_⟩
    ext x
    constructor
    · rintro ⟨⟨hxV, hxnotB⟩, hxA | hxB⟩
      · have hxφ : x ∈ V ∩ {y | φ y < 0} := hchart ▸ ⟨hxV, hxA⟩
        exact ⟨⟨hxV, hxnotB⟩, hxφ.2⟩
      · exact (hxnotB (subset_closure hxB)).elim
    · rintro ⟨⟨hxV, hxnotB⟩, hxφ⟩
      have hxA : x ∈ V ∩ A := hchart.symm ▸ ⟨hxV, hxφ⟩
      exact ⟨⟨hxV, hxnotB⟩, Or.inl hxA.2⟩
  refine isSmoothBoundedDomain_iff.mpr
    ⟨h₁.isOpen.union h₂.isOpen, h₁.isBounded.union h₂.isBounded, fun x₀ hx₀ ↦ ?_⟩
  rcases frontier_union_subset Q₁ Q₂ hx₀ with hx₁ | hx₂
  · exact chart_of_left h₁ hdisj x₀ hx₁.1
  · obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      chart_of_left h₂ hdisj.symm x₀ hx₂.2
    exact ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, by simpa [Set.union_comm] using hchart⟩

/-- Positive witness: the open unit disk in `ℝ²` is a smooth connected domain. -/
theorem isSmoothConnectedDomain_unitBall_fin2 :
    IsSmoothConnectedDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isSmoothConnectedDomain_ball 0 zero_lt_one

/-- Positive witness: the union of two disjoint open unit disks in `ℝ²` is a smooth bounded
domain. -/
theorem isSmoothBoundedDomain_twoDisjointBalls_fin2 :
    IsSmoothBoundedDomain
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
        Metric.ball (EuclideanSpace.single (0 : Fin 2) 4) 1) := by
  refine isSmoothBoundedDomain_union_of_disjoint_closures
    (isSmoothBoundedDomain_ball 0 zero_lt_one)
    (isSmoothBoundedDomain_ball (EuclideanSpace.single (0 : Fin 2) 4) zero_lt_one) ?_
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 4
  have h1 : dist x 0 ≤ 1 := Metric.closure_ball_subset_closedBall hx₁
  have h2 : dist x p ≤ 1 := Metric.closure_ball_subset_closedBall hx₂
  have hdist : dist (0 : EuclideanSpace ℝ (Fin 2)) p = 4 := by
    rw [dist_zero_left]; simp [p]
  have htri := dist_triangle (0 : EuclideanSpace ℝ (Fin 2)) x p
  rw [dist_comm (0 : EuclideanSpace ℝ (Fin 2)) x] at htri
  linarith

/-- Negative witness: the empty set is not a smooth connected domain. -/
theorem not_isSmoothConnectedDomain_empty :
    ¬ IsSmoothConnectedDomain (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- Negative witness: the union of two disjoint open unit disks in `ℝ²` is not a smooth connected
domain. -/
theorem not_isSmoothConnectedDomain_twoDisjointBalls_fin2 :
    ¬ IsSmoothConnectedDomain
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
        Metric.ball (EuclideanSpace.single (0 : Fin 2) 4) 1) := by
  intro hconn
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 4
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball p 1
  have hne₁ : ((U₁ ∪ U₂) ∩ U₁).Nonempty :=
    ⟨0, Or.inl (Metric.mem_ball_self zero_lt_one), Metric.mem_ball_self zero_lt_one⟩
  have hne₂ : ((U₁ ∪ U₂) ∩ U₂).Nonempty :=
    ⟨p, Or.inr (Metric.mem_ball_self zero_lt_one), Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨x, -, hx₁, hx₂⟩ := hconn.isConnected.isPreconnected U₁ U₂
    Metric.isOpen_ball Metric.isOpen_ball subset_rfl hne₁ hne₂
  have h1 : dist x 0 < 1 := hx₁
  have h2 : dist x p < 1 := hx₂
  have hdist : dist (0 : EuclideanSpace ℝ (Fin 2)) p = 4 := by
    rw [dist_zero_left]; simp [p]
  have htri := dist_triangle (0 : EuclideanSpace ℝ (Fin 2)) x p
  rw [dist_comm (0 : EuclideanSpace ℝ (Fin 2)) x] at htri
  linarith

/-- Negative witness: a closed Euclidean ball of positive radius in positive dimension is not a
smooth bounded domain (it is not open). -/
theorem not_isSmoothBoundedDomain_closedBall (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ¬ IsSmoothBoundedDomain (Metric.closedBall x₀ R) := by
  intro hdom
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let y : EuclideanSpace ℝ (Fin n) := x₀ + R • e
  have hy : y ∈ Metric.closedBall x₀ R := by
    simp only [Metric.mem_closedBall, dist_eq_norm, y, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hR, he, mul_one, le_rfl]
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hdom.isOpen y hy
  let z : EuclideanSpace ℝ (Fin n) := x₀ + (R + ε / 2) • e
  have hzball : z ∈ Metric.ball y ε := by
    have hzy : z - y = (ε / 2) • e := by
      simp only [z, y]; rw [add_sub_add_left_eq_sub, ← sub_smul]; ring_nf
    rw [Metric.mem_ball, dist_eq_norm, hzy, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hε), he, mul_one]
    linarith
  have hzcl : ‖z - x₀‖ ≤ R := by simpa [dist_eq_norm] using hsub hzball
  have hznorm : ‖z - x₀‖ = R + ε / 2 := by
    simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < R + ε / 2), he, mul_one]
  linarith

end SmoothDomains

/-! ### Inward unit normals -/

section InwardNormals

variable {n : ℕ}

/-- `ν` is an inward unit normal to `Ω` at `x₀` if `x₀ ∈ frontier Ω`, `‖ν‖ = 1`, the inward ray
`x₀ + r • ν` (`0 < r < ε`) lies in `Ω`, and every `τ` orthogonal to `ν` is tangent to a curve
in `frontier Ω` passing through `x₀` at parameter `0`. -/
def HasInwardUnitNormalAt (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₀ ∈ frontier Ω ∧ ‖ν‖ = 1 ∧
    (∃ ε > 0, ∀ r ∈ Set.Ioo (0 : ℝ) ε, x₀ + r • ν ∈ Ω) ∧
    ∀ τ : EuclideanSpace ℝ (Fin n), inner ℝ τ ν = 0 →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        γ 0 = x₀ ∧ HasDerivAt γ τ 0 ∧ ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ frontier Ω

/-- Equivalence characterization of `HasInwardUnitNormalAt` in terms of boundary membership,
unit norm, inward ray inclusion, and boundary tangent curves. -/
@[grind =]
theorem hasInwardUnitNormalAt_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ν x₀ : EuclideanSpace ℝ (Fin n)} :
    HasInwardUnitNormalAt Ω ν x₀ ↔
      x₀ ∈ frontier Ω ∧ ‖ν‖ = 1 ∧
        (∃ ε > 0, ∀ r ∈ Set.Ioo (0 : ℝ) ε, x₀ + r • ν ∈ Ω) ∧
        ∀ τ : EuclideanSpace ℝ (Fin n), inner ℝ τ ν = 0 →
          ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
            γ 0 = x₀ ∧ HasDerivAt γ τ 0 ∧
              ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ frontier Ω := by
  rw [HasInwardUnitNormalAt]

/-- Positive witness: in positive dimension `n`, `-e₀` is an inward unit normal to the open unit
ball `Metric.ball 0 1` at the first standard basis vector `e₀`. -/
theorem hasInwardUnitNormalAt_unitBall_basis (hn : 0 < n) :
    HasInwardUnitNormalAt (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (-EuclideanSpace.single ⟨0, hn⟩ 1) (EuclideanSpace.single ⟨0, hn⟩ 1) := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hfront : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y‖ = 1 → y ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro y hy
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_,
      by simp [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right, hy]⟩
    let t : ℝ := max 0 (1 - ε / 2)
    refine ⟨t • y, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (le_max_left _ _), hy, mul_one]
      exact max_lt zero_lt_one (by linarith)
    · have hsub : y - t • y = (1 - t) • y := by rw [sub_smul, one_smul]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hy, mul_one,
        abs_of_nonneg (sub_nonneg.mpr (max_le zero_le_one (by linarith)))]
      linarith [le_max_right (0 : ℝ) (1 - ε / 2)]
  refine hasInwardUnitNormalAt_iff.mpr ⟨hfront e he, by simp, ?_, ?_⟩
  · refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
    have hsum : e + r • (-e) = (1 - r) • e := by
      rw [smul_neg, ← sub_eq_add_neg, sub_smul, one_smul]
    rw [Metric.mem_ball, dist_zero_right, hsum, norm_smul, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hr.2), he, mul_one]
    linarith [hr.1]
  · intro τ hτ
    have horth : inner ℝ τ e = 0 := by
      have : -inner ℝ τ e = 0 := by simpa [inner_neg_right] using hτ
      linarith
    let s : ℝ → ℝ := fun r ↦ (Real.sqrt (1 + (r * ‖τ‖) ^ 2))⁻¹
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ s r • (e + r • τ)
    have hsderiv : HasDerivAt s 0 0 := by
      have hlin : HasDerivAt (fun r : ℝ ↦ r * ‖τ‖) ‖τ‖ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const ‖τ‖
      have h1 : HasDerivAt (fun r : ℝ ↦ 1 + (r * ‖τ‖) ^ 2) 0 0 := by
        simpa using (hlin.pow 2).const_add 1
      have h2 : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 + (r * ‖τ‖) ^ 2)) 0 0 := by
        simpa using h1.sqrt (by norm_num)
      have hne : Real.sqrt (1 + ((0 : ℝ) * ‖τ‖) ^ 2) ≠ 0 := by norm_num
      exact ((hasDerivAt_inv hne).comp 0 h2).congr_deriv (by norm_num)
    have hvec : HasDerivAt (fun r : ℝ ↦ e + r • τ) τ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const τ).const_add e
    refine ⟨γ, by simp [γ, s, e], (hsderiv.smul hvec).congr_deriv (by simp [s]),
      Filter.Eventually.of_forall fun r ↦ hfront (γ r) ?_⟩
    have hsq : ‖e + r • τ‖ ^ 2 = 1 + (r * ‖τ‖) ^ 2 := by
      rw [norm_add_sq_real, he, inner_smul_right, real_inner_comm, horth, norm_smul,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      ring
    have hsqrt_pos : 0 < Real.sqrt (1 + (r * ‖τ‖) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos),
      ← Real.sqrt_sq (norm_nonneg (e + r • τ)), hsq, inv_mul_cancel₀ hsqrt_pos.ne']

/-- Negative witness: the zero vector is never an inward unit normal. -/
theorem not_hasInwardUnitNormalAt_zero (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ¬ HasInwardUnitNormalAt Ω 0 x₀ := by
  intro h
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin n))‖ = 1 := (hasInwardUnitNormalAt_iff.mp h).2.1
  simp at hnorm

end InwardNormals

/-! ### Coordinate Hessian matrix -/

section HessianMatrix

variable {n : ℕ}

/-- Coordinate Hessian matrix `D² f(x)` of `f : EuclideanSpace ℝ (Fin n) → ℝ` in the standard
orthonormal basis `EuclideanSpace.single i 1`, defined as a static slice of
`TauCeti.PDE.spatialHessianMatrix`. -/
def hessianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  spatialHessianMatrix (fun _ ↦ f) 0 x

/-- Definitional unfolding of `hessianMatrix` as a static slice of `spatialHessianMatrix`. -/
theorem hessianMatrix_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f x = spatialHessianMatrix (fun _ ↦ f) 0 x := by
  rw [hessianMatrix]

/-- Entry `(i, j)` of `hessianMatrix f x` equals the second Fréchet derivative of `f` at `x`
evaluated on the standard basis vectors `EuclideanSpace.single i 1` and
`EuclideanSpace.single j 1`. -/
@[simp, grind =]
theorem hessianMatrix_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [hessianMatrix_def, spatialHessianMatrix_apply]

/-- Symmetry of the coordinate Hessian matrix for a `C²` function (Schwarz's theorem). -/
theorem hessianMatrix_isSymm {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x).IsSymm := by
  rw [hessianMatrix_def]
  exact spatialHessianMatrix_isSymm hf

/-- The coordinate Hessian matrix of a constant function is zero. -/
@[simp]
theorem hessianMatrix_const (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (fun _ ↦ c) x = 0 := by
  ext i j
  have h1 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = fun _ ↦ 0 := by ext y v; simp
  simp [hessianMatrix_apply, h1]

/-- Additivity of the coordinate Hessian matrix at a point where both summands are `C²`. -/
theorem hessianMatrix_add {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    hessianMatrix (f + g) x = hessianMatrix f x + hessianMatrix g x := by
  have hfev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun y hy ↦
      hy.differentiableAt (by decide)
  have hgev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun y hy ↦
      hy.differentiableAt (by decide)
  have heq : fderiv ℝ (f + g) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g :=
    (hfev.and hgev).mono fun y ⟨hfy, hgy⟩ ↦ fderiv_add hfy hgy
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have h2 : fderiv ℝ (fderiv ℝ (f + g)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
    rw [heq.fderiv_eq, fderiv_add hf' hg']
  ext i j
  simp [hessianMatrix_apply, h2]

/-- Scalar homogeneity of the coordinate Hessian matrix. -/
theorem hessianMatrix_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (c • f) x = c • hessianMatrix f x := by
  have h1 : fderiv ℝ (c • f) = c • fderiv ℝ f := fderiv_const_smul_field c
  have h2 : fderiv ℝ (fderiv ℝ (c • f)) = c • fderiv ℝ (fderiv ℝ f) := by
    rw [h1]; exact fderiv_const_smul_field c
  ext i j
  simp [hessianMatrix_apply, h2]

/-- Negation commutes with the coordinate Hessian matrix. -/
@[simp]
theorem hessianMatrix_neg (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (-f) x = -hessianMatrix f x := by
  simpa using hessianMatrix_smul (-1 : ℝ) f x

/-- The sum of the diagonal entries of `hessianMatrix f x` equals `Laplacian.laplacian f x`. -/
theorem sum_diag_hessianMatrix_eq_laplacian
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, hessianMatrix f x i i = Laplacian.laplacian f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [hessianMatrix_apply, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]

/-- The matrix trace of `hessianMatrix f x` equals `Laplacian.laplacian f x`. -/
theorem trace_hessianMatrix_eq_laplacian
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix f x).trace = Laplacian.laplacian f x :=
  sum_diag_hessianMatrix_eq_laplacian f x

end HessianMatrix

/-! ### Matrix partial derivative and uniform parabolicity -/

section MatrixPartialAndParabolicity

variable {n : ℕ}

/-- Entrywise partial derivative matrix `(∂G/∂R_{ij})(R)` of a scalar function `G` on `n × n`
real matrices. -/
def matrixPartialDeriv (G : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s : ℝ ↦ G (R + s • Matrix.single i j 1)) 0

/-- Definitional unfolding of `matrixPartialDeriv`. -/
theorem matrixPartialDeriv_def (G : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    matrixPartialDeriv G R =
      Matrix.of fun i j ↦ deriv (fun s : ℝ ↦ G (R + s • Matrix.single i j 1)) 0 := by
  rw [matrixPartialDeriv]

/-- Entry `(i, j)` of `matrixPartialDeriv G R` equals the directional derivative of `G` at `R`
along the single-entry matrix `Matrix.single i j 1`. -/
@[simp, grind =]
theorem matrixPartialDeriv_apply (G : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixPartialDeriv G R i j = deriv (fun s : ℝ ↦ G (R + s • Matrix.single i j 1)) 0 := by
  rw [matrixPartialDeriv_def, Matrix.of_apply]

/-- The matrix partial derivative of the linear functional `M ↦ ∑ i, ∑ j, A i j * M i j` is
`A`. -/
theorem matrixPartialDeriv_trace_mul {G : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hG : ∀ M, G M = ∑ i, ∑ j, A i j * M i j)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    matrixPartialDeriv G R = A := by
  ext i j
  rw [matrixPartialDeriv_apply]
  let c₀ : ℝ := ∑ a, ∑ b, A a b * R a b
  have hfun :
      (fun s : ℝ ↦ G (R + s • Matrix.single i j 1)) = fun s : ℝ ↦ c₀ + s * A i j := by
    funext s
    rw [hG]
    have hsplit : ∀ a b, A a b * (R + s • Matrix.single i j (1 : ℝ)) a b =
        A a b * R a b + A a b * (s * Matrix.single i j (1 : ℝ) a b) := fun a b ↦ by
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    have hsingle : ∀ a b : Fin n,
        A a b * (s * Matrix.single i j (1 : ℝ) a b) =
          if i = a ∧ j = b then s * A i j else 0 := fun a b ↦ by
      by_cases h : i = a ∧ j = b
      · rcases h with ⟨rfl, rfl⟩; simp [mul_comm]
      · simp [h]
    simp_rw [hsingle]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [hai.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hfun]
  exact (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A i j)).const_add c₀ :
    HasDerivAt (fun s : ℝ ↦ c₀ + s * A i j) (A i j) 0).deriv

/-- Adding a constant to `G` leaves its matrix partial derivative unchanged. -/
@[simp]
theorem matrixPartialDeriv_add_const (G : Matrix (Fin n) (Fin n) ℝ → ℝ) (c : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    matrixPartialDeriv (fun M ↦ G M + c) R = matrixPartialDeriv G R := by
  ext i j; simp [matrixPartialDeriv_apply]

/-- A real `n × n` matrix `A` is `(λ₀, Λ₀)`-uniformly parabolic if `0 < λ₀ ≤ Λ₀`, `A` is
symmetric, and `λ₀ ‖ξ‖² ≤ ∑ i j, A i j * ξ i * ξ j ≤ Λ₀ ‖ξ‖²` for every
`ξ : EuclideanSpace ℝ (Fin n)`. -/
def IsUniformlyParabolicMatrix (lam₀ Lam₀ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ A.IsSymm ∧
    ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
        ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2

/-- Equivalence characterization of `IsUniformlyParabolicMatrix` in terms of positive ellipticity
constants, matrix symmetry, and two-sided quadratic-form bounds. -/
@[grind =]
theorem isUniformlyParabolicMatrix_iff {lam₀ Lam₀ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsUniformlyParabolicMatrix lam₀ Lam₀ A ↔
      0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ A.IsSymm ∧
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
            ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2 := by
  rw [IsUniformlyParabolicMatrix]

private lemma sum_quad_eq_dotProduct_mulVec (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ i, ∑ j, A i j * ξ i * ξ j = ξ ⬝ᵥ (A *ᵥ ξ) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A scalar multiple `c • 1` of the identity matrix is uniformly parabolic for any constants
`0 < λ₀ ≤ c ≤ Λ₀`. -/
theorem isUniformlyParabolicMatrix_smul_one {lam₀ Lam₀ c : ℝ}
    (hlam : 0 < lam₀) (h1 : lam₀ ≤ c) (h2 : c ≤ Lam₀) :
    IsUniformlyParabolicMatrix lam₀ Lam₀ (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  refine isUniformlyParabolicMatrix_iff.mpr
    ⟨hlam, h1.trans h2, Matrix.isSymm_one.smul c, fun ξ ↦ ?_⟩
  rw [sum_quad_eq_dotProduct_mulVec]
  have hval :
      ξ.ofLp ⬝ᵥ ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ξ.ofLp) =
        c * ‖ξ‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.norm_sq_eq]
    congr 1; simp [dotProduct, sq]
  rw [hval]
  exact ⟨mul_le_mul_of_nonneg_right h1 (sq_nonneg _),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg _)⟩

/-- The identity matrix is `(1, 1)`-uniformly parabolic. -/
theorem isUniformlyParabolicMatrix_one :
    IsUniformlyParabolicMatrix 1 1 (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simpa using isUniformlyParabolicMatrix_smul_one (n := n) (c := 1) zero_lt_one le_rfl le_rfl

/-- Bridge to `TauCeti.PDE.UniformlyEllipticOn`: a constant `(λ₀, Λ₀)`-uniformly parabolic
matrix defines a `(λ₀, Λ₀)`-uniformly elliptic constant coefficient field on any set `Ω`. -/
theorem IsUniformlyParabolicMatrix.uniformlyEllipticOn_const {X : Type*} (Ω : Set X)
    {lam₀ Lam₀ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUniformlyParabolicMatrix lam₀ Lam₀ A) :
    UniformlyEllipticOn Ω (fun _ ↦ A) lam₀ Lam₀ := by
  obtain ⟨hlam, hle, hsymm, hquad⟩ := isUniformlyParabolicMatrix_iff.mp hA
  have hLam_nonneg : 0 ≤ Lam₀ := hlam.le.trans hle
  let B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun η ξ ↦ η ⬝ᵥ (A *ᵥ ξ)
  have hB_symm : ∀ η ξ, B η ξ = B ξ η := fun η ξ ↦ by
    calc
      η ⬝ᵥ (A *ᵥ ξ) = η ⬝ᵥ (Aᵀ *ᵥ ξ) := by rw [hsymm.eq]
      _ = ξ ⬝ᵥ (A *ᵥ η) := Matrix.dotProduct_transpose_mulVec A η ξ
  have hB_nonneg : ∀ ξ, 0 ≤ B ξ ξ := fun ξ ↦ by
    have hlow := (hquad ξ).1
    rw [sum_quad_eq_dotProduct_mulVec] at hlow
    exact (mul_nonneg hlam.le (sq_nonneg _)).trans hlow
  refine UniformlyEllipticOn.of_bounds hlam hle (fun _ _ ξ ↦ ?_) (fun _ _ η ξ ↦ ?_)
  · rw [Matrix.toQuadraticForm'_apply, ← sum_quad_eq_dotProduct_mulVec]
    exact (hquad ξ).1
  · have hcs : (B η ξ) ^ 2 ≤ B η η * B ξ ξ := by
      have hpoly : ∀ t : ℝ, 0 ≤ B η η + 2 * t * B η ξ + t ^ 2 * B ξ ξ := fun t ↦ by
        have h0 := hB_nonneg (η + t • ξ)
        have hexp : B (η + t • ξ) (η + t • ξ) =
            B η η + 2 * t * B η ξ + t ^ 2 * B ξ ξ := by
          simp only [B, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
            dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            hB_symm ξ η]
          ring
        linarith
      by_cases hξ0 : B ξ ξ = 0
      · have hηξ0 : B η ξ = 0 := by
          by_contra hne
          have ht := hpoly (-(B η η + 1) / (2 * B η ξ))
          rw [hξ0, mul_zero, add_zero] at ht
          have hmul : 2 * (-(B η η + 1) / (2 * B η ξ)) * B η ξ = -(B η η + 1) := by
            field_simp [hne]
          linarith
        rw [hηξ0, hξ0]; norm_num
      · have hξpos : 0 < B ξ ξ := lt_of_le_of_ne (hB_nonneg ξ) (Ne.symm hξ0)
        have ht := hpoly (-(B η ξ) / B ξ ξ)
        have hmul :
            (B η η + 2 * (-(B η ξ) / B ξ ξ) * B η ξ +
              (-(B η ξ) / B ξ ξ) ^ 2 * B ξ ξ) * B ξ ξ =
              B η η * B ξ ξ - (B η ξ) ^ 2 := by
          field_simp [hξpos.ne']; ring
        have hnonneg : 0 ≤ B η η * B ξ ξ - (B η ξ) ^ 2 := by
          rw [← hmul]; exact mul_nonneg ht hξpos.le
        linarith
    have hη_up : B η η ≤ Lam₀ * ‖η‖ ^ 2 := by
      dsimp only [B]; rw [← sum_quad_eq_dotProduct_mulVec]; exact (hquad η).2
    have hξ_up : B ξ ξ ≤ Lam₀ * ‖ξ‖ ^ 2 := by
      dsimp only [B]; rw [← sum_quad_eq_dotProduct_mulVec]; exact (hquad ξ).2
    have hsq : (B η ξ) ^ 2 ≤ (Lam₀ * ‖η‖ * ‖ξ‖) ^ 2 := calc
      (B η ξ) ^ 2 ≤ B η η * B ξ ξ := hcs
      _ ≤ (Lam₀ * ‖η‖ ^ 2) * (Lam₀ * ‖ξ‖ ^ 2) :=
        mul_le_mul hη_up hξ_up (hB_nonneg ξ) (mul_nonneg hLam_nonneg (sq_nonneg _))
      _ = (Lam₀ * ‖η‖ * ‖ξ‖) ^ 2 := by ring
    have hrhs : 0 ≤ Lam₀ * ‖η‖ * ‖ξ‖ := by positivity
    rw [← sq_abs (B η ξ)] at hsq
    nlinarith [abs_nonneg (B η ξ)]

/-- Negative witness: in positive dimension `n`, the zero matrix is never uniformly parabolic. -/
theorem not_isUniformlyParabolicMatrix_zero (hn : 0 < n) (lam₀ Lam₀ : ℝ) :
    ¬ IsUniformlyParabolicMatrix lam₀ Lam₀ (0 : Matrix (Fin n) (Fin n) ℝ) := by
  intro h
  obtain ⟨hlam, -, -, hquad⟩ := isUniformlyParabolicMatrix_iff.mp h
  have hlow := (hquad (EuclideanSpace.single ⟨0, hn⟩ 1)).1
  simp at hlow
  linarith

end MatrixPartialAndParabolicity

/-! ### Parabolic distance, `C^{2,β}` Hölder membership, and corner compatibility -/

section ParabolicHolderAndCompatibility

variable {n : ℕ}

/-- Parabolic distance `‖x₁ - x₂‖ + √|t₁ - t₂|` on space-time
`EuclideanSpace ℝ (Fin n) × ℝ`. -/
def parabolicDist (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  ‖z₁.1 - z₂.1‖ + Real.sqrt |z₁.2 - z₂.2|

/-- Definitional unfolding of `parabolicDist`. -/
theorem parabolicDist_def (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicDist z₁ z₂ = ‖z₁.1 - z₂.1‖ + Real.sqrt |z₁.2 - z₂.2| := by
  rw [parabolicDist]

/-- The parabolic distance is nonnegative. -/
theorem parabolicDist_nonneg (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    0 ≤ parabolicDist z₁ z₂ := by
  rw [parabolicDist_def]; positivity

/-- The parabolic distance from a point to itself is zero. -/
@[simp]
theorem parabolicDist_self (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicDist z z = 0 := by
  simp [parabolicDist_def]

/-- The parabolic distance is symmetric. -/
theorem parabolicDist_comm (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicDist z₁ z₂ = parabolicDist z₂ z₁ := by
  rw [parabolicDist_def, parabolicDist_def, norm_sub_rev, abs_sub_comm]

/-- Quantitative parabolic Hölder `C^{2,β}` membership on a space-time subset `S` with exponent
`β ∈ (0, 1)` and bound `C₂ ≥ 0`: at every point `z ∈ S`, `u` is jointly `C¹` in space-time and
spatially `C²`, with uniform bounds on `u`, `∇_x u`, `∂_t u`, and `D²_x u`, parabolic
`β`-Hölder bounds on `∂_t u` and `D²_x u`, and time `((1 + β) / 2)`-Hölder bound on `∇_x u`. -/
def MemParabolicHolderC2Beta (β C₂ : ℝ) (S : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧
    (∀ z ∈ S,
      |u z.1 z.2| ≤ C₂ ∧
        ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ C₂ ∧
        |deriv (u z.1) z.2| ≤ C₂ ∧
        ∀ i j, |hessianMatrix (fun y ↦ u y z.2) z.1 i j| ≤ C₂) ∧
    (∀ z₁ ∈ S, ∀ z₂ ∈ S,
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
        C₂ * parabolicDist z₁ z₂ ^ β) ∧
    (∀ z₁ ∈ S, ∀ z₂ ∈ S, ∀ i j,
      |hessianMatrix (fun y ↦ u y z₁.2) z₁.1 i j -
        hessianMatrix (fun y ↦ u y z₂.2) z₂.1 i j| ≤
        C₂ * parabolicDist z₁ z₂ ^ β) ∧
    (∀ x, ∀ t₁ t₂, (x, t₁) ∈ S → (x, t₂) ∈ S →
      ‖gradient (fun y ↦ u y t₁) x - gradient (fun y ↦ u y t₂) x‖ ≤
        C₂ * |t₁ - t₂| ^ ((1 + β) / 2)) ∧
    (∀ z ∈ S,
      ContDiffAt ℝ 1 (Function.uncurry u) z ∧
        ContDiffAt ℝ 2 (fun y ↦ u y z.2) z.1)

/-- Equivalence characterization of `MemParabolicHolderC2Beta` in terms of `β ∈ (0, 1)`,
nonnegativity of `C₂`, uniform `C²` bounds, parabolic Hölder seminorm bounds, and joint `C¹` /
spatial `C²` regularity on `S`. -/
@[grind =]
theorem memParabolicHolderC2Beta_iff {β C₂ : ℝ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    MemParabolicHolderC2Beta β C₂ S u ↔
      0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧
        (∀ z ∈ S,
          |u z.1 z.2| ≤ C₂ ∧
            ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ C₂ ∧
            |deriv (u z.1) z.2| ≤ C₂ ∧
            ∀ i j, |hessianMatrix (fun y ↦ u y z.2) z.1 i j| ≤ C₂) ∧
        (∀ z₁ ∈ S, ∀ z₂ ∈ S,
          |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
            C₂ * parabolicDist z₁ z₂ ^ β) ∧
        (∀ z₁ ∈ S, ∀ z₂ ∈ S, ∀ i j,
          |hessianMatrix (fun y ↦ u y z₁.2) z₁.1 i j -
            hessianMatrix (fun y ↦ u y z₂.2) z₂.1 i j| ≤
            C₂ * parabolicDist z₁ z₂ ^ β) ∧
        (∀ x, ∀ t₁ t₂, (x, t₁) ∈ S → (x, t₂) ∈ S →
          ‖gradient (fun y ↦ u y t₁) x - gradient (fun y ↦ u y t₂) x‖ ≤
            C₂ * |t₁ - t₂| ^ ((1 + β) / 2)) ∧
        (∀ z ∈ S,
          ContDiffAt ℝ 1 (Function.uncurry u) z ∧
            ContDiffAt ℝ 2 (fun y ↦ u y z.2) z.1) := by
  rw [MemParabolicHolderC2Beta]

/-- A function in `MemParabolicHolderC2Beta β C₂ S` is jointly `C¹` at every point of `S`. -/
theorem MemParabolicHolderC2Beta.contDiffAt_one {β C₂ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : MemParabolicHolderC2Beta β C₂ S u) {z : EuclideanSpace ℝ (Fin n) × ℝ} (hz : z ∈ S) :
    ContDiffAt ℝ 1 (Function.uncurry u) z :=
  ((memParabolicHolderC2Beta_iff.mp hu).2.2.2.2.2.2.2 z hz).1

/-- A function in `MemParabolicHolderC2Beta β C₂ S` is spatially `C²` at every point of `S`. -/
theorem MemParabolicHolderC2Beta.contDiffAt_two_space {β C₂ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : MemParabolicHolderC2Beta β C₂ S u) {z : EuclideanSpace ℝ (Fin n) × ℝ} (hz : z ∈ S) :
    ContDiffAt ℝ 2 (fun y ↦ u y z.2) z.1 :=
  ((memParabolicHolderC2Beta_iff.mp hu).2.2.2.2.2.2.2 z hz).2

/-- Every function belongs to `MemParabolicHolderC2Beta β C₂ ∅` whenever `0 < β < 1` and
`0 ≤ C₂`. -/
theorem memParabolicHolderC2Beta_empty {β C₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : 0 ≤ C₂) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    MemParabolicHolderC2Beta β C₂ ∅ u :=
  memParabolicHolderC2Beta_iff.mpr ⟨hβ0, hβ1, hC, by simp, by simp, by simp, by simp, by simp⟩

/-- Parabolic `C^{2,β}` membership is monotone under shrinking the space-time set `S`. -/
theorem MemParabolicHolderC2Beta.mono {β C₂ : ℝ}
    {S S' : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : MemParabolicHolderC2Beta β C₂ S u) (hsub : S' ⊆ S) :
    MemParabolicHolderC2Beta β C₂ S' u := by
  obtain ⟨hβ0, hβ1, hC, h0, h1, h2, h3, hreg⟩ := memParabolicHolderC2Beta_iff.mp hu
  exact memParabolicHolderC2Beta_iff.mpr
    ⟨hβ0, hβ1, hC,
      fun z hz ↦ h0 z (hsub hz),
      fun z₁ hz₁ z₂ hz₂ ↦ h1 z₁ (hsub hz₁) z₂ (hsub hz₂),
      fun z₁ hz₁ z₂ hz₂ i j ↦ h2 z₁ (hsub hz₁) z₂ (hsub hz₂) i j,
      fun x t₁ t₂ h₁ h₂ ↦ h3 x t₁ t₂ (hsub h₁) (hsub h₂),
      fun z hz ↦ hreg z (hsub hz)⟩

/-- Every constant space-time function `fun _ _ ↦ c` belongs to `MemParabolicHolderC2Beta β C₂ S`
whenever `0 < β < 1` and `|c| ≤ C₂`. -/
theorem memParabolicHolderC2Beta_const {β C₂ : ℝ}
    (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (c : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : |c| ≤ C₂) :
    MemParabolicHolderC2Beta β C₂ S (fun _ _ ↦ c) := by
  have hC : 0 ≤ C₂ := (abs_nonneg c).trans hc
  refine memParabolicHolderC2Beta_iff.mpr ⟨hβ0, hβ1, hC, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _
    exact ⟨hc, by simp [hC], by simp [hC], fun _ _ ↦ by simp [hC]⟩
  · intro z₁ _ z₂ _
    simp only [deriv_const, sub_self, abs_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (parabolicDist_nonneg z₁ z₂) β)
  · intro z₁ _ z₂ _ _ _
    simp only [hessianMatrix_const, Matrix.zero_apply, sub_self, abs_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (parabolicDist_nonneg z₁ z₂) β)
  · intro _ _ _ _ _
    simp only [sub_self, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)
  · intro _ _
    exact ⟨contDiffAt_const, contDiffAt_const⟩

/-- Negative witness: a constant function `fun _ _ ↦ c` fails `MemParabolicHolderC2Beta β C₂ S`
whenever `S` contains a point `(x, t)` and `C₂ < |c|`. -/
theorem not_memParabolicHolderC2Beta_const_of_lt {β C₂ c : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hxt : (x, t) ∈ S) (hlt : C₂ < |c|) :
    ¬ MemParabolicHolderC2Beta β C₂ S (fun _ _ ↦ c) := by
  intro h
  have hle : |c| ≤ C₂ := ((memParabolicHolderC2Beta_iff.mp h).2.2.2.1 (x, t) hxt).1
  linarith

/-- Negative witness: the discontinuous time-slice indicator `1_{t = 0}` fails
`MemParabolicHolderC2Beta β C₂ S` whenever `(x, 0) ∈ S`. -/
theorem not_memParabolicHolderC2Beta_indicator_time_zero {β C₂ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {x : EuclideanSpace ℝ (Fin n)}
    (hx0 : (x, (0 : ℝ)) ∈ S) :
    ¬ MemParabolicHolderC2Beta β C₂ S (fun _ t ↦ if t = 0 then (1 : ℝ) else 0) := by
  intro h
  let f : ℝ → ℝ := fun t ↦ if t = 0 then (1 : ℝ) else 0
  have hcont : ContinuousAt f 0 :=
    (h.contDiffAt_one hx0).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  have hlt : dist (f (δ / 2)) (f 0) < 1 / 2 := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  have hf1 : f (δ / 2) = 0 := by simp [f, (half_pos hδ).ne']
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf1, hf0, Real.dist_eq] at hlt
  norm_num at hlt

/-- Negative witness: the Dirichlet indicator `1_ℚ(t)` fails `MemParabolicHolderC2Beta β C₂ S`
at every point `(x, t) ∈ S`. -/
theorem not_memParabolicHolderC2Beta_indicator_rat {β C₂ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hxt : (x, t) ∈ S) :
    ¬ MemParabolicHolderC2Beta β C₂ S
      (fun _ s ↦ Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ)) s) := by
  intro h
  let f : ℝ → ℝ := Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ))
  have hcont : ContinuousAt f t :=
    (h.contDiffAt_one hxt).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + δ by linarith)
  obtain ⟨r, hr_irr, hr1, hr2⟩ := exists_irrational_btwn (show t < t + δ by linarith)
  have hfq : dist (f (q : ℝ)) (f t) < 1 / 2 := hball (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]; linarith)
  have hfr : dist (f r) (f t) < 1 / 2 := hball (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]; linarith)
  have hfq_val : f (q : ℝ) = 1 := Set.indicator_of_mem (Set.mem_range_self q) _
  have hfr_val : f r = 0 := Set.indicator_of_notMem hr_irr _
  have htri : dist (f (q : ℝ)) (f r) < 1 := by
    linarith [dist_triangle_right (f (q : ℝ)) (f r) (f t)]
  rw [hfq_val, hfr_val, Real.dist_eq] at htri
  norm_num at htri

/-- Infinite-order nonlinear parabolic corner compatibility of boundary data `g` and initial data
`u₀` for `∂_t u = F(x, u, ∇ u, D² u)` along `U ∩ frontier Q`: there exists a local smooth
function `w` on an open neighborhood of `(U ∩ frontier Q) × {0}` matching all spatial derivatives
of `u₀` at `t = 0`, matching `g` on `(U ∩ frontier Q) × (-δ, δ)`, and solving the PDE to
infinite order in both space and time (`iteratedFDeriv ℝ m` vanishing at `(x, 0)`) along
`U ∩ frontier Q`. -/
def SatisfiesNonlinearParabolicCompatibility (Q U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (g u₀ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ),
    0 < δ ∧
      (∀ x ∈ U ∩ frontier Q, ∀ t ∈ Set.Ioo (-δ) δ,
        ContDiffAt ℝ ∞ (Function.uncurry w) (x, t)) ∧
      (∀ x ∈ U ∩ frontier Q,
        w x 0 = u₀ x ∧
          ∀ m : ℕ, iteratedFDeriv ℝ m (fun y ↦ w y 0) x = iteratedFDeriv ℝ m u₀ x) ∧
      (∀ x ∈ U ∩ frontier Q, ∀ t ∈ Set.Ioo (-δ) δ, w x t = g x) ∧
      ∀ x ∈ U ∩ frontier Q, ∀ m : ℕ,
        iteratedFDeriv ℝ m
          (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
            deriv (w z.1) z.2 -
              F z.1 (w z.1 z.2) (gradient (fun y ↦ w y z.2) z.1)
                (hessianMatrix (fun y ↦ w y z.2) z.1)) (x, 0) = 0

section CompatibilityLemmas

variable {Q U : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
    Matrix (Fin n) (Fin n) ℝ → ℝ}
  {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Equivalence characterization of `SatisfiesNonlinearParabolicCompatibility` via a local
smooth corner extension matching `u₀`, `g`, and the PDE to infinite order. -/
@[grind =]
theorem satisfiesNonlinearParabolicCompatibility_iff :
    SatisfiesNonlinearParabolicCompatibility Q U F g u₀ ↔
      ∃ (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ),
        0 < δ ∧
          (∀ x ∈ U ∩ frontier Q, ∀ t ∈ Set.Ioo (-δ) δ,
            ContDiffAt ℝ ∞ (Function.uncurry w) (x, t)) ∧
          (∀ x ∈ U ∩ frontier Q,
            w x 0 = u₀ x ∧
              ∀ m : ℕ,
                iteratedFDeriv ℝ m (fun y ↦ w y 0) x = iteratedFDeriv ℝ m u₀ x) ∧
          (∀ x ∈ U ∩ frontier Q, ∀ t ∈ Set.Ioo (-δ) δ, w x t = g x) ∧
          ∀ x ∈ U ∩ frontier Q, ∀ m : ℕ,
            iteratedFDeriv ℝ m
              (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
                deriv (w z.1) z.2 -
                  F z.1 (w z.1 z.2) (gradient (fun y ↦ w y z.2) z.1)
                    (hessianMatrix (fun y ↦ w y z.2) z.1)) (x, 0) = 0 := by
  rw [SatisfiesNonlinearParabolicCompatibility]

/-- Any local smooth solution `w` solving the PDE on a space-time neighborhood of each corner
`(x, 0)` (`x ∈ U ∩ frontier Q`), matching `u₀` near `x` at `t = 0`, and matching `g` on
`(U ∩ frontier Q) × (-δ, δ)` witnesses infinite-order nonlinear parabolic compatibility. -/
theorem satisfiesNonlinearParabolicCompatibility_of_solution
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsmooth : ∀ x ∈ U ∩ frontier Q, ∀ t ∈ Set.Ioo (-δ) δ,
      ContDiffAt ℝ ∞ (Function.uncurry w) (x, t))
    (hinit : ∀ x ∈ U ∩ frontier Q, ∀ᶠ y in 𝓝 x, w y 0 = u₀ y)
    (hbdy : ∀ x ∈ U ∩ frontier Q, ∀ t ∈ Set.Ioo (-δ) δ, w x t = g x)
    (hpde : ∀ x ∈ U ∩ frontier Q, ∀ᶠ z : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 (x, (0 : ℝ)),
      deriv (w z.1) z.2 =
        F z.1 (w z.1 z.2) (gradient (fun y ↦ w y z.2) z.1)
          (hessianMatrix (fun y ↦ w y z.2) z.1)) :
    SatisfiesNonlinearParabolicCompatibility Q U F g u₀ := by
  refine satisfiesNonlinearParabolicCompatibility_iff.mpr
    ⟨w, δ, hδ, hsmooth, fun x hx ↦ ?_, hbdy, fun x hx m ↦ ?_⟩
  · have hev : (fun y ↦ w y 0) =ᶠ[𝓝 x] u₀ := hinit x hx
    exact ⟨hev.eq_of_nhds, fun m ↦ (hev.iteratedFDeriv ℝ m).eq_of_nhds⟩
  · have hev : (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        deriv (w z.1) z.2 -
          F z.1 (w z.1 z.2) (gradient (fun y ↦ w y z.2) z.1)
            (hessianMatrix (fun y ↦ w y z.2) z.1)) =ᶠ[𝓝 (x, (0 : ℝ))] 0 := by
      filter_upwards [hpde x hx] with z hz
      exact sub_eq_zero.mpr hz
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
    simp

/-- Stationary compatibility witness: if `u₀` is smooth on `U ∩ frontier Q`, agrees with `g` on
`U ∩ frontier Q`, and satisfies `F y (u₀ y) (∇ u₀ y) (D² u₀ y) = 0` on a neighborhood of each
`x ∈ U ∩ frontier Q`, then `(g, u₀)` satisfies infinite-order nonlinear parabolic compatibility. -/
theorem satisfiesNonlinearParabolicCompatibility_stationary
    (hu₀ : ∀ x ∈ U ∩ frontier Q, ContDiffAt ℝ ∞ u₀ x)
    (hg : ∀ x ∈ U ∩ frontier Q, u₀ x = g x)
    (hF : ∀ x ∈ U ∩ frontier Q, ∀ᶠ y in 𝓝 x,
      F y (u₀ y) (gradient u₀ y) (hessianMatrix u₀ y) = 0) :
    SatisfiesNonlinearParabolicCompatibility Q U F g u₀ :=
  satisfiesNonlinearParabolicCompatibility_of_solution
    (w := fun x _ ↦ u₀ x) (δ := 1) zero_lt_one
    (fun x hx t _ ↦ (hu₀ x hx).comp (x, t) contDiffAt_fst)
    (fun _ _ ↦ Filter.EventuallyEq.rfl)
    (fun x hx _ _ ↦ hg x hx)
    (fun x hx ↦ (continuousAt_fst.eventually (hF x hx)).mono fun z hz ↦ by
      rw [deriv_const]
      exact hz.symm)

/-- Negative witness: if boundary data `g` and initial data `u₀` disagree at a corner point
`x ∈ U ∩ frontier Q`, then `(g, u₀)` fails `SatisfiesNonlinearParabolicCompatibility`. -/
theorem not_satisfiesNonlinearParabolicCompatibility_of_ne
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U ∩ frontier Q) (hne : u₀ x ≠ g x) :
    ¬ SatisfiesNonlinearParabolicCompatibility Q U F g u₀ := by
  intro h
  obtain ⟨w, δ, hδ, -, hinit, hbdy, -⟩ :=
    satisfiesNonlinearParabolicCompatibility_iff.mp h
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  exact hne ((hinit x hx).1.symm.trans (hbdy x hx 0 h0))

end CompatibilityLemmas

end ParabolicHolderAndCompatibility

end TauCeti.PDE

end
