module

public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Variational.EulerLagrange
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# Nonholonomic Variational Principles: d'Alembert–Lagrange, Hamilton–Suslov, and Modified
Vakonomic Dynamics

Variational formulations and multiplier equations for nonholonomic mechanical systems on
$\mathbb{R}^n$ (`Fin n → ℝ`) with $\kappa$ kinematic constraints
(`Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ`).

## Main declarations

- **d'Alembert–Lagrange principle and multipliers**:
  `PaperLib.Dynamics.SatisfiesDAlembertLagrange`,
  `PaperLib.Dynamics.satisfiesDAlembertLagrange_iff_forall_satisfiesCetaev`,
  `PaperLib.Dynamics.SatisfiesDAlembertLagrangeMultipliers`,
  `PaperLib.Dynamics.satisfiesDAlembertLagrange_iff_exists_multipliers`,
  `PaperLib.Dynamics.dAlembertLagrangeMultipliers_unique_of_isRegularConstraint`, and
  `PaperLib.Dynamics.existsUnique_dAlembertLagrangeMultipliers_of_isRegularConstraint`.
- **Constrained Lagrangian and modified vakonomic equations**:
  `PaperLib.Dynamics.constrainedLagrangian`,
  `PaperLib.Dynamics.posPartial_constrainedLagrangian`,
  `PaperLib.Dynamics.velPartial_constrainedLagrangian`,
  `PaperLib.Dynamics.lagrangianDeriv_constrainedLagrangian`,
  `PaperLib.Dynamics.SatisfiesModifiedVakonomic`,
  `PaperLib.Dynamics.SatisfiesStandardVakonomic`, and
  `PaperLib.Dynamics.satisfiesModifiedVakonomic_zero_iff_satisfiesStandardVakonomic`.
- **Integral variational derivations**: `PaperLib.Dynamics.hamiltonSuslovIntegrand`,
  `PaperLib.Dynamics.hamiltonSuslovIntegrand_eq`,
  `PaperLib.Dynamics.integral_hamiltonSuslovIntegrand_eq`,
  `PaperLib.Dynamics.lagrangianDeriv_eq_zero_of_integral_hamiltonSuslovIntegrand_eq_zero`,
  `PaperLib.Dynamics.totalVar_constrainedLagrangian_eq`,
  `PaperLib.Dynamics.integral_totalVar_constrainedLagrangian_eq`, and
  `PaperLib.Dynamics.satisfiesModifiedVakonomic_iff_integral_totalVar_eq_zero`.
- **Operative assumption simplification**:
  `PaperLib.Dynamics.SatisfiesOperativeAssumption`,
  `PaperLib.Dynamics.satisfiesModifiedVakonomic_iff_of_satisfiesOperativeAssumption`, and
  `PaperLib.Dynamics.sum_lagrangianDeriv_sub_transpositionalMatrix_eq_zero_of_operative`.
-/

public section

namespace PaperLib.Dynamics

open MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

/-! ### d'Alembert–Lagrange principle and Lagrange multipliers -/

section DAlembertLagrange

variable {κ n : ℕ}

/-- The **d'Alembert–Lagrange principle** at time `t`: the Lagrangian derivative of `L` along `q`
annihilates every Četaev virtual displacement `dq ∈ cetaevSubspace g (q t) (deriv q t) t`. -/
def SatisfiesDAlembertLagrange
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) : Prop :=
  ∀ dq ∈ cetaevSubspace g (q t) (deriv q t) t, ∑ i : Fin n, lagrangianDeriv i L q t * dq i = 0

theorem satisfiesDAlembertLagrange_def
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) :
    SatisfiesDAlembertLagrange L g q t ↔
      ∀ dq ∈ cetaevSubspace g (q t) (deriv q t) t,
        ∑ i : Fin n, lagrangianDeriv i L q t * dq i = 0 :=
  Iff.rfl

theorem satisfiesDAlembertLagrange_iff
    {L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q : ℝ → Fin n → ℝ} {t : ℝ} :
    SatisfiesDAlembertLagrange L g q t ↔
      ∀ dq ∈ cetaevSubspace g (q t) (deriv q t) t,
        ∑ i : Fin n, lagrangianDeriv i L q t * dq i = 0 :=
  Iff.rfl

/-- Equivalence between `SatisfiesDAlembertLagrange` and annihilation along all variation curves
satisfying `SatisfiesCetaev g q dq t`. -/
theorem satisfiesDAlembertLagrange_iff_forall_satisfiesCetaev
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) :
    SatisfiesDAlembertLagrange L g q t ↔
      ∀ dq : ℝ → Fin n → ℝ, SatisfiesCetaev g q dq t →
        ∑ i : Fin n, lagrangianDeriv i L q t * dq t i = 0 := by
  rw [satisfiesDAlembertLagrange_iff]
  constructor
  · intro h dq hdq
    refine h (dq t) ((mem_cetaevSubspace_iff_dotProduct g (q t) (deriv q t) t (dq t)).mpr
      fun ν ↦ ?_)
    have hν := (satisfiesCetaev_iff.mp hdq) ν
    rwa [cetaevVar_apply] at hν
  · intro h dq hdq
    have hcet : SatisfiesCetaev g q (fun _ ↦ dq) t :=
      satisfiesCetaev_iff.mpr fun ν ↦ by
        rw [cetaevVar_apply]
        exact (mem_cetaevSubspace_iff_dotProduct g (q t) (deriv q t) t dq).mp hdq ν
    exact h (fun _ ↦ dq) hcet

/-- The **d'Alembert–Lagrange multiplier equations** at time `t` with multipliers `μ : Fin κ → ℝ`:
$\mathcal{D}_i L(q)(t) = \sum_{\nu} \mu_\nu\,\partial_{v_i} g_\nu(q(t), \dot{q}(t), t)$. -/
def SatisfiesDAlembertLagrangeMultipliers
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (μ : Fin κ → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin n,
    lagrangianDeriv i L q t = ∑ ν : Fin κ, μ ν * velPartial i (g ν) (q t) (deriv q t) t

theorem satisfiesDAlembertLagrangeMultipliers_def
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (μ : Fin κ → ℝ) (t : ℝ) :
    SatisfiesDAlembertLagrangeMultipliers L g q μ t ↔
      ∀ i : Fin n,
        lagrangianDeriv i L q t = ∑ ν : Fin κ, μ ν * velPartial i (g ν) (q t) (deriv q t) t :=
  Iff.rfl

@[grind =] theorem satisfiesDAlembertLagrangeMultipliers_iff
    {L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q : ℝ → Fin n → ℝ} {μ : Fin κ → ℝ} {t : ℝ} :
    SatisfiesDAlembertLagrangeMultipliers L g q μ t ↔
      ∀ i : Fin n,
        lagrangianDeriv i L q t = ∑ ν : Fin κ, μ ν * velPartial i (g ν) (q t) (deriv q t) t :=
  Iff.rfl

private lemma inner_toLp_eq_sum (x y : Fin n → ℝ) :
    inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = ∑ i : Fin n, x i * y i := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Lagrange multiplier theorem for the d'Alembert–Lagrange principle**: `q` satisfies the
d'Alembert–Lagrange principle at `t` if and only if there exist multipliers `μ : Fin κ → ℝ`
satisfying `SatisfiesDAlembertLagrangeMultipliers L g q μ t`. -/
theorem satisfiesDAlembertLagrange_iff_exists_multipliers
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) :
    SatisfiesDAlembertLagrange L g q t ↔
      ∃ μ : Fin κ → ℝ, SatisfiesDAlembertLagrangeMultipliers L g q μ t := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ
      (Set.range fun ν : Fin κ ↦ WithLp.toLp 2 (fun i ↦ velPartial i (g ν) (q t) (deriv q t) t))
  have hS : ∀ w : EuclideanSpace ℝ (Fin n),
      w ∈ Sᗮ ↔ WithLp.ofLp w ∈ cetaevSubspace g (q t) (deriv q t) t := fun w ↦ by
    rw [Submodule.mem_orthogonal, mem_cetaevSubspace_iff_dotProduct]
    constructor
    · intro hw ν
      have h1 := hw _ (Submodule.subset_span ⟨ν, rfl⟩)
      exact (inner_toLp_eq_sum (fun i ↦ velPartial i (g ν) (q t) (deriv q t) t)
        (WithLp.ofLp w)).symm.trans h1
    · intro hw u hu
      rw [Submodule.mem_span_range_iff_exists_fun] at hu; obtain ⟨c, rfl⟩ := hu
      rw [sum_inner]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [inner_smul_left, conj_trivial,
        inner_toLp_eq_sum (fun i ↦ velPartial i (g ν) (q t) (deriv q t) t) (WithLp.ofLp w)]
      have h1 : (∑ i : Fin n, velPartial i (g ν) (q t) (deriv q t) t * (WithLp.ofLp w) i) = 0 :=
        hw ν
      rw [h1, mul_zero]
  let d : Fin n → ℝ := fun i ↦ lagrangianDeriv i L q t
  have h1 : SatisfiesDAlembertLagrange L g q t ↔ WithLp.toLp 2 d ∈ (Sᗮ)ᗮ := by
    rw [satisfiesDAlembertLagrange_iff, Submodule.mem_orthogonal]
    constructor
    · intro h w hw
      have hsum := h (WithLp.ofLp w) ((hS w).mp hw)
      have hin : inner ℝ (WithLp.toLp 2 (WithLp.ofLp w)) (WithLp.toLp 2 d) =
          ∑ i : Fin n, d i * (WithLp.ofLp w) i := by
        rw [inner_toLp_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [WithLp.toLp_ofLp] at hin
      rw [hin]; exact hsum
    · intro h dq hdq
      have hmem : WithLp.toLp 2 dq ∈ Sᗮ := (hS (WithLp.toLp 2 dq)).mpr hdq
      have h0 := h (WithLp.toLp 2 dq) hmem
      have hin : inner ℝ (WithLp.toLp 2 dq) (WithLp.toLp 2 d) = ∑ i : Fin n, d i * dq i := by
        rw [inner_toLp_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hin] at h0; exact h0
  rw [h1, Submodule.orthogonal_orthogonal, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun μ ↦ ?_
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  rw [← e.injective.eq_iff, map_sum, funext_iff]
  simp only [e, WithLp.linearEquiv_apply, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    eq_comm, satisfiesDAlembertLagrangeMultipliers_iff, d]
  rfl

/-- Uniqueness of d'Alembert–Lagrange multipliers under `IsRegularConstraint`. -/
theorem dAlembertLagrangeMultipliers_unique_of_isRegularConstraint
    {L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hreg : IsRegularConstraint g (q t) (deriv q t) t)
    {μ₁ μ₂ : Fin κ → ℝ}
    (h₁ : SatisfiesDAlembertLagrangeMultipliers L g q μ₁ t)
    (h₂ : SatisfiesDAlembertLagrangeMultipliers L g q μ₂ t) :
    μ₁ = μ₂ :=
  multipliers_unique_of_isRegularConstraint hreg
    (satisfiesDAlembertLagrangeMultipliers_iff.mp h₁)
    (satisfiesDAlembertLagrangeMultipliers_iff.mp h₂)

/-- Existence and uniqueness of d'Alembert–Lagrange multipliers under `IsRegularConstraint`. -/
theorem existsUnique_dAlembertLagrangeMultipliers_of_isRegularConstraint
    {L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hreg : IsRegularConstraint g (q t) (deriv q t) t)
    (hdal : SatisfiesDAlembertLagrange L g q t) :
    ∃! μ : Fin κ → ℝ, SatisfiesDAlembertLagrangeMultipliers L g q μ t := by
  obtain ⟨μ, hμ⟩ := (satisfiesDAlembertLagrange_iff_exists_multipliers L g q t).mp hdal
  exact ⟨μ, hμ, fun μ' hμ' ↦ dAlembertLagrangeMultipliers_unique_of_isRegularConstraint hreg hμ' hμ⟩

end DAlembertLagrange

/-! ### Constrained Lagrangian, Hamilton–Suslov principle, and modified vakonomic equations -/

section ModifiedVakonomic

variable {κ n : ℕ}

/-- The augmented (constrained) Lagrangian
$\widetilde{L}(q, v, s) = L(q, v, s) + \sum_{\nu} \lambda_\nu(s)\,g_\nu(q, v, s)$. -/
noncomputable def constrainedLagrangian
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (lam : ℝ → Fin κ → ℝ) : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ :=
  fun q v s ↦ L q v s + ∑ ν : Fin κ, lam s ν * g ν q v s

theorem constrainedLagrangian_def
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (lam : ℝ → Fin κ → ℝ) :
    constrainedLagrangian L g lam =
      fun q v s ↦ L q v s + ∑ ν : Fin κ, lam s ν * g ν q v s := by
  rfl

@[simp, grind =] theorem constrainedLagrangian_apply
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (lam : ℝ → Fin κ → ℝ) (q v : Fin n → ℝ) (s : ℝ) :
    constrainedLagrangian L g lam q v s = L q v s + ∑ ν : Fin κ, lam s ν * g ν q v s := by
  rfl

/-- Configuration partial derivative of `PaperLib.Dynamics.constrainedLagrangian`. -/
theorem posPartial_constrainedLagrangian (i : Fin n)
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (lam : ℝ → Fin κ → ℝ) {q v : Fin n → ℝ} {t : ℝ}
    (hL : DifferentiableAt ℝ (fun q' ↦ L q' v t) q)
    (hg : ∀ ν : Fin κ, DifferentiableAt ℝ (fun q' ↦ g ν q' v t) q) :
    posPartial i (constrainedLagrangian L g lam) q v t =
      posPartial i L q v t + ∑ ν : Fin κ, lam t ν * posPartial i (g ν) q v t := by
  have hsum : DifferentiableAt ℝ (fun q' ↦ ∑ ν : Fin κ, lam t ν * g ν q' v t) q :=
    DifferentiableAt.fun_sum fun ν _ ↦ (hg ν).const_mul (lam t ν)
  rw [constrainedLagrangian_def, posPartial_add i hL hsum]
  refine congrArg (posPartial i L q v t + ·) ?_
  have hterm : ∀ ν : Fin κ, DifferentiableAt ℝ (fun q' ↦ lam t ν * g ν q' v t) q :=
    fun ν ↦ (hg ν).const_mul (lam t ν)
  have hfreeze :
      posPartial i (fun q' v' s ↦ ∑ ν : Fin κ, lam s ν * g ν q' v' s) q v t =
        posPartial i (fun q' v' s ↦ ∑ ν : Fin κ, lam t ν * g ν q' v' s) q v t := by
    simp only [posPartial_apply]
  rw [hfreeze, posPartial_finset_sum Finset.univ i fun ν _ ↦ hterm ν]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  exact posPartial_const_mul i (lam t ν) (g ν) q v t

/-- Velocity partial derivative of `PaperLib.Dynamics.constrainedLagrangian`. -/
theorem velPartial_constrainedLagrangian (i : Fin n)
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (lam : ℝ → Fin κ → ℝ) {q v : Fin n → ℝ} {t : ℝ}
    (hL : DifferentiableAt ℝ (fun v' ↦ L q v' t) v)
    (hg : ∀ ν : Fin κ, DifferentiableAt ℝ (fun v' ↦ g ν q v' t) v) :
    velPartial i (constrainedLagrangian L g lam) q v t =
      velPartial i L q v t + ∑ ν : Fin κ, lam t ν * velPartial i (g ν) q v t := by
  have hsum : DifferentiableAt ℝ (fun v' ↦ ∑ ν : Fin κ, lam t ν * g ν q v' t) v :=
    DifferentiableAt.fun_sum fun ν _ ↦ (hg ν).const_mul (lam t ν)
  rw [constrainedLagrangian_def, velPartial_add i hL hsum]
  refine congrArg (velPartial i L q v t + ·) ?_
  have hterm : ∀ ν : Fin κ, DifferentiableAt ℝ (fun v' ↦ lam t ν * g ν q v' t) v :=
    fun ν ↦ (hg ν).const_mul (lam t ν)
  have hfreeze :
      velPartial i (fun q' v' s ↦ ∑ ν : Fin κ, lam s ν * g ν q' v' s) q v t =
        velPartial i (fun q' v' s ↦ ∑ ν : Fin κ, lam t ν * g ν q' v' s) q v t := by
    simp only [velPartial_apply]
  rw [hfreeze, velPartial_finset_sum Finset.univ i fun ν _ ↦ hterm ν]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  exact velPartial_const_mul i (lam t ν) (g ν) q v t

private lemma differentiableAt_pos_slice
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) : DifferentiableAt ℝ (fun q' ↦ F q' v t) q := by
  rw [show (fun q' ↦ F q' v t) =
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘ (fun q' ↦ (q', v, t)) from rfl]
  exact DifferentiableAt.comp (f := fun q' : Fin n → ℝ ↦ (q', v, t)) q hF
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q (v, t)).differentiableAt

private lemma differentiableAt_vel_slice
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) : DifferentiableAt ℝ (fun v' ↦ F q v' t) v := by
  rw [show (fun v' ↦ F q v' t) =
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘ (fun v' ↦ (q, v', t)) from rfl]
  exact DifferentiableAt.comp (f := fun v' : Fin n → ℝ ↦ (q, v', t)) v hF
    ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) v).prodMk (hasFDerivAt_const (𝕜 := ℝ) t v))).differentiableAt

private lemma eventually_differentiableAt_vel_along
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun v' ↦ F (q s) v' s) (deriv q s) := by
  have hev : ∀ᶠ p in 𝓝 (q t, deriv q t, t),
      DifferentiableAt ℝ (fun p' : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p'.1 p'.2.1 p'.2.2) p :=
    (hF.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  exact ((hq.continuousAt.prodMk (hdq.continuousAt.prodMk continuousAt_id)).tendsto.eventually
    hev).mono fun _ hp ↦ differentiableAt_vel_slice hp

/-- Lagrangian derivative of `PaperLib.Dynamics.constrainedLagrangian` along `q` at `t`. -/
theorem lagrangianDeriv_constrainedLagrangian (i : Fin n)
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (lam : ℝ → Fin κ → ℝ) {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hlam : ∀ ν : Fin κ, DifferentiableAt ℝ (fun s ↦ lam s ν) t)
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    lagrangianDeriv i (constrainedLagrangian L g lam) q t =
      lagrangianDeriv i L q t +
        ∑ ν : Fin κ, (lam t ν * lagrangianDeriv i (g ν) q t +
          deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t) := by
  have hLv_ev := eventually_differentiableAt_vel_along hL hq hdq
  have hgv_ev : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun v' ↦ g ν (q s) v' s) (deriv q s) :=
    Filter.eventually_all.mpr fun ν ↦ eventually_differentiableAt_vel_along (hg ν) hq hdq
  have hev : (fun s ↦ velPartial i (constrainedLagrangian L g lam) (q s) (deriv q s) s) =ᶠ[𝓝 t]
      fun s ↦ velPartial i L (q s) (deriv q s) s +
        ∑ ν : Fin κ, lam s ν * velPartial i (g ν) (q s) (deriv q s) s :=
    (hLv_ev.and hgv_ev).mono fun s ⟨hLs, hgs⟩ ↦
      velPartial_constrainedLagrangian i L g lam hLs hgs
  have hdL : DifferentiableAt ℝ (fun s ↦ velPartial i L (q s) (deriv q s) s) t :=
    differentiableAt_velPartial_along i hL hq hdq
  have hdg : ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun s ↦ lam s ν * velPartial i (g ν) (q s) (deriv q s) s) t :=
    fun ν ↦ (hlam ν).mul (differentiableAt_velPartial_along i (hg ν) hq hdq)
  have hdsum : DifferentiableAt ℝ
      (fun s ↦ ∑ ν : Fin κ, lam s ν * velPartial i (g ν) (q s) (deriv q s) s) t :=
    DifferentiableAt.fun_sum fun ν _ ↦ hdg ν
  have hderiv_sum :
      deriv (fun s ↦ ∑ ν : Fin κ, lam s ν * velPartial i (g ν) (q s) (deriv q s) s) t =
        ∑ ν : Fin κ, deriv (fun s ↦ lam s ν * velPartial i (g ν) (q s) (deriv q s) s) t := by
    have h := (HasDerivAt.sum (u := Finset.univ) fun ν _ ↦ (hdg ν).hasDerivAt).deriv
    rwa [Finset.sum_fn] at h
  have hLq_pos : DifferentiableAt ℝ (fun q' ↦ L q' (deriv q t) t) (q t) :=
    differentiableAt_pos_slice (hL.differentiableAt (by norm_num))
  have hgq_pos : ∀ ν : Fin κ, DifferentiableAt ℝ (fun q' ↦ g ν q' (deriv q t) t) (q t) :=
    fun ν ↦ differentiableAt_pos_slice ((hg ν).differentiableAt (by norm_num))
  rw [lagrangianDeriv_apply, hev.deriv_eq, deriv_fun_add hdL hdsum, hderiv_sum,
    posPartial_constrainedLagrangian i L g lam hLq_pos hgq_pos]
  have hprod : ∀ ν : Fin κ,
      deriv (fun s ↦ lam s ν * velPartial i (g ν) (q s) (deriv q s) s) t =
        deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t +
          lam t ν * deriv (fun s ↦ velPartial i (g ν) (q s) (deriv q s) s) t := fun ν ↦
    deriv_fun_mul (hlam ν) (differentiableAt_velPartial_along i (hg ν) hq hdq)
  simp_rw [hprod, lagrangianDeriv_apply, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

/-- The **modified vakonomic equations** at time `t` with transpositional matrix `W` and
multipliers `lam`: $\mathcal{D}_i \widetilde{L}(q)(t) -
\sum_j W_{ji}\,\partial_{v_j} \widetilde{L}(q(t), \dot{q}(t), t) = 0$. -/
def SatisfiesModifiedVakonomic
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin n,
    lagrangianDeriv i (constrainedLagrangian L g lam) q t -
      ∑ j : Fin n, W j i * velPartial j (constrainedLagrangian L g lam) (q t) (deriv q t) t = 0

theorem satisfiesModifiedVakonomic_def
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) (t : ℝ) :
    SatisfiesModifiedVakonomic L g W q lam t ↔
      ∀ i : Fin n,
        lagrangianDeriv i (constrainedLagrangian L g lam) q t -
          ∑ j : Fin n,
            W j i * velPartial j (constrainedLagrangian L g lam) (q t) (deriv q t) t = 0 :=
  Iff.rfl

@[grind =] theorem satisfiesModifiedVakonomic_iff
    {L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → Fin n → ℝ} {lam : ℝ → Fin κ → ℝ} {t : ℝ} :
    SatisfiesModifiedVakonomic L g W q lam t ↔
      ∀ i : Fin n,
        lagrangianDeriv i (constrainedLagrangian L g lam) q t -
          ∑ j : Fin n,
            W j i * velPartial j (constrainedLagrangian L g lam) (q t) (deriv q t) t = 0 :=
  Iff.rfl

/-- The **standard vakonomic (Hamilton–Suslov) equations** at time `t` with multipliers `lam`. -/
def SatisfiesStandardVakonomic
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin n,
    lagrangianDeriv i L q t =
      ∑ ν : Fin κ,
        (lam t ν *
          (posPartial i (g ν) (q t) (deriv q t) t -
            deriv (fun s ↦ velPartial i (g ν) (q s) (deriv q s) s) t) -
        deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t)

theorem satisfiesStandardVakonomic_def
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) (t : ℝ) :
    SatisfiesStandardVakonomic L g q lam t ↔
      ∀ i : Fin n,
        lagrangianDeriv i L q t =
          ∑ ν : Fin κ,
            (lam t ν *
              (posPartial i (g ν) (q t) (deriv q t) t -
                deriv (fun s ↦ velPartial i (g ν) (q s) (deriv q s) s) t) -
            deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t) :=
  Iff.rfl

@[grind =] theorem satisfiesStandardVakonomic_iff
    {L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q : ℝ → Fin n → ℝ} {lam : ℝ → Fin κ → ℝ} {t : ℝ} :
    SatisfiesStandardVakonomic L g q lam t ↔
      ∀ i : Fin n,
        lagrangianDeriv i L q t =
          ∑ ν : Fin κ,
            (lam t ν *
              (posPartial i (g ν) (q t) (deriv q t) t -
                deriv (fun s ↦ velPartial i (g ν) (q s) (deriv q s) s) t) -
            deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t) :=
  Iff.rfl

/-- For `W = 0`, the modified vakonomic equations reduce to the standard vakonomic
(Hamilton–Suslov) equations. -/
theorem satisfiesModifiedVakonomic_zero_iff_satisfiesStandardVakonomic
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) (t : ℝ)
    (hL : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hlam : ∀ ν : Fin κ, DifferentiableAt ℝ (fun s ↦ lam s ν) t)
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    SatisfiesModifiedVakonomic L g 0 q lam t ↔ SatisfiesStandardVakonomic L g q lam t := by
  rw [satisfiesModifiedVakonomic_iff, satisfiesStandardVakonomic_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero,
    lagrangianDeriv_constrainedLagrangian i L g lam hL hg hlam hq hdq, lagrangianDeriv_apply]
  constructor
  · intro h
    have h' := eq_neg_of_add_eq_zero_left h
    rw [h', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    ring
  · intro h
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    ring

end ModifiedVakonomic

/-! ### Integral variational derivations -/

section IntegralVariational

variable {κ n : ℕ}

/-- The **Hamilton–Suslov integrand**
$\delta L(q, \delta q, \delta\dot{q}) -
\sum_i \partial_{v_i} L\,\bigl(\delta\dot{q}_i - \frac{d}{dt}\delta q_i\bigr)$. -/
noncomputable def hamiltonSuslovIntegrand
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq ddq : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  totalVar L q dq ddq t -
    ∑ i : Fin n, velPartial i L (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t)

theorem hamiltonSuslovIntegrand_def
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq ddq : ℝ → Fin n → ℝ) (t : ℝ) :
    hamiltonSuslovIntegrand L q dq ddq t =
      totalVar L q dq ddq t -
        ∑ i : Fin n, velPartial i L (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t) := by
  rfl

@[simp, grind =] theorem hamiltonSuslovIntegrand_apply
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq ddq : ℝ → Fin n → ℝ) (t : ℝ) :
    hamiltonSuslovIntegrand L q dq ddq t =
      totalVar L q dq ddq t -
        ∑ i : Fin n, velPartial i L (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t) := by
  rfl

/-- Pointwise transpositional identity for `PaperLib.Dynamics.hamiltonSuslovIntegrand`. -/
theorem hamiltonSuslovIntegrand_eq
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq ddq : ℝ → Fin n → ℝ) (t : ℝ)
    (hL : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) :
    hamiltonSuslovIntegrand L q dq ddq t =
      deriv (fun s ↦ cetaevVar L q dq s) t - ∑ i : Fin n, lagrangianDeriv i L q t * dq t i := by
  rw [hamiltonSuslovIntegrand_apply]
  linarith [transpositionalRule (ddq := ddq) hL hq hdq_q hdq]

private lemma velPartial_eq_fderiv {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (i : Fin n)
    (hF : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) :
    velPartial i F q v t =
      fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q, v, t) (0, Pi.single i 1, 0) := by
  have hs := (hasFDerivAt_const (𝕜 := ℝ) q v).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) v).prodMk (hasFDerivAt_const (𝕜 := ℝ) t v))
  rw [velPartial_apply, partialDeriv_apply,
    show (fun v' ↦ F q v' t) =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘ (fun v' ↦ (q, v', t))
      from rfl,
    (HasFDerivAt.comp (f := fun v' : Fin n → ℝ ↦ (q, v', t)) v hF.hasFDerivAt hs).fderiv]
  rfl

private lemma posPartial_eq_fderiv {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (i : Fin n)
    (hF : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) :
    posPartial i F q v t =
      fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q, v, t) (Pi.single i 1, 0, 0) := by
  rw [posPartial_apply, partialDeriv_apply,
    show (fun q' ↦ F q' v t) =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘ (fun q' ↦ (q', v, t))
      from rfl,
    (HasFDerivAt.comp (f := fun q' : Fin n → ℝ ↦ (q', v, t)) q hF.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q (v, t))).fderiv]
  rfl

private lemma contDiff_deriv_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2

private lemma continuous_deriv_of_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) : Continuous (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 0)).mp hf).2.2.continuous

private lemma continuous_sum_univ {ι α : Type*} [Fintype ι] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] {f : ι → ℝ → α} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i : ι, f i t) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun t ↦ ∑ i ∈ s, f i t) := fun s ↦
    Finset.induction_on s (by simp [continuous_const]) fun a s ha ih ↦ by
      simp only [Finset.sum_insert ha]; exact (hf a).add ih
  exact h Finset.univ

private lemma continuousOn_sum_univ {ι α : Type*} [Fintype ι] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] {s : Set ℝ} {f : ι → ℝ → α}
    (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun t ↦ ∑ i : ι, f i t) s := by
  classical
  have h : ∀ u : Finset ι, ContinuousOn (fun t ↦ ∑ i ∈ u, f i t) s := fun u ↦
    Finset.induction_on u (by simp [continuousOn_const]) fun a u ha ih ↦ by
      simp only [Finset.sum_insert ha]; exact (hf a).add ih
  exact h Finset.univ

private lemma contDiff_fderiv_along
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ}
    (hF : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q) (e : (Fin n → ℝ) × (Fin n → ℝ) × ℝ) :
    ContDiff ℝ 1 (fun s ↦
      fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q s, deriv q s, s) e) := by
  have hγ : ContDiff ℝ 1 (fun s ↦ (q s, deriv q s, s)) :=
    (hq.of_le (by norm_num)).prodMk ((contDiff_deriv_of_two hq).prodMk contDiff_id)
  exact ((hF.fderiv_right (m := 1) (by norm_num)).comp hγ).clm_apply contDiff_const

private lemma contDiff_velPartial_along (i : Fin n)
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ}
    (hF : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q) :
    ContDiff ℝ 1 (fun s ↦ velPartial i F (q s) (deriv q s) s) := by
  have heq : (fun s ↦ velPartial i F (q s) (deriv q s) s) =
      fun s ↦ fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q s, deriv q s, s) (0, Pi.single i 1, 0) :=
    funext fun s ↦ velPartial_eq_fderiv i (hF.differentiable (by norm_num) _)
  rw [heq]
  exact contDiff_fderiv_along hF hq (0, Pi.single i 1, 0)

private lemma contDiff_posPartial_along (i : Fin n)
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ}
    (hF : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q) :
    ContDiff ℝ 1 (fun s ↦ posPartial i F (q s) (deriv q s) s) := by
  have heq : (fun s ↦ posPartial i F (q s) (deriv q s) s) =
      fun s ↦ fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q s, deriv q s, s) (Pi.single i 1, 0, 0) :=
    funext fun s ↦ posPartial_eq_fderiv i (hF.differentiable (by norm_num) _)
  rw [heq]
  exact contDiff_fderiv_along hF hq (Pi.single i 1, 0, 0)

private lemma continuous_lagrangianDeriv (i : Fin n)
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ}
    (hF : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q) :
    Continuous (fun t ↦ lagrangianDeriv i F q t) := by
  have heq : (fun t ↦ lagrangianDeriv i F q t) =
      fun t ↦ deriv (fun s ↦ velPartial i F (q s) (deriv q s) s) t -
        posPartial i F (q t) (deriv q t) t :=
    funext fun t ↦ lagrangianDeriv_apply i F q t
  rw [heq]
  exact (continuous_deriv_of_one (contDiff_velPartial_along i hF hq)).sub
    (contDiff_posPartial_along i hF hq).continuous

private lemma contDiffOn_coord {f : ℝ → Fin n → ℝ} {s : Set ℝ}
    (hf : ContDiffOn ℝ 1 f s) (i : Fin n) : ContDiffOn ℝ 1 (fun t ↦ f t i) s :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).contDiff.comp_contDiffOn hf

private lemma ae_uIoc_of_forall_Ioo {α : Type*} {a b : ℝ} (hab : a ≤ b)
    {p : ℝ → α} {q : ℝ → α} (h : ∀ t ∈ Ioo a b, p t = q t) :
    ∀ᵐ t ∂volume, t ∈ Ι a b → p t = q t := by
  filter_upwards [(Ioo_ae_eq_Ioc : (Ioo a b : Set ℝ) =ᵐ[volume] Ioc a b).mem_iff]
    with t ht htIoc
  rw [uIoc_of_le hab] at htIoc
  exact h t (ht.2 htIoc)

private lemma integral_deriv_sub_sum_eq {a b : ℝ} (hab : a ≤ b)
    {Φ integrand rhs : ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ (Icc a b)) (hΦa : Φ a = 0) (hΦb : Φ b = 0)
    (hae : ∀ t ∈ Ioo a b, integrand t = deriv Φ t - rhs t)
    (hint_rhs : IntervalIntegrable rhs volume a b) :
    (∫ t in a..b, integrand t) = - ∫ t in a..b, rhs t := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  have hu := uniqueDiffOn_Icc hab'
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt Φ (deriv Φ t) t := fun t ht ↦
    ((hΦ.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hae_deriv : deriv Φ =ᵐ[volume.restrict (Ι a b)] derivWithin Φ (Icc a b) :=
    (ae_restrict_iff' measurableSet_uIoc).mpr (ae_uIoc_of_forall_Ioo hab fun t ht ↦
      (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm)
  have hint_deriv : IntervalIntegrable (deriv Φ) volume a b :=
    ((hΦ.continuousOn_derivWithin hu le_rfl).intervalIntegrable_of_Icc hab).congr_ae
      hae_deriv.symm
  have hint_eq : (∫ t in a..b, deriv Φ t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hΦ.continuousOn hderiv hint_deriv,
      hΦa, hΦb, sub_zero]
  rw [intervalIntegral.integral_congr_ae (ae_uIoc_of_forall_Ioo hab hae),
    intervalIntegral.integral_sub hint_deriv hint_rhs, hint_eq, zero_sub]

/-- Integration by parts for `PaperLib.Dynamics.hamiltonSuslovIntegrand`: on `[a, b]` (`a ≤ b`),
for `C^2` `L` and `q`, and any `C^1` variation `dq` on `Icc a b` vanishing at `a` and `b` (with
arbitrary `ddq`), the integral of `hamiltonSuslovIntegrand L q dq ddq` equals
`- ∫ t in a..b, ∑ i : Fin n, lagrangianDeriv i L q t * dq t i`. -/
theorem integral_hamiltonSuslovIntegrand_eq
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq ddq : ℝ → Fin n → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hL : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q)
    (hdq : ContDiffOn ℝ 1 dq (Icc a b)) (hdqa : dq a = 0) (hdqb : dq b = 0) :
    (∫ t in a..b, hamiltonSuslovIntegrand L q dq ddq t) =
      - ∫ t in a..b, ∑ i : Fin n, lagrangianDeriv i L q t * dq t i := by
  let Φ : ℝ → ℝ := fun s ↦ cetaevVar L q dq s
  have hΦ : ContDiffOn ℝ 1 Φ (Icc a b) := by
    rw [show Φ = fun s ↦ ∑ i : Fin n, velPartial i L (q s) (deriv q s) s * dq s i from
      funext fun s ↦ cetaevVar_apply L q dq s]
    exact ContDiffOn.sum fun i _ ↦
      (contDiff_velPartial_along i hL hq).contDiffOn.mul (contDiffOn_coord hdq i)
  have hΦa : Φ a = 0 := by simp [Φ, cetaevVar_apply, hdqa]
  have hΦb : Φ b = 0 := by simp [Φ, cetaevVar_apply, hdqb]
  have hint_rhs : IntervalIntegrable
      (fun t ↦ ∑ i : Fin n, lagrangianDeriv i L q t * dq t i) volume a b := by
    have hcont : ContinuousOn (fun t ↦ ∑ i : Fin n, lagrangianDeriv i L q t * dq t i) (Icc a b) :=
      continuousOn_sum_univ fun i ↦
        (continuous_lagrangianDeriv i hL hq).continuousOn.mul (contDiffOn_coord hdq i).continuousOn
    exact hcont.intervalIntegrable_of_Icc hab
  refine integral_deriv_sub_sum_eq hab hΦ hΦa hΦb (fun t ht ↦ ?_) hint_rhs
  have hdqt : DifferentiableAt ℝ dq t :=
    (hdq.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  exact hamiltonSuslovIntegrand_eq L q dq ddq t hL.contDiffAt
    (hq.differentiable (by norm_num) t)
    ((contDiff_deriv_of_two hq).differentiable one_ne_zero t) hdqt

private lemma eq_zero_of_integral_sum_mul_eq_zero {a b : ℝ} (hab : a < b)
    {r : ℝ → Fin n → ℝ} (hr : ∀ i : Fin n, Continuous (fun t ↦ r t i))
    (hint : ∀ dq : ℝ → Fin n → ℝ, ContDiffOn ℝ 1 dq (Icc a b) → dq a = 0 → dq b = 0 →
      (∫ t in a..b, ∑ i : Fin n, r t i * dq t i) = 0) :
    ∀ t ∈ Icc a b, ∀ i : Fin n, r t i = 0 := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv
  let f : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ e.symm (r t)
  have hf : ContinuousOn f (Icc a b) :=
    (e.symm.continuous.comp (continuous_pi hr)).continuousOn
  have hfl : ∀ t ∈ Icc a b, f t = 0 := by
    refine (TauCeti.fundamental_lemma_calculus_of_variations_iff hab hf).mp
      fun η hη hηa hηb ↦ ?_
    let dq : ℝ → Fin n → ℝ := fun t ↦ e (η t)
    have hdq : ContDiffOn ℝ 1 dq (Icc a b) := e.contDiff.comp_contDiffOn hη
    rw [← hint dq hdq (by simp [dq, hηa]) (by simp [dq, hηb])]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change inner ℝ (WithLp.toLp 2 (r t)) (WithLp.toLp 2 (WithLp.ofLp (η t))) = _
    rw [WithLp.toLp_ofLp]
    exact inner_toLp_eq_sum (r t) (dq t)
  intro t ht i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ e v i) (hfl t ht)

/-- Fundamental lemma of the calculus of variations for
`PaperLib.Dynamics.hamiltonSuslovIntegrand`: if `a < b` and
`∫ t in a..b, hamiltonSuslovIntegrand L q dq ddq t = 0` for all `C^1` variations `dq` on `Icc a b`
vanishing at `a` and `b` and all `ddq`, then `lagrangianDeriv i L q t = 0` for all `t ∈ Icc a b`
and `i : Fin n`. -/
theorem lagrangianDeriv_eq_zero_of_integral_hamiltonSuslovIntegrand_eq_zero
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) {a b : ℝ} (hab : a < b)
    (hL : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q)
    (hint : ∀ dq : ℝ → Fin n → ℝ, ContDiffOn ℝ 1 dq (Icc a b) → dq a = 0 → dq b = 0 →
      ∀ ddq : ℝ → Fin n → ℝ, (∫ t in a..b, hamiltonSuslovIntegrand L q dq ddq t) = 0) :
    ∀ t ∈ Icc a b, ∀ i : Fin n, lagrangianDeriv i L q t = 0 := by
  refine eq_zero_of_integral_sum_mul_eq_zero hab
    (fun i ↦ continuous_lagrangianDeriv i hL hq) fun dq hdq hdqa hdqb ↦ ?_
  have hint0 := hint dq hdq hdqa hdqb 0
  rwa [integral_hamiltonSuslovIntegrand_eq L q dq 0 hab.le hL hq hdq hdqa hdqb,
    neg_eq_zero] at hint0

/-- Pointwise transpositional identity for `totalVar (constrainedLagrangian L g lam)` under
condition `(C)` (`SatisfiesTranspositionalMatrix W dq ddq t`). -/
theorem totalVar_constrainedLagrangian_eq
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (q dq ddq : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) (t : ℝ)
    (hL : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hlam : ∀ ν : Fin κ, DifferentiableAt ℝ (fun s ↦ lam s ν) t)
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t)
    (hW : SatisfiesTranspositionalMatrix W dq ddq t) :
    totalVar (constrainedLagrangian L g lam) q dq ddq t =
      deriv (fun s ↦ cetaevVar (constrainedLagrangian L g lam) q dq s) t -
        ∑ i : Fin n,
          (lagrangianDeriv i (constrainedLagrangian L g lam) q t -
            ∑ j : Fin n,
              W j i * velPartial j (constrainedLagrangian L g lam) (q t) (deriv q t) t) *
          dq t i := by
  let Lc := constrainedLagrangian L g lam
  have hLv_ev := eventually_differentiableAt_vel_along hL hq hdq_q
  have hgv_ev : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun v' ↦ g ν (q s) v' s) (deriv q s) :=
    Filter.eventually_all.mpr fun ν ↦ eventually_differentiableAt_vel_along (hg ν) hq hdq_q
  have hv_all : ∀ i : Fin n,
      DifferentiableAt ℝ (fun s ↦ velPartial i Lc (q s) (deriv q s) s) t := by
    intro i
    have hev : (fun s ↦ velPartial i Lc (q s) (deriv q s) s) =ᶠ[𝓝 t]
        fun s ↦ velPartial i L (q s) (deriv q s) s +
          ∑ ν : Fin κ, lam s ν * velPartial i (g ν) (q s) (deriv q s) s :=
      (hLv_ev.and hgv_ev).mono fun s ⟨hLs, hgs⟩ ↦
        velPartial_constrainedLagrangian i L g lam hLs hgs
    have hdsum : DifferentiableAt ℝ
        (fun s ↦ ∑ ν : Fin κ, lam s ν * velPartial i (g ν) (q s) (deriv q s) s) t :=
      DifferentiableAt.fun_sum fun ν _ ↦
        (hlam ν).mul (differentiableAt_velPartial_along i (hg ν) hq hdq_q)
    exact ((differentiableAt_velPartial_along i hL hq hdq_q).add hdsum).congr_of_eventuallyEq hev
  have htr := transpositionalRule_of_differentiableAt (F := Lc) (ddq := ddq) hv_all
    (differentiableAt_pi.mp hdq)
  have hW_sum :
      (∑ i : Fin n, velPartial i Lc (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t)) =
        ∑ i : Fin n,
          (∑ j : Fin n, W j i * velPartial j Lc (q t) (deriv q t) t) * dq t i := by
    calc (∑ i : Fin n,
          velPartial i Lc (q t) (deriv q t) t * (ddq t i - deriv (fun s ↦ dq s i) t))
        = ∑ i : Fin n, velPartial i Lc (q t) (deriv q t) t * (∑ j : Fin n, W i j * dq t j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(satisfiesTranspositionalMatrix_iff.mp hW) i]
      _ = ∑ i : Fin n, ∑ j : Fin n, (W i j * velPartial i Lc (q t) (deriv q t) t) * dq t j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ j : Fin n, ∑ i : Fin n, (W i j * velPartial i Lc (q t) (deriv q t) t) * dq t j :=
          Finset.sum_comm
      _ = ∑ i : Fin n, (∑ j : Fin n, W j i * velPartial j Lc (q t) (deriv q t) t) * dq t i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
  have hsub_sum :
      (∑ i : Fin n,
          (lagrangianDeriv i Lc q t -
            ∑ j : Fin n, W j i * velPartial j Lc (q t) (deriv q t) t) * dq t i) =
        (∑ i : Fin n, lagrangianDeriv i Lc q t * dq t i) -
          ∑ i : Fin n, (∑ j : Fin n, W j i * velPartial j Lc (q t) (deriv q t) t) * dq t i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

private lemma continuous_velPartial_constrainedLagrangian (j : Fin n)
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ)
    (hL : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2))
    (hg : ∀ ν : Fin κ, ContDiff ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q) (hlam : Continuous lam) :
    Continuous (fun t ↦ velPartial j (constrainedLagrangian L g lam) (q t) (deriv q t) t) := by
  have heq :
      (fun t ↦ velPartial j (constrainedLagrangian L g lam) (q t) (deriv q t) t) =
        fun t ↦ velPartial j L (q t) (deriv q t) t +
          ∑ ν : Fin κ, lam t ν * velPartial j (g ν) (q t) (deriv q t) t := by
    ext t
    exact velPartial_constrainedLagrangian j L g lam
      (differentiableAt_vel_slice (hL.differentiable (by norm_num) _))
      fun ν ↦ differentiableAt_vel_slice ((hg ν).differentiable (by norm_num) _)
  rw [heq]
  exact (contDiff_velPartial_along j hL hq).continuous.add
    (continuous_sum_univ fun ν ↦
      ((continuous_apply ν).comp hlam).mul (contDiff_velPartial_along j (hg ν) hq).continuous)

private lemma continuous_modifiedVakonomicResidual (i : Fin n)
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ)
    (hL : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2))
    (hg : ∀ ν : Fin κ, ContDiff ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam) :
    Continuous (fun t ↦
      lagrangianDeriv i (constrainedLagrangian L g lam) q t -
        ∑ j : Fin n,
          W j i * velPartial j (constrainedLagrangian L g lam) (q t) (deriv q t) t) := by
  have hlag : Continuous (fun t ↦ lagrangianDeriv i (constrainedLagrangian L g lam) q t) := by
    have heq : (fun t ↦ lagrangianDeriv i (constrainedLagrangian L g lam) q t) =
        fun t ↦ lagrangianDeriv i L q t +
          ∑ ν : Fin κ, (lam t ν * lagrangianDeriv i (g ν) q t +
            deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t) := by
      ext t
      exact lagrangianDeriv_constrainedLagrangian i L g lam hL.contDiffAt
        (fun ν ↦ (hg ν).contDiffAt)
        (fun ν ↦ ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin κ) (φ := fun _ ↦ ℝ) ν).contDiff.comp
          hlam).differentiable one_ne_zero t)
        (hq.differentiable (by norm_num) t)
        ((contDiff_deriv_of_two hq).differentiable one_ne_zero t)
    rw [heq]
    refine (continuous_lagrangianDeriv i hL hq).add (continuous_sum_univ fun ν ↦ ?_)
    have hlamν : ContDiff ℝ 1 (fun s ↦ lam s ν) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin κ) (φ := fun _ ↦ ℝ) ν).contDiff.comp hlam
    exact (hlamν.continuous.mul (continuous_lagrangianDeriv i (hg ν) hq)).add
      ((continuous_deriv_of_one hlamν).mul (contDiff_velPartial_along i (hg ν) hq).continuous)
  refine hlag.sub (continuous_sum_univ fun j ↦ continuous_const.mul ?_)
  exact continuous_velPartial_constrainedLagrangian j L g q lam hL hg hq hlam.continuous

/-- Integration by parts for `totalVar (constrainedLagrangian L g lam)` on `[a, b]` (`a ≤ b`)
under condition `(C)` (`SatisfiesTranspositionalMatrix W dq ddq t`) for variations `dq` vanishing
at `a` and `b`. -/
theorem integral_totalVar_constrainedLagrangian_eq
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (q dq ddq : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hL : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2))
    (hg : ∀ ν : Fin κ, ContDiff ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q)
    (hlam : ContDiffOn ℝ 1 lam (Icc a b))
    (hdq : ContDiffOn ℝ 1 dq (Icc a b)) (hdqa : dq a = 0) (hdqb : dq b = 0)
    (hW : ∀ t ∈ Icc a b, SatisfiesTranspositionalMatrix W dq ddq t) :
    (∫ t in a..b, totalVar (constrainedLagrangian L g lam) q dq ddq t) =
      - ∫ t in a..b, ∑ i : Fin n,
        (lagrangianDeriv i (constrainedLagrangian L g lam) q t -
          ∑ j : Fin n,
            W j i * velPartial j (constrainedLagrangian L g lam) (q t) (deriv q t) t) *
        dq t i := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  let Lc := constrainedLagrangian L g lam
  let Φ : ℝ → ℝ := fun s ↦ cetaevVar Lc q dq s
  have hΦ : ContDiffOn ℝ 1 Φ (Icc a b) := by
    have heq : Φ = fun s ↦ ∑ i : Fin n,
        (velPartial i L (q s) (deriv q s) s +
          ∑ ν : Fin κ, lam s ν * velPartial i (g ν) (q s) (deriv q s) s) * dq s i := by
      ext s
      dsimp only [Φ]
      rw [cetaevVar_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [velPartial_constrainedLagrangian i L g lam
        (differentiableAt_vel_slice (hL.differentiable (by norm_num) _))
        fun ν ↦ differentiableAt_vel_slice ((hg ν).differentiable (by norm_num) _)]
    rw [heq]
    refine ContDiffOn.sum fun i _ ↦ ((contDiff_velPartial_along i hL hq).contDiffOn.add
      (ContDiffOn.sum fun ν _ ↦
        (contDiffOn_coord hlam ν).mul (contDiff_velPartial_along i (hg ν) hq).contDiffOn)).mul
      (contDiffOn_coord hdq i)
  have hΦa : Φ a = 0 := by simp [Φ, cetaevVar_apply, hdqa]
  have hΦb : Φ b = 0 := by simp [Φ, cetaevVar_apply, hdqb]
  have hu := uniqueDiffOn_Icc hab'
  let velLc : Fin n → ℝ → ℝ := fun j t ↦
    velPartial j L (q t) (deriv q t) t +
      ∑ ν : Fin κ, lam t ν * velPartial j (g ν) (q t) (deriv q t) t
  have hvelLc_cont : ∀ j : Fin n, ContinuousOn (velLc j) (Icc a b) := fun j ↦
    (contDiff_velPartial_along j hL hq).continuous.continuousOn.add
      (continuousOn_sum_univ fun ν ↦
        (contDiffOn_coord hlam ν).continuousOn.mul
          (contDiff_velPartial_along j (hg ν) hq).continuous.continuousOn)
  let lagLcW : Fin n → ℝ → ℝ := fun i t ↦
    lagrangianDeriv i L q t +
      ∑ ν : Fin κ, (lam t ν * lagrangianDeriv i (g ν) q t +
        derivWithin (fun s ↦ lam s ν) (Icc a b) t * velPartial i (g ν) (q t) (deriv q t) t)
  have hlagLcW_cont : ∀ i : Fin n, ContinuousOn (lagLcW i) (Icc a b) := fun i ↦
    (continuous_lagrangianDeriv i hL hq).continuousOn.add
      (continuousOn_sum_univ fun ν ↦
        ((contDiffOn_coord hlam ν).continuousOn.mul
          (continuous_lagrangianDeriv i (hg ν) hq).continuousOn).add
          (((contDiffOn_coord hlam ν).continuousOn_derivWithin hu le_rfl).mul
            (contDiff_velPartial_along i (hg ν) hq).continuous.continuousOn))
  let rhsW : ℝ → ℝ := fun t ↦
    ∑ i : Fin n, (lagLcW i t - ∑ j : Fin n, W j i * velLc j t) * dq t i
  have hrhsW_int : IntervalIntegrable rhsW volume a b :=
    (continuousOn_sum_univ fun i ↦
      ((hlagLcW_cont i).sub (continuousOn_sum_univ fun j ↦
        continuousOn_const.mul (hvelLc_cont j))).mul
        (contDiffOn_coord hdq i).continuousOn).intervalIntegrable_of_Icc hab
  have hint_rhs : IntervalIntegrable (fun t ↦ ∑ i : Fin n,
      (lagrangianDeriv i Lc q t -
        ∑ j : Fin n, W j i * velPartial j Lc (q t) (deriv q t) t) * dq t i) volume a b := by
    refine hrhsW_int.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_uIoc_of_forall_Ioo hab fun t htIoo ↦ ?_))
    have hlamt : ∀ ν : Fin κ, DifferentiableAt ℝ (fun s ↦ lam s ν) t := fun ν ↦
      ((contDiffOn_coord hlam ν).differentiableOn one_ne_zero t
        (Ioo_subset_Icc_self htIoo)).differentiableAt (Icc_mem_nhds htIoo.1 htIoo.2)
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· * dq t i) (congrArg₂ (· - ·) ?_ ?_)
    · rw [lagrangianDeriv_constrainedLagrangian i L g lam hL.contDiffAt
        (fun ν ↦ (hg ν).contDiffAt) hlamt (hq.differentiable (by norm_num) t)
        ((contDiff_deriv_of_two hq).differentiable one_ne_zero t)]
      refine congrArg (lagrangianDeriv i L q t + ·) (Finset.sum_congr rfl fun ν _ ↦ ?_)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds htIoo.1 htIoo.2)]
    · refine Finset.sum_congr rfl fun j _ ↦ congrArg (W j i * ·) ?_
      exact (velPartial_constrainedLagrangian j L g lam
        (differentiableAt_vel_slice (hL.differentiable (by norm_num) _))
        fun ν ↦ differentiableAt_vel_slice ((hg ν).differentiable (by norm_num) _)).symm
  refine integral_deriv_sub_sum_eq hab hΦ hΦa hΦb (fun t ht ↦ ?_) hint_rhs
  have hlamt : ∀ ν : Fin κ, DifferentiableAt ℝ (fun s ↦ lam s ν) t := fun ν ↦
    ((contDiffOn_coord hlam ν).differentiableOn one_ne_zero t
      (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  have hdqt : DifferentiableAt ℝ dq t :=
    (hdq.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  exact totalVar_constrainedLagrangian_eq L g W q dq ddq lam t hL.contDiffAt
    (fun ν ↦ (hg ν).contDiffAt) hlamt (hq.differentiable (by norm_num) t)
    ((contDiff_deriv_of_two hq).differentiable one_ne_zero t) hdqt
    (hW t (Ioo_subset_Icc_self ht))

/-- **Modified vakonomic variational principle**: for `a < b`, `C^2` `L`, `g`, `q`, and `C^1`
`lam`, the action integral of `totalVar (constrainedLagrangian L g lam) q dq ddq` over `[a, b]`
vanishes for every `C^1` variation `dq` on `Icc a b` vanishing at `a` and `b` and every `ddq`
satisfying condition `(C)` (`SatisfiesTranspositionalMatrix W dq ddq t`) on `Icc a b` if and only
if `SatisfiesModifiedVakonomic L g W q lam t` holds for all `t ∈ Icc a b`. -/
theorem satisfiesModifiedVakonomic_iff_integral_totalVar_eq_zero
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) {a b : ℝ} (hab : a < b)
    (hL : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2))
    (hg : ∀ ν : Fin κ, ContDiff ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2))
    (hq : ContDiff ℝ 2 q) (hlam : ContDiff ℝ 1 lam) :
    (∀ dq : ℝ → Fin n → ℝ, ContDiffOn ℝ 1 dq (Icc a b) → dq a = 0 → dq b = 0 →
      ∀ ddq : ℝ → Fin n → ℝ,
        (∀ t ∈ Icc a b, SatisfiesTranspositionalMatrix W dq ddq t) →
          (∫ t in a..b, totalVar (constrainedLagrangian L g lam) q dq ddq t) = 0) ↔
      ∀ t ∈ Icc a b, SatisfiesModifiedVakonomic L g W q lam t := by
  constructor
  · intro hint
    refine eq_zero_of_integral_sum_mul_eq_zero hab
      (fun i ↦ continuous_modifiedVakonomicResidual i L g W q lam hL hg hq hlam)
      fun dq hdq hdqa hdqb ↦ ?_
    let ddq : ℝ → Fin n → ℝ := fun t i ↦
      deriv (fun s ↦ dq s i) t + ∑ j : Fin n, W i j * dq t j
    have hW : ∀ t ∈ Icc a b, SatisfiesTranspositionalMatrix W dq ddq t :=
      fun t _ ↦ satisfiesTranspositionalMatrix_iff.mpr fun i ↦ by simp [ddq]
    have hint0 := hint dq hdq hdqa hdqb ddq hW
    rwa [integral_totalVar_constrainedLagrangian_eq L g W q dq ddq lam hab.le hL hg hq
      hlam.contDiffOn hdq hdqa hdqb hW, neg_eq_zero] at hint0
  · intro hvak dq hdq hdqa hdqb ddq hW
    rw [integral_totalVar_constrainedLagrangian_eq L g W q dq ddq lam hab.le hL hg hq
      hlam.contDiffOn hdq hdqa hdqb hW, neg_eq_zero]
    rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht
    exact Finset.sum_eq_zero fun i _ ↦ by rw [(satisfiesModifiedVakonomic_iff.mp (hvak t ht)) i,
      zero_mul]

end IntegralVariational

/-! ### Operative assumption simplification -/

section OperativeAssumption

variable {κ n : ℕ}

/-- The **operative assumption** for transpositional matrix `W` along `(g, q)` at time `t`:
$\mathcal{D}_i g_\nu(q)(t) - \sum_j W_{ji}\,\partial_{v_j} g_\nu(q(t), \dot{q}(t), t) = 0$
for all $\nu$ and $i$. -/
def SatisfiesOperativeAssumption
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) : Prop :=
  ∀ ν : Fin κ, ∀ i : Fin n,
    lagrangianDeriv i (g ν) q t -
      ∑ j : Fin n, W j i * velPartial j (g ν) (q t) (deriv q t) t = 0

theorem satisfiesOperativeAssumption_def
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) :
    SatisfiesOperativeAssumption g W q t ↔
      ∀ ν : Fin κ, ∀ i : Fin n,
        lagrangianDeriv i (g ν) q t -
          ∑ j : Fin n, W j i * velPartial j (g ν) (q t) (deriv q t) t = 0 :=
  Iff.rfl

@[grind =] theorem satisfiesOperativeAssumption_iff
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → Fin n → ℝ} {t : ℝ} :
    SatisfiesOperativeAssumption g W q t ↔
      ∀ ν : Fin κ, ∀ i : Fin n,
        lagrangianDeriv i (g ν) q t -
          ∑ j : Fin n, W j i * velPartial j (g ν) (q t) (deriv q t) t = 0 :=
  Iff.rfl

/-- Under `SatisfiesOperativeAssumption g W q t`, the modified vakonomic equations simplify to
$\mathcal{D}_i L(q)(t) - \sum_j W_{ji}\,\partial_{v_j} L(q(t), \dot{q}(t), t) =
-\sum_{\nu} \dot{\lambda}_\nu(t)\,\partial_{v_i} g_\nu(q(t), \dot{q}(t), t)$. -/
theorem satisfiesModifiedVakonomic_iff_of_satisfiesOperativeAssumption
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → Fin n → ℝ) (lam : ℝ → Fin κ → ℝ) (t : ℝ)
    (hL : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hlam : ∀ ν : Fin κ, DifferentiableAt ℝ (fun s ↦ lam s ν) t)
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hop : SatisfiesOperativeAssumption g W q t) :
    SatisfiesModifiedVakonomic L g W q lam t ↔
      ∀ i : Fin n,
        lagrangianDeriv i L q t - ∑ j : Fin n, W j i * velPartial j L (q t) (deriv q t) t =
          - ∑ ν : Fin κ, deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t := by
  rw [satisfiesModifiedVakonomic_iff]
  refine forall_congr' fun i ↦ ?_
  have hvel : ∀ j : Fin n,
      velPartial j (constrainedLagrangian L g lam) (q t) (deriv q t) t =
        velPartial j L (q t) (deriv q t) t +
          ∑ ν : Fin κ, lam t ν * velPartial j (g ν) (q t) (deriv q t) t := fun j ↦
    velPartial_constrainedLagrangian j L g lam
      (differentiableAt_vel_slice (hL.differentiableAt (by norm_num)))
      fun ν ↦ differentiableAt_vel_slice ((hg ν).differentiableAt (by norm_num))
  rw [lagrangianDeriv_constrainedLagrangian i L g lam hL hg hlam hq hdq]
  simp_rw [hvel, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hswap :
      (∑ j : Fin n, ∑ ν : Fin κ, W j i * (lam t ν * velPartial j (g ν) (q t) (deriv q t) t)) =
        ∑ ν : Fin κ, lam t ν * (∑ j : Fin n, W j i * velPartial j (g ν) (q t) (deriv q t) t) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hswap]
  have hop_sum :
      (∑ ν : Fin κ, (lam t ν * lagrangianDeriv i (g ν) q t +
          deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t)) -
        (∑ ν : Fin κ, lam t ν * (∑ j : Fin n, W j i * velPartial j (g ν) (q t) (deriv q t) t)) =
      ∑ ν : Fin κ, deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t := by
    rw [Finset.sum_add_distrib, add_sub_right_comm, ← Finset.sum_sub_distrib]
    have hzero :
        (∑ ν : Fin κ,
          (lam t ν * lagrangianDeriv i (g ν) q t -
            lam t ν * ∑ j : Fin n, W j i * velPartial j (g ν) (q t) (deriv q t) t)) = 0 :=
      Finset.sum_eq_zero fun ν _ ↦ by
        rw [← mul_sub, (satisfiesOperativeAssumption_iff.mp hop) ν i, mul_zero]
    rw [hzero, zero_add]
  have hrew :
      lagrangianDeriv i L q t +
          (∑ ν : Fin κ, lam t ν * lagrangianDeriv i (g ν) q t +
            ∑ ν : Fin κ, deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t) -
        (∑ j : Fin n, W j i * velPartial j L (q t) (deriv q t) t +
          ∑ ν : Fin κ, lam t ν * ∑ j : Fin n, W j i * velPartial j (g ν) (q t) (deriv q t) t) =
      (lagrangianDeriv i L q t - ∑ j : Fin n, W j i * velPartial j L (q t) (deriv q t) t) +
        ((∑ ν : Fin κ, (lam t ν * lagrangianDeriv i (g ν) q t +
            deriv (fun s ↦ lam s ν) t * velPartial i (g ν) (q t) (deriv q t) t)) -
          ∑ ν : Fin κ, lam t ν * ∑ j : Fin n, W j i * velPartial j (g ν) (q t) (deriv q t) t) := by
    rw [Finset.sum_add_distrib]; ring
  rw [hrew, hop_sum, add_eq_zero_iff_eq_neg]

/-- Under `SatisfiesOperativeAssumption g W q t`, the operative residual annihilates every virtual
displacement vector `dq : Fin n → ℝ` for every constraint index `ν : Fin κ`. -/
theorem sum_lagrangianDeriv_sub_transpositionalMatrix_eq_zero_of_operative
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hop : SatisfiesOperativeAssumption g W q t)
    (dq : Fin n → ℝ) (ν : Fin κ) :
    ∑ i : Fin n,
      (lagrangianDeriv i (g ν) q t -
        ∑ j : Fin n, W j i * velPartial j (g ν) (q t) (deriv q t) t) * dq i = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by rw [(satisfiesOperativeAssumption_iff.mp hop) ν i, zero_mul]

end OperativeAssumption

end PaperLib.Dynamics

