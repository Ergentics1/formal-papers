module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
public import TauCeti.Analysis.Semigroups.Identity

import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Inhomogeneous Abstract Cauchy Problem and Duhamel's Variation-of-Constants Formula

Solution theory of `u'(t) = A u(t) + f(t)`, `u(0) = x` on `[0, ∞)` for `A : X →ₗ.[ℝ] X` on a real
normed space `X`, Duhamel's variation-of-constants formula, and bounded-perturbation comparison.

## Main declarations

* `TauCeti.Semigroups.IsInhomogeneousClassicalSolution`: classical solutions on `[0, ∞)`.
* `TauCeti.Semigroups.IsInhomogeneousMildSolution`: mild solutions in integrated form on a complete
  space under continuous forcing on `[0, ∞)`.
* `TauCeti.Semigroups.IsInhomogeneousClassicalSolution.isInhomogeneousMildSolution`: classical
  solutions for closed operators under continuous forcing are mild solutions.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.duhamelFlow`: Duhamel's variation-of-constants
  operator `t ↦ S(t) x + ∫ s in (0, t], S(t - s) f(s)`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.duhamel_add_right`: evolution cocycle identity.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.continuousOn_duhamel`: continuity on `[0, ∞)`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_duhamelFlow_le`: exponential growth bound.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.isInhomogeneousMildSolution_duhamel`: existence
  of inhomogeneous mild solutions via Duhamel's formula.
* `TauCeti.Semigroups.isInhomogeneousMildSolution_iff_eqOn_duhamel`: characterization of
  inhomogeneous mild solutions by continuity and agreement with Duhamel's formula on `[0, ∞)`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.isInhomogeneousClassicalSolution_duhamel`:
  classical solvability for domain-valued forcing with continuous generator image.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd`:
  variation-of-parameters representation of bounded-perturbation semigroups.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_realOperator_sub_le_of_generator_eq_vadd`:
  quantitative operator-norm comparison bound `M₁ M₂ ‖B‖ t exp(max ω₁ ω₂ · t)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Semigroups

/-! ### Closed-graph Bochner integration helpers -/

private lemma integrableOn_Ioc_of_continuousOn_Ici {X : Type*} [NormedAddCommGroup X]
    {φ : ℝ → X} (hφ : ContinuousOn φ (Ici 0)) (t : ℝ) : IntegrableOn φ (Ioc 0 t) volume :=
  ((hφ.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma integrableOn_Ioc_of_continuousOn {X : Type*} [NormedAddCommGroup X]
    {φ : ℝ → X} (t : ℝ) (hφ : ContinuousOn φ (Icc 0 t)) : IntegrableOn φ (Ioc 0 t) volume :=
  (hφ.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

section ClosedGraphIntegral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma closed_integral_mem_domain {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {A : X →ₗ.[ℝ] X} (hA : A.IsClosed) {φ ψ : ι → X}
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ) (hmem : ∀ s, (φ s, ψ s) ∈ A.graph) :
    ∃ hdom : (∫ s, φ s ∂μ) ∈ A.domain, A ⟨∫ s, φ s ∂μ, hdom⟩ = ∫ s, ψ s ∂μ := by
  have : CompleteSpace A.graph := hA.isComplete.completeSpace_coe
  let g : ι → A.graph := fun s ↦ ⟨(φ s, ψ s), hmem s⟩
  have hiso : Isometry (Subtype.val : A.graph → X × X) := isometry_subtype_coe
  have hg : Integrable g μ := by
    rw [← hiso.lipschitzWith.integrable_comp_iff_of_antilipschitz hiso.antilipschitzWith rfl]
    exact hφ.prodMk hψ
  have hp : (∫ s, (φ s, ψ s) ∂μ) ∈ A.graph := by
    have heq : ∫ s, (φ s, ψ s) ∂μ = A.graph.subtypeL (∫ s, g s ∂μ) :=
      A.graph.subtypeL.integral_comp_comm hg
    exact heq ▸ (∫ s, g s ∂μ).property
  rw [integral_pair hφ hψ] at hp
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff A).mp hp
  dsimp only at hz1 hz2
  exact ⟨hz1 ▸ z.property, hz2 ▸ congrArg A (Subtype.ext hz1.symm)⟩

private lemma closed_setIntegral_Ioc_mem_domain {A : X →ₗ.[ℝ] X} (hA : A.IsClosed)
    {φ ψ : ℝ → X} {t : ℝ} (hφ : ContinuousOn φ (Icc 0 t)) (hψ : ContinuousOn ψ (Icc 0 t))
    (hmem : ∀ s : ℝ, 0 ≤ s → ∃ hs : φ s ∈ A.domain, A ⟨φ s, hs⟩ = ψ s) :
    ∃ hdom : (∫ s in Ioc 0 t, φ s) ∈ A.domain,
      A ⟨∫ s in Ioc 0 t, φ s, hdom⟩ = ∫ s in Ioc 0 t, ψ s := by
  let φ₀ : ℝ → X := fun s ↦ if 0 ≤ s then φ s else 0
  let ψ₀ : ℝ → X := fun s ↦ if 0 ≤ s then ψ s else 0
  have hφ_eq : EqOn φ φ₀ (Ioc 0 t) := fun s hs ↦ by simp [φ₀, hs.1.le]
  have hψ_eq : EqOn ψ ψ₀ (Ioc 0 t) := fun s hs ↦ by simp [ψ₀, hs.1.le]
  have hgraph : ∀ s, (φ₀ s, ψ₀ s) ∈ A.graph := fun s ↦ by
    by_cases hs : 0 ≤ s
    · obtain ⟨hdom_s, heq_s⟩ := hmem s hs
      simp only [φ₀, ψ₀, ite_eq_left_iff.mpr fun h ↦ absurd hs h, ← heq_s]
      exact A.mem_graph ⟨φ s, hdom_s⟩
    · simp only [φ₀, ψ₀, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
      exact A.graph.zero_mem
  obtain ⟨hdom₀, hmap₀⟩ := closed_integral_mem_domain hA
    ((integrableOn_Ioc_of_continuousOn t hφ).congr_fun hφ_eq measurableSet_Ioc)
    ((integrableOn_Ioc_of_continuousOn t hψ).congr_fun hψ_eq measurableSet_Ioc) hgraph
  have hint_φ : ∫ s in Ioc 0 t, φ₀ s = ∫ s in Ioc 0 t, φ s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hφ_eq hs).symm
  have hint_ψ : ∫ s in Ioc 0 t, ψ₀ s = ∫ s in Ioc 0 t, ψ s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hψ_eq hs).symm
  exact ⟨hint_φ ▸ hdom₀, (congrArg A (Subtype.ext hint_φ.symm)).trans (hmap₀.trans hint_ψ)⟩

end ClosedGraphIntegral

/-! ### Inhomogeneous classical and mild solutions -/

section InhomogeneousSolutions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A classical solution of the inhomogeneous abstract Cauchy problem `u'(t) = A u(t) + f(t)`,
`u(0) = x` on `[0, ∞)`. Every value `u(t)` for `t ≥ 0` lies in the domain of `A`, and `u` admits
a continuous derivative within `[0, ∞)` equal to `A(u(t)) + f(t)`. -/
def IsInhomogeneousClassicalSolution (A : X →ₗ.[ℝ] X) (f : ℝ → X) (x : X) (u : ℝ → X) : Prop :=
  u 0 = x ∧ ∃ u' : ℝ → X, ContinuousOn u' (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t → ∃ hut : u t ∈ A.domain,
      HasDerivWithinAt u (u' t) (Set.Ici 0) t ∧ u' t = A ⟨u t, hut⟩ + f t

/-- Equational unfolding of `IsInhomogeneousClassicalSolution`. -/
theorem isInhomogeneousClassicalSolution_def (A : X →ₗ.[ℝ] X) (f : ℝ → X) (x : X) (u : ℝ → X) :
    IsInhomogeneousClassicalSolution A f x u =
      (u 0 = x ∧ ∃ u' : ℝ → X, ContinuousOn u' (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → ∃ hut : u t ∈ A.domain,
          HasDerivWithinAt u (u' t) (Set.Ici 0) t ∧ u' t = A ⟨u t, hut⟩ + f t) := by
  rw [IsInhomogeneousClassicalSolution]

/-- Logical unfolding of `IsInhomogeneousClassicalSolution`. -/
@[simp, grind =]
theorem isInhomogeneousClassicalSolution_iff {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X} {u : ℝ → X} :
    IsInhomogeneousClassicalSolution A f x u ↔
      u 0 = x ∧ ∃ u' : ℝ → X, ContinuousOn u' (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → ∃ hut : u t ∈ A.domain,
          HasDerivWithinAt u (u' t) (Set.Ici 0) t ∧ u' t = A ⟨u t, hut⟩ + f t := Iff.rfl

/-- An inhomogeneous classical solution evaluates to the initial state `x` at `t = 0`. -/
theorem IsInhomogeneousClassicalSolution.apply_zero {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X}
    {u : ℝ → X} (hu : IsInhomogeneousClassicalSolution A f x u) : u 0 = x := hu.1

/-- Every value `u t` of an inhomogeneous classical solution for `0 ≤ t` lies in `A.domain`. -/
theorem IsInhomogeneousClassicalSolution.mem_domain {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X}
    {u : ℝ → X} (hu : IsInhomogeneousClassicalSolution A f x u) {t : ℝ} (ht : 0 ≤ t) :
    u t ∈ A.domain := (hu.2.choose_spec.2 t ht).choose

/-- Derivative within `[0, ∞)` of an inhomogeneous classical solution at `0 ≤ t`. -/
theorem IsInhomogeneousClassicalSolution.hasDerivWithinAt {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X}
    {u : ℝ → X} (hu : IsInhomogeneousClassicalSolution A f x u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt u (A ⟨u t, hu.mem_domain ht⟩ + f t) (Set.Ici 0) t := by
  obtain ⟨_, hderiv, heq⟩ := hu.2.choose_spec.2 t ht
  rwa [heq] at hderiv

/-- Every inhomogeneous classical solution is continuous on `[0, ∞)`. -/
theorem IsInhomogeneousClassicalSolution.continuousOn {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X}
    {u : ℝ → X} (hu : IsInhomogeneousClassicalSolution A f x u) : ContinuousOn u (Set.Ici 0) :=
  fun _ ht ↦ (hu.hasDerivWithinAt ht).continuousWithinAt

/-- Congruence of `IsInhomogeneousClassicalSolution` under agreement of `f` and `u` on `[0, ∞)`. -/
theorem IsInhomogeneousClassicalSolution.congr {A : X →ₗ.[ℝ] X} {f₁ f₂ : ℝ → X} {x : X}
    {u₁ u₂ : ℝ → X} (hu : IsInhomogeneousClassicalSolution A f₁ x u₁)
    (hf : Set.EqOn f₁ f₂ (Set.Ici 0)) (hu_eq : Set.EqOn u₁ u₂ (Set.Ici 0)) :
    IsInhomogeneousClassicalSolution A f₂ x u₂ := by
  obtain ⟨h0, u', hu'_cont, hderiv⟩ := hu
  refine ⟨(hu_eq self_mem_Ici).symm.trans h0, u', hu'_cont, fun t ht ↦ ?_⟩
  obtain ⟨hut, hd, heq⟩ := hderiv t ht
  refine ⟨hu_eq ht ▸ hut, hd.congr (fun s hs ↦ (hu_eq hs).symm) (hu_eq ht).symm, ?_⟩
  rw [heq, ← hf ht]
  exact congrArg (· + f₁ t) (congrArg A (Subtype.ext (hu_eq ht)))

/-- At zero forcing, inhomogeneous classical solutions coincide with homogeneous ones. -/
theorem isInhomogeneousClassicalSolution_zero_iff {A : X →ₗ.[ℝ] X} {x : X} {u : ℝ → X} :
    IsInhomogeneousClassicalSolution A 0 x u ↔ IsClassicalSolution A x u := by
  rw [isInhomogeneousClassicalSolution_iff, isClassicalSolution_iff]
  simp only [Pi.zero_apply, add_zero]

/-- Every homogeneous classical solution is an inhomogeneous classical solution for `f = 0`. -/
theorem IsClassicalSolution.isInhomogeneousClassicalSolution_zero {A : X →ₗ.[ℝ] X} {x : X}
    {u : ℝ → X} (hu : IsClassicalSolution A x u) : IsInhomogeneousClassicalSolution A 0 x u :=
  isInhomogeneousClassicalSolution_zero_iff.mpr hu

/-- Inhomogeneous classical solutions are closed under addition of forcing, data, and orbits. -/
theorem IsInhomogeneousClassicalSolution.add {A : X →ₗ.[ℝ] X} {f g : ℝ → X} {x y : X}
    {u v : ℝ → X} (hu : IsInhomogeneousClassicalSolution A f x u)
    (hv : IsInhomogeneousClassicalSolution A g y v) :
    IsInhomogeneousClassicalSolution A (f + g) (x + y) (u + v) := by
  obtain ⟨hu0, u', hu'_cont, hu_d⟩ := hu
  obtain ⟨hv0, v', hv'_cont, hv_d⟩ := hv
  refine ⟨by simp [hu0, hv0], u' + v', hu'_cont.add hv'_cont, fun t ht ↦ ?_⟩
  obtain ⟨hut, hud, hueq⟩ := hu_d t ht
  obtain ⟨hvt, hvd, hveq⟩ := hv_d t ht
  refine ⟨A.domain.add_mem hut hvt, hud.add hvd, ?_⟩
  have hmk : (⟨u t + v t, A.domain.add_mem hut hvt⟩ : A.domain) = ⟨u t, hut⟩ + ⟨v t, hvt⟩ :=
    Subtype.ext rfl
  simp only [Pi.add_apply, hueq, hveq]
  rw [hmk, A.map_add]; abel

/-- Inhomogeneous classical solutions are closed under real scalar multiplication. -/
theorem IsInhomogeneousClassicalSolution.smul {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X} {u : ℝ → X}
    (hu : IsInhomogeneousClassicalSolution A f x u) (c : ℝ) :
    IsInhomogeneousClassicalSolution A (c • f) (c • x) (c • u) := by
  obtain ⟨hu0, u', hu'_cont, hu_d⟩ := hu
  refine ⟨by simp [hu0], c • u', hu'_cont.const_smul c, fun t ht ↦ ?_⟩
  obtain ⟨hut, hud, hueq⟩ := hu_d t ht
  refine ⟨A.domain.smul_mem c hut, hud.const_smul c, ?_⟩
  have hmk : (⟨c • u t, A.domain.smul_mem c hut⟩ : A.domain) = c • ⟨u t, hut⟩ := Subtype.ext rfl
  simp only [Pi.smul_apply, hueq, smul_add]
  rw [hmk, A.map_smul]

/-- Inhomogeneous classical solutions are closed under negation. -/
theorem IsInhomogeneousClassicalSolution.neg {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X} {u : ℝ → X}
    (hu : IsInhomogeneousClassicalSolution A f x u) :
    IsInhomogeneousClassicalSolution A (-f) (-x) (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1 : ℝ)

/-- Inhomogeneous classical solutions are closed under subtraction. -/
theorem IsInhomogeneousClassicalSolution.sub {A : X →ₗ.[ℝ] X} {f g : ℝ → X} {x y : X}
    {u v : ℝ → X} (hu : IsInhomogeneousClassicalSolution A f x u)
    (hv : IsInhomogeneousClassicalSolution A g y v) :
    IsInhomogeneousClassicalSolution A (f - g) (x - y) (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Subtracting two inhomogeneous classical solutions driven by the same forcing term yields a
homogeneous classical solution of `w' = A w` with initial value `x - y`. -/
theorem IsInhomogeneousClassicalSolution.sub_same_forcing {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x y : X}
    {u v : ℝ → X} (hu : IsInhomogeneousClassicalSolution A f x u)
    (hv : IsInhomogeneousClassicalSolution A f y v) : IsClassicalSolution A (x - y) (u - v) := by
  rw [← isInhomogeneousClassicalSolution_zero_iff]
  simpa only [sub_self] using hu.sub hv

/-- A mild solution of `u'(t) = A u(t) + f(t)`, `u(0) = x` on `[0, ∞)`. Requires `CompleteSpace X`
and `ContinuousOn` of `f` and `u` on `[0, ∞)` so both Bochner integrals on `(0, t]` are genuine. -/
def IsInhomogeneousMildSolution (A : X →ₗ.[ℝ] X) (f : ℝ → X) (x : X) (u : ℝ → X) : Prop :=
  CompleteSpace X ∧ ContinuousOn f (Set.Ici 0) ∧ ContinuousOn u (Set.Ici 0) ∧ u 0 = x ∧
    ∀ t : ℝ, 0 ≤ t → ∃ hut : (∫ s in Set.Ioc 0 t, u s) ∈ A.domain,
      A ⟨∫ s in Set.Ioc 0 t, u s, hut⟩ = u t - x - ∫ s in Set.Ioc 0 t, f s

/-- Equational unfolding of `IsInhomogeneousMildSolution`. -/
theorem isInhomogeneousMildSolution_def (A : X →ₗ.[ℝ] X) (f : ℝ → X) (x : X) (u : ℝ → X) :
    IsInhomogeneousMildSolution A f x u =
      (CompleteSpace X ∧ ContinuousOn f (Set.Ici 0) ∧ ContinuousOn u (Set.Ici 0) ∧ u 0 = x ∧
        ∀ t : ℝ, 0 ≤ t → ∃ hut : (∫ s in Set.Ioc 0 t, u s) ∈ A.domain,
          A ⟨∫ s in Set.Ioc 0 t, u s, hut⟩ = u t - x - ∫ s in Set.Ioc 0 t, f s) := by
  rw [IsInhomogeneousMildSolution]

/-- Logical unfolding of `IsInhomogeneousMildSolution`. -/
@[simp, grind =]
theorem isInhomogeneousMildSolution_iff {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X} {u : ℝ → X} :
    IsInhomogeneousMildSolution A f x u ↔
      CompleteSpace X ∧ ContinuousOn f (Set.Ici 0) ∧ ContinuousOn u (Set.Ici 0) ∧ u 0 = x ∧
        ∀ t : ℝ, 0 ≤ t → ∃ hut : (∫ s in Set.Ioc 0 t, u s) ∈ A.domain,
          A ⟨∫ s in Set.Ioc 0 t, u s, hut⟩ = u t - x - ∫ s in Set.Ioc 0 t, f s := Iff.rfl

/-- Extracting `CompleteSpace X` from an inhomogeneous mild solution witness. -/
theorem IsInhomogeneousMildSolution.completeSpace {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X}
    {u : ℝ → X} (hu : IsInhomogeneousMildSolution A f x u) : CompleteSpace X := hu.1

/-- Continuity of the forcing term `f` on `[0, ∞)` from `IsInhomogeneousMildSolution`. -/
theorem IsInhomogeneousMildSolution.continuousOn_forcing {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X}
    {u : ℝ → X} (hu : IsInhomogeneousMildSolution A f x u) : ContinuousOn f (Set.Ici 0) := hu.2.1

/-- Continuity of the trajectory `u` on `[0, ∞)` from `IsInhomogeneousMildSolution`. -/
theorem IsInhomogeneousMildSolution.continuousOn {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X}
    {u : ℝ → X} (hu : IsInhomogeneousMildSolution A f x u) : ContinuousOn u (Set.Ici 0) := hu.2.2.1

/-- An inhomogeneous mild solution evaluates to the initial state `x` at `t = 0`. -/
theorem IsInhomogeneousMildSolution.apply_zero {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X}
    {u : ℝ → X} (hu : IsInhomogeneousMildSolution A f x u) : u 0 = x := hu.2.2.2.1

/-- For `0 ≤ t`, the integral of an inhomogeneous mild solution on `(0, t]` lies in `A.domain`. -/
theorem IsInhomogeneousMildSolution.integral_mem_domain {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X}
    {u : ℝ → X} (hu : IsInhomogeneousMildSolution A f x u) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Set.Ioc 0 t, u s) ∈ A.domain := (hu.2.2.2.2 t ht).choose

/-- Integrated evolution identity for an inhomogeneous mild solution at `0 ≤ t`. -/
theorem IsInhomogeneousMildSolution.map_integral_eq {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X}
    {u : ℝ → X} (hu : IsInhomogeneousMildSolution A f x u) {t : ℝ} (ht : 0 ≤ t) :
    A ⟨∫ s in Set.Ioc 0 t, u s, hu.integral_mem_domain ht⟩ = u t - x - ∫ s in Set.Ioc 0 t, f s :=
  (hu.2.2.2.2 t ht).choose_spec

/-- Congruence of `IsInhomogeneousMildSolution` under agreement of `f` and `u` on `[0, ∞)`. -/
theorem IsInhomogeneousMildSolution.congr {A : X →ₗ.[ℝ] X} {f₁ f₂ : ℝ → X} {x : X}
    {u₁ u₂ : ℝ → X} (hu : IsInhomogeneousMildSolution A f₁ x u₁)
    (hf : Set.EqOn f₁ f₂ (Set.Ici 0)) (hu_eq : Set.EqOn u₁ u₂ (Set.Ici 0)) :
    IsInhomogeneousMildSolution A f₂ x u₂ := by
  refine ⟨hu.completeSpace, hu.continuousOn_forcing.congr hf.symm,
    hu.continuousOn.congr hu_eq.symm, (hu_eq self_mem_Ici).symm.trans hu.apply_zero, fun t ht ↦ ?_⟩
  have hint_u : ∫ s in Ioc 0 t, u₁ s = ∫ s in Ioc 0 t, u₂ s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hu_eq hs.1.le
  have hint_f : ∫ s in Ioc 0 t, f₁ s = ∫ s in Ioc 0 t, f₂ s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hf hs.1.le
  refine ⟨hint_u ▸ hu.integral_mem_domain ht, ?_⟩
  calc A ⟨∫ s in Ioc 0 t, u₂ s, hint_u ▸ hu.integral_mem_domain ht⟩
      = A ⟨∫ s in Ioc 0 t, u₁ s, hu.integral_mem_domain ht⟩ := congrArg A (Subtype.ext hint_u.symm)
    _ = u₁ t - x - ∫ s in Ioc 0 t, f₁ s := hu.map_integral_eq ht
    _ = u₂ t - x - ∫ s in Ioc 0 t, f₂ s := by rw [hu_eq ht, hint_f]

/-- At zero forcing, inhomogeneous mild solutions coincide with homogeneous mild solutions. -/
theorem isInhomogeneousMildSolution_zero_iff {A : X →ₗ.[ℝ] X} {x : X} {u : ℝ → X} :
    IsInhomogeneousMildSolution A 0 x u ↔ IsMildSolution A x u := by
  rw [isInhomogeneousMildSolution_iff, isMildSolution_iff]
  simp only [Pi.zero_apply, integral_zero, sub_zero]
  exact ⟨fun ⟨hc, _, hcu, h0, hm⟩ ↦ ⟨hc, hcu, h0, hm⟩,
    fun ⟨hc, hcu, h0, hm⟩ ↦ ⟨hc, continuousOn_const, hcu, h0, hm⟩⟩

/-- Every homogeneous mild solution is an inhomogeneous mild solution for `f = 0`. -/
theorem IsMildSolution.isInhomogeneousMildSolution_zero {A : X →ₗ.[ℝ] X} {x : X} {u : ℝ → X}
    (hu : IsMildSolution A x u) : IsInhomogeneousMildSolution A 0 x u :=
  isInhomogeneousMildSolution_zero_iff.mpr hu

/-- Inhomogeneous mild solutions are closed under addition of forcing, data, and orbits. -/
theorem IsInhomogeneousMildSolution.add {A : X →ₗ.[ℝ] X} {f g : ℝ → X} {x y : X}
    {u v : ℝ → X} (hu : IsInhomogeneousMildSolution A f x u)
    (hv : IsInhomogeneousMildSolution A g y v) :
    IsInhomogeneousMildSolution A (f + g) (x + y) (u + v) := by
  have : CompleteSpace X := hu.completeSpace
  refine ⟨hu.completeSpace, hu.continuousOn_forcing.add hv.continuousOn_forcing,
    hu.continuousOn.add hv.continuousOn, by simp [hu.apply_zero, hv.apply_zero], fun t ht ↦ ?_⟩
  have hint_uv : ∫ s in Ioc 0 t, (u + v) s = (∫ s in Ioc 0 t, u s) + ∫ s in Ioc 0 t, v s :=
    integral_add (integrableOn_Ioc_of_continuousOn_Ici hu.continuousOn t)
      (integrableOn_Ioc_of_continuousOn_Ici hv.continuousOn t)
  have hint_fg : ∫ s in Ioc 0 t, (f + g) s = (∫ s in Ioc 0 t, f s) + ∫ s in Ioc 0 t, g s :=
    integral_add (integrableOn_Ioc_of_continuousOn_Ici hu.continuousOn_forcing t)
      (integrableOn_Ioc_of_continuousOn_Ici hv.continuousOn_forcing t)
  have hmem : (∫ s in Ioc 0 t, (u + v) s) ∈ A.domain :=
    hint_uv ▸ A.domain.add_mem (hu.integral_mem_domain ht) (hv.integral_mem_domain ht)
  have hmk : (⟨∫ s in Ioc 0 t, (u + v) s, hmem⟩ : A.domain) =
      ⟨∫ s in Ioc 0 t, u s, hu.integral_mem_domain ht⟩ +
        ⟨∫ s in Ioc 0 t, v s, hv.integral_mem_domain ht⟩ := Subtype.ext hint_uv
  refine ⟨hmem, ?_⟩
  rw [hmk, A.map_add, hu.map_integral_eq ht, hv.map_integral_eq ht, hint_fg, Pi.add_apply]; abel

/-- Inhomogeneous mild solutions are closed under real scalar multiplication. -/
theorem IsInhomogeneousMildSolution.smul {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X} {u : ℝ → X}
    (hu : IsInhomogeneousMildSolution A f x u) (c : ℝ) :
    IsInhomogeneousMildSolution A (c • f) (c • x) (c • u) := by
  refine ⟨hu.completeSpace, hu.continuousOn_forcing.const_smul c,
    hu.continuousOn.const_smul c, by simp [hu.apply_zero], fun t ht ↦ ?_⟩
  have hint_u : ∫ s in Ioc 0 t, (c • u) s = c • ∫ s in Ioc 0 t, u s := integral_smul c u
  have hint_f : ∫ s in Ioc 0 t, (c • f) s = c • ∫ s in Ioc 0 t, f s := integral_smul c f
  have hmem : (∫ s in Ioc 0 t, (c • u) s) ∈ A.domain :=
    hint_u ▸ A.domain.smul_mem c (hu.integral_mem_domain ht)
  have hmk : (⟨∫ s in Ioc 0 t, (c • u) s, hmem⟩ : A.domain) =
      c • ⟨∫ s in Ioc 0 t, u s, hu.integral_mem_domain ht⟩ := Subtype.ext hint_u
  refine ⟨hmem, ?_⟩
  rw [hmk, A.map_smul, hu.map_integral_eq ht, hint_f, Pi.smul_apply]; module

/-- Inhomogeneous mild solutions are closed under negation. -/
theorem IsInhomogeneousMildSolution.neg {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X} {u : ℝ → X}
    (hu : IsInhomogeneousMildSolution A f x u) :
    IsInhomogeneousMildSolution A (-f) (-x) (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1 : ℝ)

/-- Inhomogeneous mild solutions are closed under subtraction. -/
theorem IsInhomogeneousMildSolution.sub {A : X →ₗ.[ℝ] X} {f g : ℝ → X} {x y : X}
    {u v : ℝ → X} (hu : IsInhomogeneousMildSolution A f x u)
    (hv : IsInhomogeneousMildSolution A g y v) :
    IsInhomogeneousMildSolution A (f - g) (x - y) (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Subtracting two inhomogeneous mild solutions with the same forcing term produces a homogeneous
mild solution of `w' = A w` with initial value `x - y`. -/
theorem IsInhomogeneousMildSolution.sub_same_forcing {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x y : X}
    {u v : ℝ → X} (hu : IsInhomogeneousMildSolution A f x u)
    (hv : IsInhomogeneousMildSolution A f y v) : IsMildSolution A (x - y) (u - v) := by
  rw [← isInhomogeneousMildSolution_zero_iff]
  simpa only [sub_self] using hu.sub hv

/-- On a complete normed space, every classical solution of `u'(t) = A u(t) + f(t)` for a closed
operator `A` with forcing `f` continuous on `[0, ∞)` is an inhomogeneous mild solution. -/
theorem IsInhomogeneousClassicalSolution.isInhomogeneousMildSolution [CompleteSpace X]
    {A : X →ₗ.[ℝ] X} {f : ℝ → X} {x : X} {u : ℝ → X}
    (hu : IsInhomogeneousClassicalSolution A f x u) (hA : A.IsClosed)
    (hf : ContinuousOn f (Set.Ici 0)) : IsInhomogeneousMildSolution A f x u := by
  have hu_cont : ContinuousOn u (Ici 0) := hu.continuousOn
  obtain ⟨hu0, u', hu'_cont, hderiv⟩ := hu
  refine ⟨inferInstance, hf, hu_cont, hu0, fun t ht ↦ ?_⟩
  obtain ⟨hdom, hmap⟩ := closed_setIntegral_Ioc_mem_domain hA
    (hu_cont.mono Icc_subset_Ici_self) ((hu'_cont.sub hf).mono Icc_subset_Ici_self)
    fun s hs ↦ ⟨(hderiv s hs).choose, eq_sub_of_add_eq (hderiv s hs).choose_spec.2.symm⟩
  have hftc : ∫ s in Ioc 0 t, u' s = u t - x := by
    rw [← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht (hu_cont.mono Icc_subset_Ici_self)
        (fun s hs ↦ ((hderiv s hs.1.le).choose_spec.1).mono (Ioi_subset_Ici_iff.mpr hs.1.le))
        (hu'_cont.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable, hu0]
  have hsub : ∫ s in Ioc 0 t, (u' - f) s = (∫ s in Ioc 0 t, u' s) - ∫ s in Ioc 0 t, f s :=
    integral_sub (integrableOn_Ioc_of_continuousOn_Ici hu'_cont t)
      (integrableOn_Ioc_of_continuousOn_Ici hf t)
  exact ⟨hdom, hmap.trans (hsub.trans (by rw [hftc]))⟩

end InhomogeneousSolutions

/-! ### Duhamel's variation-of-constants operator -/

namespace StronglyContinuousSemigroup

section DuhamelAlgebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Duhamel's variation-of-constants formula for a strongly continuous semigroup `S`, forcing
`f : ℝ → X`, and initial state `x : X`:
`S.duhamelFlow f x t = S.realOperator t x + ∫ s in (0, t], S.realOperator (t - s) (f s)`. -/
noncomputable def duhamelFlow (S : StronglyContinuousSemigroup X) (f : ℝ → X) (x : X) (t : ℝ) : X :=
  S.realOperator t x + ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s)

/-- Function-level unfolding of `StronglyContinuousSemigroup.duhamelFlow`. -/
theorem duhamelFlow_def (S : StronglyContinuousSemigroup X) (f : ℝ → X) (x : X) :
    S.duhamelFlow f x =
      fun t ↦ S.realOperator t x + ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s) := by
  ext t; rw [duhamelFlow]

/-- Pointwise evaluation of `StronglyContinuousSemigroup.duhamelFlow`. -/
@[simp, grind =]
theorem duhamel_apply (S : StronglyContinuousSemigroup X) (f : ℝ → X) (x : X) (t : ℝ) :
    S.duhamelFlow f x t =
      S.realOperator t x + ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (f s) := by
  rw [duhamelFlow]

/-- At time `0`, Duhamel's operator evaluates to the initial state `x`. -/
theorem duhamel_zero_right (S : StronglyContinuousSemigroup X) (f : ℝ → X) (x : X) :
    S.duhamelFlow f x 0 = x := by simp [duhamel_apply]

/-- For nonpositive time `t ≤ 0`, Duhamel's operator equals the initial state `x`. -/
theorem duhamelFlow_of_nonpos (S : StronglyContinuousSemigroup X) (f : ℝ → X) (x : X) {t : ℝ}
    (ht : t ≤ 0) : S.duhamelFlow f x t = x := by
  rw [duhamel_apply, S.realOperator_of_nonpos_apply ht, Set.Ioc_eq_empty (not_lt.mpr ht),
    setIntegral_empty, add_zero]

/-- With zero forcing, Duhamel's operator reduces to the homogeneous orbit `S.realOperator t x`. -/
theorem duhamel_zero_forcing (S : StronglyContinuousSemigroup X) (x : X) (t : ℝ) :
    S.duhamelFlow 0 x t = S.realOperator t x := by simp [duhamel_apply]

/-- With zero forcing and zero initial state, Duhamel's operator vanishes identically. -/
theorem duhamel_zero_zero (S : StronglyContinuousSemigroup X) (t : ℝ) :
    S.duhamelFlow 0 0 t = 0 := by simp [duhamel_apply]

/-- Decomposition of `S.duhamelFlow f x t` into homogeneous orbit plus zero-state forced
response. -/
theorem duhamel_eq_realOperator_add_duhamel_zero (S : StronglyContinuousSemigroup X) (f : ℝ → X)
    (x : X) (t : ℝ) : S.duhamelFlow f x t = S.realOperator t x + S.duhamelFlow f 0 t := by
  simp [duhamel_apply]

/-- Interval-integral form of `S.duhamelFlow f x t` at nonnegative time `0 ≤ t`. -/
theorem duhamel_eq_add_intervalIntegral (S : StronglyContinuousSemigroup X) (f : ℝ → X) (x : X)
    {t : ℝ} (ht : 0 ≤ t) :
    S.duhamelFlow f x t =
      S.realOperator t x + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (f s) := by
  rw [duhamel_apply, intervalIntegral.integral_of_le ht]

/-- Real scalar homogeneity of Duhamel's operator jointly in forcing and initial state. -/
theorem duhamelFlow_smul (S : StronglyContinuousSemigroup X) (c : ℝ) (f : ℝ → X) (x : X) (t : ℝ) :
    S.duhamelFlow (c • f) (c • x) t = c • S.duhamelFlow f x t := by
  rw [duhamel_apply, duhamel_apply, map_smul, smul_add]; congr 1
  simp only [Pi.smul_apply, map_smul]
  exact integral_smul c fun s ↦ S.realOperator (t - s) (f s)

/-- Negating both forcing and initial state negates Duhamel's operator. -/
theorem duhamelFlow_neg (S : StronglyContinuousSemigroup X) (f : ℝ → X) (x : X) (t : ℝ) :
    S.duhamelFlow (-f) (-x) t = -S.duhamelFlow f x t := by
  simpa only [neg_one_smul] using S.duhamelFlow_smul (-1 : ℝ) f x t

end DuhamelAlgebra

section DuhamelAnalytical

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma continuousOn_convolution_integrand (S : StronglyContinuousSemigroup X) {f : ℝ → X}
    (hf : ContinuousOn f (Ici 0)) (t : ℝ) :
    ContinuousOn (fun s ↦ S.realOperator (t - s) (f s)) (Icc 0 t) :=
  S.continuousOn_realOperator_apply ((continuous_const.sub continuous_id).continuousOn)
    (hf.mono Icc_subset_Ici_self)

/-- Additivity of Duhamel's operator on a Banach space for forcing terms continuous on `[0, ∞)`. -/
theorem duhamelFlow_add (S : StronglyContinuousSemigroup X) {f g : ℝ → X}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0)) (x y : X) (t : ℝ) :
    S.duhamelFlow (f + g) (x + y) t = S.duhamelFlow f x t + S.duhamelFlow g y t := by
  have hf_int := integrableOn_Ioc_of_continuousOn t (S.continuousOn_convolution_integrand hf t)
  have hg_int := integrableOn_Ioc_of_continuousOn t (S.continuousOn_convolution_integrand hg t)
  rw [duhamel_apply, duhamel_apply, duhamel_apply, ContinuousLinearMap.map_add]
  have hint : (∫ s in Ioc 0 t, S.realOperator (t - s) ((f + g) s)) =
      (∫ s in Ioc 0 t, S.realOperator (t - s) (f s)) +
        ∫ s in Ioc 0 t, S.realOperator (t - s) (g s) := by
    simp only [Pi.add_apply, ContinuousLinearMap.map_add]
    exact integral_add hf_int hg_int
  rw [hint]; abel

/-- Subtractivity of Duhamel's operator on a Banach space for forcing continuous on `[0, ∞)`. -/
theorem duhamelFlow_sub (S : StronglyContinuousSemigroup X) {f g : ℝ → X}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0)) (x y : X) (t : ℝ) :
    S.duhamelFlow (f - g) (x - y) t = S.duhamelFlow f x t - S.duhamelFlow g y t := by
  simpa only [sub_eq_add_neg, S.duhamelFlow_neg] using S.duhamelFlow_add hf hg.neg x (-y) t

/-- Cocycle (semiflow) evolution law for the Duhamel operator on a Banach space under continuous
forcing on `[0, ∞)`: evolving by `t + h` for `0 ≤ t`, `0 ≤ h` equals evolving from
`S.duhamelFlow f x t` over time `h` under shifted forcing `s ↦ f (t + s)`. -/
theorem duhamel_add_right (S : StronglyContinuousSemigroup X) {f : ℝ → X}
    (hf : ContinuousOn f (Set.Ici 0)) (x : X) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    S.duhamelFlow f x (t + h) = S.realOperator h (S.duhamelFlow f x t) +
      ∫ s in Set.Ioc 0 h, S.realOperator (h - s) (f (t + s)) := by
  have hth : 0 ≤ t + h := add_nonneg ht hh
  have h_iiv_full :
      IntervalIntegrable (fun s ↦ S.realOperator (t + h - s) (f s)) volume 0 (t + h) :=
    (uIcc_of_le hth ▸ S.continuousOn_convolution_integrand hf (t + h)).intervalIntegrable
  have h_iiv_left : IntervalIntegrable (fun s ↦ S.realOperator (t + h - s) (f s)) volume 0 t :=
    h_iiv_full.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hth]; exact ⟨ht, by linarith⟩))
  have h_iiv_right :
      IntervalIntegrable (fun s ↦ S.realOperator (t + h - s) (f s)) volume t (t + h) :=
    h_iiv_full.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hth]; exact ⟨ht, by linarith⟩))
  have h_iiv_t : IntervalIntegrable (fun s ↦ S.realOperator (t - s) (f s)) volume 0 t :=
    (uIcc_of_le ht ▸ S.continuousOn_convolution_integrand hf t).intervalIntegrable
  rw [S.duhamel_eq_add_intervalIntegral f x hth, S.duhamel_eq_add_intervalIntegral f x ht,
    ContinuousLinearMap.map_add, ← S.realOperator_add_apply h t hh ht x, add_comm h t,
    ← intervalIntegral.integral_add_adjacent_intervals h_iiv_left h_iiv_right]
  have hpush : S.realOperator h (∫ s in (0 : ℝ)..t, S.realOperator (t - s) (f s)) =
      ∫ s in (0 : ℝ)..t, S.realOperator (t + h - s) (f s) := by
    rw [← (S.realOperator h).intervalIntegral_comp_comm h_iiv_t]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [← S.realOperator_add_apply h (t - s) hh (sub_nonneg.mpr (uIcc_of_le ht ▸ hs).2)]
    have hts : h + (t - s) = t + h - s := by ring
    rw [hts]
  have hshift : ∫ s in t..(t + h), S.realOperator (t + h - s) (f s) =
      ∫ s in Set.Ioc 0 h, S.realOperator (h - s) (f (t + s)) := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun u ↦ S.realOperator (t + h - u) (f u)) t (a := 0) (b := h)
    rw [add_zero] at hcomp; rw [← intervalIntegral.integral_of_le hh, ← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hts : t + h - (t + s) = h - s := by ring
    rw [hts]
  rw [hpush, hshift, add_assoc]

/-- Semiflow form of the cocycle law: `S.duhamelFlow f x (t + h)` via time-shifted forcing. -/
theorem duhamel_add_eq_duhamel_shift (S : StronglyContinuousSemigroup X) {f : ℝ → X}
    (hf : ContinuousOn f (Set.Ici 0)) (x : X) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    S.duhamelFlow f x (t + h) = S.duhamelFlow (fun s ↦ f (t + s)) (S.duhamelFlow f x t) h :=
  S.duhamel_add_right hf x ht hh

/-- For continuous forcing `f` on `[0, ∞)` in a Banach space, the Duhamel trajectory
`S.duhamelFlow f x` is continuous on `[0, ∞)`. -/
theorem continuousOn_duhamel (S : StronglyContinuousSemigroup X) {f : ℝ → X}
    (hf : ContinuousOn f (Set.Ici 0)) (x : X) :
    ContinuousOn (S.duhamelFlow f x) (Set.Ici 0) := by
  refine (S.realOperator_continuousOn_Ici x).add (fun t₀ ht₀ ↦ ?_)
  set T : ℝ := t₀ + 1
  have h1T : (-1 : ℝ) ≤ T := by linarith [mem_Ici.mp ht₀]
  let g : ℝ → X := fun s ↦ f (max s 0)
  have hg_cont : ContinuousOn g (Icc (-1) T) :=
    hf.comp (continuous_id.max continuous_const).continuousOn fun s _ ↦ le_max_right s 0
  have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦ S.realOperator (p.1 - p.2) (g p.2))
      (Icc (-1) T ×ˢ Icc (-1) T) :=
    S.continuousOn_realOperator_apply ((continuous_fst.sub continuous_snd).continuousOn)
      (hg_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hjoint
  let F : ℝ → ℝ → X := fun t s ↦ S.realOperator (t - s) (g s)
  have hdom : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, F p.1 s) (t₀, t₀) :=
    intervalIntegral.continuousAt_parametric_primitive_of_dominated (μ := volume)
      (F := F) (fun _ ↦ B) (-1) T (a₀ := 0) (b₀ := t₀) (x₀ := t₀)
      (fun t ↦
        ((S.continuousOn_realOperator_apply ((continuous_const.sub continuous_id).continuousOn)
          hg_cont).mono (uIoc_of_le h1T ▸ Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc)
      (Filter.Eventually.mono (Icc_mem_nhds (by linarith [mem_Ici.mp ht₀]) (by linarith))
        fun t ht ↦ ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦
          hB (t, s) ⟨ht, (uIoc_of_le h1T ▸ hs).1.le, (uIoc_of_le h1T ▸ hs).2⟩)
      intervalIntegrable_const
      (ae_restrict_of_forall_mem measurableSet_uIoc fun s _ ↦
        ((S.continuous_realOperator_apply (g s)).comp
          (continuous_id.sub continuous_const)).continuousAt)
      ⟨by linarith, by linarith [mem_Ici.mp ht₀]⟩
      ⟨by linarith [mem_Ici.mp ht₀], by linarith⟩
      Real.volume_singleton
  have hcomp : ContinuousAt (fun t ↦ ∫ s in (0 : ℝ)..t, F t s) t₀ :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, F p.1 s)
      (f := fun t : ℝ ↦ (t, t)) hdom (continuous_id.prodMk continuous_id).continuousAt
  refine hcomp.continuousWithinAt.congr (fun t ht ↦ ?_) ?_
  · rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp only [F, g, max_eq_left hs.1.le]
  · rw [intervalIntegral.integral_of_le ht₀]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp only [F, g, max_eq_left hs.1.le]

/-- Quantitative exponential growth estimate for the Duhamel trajectory under a semigroup growth
bound `(ω, M)` and continuous forcing `f` on `[0, ∞)`. -/
theorem norm_duhamelFlow_le (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {f : ℝ → X} (hf : ContinuousOn f (Set.Ici 0)) (x : X)
    {t : ℝ} (ht : 0 ≤ t) : ‖S.duhamelFlow f x t‖ ≤
      M * Real.exp (ω * t) * ‖x‖ + M * ∫ s in Set.Ioc 0 t, Real.exp (ω * (t - s)) * ‖f s‖ := by
  rw [duhamel_apply]
  have h1 : ‖S.realOperator t x‖ ≤ M * Real.exp (ω * t) * ‖x‖ :=
    ((S.realOperator t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg x))
  have hnorm_int := integrableOn_Ioc_of_continuousOn t
    (S.continuousOn_convolution_integrand hf t).norm
  have hrhs_int : IntegrableOn (fun s ↦ M * (Real.exp (ω * (t - s)) * ‖f s‖))
      (Ioc 0 t) volume :=
    integrableOn_Ioc_of_continuousOn t <| continuousOn_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.continuousOn.mul (hf.mono Icc_subset_Ici_self).norm)
  have h2 : ‖∫ s in Ioc 0 t, S.realOperator (t - s) (f s)‖ ≤
      M * ∫ s in Ioc 0 t, Real.exp (ω * (t - s)) * ‖f s‖ := by
    calc ‖∫ s in Ioc 0 t, S.realOperator (t - s) (f s)‖
        ≤ ∫ s in Ioc 0 t, ‖S.realOperator (t - s) (f s)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 t, M * (Real.exp (ω * (t - s)) * ‖f s‖) := by
          refine setIntegral_mono_on hnorm_int hrhs_int measurableSet_Ioc fun s hs ↦ ?_
          calc ‖S.realOperator (t - s) (f s)‖
              ≤ ‖S.realOperator (t - s)‖ * ‖f s‖ := (S.realOperator (t - s)).le_opNorm (f s)
            _ ≤ (M * Real.exp (ω * (t - s))) * ‖f s‖ := mul_le_mul_of_nonneg_right
                (hb.bound (t - s) (sub_nonneg.mpr hs.2)) (norm_nonneg (f s))
            _ = M * (Real.exp (ω * (t - s)) * ‖f s‖) := mul_assoc _ _ _
      _ = M * ∫ s in Ioc 0 t, Real.exp (ω * (t - s)) * ‖f s‖ := integral_const_mul M _
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ### Mild well-posedness and variation-of-constants characterization -/

private lemma integral_duhamel_forcing_mem_domain (S : StronglyContinuousSemigroup X)
    {f : ℝ → X} (hf : ContinuousOn f (Ici 0)) (t : ℝ) :
    ∃ hut : (∫ r in Ioc 0 t, ∫ s in Ioc 0 r, S.realOperator (r - s) (f s)) ∈ S.generator.domain,
      S.generator ⟨_, hut⟩ =
        (∫ s in Ioc 0 t, S.realOperator (t - s) (f s)) - ∫ s in Ioc 0 t, f s := by
  rcases le_or_gt t 0 with ht | ht
  · simp only [Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty, sub_zero]
    exact ⟨S.generator.domain.zero_mem, S.generator.map_zero⟩
  · let K : ℝ → ℝ → X := fun r s ↦ if s < r then S.realOperator (r - s) (f s) else 0
    have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦ S.realOperator (p.1 - p.2) (f p.2))
        (Icc 0 t ×ˢ Icc 0 t) := S.continuousOn_realOperator_apply
      ((continuous_fst.sub continuous_snd).continuousOn)
      (hf.comp continuous_snd.continuousOn fun _ hp ↦ hp.2.1)
    have hbase_int : IntegrableOn (fun p : ℝ × ℝ ↦ S.realOperator (p.1 - p.2) (f p.2))
        (Ioc 0 t ×ˢ Ioc 0 t) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hjoint.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hK_eq : Function.uncurry K =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ S.realOperator (p.1 - p.2) (f p.2)) := by
      ext ⟨r, s⟩; simp [K, Set.indicator_apply]
    have hK_int : Integrable (Function.uncurry K)
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
      rw [Measure.prod_restrict, ← IntegrableOn, hK_eq, IntegrableOn,
        integrable_indicator_iff (isOpen_lt continuous_snd continuous_fst).measurableSet]
      exact hbase_int.integrable.mono_measure Measure.restrict_le_self
    have houter_eq : (∫ r in Ioc 0 t, ∫ s in Ioc 0 r, S.realOperator (r - s) (f s)) =
        ∫ r in Ioc 0 t, ∫ s in Ioc 0 t, K r s :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        rw [integral_Ioc_eq_integral_Ioo]
        have hsub : Ioo 0 r = Iio r ∩ Ioc 0 t := Set.ext fun s ↦
          ⟨fun h ↦ ⟨h.2, h.1, h.2.le.trans hr.2⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩
        have hind : (fun s ↦ K r s) = (Iio r).indicator (fun s ↦ S.realOperator (r - s) (f s)) :=
          funext fun s ↦ by simp [K, Set.indicator_apply]
        rw [hind, integral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio, hsub]
    have hinner_eq : ∀ s ∈ Ioc 0 t,
        (∫ r in Ioc 0 t, K r s) = ∫ u in Ioc 0 (t - s), S.realOperator u (f s) := fun s hs ↦ by
      have hinter : Ioi s ∩ Ioc 0 t = Ioc s t := Set.ext fun r ↦
        ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs.1.trans h.1, h.2⟩⟩
      have hind : (fun r ↦ K r s) = (Ioi s).indicator (fun r ↦ S.realOperator (r - s) (f s)) :=
        funext fun r ↦ by simp [K, Set.indicator_apply]
      rw [hind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        hinter, ← intervalIntegral.integral_of_le hs.2,
        intervalIntegral.integral_comp_sub_right (fun u ↦ S.realOperator u (f s)) s, sub_self,
        intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)]
    let φ : ℝ → X := fun s ↦ ∫ u in Ioc 0 (t - s), S.realOperator u (f s)
    let ψ : ℝ → X := fun s ↦ S.realOperator (t - s) (f s) - f s
    have hint_eq : (∫ r in Ioc 0 t, ∫ s in Ioc 0 r, S.realOperator (r - s) (f s)) =
        ∫ s in Ioc 0 t, φ s := houter_eq.trans
      ((integral_integral_swap hK_int).trans (setIntegral_congr_fun measurableSet_Ioc hinner_eq))
    have hφ_int : IntegrableOn φ (Ioc 0 t) volume := hK_int.integral_prod_right.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hinner_eq s hs)
    have hf_int := integrableOn_Ioc_of_continuousOn_Ici hf t
    have hStf_int := integrableOn_Ioc_of_continuousOn t (S.continuousOn_convolution_integrand hf t)
    have hgraph : ∀ s, (φ s, ψ s) ∈ S.generator.graph := fun s ↦
      (LinearPMap.mem_graph_iff S.generator).mpr
        ⟨⟨φ s, S.generator_domain.symm ▸ S.integral_orbit_mem_domain (f s) (t - s)⟩, rfl,
          S.generator_integral_orbit (f s) (t - s)⟩
    obtain ⟨hdom_int, hmap_int⟩ :=
      closed_integral_mem_domain S.isClosed_generator hφ_int (hStf_int.sub hf_int) hgraph
    exact ⟨hint_eq.symm ▸ hdom_int, (congrArg S.generator (Subtype.ext hint_eq)).trans
      (hmap_int.trans (integral_sub hStf_int hf_int))⟩

/-- For any continuous forcing `f : ℝ → X` on `[0, ∞)` and initial vector `x : X` in a Banach
space, Duhamel's formula `S.duhamelFlow f x` is an inhomogeneous mild solution for `S.generator`. -/
theorem isInhomogeneousMildSolution_duhamel (S : StronglyContinuousSemigroup X) {f : ℝ → X}
    (hf : ContinuousOn f (Set.Ici 0)) (x : X) :
    IsInhomogeneousMildSolution S.generator f x (S.duhamelFlow f x) := by
  have hzero : IsInhomogeneousMildSolution S.generator f 0 (S.duhamelFlow f 0) := by
    refine ⟨inferInstance, hf, S.continuousOn_duhamel hf 0, S.duhamel_zero_right f 0, fun t _ ↦ ?_⟩
    obtain ⟨hut, hmap⟩ := S.integral_duhamel_forcing_mem_domain hf t
    have heq : (∫ r in Ioc 0 t, S.duhamelFlow f 0 r) =
        ∫ r in Ioc 0 t, ∫ s in Ioc 0 r, S.realOperator (r - s) (f s) :=
      setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by simp [duhamel_apply]
    refine ⟨heq.symm ▸ hut, ?_⟩
    calc S.generator ⟨_, heq.symm ▸ hut⟩
        = S.generator ⟨_, hut⟩ := congrArg S.generator (Subtype.ext heq)
      _ = (∫ s in Ioc 0 t, S.realOperator (t - s) (f s)) - ∫ s in Ioc 0 t, f s := hmap
      _ = S.duhamelFlow f 0 t - 0 - ∫ s in Ioc 0 t, f s := by simp [duhamel_apply]
  have hsum := ((S.isMildSolution_realOperator x).isInhomogeneousMildSolution_zero).add hzero
  rw [zero_add, add_zero] at hsum
  exact hsum.congr (Set.eqOn_refl f _) fun t _ ↦
    (S.duhamel_eq_realOperator_add_duhamel_zero f x t).symm

end DuhamelAnalytical

end StronglyContinuousSemigroup

/-! ### Uniqueness, characterization, and classical solvability -/

section WellPosedness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Every inhomogeneous mild solution for a semigroup generator coincides with Duhamel's formula
at every nonnegative time. -/
theorem IsInhomogeneousMildSolution.eq_duhamel {S : StronglyContinuousSemigroup X}
    {f : ℝ → X} {x : X} {u : ℝ → X} (hu : IsInhomogeneousMildSolution S.generator f x u)
    {t : ℝ} (ht : 0 ≤ t) : u t = S.duhamelFlow f x t := by
  have hdiff := hu.sub_same_forcing
    (S.isInhomogeneousMildSolution_duhamel hu.continuousOn_forcing x)
  rw [sub_self] at hdiff
  simpa [Pi.sub_apply, sub_eq_zero] using hdiff.eq_realOperator ht

/-- Inhomogeneous mild solutions for a semigroup generator with the same forcing and initial value
agree on `[0, ∞)`. -/
theorem IsInhomogeneousMildSolution.unique {S : StronglyContinuousSemigroup X}
    {f : ℝ → X} {x : X} {u v : ℝ → X} (hu : IsInhomogeneousMildSolution S.generator f x u)
    (hv : IsInhomogeneousMildSolution S.generator f x v) : Set.EqOn u v (Set.Ici 0) :=
  fun _ ht ↦ (hu.eq_duhamel ht).trans (hv.eq_duhamel ht).symm

/-- Exact characterization of inhomogeneous mild solutions for a semigroup generator under
continuous forcing: `u` is an inhomogeneous mild solution if and only if `u` is continuous on
`[0, ∞)` and agrees with `S.duhamelFlow f x` on `[0, ∞)`. -/
theorem isInhomogeneousMildSolution_iff_eqOn_duhamel {S : StronglyContinuousSemigroup X}
    {f : ℝ → X} (hf : ContinuousOn f (Set.Ici 0)) {x : X} {u : ℝ → X} :
    IsInhomogeneousMildSolution S.generator f x u ↔
      ContinuousOn u (Set.Ici 0) ∧ Set.EqOn u (S.duhamelFlow f x) (Set.Ici 0) :=
  ⟨fun hu ↦ ⟨hu.continuousOn, fun _ ht ↦ hu.eq_duhamel ht⟩,
    fun ⟨_, heq⟩ ↦ (S.isInhomogeneousMildSolution_duhamel hf x).congr (Set.eqOn_refl f _) heq.symm⟩

/-- Every inhomogeneous classical solution for a semigroup generator with continuous forcing on
`[0, ∞)` coincides with Duhamel's formula at every nonnegative time. -/
theorem IsInhomogeneousClassicalSolution.eq_duhamel {S : StronglyContinuousSemigroup X}
    {f : ℝ → X} (hf : ContinuousOn f (Set.Ici 0)) {x : X} {u : ℝ → X}
    (hu : IsInhomogeneousClassicalSolution S.generator f x u) {t : ℝ} (ht : 0 ≤ t) :
    u t = S.duhamelFlow f x t :=
  (hu.isInhomogeneousMildSolution S.isClosed_generator hf).eq_duhamel ht

/-- Inhomogeneous classical solutions for a semigroup generator with the same forcing and initial
value agree on `[0, ∞)` (without requiring continuity of `f`). -/
theorem IsInhomogeneousClassicalSolution.unique {S : StronglyContinuousSemigroup X}
    {f : ℝ → X} {x : X} {u v : ℝ → X} (hu : IsInhomogeneousClassicalSolution S.generator f x u)
    (hv : IsInhomogeneousClassicalSolution S.generator f x v) :
    Set.EqOn u v (Set.Ici 0) := fun _ ht ↦ by
  have hdiff := hu.sub_same_forcing hv
  rw [sub_self] at hdiff
  simpa [Pi.sub_apply, sub_eq_zero] using hdiff.eq_realOperator ht

/-- If `x ∈ S.domain`, `f` is continuous on `[0, ∞)`, and `f(s) ∈ S.domain` for all `s ≥ 0` with
`s ↦ S.generator (f s)` continuous on `[0, ∞)`, then Duhamel's formula `S.duhamelFlow f x` is a
classical solution of the inhomogeneous abstract Cauchy problem for `S.generator`. -/
theorem StronglyContinuousSemigroup.isInhomogeneousClassicalSolution_duhamel
    (S : StronglyContinuousSemigroup X) {f : ℝ → X} {x : X}
    (hx : x ∈ S.domain) (hf : ContinuousOn f (Set.Ici 0))
    (hAf : ∃ g : ℝ → X, ContinuousOn g (Set.Ici 0) ∧
      ∀ s : ℝ, 0 ≤ s → ∃ hs : f s ∈ S.domain,
        S.generator ⟨f s, by rw [S.generator_domain]; exact hs⟩ = g s) :
    IsInhomogeneousClassicalSolution S.generator f x (S.duhamelFlow f x) := by
  obtain ⟨g, hg_cont, hg_eq⟩ := hAf
  have hv_dom_eq : ∀ t : ℝ, 0 ≤ t → ∃ hvt : S.duhamelFlow f 0 t ∈ S.generator.domain,
      S.generator ⟨S.duhamelFlow f 0 t, hvt⟩ = S.duhamelFlow g 0 t := fun t _ ↦ by
    obtain ⟨hdom_int, hmap_int⟩ := closed_setIntegral_Ioc_mem_domain S.isClosed_generator
      (S.continuousOn_convolution_integrand hf t)
      (S.continuousOn_convolution_integrand hg_cont t) fun s hs ↦ by
        obtain ⟨hfs, hfgs⟩ := hg_eq s hs
        exact ⟨S.generator_domain.symm ▸ S.realOperator_mem_domain hfs,
          (S.realOperator_generator_map ⟨f s, hfs⟩).trans (congrArg (S.realOperator (t - s)) hfgs)⟩
    have hdu_f : ∫ s in Ioc 0 t, S.realOperator (t - s) (f s) = S.duhamelFlow f 0 t := by simp
    have hdu_g : ∫ s in Ioc 0 t, S.realOperator (t - s) (g s) = S.duhamelFlow g 0 t := by simp
    exact ⟨hdu_f ▸ hdom_int,
      (congrArg S.generator (Subtype.ext hdu_f.symm)).trans (hmap_int.trans hdu_g)⟩
  have hmild_f := S.isInhomogeneousMildSolution_duhamel hf 0
  have hint_eq : ∀ t : ℝ, 0 ≤ t →
      S.duhamelFlow f 0 t = ∫ s in (0 : ℝ)..t, (S.duhamelFlow g 0 s + f s) := fun t ht ↦ by
    obtain ⟨_, hmap_int⟩ := closed_setIntegral_Ioc_mem_domain (t := t) S.isClosed_generator
      ((S.continuousOn_duhamel hf 0).mono Icc_subset_Ici_self)
      ((S.continuousOn_duhamel hg_cont 0).mono Icc_subset_Ici_self) hv_dom_eq
    have h1 : S.generator ⟨∫ s in Ioc 0 t, S.duhamelFlow f 0 s, hmild_f.integral_mem_domain ht⟩ =
        S.duhamelFlow f 0 t - ∫ s in Ioc 0 t, f s := by
      simpa only [sub_zero] using hmild_f.map_integral_eq ht
    have h2 : S.generator ⟨∫ s in Ioc 0 t, S.duhamelFlow f 0 s, hmild_f.integral_mem_domain ht⟩ =
        ∫ s in Ioc 0 t, S.duhamelFlow g 0 s := (congrArg S.generator (Subtype.ext rfl)).trans
      hmap_int
    rw [intervalIntegral.integral_of_le ht,
      integral_add (integrableOn_Ioc_of_continuousOn_Ici (S.continuousOn_duhamel hg_cont 0) t)
        (integrableOn_Ioc_of_continuousOn_Ici hf t)]
    exact eq_add_of_sub_eq (h1.symm.trans h2)
  have hv_class : IsInhomogeneousClassicalSolution S.generator f 0 (S.duhamelFlow f 0) := by
    let w' : ℝ → X := fun s ↦ S.duhamelFlow g 0 s + f s
    have hw'_cont : ContinuousOn w' (Ici 0) := (S.continuousOn_duhamel hg_cont 0).add hf
    refine ⟨S.duhamel_zero_right f 0, w', hw'_cont, fun t ht ↦ ?_⟩
    obtain ⟨hvt, hveq⟩ := hv_dom_eq t ht
    have hprim_deriv : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, w' s) (w' t) (Ici 0) t := by
      have hiiv : IntervalIntegrable w' volume 0 t :=
        (hw'_cont.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
      rcases ht.eq_or_lt with rfl | ht_pos
      · exact intervalIntegral.integral_hasDerivWithinAt_right hiiv
          ((hw'_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioi 0) ((hw'_cont 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      · exact (intervalIntegral.integral_hasDerivAt_right hiiv
          ((hw'_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
          ((hw'_cont t ht_pos.le).continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt
    exact ⟨hvt, hprim_deriv.congr (fun r hr ↦ hint_eq r hr) (hint_eq t ht), by simp only [w', hveq]⟩
  have hsum :=
    ((S.isClassicalSolution_realOperator ⟨x, hx⟩).isInhomogeneousClassicalSolution_zero).add
      hv_class
  rw [zero_add, add_zero] at hsum
  exact hsum.congr (Set.eqOn_refl f _)
    fun t _ ↦ (S.duhamel_eq_realOperator_add_duhamel_zero f x t).symm

end WellPosedness

/-! ### Bounded-perturbation variation-of-parameters formula and norm comparison -/

namespace StronglyContinuousSemigroup

section BoundedPerturbation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- If `S` and `T` are strongly continuous semigroups on a Banach space `X` and `B : X →L[ℝ] X`
satisfies `T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator`, then for every `x : X` and `t ≥ 0`:
`T.realOperator t x = S.duhamelFlow (fun s ↦ B (T.realOperator s x)) x t`. -/
theorem realOperator_eq_duhamel_of_generator_eq_vadd {S T : StronglyContinuousSemigroup X}
    {B : X →L[ℝ] X} (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) (x : X)
    {t : ℝ} (ht : 0 ≤ t) :
    T.realOperator t x = S.duhamelFlow (fun s ↦ B (T.realOperator s x)) x t := by
  have hmT := T.isMildSolution_realOperator x
  have hmS : IsInhomogeneousMildSolution S.generator (fun s ↦ B (T.realOperator s x)) x
      (fun s ↦ T.realOperator s x) := by
    refine ⟨inferInstance, B.continuous.comp_continuousOn (T.realOperator_continuousOn_Ici x),
      T.realOperator_continuousOn_Ici x, T.realOperator_zero_apply x, fun r hr ↦ ?_⟩
    have hdomT := hmT.integral_mem_domain hr
    have hdomS : (∫ s in Ioc 0 r, T.realOperator s x) ∈ S.generator.domain := by
      rwa [← show T.generator.domain = S.generator.domain by rw [hgen, LinearPMap.vadd_domain]]
    have hTx_int := integrableOn_Ioc_of_continuousOn_Ici (T.realOperator_continuousOn_Ici x) r
    have hmapT := hmT.map_integral_eq_sub hr
    have hvadd : T.generator ⟨∫ s in Ioc 0 r, T.realOperator s x, hdomT⟩ =
        B (∫ s in Ioc 0 r, T.realOperator s x) +
          S.generator ⟨∫ s in Ioc 0 r, T.realOperator s x, hdomS⟩ := by
      rw [LinearPMap.congr_fun hgen hdomT (by rw [LinearPMap.vadd_domain]; exact hdomS)]; rfl
    rw [hvadd, ← B.integral_comp_comm hTx_int] at hmapT
    exact ⟨hdomS, eq_sub_of_add_eq' hmapT⟩
  exact hmS.eq_duhamel ht

/-- Symmetric variation-of-parameters formula for bounded perturbations: if
`T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator`, then for every `x : X` and `t ≥ 0`,
`T.realOperator t x` equals `S.realOperator t x` plus the integral of
`s ↦ T.realOperator (t - s) (B (S.realOperator s x))` over `(0, t]`. -/
theorem realOperator_eq_add_integral_vadd {S T : StronglyContinuousSemigroup X}
    {B : X →L[ℝ] X} (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) (x : X)
    {t : ℝ} (ht : 0 ≤ t) : T.realOperator t x = S.realOperator t x +
      ∫ s in Set.Ioc 0 t, T.realOperator (t - s) (B (S.realOperator s x)) := by
  have hsymm : S.generator = ((-B : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ T.generator := by
    rw [hgen, ContinuousLinearMap.toLinearMap_neg, ← add_vadd, neg_add_cancel, zero_vadd]
  have hS := realOperator_eq_duhamel_of_generator_eq_vadd hsymm x ht
  rw [T.duhamel_apply] at hS
  have hneg : ∫ s in Ioc 0 t, T.realOperator (t - s) ((-B) (S.realOperator s x)) =
      -∫ s in Ioc 0 t, T.realOperator (t - s) (B (S.realOperator s x)) := by
    simp only [neg_apply, map_neg]
    exact integral_neg fun s ↦ T.realOperator (t - s) (B (S.realOperator s x))
  rw [hneg, ← sub_eq_add_neg] at hS
  exact eq_add_of_sub_eq hS.symm

/-- Quantitative operator-norm comparison for bounded perturbations: if
`T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator` with growth bounds `S.HasGrowthBound ω₁ M₁` and
`T.HasGrowthBound ω₂ M₂`, then at every nonnegative time `0 ≤ t`:
`‖T.realOperator t - S.realOperator t‖ ≤ M₁ * M₂ * ‖B‖ * t * Real.exp (max ω₁ ω₂ * t)`. -/
theorem norm_realOperator_sub_le_of_generator_eq_vadd {S T : StronglyContinuousSemigroup X}
    {B : X →L[ℝ] X} (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator)
    {ω₁ M₁ ω₂ M₂ : ℝ} (hbS : S.HasGrowthBound ω₁ M₁) (hbT : T.HasGrowthBound ω₂ M₂)
    {t : ℝ} (ht : 0 ≤ t) : ‖T.realOperator t - S.realOperator t‖ ≤
      M₁ * M₂ * ‖B‖ * t * Real.exp (max ω₁ ω₂ * t) := by
  have hM₁ : 0 ≤ M₁ := zero_le_one.trans hbS.one_le
  have hM₂ : 0 ≤ M₂ := zero_le_one.trans hbT.one_le
  set ω := max ω₁ ω₂
  have hbS' : S.HasGrowthBound ω M₁ := hbS.mono_omega (le_max_left ω₁ ω₂)
  have hbT' : T.HasGrowthBound ω M₂ := hbT.mono_omega (le_max_right ω₁ ω₂)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hdiff : (T.realOperator t - S.realOperator t) x =
      ∫ s in Ioc 0 t, S.realOperator (t - s) (B (T.realOperator s x)) := by
    rw [sub_apply, realOperator_eq_duhamel_of_generator_eq_vadd hgen x ht,
      S.duhamel_apply, add_sub_cancel_left]
  rw [hdiff]
  have hpt : ∀ s ∈ Ioc 0 t, ‖S.realOperator (t - s) (B (T.realOperator s x))‖ ≤
      M₁ * M₂ * ‖B‖ * Real.exp (ω * t) * ‖x‖ := fun s hs ↦ by
    have hadd : ω * (t - s) + ω * s = ω * t := by ring
    calc ‖S.realOperator (t - s) (B (T.realOperator s x))‖
        ≤ ‖S.realOperator (t - s)‖ * ‖B (T.realOperator s x)‖ := (S.realOperator _).le_opNorm _
      _ ≤ (M₁ * Real.exp (ω * (t - s))) * (‖B‖ * (‖T.realOperator s‖ * ‖x‖)) :=
          mul_le_mul (hbS'.bound (t - s) (sub_nonneg.mpr hs.2))
            ((B.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((T.realOperator s).le_opNorm x) (norm_nonneg B)))
            (norm_nonneg _) (by positivity)
      _ ≤ (M₁ * Real.exp (ω * (t - s))) * (‖B‖ * ((M₂ * Real.exp (ω * s)) * ‖x‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hbT'.bound s hs.1.le) (norm_nonneg x)) (norm_nonneg B))
            (by positivity)
      _ = M₁ * M₂ * ‖B‖ * (Real.exp (ω * (t - s)) * Real.exp (ω * s)) * ‖x‖ := by ring
      _ = M₁ * M₂ * ‖B‖ * Real.exp (ω * t) * ‖x‖ := by rw [← Real.exp_add, hadd]
  have hbound := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume)) hpt
  rw [Real.volume_real_Ioc_of_le ht, sub_zero] at hbound
  exact hbound.trans_eq (by ring)

end BoundedPerturbation

end StronglyContinuousSemigroup

/-! ### Non-vacuity and separation witnesses on `ℝ` -/

section Witnesses

private theorem duhamel_id_const_one {x t : ℝ} (ht : 0 ≤ t) :
    (StronglyContinuousSemigroup.id ℝ).duhamelFlow (fun _ ↦ (1 : ℝ)) x t = x + t := by
  have hid : ∀ r : ℝ, (StronglyContinuousSemigroup.id ℝ).realOperator r =
      ContinuousLinearMap.id ℝ ℝ := fun r ↦ by
    rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]
  simp only [StronglyContinuousSemigroup.duhamel_apply, hid, ContinuousLinearMap.id_apply,
    setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul, mul_one]

/-- Non-vacuous positive and negative separation witnesses for `IsInhomogeneousClassicalSolution`
and `IsInhomogeneousMildSolution` on the `[Nontrivial]` Banach space `ℝ`: for the identity
semigroup (`A = 0`) and constant unit forcing `f ≡ 1`, the affine trajectory `t ↦ x + t` is both
an inhomogeneous classical and mild solution, whereas the constant homogeneous orbit `t ↦ x` is
neither. -/
theorem exists_inhomogeneousSolutions_and_not_homogeneous (x : ℝ) :
    IsInhomogeneousClassicalSolution (StronglyContinuousSemigroup.id ℝ).generator
        (fun _ ↦ (1 : ℝ)) x (fun t ↦ x + t) ∧
      IsInhomogeneousMildSolution (StronglyContinuousSemigroup.id ℝ).generator
        (fun _ ↦ (1 : ℝ)) x (fun t ↦ x + t) ∧
      ¬ IsInhomogeneousClassicalSolution (StronglyContinuousSemigroup.id ℝ).generator
        (fun _ ↦ (1 : ℝ)) x (fun _ ↦ x) ∧
      ¬ IsInhomogeneousMildSolution (StronglyContinuousSemigroup.id ℝ).generator
        (fun _ ↦ (1 : ℝ)) x (fun _ ↦ x) := by
  have hgen0 : ∀ y : (StronglyContinuousSemigroup.id ℝ).generator.domain,
      (StronglyContinuousSemigroup.id ℝ).generator y = 0 := fun y ↦
    LinearPMap.congr_fun StronglyContinuousSemigroup.id_generator_eq_zero y.property trivial
  have hcl : IsInhomogeneousClassicalSolution (StronglyContinuousSemigroup.id ℝ).generator
      (fun _ ↦ (1 : ℝ)) x (fun t ↦ x + t) :=
    ((StronglyContinuousSemigroup.id ℝ).isInhomogeneousClassicalSolution_duhamel
      (StronglyContinuousSemigroup.mem_id_domain x) continuousOn_const
      ⟨fun _ ↦ 0, continuousOn_const, fun _ _ ↦
        ⟨StronglyContinuousSemigroup.mem_id_domain 1, hgen0 _⟩⟩).congr
      (Set.eqOn_refl _ _) fun _ ht ↦ duhamel_id_const_one ht
  have hmild := hcl.isInhomogeneousMildSolution
    (StronglyContinuousSemigroup.id ℝ).isClosed_generator continuousOn_const
  have hnot_mild : ¬ IsInhomogeneousMildSolution (StronglyContinuousSemigroup.id ℝ).generator
      (fun _ ↦ (1 : ℝ)) x (fun _ ↦ x) := fun hbad ↦ by
    linarith [hbad.unique hmild (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)]
  exact ⟨hcl, hmild, fun hbad ↦ hnot_mild (hbad.isInhomogeneousMildSolution
    (StronglyContinuousSemigroup.id ℝ).isClosed_generator continuousOn_const), hnot_mild⟩

end Witnesses

end TauCeti.Semigroups
