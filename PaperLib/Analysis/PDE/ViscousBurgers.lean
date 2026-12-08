module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# One-Dimensional Viscous Burgers Equation, Cole–Hopf Transformation, and Sine-Basis Triads

This module develops the one-dimensional viscous Burgers equation
$\partial_t u - \nu \partial_{xx} u + u \partial_x u = 0$, the general Cole–Hopf transformation
$u = -2 \nu \partial_x \varphi / \varphi$ reducing it to the linear one-dimensional heat equation,
Wood's exact smooth Dirichlet solution on $[0, 1] \times [0, \infty)$, and the $L^2([0, 1])$,
$H^1([0, 1])$, and convective triad calculus of the normalized one-dimensional Dirichlet sine basis
$\varphi_k(x) = \sqrt{2} \sin((k + 1)\pi x)$.

## Main declarations

* `TauCeti.PDE.viscousBurgersResidual`, `TauCeti.PDE.viscousBurgersSpatialOp`,
  `TauCeti.PDE.viscousBurgersResidual_eq_zero_iff`: pointwise residual and spatial operator of the
  one-dimensional viscous Burgers equation.
* `TauCeti.PDE.IsClassicalViscousBurgersOn`, `TauCeti.PDE.IsDirichletViscousBurgersOn`: classical
  and homogeneous Dirichlet solution predicates on space-time domains, with time monotonicity and
  active/negative witnesses.
* `TauCeti.PDE.coleHopfTransform`, `TauCeti.PDE.viscousBurgersResidual_coleHopfTransform_eq`,
  `TauCeti.PDE.viscousBurgersResidual_coleHopfTransform_eq_zero`,
  `TauCeti.PDE.isClassicalViscousBurgersOn_coleHopfTransform`: pointwise derivative formulas, exact
  residual factorization, and pointwise/domain Cole–Hopf theorems.
* `TauCeti.PDE.woodHeatPotential`, `TauCeti.PDE.woodBurgersSol`, `TauCeti.PDE.woodBurgersSol_eq`,
  `TauCeti.PDE.contDiff_woodHeatPotential`, `TauCeti.PDE.contDiff_woodBurgersSol_space`,
  `TauCeti.PDE.contDiff_woodBurgersSol_time`,
  `TauCeti.PDE.isDirichletViscousBurgersOn_woodBurgersSol`: Wood's exact smooth positive-viscosity
  Dirichlet Burgers solution on $[0, 1] \times [0, \infty)$ and its non-vacuity witness.
* `PaperLib.PDE.ViscousBurgers.dirichletSineMode`,
  `PaperLib.PDE.ViscousBurgers.hasDerivAt_dirichletSineMode`,
  `PaperLib.PDE.ViscousBurgers.deriv_deriv_dirichletSineMode`,
  `PaperLib.PDE.ViscousBurgers.integral_dirichletSineMode_mul`,
  `PaperLib.PDE.ViscousBurgers.integral_deriv_dirichletSineMode_mul`: one-dimensional Dirichlet
  sine eigenmodes on $[0, 1]$, their exact $L^2$ orthonormality, and their $H^1$ stiffness
  orthogonality.
* `TauCeti.PDE.integral_convective_ibp`, `TauCeti.PDE.integral_mul_deriv_self_eq_zero`,
  `PaperLib.PDE.ViscousBurgers.integral_dirichletSineMode_mul_deriv_mul`,
  `PaperLib.PDE.ViscousBurgers.integral_dirichletSineMode_zero_mul_deriv_zero_mul_one`,
  `PaperLib.PDE.ViscousBurgers.integral_dirichletSineMode_one_mul_deriv_zero_mul_zero`,
  `PaperLib.PDE.ViscousBurgers.integral_dirichletSineMode_zero_mul_deriv_one_mul_zero`:
  convective integration by parts, cubic self-cancellation on $C^1([0, 1])$ Dirichlet fields,
  the general sine-basis triad selection rule, and exact nonzero multiscale triad evaluations
  for the first two modes.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter Set Topology
open scoped Real

/-! ### 1D viscous Burgers PDE and spatial operator -/

section ViscousBurgersPDE

/-- Pointwise residual $\partial_t u(x, t) - \nu \partial_{xx} u(x, t) + u(x, t) \partial_x u(x, t)$
of the one-dimensional viscous Burgers equation with viscosity $\nu \in \mathbb{R}$. -/
def viscousBurgersResidual (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t - ν * deriv (deriv (fun y ↦ u y t)) x +
    u x t * deriv (fun y ↦ u y t) x

/-- Definitional expansion of `TauCeti.PDE.viscousBurgersResidual`. -/
theorem viscousBurgersResidual_def (ν : ℝ) (u : ℝ → ℝ → ℝ) :
    viscousBurgersResidual ν u = fun x t ↦
      deriv (fun s ↦ u x s) t - ν * deriv (deriv (fun y ↦ u y t)) x +
        u x t * deriv (fun y ↦ u y t) x := rfl

/-- Pointwise evaluation of `TauCeti.PDE.viscousBurgersResidual`. -/
@[simp, grind =]
theorem viscousBurgersResidual_apply (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    viscousBurgersResidual ν u x t =
      deriv (fun s ↦ u x s) t - ν * deriv (deriv (fun y ↦ u y t)) x +
        u x t * deriv (fun y ↦ u y t) x := rfl

/-- Spatial operator $\nu w''(x) - w(x) w'(x)$ of the one-dimensional viscous Burgers equation. -/
def viscousBurgersSpatialOp (ν : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ν * deriv (deriv w) x - w x * deriv w x

/-- Definitional expansion of `TauCeti.PDE.viscousBurgersSpatialOp`. -/
theorem viscousBurgersSpatialOp_def (ν : ℝ) (w : ℝ → ℝ) :
    viscousBurgersSpatialOp ν w = fun x ↦ ν * deriv (deriv w) x - w x * deriv w x := rfl

/-- Pointwise evaluation of `TauCeti.PDE.viscousBurgersSpatialOp`. -/
@[simp, grind =]
theorem viscousBurgersSpatialOp_apply (ν : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    viscousBurgersSpatialOp ν w x = ν * deriv (deriv w) x - w x * deriv w x := rfl

/-- The viscous Burgers residual vanishes at $(x, t)$ if and only if the time derivative equals
the viscous Burgers spatial operator $\nu \partial_{xx} u - u \partial_x u$. -/
@[grind =]
theorem viscousBurgersResidual_eq_zero_iff (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    viscousBurgersResidual ν u x t = 0 ↔
      deriv (fun s ↦ u x s) t = viscousBurgersSpatialOp ν (fun y ↦ u y t) x := by
  rw [viscousBurgersResidual_apply, viscousBurgersSpatialOp_apply]
  constructor <;> intro h <;> linarith

/-- Every constant space-time function has vanishing viscous Burgers residual. -/
theorem viscousBurgersResidual_const (ν c x t : ℝ) :
    viscousBurgersResidual ν (fun _ _ ↦ c) x t = 0 := by simp

/-- Every constant spatial profile lies in the kernel of `TauCeti.PDE.viscousBurgersSpatialOp`. -/
theorem viscousBurgersSpatialOp_const (ν c x : ℝ) :
    viscousBurgersSpatialOp ν (fun _ ↦ c) x = 0 := by simp

/-- A space-time function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a classical solution
of the one-dimensional viscous Burgers equation on $\Omega \times I$ if $\nu > 0$, the slices
$y \mapsto u(y, t)$, $y \mapsto \partial_y u(y, t)$, and $s \mapsto u(x, s)$ are differentiable at
every $(x, t) \in \Omega \times I$, and the pointwise residual vanishes throughout
$\Omega \times I$. -/
def IsClassicalViscousBurgersOn (ν : ℝ) (u : ℝ → ℝ → ℝ) (Ω I : Set ℝ) : Prop :=
  0 < ν ∧
    ∀ x ∈ Ω, ∀ t ∈ I,
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        viscousBurgersResidual ν u x t = 0

/-- Characterization of `TauCeti.PDE.IsClassicalViscousBurgersOn`. -/
@[grind =]
theorem isClassicalViscousBurgersOn_iff {ν : ℝ} {u : ℝ → ℝ → ℝ} {Ω I : Set ℝ} :
    IsClassicalViscousBurgersOn ν u Ω I ↔
      0 < ν ∧
        ∀ x ∈ Ω, ∀ t ∈ I,
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
            DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
            DifferentiableAt ℝ (fun s ↦ u x s) t ∧
            viscousBurgersResidual ν u x t = 0 := Iff.rfl

/-- Evolution-form equation $\partial_t u = \nu \partial_{xx} u - u \partial_x u$ for a classical
viscous Burgers solution. -/
theorem IsClassicalViscousBurgersOn.deriv_time_eq_spatialOp {ν : ℝ} {u : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    (hu : IsClassicalViscousBurgersOn ν u Ω I) {x t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    deriv (fun s ↦ u x s) t = viscousBurgersSpatialOp ν (fun y ↦ u y t) x :=
  (viscousBurgersResidual_eq_zero_iff ν u x t).mp (hu.2 x hx t ht).2.2.2

/-- Space-time monotonicity of `TauCeti.PDE.IsClassicalViscousBurgersOn`. -/
theorem IsClassicalViscousBurgersOn.mono {ν : ℝ} {u : ℝ → ℝ → ℝ} {Ω₁ Ω₂ I₁ I₂ : Set ℝ}
    (hu : IsClassicalViscousBurgersOn ν u Ω₂ I₂) (hΩ : Ω₁ ⊆ Ω₂) (hI : I₁ ⊆ I₂) :
    IsClassicalViscousBurgersOn ν u Ω₁ I₁ :=
  ⟨hu.1, fun x hx t ht ↦ hu.2 x (hΩ hx) t (hI ht)⟩

/-- Temporal monotonicity of `TauCeti.PDE.IsClassicalViscousBurgersOn`. -/
theorem IsClassicalViscousBurgersOn.mono_time {ν : ℝ} {u : ℝ → ℝ → ℝ} {Ω I₁ I₂ : Set ℝ}
    (hu : IsClassicalViscousBurgersOn ν u Ω I₂) (hI : I₁ ⊆ I₂) :
    IsClassicalViscousBurgersOn ν u Ω I₁ :=
  hu.mono Subset.rfl hI

/-- Every constant function is a classical viscous Burgers solution for any positive viscosity. -/
theorem isClassicalViscousBurgersOn_const {ν : ℝ} (hν : 0 < ν) (c : ℝ) (Ω I : Set ℝ) :
    IsClassicalViscousBurgersOn ν (fun _ _ ↦ c) Ω I := by
  refine ⟨hν, fun _ _ _ _ ↦ ⟨differentiableAt_const c, ?_, differentiableAt_const c, by simp⟩⟩
  have h0 : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
  rw [h0]
  exact differentiableAt_const 0

/-- Non-tautology witness for `TauCeti.PDE.IsClassicalViscousBurgersOn`: the linear profile
$u(x, t) = x$ fails the viscous Burgers equation whenever $\Omega$ contains a nonzero point and $I$
is nonempty. -/
theorem not_isClassicalViscousBurgersOn_id_space {ν : ℝ} {Ω I : Set ℝ}
    {x₀ t₀ : ℝ} (hx₀ : x₀ ∈ Ω) (hx₀_ne : x₀ ≠ 0) (ht₀ : t₀ ∈ I) :
    ¬ IsClassicalViscousBurgersOn ν (fun x _ ↦ x) Ω I := by
  intro h
  have hres := (h.2 x₀ hx₀ t₀ ht₀).2.2.2
  rw [viscousBurgersResidual_apply, deriv_id''] at hres
  simp only [deriv_const, mul_zero, sub_zero, zero_add, mul_one] at hres
  exact hx₀_ne hres

/-- A space-time function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a classical
homogeneous Dirichlet solution of the one-dimensional viscous Burgers equation on $[0, 1] \times I$
if it satisfies the PDE classically on $(0, 1) \times I$, is spatially continuous on $[0, 1]$ for
each $t \in I$, and satisfies $u(0, t) = u(1, t) = 0$ for every $t \in I$. -/
def IsDirichletViscousBurgersOn (ν : ℝ) (u : ℝ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsClassicalViscousBurgersOn ν u (Set.Ioo 0 1) I ∧
    (∀ t ∈ I, ContinuousOn (fun y ↦ u y t) (Set.Icc 0 1)) ∧
    ∀ t ∈ I, u 0 t = 0 ∧ u 1 t = 0

/-- Characterization of `TauCeti.PDE.IsDirichletViscousBurgersOn`. -/
@[grind =]
theorem isDirichletViscousBurgersOn_iff {ν : ℝ} {u : ℝ → ℝ → ℝ} {I : Set ℝ} :
    IsDirichletViscousBurgersOn ν u I ↔
      IsClassicalViscousBurgersOn ν u (Set.Ioo 0 1) I ∧
        (∀ t ∈ I, ContinuousOn (fun y ↦ u y t) (Set.Icc 0 1)) ∧
        ∀ t ∈ I, u 0 t = 0 ∧ u 1 t = 0 := Iff.rfl

/-- Temporal monotonicity of `TauCeti.PDE.IsDirichletViscousBurgersOn`. -/
theorem IsDirichletViscousBurgersOn.mono_time {ν : ℝ} {u : ℝ → ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hu : IsDirichletViscousBurgersOn ν u I₂) (hI : I₁ ⊆ I₂) :
    IsDirichletViscousBurgersOn ν u I₁ :=
  ⟨hu.1.mono_time hI, fun t ht ↦ hu.2.1 t (hI ht), fun t ht ↦ hu.2.2 t (hI ht)⟩

/-- The identically zero field is a Dirichlet viscous Burgers solution for any $\nu > 0$. -/
theorem isDirichletViscousBurgersOn_zero {ν : ℝ} (hν : 0 < ν) (I : Set ℝ) :
    IsDirichletViscousBurgersOn ν (fun _ _ ↦ 0) I :=
  ⟨isClassicalViscousBurgersOn_const hν 0 (Set.Ioo 0 1) I,
    fun _ _ ↦ continuousOn_const, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Non-tautology witness for `TauCeti.PDE.IsDirichletViscousBurgersOn`: the nonzero constant
function $u \equiv 1$ violates the homogeneous Dirichlet boundary condition whenever $I$ is
nonempty. -/
theorem not_isDirichletViscousBurgersOn_const_one {ν : ℝ} {I : Set ℝ} (hI : I.Nonempty) :
    ¬ IsDirichletViscousBurgersOn ν (fun _ _ ↦ 1) I := by
  intro h
  obtain ⟨t, ht⟩ := hI
  exact one_ne_zero (h.2.2 t ht).1

end ViscousBurgersPDE

/-! ### General Cole–Hopf transformation -/

section ColeHopf

/-- The Cole–Hopf transformation $u(x, t) = -2 \nu \, \partial_x \varphi(x, t) / \varphi(x, t)$
mapping nonvanishing solutions $\varphi$ of the one-dimensional heat equation
$\partial_t \varphi = \nu \partial_{xx} \varphi$ to solutions of the viscous Burgers equation. -/
def coleHopfTransform (ν : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -2 * ν * deriv (fun y ↦ φ y t) x / φ x t

/-- Definitional expansion of `TauCeti.PDE.coleHopfTransform`. -/
theorem coleHopfTransform_def (ν : ℝ) (φ : ℝ → ℝ → ℝ) :
    coleHopfTransform ν φ = fun x t ↦ -2 * ν * deriv (fun y ↦ φ y t) x / φ x t := rfl

/-- Pointwise evaluation of `TauCeti.PDE.coleHopfTransform`. -/
@[grind =]
theorem coleHopfTransform_apply (ν : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    coleHopfTransform ν φ x t = -2 * ν * deriv (fun y ↦ φ y t) x / φ x t := rfl

/-- Scale invariance of `TauCeti.PDE.coleHopfTransform` under nonzero scalar rescaling. -/
theorem coleHopfTransform_const_mul {c : ℝ} (hc : c ≠ 0) (ν : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    coleHopfTransform ν (fun y s ↦ c * φ y s) x t = coleHopfTransform ν φ x t := by
  rw [coleHopfTransform_apply, coleHopfTransform_apply, deriv_const_mul_field]
  field_simp [hc]

/-- Pointwise temporal derivative of `TauCeti.PDE.coleHopfTransform`. -/
theorem hasDerivAt_coleHopfTransform_time {ν : ℝ} {φ : ℝ → ℝ → ℝ} {x t φt φxt : ℝ}
    (hφ_ne : φ x t ≠ 0) (hφ_t : HasDerivAt (fun s ↦ φ x s) φt t)
    (hφ_xt : HasDerivAt (fun s ↦ deriv (fun y ↦ φ y s) x) φxt t) :
    HasDerivAt (fun s ↦ coleHopfTransform ν φ x s)
      (-2 * ν * (φxt * φ x t - deriv (fun y ↦ φ y t) x * φt) / (φ x t) ^ 2) t :=
  ((hφ_xt.const_mul (-2 * ν)).div hφ_t hφ_ne).congr_deriv (by ring)

/-- Pointwise first spatial derivative of `TauCeti.PDE.coleHopfTransform`. -/
theorem hasDerivAt_coleHopfTransform_space {ν : ℝ} {φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hφ_ne : φ x t ≠ 0) (hφ_x : DifferentiableAt ℝ (fun y ↦ φ y t) x)
    (hφ_xx : DifferentiableAt ℝ (deriv (fun y ↦ φ y t)) x) :
    HasDerivAt (fun y ↦ coleHopfTransform ν φ y t)
      (-2 * ν * (deriv (deriv (fun y ↦ φ y t)) x * φ x t -
        (deriv (fun y ↦ φ y t) x) ^ 2) / (φ x t) ^ 2) x :=
  ((hφ_xx.hasDerivAt.const_mul (-2 * ν)).div hφ_x.hasDerivAt hφ_ne).congr_deriv (by ring)

/-- Pointwise second spatial derivative of `TauCeti.PDE.coleHopfTransform`. -/
theorem hasDerivAt_deriv_coleHopfTransform_space {ν : ℝ} {φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hφ_ne : ∀ᶠ y in 𝓝 x, φ y t ≠ 0)
    (hφ_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y)
    (hφ_xx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv (fun z ↦ φ z t)) y)
    (hφ_xxx : DifferentiableAt ℝ (deriv (deriv (fun z ↦ φ z t))) x) :
    HasDerivAt (deriv (fun y ↦ coleHopfTransform ν φ y t))
      (-2 * ν * (deriv (deriv (deriv (fun y ↦ φ y t))) x * (φ x t) ^ 2 -
        3 * deriv (fun y ↦ φ y t) x * deriv (deriv (fun y ↦ φ y t)) x * φ x t +
        2 * (deriv (fun y ↦ φ y t) x) ^ 3) / (φ x t) ^ 3) x := by
  have heq : deriv (fun y ↦ coleHopfTransform ν φ y t) =ᶠ[𝓝 x]
      fun y ↦ -2 * ν * (deriv (deriv (fun z ↦ φ z t)) y * φ y t -
        (deriv (fun z ↦ φ z t) y) ^ 2) / (φ y t) ^ 2 := by
    filter_upwards [hφ_ne, hφ_x, hφ_xx] with y hy_ne hy_x hy_xx
    exact (hasDerivAt_coleHopfTransform_space hy_ne hy_x hy_xx).deriv
  have hφ_ne₀ : φ x t ≠ 0 := hφ_ne.self_of_nhds
  have hφ_x₀ := hφ_x.self_of_nhds
  have hφ_xx₀ := hφ_xx.self_of_nhds
  have h1 := hφ_xxx.hasDerivAt.mul hφ_x₀.hasDerivAt
  have h2 : HasDerivAt (fun y ↦ (deriv (fun z ↦ φ z t) y) ^ 2)
      (2 * deriv (fun z ↦ φ z t) x * deriv (deriv (fun z ↦ φ z t)) x) x := by
    have hsq : (fun y ↦ (deriv (fun z ↦ φ z t) y) ^ 2) =
        fun y ↦ deriv (fun z ↦ φ z t) y * deriv (fun z ↦ φ z t) y := funext fun _ ↦ sq _
    rw [hsq]
    exact (hφ_xx₀.hasDerivAt.mul hφ_xx₀.hasDerivAt).congr_deriv (by ring)
  have hnum := (h1.sub h2).const_mul (-2 * ν)
  have hden : HasDerivAt (fun y ↦ (φ y t) ^ 2) (2 * φ x t * deriv (fun z ↦ φ z t) x) x := by
    have hsq : (fun y ↦ (φ y t) ^ 2) = fun y ↦ φ y t * φ y t := funext fun _ ↦ sq _
    rw [hsq]
    exact (hφ_x₀.hasDerivAt.mul hφ_x₀.hasDerivAt).congr_deriv (by ring)
  refine ((hnum.div hden (pow_ne_zero 2 hφ_ne₀)).congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  field_simp [hφ_ne₀]
  ring

/-- Exact pointwise algebraic factorization of the viscous Burgers residual of a Cole–Hopf field
$u = -2\nu \partial_x \varphi / \varphi$ in terms of the heat-equation residual
$\partial_t \varphi - \nu \partial_{xx} \varphi$ and its spatial derivative
$\partial_t \partial_x \varphi - \nu \partial_{xxx} \varphi$. -/
theorem viscousBurgersResidual_coleHopfTransform_eq {ν : ℝ} {φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hφ_ne : ∀ᶠ y in 𝓝 x, φ y t ≠ 0)
    (hφ_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y)
    (hφ_xx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv (fun z ↦ φ z t)) y)
    (hφ_xxx : DifferentiableAt ℝ (deriv (deriv (fun z ↦ φ z t))) x)
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ x s) t)
    (hφ_xt : DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ φ y s) x) t) :
    viscousBurgersResidual ν (coleHopfTransform ν φ) x t =
      -2 * ν *
        ((deriv (fun s ↦ deriv (fun y ↦ φ y s) x) t -
            ν * deriv (deriv (deriv (fun y ↦ φ y t))) x) * φ x t -
          deriv (fun y ↦ φ y t) x *
            (deriv (fun s ↦ φ x s) t - ν * deriv (deriv (fun y ↦ φ y t)) x)) /
        (φ x t) ^ 2 := by
  have hφ_ne₀ : φ x t ≠ 0 := hφ_ne.self_of_nhds
  have hut := (hasDerivAt_coleHopfTransform_time (ν := ν) hφ_ne₀ hφ_t.hasDerivAt
    hφ_xt.hasDerivAt).deriv
  have hux := (hasDerivAt_coleHopfTransform_space (ν := ν) hφ_ne₀ hφ_x.self_of_nhds
    hφ_xx.self_of_nhds).deriv
  have huxx := (hasDerivAt_deriv_coleHopfTransform_space (ν := ν) hφ_ne hφ_x hφ_xx hφ_xxx).deriv
  rw [viscousBurgersResidual_apply, hut, hux, huxx, coleHopfTransform_apply]
  field_simp [hφ_ne₀]
  ring

/-- **Pointwise Cole–Hopf theorem**: if $\varphi$ is nonvanishing and smooth near $x$ at time $t$,
solves the one-dimensional heat equation $\partial_t \varphi = \nu \partial_{xx} \varphi$ near $x$,
and satisfies mixed-partial symmetry
$\partial_t \partial_x \varphi(x, t) = \partial_x \partial_t \varphi(x, t)$, then
$u = -2\nu \partial_x \varphi / \varphi$ has vanishing viscous Burgers residual at $(x, t)$. -/
theorem viscousBurgersResidual_coleHopfTransform_eq_zero {ν : ℝ} {φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hφ_ne : ∀ᶠ y in 𝓝 x, φ y t ≠ 0)
    (hφ_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y)
    (hφ_xx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv (fun z ↦ φ z t)) y)
    (hφ_xxx : DifferentiableAt ℝ (deriv (deriv (fun z ↦ φ z t))) x)
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ x s) t)
    (hφ_xt : DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ φ y s) x) t)
    (hheat : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ φ y s) t = ν * deriv (deriv (fun z ↦ φ z t)) y)
    (hcomm : deriv (fun s ↦ deriv (fun y ↦ φ y s) x) t =
      deriv (fun y ↦ deriv (fun s ↦ φ y s) t) x) :
    viscousBurgersResidual ν (coleHopfTransform ν φ) x t = 0 := by
  rw [viscousBurgersResidual_coleHopfTransform_eq hφ_ne hφ_x hφ_xx hφ_xxx hφ_t hφ_xt]
  have hheat₀ := hheat.self_of_nhds
  have hheat_eq : (fun y ↦ deriv (fun s ↦ φ y s) t) =ᶠ[𝓝 x]
      fun y ↦ ν * deriv (deriv (fun z ↦ φ z t)) y := hheat
  have hheat_x : deriv (fun y ↦ deriv (fun s ↦ φ y s) t) x =
      ν * deriv (deriv (deriv (fun z ↦ φ z t))) x := by
    rw [hheat_eq.deriv_eq, deriv_const_mul ν hφ_xxx]
  rw [hcomm, hheat_x, hheat₀]
  ring

/-- **Domain Cole–Hopf theorem**: on any open spatial domain $\Omega$ and time set $I$, a
nonvanishing smooth solution $\varphi$ of the heat equation
$\partial_t \varphi = \nu \partial_{xx} \varphi$ with $\nu > 0$ and commuting mixed derivatives
induces a classical viscous Burgers solution `TauCeti.PDE.coleHopfTransform ν φ` on
$\Omega \times I$. -/
theorem isClassicalViscousBurgersOn_coleHopfTransform {ν : ℝ} {φ : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    (hν : 0 < ν) (hΩ : IsOpen Ω)
    (hφ_ne : ∀ x ∈ Ω, ∀ t ∈ I, φ x t ≠ 0)
    (hφ_x : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun z ↦ φ z t) x)
    (hφ_xx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (deriv (fun z ↦ φ z t)) x)
    (hφ_xxx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (deriv (deriv (fun z ↦ φ z t))) x)
    (hφ_t : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ φ x s) t)
    (hφ_xt : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ φ y s) x) t)
    (hheat : ∀ x ∈ Ω, ∀ t ∈ I, deriv (fun s ↦ φ x s) t = ν * deriv (deriv (fun z ↦ φ z t)) x)
    (hcomm : ∀ x ∈ Ω, ∀ t ∈ I,
      deriv (fun s ↦ deriv (fun y ↦ φ y s) x) t = deriv (fun y ↦ deriv (fun s ↦ φ y s) t) x) :
    IsClassicalViscousBurgersOn ν (coleHopfTransform ν φ) Ω I := by
  refine ⟨hν, fun x hx t ht ↦ ?_⟩
  have hmem : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  have hne_nhds : ∀ᶠ y in 𝓝 x, φ y t ≠ 0 :=
    Filter.mem_of_superset hmem fun y hy ↦ hφ_ne y hy t ht
  have hx_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y :=
    Filter.mem_of_superset hmem fun y hy ↦ hφ_x y hy t ht
  have hxx_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv (fun z ↦ φ z t)) y :=
    Filter.mem_of_superset hmem fun y hy ↦ hφ_xx y hy t ht
  have hheat_nhds : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ φ y s) t = ν * deriv (deriv (fun z ↦ φ z t)) y :=
    Filter.mem_of_superset hmem fun y hy ↦ hheat y hy t ht
  exact
    ⟨(hasDerivAt_coleHopfTransform_space (ν := ν) (hφ_ne x hx t ht) (hφ_x x hx t ht)
        (hφ_xx x hx t ht)).differentiableAt,
     (hasDerivAt_deriv_coleHopfTransform_space (ν := ν) hne_nhds hx_nhds hxx_nhds
        (hφ_xxx x hx t ht)).differentiableAt,
     (hasDerivAt_coleHopfTransform_time (ν := ν) (hφ_ne x hx t ht) (hφ_t x hx t ht).hasDerivAt
        (hφ_xt x hx t ht).hasDerivAt).differentiableAt,
     viscousBurgersResidual_coleHopfTransform_eq_zero hne_nhds hx_nhds hxx_nhds
        (hφ_xxx x hx t ht) (hφ_t x hx t ht) (hφ_xt x hx t ht) hheat_nhds (hcomm x hx t ht)⟩

end ColeHopf

/-! ### Wood's exact smooth Dirichlet solution on `[0, 1] × [0, ∞)` -/

section WoodSolution

/-- Wood's heat-equation potential $\varphi_{\alpha, \nu}(x, t) =
\alpha + e^{-\nu \pi^2 t} \cos(\pi x)$, which is strictly positive on
$\mathbb{R} \times [0, \infty)$ whenever $\alpha > 1$ and $\nu \ge 0$. -/
def woodHeatPotential (α ν : ℝ) (x t : ℝ) : ℝ :=
  α + Real.exp (-ν * Real.pi ^ 2 * t) * Real.cos (Real.pi * x)

/-- Definitional expansion of `TauCeti.PDE.woodHeatPotential`. -/
theorem woodHeatPotential_def (α ν : ℝ) :
    woodHeatPotential α ν = fun x t ↦
      α + Real.exp (-ν * Real.pi ^ 2 * t) * Real.cos (Real.pi * x) := rfl

/-- Pointwise evaluation of `TauCeti.PDE.woodHeatPotential`. -/
@[grind =]
theorem woodHeatPotential_apply (α ν x t : ℝ) :
    woodHeatPotential α ν x t =
      α + Real.exp (-ν * Real.pi ^ 2 * t) * Real.cos (Real.pi * x) := rfl

/-- Wood's exact smooth Dirichlet solution of the one-dimensional viscous Burgers equation on
$[0, 1] \times [0, \infty)$, defined via the Cole–Hopf transformation of
`TauCeti.PDE.woodHeatPotential`. -/
def woodBurgersSol (α ν : ℝ) (x t : ℝ) : ℝ :=
  coleHopfTransform ν (woodHeatPotential α ν) x t

/-- Definitional expansion of `TauCeti.PDE.woodBurgersSol`. -/
theorem woodBurgersSol_def (α ν : ℝ) :
    woodBurgersSol α ν = fun x t ↦ coleHopfTransform ν (woodHeatPotential α ν) x t := rfl

/-- Pointwise evaluation of `TauCeti.PDE.woodBurgersSol`. -/
@[grind =]
theorem woodBurgersSol_apply (α ν x t : ℝ) :
    woodBurgersSol α ν x t = coleHopfTransform ν (woodHeatPotential α ν) x t := rfl

/-- Uniform lower bound $\alpha - 1 \le \varphi_{\alpha, \nu}(x, t)$ for $\nu \ge 0$ and
$t \ge 0$. -/
theorem sub_one_le_woodHeatPotential {α ν x t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    α - 1 ≤ woodHeatPotential α ν x t := by
  rw [woodHeatPotential_apply]
  have hexp_pos : 0 ≤ Real.exp (-ν * Real.pi ^ 2 * t) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-ν * Real.pi ^ 2 * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : 0 ≤ ν * Real.pi ^ 2 * t := mul_nonneg (mul_nonneg hν (sq_nonneg Real.pi)) ht
    linarith
  have hcos : -1 ≤ Real.cos (Real.pi * x) := Real.neg_one_le_cos _
  nlinarith

/-- Strict positivity of `TauCeti.PDE.woodHeatPotential` for $\alpha > 1$, $\nu \ge 0$, and
$t \ge 0$. -/
theorem woodHeatPotential_pos {α ν x t : ℝ} (hα : 1 < α) (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    0 < woodHeatPotential α ν x t :=
  lt_of_lt_of_le (sub_pos.mpr hα) (sub_one_le_woodHeatPotential hν ht)

/-- Nonvanishing of `TauCeti.PDE.woodHeatPotential` for $\alpha > 1$, $\nu \ge 0$, and
$t \ge 0$. -/
theorem woodHeatPotential_ne_zero {α ν x t : ℝ} (hα : 1 < α) (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    woodHeatPotential α ν x t ≠ 0 :=
  (woodHeatPotential_pos hα hν ht).ne'

/-- Global joint $C^\infty$ smoothness of `TauCeti.PDE.woodHeatPotential` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_woodHeatPotential (α ν : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ woodHeatPotential α ν p.1 p.2) :=
  contDiff_const.add
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)))

private lemma hasDerivAt_cos_freq (ω x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (ω * y)) (-ω * Real.sin (ω * x)) x :=
  ((Real.hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring)

private lemma hasDerivAt_sin_freq (ω x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sin (ω * y)) (ω * Real.cos (ω * x)) x :=
  ((Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring)

private lemma hasDerivAt_exp_wood (ν t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-ν * Real.pi ^ 2 * s))
      (-ν * Real.pi ^ 2 * Real.exp (-ν * Real.pi ^ 2 * t)) t :=
  ((Real.hasDerivAt_exp (-ν * Real.pi ^ 2 * t)).comp t
    ((hasDerivAt_id t).const_mul (-ν * Real.pi ^ 2))).congr_deriv (by ring)

/-- First spatial derivative of `TauCeti.PDE.woodHeatPotential`. -/
theorem hasDerivAt_woodHeatPotential_space (α ν x t : ℝ) :
    HasDerivAt (fun y ↦ woodHeatPotential α ν y t)
      (-Real.pi * Real.exp (-ν * Real.pi ^ 2 * t) * Real.sin (Real.pi * x)) x :=
  (((hasDerivAt_cos_freq Real.pi x).const_mul (Real.exp (-ν * Real.pi ^ 2 * t))).const_add α
    ).congr_deriv (by ring)

private lemma hasDerivAt_deriv_woodHeatPotential_space (α ν x t : ℝ) :
    HasDerivAt (deriv (fun y ↦ woodHeatPotential α ν y t))
      (-Real.pi ^ 2 * Real.exp (-ν * Real.pi ^ 2 * t) * Real.cos (Real.pi * x)) x := by
  have heq : deriv (fun y ↦ woodHeatPotential α ν y t) =
      fun y ↦ -Real.pi * Real.exp (-ν * Real.pi ^ 2 * t) * Real.sin (Real.pi * y) :=
    funext fun y ↦ (hasDerivAt_woodHeatPotential_space α ν y t).deriv
  rw [heq]
  exact ((hasDerivAt_sin_freq Real.pi x).const_mul
    (-Real.pi * Real.exp (-ν * Real.pi ^ 2 * t))).congr_deriv (by ring)

private lemma hasDerivAt_deriv_deriv_woodHeatPotential_space (α ν x t : ℝ) :
    HasDerivAt (deriv (deriv (fun y ↦ woodHeatPotential α ν y t)))
      (Real.pi ^ 3 * Real.exp (-ν * Real.pi ^ 2 * t) * Real.sin (Real.pi * x)) x := by
  have heq : deriv (deriv (fun y ↦ woodHeatPotential α ν y t)) =
      fun y ↦ -Real.pi ^ 2 * Real.exp (-ν * Real.pi ^ 2 * t) * Real.cos (Real.pi * y) :=
    funext fun y ↦ (hasDerivAt_deriv_woodHeatPotential_space α ν y t).deriv
  rw [heq]
  exact ((hasDerivAt_cos_freq Real.pi x).const_mul
    (-Real.pi ^ 2 * Real.exp (-ν * Real.pi ^ 2 * t))).congr_deriv (by ring)

/-- Temporal derivative of `TauCeti.PDE.woodHeatPotential`. -/
theorem hasDerivAt_woodHeatPotential_time (α ν x t : ℝ) :
    HasDerivAt (fun s ↦ woodHeatPotential α ν x s)
      (-ν * Real.pi ^ 2 * Real.exp (-ν * Real.pi ^ 2 * t) * Real.cos (Real.pi * x)) t :=
  (((hasDerivAt_exp_wood ν t).mul_const (Real.cos (Real.pi * x))).const_add α).congr_deriv
    (by ring)

/-- `TauCeti.PDE.woodHeatPotential` solves the one-dimensional heat equation
$\partial_t \varphi = \nu \partial_{xx} \varphi$ everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem woodHeatPotential_heat_eq (α ν x t : ℝ) :
    deriv (fun s ↦ woodHeatPotential α ν x s) t =
      ν * deriv (deriv (fun y ↦ woodHeatPotential α ν y t)) x := by
  rw [(hasDerivAt_woodHeatPotential_time α ν x t).deriv,
    (hasDerivAt_deriv_woodHeatPotential_space α ν x t).deriv]
  ring

private lemma hasDerivAt_deriv_space_woodHeatPotential_time (α ν x t : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun y ↦ woodHeatPotential α ν y s) x)
      (ν * Real.pi ^ 3 * Real.exp (-ν * Real.pi ^ 2 * t) * Real.sin (Real.pi * x)) t := by
  have heq : (fun s ↦ deriv (fun y ↦ woodHeatPotential α ν y s) x) =
      fun s ↦ -Real.pi * Real.exp (-ν * Real.pi ^ 2 * s) * Real.sin (Real.pi * x) :=
    funext fun s ↦ (hasDerivAt_woodHeatPotential_space α ν x s).deriv
  rw [heq]
  exact (((hasDerivAt_exp_wood ν t).const_mul (-Real.pi)).mul_const
    (Real.sin (Real.pi * x))).congr_deriv (by ring)

private lemma woodHeatPotential_mixed_deriv_eq (α ν x t : ℝ) :
    deriv (fun s ↦ deriv (fun y ↦ woodHeatPotential α ν y s) x) t =
      deriv (fun y ↦ deriv (fun s ↦ woodHeatPotential α ν y s) t) x := by
  rw [(hasDerivAt_deriv_space_woodHeatPotential_time α ν x t).deriv]
  have heq : (fun y ↦ deriv (fun s ↦ woodHeatPotential α ν y s) t) =
      fun y ↦ ν * deriv (deriv (fun z ↦ woodHeatPotential α ν z t)) y :=
    funext fun y ↦ woodHeatPotential_heat_eq α ν y t
  rw [heq,
    deriv_const_mul ν (hasDerivAt_deriv_deriv_woodHeatPotential_space α ν x t).differentiableAt,
    (hasDerivAt_deriv_deriv_woodHeatPotential_space α ν x t).deriv]
  ring

/-- Explicit closed-form formula for Wood's exact viscous Burgers solution:
$$u_{\alpha, \nu}(x, t) =
  \frac{2 \nu \pi e^{-\nu \pi^2 t} \sin(\pi x)}{\alpha + e^{-\nu \pi^2 t} \cos(\pi x)}.$$ -/
theorem woodBurgersSol_eq (α ν x t : ℝ) :
    woodBurgersSol α ν x t =
      2 * ν * Real.pi * Real.exp (-ν * Real.pi ^ 2 * t) * Real.sin (Real.pi * x) /
        woodHeatPotential α ν x t := by
  rw [woodBurgersSol_apply, coleHopfTransform_apply,
    (hasDerivAt_woodHeatPotential_space α ν x t).deriv]
  ring

/-- Left Dirichlet boundary vanishing $u_{\alpha, \nu}(0, t) = 0$ for Wood's Burgers solution. -/
@[simp]
theorem woodBurgersSol_zero_left (α ν t : ℝ) : woodBurgersSol α ν 0 t = 0 := by
  rw [woodBurgersSol_eq]; simp

/-- Right Dirichlet boundary vanishing $u_{\alpha, \nu}(1, t) = 0$ for Wood's Burgers solution. -/
@[simp]
theorem woodBurgersSol_one_left (α ν t : ℝ) : woodBurgersSol α ν 1 t = 0 := by
  rw [woodBurgersSol_eq]; simp

/-- Exact midpoint initial value $u_{\alpha, \nu}(1/2, 0) = 2 \nu \pi / \alpha$ of Wood's Burgers
solution. -/
theorem woodBurgersSol_half_zero (α ν : ℝ) :
    woodBurgersSol α ν (1 / 2) 0 = 2 * ν * Real.pi / α := by
  rw [woodBurgersSol_eq, woodHeatPotential_apply]
  have hpi : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  rw [hpi, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp

/-- Non-vacuity witness: Wood's Burgers solution is strictly nonzero at $(x, t) = (1/2, 0)$
whenever $\alpha > 1$ and $\nu > 0$. -/
theorem woodBurgersSol_half_zero_ne_zero {α ν : ℝ} (hα : 1 < α) (hν : 0 < ν) :
    woodBurgersSol α ν (1 / 2) 0 ≠ 0 := by
  rw [woodBurgersSol_half_zero]
  have hpos : 0 < 2 * ν * Real.pi / α := by positivity
  exact hpos.ne'

/-- Global spatial $C^\infty$ smoothness of `TauCeti.PDE.woodBurgersSol` at every time $t \ge 0$
when $\alpha > 1$ and $\nu \ge 0$. -/
theorem contDiff_woodBurgersSol_space {α ν t : ℝ} (hα : 1 < α) (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ woodBurgersSol α ν x t) := by
  have heq : (fun x ↦ woodBurgersSol α ν x t) =
      fun x ↦ (2 * ν * Real.pi * Real.exp (-ν * Real.pi ^ 2 * t) * Real.sin (Real.pi * x)) /
        woodHeatPotential α ν x t :=
    funext fun x ↦ woodBurgersSol_eq α ν x t
  rw [heq]
  exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).div
    ((contDiff_woodHeatPotential α ν).comp (contDiff_id.prodMk contDiff_const))
    fun _ ↦ woodHeatPotential_ne_zero hα hν ht

/-- Pointwise temporal $C^\infty$ smoothness of `TauCeti.PDE.woodBurgersSol` at every $t \ge 0$
when $\alpha > 1$ and $\nu \ge 0$. -/
theorem contDiffAt_woodBurgersSol_time {α ν x t : ℝ} (hα : 1 < α) (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun s ↦ woodBurgersSol α ν x s) t := by
  have heq : (fun s ↦ woodBurgersSol α ν x s) =
      fun s ↦ (2 * ν * Real.pi * Real.exp (-ν * Real.pi ^ 2 * s) * Real.sin (Real.pi * x)) /
        woodHeatPotential α ν x s :=
    funext fun s ↦ woodBurgersSol_eq α ν x s
  rw [heq]
  have hnum : ContDiff ℝ (⊤ : ℕ∞)
      (fun s ↦ 2 * ν * Real.pi * Real.exp (-ν * Real.pi ^ 2 * s) * Real.sin (Real.pi * x)) :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul
      contDiff_const
  exact hnum.contDiffAt.div
    ((contDiff_woodHeatPotential α ν).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    (woodHeatPotential_ne_zero hα hν ht)

/-- Temporal $C^\infty$ smoothness of `TauCeti.PDE.woodBurgersSol` on $[0, \infty)$ whenever
$\alpha > 1$ and $\nu \ge 0$. -/
theorem contDiff_woodBurgersSol_time {α ν x : ℝ} (hα : 1 < α) (hν : 0 ≤ ν) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ woodBurgersSol α ν x t) (Set.Ici 0) :=
  fun _ ht ↦ (contDiffAt_woodBurgersSol_time hα hν ht).contDiffWithinAt

/-- Wood's solution is a classical viscous Burgers solution on $\mathbb{R} \times I$ for every
$I \subseteq [0, \infty)$ when $\alpha > 1$ and $\nu > 0$. -/
theorem isClassicalViscousBurgersOn_woodBurgersSol {α ν : ℝ} (hα : 1 < α) (hν : 0 < ν)
    {I : Set ℝ} (hI : I ⊆ Set.Ici 0) :
    IsClassicalViscousBurgersOn ν (woodBurgersSol α ν) Set.univ I :=
  isClassicalViscousBurgersOn_coleHopfTransform hν isOpen_univ
    (fun _ _ _ ht ↦ woodHeatPotential_ne_zero hα hν.le (hI ht))
    (fun x _ t _ ↦ (hasDerivAt_woodHeatPotential_space α ν x t).differentiableAt)
    (fun x _ t _ ↦ (hasDerivAt_deriv_woodHeatPotential_space α ν x t).differentiableAt)
    (fun x _ t _ ↦ (hasDerivAt_deriv_deriv_woodHeatPotential_space α ν x t).differentiableAt)
    (fun x _ t _ ↦ (hasDerivAt_woodHeatPotential_time α ν x t).differentiableAt)
    (fun x _ t _ ↦ (hasDerivAt_deriv_space_woodHeatPotential_time α ν x t).differentiableAt)
    (fun x _ t _ ↦ woodHeatPotential_heat_eq α ν x t)
    (fun x _ t _ ↦ woodHeatPotential_mixed_deriv_eq α ν x t)

/-- **Wood's exact smooth Dirichlet solution theorem**: for every $\alpha > 1$, $\nu > 0$, and time
domain $I \subseteq [0, \infty)$, `TauCeti.PDE.woodBurgersSol α ν` is a classical homogeneous
Dirichlet solution of the one-dimensional viscous Burgers equation on $[0, 1] \times I$. -/
theorem isDirichletViscousBurgersOn_woodBurgersSol {α ν : ℝ} (hα : 1 < α) (hν : 0 < ν)
    {I : Set ℝ} (hI : I ⊆ Set.Ici 0) :
    IsDirichletViscousBurgersOn ν (woodBurgersSol α ν) I :=
  ⟨(isClassicalViscousBurgersOn_woodBurgersSol hα hν hI).mono (Set.subset_univ _) Subset.rfl,
   fun _ ht ↦ (contDiff_woodBurgersSol_space hα hν.le (hI ht)).continuous.continuousOn,
   fun t _ ↦ ⟨woodBurgersSol_zero_left α ν t, woodBurgersSol_one_left α ν t⟩⟩

/-- Non-vacuity witness for `TauCeti.PDE.IsDirichletViscousBurgersOn`: for every $\nu > 0$ there
exists a nontrivial Dirichlet viscous Burgers solution on $[0, 1] \times [0, \infty)$. -/
theorem exists_nontrivial_isDirichletViscousBurgersOn {ν : ℝ} (hν : 0 < ν) :
    ∃ u : ℝ → ℝ → ℝ, IsDirichletViscousBurgersOn ν u (Set.Ici 0) ∧ u (1 / 2) 0 ≠ 0 :=
  ⟨woodBurgersSol 2 ν, isDirichletViscousBurgersOn_woodBurgersSol one_lt_two hν Subset.rfl,
    woodBurgersSol_half_zero_ne_zero one_lt_two hν⟩

end WoodSolution

/-! ### Convective integration by parts on `[0, 1]` -/

section ConvectiveIBP

/-- Convective three-factor integration by parts on $[0, 1]$: for $C^1([0, 1])$ functions $u, v, w$
whose triple product vanishes at $0$ and $1$,
$$\int_0^1 u' v w + \int_0^1 u v' w + \int_0^1 u v w' = 0.$$ -/
theorem integral_convective_ibp {u v w : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ u x)
    (hv : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ v x)
    (hw : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ w x)
    (hdu : ContinuousOn (deriv u) (Set.Icc 0 1))
    (hdv : ContinuousOn (deriv v) (Set.Icc 0 1))
    (hdw : ContinuousOn (deriv w) (Set.Icc 0 1))
    (h0 : u 0 * v 0 * w 0 = 0) (h1 : u 1 * v 1 * w 1 = 0) :
    (∫ x in (0 : ℝ)..1, deriv u x * v x * w x) +
      (∫ x in (0 : ℝ)..1, u x * deriv v x * w x) +
      (∫ x in (0 : ℝ)..1, u x * v x * deriv w x) = 0 := by
  have hu_c : ContinuousOn u (Set.Icc 0 1) := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hv_c : ContinuousOn v (Set.Icc 0 1) := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hw_c : ContinuousOn w (Set.Icc 0 1) := fun x hx ↦ (hw x hx).continuousAt.continuousWithinAt
  have hi1 : IntervalIntegrable (fun x ↦ deriv u x * v x * w x) MeasureTheory.volume 0 1 :=
    ((hdu.mul hv_c).mul hw_c).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x ↦ u x * deriv v x * w x) MeasureTheory.volume 0 1 :=
    ((hu_c.mul hdv).mul hw_c).intervalIntegrable_of_Icc zero_le_one
  have hi3 : IntervalIntegrable (fun x ↦ u x * v x * deriv w x) MeasureTheory.volume 0 1 :=
    ((hu_c.mul hv_c).mul hdw).intervalIntegrable_of_Icc zero_le_one
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ u y * v y * w y)
        (deriv u x * v x * w x + u x * deriv v x * w x + u x * v x * deriv w x) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact (((hu x hx).hasDerivAt.mul (hv x hx).hasDerivAt).mul (hw x hx).hasDerivAt).congr_deriv
      (by simp only [Pi.mul_apply]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hi1.add hi2).add hi3)
  rw [h1, h0, sub_self, intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2] at hftc
  exact hftc

/-- Convective energy self-cancellation on $C^1([0, 1])$ Dirichlet fields: if $u$ is differentiable
on $[0, 1]$ with continuous derivative on $[0, 1]$ and $u(0) = u(1) = 0$, then
$\int_0^1 u(x) u'(x) u(x)\,dx = 0$. -/
theorem integral_mul_deriv_self_eq_zero {u : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ u x)
    (hcont : ContinuousOn (deriv u) (Set.Icc 0 1))
    (h0 : u 0 = 0) (h1 : u 1 = 0) :
    ∫ x in (0 : ℝ)..1, u x * deriv u x * u x = 0 := by
  have hu_c : ContinuousOn u (Set.Icc 0 1) := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun x ↦ u x * deriv u x * u x) MeasureTheory.volume 0 1 :=
    ((hu_c.mul hcont).mul hu_c).intervalIntegrable_of_Icc zero_le_one
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ (u y) ^ 3 / 3) (u x * deriv u x * u x) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact (((hu x hx).hasDerivAt.pow 3).div_const (3 : ℝ)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h1, h0] at hftc
  simpa using hftc

end ConvectiveIBP

end TauCeti.PDE

/-! ### 1D Dirichlet sine modes on `[0, 1]` and Galerkin stiffness / convective triad calculus -/

namespace PaperLib.PDE.ViscousBurgers

open Filter Set Topology
open scoped Real

section DirichletSineModes

/-- The $L^2([0, 1])$-normalized one-dimensional Dirichlet sine eigenmode
$\varphi_k(x) = \sqrt{2} \sin((k + 1)\pi x)$ for $k \in \mathbb{N}$. -/
def dirichletSineMode (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)

/-- Definitional expansion of `PaperLib.PDE.ViscousBurgers.dirichletSineMode`. -/
theorem dirichletSineMode_def (k : ℕ) :
    dirichletSineMode k = fun x ↦ Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x) := rfl

/-- Pointwise evaluation of `PaperLib.PDE.ViscousBurgers.dirichletSineMode`. -/
@[grind =]
theorem dirichletSineMode_apply (k : ℕ) (x : ℝ) :
    dirichletSineMode k x = Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x) := rfl

/-- Every Dirichlet sine mode `PaperLib.PDE.ViscousBurgers.dirichletSineMode k` is globally
$C^\infty$. -/
theorem contDiff_dirichletSineMode (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (dirichletSineMode k) :=
  contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- Left Dirichlet boundary vanishing $\varphi_k(0) = 0$. -/
@[simp]
theorem dirichletSineMode_zero (k : ℕ) : dirichletSineMode k 0 = 0 := by
  rw [dirichletSineMode_apply]; simp

/-- Right Dirichlet boundary vanishing $\varphi_k(1) = 0$. -/
@[simp]
theorem dirichletSineMode_one (k : ℕ) : dirichletSineMode k 1 = 0 := by
  rw [dirichletSineMode_apply, mul_one, Real.sin_nat_mul_pi, mul_zero]

/-- Pointwise first derivative of `PaperLib.PDE.ViscousBurgers.dirichletSineMode k`. -/
theorem hasDerivAt_dirichletSineMode (k : ℕ) (x : ℝ) :
    HasDerivAt (dirichletSineMode k)
      (Real.sqrt 2 * (((k + 1 : ℕ) : ℝ) * Real.pi) *
        Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x)) x :=
  ((TauCeti.PDE.hasDerivAt_sin_freq (((k + 1 : ℕ) : ℝ) * Real.pi) x).const_mul
    (Real.sqrt 2)).congr_deriv (by ring)

/-- Closed-form first derivative of `PaperLib.PDE.ViscousBurgers.dirichletSineMode k`. -/
theorem deriv_dirichletSineMode (k : ℕ) (x : ℝ) :
    deriv (dirichletSineMode k) x =
      Real.sqrt 2 * (((k + 1 : ℕ) : ℝ) * Real.pi) *
        Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x) :=
  (hasDerivAt_dirichletSineMode k x).deriv

/-- Pointwise second derivative eigenmode identity for
`PaperLib.PDE.ViscousBurgers.dirichletSineMode k`. -/
theorem hasDerivAt_deriv_dirichletSineMode (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (dirichletSineMode k))
      (-((((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2) * dirichletSineMode k x) x := by
  have heq : deriv (dirichletSineMode k) =
      fun y ↦ Real.sqrt 2 * (((k + 1 : ℕ) : ℝ) * Real.pi) *
        Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * y) :=
    funext fun y ↦ deriv_dirichletSineMode k y
  rw [heq]
  exact ((TauCeti.PDE.hasDerivAt_cos_freq (((k + 1 : ℕ) : ℝ) * Real.pi) x).const_mul
    (Real.sqrt 2 * (((k + 1 : ℕ) : ℝ) * Real.pi))).congr_deriv
    (by rw [dirichletSineMode_apply]; ring)

/-- Eigenmode equation $\varphi_k''(x) = -((k + 1)\pi)^2 \varphi_k(x)$ for
`PaperLib.PDE.ViscousBurgers.dirichletSineMode k`. -/
theorem deriv_deriv_dirichletSineMode (k : ℕ) (x : ℝ) :
    deriv (deriv (dirichletSineMode k)) x =
      -((((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2) * dirichletSineMode k x :=
  (hasDerivAt_deriv_dirichletSineMode k x).deriv

/-- Exact $L^2([0, 1])$ orthonormality of the Dirichlet sine basis:
$\int_0^1 \varphi_m(x) \varphi_i(x)\,dx = \delta_{m, i}$. -/
theorem integral_dirichletSineMode_mul (m i : ℕ) :
    ∫ x in (0 : ℝ)..1, dirichletSineMode m x * dirichletSineMode i x =
      if m = i then 1 else 0 := by
  have hintegrand : (fun x : ℝ ↦ dirichletSineMode m x * dirichletSineMode i x) =
      fun x ↦ 2 * (Real.sin (((m : ℝ) + 1) * (Real.pi * x)) *
        Real.sin (((i : ℝ) + 1) * (Real.pi * x))) := by
    ext x
    rw [dirichletSineMode_apply, dirichletSineMode_apply]
    push_cast
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp only [mul_assoc]
    calc
      Real.sqrt 2 * (Real.sin (((m : ℝ) + 1) * (Real.pi * x)) *
          (Real.sqrt 2 * Real.sin (((i : ℝ) + 1) * (Real.pi * x))))
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin (((m : ℝ) + 1) * (Real.pi * x)) *
            Real.sin (((i : ℝ) + 1) * (Real.pi * x))) := by ring
      _ = 2 * (Real.sin (((m : ℝ) + 1) * (Real.pi * x)) *
            Real.sin (((i : ℝ) + 1) * (Real.pi * x))) := by rw [hsq]
  rw [hintegrand, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun θ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((i : ℝ) + 1) * θ)) Real.pi_ne_zero
    (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [hcomp, ← mul_assoc, ← div_eq_mul_inv]
  exact TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ m i

/-- Exact $H^1([0, 1])$ stiffness orthogonality of the Dirichlet sine basis:
$\int_0^1 \varphi_m'(x) \varphi_i'(x)\,dx = ((i + 1)\pi)^2 \delta_{m, i}$. -/
theorem integral_deriv_dirichletSineMode_mul (m i : ℕ) :
    ∫ x in (0 : ℝ)..1, deriv (dirichletSineMode m) x * deriv (dirichletSineMode i) x =
      if m = i then (((i + 1 : ℕ) : ℝ) * Real.pi) ^ 2 else 0 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ dirichletSineMode m y * deriv (dirichletSineMode i) y)
        (deriv (dirichletSineMode m) x * deriv (dirichletSineMode i) x -
          (((i + 1 : ℕ) : ℝ) * Real.pi) ^ 2 *
            (dirichletSineMode m x * dirichletSineMode i x)) x := fun x _ ↦
    ((hasDerivAt_dirichletSineMode m x).mul (hasDerivAt_deriv_dirichletSineMode i x)).congr_deriv
      (by rw [deriv_dirichletSineMode m x]; ring)
  have hcont1 : Continuous
      (fun x ↦ deriv (dirichletSineMode m) x * deriv (dirichletSineMode i) x) :=
    ((contDiff_dirichletSineMode m).continuous_deriv (by simp)).mul
      ((contDiff_dirichletSineMode i).continuous_deriv (by simp))
  have hcont2 : Continuous (fun x ↦ (((i + 1 : ℕ) : ℝ) * Real.pi) ^ 2 *
      (dirichletSineMode m x * dirichletSineMode i x)) :=
    continuous_const.mul
      ((contDiff_dirichletSineMode m).continuous.mul (contDiff_dirichletSineMode i).continuous)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont1.sub hcont2).intervalIntegrable 0 1)
  rw [dirichletSineMode_one, dirichletSineMode_zero, zero_mul, zero_mul, sub_self,
    intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1)
      (hcont2.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, integral_dirichletSineMode_mul m i] at hftc
  rw [sub_eq_zero.mp hftc]
  split_ifs <;> ring

private lemma integral_cos_int_mul_pi (k : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) = if k = 0 then 1 else 0 := by
  have heq : (fun x : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * x)) =
      fun x ↦ Real.cos ((k : ℝ) * (Real.pi * x)) := funext fun _ ↦ by ring_nf
  rw [heq]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun θ ↦ Real.cos ((k : ℝ) * θ)) Real.pi_ne_zero (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [hcomp, TauCeti.integral_cos_int_mul]
  split_ifs
  · exact inv_mul_cancel₀ Real.pi_ne_zero
  · exact mul_zero _

private lemma four_mul_sin_cos_sin (A B C : ℝ) :
    4 * (Real.sin A * Real.cos B * Real.sin C) =
      Real.cos (A - C - B) + Real.cos (A - C + B) -
        Real.cos (A + C - B) - Real.cos (A + C + B) := by
  have h1 := Real.two_mul_sin_mul_sin A C
  have h2 := Real.two_mul_cos_mul_cos (A - C) B
  have h3 := Real.two_mul_cos_mul_cos (A + C) B
  linear_combination (2 * Real.cos B) * h1 + h2 - h3

/-- Exact general convective triad selection rule for the one-dimensional Dirichlet sine basis:
$$\int_0^1 \varphi_m(x) \varphi_j'(x) \varphi_k(x)\,dx
  = \frac{\sqrt{2}\,(j + 1)\pi}{2}
    \bigl(\mathbf{1}_{m = j + k + 1} + \mathbf{1}_{k = m + j + 1}
      - \mathbf{1}_{j = m + k + 1}\bigr).$$ -/
theorem integral_dirichletSineMode_mul_deriv_mul (m j k : ℕ) :
    ∫ x in (0 : ℝ)..1,
        dirichletSineMode m x * deriv (dirichletSineMode j) x * dirichletSineMode k x =
      Real.sqrt 2 * ((j + 1 : ℕ) : ℝ) * Real.pi / 2 *
        ((if m = j + k + 1 then (1 : ℝ) else 0) +
          (if k = m + j + 1 then 1 else 0) -
          (if j = m + k + 1 then 1 else 0)) := by
  let a : ℤ := (m : ℤ) + 1
  let b : ℤ := (j : ℤ) + 1
  let c : ℤ := (k : ℤ) + 1
  have htrig : ∀ x : ℝ,
      dirichletSineMode m x * deriv (dirichletSineMode j) x * dirichletSineMode k x =
        Real.sqrt 2 * ((j + 1 : ℕ) : ℝ) * Real.pi / 2 *
          (Real.cos (((a - c - b : ℤ) : ℝ) * Real.pi * x) +
            Real.cos (((a - c + b : ℤ) : ℝ) * Real.pi * x) -
            Real.cos (((a + c - b : ℤ) : ℝ) * Real.pi * x) -
            Real.cos (((a + c + b : ℤ) : ℝ) * Real.pi * x)) := by
    intro x
    rw [dirichletSineMode_apply, deriv_dirichletSineMode, dirichletSineMode_apply]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hprod := four_mul_sin_cos_sin ((a : ℝ) * Real.pi * x) ((b : ℝ) * Real.pi * x)
      ((c : ℝ) * Real.pi * x)
    have he1 : (((a - c - b : ℤ) : ℝ) * Real.pi * x) =
        (a : ℝ) * Real.pi * x - (c : ℝ) * Real.pi * x - (b : ℝ) * Real.pi * x := by push_cast; ring
    have he2 : (((a - c + b : ℤ) : ℝ) * Real.pi * x) =
        (a : ℝ) * Real.pi * x - (c : ℝ) * Real.pi * x + (b : ℝ) * Real.pi * x := by push_cast; ring
    have he3 : (((a + c - b : ℤ) : ℝ) * Real.pi * x) =
        (a : ℝ) * Real.pi * x + (c : ℝ) * Real.pi * x - (b : ℝ) * Real.pi * x := by push_cast; ring
    have he4 : (((a + c + b : ℤ) : ℝ) * Real.pi * x) =
        (a : ℝ) * Real.pi * x + (c : ℝ) * Real.pi * x + (b : ℝ) * Real.pi * x := by push_cast; ring
    have ha : (((m + 1 : ℕ) : ℝ) * Real.pi * x) = (a : ℝ) * Real.pi * x := by simp [a]
    have hb : (((j + 1 : ℕ) : ℝ) * Real.pi * x) = (b : ℝ) * Real.pi * x := by simp [b]
    have hc : (((k + 1 : ℕ) : ℝ) * Real.pi * x) = (c : ℝ) * Real.pi * x := by simp [c]
    rw [he1, he2, he3, he4, ha, hb, hc, ← hprod]
    linear_combination
      (Real.sqrt 2 * ((j + 1 : ℕ) : ℝ) * Real.pi * Real.sin ((a : ℝ) * Real.pi * x) *
        Real.cos ((b : ℝ) * Real.pi * x) * Real.sin ((c : ℝ) * Real.pi * x)) * hsq
  simp_rw [htrig]
  rw [intervalIntegral.integral_const_mul]
  have hint (n : ℤ) : IntervalIntegrable (fun x ↦ Real.cos ((n : ℝ) * Real.pi * x))
      MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (((hint _).add (hint _)).sub (hint _)) (hint _),
    intervalIntegral.integral_sub ((hint _).add (hint _)) (hint _),
    intervalIntegral.integral_add (hint _) (hint _),
    integral_cos_int_mul_pi, integral_cos_int_mul_pi,
    integral_cos_int_mul_pi, integral_cos_int_mul_pi]
  have h4ne : a + c + b ≠ 0 := by omega
  have h1iff : a - c - b = 0 ↔ m = j + k + 1 := by omega
  have h2iff : a - c + b = 0 ↔ k = m + j + 1 := by omega
  have h3iff : a + c - b = 0 ↔ j = m + k + 1 := by omega
  simp only [h4ne, ↓reduceIte, sub_zero, h1iff, h2iff, h3iff]

/-- Exact convective triad evaluation
$\int_0^1 \varphi_0(x) \varphi_0'(x) \varphi_1(x)\,dx = \sqrt{2}\,\pi / 2$. -/
theorem integral_dirichletSineMode_zero_mul_deriv_zero_mul_one :
    ∫ x in (0 : ℝ)..1,
        dirichletSineMode 0 x * deriv (dirichletSineMode 0) x * dirichletSineMode 1 x =
      Real.sqrt 2 * Real.pi / 2 := by
  rw [integral_dirichletSineMode_mul_deriv_mul]; norm_num

/-- Exact convective triad evaluation
$\int_0^1 \varphi_1(x) \varphi_0'(x) \varphi_0(x)\,dx = \sqrt{2}\,\pi / 2$. -/
theorem integral_dirichletSineMode_one_mul_deriv_zero_mul_zero :
    ∫ x in (0 : ℝ)..1,
        dirichletSineMode 1 x * deriv (dirichletSineMode 0) x * dirichletSineMode 0 x =
      Real.sqrt 2 * Real.pi / 2 := by
  rw [integral_dirichletSineMode_mul_deriv_mul]; norm_num

/-- Exact convective triad evaluation
$\int_0^1 \varphi_0(x) \varphi_1'(x) \varphi_0(x)\,dx = -\sqrt{2}\,\pi$. -/
theorem integral_dirichletSineMode_zero_mul_deriv_one_mul_zero :
    ∫ x in (0 : ℝ)..1,
        dirichletSineMode 0 x * deriv (dirichletSineMode 1) x * dirichletSineMode 0 x =
      -(Real.sqrt 2 * Real.pi) := by
  rw [integral_dirichletSineMode_mul_deriv_mul]; norm_num; ring

/-- Multiscale triad nonvanishing witness for the $(0, 0, 1)$ convective interaction. -/
theorem integral_dirichletSineMode_zero_mul_deriv_zero_mul_one_ne_zero :
    (∫ x in (0 : ℝ)..1,
        dirichletSineMode 0 x * deriv (dirichletSineMode 0) x * dirichletSineMode 1 x) ≠ 0 := by
  rw [integral_dirichletSineMode_zero_mul_deriv_zero_mul_one]; positivity

/-- Multiscale triad nonvanishing witness for the $(1, 0, 0)$ convective interaction. -/
theorem integral_dirichletSineMode_one_mul_deriv_zero_mul_zero_ne_zero :
    (∫ x in (0 : ℝ)..1,
        dirichletSineMode 1 x * deriv (dirichletSineMode 0) x * dirichletSineMode 0 x) ≠ 0 := by
  rw [integral_dirichletSineMode_one_mul_deriv_zero_mul_zero]; positivity

/-- Multiscale triad nonvanishing witness for the $(0, 1, 0)$ convective interaction. -/
theorem integral_dirichletSineMode_zero_mul_deriv_one_mul_zero_ne_zero :
    (∫ x in (0 : ℝ)..1,
        dirichletSineMode 0 x * deriv (dirichletSineMode 1) x * dirichletSineMode 0 x) ≠ 0 := by
  rw [integral_dirichletSineMode_zero_mul_deriv_one_mul_zero]
  have hpos : 0 < Real.sqrt 2 * Real.pi := by positivity
  linarith

end DirichletSineModes

end PaperLib.PDE.ViscousBurgers
