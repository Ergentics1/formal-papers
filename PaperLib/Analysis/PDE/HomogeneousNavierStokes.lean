module

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Classical Stationary Navier–Stokes Equations and Three-Dimensional Homogeneous Sobolev Spaces

This module develops classical formulations of the stationary incompressible Navier–Stokes
equations, the three-dimensional homogeneous Dirichlet–Sobolev velocity space
$\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ built on `TauCeti.D1p0`, the Gagliardo–Nirenberg–Sobolev
inequality and zero-gradient rigidity in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$, and an explicit
smooth compactly supported nonzero solenoidal $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ witness
under standard Lean axioms.

## Main declarations

* `IncompressibleNavierStokes.IsClassicalStationaryNavierStokesOn`,
  `IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D`: classical stationary
  incompressible Navier–Stokes systems on $\Omega \subseteq E$ and unforced whole-space
  specialization on $\mathbb{R}^3$.
* `IncompressibleNavierStokes.DotH1Vec3`, `IncompressibleNavierStokes.MemDotH1Vec3`: the
  homogeneous Dirichlet–Sobolev completion $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and its
  $L^6(\mathbb{R}^3; \mathbb{R}^3)$ function-space realization via `TauCeti.D1p0.sobolevEmbeddingL`.
* `IncompressibleNavierStokes.MemDotH1Vec3.memLp_six`,
  `IncompressibleNavierStokes.MemDotH1Vec3.locallyIntegrable_norm_rpow`,
  `IncompressibleNavierStokes.MemDotH1Vec3.locallyIntegrable_norm_pow`,
  `IncompressibleNavierStokes.gagliardoNirenbergSobolevConst3D`,
  `IncompressibleNavierStokes.MemDotH1Vec3.gagliardoNirenbergSobolev`,
  `IncompressibleNavierStokes.exists_gagliardoNirenbergSobolev_dotH1Vec3`,
  `IncompressibleNavierStokes.MemDotH1Vec3.exists_hasWeakFDerivOn`: global $L^6$ integrability,
  local $L^p$ integrability for $1 \le p \le 6$, weak Fréchet differentiability in $L^2$, and the
  uniform vector Gagliardo–Nirenberg–Sobolev inequality.
* `IncompressibleNavierStokes.ae_eq_zero_of_memDotH1Vec3_of_fderiv_ae_zero`,
  `IncompressibleNavierStokes.eq_zero_of_memDotH1Vec3_of_continuous`: zero-gradient rigidity in
  $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$.
* `IncompressibleNavierStokes.solenoidalBump3D`: smooth compactly supported nonzero solenoidal
  $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ witness.
-/

public section

noncomputable section

namespace IncompressibleNavierStokes

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

local notation "Euc3" => EuclideanSpace ℝ (Fin 3)

/-! ### Classical stationary incompressible Navier–Stokes equations -/

section StationaryClassical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Classical solutions $(u, P)$ of the stationary incompressible Navier–Stokes equations
$-\nu \Delta u + (u \cdot \nabla) u + \nabla P = f$, $\mathrm{div}\,u = 0$ on $\Omega \subseteq E$
with viscosity $\nu \in \mathbb{R}$ and body force $f : E \to E$. -/
def IsClassicalStationaryNavierStokesOn
    (ν : ℝ) (f : E → E) (Ω : Set E) (u : E → E) (P : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧
  TauCeti.PDE.IsClassicalDivergenceFreeOn Ω u ∧
  DifferentiableOn ℝ P Ω ∧
  ∀ x ∈ Ω, -(ν • Δ u x) + TauCeti.PDE.directionalConvection u u x + ∇ P x = f x

theorem isClassicalStationaryNavierStokesOn_def
    (ν : ℝ) (f : E → E) (Ω : Set E) (u : E → E) (P : E → ℝ) :
    IsClassicalStationaryNavierStokesOn ν f Ω u P =
      (ContDiffOn ℝ 2 u Ω ∧
        TauCeti.PDE.IsClassicalDivergenceFreeOn Ω u ∧
        DifferentiableOn ℝ P Ω ∧
        ∀ x ∈ Ω, -(ν • Δ u x) + TauCeti.PDE.directionalConvection u u x + ∇ P x = f x) := by rfl

@[simp, grind =]
theorem isClassicalStationaryNavierStokesOn_iff
    {ν : ℝ} {f : E → E} {Ω : Set E} {u : E → E} {P : E → ℝ} :
    IsClassicalStationaryNavierStokesOn ν f Ω u P ↔
      ContDiffOn ℝ 2 u Ω ∧
        TauCeti.PDE.IsClassicalDivergenceFreeOn Ω u ∧
        DifferentiableOn ℝ P Ω ∧
        ∀ x ∈ Ω, -(ν • Δ u x) + TauCeti.PDE.directionalConvection u u x + ∇ P x = f x := by rfl

/-- A classical stationary Navier–Stokes velocity field is $C^2$ on $\Omega$. -/
theorem IsClassicalStationaryNavierStokesOn.contDiffOn
    {ν : ℝ} {f : E → E} {Ω : Set E} {u : E → E} {P : E → ℝ}
    (h : IsClassicalStationaryNavierStokesOn ν f Ω u P) : ContDiffOn ℝ 2 u Ω := h.1

/-- A classical stationary Navier–Stokes velocity field is classically divergence-free on
$\Omega$. -/
theorem IsClassicalStationaryNavierStokesOn.isClassicalDivergenceFreeOn
    {ν : ℝ} {f : E → E} {Ω : Set E} {u : E → E} {P : E → ℝ}
    (h : IsClassicalStationaryNavierStokesOn ν f Ω u P) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω u := h.2.1

/-- The pressure of a classical stationary Navier–Stokes solution is Fréchet differentiable on
$\Omega$. -/
theorem IsClassicalStationaryNavierStokesOn.differentiableOn_pressure
    {ν : ℝ} {f : E → E} {Ω : Set E} {u : E → E} {P : E → ℝ}
    (h : IsClassicalStationaryNavierStokesOn ν f Ω u P) : DifferentiableOn ℝ P Ω := h.2.2.1

/-- Pointwise stationary momentum balance at $x \in \Omega$. -/
theorem IsClassicalStationaryNavierStokesOn.momentum_eq
    {ν : ℝ} {f : E → E} {Ω : Set E} {u : E → E} {P : E → ℝ}
    (h : IsClassicalStationaryNavierStokesOn ν f Ω u P) {x : E} (hx : x ∈ Ω) :
    -(ν • Δ u x) + TauCeti.PDE.directionalConvection u u x + ∇ P x = f x := h.2.2.2 x hx

/-- Domain monotonicity for classical stationary Navier–Stokes solutions. -/
theorem IsClassicalStationaryNavierStokesOn.mono
    {ν : ℝ} {f : E → E} {Ω₁ Ω₂ : Set E} {u : E → E} {P : E → ℝ}
    (h : IsClassicalStationaryNavierStokesOn ν f Ω₂ u P) (hsub : Ω₁ ⊆ Ω₂) :
    IsClassicalStationaryNavierStokesOn ν f Ω₁ u P :=
  ⟨h.1.mono hsub, h.2.1.mono hsub, h.2.2.1.mono hsub, fun x hx ↦ h.2.2.2 x (hsub hx)⟩

/-- The zero velocity and zero pressure solve the unforced classical stationary Navier–Stokes
system on any domain $\Omega \subseteq E$. -/
theorem isClassicalStationaryNavierStokesOn_zero (ν : ℝ) (Ω : Set E) :
    IsClassicalStationaryNavierStokesOn ν 0 Ω 0 0 := by
  refine ⟨contDiffOn_const (c := (0 : E)), TauCeti.PDE.isClassicalDivergenceFreeOn_zero Ω,
    differentiableOn_const (0 : ℝ), fun x _ ↦ ?_⟩
  have hlap : Δ (0 : E → E) x = 0 := by
    change Δ (fun _ : E ↦ (0 : E)) x = 0
    simp
  simp [hlap]

/-- Gauge invariance of classical stationary Navier–Stokes solutions under shifting the scalar
pressure $P$ by an additive constant $c \in \mathbb{R}$. -/
theorem IsClassicalStationaryNavierStokesOn.add_const_pressure
    {ν : ℝ} {f : E → E} {Ω : Set E} {u : E → E} {P : E → ℝ}
    (h : IsClassicalStationaryNavierStokesOn ν f Ω u P) (c : ℝ) :
    IsClassicalStationaryNavierStokesOn ν f Ω u (fun x ↦ P x + c) := by
  refine ⟨h.1, h.2.1, h.2.2.1.add_const c, fun x hx ↦ ?_⟩
  have hgrad : ∇ (fun y ↦ P y + c) x = ∇ P x := by
    apply ext_inner_right ℝ
    intro w
    simp [inner_gradient_left]
  rw [hgrad]
  exact h.2.2.2 x hx

/-- Every classical stationary Navier–Stokes solution $(u, P)$ on $\Omega$ defines a
time-independent classical solution of the evolutionary incompressible Navier–Stokes system on
$I \times \Omega$. -/
theorem IsClassicalStationaryNavierStokesOn.isClassicalNavierStokesOn_const_time
    {ν : ℝ} {f : E → E} {Ω : Set E} {u : E → E} {P : E → ℝ}
    (h : IsClassicalStationaryNavierStokesOn ν f Ω u P) (I : Set ℝ) :
    TauCeti.PDE.IsClassicalNavierStokesOn ν (fun q ↦ f q.2) I Ω (fun q ↦ u q.2)
      (fun q ↦ P q.2) := by
  rw [TauCeti.PDE.isClassicalNavierStokesOn_iff]
  intro t _
  refine ⟨h.1, h.2.1, h.2.2.1, fun x hx ↦ ⟨differentiableAt_const (u x), ?_⟩⟩
  dsimp only
  rw [deriv_const]
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h.2.2.2 x hx

/-- Classical unforced whole-space stationary Navier–Stokes system $-\Delta u + (u \cdot \nabla) u +
\nabla P = 0$, $\mathrm{div}\,u = 0$ on $\mathbb{R}^3$. -/
def IsClassicalStationaryNavierStokes3D
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (P : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  IsClassicalStationaryNavierStokesOn 1 0 Set.univ u P

theorem isClassicalStationaryNavierStokes3D_def
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (P : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsClassicalStationaryNavierStokes3D u P =
      IsClassicalStationaryNavierStokesOn 1 0 Set.univ u P := by rfl

@[simp, grind =]
theorem isClassicalStationaryNavierStokes3D_iff
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {P : EuclideanSpace ℝ (Fin 3) → ℝ} :
    IsClassicalStationaryNavierStokes3D u P ↔
      ContDiffOn ℝ 2 u Set.univ ∧
        TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ u ∧
        DifferentiableOn ℝ P Set.univ ∧
        ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
          -((1 : ℝ) • Δ u x) + TauCeti.PDE.directionalConvection u u x + ∇ P x = 0 := by
  rw [isClassicalStationaryNavierStokes3D_def, isClassicalStationaryNavierStokesOn_iff]
  rfl

/-- The trivial pair $(0, 0)$ solves the three-dimensional unforced whole-space stationary
Navier–Stokes system. -/
theorem isClassicalStationaryNavierStokes3D_zero :
    IsClassicalStationaryNavierStokes3D 0 0 :=
  isClassicalStationaryNavierStokesOn_zero 1 Set.univ

/-- Pressure gauge invariance for three-dimensional whole-space stationary Navier–Stokes
solutions. -/
theorem IsClassicalStationaryNavierStokes3D.add_const_pressure
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {P : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsClassicalStationaryNavierStokes3D u P) (c : ℝ) :
    IsClassicalStationaryNavierStokes3D u (fun x ↦ P x + c) :=
  IsClassicalStationaryNavierStokesOn.add_const_pressure h c

end StationaryClassical

/-! ### Homogeneous Dirichlet–Sobolev velocity space $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ -/

section DotH1Space

/-- Three-dimensional Sobolev conjugate relation $\tfrac{1}{6} + \tfrac{1}{3} = \tfrac{1}{2}$ for
$D^{1,2}_0(\mathbb{R}^3) \hookrightarrow L^6(\mathbb{R}^3)$. -/
theorem inv_six_add_inv_finrank_fin3 :
    (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [finrank_euclideanSpace, Fintype.card_fin]
  have h6 : (6 : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) := rfl
  have h3 : ((3 : ℕ) : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) := rfl
  have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := rfl
  rw [h6, h3, h2, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
  exact congrArg ENNReal.ofNNReal (by norm_num)

/-- Three-dimensional homogeneous Dirichlet–Sobolev completion
$\dot{\mathcal{H}}^1(\mathbb{R}^3; \mathbb{R}^3) = \ell^2(\mathrm{Fin}\,3; D^{1,2}_0(\mathbb{R}^3))$
of smooth compactly supported gradient fields in $L^2(\mathbb{R}^3)$. -/
abbrev DotH1Vec3 : Type :=
  PiLp 2 (fun _ : Fin 3 ↦
    TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2)

/-- Membership of a vector field $v : \mathbb{R}^3 \to \mathbb{R}^3$ in the homogeneous
Dirichlet–Sobolev space $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$, realized via the componentwise
Sobolev embedding $D^{1,2}_0(\mathbb{R}^3) \hookrightarrow L^6(\mathbb{R}^3)$. -/
def MemDotH1Vec3 (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ u : DotH1Vec3, ∀ i : Fin 3,
    (TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u i) :
      EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] fun x ↦ v x i

theorem memDotH1Vec3_def (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    MemDotH1Vec3 v =
      (∃ u : DotH1Vec3, ∀ i : Fin 3,
        (TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u i) :
          EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] fun x ↦ v x i) := by rfl

@[simp, grind =]
theorem memDotH1Vec3_iff {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    MemDotH1Vec3 v ↔
      ∃ u : DotH1Vec3, ∀ i : Fin 3,
        (TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u i) :
          EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] fun x ↦ v x i := by rfl

private lemma volume_restrict_top_euc3 :
    (volume : Measure Euc3).restrict (⊤ : Opens Euc3) = volume :=
  Measure.restrict_univ

private lemma integrable_fin3_sum {f : Fin 3 → Euc3 → ℝ}
    (hf : ∀ i, Integrable (f i) volume) : Integrable (fun x ↦ ∑ i : Fin 3, f i x) volume := by
  have h : (fun x ↦ ∑ i : Fin 3, f i x) = f 0 + f 1 + f 2 := by ext x; simp [Fin.sum_univ_three]
  exact h ▸ ((hf 0).add (hf 1)).add (hf 2)

private lemma integral_fin3_sum {f : Fin 3 → Euc3 → ℝ}
    (hf : ∀ i, Integrable (f i) volume) :
    ∫ x, (∑ i : Fin 3, f i x) = ∑ i : Fin 3, ∫ x, f i x := by
  have h01 : Integrable (fun x ↦ f 0 x + f 1 x) volume :=
    (show (fun x ↦ f 0 x + f 1 x) = f 0 + f 1 by ext x; simp) ▸ (hf 0).add (hf 1)
  simp only [Fin.sum_univ_three]
  rw [integral_add h01 (hf 2), integral_add (hf 0) (hf 1)]

/-- The zero vector field belongs to $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem memDotH1Vec3_zero : MemDotH1Vec3 0 := by
  refine ⟨0, fun i ↦ ?_⟩
  have h0 : ((TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 ((0 : DotH1Vec3) i) :
      Euc3 → ℝ)) =ᵐ[volume] (0 : Euc3 → ℝ) := by
    simpa [map_zero, volume_restrict_top_euc3] using
      (Lp.coeFn_zero ℝ 6 ((volume : Measure Euc3).restrict (⊤ : Opens Euc3)))
  filter_upwards [h0] with x hx
  simp at hx ⊢

/-- Invariance of $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ membership under almost everywhere
equality. -/
theorem MemDotH1Vec3.congr_ae {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : MemDotH1Vec3 v) (hvw : v =ᵐ[volume] w) : MemDotH1Vec3 w := by
  rcases hv with ⟨u, hu⟩
  refine ⟨u, fun i ↦ (hu i).trans ?_⟩
  filter_upwards [hvw] with x hx
  rw [hx]

/-- Closure of $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ under vector addition. -/
theorem MemDotH1Vec3.add {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : MemDotH1Vec3 v) (hw : MemDotH1Vec3 w) : MemDotH1Vec3 (v + w) := by
  rcases hv with ⟨u₁, hu₁⟩
  rcases hw with ⟨u₂, hu₂⟩
  refine ⟨u₁ + u₂, fun i ↦ ?_⟩
  have hadd :
      ((TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 ((u₁ + u₂) i) :
        Euc3 → ℝ)) =ᵐ[volume]
        ((TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u₁ i) : Euc3 → ℝ) +
          (TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u₂ i) : Euc3 → ℝ)) := by
    rw [PiLp.add_apply, map_add]
    simpa [volume_restrict_top_euc3] using
      Lp.coeFn_add (TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u₁ i))
        (TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u₂ i))
  filter_upwards [hadd, hu₁ i, hu₂ i] with x hx hx₁ hx₂
  rw [hx, Pi.add_apply, hx₁, hx₂, Pi.add_apply, PiLp.add_apply]

/-- Closure of $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ under scalar multiplication. -/
theorem MemDotH1Vec3.smul {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (c : ℝ) (hv : MemDotH1Vec3 v) : MemDotH1Vec3 (c • v) := by
  rcases hv with ⟨u, hu⟩
  refine ⟨c • u, fun i ↦ ?_⟩
  have hsmul :
      ((TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 ((c • u) i) :
        Euc3 → ℝ)) =ᵐ[volume]
        c • (TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u i) : Euc3 → ℝ) := by
    rw [PiLp.smul_apply, map_smul]
    simpa [volume_restrict_top_euc3] using
      Lp.coeFn_smul c (TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u i))
  filter_upwards [hsmul, hu i] with x hx hxu
  rw [hx, Pi.smul_apply, hxu, smul_eq_mul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]

/-- Closure of $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ under negation. -/
theorem MemDotH1Vec3.neg {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : MemDotH1Vec3 v) : MemDotH1Vec3 (-v) := by
  simpa using hv.smul (-1 : ℝ)

/-- Closure of $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ under subtraction. -/
theorem MemDotH1Vec3.sub {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : MemDotH1Vec3 v) (hw : MemDotH1Vec3 w) : MemDotH1Vec3 (v - w) := by
  rw [sub_eq_add_neg]; exact hv.add hw.neg

/-- Every smooth compactly supported vector field $v \in C_c^\infty(\mathbb{R}^3; \mathbb{R}^3)$
belongs to $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem memDotH1Vec3_of_contDiff_hasCompactSupport
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : ContDiff ℝ ∞ v) (hsupp : HasCompactSupport v) : MemDotH1Vec3 v := by
  let φ : Fin 3 → 𝓓((⊤ : Opens Euc3), ℝ) := fun i ↦
    ⟨(EuclideanSpace.proj i) ∘ v, (EuclideanSpace.proj i).contDiff.comp hv,
      hsupp.comp_left (map_zero (EuclideanSpace.proj i)), subset_univ _⟩
  refine ⟨WithLp.toLp 2 (fun i ↦ TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 (φ i)), fun i ↦ ?_⟩
  change (TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3
      (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 (φ i)) : Euc3 → ℝ) =ᵐ[volume] fun x ↦ v x i
  rw [TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ (mu := (volume : Measure Euc3))
    (Omega := (⊤ : Opens Euc3)) (p := 2) (pstar := 6) (by norm_num) inv_six_add_inv_finrank_fin3]
  have hae : ∀ᵐ x ∂volume,
      (TauCeti.testFunctionLp (mu := (volume : Measure Euc3)) 6 (φ i) : Euc3 → ℝ) x =
        (φ i : Euc3 → ℝ) x := by
    simpa [volume_restrict_top_euc3] using
      (TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure Euc3)) 6 (φ i))
  filter_upwards [hae] with x hx; exact hx

private lemma euc3_eq_sum_single (y : Euc3) :
    y = ∑ i : Fin 3, (y i) • EuclideanSpace.single i (1 : ℝ) := by
  simpa [EuclideanSpace.basisFun_apply] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y).symm

/-- Every vector field in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ belongs to
$L^6(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem MemDotH1Vec3.memLp_six {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : MemDotH1Vec3 v) : MemLp v 6 volume := by
  rcases hv with ⟨u, hu⟩
  have hcoord : ∀ i : Fin 3, MemLp (fun x ↦ v x i) 6 volume := by
    intro i
    have hL : MemLp
        ((TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u i) :
          Lp ℝ 6 ((volume : Measure Euc3).restrict (⊤ : Opens Euc3))) : Euc3 → ℝ) 6 volume := by
      simpa [volume_restrict_top_euc3] using
        Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u i))
    exact hL.ae_eq (hu i)
  have hsum : MemLp (fun x ↦ ∑ i : Fin 3, (v x i) • EuclideanSpace.single i (1 : ℝ)) 6 volume :=
    memLp_finsetSum Finset.univ fun i _ ↦
      (hcoord i).continuousLinearMap_comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
  exact hsum.ae_eq (Eventually.of_forall fun x ↦ (euc3_eq_sum_single (v x)).symm)

/-- For every $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$, the sixth power $\|v\|^6$ is globally
Lebesgue integrable on $\mathbb{R}^3$. -/
theorem MemDotH1Vec3.integrable_norm_pow_six
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : MemDotH1Vec3 v) : Integrable (fun x ↦ ‖v x‖ ^ 6) volume :=
  hv.memLp_six.integrable_norm_pow (by norm_num)

/-- Restriction of $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ to any finite-measure subset
$s \subseteq \mathbb{R}^3$ belongs to $L^p(s)$ for all $p \le 6$. -/
theorem MemDotH1Vec3.memLp_restrict_of_measure_lt_top
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : MemDotH1Vec3 v) {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : volume s < ⊤)
    {p : ℝ} (hp : p ≤ 6) : MemLp v (ENNReal.ofReal p) (volume.restrict s) := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simp [hs]⟩
  have hle : ENNReal.ofReal p ≤ 6 :=
    (ENNReal.ofReal_le_ofReal hp).trans_eq (by norm_num)
  exact (hv.memLp_six.restrict s).mono_exponent hle

/-- Every vector field in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ is locally integrable on
$\mathbb{R}^3$. -/
theorem MemDotH1Vec3.locallyIntegrable
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : MemDotH1Vec3 v) : LocallyIntegrable v volume :=
  hv.memLp_six.locallyIntegrable (by norm_num)

/-- For every $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and $p \in [1, 6]$, $x \mapsto
\|v(x)\|^p$ is locally integrable on $\mathbb{R}^3$. -/
theorem MemDotH1Vec3.locallyIntegrable_norm_rpow
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : MemDotH1Vec3 v) {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 6) :
    LocallyIntegrable (fun x ↦ ‖v x‖ ^ p) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hmem : MemLp v (ENNReal.ofReal p) (volume.restrict K) :=
    hv.memLp_restrict_of_measure_lt_top hK.measure_lt_top hp.2
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith [hp.1]
  rw [IntegrableOn]
  simpa [ENNReal.toReal_ofReal (by linarith [hp.1] : 0 ≤ p)] using
    hmem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top

/-- For every $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and integer $1 \le k \le 6$,
$x \mapsto \|v(x)\|^k$ is locally integrable on $\mathbb{R}^3$. -/
theorem MemDotH1Vec3.locallyIntegrable_norm_pow
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : MemDotH1Vec3 v) {k : ℕ} (hk₁ : 1 ≤ k) (hk₆ : k ≤ 6) :
    LocallyIntegrable (fun x ↦ ‖v x‖ ^ k) volume := by
  have hk_mem : (k : ℝ) ∈ Set.Icc (1 : ℝ) 6 := ⟨by exact_mod_cast hk₁, by exact_mod_cast hk₆⟩
  exact (hv.locallyIntegrable_norm_rpow hk_mem).congr
    (Eventually.of_forall fun x ↦ Real.rpow_natCast ‖v x‖ k)

private lemma norm_pow_six_euc3_le (y : Euc3) :
    ‖y‖ ^ 6 ≤ 9 * ∑ i : Fin 3, ‖y i‖ ^ 6 := by
  have hsq : ‖y‖ ^ 2 = ∑ i : Fin 3, ‖y i‖ ^ 2 := EuclideanSpace.norm_sq_eq y
  have h6 : ‖y‖ ^ 6 = (‖y‖ ^ 2) ^ 3 := by ring
  rw [h6, hsq, Fin.sum_univ_three, Fin.sum_univ_three]
  set a := ‖y 0‖ ^ 2
  set b := ‖y 1‖ ^ 2
  set c := ‖y 2‖ ^ 2
  have ha : ‖y 0‖ ^ 6 = a ^ 3 := by ring
  have hb : ‖y 1‖ ^ 6 = b ^ 3 := by ring
  have hc : ‖y 2‖ ^ 6 = c ^ 3 := by ring
  rw [ha, hb, hc]
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
    show 0 ≤ a from sq_nonneg _, show 0 ≤ b from sq_nonneg _, show 0 ≤ c from sq_nonneg _]

/-- Explicit universal constant $C_3 = 3 \max(K_3, 1)^2 > 0$ for the three-dimensional vector
Gagliardo–Nirenberg–Sobolev inequality $(\int \|v\|^6)^{1/3} \le C_3 \int \|D v\|^2$ on
$\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$, where $K_3$ is Mathlib's scalar Sobolev constant
`MeasureTheory.SNormLESNormFDerivOfEqConst` on $\mathbb{R}^3$ for $p = 2$. -/
def gagliardoNirenbergSobolevConst3D : ℝ :=
  3 * (max (MeasureTheory.SNormLESNormFDerivOfEqConst ℝ
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) (2 : ℝ≥0∞).toReal) 1) ^ 2

theorem gagliardoNirenbergSobolevConst3D_def :
    gagliardoNirenbergSobolevConst3D =
      3 * (max (MeasureTheory.SNormLESNormFDerivOfEqConst ℝ
        (volume : Measure (EuclideanSpace ℝ (Fin 3))) (2 : ℝ≥0∞).toReal) 1) ^ 2 := by rfl

/-- Positivity of the universal three-dimensional vector Gagliardo–Nirenberg–Sobolev constant
`gagliardoNirenbergSobolevConst3D`. -/
theorem gagliardoNirenbergSobolevConst3D_pos : 0 < gagliardoNirenbergSobolevConst3D := by
  have hK : (0 : ℝ) < max (MeasureTheory.SNormLESNormFDerivOfEqConst ℝ
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) (2 : ℝ≥0∞).toReal) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [gagliardoNirenbergSobolevConst3D_def]
  positivity

private lemma MemDotH1Vec3.exists_hasWeakFDerivOn_const
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : MemDotH1Vec3 v) :
    ∃ Dv : EuclideanSpace ℝ (Fin 3) →
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      TauCeti.HasWeakFDerivOn volume ⊤ v Dv ∧
      MemLp Dv 2 volume ∧
      (∫ x, ‖v x‖ ^ 6) ^ (1 / 3 : ℝ) ≤
        gagliardoNirenbergSobolevConst3D * ∫ x, ‖Dv x‖ ^ 2 := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  rcases hv with ⟨u, hu⟩
  let g : Fin 3 → Euc3 → Euc3 := fun i x ↦
    ((u i : Lp Euc3 2 ((volume : Measure Euc3).restrict (⊤ : Opens Euc3))) : Euc3 → Euc3) x
  let eL : Fin 3 → (ℝ →L[ℝ] Euc3) := fun i ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))
  let Dv : Euc3 → (Euc3 →L[ℝ] Euc3) := fun x ↦
    ∑ i : Fin 3, (eL i).comp (innerSL ℝ (g i x))
  have hweak_i : ∀ i : Fin 3,
      TauCeti.HasWeakFDerivOn volume ⊤ (fun x ↦ v x i) (fun x ↦ innerSL ℝ (g i x)) := by
    intro i
    refine (TauCeti.D1p0.hasWeakFDerivOn_sobolevEmbeddingL
      (mu := (volume : Measure Euc3)) (Omega := (⊤ : Opens Euc3)) (p := 2) (pstar := 6)
      (by norm_num) inv_six_add_inv_finrank_fin3 (u i)).congr_ae ?_
    simpa [volume_restrict_top_euc3] using hu i
  have hweak : TauCeti.HasWeakFDerivOn volume ⊤ v Dv := by
    refine (TauCeti.HasWeakFDerivOn.sum Finset.univ fun i _ ↦
      (hweak_i i).clm_comp (eL i)).congr_ae ?_
    rw [volume_restrict_top_euc3]
    exact Eventually.of_forall fun x ↦ (euc3_eq_sum_single (v x)).symm
  have hg_lp : ∀ i : Fin 3, MemLp (g i) 2 volume := fun i ↦ by
    simpa [g, volume_restrict_top_euc3] using
      Lp.memLp (u i : Lp Euc3 2 ((volume : Measure Euc3).restrict (⊤ : Opens Euc3)))
  have hDv_lp : MemLp Dv 2 volume :=
    memLp_finsetSum Finset.univ fun i _ ↦
      (hg_lp i).continuousLinearMap_comp
        ((ContinuousLinearMap.compL ℝ Euc3 ℝ Euc3 (eL i)).comp (innerSL ℝ))
  have hg_le_Dv : ∀ (i : Fin 3) (x : Euc3), ‖g i x‖ ≤ ‖Dv x‖ := by
    intro i x
    by_cases hgx : g i x = 0
    · simp [hgx]
    · have hpos : 0 < ‖g i x‖ := norm_pos_iff.mpr hgx
      have happly : Dv x (g i x) i = ‖g i x‖ ^ 2 := by
        simp [Dv, eL, Pi.single_apply]
      have hsq : ‖g i x‖ ^ 2 ≤ ‖Dv x‖ * ‖g i x‖ := by
        calc ‖g i x‖ ^ 2 = Dv x (g i x) i := happly.symm
          _ ≤ ‖Dv x (g i x) i‖ := le_abs_self _
          _ ≤ ‖Dv x (g i x)‖ := PiLp.norm_apply_le (Dv x (g i x)) i
          _ ≤ ‖Dv x‖ * ‖g i x‖ := (Dv x).le_opNorm (g i x)
      nlinarith
  have hui_sq_le : ∀ i : Fin 3, ‖u i‖ ^ 2 ≤ ∫ x, ‖Dv x‖ ^ 2 := by
    intro i
    have hnorm_eq : ‖u i‖ ^ 2 = ∫ x, ‖g i x‖ ^ 2 := by
      change ‖(u i : Lp Euc3 2 ((volume : Measure Euc3).restrict (⊤ : Opens Euc3)))‖ ^ 2 = _
      have hlp := Lp.integral_norm_sq_eq_norm_sq
        (u i : Lp Euc3 2 ((volume : Measure Euc3).restrict (⊤ : Opens Euc3)))
      simpa [g, volume_restrict_top_euc3] using hlp.symm
    rw [hnorm_eq]
    exact integral_mono ((hg_lp i).integrable_norm_pow (by norm_num))
      (hDv_lp.integrable_norm_pow (by norm_num))
      fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hg_le_Dv i x) 2
  let K : ℝ := max (MeasureTheory.SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euc3)
    (2 : ℝ≥0∞).toReal) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hLi_int : ∀ i : Fin 3, ∫ x, ‖v x i‖ ^ 6 ≤ K ^ 6 * (∫ x, ‖Dv x‖ ^ 2) ^ 3 := by
    intro i
    have hL_bound : ‖TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u i)‖ ≤
        K * ‖u i‖ :=
      (TauCeti.D1p0.norm_sobolevEmbeddingL_le (by norm_num) inv_six_add_inv_finrank_fin3
        (u i)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hui_i := hu i
    generalize TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u i) = Li at *
    have hcongr : ∫ x, ‖v x i‖ ^ 6 = ∫ x, ‖(Li : Euc3 → ℝ) x‖ ^ 6 :=
      integral_congr_ae (hui_i.symm.fun_comp fun r : ℝ ↦ ‖r‖ ^ 6)
    have hL6 : ∫ x, ‖(Li : Euc3 → ℝ) x‖ ^ 6 = ‖Li‖ ^ 6 := by
      have hlp := Lp.integral_norm_rpow_eq_norm_rpow (p := (6 : ℝ≥0∞))
        (by norm_num) (by norm_num) Li
      simpa [volume_restrict_top_euc3] using hlp
    rw [hcongr, hL6]
    have hpow6 : ‖Li‖ ^ 6 ≤ (K * ‖u i‖) ^ 6 := pow_le_pow_left₀ (norm_nonneg Li) hL_bound 6
    have hring : (K * ‖u i‖) ^ 6 = K ^ 6 * (‖u i‖ ^ 2) ^ 3 := by ring
    exact hpow6.trans (hring.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (hui_sq_le i) 3) (pow_nonneg hK_pos.le 6)))
  have hv_int_le : ∫ x, ‖v x‖ ^ 6 ≤ 27 * K ^ 6 * (∫ x, ‖Dv x‖ ^ 2) ^ 3 := by
    have hv_mem : MemDotH1Vec3 v := ⟨u, hu⟩
    have hvi_int : ∀ i : Fin 3, Integrable (fun x ↦ ‖v x i‖ ^ 6) volume := fun i ↦ by
      have hui_i := hu i
      generalize TauCeti.D1p0.sobolevEmbeddingL inv_six_add_inv_finrank_fin3 (u i) = Li at hui_i
      have hL : MemLp ((Li : Euc3 → ℝ)) 6 volume := by
        simpa [volume_restrict_top_euc3] using Lp.memLp Li
      exact (hL.ae_eq hui_i).integrable_norm_pow (by norm_num)
    calc ∫ x, ‖v x‖ ^ 6
        ≤ ∫ x, (9 * ∑ i : Fin 3, ‖v x i‖ ^ 6) :=
          integral_mono hv_mem.integrable_norm_pow_six ((integrable_fin3_sum hvi_int).const_mul 9)
            fun x ↦ norm_pow_six_euc3_le (v x)
      _ = 9 * ∑ i : Fin 3, ∫ x, ‖v x i‖ ^ 6 := by rw [integral_const_mul, integral_fin3_sum hvi_int]
      _ ≤ 9 * ∑ _i : Fin 3, (K ^ 6 * (∫ x, ‖Dv x‖ ^ 2) ^ 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hLi_int i) (by norm_num)
      _ = 27 * K ^ 6 * (∫ x, ‖Dv x‖ ^ 2) ^ 3 := by simp [Finset.sum_const]; ring
  refine ⟨Dv, hweak, hDv_lp, ?_⟩
  have hD_nonneg : 0 ≤ ∫ x, ‖Dv x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hv_nonneg : 0 ≤ ∫ x, ‖v x‖ ^ 6 := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 6
  have hrhs_eq : (27 * K ^ 6 * (∫ x, ‖Dv x‖ ^ 2) ^ 3) ^ (1 / 3 : ℝ) =
      3 * K ^ 2 * ∫ x, ‖Dv x‖ ^ 2 := by
    have hcube : 27 * K ^ 6 * (∫ x, ‖Dv x‖ ^ 2) ^ 3 = (3 * K ^ 2 * ∫ x, ‖Dv x‖ ^ 2) ^ (3 : ℕ) := by
      ring
    rw [hcube, ← Real.rpow_natCast (3 * K ^ 2 * ∫ x, ‖Dv x‖ ^ 2) 3,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [gagliardoNirenbergSobolevConst3D_def]
  change (∫ x, ‖v x‖ ^ 6) ^ (1 / 3 : ℝ) ≤ 3 * K ^ 2 * ∫ x, ‖Dv x‖ ^ 2
  rw [← hrhs_eq]
  exact Real.rpow_le_rpow hv_nonneg hv_int_le (by positivity)

/-- **Vector Gagliardo–Nirenberg–Sobolev inequality in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$
(explicit universal constant).** For every $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and every
weak Fréchet derivative $D v$ of $v$ on $\mathbb{R}^3$,
$(\int \|v\|^6)^{1/3} \le C_3 \int \|D v\|^2$ with the $v$-independent positive constant
$C_3 = \mathrm{gagliardoNirenbergSobolevConst3D}$. -/
theorem MemDotH1Vec3.gagliardoNirenbergSobolev
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hv : MemDotH1Vec3 v) (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) :
    (∫ x, ‖v x‖ ^ 6) ^ (1 / 3 : ℝ) ≤
      gagliardoNirenbergSobolevConst3D * ∫ x, ‖Dv x‖ ^ 2 := by
  obtain ⟨Dv₀, hDv₀, _, hGNS⟩ := hv.exists_hasWeakFDerivOn_const
  have hae_D : Dv₀ =ᵐ[volume] Dv := by
    simpa [volume_restrict_top_euc3] using hDv₀.ae_eq hDv
  have hint_eq : ∫ x, ‖Dv₀ x‖ ^ 2 = ∫ x, ‖Dv x‖ ^ 2 :=
    integral_congr_ae (hae_D.fun_comp fun A : Euc3 →L[ℝ] Euc3 ↦ ‖A‖ ^ 2)
  rwa [hint_eq] at hGNS

/-- **Vector Gagliardo–Nirenberg–Sobolev inequality in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$
(uniform constant).** There exists a universal constant $C > 0$, independent of $v$, such that for
every $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and every weak Fréchet derivative $D v$ of $v$
on $\mathbb{R}^3$, $(\int \|v\|^6)^{1/3} \le C \int \|D v\|^2$. -/
theorem exists_gagliardoNirenbergSobolev_dotH1Vec3 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (Dv : EuclideanSpace ℝ (Fin 3) →
          (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))),
        MemDotH1Vec3 v →
        TauCeti.HasWeakFDerivOn volume ⊤ v Dv →
        (∫ x, ‖v x‖ ^ 6) ^ (1 / 3 : ℝ) ≤ C * ∫ x, ‖Dv x‖ ^ 2 :=
  ⟨gagliardoNirenbergSobolevConst3D, gagliardoNirenbergSobolevConst3D_pos,
    fun _ _ hv hDv ↦ hv.gagliardoNirenbergSobolev hDv⟩

/-- **Existence of an $L^2$ weak Fréchet derivative in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$.**
Every $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ admits a weak Fréchet derivative
$D v \in L^2(\mathbb{R}^3; \mathcal{L}(\mathbb{R}^3, \mathbb{R}^3))$, together with an
instantiation of $(\int \|v\|^6)^{1/3} \le C \int \|D v\|^2$ for a positive constant $C > 0$.
For the uniform vector Gagliardo–Nirenberg–Sobolev inequality with a $v$-independent universal
constant, see `MemDotH1Vec3.gagliardoNirenbergSobolev` and
`exists_gagliardoNirenbergSobolev_dotH1Vec3`. -/
theorem MemDotH1Vec3.exists_hasWeakFDerivOn
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : MemDotH1Vec3 v) :
    ∃ Dv : EuclideanSpace ℝ (Fin 3) →
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      TauCeti.HasWeakFDerivOn volume ⊤ v Dv ∧
      MemLp Dv 2 volume ∧
      ∃ C : ℝ, 0 < C ∧ (∫ x, ‖v x‖ ^ 6) ^ (1 / 3 : ℝ) ≤ C * ∫ x, ‖Dv x‖ ^ 2 := by
  obtain ⟨Dv, hDv, hDv_lp, hGNS⟩ := hv.exists_hasWeakFDerivOn_const
  exact ⟨Dv, hDv, hDv_lp, gagliardoNirenbergSobolevConst3D,
    gagliardoNirenbergSobolevConst3D_pos, hGNS⟩

/-- Every weak Fréchet derivative $D v$ of a vector field $v \in \dot{H}^1(\mathbb{R}^3;
\mathbb{R}^3)$ belongs to $L^2(\mathbb{R}^3)$. -/
theorem MemDotH1Vec3.memLp_weakFDeriv
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hv : MemDotH1Vec3 v) (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) :
    MemLp Dv 2 volume := by
  obtain ⟨Dv₀, hDv₀, hlp₀, _⟩ := hv.exists_hasWeakFDerivOn
  have hae : Dv₀ =ᵐ[volume] Dv := by
    simpa [volume_restrict_top_euc3] using hDv₀.ae_eq hDv
  exact hlp₀.ae_eq hae

/-- **Zero-gradient rigidity in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ ($L^2$-integral form).**
If $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ has weak Fréchet derivative $D v$ satisfying
$\int \|D v\|^2 = 0$, then $v = 0$ almost everywhere on $\mathbb{R}^3$. -/
theorem ae_eq_zero_of_memDotH1Vec3_of_integral_norm_sq_eq_zero
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hv : MemDotH1Vec3 v) (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv)
    (hzero : ∫ x, ‖Dv x‖ ^ 2 = 0) : v =ᵐ[volume] 0 := by
  have hGNS := hv.gagliardoNirenbergSobolev hDv
  rw [hzero, mul_zero] at hGNS
  have hv_int_nonneg : 0 ≤ ∫ x, ‖v x‖ ^ 6 := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 6
  have hv_int_zero : ∫ x, ‖v x‖ ^ 6 = 0 := by
    by_contra hne
    have hpos : 0 < ∫ x, ‖v x‖ ^ 6 := lt_of_le_of_ne hv_int_nonneg (Ne.symm hne)
    linarith [Real.rpow_pos_of_pos hpos (1 / 3 : ℝ)]
  have hae6 : (fun x ↦ ‖v x‖ ^ 6) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 6)
      hv.integrable_norm_pow_six).mp hv_int_zero
  filter_upwards [hae6] with x hx
  simpa using hx

/-- **Zero-gradient rigidity in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ (almost-everywhere form).**
If $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ has weak Fréchet derivative $D v = 0$ almost
everywhere, then $v = 0$ almost everywhere on $\mathbb{R}^3$. -/
theorem ae_eq_zero_of_memDotH1Vec3_of_fderiv_ae_zero
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hv : MemDotH1Vec3 v) (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv)
    (hzero : Dv =ᵐ[volume] 0) : v =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_memDotH1Vec3_of_integral_norm_sq_eq_zero hv hDv ?_
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hzero] with x hx
  simp [hx]

/-- **Continuous zero-gradient rigidity in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$.** If a
continuous vector field $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ has weak Fréchet derivative
$D v = 0$ almost everywhere, then $v = 0$ everywhere on $\mathbb{R}^3$. -/
theorem eq_zero_of_memDotH1Vec3_of_continuous
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hv : MemDotH1Vec3 v) (hcont : Continuous v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) (hzero : Dv =ᵐ[volume] 0) : v = 0 :=
  (Continuous.ae_eq_iff_eq volume hcont continuous_zero).mp
    (ae_eq_zero_of_memDotH1Vec3_of_fderiv_ae_zero hv hDv hzero)

end DotH1Space

/-! ### Smooth compactly supported solenoidal $\dot{H}^1$ witness -/

section SolenoidalBump

private def solenoidalBumpCutoff : ContDiffBump (0 : Euc3) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private def solenoidalBumpPotential (x : Euc3) : ℝ :=
  x 1 * solenoidalBumpCutoff x

private lemma contDiff_solenoidalBumpPotential : ContDiff ℝ ∞ solenoidalBumpPotential :=
  ((EuclideanSpace.proj (1 : Fin 3)).contDiff).mul solenoidalBumpCutoff.contDiff

/-- Smooth compactly supported nonzero solenoidal test field
$w(x) = (-\partial_1(x_1 b(x)), \partial_0(x_1 b(x)), 0)$ on $\mathbb{R}^3$. -/
def solenoidalBump3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-fderiv ℝ solenoidalBumpPotential x (EuclideanSpace.single 1 1)) • EuclideanSpace.single 0 1 +
    (fderiv ℝ solenoidalBumpPotential x (EuclideanSpace.single 0 1)) • EuclideanSpace.single 1 1

/-- Smoothness ($C^\infty$) of `solenoidalBump3D` on $\mathbb{R}^3$. -/
theorem contDiff_solenoidalBump3D : ContDiff ℝ ∞ solenoidalBump3D := by
  have hd : ∀ j : Fin 3,
      ContDiff ℝ ∞ (fun x ↦ fderiv ℝ solenoidalBumpPotential x (EuclideanSpace.single j 1)) :=
    fun j ↦ (contDiff_solenoidalBumpPotential.fderiv_right (by simp)).clm_apply contDiff_const
  exact ((hd 1).neg.smul contDiff_const).add ((hd 0).smul contDiff_const)

/-- Compact support of `solenoidalBump3D` in $\mathbb{R}^3$. -/
theorem hasCompactSupport_solenoidalBump3D : HasCompactSupport solenoidalBump3D := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc3) 2) ?_
  intro x hx; by_contra hxball
  have hopen : IsOpen (Metric.closedBall (0 : Euc3) 2)ᶜ := isClosed_closedBall.isOpen_compl
  have heq : solenoidalBumpPotential =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hxball] with y hy
    have hle : 2 ≤ dist y 0 := le_of_not_ge (by simpa [Metric.mem_closedBall] using hy)
    simp [solenoidalBumpPotential, solenoidalBumpCutoff.zero_of_le_dist hle]
  have hf0 : fderiv ℝ solenoidalBumpPotential x = 0 := by simpa using heq.fderiv_eq
  exact hx (by simp [solenoidalBump3D, hf0])

/-- Cocompact decay $w(x) \to 0$ as $\|x\| \to \infty$ for `solenoidalBump3D`. -/
theorem tendsto_solenoidalBump3D_cocompact :
    Filter.Tendsto solenoidalBump3D
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  rw [Filter.tendsto_def]; intro s hs
  exact Filter.mem_cocompact.mpr ⟨tsupport solenoidalBump3D,
    hasCompactSupport_solenoidalBump3D.isCompact, fun x hx ↦ by
      rw [mem_preimage, image_eq_zero_of_notMem_tsupport hx]
      exact mem_of_mem_nhds hs⟩

/-- Classical divergence-freeness of `solenoidalBump3D` on all of $\mathbb{R}^3$. -/
theorem isClassicalDivergenceFreeOn_solenoidalBump3D :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ solenoidalBump3D := by
  refine ⟨(contDiff_solenoidalBump3D.differentiable (by simp)).differentiableOn, fun x _ ↦ ?_⟩
  let e : Fin 3 → Euc3 := fun j ↦ EuclideanSpace.single j 1
  have hψ2 : ContDiff ℝ 2 solenoidalBumpPotential :=
    contDiff_solenoidalBumpPotential.of_le (by simp)
  have hDψ_c1 : ContDiff ℝ 1 (fderiv ℝ solenoidalBumpPotential) :=
    hψ2.fderiv_right (m := 1) (by norm_num)
  have hDψ_diff : DifferentiableAt ℝ (fderiv ℝ solenoidalBumpPotential) x :=
    hDψ_c1.differentiable one_ne_zero x
  have hsymm := (hψ2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hd_j : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ solenoidalBumpPotential y (e j)) x := fun j ↦
    hDψ_diff.clm_apply (differentiableAt_const _)
  have hsecond : ∀ (j k : Fin 3),
      fderiv ℝ (fun y ↦ fderiv ℝ solenoidalBumpPotential y (e j)) x (e k) =
        fderiv ℝ (fderiv ℝ solenoidalBumpPotential) x (e k) (e j) := by
    intro j k
    have hc := ((ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x
      hDψ_diff.hasFDerivAt).fderiv
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (e j)) ∘
      (fderiv ℝ solenoidalBumpPotential)) x (e k) = _
    rw [hc]; rfl
  rw [TauCeti.PDE.pointwiseDiv_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ), Fin.sum_univ_three]
  simp only [EuclideanSpace.basisFun_apply]
  have hfderiv_w : ∀ v : Euc3, fderiv ℝ solenoidalBump3D x v =
      (-fderiv ℝ (fun y ↦ fderiv ℝ solenoidalBumpPotential y (e 1)) x v) • e 0 +
        (fderiv ℝ (fun y ↦ fderiv ℝ solenoidalBumpPotential y (e 0)) x v) • e 1 := by
    intro v
    have h1 : HasFDerivAt (fun y ↦ (-fderiv ℝ solenoidalBumpPotential y (e 1)) • e 0)
        ((-fderiv ℝ (fun y ↦ fderiv ℝ solenoidalBumpPotential y (e 1)) x).smulRight (e 0)) x :=
      (hd_j 1).hasFDerivAt.neg.smul_const (e 0)
    have h2 : HasFDerivAt (fun y ↦ (fderiv ℝ solenoidalBumpPotential y (e 0)) • e 1)
        ((fderiv ℝ (fun y ↦ fderiv ℝ solenoidalBumpPotential y (e 0)) x).smulRight (e 1)) x :=
      (hd_j 0).hasFDerivAt.smul_const (e 1)
    have h12 := (h1.add h2).fderiv
    have heq_fn : solenoidalBump3D =
        (fun y ↦ (-fderiv ℝ solenoidalBumpPotential y (e 1)) • e 0) +
          (fun y ↦ (fderiv ℝ solenoidalBumpPotential y (e 0)) • e 1) := rfl
    rw [heq_fn, h12]; simp
  have h01 := hsecond 1 0; have h10 := hsecond 0 1; have hs := hsymm.eq (e 0) (e 1)
  simp only [e] at h01 h10 hs
  simp [ContinuousLinearMap.coe_coe, hfderiv_w, e, inner_add_right, real_inner_smul_right,
    EuclideanSpace.inner_single_right, h01, h10, hs]

/-- Weak divergence-freeness of `solenoidalBump3D` on $\mathbb{R}^3$. -/
theorem isWeakDivergenceFreeOn_solenoidalBump3D :
    TauCeti.PDE.IsWeakDivergenceFreeOn volume ⊤ solenoidalBump3D :=
  isClassicalDivergenceFreeOn_solenoidalBump3D.isWeakDivergenceFreeOn
    (contDiff_solenoidalBump3D.of_le (by simp)).contDiffOn

/-- Membership of `solenoidalBump3D` in the homogeneous velocity space
$\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem memDotH1Vec3_solenoidalBump3D : MemDotH1Vec3 solenoidalBump3D :=
  memDotH1Vec3_of_contDiff_hasCompactSupport contDiff_solenoidalBump3D
    hasCompactSupport_solenoidalBump3D

/-- Non-degeneracy of `solenoidalBump3D` at the origin: $w(0) = (-1, 0, 0) \ne 0$. -/
theorem solenoidalBump3D_zero_ne_zero : solenoidalBump3D 0 ≠ 0 := by
  have heq : solenoidalBumpPotential =ᶠ[𝓝 (0 : Euc3)] EuclideanSpace.proj (1 : Fin 3) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Euc3) zero_lt_one] with y hy
    have hc : solenoidalBumpCutoff y = 1 :=
      solenoidalBumpCutoff.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [solenoidalBumpPotential, hc]
  have hf : fderiv ℝ solenoidalBumpPotential 0 = EuclideanSpace.proj (1 : Fin 3) := by
    rw [heq.fderiv_eq, ContinuousLinearMap.fderiv (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))]
  intro h0
  have h0_coord := congrArg (fun y : Euc3 ↦ y 0) h0
  simp [solenoidalBump3D, hf] at h0_coord

end SolenoidalBump

end IncompressibleNavierStokes
