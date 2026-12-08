module

public import PaperLib.Geometry.Lorentzian.WickMetric
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Geodesic

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Pseudo-Riemannian Hessians, d'Alembertian, and Soliton Calculus

Metric-gradient Hessian operator, Hessian bilinear form, d'Alembertian, smooth Ricci endomorphism
section, and curvature/contraction identities for $\eta$-Ricci, gradient $\eta$-Ricci, gradient
Einstein, and gradient $m$-quasi-Einstein solitons on smooth pseudo-Riemannian manifolds
(`TauCeti.Manifold.ContMDiffNondegenerateMetric`, without `[RiemannianBundle]`).

## Main declarations

- `TauCeti.Manifold.lorentzGrad_const`, `ContMDiffNondegenerateMetric.hessianOp`,
  `ContMDiffNondegenerateMetric.hessian`, `ContMDiffNondegenerateMetric.dalembertian`:
  pseudo-Riemannian Hessian operator, Hessian bilinear form, d'Alembertian, directional-derivative
  formula, symmetry, self-adjointness, metric Lie-derivative bridge, and `metricTrace` bridge.
- `ContMDiffNondegenerateMetric.ricciOpCLM`, `ContMDiffNondegenerateMetric.contMDiff_ricciOpCLM`:
  the Ricci operator as a smooth continuous-linear-map bundle section.
- `TauCeti.Manifold.IsSteadySoliton`, `TauCeti.Manifold.IsShrinkingSoliton`,
  `TauCeti.Manifold.IsExpandingSoliton`, `ContMDiffNondegenerateMetric.IsEtaRicciSoliton`,
  `ContMDiffNondegenerateMetric.IsGradientEtaRicciSoliton`,
  `ContMDiffNondegenerateMetric.IsGradientEinsteinSoliton`,
  `ContMDiffNondegenerateMetric.IsGradientMQuasiEinsteinSoliton`: pseudo-Riemannian soliton
  predicates and regime classifications.
- `isGradientEtaRicciSoliton_iff_isEtaRicciSoliton_lorentzGrad`,
  `IsEtaRicciSoliton.divVec_add_scalarCurvature`,
  `leviCivitaConnection_lorentzGrad_of_isGradientEtaRicciSoliton`,
  `curvatureOperator_lorentzGrad_of_isGradientEtaRicciSoliton`,
  `leviCivitaConnection_lorentzGrad_of_isGradientEinsteinSoliton`,
  `dalembertian_of_isGradientEinsteinSoliton`,
  `curvatureOperator_lorentzGrad_of_isGradientEinsteinSoliton`,
  `leviCivitaConnection_lorentzGrad_of_isGradientMQuasiEinsteinSoliton`,
  `curvatureOperator_lorentzGrad_of_isGradientMQuasiEinsteinSoliton`,
  `hom_eq_of_rankOne_add_smul`, `trace_hom_sub_swap_of_rankOne_add_smul`: operator forms, gradient
  bridges, trace equations, soliton curvature identities, and rank-1 plus scalar endomorphism
  covariant-derivative and trace-contraction formulas.
- `TauCeti.Manifold.minkowskiBilin4CLM`, `TauCeti.Manifold.minkowskiBilin4`,
  `TauCeti.Manifold.minkowskiMetric4`, `TauCeti.Manifold.isLorentzianMetric_minkowskiMetric4`,
  `TauCeti.Manifold.isGradientEinsteinSoliton_minkowskiMetric4_zero`,
  `TauCeti.Manifold.isGradientEtaRicciSoliton_minkowskiMetric4_zero`,
  `TauCeti.Manifold.hessian_minkowskiMetric4_timeSq_e0`,
  `TauCeti.Manifold.not_isGradientEinsteinSoliton_minkowskiMetric4_timeSq`: four-dimensional
  Minkowski spacetime witnesses.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Constant Metric Gradients and Soliton Regime Predicates -/

section Regimes
/-- A soliton constant `β₂` in the plus-convention soliton equation is **steady** if `β₂ = 0`. -/
def IsSteadySoliton (β₂ : ℝ) : Prop := β₂ = 0

/-- Unfolding lemma for `TauCeti.Manifold.IsSteadySoliton`. -/
theorem isSteadySoliton_def (β₂ : ℝ) : IsSteadySoliton β₂ ↔ β₂ = 0 := Iff.rfl

/-- Simp characterization of `IsSteadySoliton`. -/
@[simp, grind =] theorem isSteadySoliton_iff (β₂ : ℝ) : IsSteadySoliton β₂ ↔ β₂ = 0 := Iff.rfl

/-- A soliton constant `β₂` in the plus-convention soliton equation is **shrinking** if `β₂ < 0`. -/
def IsShrinkingSoliton (β₂ : ℝ) : Prop := β₂ < 0

/-- Unfolding lemma for `TauCeti.Manifold.IsShrinkingSoliton`. -/
theorem isShrinkingSoliton_def (β₂ : ℝ) : IsShrinkingSoliton β₂ ↔ β₂ < 0 := Iff.rfl

/-- Simp characterization of `IsShrinkingSoliton`. -/
@[simp, grind =] theorem isShrinkingSoliton_iff (β₂ : ℝ) : IsShrinkingSoliton β₂ ↔ β₂ < 0 := Iff.rfl

/-- A soliton constant `β₂` in the plus-convention soliton equation is **expanding** if `0 < β₂`. -/
def IsExpandingSoliton (β₂ : ℝ) : Prop := 0 < β₂

/-- Unfolding lemma for `TauCeti.Manifold.IsExpandingSoliton`. -/
theorem isExpandingSoliton_def (β₂ : ℝ) : IsExpandingSoliton β₂ ↔ 0 < β₂ := Iff.rfl

/-- Simp characterization of `IsExpandingSoliton`. -/
@[simp, grind =] theorem isExpandingSoliton_iff (β₂ : ℝ) : IsExpandingSoliton β₂ ↔ 0 < β₂ := Iff.rfl
end Regimes

section LorentzGradConst
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- The metric gradient of a constant scalar function vanishes identically. -/
@[simp] theorem lorentzGrad_const (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (c : ℝ) :
    lorentzGrad g (fun _ : M ↦ c) = 0 := by
  funext x; rw [lorentzGrad_def, mvfderiv_const]; exact map_zero (g.sharp x)
end LorentzGradConst

/-! ### 2. Pseudo-Riemannian Hessian Operator, Hessian Form, and d'Alembertian -/

namespace ContMDiffNondegenerateMetric

section HessianAndDalembertian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The **pseudo-Riemannian Hessian operator** `H_g ψ(x) : T_x M →L[ℝ] T_x M` sending `u` to
`∇_u (grad_g ψ)(x)`. -/
def hessianOp (ψ : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  g.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g ψ) x

/-- Unfolding lemma for `hessianOp`. -/
theorem hessianOp_def (ψ : M → ℝ) (x : M) :
    g.hessianOp ψ x = g.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g ψ) x := rfl

/-- Pointwise evaluation of `hessianOp`. -/
@[simp, grind =] theorem hessianOp_apply (ψ : M → ℝ) (x : M) (u : TangentSpace I x) :
    g.hessianOp ψ x u = g.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g ψ) x u := rfl

/-- The Hessian operator of a constant function vanishes at every point. -/
@[simp] theorem hessianOp_const (c : ℝ) (x : M) : g.hessianOp (fun _ : M ↦ c) x = 0 := by
  rw [hessianOp_def, lorentzGrad_const, g.leviCivitaConnection.zero, Pi.zero_apply]

/-- The **pseudo-Riemannian Hessian bilinear form** `Hess_g ψ(x)(u, v) = g_x(∇_u(grad_g ψ), v)`. -/
def hessian (ψ : M → ℝ) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (g x).toBilinForm.compLeft (g.hessianOp ψ x).toLinearMap

/-- Unfolding lemma for `hessian`. -/
theorem hessian_def (ψ : M → ℝ) (x : M) :
    g.hessian ψ x = (g x).toBilinForm.compLeft (g.hessianOp ψ x).toLinearMap := rfl

/-- Pointwise evaluation of `hessian`. -/
@[simp, grind =] theorem hessian_apply (ψ : M → ℝ) (x : M) (u v : TangentSpace I x) :
    g.hessian ψ x u v = g x (g.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g ψ) x u) v := rfl

/-- The Hessian bilinear form of a constant function vanishes at every point. -/
@[simp] theorem hessian_const (c : ℝ) (x : M) : g.hessian (fun _ : M ↦ c) x = 0 := by
  ext u v; simp [g.leviCivitaConnection.zero]

/-- The **d'Alembertian** (pseudo-Riemannian Laplace--Beltrami operator)
`□_g ψ(x) = div_∇(grad_g ψ)(x)`. -/
def dalembertian (ψ : M → ℝ) (x : M) : ℝ :=
  TauCeti.Manifold.divVec g.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g ψ) x

/-- Unfolding lemma for `dalembertian`. -/
theorem dalembertian_def (ψ : M → ℝ) (x : M) :
    g.dalembertian ψ x =
      TauCeti.Manifold.divVec g.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g ψ) x := rfl

/-- The d'Alembertian equals the trace of `hessianOp`. -/
theorem dalembertian_eq_trace_hessianOp (ψ : M → ℝ) (x : M) :
    g.dalembertian ψ x = LinearMap.trace ℝ (TangentSpace I x) (g.hessianOp ψ x).toLinearMap := by
  rw [dalembertian_def, divVec_def, hessianOp_def]

/-- The d'Alembertian of a constant function vanishes at every point. -/
@[simp] theorem dalembertian_const (c : ℝ) (x : M) : g.dalembertian (fun _ : M ↦ c) x = 0 := by
  rw [dalembertian_def, lorentzGrad_const, divVec_zero]

/-- **Second-derivative formula for `hessian`** on vector fields:
`Hess_g ψ(x)(V_x, W_x) = d(y ↦ dψ_y(W_y))_x(V_x) - dψ_x(∇_{V_x} W)`. -/
theorem hessian_apply_eq_mvfderiv_sub {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (V : Π y : M, TangentSpace I y) {W : Π y : M, TangentSpace I y} {x : M}
    (hW : MDiffAt (T% W) x) :
    g.hessian ψ x (V x) (W x) =
      mvfderiv I (fun y ↦ mvfderiv I ψ y (W y)) x (V x) -
        mvfderiv I ψ x (g.leviCivitaConnection W x (V x)) := by
  have hgrad : MDiffAt (T% (lorentzGrad g ψ)) x :=
    (contMDiff_lorentzGrad g hψ).mdifferentiableAt (by simp)
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    hgrad hW (V x)
  have hfun : (fun y ↦ g y (lorentzGrad g ψ y) (W y)) = fun y ↦ mvfderiv I ψ y (W y) :=
    funext fun y ↦ apply_lorentzGrad_apply g ψ y (W y)
  rw [hfun, apply_lorentzGrad_apply] at hm; rw [hessian_apply]; linarith

/-- **Symmetry of the pseudo-Riemannian Hessian**: `Hess_g ψ(x)(u, v) = Hess_g ψ(x)(v, u)`. -/
theorem hessian_comm {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (x : M) (u v : TangentSpace I x) :
    g.hessian ψ x u v = g.hessian ψ x v u := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let U := extend E u; let V := extend E v
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hUV := g.hessian_apply_eq_mvfderiv_sub hψ U hV
  have hVU := g.hessian_apply_eq_mvfderiv_sub hψ V hU
  have hcomm := mvfderiv_mlieBracket (hψ x) (by simp) hU hV
  have ht := (torsion_eq_zero_iff g.leviCivitaConnection).1
    g.isLeviCivitaConnection_leviCivitaConnection.torsion hU hV
  have hsub : mvfderiv I ψ x (g.leviCivitaConnection V x (U x)) -
      mvfderiv I ψ x (g.leviCivitaConnection U x (V x)) =
      mvfderiv I ψ x (mlieBracket I U V x) := by rw [← map_sub, ht]
  simp only [U, V, extend_apply_self] at hUV hVU hcomm hsub; linarith

/-- For a `C^∞` function `ψ`, `g.hessian ψ x` is a symmetric bilinear form. -/
theorem hessian_isSymm {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (x : M) : (g.hessian ψ x).IsSymm :=
  ⟨g.hessian_comm hψ x⟩

/-- **Metric self-adjointness of `hessianOp`**:
`g_x(∇_u(grad_g ψ), v) = g_x(u, ∇_v(grad_g ψ))` for `C^∞` `ψ`. -/
theorem apply_leviCivitaConnection_lorentzGrad_comm {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (x : M) (u v : TangentSpace I x) :
    g x (g.leviCivitaConnection (lorentzGrad g ψ) x u) v =
      g x u (g.leviCivitaConnection (lorentzGrad g ψ) x v) := by
  rw [← g.hessian_apply, g.hessian_comm hψ x u v, g.hessian_apply, g.apply_comm]

/-- Pointwise evaluation `(𝓛_{grad_g ψ} g)_x(u, v) = 2 Hess_g ψ(x)(u, v)`. -/
theorem lieDerivMetric_lorentzGrad_apply {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (x : M) (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection (lorentzGrad g ψ) x u v = 2 * g.hessian ψ x u v := by
  rw [g.lieDerivMetric_apply, g.apply_comm x u, ← g.hessian_apply, ← g.hessian_apply,
    g.hessian_comm hψ x v u]; ring

/-- **Metric Lie derivative along `grad_g ψ` equals twice the Hessian**:
`𝓛_{grad_g ψ} g = 2 • Hess_g ψ`. -/
theorem lieDerivMetric_lorentzGrad_eq_two_smul_hessian {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (x : M) :
    g.lieDerivMetric g.leviCivitaConnection (lorentzGrad g ψ) x = (2 : ℝ) • g.hessian ψ x := by
  ext u v
  simpa only [LinearMap.smul_apply, smul_eq_mul] using g.lieDerivMetric_lorentzGrad_apply hψ x u v

/-- **Metric trace of the Hessian equals the d'Alembertian**: `tr_{g_x}(Hess_g ψ(x)) = □_g ψ(x)`. -/
theorem metricTrace_hessian_eq_dalembertian (ψ : M → ℝ) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (g.hessian ψ x) = g.dalembertian ψ x := by
  rw [hessian_def, LinearMap.BilinForm.metricTrace_compLeft, dalembertian_eq_trace_hessianOp]

/-- Action of the Levi-Civita curvature operator on `grad_g ψ`. -/
theorem curvatureOperator_lorentzGrad_apply (X Y : Π y : M, TangentSpace I y) (ψ : M → ℝ) (x : M) :
    g.leviCivitaConnection.curvatureOperator X Y (lorentzGrad g ψ) x =
      g.leviCivitaConnection (fun y ↦ g.leviCivitaConnection (lorentzGrad g ψ) y (Y y)) x (X x) -
        g.leviCivitaConnection (fun y ↦ g.leviCivitaConnection (lorentzGrad g ψ) y (X y)) x (Y x) -
        g.leviCivitaConnection (lorentzGrad g ψ) x (mlieBracket I X Y x) :=
  g.leviCivitaConnection.curvatureOperator_apply X Y (lorentzGrad g ψ) x

/-- If `ρ` differentiable at `x` has constant `g`-squared norm `g_y(ρ_y, ρ_y) = c`, then
`g_x(ρ_x, ∇_u ρ) = 0` for all `u`. -/
theorem apply_leviCivitaConnection_self_eq_zero_of_const_norm
    {ρ : Π y : M, TangentSpace I y} {c : ℝ} {x : M}
    (hρ : MDiffAt (T% ρ) x) (hnorm : ∀ y : M, g y (ρ y) (ρ y) = c) (u : TangentSpace I x) :
    g x (ρ x) (g.leviCivitaConnection ρ x u) = 0 := by
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hρ hρ u
  have hfun : (fun y ↦ g y (ρ y) (ρ y)) = fun _ : M ↦ c := funext hnorm
  rw [hfun, mvfderiv_const, zero_apply, g.apply_comm x (g.leviCivitaConnection ρ x u)] at hm
  linarith

/-- **General torsion-free curvature identity for a covariant derivative prescribed by an
endomorphism**: if `P` is `C^∞` and `∇_u Z = P_x(u)`, then `R(X, Y) Z = (∇_X P)(Y) - (∇_Y P)(X)`. -/
theorem curvatureOperator_of_leviCivitaConnection_eq {Z X Y : Π y : M, TangentSpace I y}
    {P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (P y)))
    (hZP : ∀ (y : M) (u : TangentSpace I y), g.leviCivitaConnection Z y u = P y u)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    g.leviCivitaConnection.curvatureOperator X Y Z x =
      g.leviCivitaConnection.hom g.leviCivitaConnection P x (X x) (Y x) -
        g.leviCivitaConnection.hom g.leviCivitaConnection P x (Y x) (X x) := by
  have hPd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (P y)) x :=
    (hP x).mdifferentiableAt (by simp)
  have hXd : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hZY : (fun y ↦ g.leviCivitaConnection Z y (Y y)) = fun y ↦ P y (Y y) := funext (hZP · _)
  have hZX : (fun y ↦ g.leviCivitaConnection Z y (X y)) = fun y ↦ P y (X y) := funext (hZP · _)
  have hhomXY := g.leviCivitaConnection.hom_apply g.leviCivitaConnection hPd hYd (X x)
  have hhomYX := g.leviCivitaConnection.hom_apply g.leviCivitaConnection hPd hXd (Y x)
  have ht := (torsion_eq_zero_iff g.leviCivitaConnection).1
    g.isLeviCivitaConnection_leviCivitaConnection.torsion hXd hYd
  rw [g.leviCivitaConnection.curvatureOperator_apply, hZY, hZX, hZP x (mlieBracket I X Y x),
    hhomXY, hhomYX, ← ht, map_sub]; abel

end HessianAndDalembertian

/-! ### 3. Ricci Operator as a Smooth Continuous-Linear-Map Bundle Section -/

section RicciOpCLM
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The **Ricci operator** `Q_x : T_x M →L[ℝ] T_x M` raising the first index of the Levi-Civita
Ricci tensor via `g` as a continuous linear endomorphism. -/
def ricciOpCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (g.ricciOp g.leviCivitaConnection x).toContinuousLinearMap

/-- Unfolding lemma for `ricciOpCLM`. -/
theorem ricciOpCLM_def (x : M) :
    g.ricciOpCLM x = (g.ricciOp g.leviCivitaConnection x).toContinuousLinearMap := rfl

/-- Pointwise evaluation of `ricciOpCLM` in terms of `ricciOp`. -/
@[simp, grind =] theorem ricciOpCLM_apply (x : M) (u : TangentSpace I x) :
    g.ricciOpCLM x u = g.ricciOp g.leviCivitaConnection x u := rfl

/-- Pairing `ricciOpCLM` against `v` under `g` reproduces the Levi-Civita Ricci tensor. -/
@[grind =] theorem apply_ricciOpCLM_apply (x : M) (u v : TangentSpace I x) :
    g x (g.ricciOpCLM x u) v = g.leviCivitaConnection.ricciTensor x u v := by
  rw [ricciOpCLM_apply, g.apply_ricciOp_apply]

/-- Self-adjointness of `ricciOpCLM` with respect to `g`. -/
theorem apply_ricciOpCLM_comm (x : M) (u v : TangentSpace I x) :
    g x (g.ricciOpCLM x u) v = g x u (g.ricciOpCLM x v) :=
  g.isLeviCivitaConnection_leviCivitaConnection.apply_ricciOp_comm x u v

/-- The trace of `ricciOpCLM` equals the scalar curvature of `(M, g)`. -/
theorem trace_ricciOpCLM (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (g.ricciOpCLM x).toLinearMap =
      g.scalarCurvature g.leviCivitaConnection x := by
  rw [g.scalarCurvature_eq_trace_ricciOp]; rfl

/-- Characterization of `g.ricciOpCLM x u` by pairing against arbitrary tangent vectors. -/
theorem eq_ricciOpCLM_iff (x : M) (u w : TangentSpace I x) :
    w = g.ricciOpCLM x u ↔ ∀ v, g x w v = g.leviCivitaConnection.ricciTensor x u v := by
  refine ⟨fun h v ↦ h ▸ g.apply_ricciOpCLM_apply x u v, fun h ↦ ?_⟩
  rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun v ↦ ?_
  change g x (w - g.ricciOpCLM x u) v = 0
  rw [map_sub, sub_apply, h v, g.apply_ricciOpCLM_apply, sub_self]

/-- **Automatic `C^∞` smoothness of the Ricci operator** `ricciOpCLM` as a section of `Hom(TM, TM)`.
-/
theorem contMDiff_ricciOpCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (g.ricciOpCLM x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff g.ricciOpCLM).2 fun σ hσ ↦ ?_
  have hcovec : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        ((g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap (σ x))) := by
    refine (TauCeti.Manifold.contMDiff_hom_iff (W := Bundle.Trivial M ℝ)
      (fun x ↦ (g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap (σ x))).2 fun τ hτ ↦
      fun x ↦ contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, ?_⟩
    simpa [Trivial.eq_trivialization] using
      g.leviCivitaConnection.contMDiffAt_ricciTensor_apply (hσ x) (hτ x)
  refine (g.contMDiff_sharp le_rfl hcovec).congr fun x ↦ ?_
  apply congrArg (TotalSpace.mk' E x)
  refine ((g.eq_ricciOpCLM_iff x (σ x) _).2 fun v ↦ ?_).symm
  rw [g.apply_sharp_apply, ContinuousLinearMap.coe_coe, LinearMap.toContinuousBilinearMap_apply]
end RicciOpCLM

/-! ### 4. Pseudo-Riemannian Soliton Structures -/

section SolitonDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section ExplicitMetric
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- `(g, X, η, β₁, β₂)` is a **pseudo-Riemannian `η`-Ricci soliton** if `X` is `C^∞` and
`(𝓛_X g)_x(u, v) + 2 β₂ g_x(u, v) + 2 β₁ η_x(u) η_x(v) + 2 Ric_x(u, v) = 0` everywhere. -/
def IsEtaRicciSoliton (X : Π x : M, TangentSpace I x) (η : (x : M) → TangentSpace I x → ℝ)
    (β₁ β₂ : ℝ) : Prop :=
  CMDiff ∞ (T% X) ∧ ∀ (x : M) (u v : TangentSpace I x),
    g.lieDerivMetric g.leviCivitaConnection X x u v + 2 * β₂ * g x u v +
      2 * β₁ * η x u * η x v + 2 * g.leviCivitaConnection.ricciTensor x u v = 0

/-- Unfolding lemma for `IsEtaRicciSoliton`. -/
theorem isEtaRicciSoliton_def (X : Π x : M, TangentSpace I x) (η : (x : M) → TangentSpace I x → ℝ)
    (β₁ β₂ : ℝ) :
    g.IsEtaRicciSoliton X η β₁ β₂ ↔
      CMDiff ∞ (T% X) ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric g.leviCivitaConnection X x u v + 2 * β₂ * g x u v +
          2 * β₁ * η x u * η x v + 2 * g.leviCivitaConnection.ricciTensor x u v = 0 := Iff.rfl

/-- Simp characterization of `IsEtaRicciSoliton`. -/
@[simp, grind =] theorem isEtaRicciSoliton_iff (X : Π x : M, TangentSpace I x)
    (η : (x : M) → TangentSpace I x → ℝ) (β₁ β₂ : ℝ) :
    g.IsEtaRicciSoliton X η β₁ β₂ ↔
      CMDiff ∞ (T% X) ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric g.leviCivitaConnection X x u v + 2 * β₂ * g x u v +
          2 * β₁ * η x u * η x v + 2 * g.leviCivitaConnection.ricciTensor x u v = 0 := Iff.rfl

/-- `(g, ψ, η, β₁, β₂)` is a **gradient `η`-Ricci soliton** if `ψ` is `C^∞` and
`Hess_g ψ + Ric + β₂ g + β₁ η ⊗ η = 0` everywhere. -/
def IsGradientEtaRicciSoliton (ψ : M → ℝ) (η : (x : M) → TangentSpace I x → ℝ) (β₁ β₂ : ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ ψ ∧ ∀ (x : M) (u v : TangentSpace I x),
    g.hessian ψ x u v + g.leviCivitaConnection.ricciTensor x u v +
      β₂ * g x u v + β₁ * η x u * η x v = 0

/-- Unfolding lemma for `IsGradientEtaRicciSoliton`. -/
theorem isGradientEtaRicciSoliton_def (ψ : M → ℝ) (η : (x : M) → TangentSpace I x → ℝ)
    (β₁ β₂ : ℝ) :
    g.IsGradientEtaRicciSoliton ψ η β₁ β₂ ↔
      ContMDiff I 𝓘(ℝ) ∞ ψ ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.hessian ψ x u v + g.leviCivitaConnection.ricciTensor x u v +
          β₂ * g x u v + β₁ * η x u * η x v = 0 := Iff.rfl

/-- Simp characterization of `IsGradientEtaRicciSoliton`. -/
@[simp, grind =] theorem isGradientEtaRicciSoliton_iff (ψ : M → ℝ)
    (η : (x : M) → TangentSpace I x → ℝ) (β₁ β₂ : ℝ) :
    g.IsGradientEtaRicciSoliton ψ η β₁ β₂ ↔
      ContMDiff I 𝓘(ℝ) ∞ ψ ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.hessian ψ x u v + g.leviCivitaConnection.ricciTensor x u v +
          β₂ * g x u v + β₁ * η x u * η x v = 0 := Iff.rfl

/-- `(g, ψ, β₂)` is a **gradient Einstein soliton** if `ψ` is `C^∞` and
`Hess_g ψ + Ric + (β₂ - R / 2) g = 0` everywhere, where `R` is the scalar curvature. -/
def IsGradientEinsteinSoliton (ψ : M → ℝ) (β₂ : ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ ψ ∧ ∀ (x : M) (u v : TangentSpace I x),
    g.hessian ψ x u v + g.leviCivitaConnection.ricciTensor x u v +
      (β₂ - g.scalarCurvature g.leviCivitaConnection x / 2) * g x u v = 0

/-- Unfolding lemma for `IsGradientEinsteinSoliton`. -/
theorem isGradientEinsteinSoliton_def (ψ : M → ℝ) (β₂ : ℝ) :
    g.IsGradientEinsteinSoliton ψ β₂ ↔
      ContMDiff I 𝓘(ℝ) ∞ ψ ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.hessian ψ x u v + g.leviCivitaConnection.ricciTensor x u v +
          (β₂ - g.scalarCurvature g.leviCivitaConnection x / 2) * g x u v = 0 := Iff.rfl

/-- Simp characterization of `IsGradientEinsteinSoliton`. -/
@[simp, grind =] theorem isGradientEinsteinSoliton_iff (ψ : M → ℝ) (β₂ : ℝ) :
    g.IsGradientEinsteinSoliton ψ β₂ ↔
      ContMDiff I 𝓘(ℝ) ∞ ψ ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.hessian ψ x u v + g.leviCivitaConnection.ricciTensor x u v +
          (β₂ - g.scalarCurvature g.leviCivitaConnection x / 2) * g x u v = 0 := Iff.rfl

/-- `(g, ψ, m, β)` is a **gradient `m`-quasi-Einstein soliton** if `ψ` is `C^∞`, `m ≠ 0`, and
`Ric + Hess_g ψ = (1 / m) dψ ⊗ dψ + β g` everywhere. -/
def IsGradientMQuasiEinsteinSoliton (ψ : M → ℝ) (m β : ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ ψ ∧ m ≠ 0 ∧ ∀ (x : M) (u v : TangentSpace I x),
    g.leviCivitaConnection.ricciTensor x u v + g.hessian ψ x u v =
      (1 / m) * mvfderiv I ψ x u * mvfderiv I ψ x v + β * g x u v

/-- Unfolding lemma for `IsGradientMQuasiEinsteinSoliton`. -/
theorem isGradientMQuasiEinsteinSoliton_def (ψ : M → ℝ) (m β : ℝ) :
    g.IsGradientMQuasiEinsteinSoliton ψ m β ↔
      ContMDiff I 𝓘(ℝ) ∞ ψ ∧ m ≠ 0 ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x u v + g.hessian ψ x u v =
          (1 / m) * mvfderiv I ψ x u * mvfderiv I ψ x v + β * g x u v := Iff.rfl

/-- Simp characterization of `IsGradientMQuasiEinsteinSoliton`. -/
@[simp, grind =] theorem isGradientMQuasiEinsteinSoliton_iff (ψ : M → ℝ) (m β : ℝ) :
    g.IsGradientMQuasiEinsteinSoliton ψ m β ↔
      ContMDiff I 𝓘(ℝ) ∞ ψ ∧ m ≠ 0 ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x u v + g.hessian ψ x u v =
          (1 / m) * mvfderiv I ψ x u * mvfderiv I ψ x v + β * g x u v := Iff.rfl
end ExplicitMetric

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- Smoothness of the soliton vector field of an `η`-Ricci soliton. -/
theorem IsEtaRicciSoliton.contMDiff {X : Π x : M, TangentSpace I x}
    {η : (x : M) → TangentSpace I x → ℝ} {β₁ β₂ : ℝ}
    (hsol : g.IsEtaRicciSoliton X η β₁ β₂) : CMDiff ∞ (T% X) := hsol.1

/-- Pointwise tensor equation of an `η`-Ricci soliton. -/
theorem IsEtaRicciSoliton.soliton_eq {X : Π x : M, TangentSpace I x}
    {η : (x : M) → TangentSpace I x → ℝ} {β₁ β₂ : ℝ}
    (hsol : g.IsEtaRicciSoliton X η β₁ β₂) (x : M) (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection X x u v + 2 * β₂ * g x u v +
      2 * β₁ * η x u * η x v + 2 * g.leviCivitaConnection.ricciTensor x u v = 0 := hsol.2 x u v

/-- Smoothness of the potential function `ψ` of a gradient `η`-Ricci soliton. -/
theorem IsGradientEtaRicciSoliton.contMDiff {ψ : M → ℝ}
    {η : (x : M) → TangentSpace I x → ℝ} {β₁ β₂ : ℝ}
    (hsol : g.IsGradientEtaRicciSoliton ψ η β₁ β₂) : ContMDiff I 𝓘(ℝ) ∞ ψ := hsol.1

/-- Pointwise tensor equation of a gradient `η`-Ricci soliton. -/
theorem IsGradientEtaRicciSoliton.soliton_eq {ψ : M → ℝ}
    {η : (x : M) → TangentSpace I x → ℝ} {β₁ β₂ : ℝ}
    (hsol : g.IsGradientEtaRicciSoliton ψ η β₁ β₂) (x : M) (u v : TangentSpace I x) :
    g.hessian ψ x u v + g.leviCivitaConnection.ricciTensor x u v +
      β₂ * g x u v + β₁ * η x u * η x v = 0 := hsol.2 x u v

/-- Smoothness of the potential function `ψ` of a gradient Einstein soliton. -/
theorem IsGradientEinsteinSoliton.contMDiff {ψ : M → ℝ} {β₂ : ℝ}
    (hsol : g.IsGradientEinsteinSoliton ψ β₂) : ContMDiff I 𝓘(ℝ) ∞ ψ := hsol.1

/-- Pointwise tensor equation of a gradient Einstein soliton. -/
theorem IsGradientEinsteinSoliton.soliton_eq {ψ : M → ℝ} {β₂ : ℝ}
    (hsol : g.IsGradientEinsteinSoliton ψ β₂) (x : M) (u v : TangentSpace I x) :
    g.hessian ψ x u v + g.leviCivitaConnection.ricciTensor x u v +
      (β₂ - g.scalarCurvature g.leviCivitaConnection x / 2) * g x u v = 0 := hsol.2 x u v

/-- Smoothness of the potential function `ψ` of a gradient `m`-quasi-Einstein soliton. -/
theorem IsGradientMQuasiEinsteinSoliton.contMDiff {ψ : M → ℝ} {m β : ℝ}
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β) : ContMDiff I 𝓘(ℝ) ∞ ψ := hsol.1

/-- Nonvanishing of the parameter `m` of a gradient `m`-quasi-Einstein soliton. -/
theorem IsGradientMQuasiEinsteinSoliton.ne_zero {ψ : M → ℝ} {m β : ℝ}
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β) : m ≠ 0 := hsol.2.1

/-- Pointwise tensor equation of a gradient `m`-quasi-Einstein soliton. -/
theorem IsGradientMQuasiEinsteinSoliton.soliton_eq {ψ : M → ℝ} {m β : ℝ}
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v + g.hessian ψ x u v =
      (1 / m) * mvfderiv I ψ x u * mvfderiv I ψ x v + β * g x u v := hsol.2.2 x u v
end SolitonDefs

/-! ### 5. Rank-1 Plus Scalar Endomorphisms: Covariant Derivative and Trace Contractions -/

section RankOneEndo
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Any endomorphism field `Q_x(u) = (α₁(x) g_x(u, ρ_x)) • ρ_x + α₂(x) • u` with `C^∞` `α₁, α₂` and
`C^∞` `ρ` is `C^∞` as a section of `Hom(TM, TM)`. -/
theorem contMDiff_of_eq_rankOne_add_smul {Q : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {α₁ α₂ : M → ℝ} {ρ : Π x : M, TangentSpace I x}
    (hα₁ : ContMDiff I 𝓘(ℝ) ∞ α₁) (hα₂ : ContMDiff I 𝓘(ℝ) ∞ α₂) (hρ : CMDiff ∞ (T% ρ))
    (hQ : ∀ (x : M) (u : TangentSpace I x), Q x u = (α₁ x * g x u (ρ x)) • ρ x + α₂ x • u) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (Q x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff Q).2 fun σ hσ ↦ ?_
  have hpair : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ g x (σ x) (ρ x)) := fun x ↦
    (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hσ x) (hρ x))).2
  refine (((hα₁.mul hpair).smul_section hρ).add_section (hα₂.smul_section hσ)).congr fun x ↦ ?_
  dsimp only [Pi.add_apply, Pi.smul_apply', Pi.mul_apply]
  exact congrArg (TotalSpace.mk' E x) (hQ x (σ x)).symm.symm

/-- **Covariant derivative of a rank-1 plus scalar endomorphism**:
`(∇_u Q)(v) = dα₂(u) v + (dα₁(u) g(v, ρ)) ρ + α₁ (g(v, ∇_u ρ) ρ + g(v, ρ) ∇_u ρ)`. -/
theorem hom_eq_of_rankOne_add_smul {Q : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {α₁ α₂ : M → ℝ} {ρ : Π x : M, TangentSpace I x}
    (hα₁ : ContMDiff I 𝓘(ℝ) ∞ α₁) (hα₂ : ContMDiff I 𝓘(ℝ) ∞ α₂) (hρ : CMDiff ∞ (T% ρ))
    (hQ : ∀ (x : M) (u : TangentSpace I x), Q x u = (α₁ x * g x u (ρ x)) • ρ x + α₂ x • u)
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.hom g.leviCivitaConnection Q x u v =
      mvfderiv I α₂ x u • v + (mvfderiv I α₁ x u * g x v (ρ x)) • ρ x +
        α₁ x • (g x v (g.leviCivitaConnection ρ x u) • ρ x +
          g x v (ρ x) • g.leviCivitaConnection ρ x u) := by
  have hQdiff : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (Q y)) x :=
    ((g.contMDiff_of_eq_rankOne_add_smul hα₁ hα₂ hρ hQ) x).mdifferentiableAt (by simp)
  let V := extend E v; have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hρd : MDiffAt (T% ρ) x := (hρ x).mdifferentiableAt (by simp)
  have hα₁d : MDiffAt α₁ x := (hα₁ x).mdifferentiableAt (by simp)
  have hα₂d : MDiffAt α₂ x := (hα₂ x).mdifferentiableAt (by simp)
  have hpair : MDiffAt (fun y ↦ g y (V y) (ρ y)) x := g.mdifferentiableAt_apply hV hρd
  have hcoeff : MDiffAt (fun y ↦ α₁ y * g y (V y) (ρ y)) x := hα₁d.mul hpair
  have hQV : (fun y ↦ Q y (V y)) = (fun y ↦ α₁ y * g y (V y) (ρ y)) • ρ + α₂ • V :=
    funext fun y ↦ hQ y (V y)
  have hcov_add := g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
    (hcoeff.smul_section hρd) (hα₂d.smul_section hV)
  have hleib₁ := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hρd hcoeff
  have hleib₂ := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hV hα₂d
  have hmul : mvfderiv I (fun y ↦ α₁ y * g y (V y) (ρ y)) x u =
      α₁ x * (g x (g.leviCivitaConnection V x u) (ρ x) + g x (V x) (g.leviCivitaConnection ρ x u)) +
        g x (V x) (ρ x) * mvfderiv I α₁ x u := by
    have hm := congr($(mvfderiv_mul hα₁d hpair) u)
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hV hρd u] at hm
    exact hm
  rw [g.leviCivitaConnection.hom_apply_eq_extend g.leviCivitaConnection hQdiff u v]
  change g.leviCivitaConnection (fun y ↦ Q y (V y)) x u - Q x (g.leviCivitaConnection V x u) = _
  rw [hQV, hcov_add, add_apply, hleib₁, hleib₂, add_apply, add_apply, smul_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, hmul,
    hQ x (g.leviCivitaConnection V x u)]
  simp only [V, extend_apply_self]; module

private theorem curvatureOperator_of_leviCivitaConnection_eq_constRankOne_sub_ricciOpCLM
    {Z ρ X Y : Π y : M, TangentSpace I y} {c₁ c₂ : ℝ} (hρ : CMDiff ∞ (T% ρ))
    (hZ : ∀ (y : M) (u : TangentSpace I y),
      g.leviCivitaConnection Z y u = (c₁ * g y u (ρ y)) • ρ y + c₂ • u - g.ricciOpCLM y u)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    g.leviCivitaConnection.curvatureOperator X Y Z x =
      -(g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x (X x) (Y x) -
          g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x (Y x) (X x)) +
        c₁ • (g x (Y x) (g.leviCivitaConnection ρ x (X x)) • ρ x +
          g x (Y x) (ρ x) • g.leviCivitaConnection ρ x (X x) -
          g x (X x) (g.leviCivitaConnection ρ x (Y x)) • ρ x -
          g x (X x) (ρ x) • g.leviCivitaConnection ρ x (Y x)) := by
  let A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y := fun y ↦
    c₁ • (g y (ρ y)).smulRight (ρ y) + c₂ • ContinuousLinearMap.id ℝ _
  have hA_eq : ∀ (y : M) (u : TangentSpace I y),
      A y u = (c₁ * g y u (ρ y)) • ρ y + c₂ • u := fun y u ↦ by
    simp only [A, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, g.apply_comm y (ρ y) u, smul_smul]
  have hAsmooth := g.contMDiff_of_eq_rankOne_add_smul contMDiff_const contMDiff_const hρ hA_eq
  have hQsmooth := g.contMDiff_ricciOpCLM
  let P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y := A - g.ricciOpCLM
  have hPsmooth := hAsmooth.sub_section hQsmooth
  have hZP : ∀ (y : M) (u : TangentSpace I y), g.leviCivitaConnection Z y u = P y u := fun y u ↦ by
    simp only [P, Pi.sub_apply, sub_apply, hA_eq y u, hZ y u]
  have hAd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x :=
    (hAsmooth x).mdifferentiableAt (by simp)
  have hQd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (g.ricciOpCLM y)) x :=
    (hQsmooth x).mdifferentiableAt (by simp)
  have hsub := (g.leviCivitaConnection.hom g.leviCivitaConnection).isCovariantDerivativeOnUniv.sub
    hAd hQd
  rw [g.curvatureOperator_of_leviCivitaConnection_eq hPsmooth hZP hX hY x]
  change (g.leviCivitaConnection.hom g.leviCivitaConnection (A - g.ricciOpCLM) x (X x)) (Y x) -
    (g.leviCivitaConnection.hom g.leviCivitaConnection (A - g.ricciOpCLM) x (Y x)) (X x) = _
  rw [hsub, sub_apply, sub_apply, sub_apply, sub_apply,
    g.hom_eq_of_rankOne_add_smul contMDiff_const contMDiff_const hρ hA_eq x (X x) (Y x),
    g.hom_eq_of_rankOne_add_smul contMDiff_const contMDiff_const hρ hA_eq x (Y x) (X x)]
  simp only [mvfderiv_const, zero_apply, zero_smul, zero_mul, zero_add]; module

/-- **Trace of `w ↦ (∇_w Q)(v) - (∇_v Q)(w)`** for `Q_x(u) = (α₁(x) g_x(u, ρ_x)) • ρ_x + α₂(x) • u`.
-/
theorem trace_hom_sub_swap_of_rankOne_add_smul
    {Q : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {α₁ α₂ : M → ℝ} {ρ : Π x : M, TangentSpace I x}
    (hα₁ : ContMDiff I 𝓘(ℝ) ∞ α₁) (hα₂ : ContMDiff I 𝓘(ℝ) ∞ α₂) (hρ : CMDiff ∞ (T% ρ))
    (hQ : ∀ (x : M) (u : TangentSpace I x), Q x u = (α₁ x * g x u (ρ x)) • ρ x + α₂ x • u)
    (x : M) (v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x)
        ((g.leviCivitaConnection.hom g.leviCivitaConnection Q x).toLinearMap₁₂.flip v -
          (g.leviCivitaConnection.hom g.leviCivitaConnection Q x v).toLinearMap) =
      (1 - (Module.finrank ℝ E : ℝ)) * mvfderiv I α₂ x v +
        (mvfderiv I α₁ x (ρ x) * g x v (ρ x) - mvfderiv I α₁ x v * g x (ρ x) (ρ x)) +
        α₁ x * (g x v (g.leviCivitaConnection ρ x (ρ x)) +
          g x v (ρ x) * divVec g.leviCivitaConnection ρ x -
          2 * g x (ρ x) (g.leviCivitaConnection ρ x v)) := by
  let L₁ : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (mvfderiv I α₂ x).toLinearMap.smulRight v +
      g x v (ρ x) • (mvfderiv I α₁ x).toLinearMap.smulRight (ρ x) +
      α₁ x • (((g x v).toLinearMap.comp (g.leviCivitaConnection ρ x).toLinearMap).smulRight (ρ x) +
        g x v (ρ x) • (g.leviCivitaConnection ρ x).toLinearMap)
  let L₂ : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    mvfderiv I α₂ x v • LinearMap.id +
      mvfderiv I α₁ x v • (g x (ρ x)).toLinearMap.smulRight (ρ x) +
      α₁ x • ((g x (g.leviCivitaConnection ρ x v)).toLinearMap.smulRight (ρ x) +
        (g x (ρ x)).toLinearMap.smulRight (g.leviCivitaConnection ρ x v))
  have hmap : (g.leviCivitaConnection.hom g.leviCivitaConnection Q x).toLinearMap₁₂.flip v -
      (g.leviCivitaConnection.hom g.leviCivitaConnection Q x v).toLinearMap = L₁ - L₂ := by
    ext w
    change g.leviCivitaConnection.hom g.leviCivitaConnection Q x w v -
      g.leviCivitaConnection.hom g.leviCivitaConnection Q x v w = L₁ w - L₂ w
    rw [g.hom_eq_of_rankOne_add_smul hα₁ hα₂ hρ hQ x w v,
      g.hom_eq_of_rankOne_add_smul hα₁ hα₂ hρ hQ x v w]
    simp only [L₁, L₂, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
      g.apply_comm x w (ρ x), g.apply_comm x w (g.leviCivitaConnection ρ x v)]; module
  rw [hmap, map_sub]
  simp only [L₁, L₂, map_add, map_smul, LinearMap.trace_smulRight, LinearMap.trace_id,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, ← divVec_def,
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq,
    g.apply_comm x (g.leviCivitaConnection ρ x v) (ρ x)]; ring
end RankOneEndo

/-! ### 6. Operator Forms, Gradient Bridges, Traces, and Soliton Curvature Identities -/

section SolitonIdentities
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section ExplicitSolitonIff
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **Gradient bridge for `η`-Ricci solitons**: for `C^∞` `ψ`, `(g, ψ, η, β₁, β₂)` is a gradient
`η`-Ricci soliton iff `(g, grad_g ψ, η, β₁, β₂)` is an `η`-Ricci soliton. -/
theorem isGradientEtaRicciSoliton_iff_isEtaRicciSoliton_lorentzGrad {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (η : (x : M) → TangentSpace I x → ℝ) (β₁ β₂ : ℝ) :
    g.IsGradientEtaRicciSoliton ψ η β₁ β₂ ↔
      g.IsEtaRicciSoliton (lorentzGrad g ψ) η β₁ β₂ := by
  rw [isGradientEtaRicciSoliton_iff, isEtaRicciSoliton_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨contMDiff_lorentzGrad g hψ, fun x u v ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ ⟨hψ, fun x u v ↦ ?_⟩⟩
  · linarith [g.lieDerivMetric_lorentzGrad_apply hψ x u v, h x u v]
  · linarith [g.lieDerivMetric_lorentzGrad_apply hψ x u v, h x u v]

/-- **Operator characterization of gradient `η`-Ricci solitons** when `η_x(u) = g_x(u, ρ_x)`. -/
theorem isGradientEtaRicciSoliton_iff_leviCivitaConnection_lorentzGrad {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {ρ : Π x : M, TangentSpace I x}
    {η : (x : M) → TangentSpace I x → ℝ}
    (hη : ∀ (x : M) (u : TangentSpace I x), η x u = g x u (ρ x)) (β₁ β₂ : ℝ) :
    g.IsGradientEtaRicciSoliton ψ η β₁ β₂ ↔
      ∀ (x : M) (u : TangentSpace I x),
        g.leviCivitaConnection (lorentzGrad g ψ) x u =
          -g.ricciOpCLM x u - β₂ • u - (β₁ * η x u) • ρ x := by
  rw [isGradientEtaRicciSoliton_iff]
  refine ⟨fun ⟨_, h⟩ x u ↦ ?_, fun h ↦ ⟨hψ, fun x u v ↦ ?_⟩⟩
  · rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun v ↦ ?_
    change g x (g.leviCivitaConnection (lorentzGrad g ψ) x u -
      (-g.ricciOpCLM x u - β₂ • u - (β₁ * η x u) • ρ x)) v = 0
    simp only [map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      g.apply_ricciOpCLM_apply, ← g.hessian_apply, g.apply_comm x (ρ x) v, ← hη x v]
    linarith [h x u v]
  · have hop := congrArg (fun w ↦ g x w v) (h x u)
    simp only [map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      g.apply_ricciOpCLM_apply, ← g.hessian_apply, g.apply_comm x (ρ x) v, ← hη x v] at hop
    linarith

/-- **Operator characterization of gradient Einstein solitons**:
`∇_u(grad_g ψ)(x) = -Q_x(u) - (β₂ - R(x) / 2) • u`. -/
theorem isGradientEinsteinSoliton_iff_leviCivitaConnection_lorentzGrad {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (β₂ : ℝ) :
    g.IsGradientEinsteinSoliton ψ β₂ ↔
      ∀ (x : M) (u : TangentSpace I x),
        g.leviCivitaConnection (lorentzGrad g ψ) x u =
          -g.ricciOpCLM x u - (β₂ - g.scalarCurvature g.leviCivitaConnection x / 2) • u := by
  rw [isGradientEinsteinSoliton_iff]
  refine ⟨fun ⟨_, h⟩ x u ↦ ?_, fun h ↦ ⟨hψ, fun x u v ↦ ?_⟩⟩
  · rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun v ↦ ?_
    change g x (g.leviCivitaConnection (lorentzGrad g ψ) x u -
      (-g.ricciOpCLM x u - (β₂ - g.scalarCurvature g.leviCivitaConnection x / 2) • u)) v = 0
    simp only [map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      g.apply_ricciOpCLM_apply, ← g.hessian_apply]; linarith [h x u v]
  · have hop := congrArg (fun w ↦ g x w v) (h x u)
    simp only [map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      g.apply_ricciOpCLM_apply, ← g.hessian_apply] at hop; linarith

/-- **Operator characterization of gradient `m`-quasi-Einstein solitons**:
`∇_u(grad_g ψ)(x) + Q_x(u) = (1 / m * dψ_x(u)) • grad_g ψ(x) + β • u`. -/
theorem isGradientMQuasiEinsteinSoliton_iff_leviCivitaConnection_lorentzGrad {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {m : ℝ} (hm : m ≠ 0) (β : ℝ) :
    g.IsGradientMQuasiEinsteinSoliton ψ m β ↔
      ∀ (x : M) (u : TangentSpace I x),
        g.leviCivitaConnection (lorentzGrad g ψ) x u + g.ricciOpCLM x u =
          (1 / m * mvfderiv I ψ x u) • lorentzGrad g ψ x + β • u := by
  rw [isGradientMQuasiEinsteinSoliton_iff]
  refine ⟨fun ⟨_, _, h⟩ x u ↦ ?_, fun h ↦ ⟨hψ, hm, fun x u v ↦ ?_⟩⟩
  · rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun v ↦ ?_
    change g x ((g.leviCivitaConnection (lorentzGrad g ψ) x u + g.ricciOpCLM x u) -
      ((1 / m * mvfderiv I ψ x u) • lorentzGrad g ψ x + β • u)) v = 0
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
      g.apply_ricciOpCLM_apply, ← g.hessian_apply, apply_lorentzGrad_apply]; linarith [h x u v]
  · have hop := congrArg (fun w ↦ g x w v) (h x u)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      g.apply_ricciOpCLM_apply, ← g.hessian_apply, apply_lorentzGrad_apply] at hop; linarith
end ExplicitSolitonIff

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- Every gradient `η`-Ricci soliton defines an `η`-Ricci soliton with potential field `grad_g ψ`.
-/
theorem IsGradientEtaRicciSoliton.isEtaRicciSoliton_lorentzGrad {ψ : M → ℝ}
    {η : (x : M) → TangentSpace I x → ℝ} {β₁ β₂ : ℝ}
    (hsol : g.IsGradientEtaRicciSoliton ψ η β₁ β₂) :
    g.IsEtaRicciSoliton (lorentzGrad g ψ) η β₁ β₂ :=
  (g.isGradientEtaRicciSoliton_iff_isEtaRicciSoliton_lorentzGrad hsol.contMDiff η β₁ β₂).1 hsol

/-- **Trace equation for `η`-Ricci solitons**: if `η_x(u) = g_x(u, ρ_x)`, then
`div_∇(X)(x) + R(x) + n β₂ + β₁ g_x(ρ_x, ρ_x) = 0`. -/
theorem IsEtaRicciSoliton.divVec_add_scalarCurvature {X ρ : Π x : M, TangentSpace I x}
    {η : (x : M) → TangentSpace I x → ℝ} {β₁ β₂ : ℝ} (hsol : g.IsEtaRicciSoliton X η β₁ β₂)
    (hη : ∀ (x : M) (u : TangentSpace I x), η x u = g x u (ρ x)) (x : M) :
    divVec g.leviCivitaConnection X x + g.scalarCurvature g.leviCivitaConnection x +
      (Module.finrank ℝ E : ℝ) * β₂ + β₁ * g x (ρ x) (ρ x) = 0 := by
  let α : Module.Dual ℝ (TangentSpace I x) := (g x).toBilinForm.toDual (g.nondegenerate x) (ρ x)
  have hbilin : g.lieDerivMetric g.leviCivitaConnection X x +
      (2 * β₂) • (g x).toBilinForm + (2 * β₁) • α.smulRight α +
      (2 : ℝ) • g.leviCivitaConnection.ricciTensor x = 0 := by
    ext u v
    have hαu : α u = η x u := by change g x (ρ x) u = η x u; rw [hη, g.apply_comm]
    have hαv : α v = η x v := by change g x (ρ x) v = η x v; rw [hη, g.apply_comm]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      LinearMap.smulRight_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, hαu, hαv]
    linarith [hsol.soliton_eq x u v]
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hbilin
  rw [LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_zero,
    g.metricTrace_lieDerivMetric, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smulRight, LinearMap.BilinForm.metricSharp_toDual_apply,
    LinearMap.BilinForm.metricTrace_smul, ← g.scalarCurvature_def,
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq] at htr
  change 2 * divVec g.leviCivitaConnection X x + 2 * β₂ * (Module.finrank ℝ E : ℝ) +
    2 * β₁ * g x (ρ x) (ρ x) + 2 * g.scalarCurvature g.leviCivitaConnection x = 0 at htr
  linarith

/-- **Trace equation for gradient `η`-Ricci solitons**: `□_g ψ + R + n β₂ + β₁ g(ρ, ρ) = 0`. -/
theorem IsGradientEtaRicciSoliton.dalembertian_add_scalarCurvature {ψ : M → ℝ}
    {ρ : Π x : M, TangentSpace I x} {η : (x : M) → TangentSpace I x → ℝ} {β₁ β₂ : ℝ}
    (hsol : g.IsGradientEtaRicciSoliton ψ η β₁ β₂)
    (hη : ∀ (x : M) (u : TangentSpace I x), η x u = g x u (ρ x)) (x : M) :
    g.dalembertian ψ x + g.scalarCurvature g.leviCivitaConnection x +
      (Module.finrank ℝ E : ℝ) * β₂ + β₁ * g x (ρ x) (ρ x) = 0 :=
  hsol.isEtaRicciSoliton_lorentzGrad.divVec_add_scalarCurvature hη x

/-- **Operator identity for gradient `η`-Ricci solitons**:
`∇_u(grad_g ψ)(x) = -Q_x(u) - β₂ • u - (β₁ * η_x(u)) • ρ_x`. -/
theorem leviCivitaConnection_lorentzGrad_of_isGradientEtaRicciSoliton {ψ : M → ℝ}
    {ρ : Π x : M, TangentSpace I x} {η : (x : M) → TangentSpace I x → ℝ} {β₁ β₂ : ℝ}
    (hsol : g.IsGradientEtaRicciSoliton ψ η β₁ β₂)
    (hη : ∀ (x : M) (u : TangentSpace I x), η x u = g x u (ρ x))
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection (lorentzGrad g ψ) x u =
      -g.ricciOpCLM x u - β₂ • u - (β₁ * η x u) • ρ x :=
  (g.isGradientEtaRicciSoliton_iff_leviCivitaConnection_lorentzGrad hsol.contMDiff hη β₁ β₂).1
    hsol x u

/-- **Curvature operator identity for gradient `η`-Ricci solitons**. -/
theorem curvatureOperator_lorentzGrad_of_isGradientEtaRicciSoliton {ψ : M → ℝ}
    {ρ X Y : Π x : M, TangentSpace I x} {η : (x : M) → TangentSpace I x → ℝ} {β₁ β₂ : ℝ}
    (hsol : g.IsGradientEtaRicciSoliton ψ η β₁ β₂)
    (hη : ∀ (x : M) (u : TangentSpace I x), η x u = g x u (ρ x))
    (hρ : CMDiff ∞ (T% ρ)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    g.leviCivitaConnection.curvatureOperator X Y (lorentzGrad g ψ) x =
      -(g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x (X x) (Y x) -
          g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x (Y x) (X x)) +
        β₁ • (g x (X x) (g.leviCivitaConnection ρ x (Y x)) • ρ x +
          g x (X x) (ρ x) • g.leviCivitaConnection ρ x (Y x) -
          g x (Y x) (g.leviCivitaConnection ρ x (X x)) • ρ x -
          g x (Y x) (ρ x) • g.leviCivitaConnection ρ x (X x)) := by
  have hZ : ∀ (y : M) (u : TangentSpace I y),
      g.leviCivitaConnection (lorentzGrad g ψ) y u =
        ((-β₁) * g y u (ρ y)) • ρ y + (-β₂) • u - g.ricciOpCLM y u := fun y u ↦ by
    rw [leviCivitaConnection_lorentzGrad_of_isGradientEtaRicciSoliton hsol hη y u, hη y u]; module
  rw [g.curvatureOperator_of_leviCivitaConnection_eq_constRankOne_sub_ricciOpCLM hρ hZ hX hY x]
  module

/-- **Fibrewise `(1, 3)`-curvature tensor identity for gradient `η`-Ricci solitons**. -/
theorem curvatureTensor_lorentzGrad_of_isGradientEtaRicciSoliton {ψ : M → ℝ}
    {ρ : Π x : M, TangentSpace I x} {η : (x : M) → TangentSpace I x → ℝ} {β₁ β₂ : ℝ}
    (hsol : g.IsGradientEtaRicciSoliton ψ η β₁ β₂)
    (hη : ∀ (x : M) (u : TangentSpace I x), η x u = g x u (ρ x))
    (hρ : CMDiff ∞ (T% ρ)) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v (lorentzGrad g ψ x) =
      -(g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x u v -
          g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v u) +
        β₁ • (g x u (g.leviCivitaConnection ρ x v) • ρ x +
          g x u (ρ x) • g.leviCivitaConnection ρ x v -
          g x v (g.leviCivitaConnection ρ x u) • ρ x -
          g x v (ρ x) • g.leviCivitaConnection ρ x u) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  rw [g.leviCivitaConnection.curvatureTensor_apply x hX hY (contMDiff_lorentzGrad g hsol.contMDiff)]
  exact curvatureOperator_lorentzGrad_of_isGradientEtaRicciSoliton hsol hη hρ hX hY x

/-- **Contracted Ricci identity for gradient `η`-Ricci solitons**. -/
theorem ricciTensor_lorentzGrad_of_isGradientEtaRicciSoliton {ψ : M → ℝ}
    {ρ : Π x : M, TangentSpace I x} {η : (x : M) → TangentSpace I x → ℝ} {β₁ β₂ : ℝ}
    (hsol : g.IsGradientEtaRicciSoliton ψ η β₁ β₂)
    (hη : ∀ (x : M) (u : TangentSpace I x), η x u = g x u (ρ x))
    (hρ : CMDiff ∞ (T% ρ)) (x : M) (v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x v (lorentzGrad g ψ x) =
      -LinearMap.trace ℝ (TangentSpace I x)
          ((g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x).toLinearMap₁₂.flip v -
            (g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v).toLinearMap) +
        β₁ * (2 * g x (ρ x) (g.leviCivitaConnection ρ x v) -
          g x v (g.leviCivitaConnection ρ x (ρ x)) -
          g x v (ρ x) * divVec g.leviCivitaConnection ρ x) := by
  let L_Q :=
    (g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x).toLinearMap₁₂.flip v -
      (g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v).toLinearMap
  let L_ρ : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (g x (g.leviCivitaConnection ρ x v)).toLinearMap.smulRight (ρ x) +
      (g x (ρ x)).toLinearMap.smulRight (g.leviCivitaConnection ρ x v) -
      ((g x v).toLinearMap.comp (g.leviCivitaConnection ρ x).toLinearMap).smulRight (ρ x) -
      g x v (ρ x) • (g.leviCivitaConnection ρ x).toLinearMap
  have hmap : (((g.leviCivitaConnection.curvatureTensor x).flip v).flip (lorentzGrad g ψ x)) =
      -L_Q + β₁ • L_ρ := by
    ext w
    change g.leviCivitaConnection.curvatureTensor x w v (lorentzGrad g ψ x) =
      -(g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x w v -
          g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v w) + β₁ • L_ρ w
    rw [curvatureTensor_lorentzGrad_of_isGradientEtaRicciSoliton hsol hη hρ x w v]
    simp only [L_ρ, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      g.apply_comm x w (ρ x), g.apply_comm x w (g.leviCivitaConnection ρ x v)]
  have htr_ρ : LinearMap.trace ℝ (TangentSpace I x) L_ρ =
      2 * g x (ρ x) (g.leviCivitaConnection ρ x v) -
        g x v (g.leviCivitaConnection ρ x (ρ x)) -
        g x v (ρ x) * divVec g.leviCivitaConnection ρ x := by
    simp only [L_ρ, map_sub, map_add, map_smul, LinearMap.trace_smulRight, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, smul_eq_mul, ← divVec_def,
      g.apply_comm x (g.leviCivitaConnection ρ x v) (ρ x)]; ring
  rw [g.leviCivitaConnection.ricciTensor_apply, hmap, map_add, map_neg, map_smul, htr_ρ]
  simp only [L_Q, smul_eq_mul]

/-- **Operator identity for gradient Einstein solitons**:
`∇_u(grad_g ψ)(x) = -Q_x(u) - (β₂ - R(x) / 2) • u`. -/
theorem leviCivitaConnection_lorentzGrad_of_isGradientEinsteinSoliton {ψ : M → ℝ} {β₂ : ℝ}
    (hsol : g.IsGradientEinsteinSoliton ψ β₂) (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection (lorentzGrad g ψ) x u =
      -g.ricciOpCLM x u - (β₂ - g.scalarCurvature g.leviCivitaConnection x / 2) • u :=
  (g.isGradientEinsteinSoliton_iff_leviCivitaConnection_lorentzGrad hsol.contMDiff β₂).1 hsol x u

/-- **Trace equation for gradient Einstein solitons**: `□_g ψ(x) + (1 - n / 2) R(x) + n β₂ = 0`. -/
theorem dalembertian_of_isGradientEinsteinSoliton {ψ : M → ℝ} {β₂ : ℝ}
    (hsol : g.IsGradientEinsteinSoliton ψ β₂) (x : M) :
    g.dalembertian ψ x +
      (1 - (Module.finrank ℝ E : ℝ) / 2) * g.scalarCurvature g.leviCivitaConnection x +
      (Module.finrank ℝ E : ℝ) * β₂ = 0 := by
  have hbilin : g.hessian ψ x + g.leviCivitaConnection.ricciTensor x +
      (β₂ - g.scalarCurvature g.leviCivitaConnection x / 2) • (g x).toBilinForm = 0 := by
    ext u v
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul] using hsol.soliton_eq x u v
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hbilin
  rw [LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_zero, g.metricTrace_hessian_eq_dalembertian,
    ← g.scalarCurvature_def, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self,
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq] at htr; linarith

/-- **Curvature operator identity for gradient Einstein solitons with constant scalar curvature**:
when `R(y) = R₀` everywhere, `R(X, Y)(grad_g ψ) = -((∇_X Q)(Y) - (∇_Y Q)(X))`. -/
theorem curvatureOperator_lorentzGrad_of_isGradientEinsteinSoliton {ψ : M → ℝ} {β₂ R₀ : ℝ}
    {X Y : Π y : M, TangentSpace I y} (hsol : g.IsGradientEinsteinSoliton ψ β₂)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    g.leviCivitaConnection.curvatureOperator X Y (lorentzGrad g ψ) x =
      -(g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x (X x) (Y x) -
          g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x (Y x) (X x)) := by
  let z0 : Π y : M, TangentSpace I y := lorentzGrad g (fun _ : M ↦ (0 : ℝ))
  have hz0 : CMDiff ∞ (T% z0) := contMDiff_lorentzGrad g contMDiff_const
  have hZ : ∀ (y : M) (u : TangentSpace I y),
      g.leviCivitaConnection (lorentzGrad g ψ) y u =
        ((0 : ℝ) * g y u (z0 y)) • z0 y + (-(β₂ - R₀ / 2)) • u - g.ricciOpCLM y u := fun y u ↦ by
    rw [leviCivitaConnection_lorentzGrad_of_isGradientEinsteinSoliton hsol y u, hR y]
    simp only [z0, lorentzGrad_const, Pi.zero_apply, smul_zero, zero_add]; module
  rw [g.curvatureOperator_of_leviCivitaConnection_eq_constRankOne_sub_ricciOpCLM hz0 hZ hX hY x]
  simp only [zero_smul, add_zero]

/-- **Fibrewise `(1, 3)`-curvature tensor identity for gradient Einstein solitons** with `R = R₀`.
-/
theorem curvatureTensor_lorentzGrad_of_isGradientEinsteinSoliton {ψ : M → ℝ} {β₂ R₀ : ℝ}
    (hsol : g.IsGradientEinsteinSoliton ψ β₂)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v (lorentzGrad g ψ x) =
      -(g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x u v -
          g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v u) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  rw [g.leviCivitaConnection.curvatureTensor_apply x hX hY (contMDiff_lorentzGrad g hsol.contMDiff)]
  exact curvatureOperator_lorentzGrad_of_isGradientEinsteinSoliton hsol hR hX hY x

/-- **Contracted Ricci identity for gradient Einstein solitons** with constant scalar curvature. -/
theorem ricciTensor_lorentzGrad_of_isGradientEinsteinSoliton {ψ : M → ℝ} {β₂ R₀ : ℝ}
    (hsol : g.IsGradientEinsteinSoliton ψ β₂)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (x : M) (v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x v (lorentzGrad g ψ x) =
      -LinearMap.trace ℝ (TangentSpace I x)
        ((g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x).toLinearMap₁₂.flip v -
          (g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v).toLinearMap) := by
  have hmap : (((g.leviCivitaConnection.curvatureTensor x).flip v).flip (lorentzGrad g ψ x)) =
      -((g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x).toLinearMap₁₂.flip v -
        (g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v).toLinearMap) := by
    ext w; exact curvatureTensor_lorentzGrad_of_isGradientEinsteinSoliton hsol hR x w v
  rw [g.leviCivitaConnection.ricciTensor_apply, hmap, map_neg]

/-- **Operator identity for gradient `m`-quasi-Einstein solitons**:
`∇_u(grad_g ψ)(x) + Q_x(u) = (1 / m * dψ_x(u)) • grad_g ψ(x) + β • u`. -/
theorem leviCivitaConnection_lorentzGrad_of_isGradientMQuasiEinsteinSoliton {ψ : M → ℝ} {m β : ℝ}
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β) (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection (lorentzGrad g ψ) x u + g.ricciOpCLM x u =
      (1 / m * mvfderiv I ψ x u) • lorentzGrad g ψ x + β • u :=
  (g.isGradientMQuasiEinsteinSoliton_iff_leviCivitaConnection_lorentzGrad hsol.contMDiff
    hsol.ne_zero β).1 hsol x u

/-- **Trace equation for gradient `m`-quasi-Einstein solitons**:
`R(x) + □_g ψ(x) = (1 / m) g_x(grad_g ψ(x), grad_g ψ(x)) + n β`. -/
theorem dalembertian_of_isGradientMQuasiEinsteinSoliton {ψ : M → ℝ} {m β : ℝ}
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β) (x : M) :
    g.scalarCurvature g.leviCivitaConnection x + g.dalembertian ψ x =
      (1 / m) * g x (lorentzGrad g ψ x) (lorentzGrad g ψ x) + (Module.finrank ℝ E : ℝ) * β := by
  let α : Module.Dual ℝ (TangentSpace I x) :=
    (g x).toBilinForm.toDual (g.nondegenerate x) (lorentzGrad g ψ x)
  have hbilin : g.leviCivitaConnection.ricciTensor x + g.hessian ψ x =
      (1 / m) • α.smulRight α + β • (g x).toBilinForm := by
    ext u v
    have hαu : α u = mvfderiv I ψ x u := apply_lorentzGrad_apply g ψ x u
    have hαv : α v = mvfderiv I ψ x v := apply_lorentzGrad_apply g ψ x v
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, hαu, hαv, mul_assoc] using
      hsol.soliton_eq x u v
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hbilin
  rw [LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_add,
    ← g.scalarCurvature_def, g.metricTrace_hessian_eq_dalembertian,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smulRight,
    LinearMap.BilinForm.metricSharp_toDual_apply, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self,
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq] at htr
  change g.scalarCurvature g.leviCivitaConnection x + g.dalembertian ψ x =
    (1 / m) * g x (lorentzGrad g ψ x) (lorentzGrad g ψ x) + β * (Module.finrank ℝ E : ℝ) at htr
  linarith

/-- **Curvature operator identity for gradient `m`-quasi-Einstein solitons**:
`R(X, Y)(grad_g ψ) = (∇_Y Q)(X) - (∇_X Q)(Y) + (β / m)(dψ(Y) X - dψ(X) Y) +
(1 / m)(dψ(X) Q(Y) - dψ(Y) Q(X))`. -/
theorem curvatureOperator_lorentzGrad_of_isGradientMQuasiEinsteinSoliton {ψ : M → ℝ} {m β : ℝ}
    {X Y : Π y : M, TangentSpace I y} (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    g.leviCivitaConnection.curvatureOperator X Y (lorentzGrad g ψ) x =
      g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x (Y x) (X x) -
        g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x (X x) (Y x) +
        (β / m) • (mvfderiv I ψ x (Y x) • X x - mvfderiv I ψ x (X x) • Y x) +
        (1 / m) • (mvfderiv I ψ x (X x) • g.ricciOpCLM x (Y x) -
          mvfderiv I ψ x (Y x) • g.ricciOpCLM x (X x)) := by
  let Z := lorentzGrad g ψ
  have hZsm : CMDiff ∞ (T% Z) := contMDiff_lorentzGrad g hsol.contMDiff
  have hZ : ∀ (y : M) (u : TangentSpace I y),
      g.leviCivitaConnection Z y u =
        ((1 / m) * g y u (Z y)) • Z y + β • u - g.ricciOpCLM y u := fun y u ↦ by
    have hop := leviCivitaConnection_lorentzGrad_of_isGradientMQuasiEinsteinSoliton hsol y u
    simp only [Z, apply_apply_lorentzGrad]; exact eq_sub_of_add_eq hop
  have hhess_sym : g x (Y x) (g.leviCivitaConnection Z x (X x)) =
      g x (X x) (g.leviCivitaConnection Z x (Y x)) := by
    rw [g.apply_comm x (Y x), ← g.hessian_apply, g.hessian_comm hsol.contMDiff x (X x) (Y x),
      g.hessian_apply, g.apply_comm]
  have hopX := eq_sub_of_add_eq
    (leviCivitaConnection_lorentzGrad_of_isGradientMQuasiEinsteinSoliton hsol x (X x))
  have hopY := eq_sub_of_add_eq
    (leviCivitaConnection_lorentzGrad_of_isGradientMQuasiEinsteinSoliton hsol x (Y x))
  rw [g.curvatureOperator_of_leviCivitaConnection_eq_constRankOne_sub_ricciOpCLM hZsm hZ hX hY x,
    hhess_sym, hopX, hopY]
  simp only [Z, apply_apply_lorentzGrad, div_eq_mul_inv]; module

/-- **Fibrewise `(1, 3)`-curvature tensor identity for gradient `m`-quasi-Einstein solitons**. -/
theorem curvatureTensor_lorentzGrad_of_isGradientMQuasiEinsteinSoliton {ψ : M → ℝ} {m β : ℝ}
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v (lorentzGrad g ψ x) =
      g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v u -
        g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x u v +
        (β / m) • (mvfderiv I ψ x v • u - mvfderiv I ψ x u • v) +
        (1 / m) • (mvfderiv I ψ x u • g.ricciOpCLM x v -
          mvfderiv I ψ x v • g.ricciOpCLM x u) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  rw [g.leviCivitaConnection.curvatureTensor_apply x hX hY (contMDiff_lorentzGrad g hsol.contMDiff)]
  exact curvatureOperator_lorentzGrad_of_isGradientMQuasiEinsteinSoliton hsol hX hY x

/-- **Contracted Ricci identity for gradient `m`-quasi-Einstein solitons**. -/
theorem ricciTensor_lorentzGrad_of_isGradientMQuasiEinsteinSoliton {ψ : M → ℝ} {m β : ℝ}
    (hsol : g.IsGradientMQuasiEinsteinSoliton ψ m β) (x : M) (v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x v (lorentzGrad g ψ x) =
      -LinearMap.trace ℝ (TangentSpace I x)
          ((g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x).toLinearMap₁₂.flip v -
            (g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v).toLinearMap) +
        (β / m * ((Module.finrank ℝ E : ℝ) - 1)) * mvfderiv I ψ x v +
        (1 / m) * (g.leviCivitaConnection.ricciTensor x v (lorentzGrad g ψ x) -
          g.scalarCurvature g.leviCivitaConnection x * mvfderiv I ψ x v) := by
  let L_Q :=
    (g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x).toLinearMap₁₂.flip v -
      (g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v).toLinearMap
  let L_lin : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    mvfderiv I ψ x v • LinearMap.id - (mvfderiv I ψ x).toLinearMap.smulRight v
  let L_ric : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (mvfderiv I ψ x).toLinearMap.smulRight (g.ricciOpCLM x v) -
      mvfderiv I ψ x v • (g.ricciOpCLM x).toLinearMap
  have hmap : (((g.leviCivitaConnection.curvatureTensor x).flip v).flip (lorentzGrad g ψ x)) =
      -L_Q + (β / m) • L_lin + (1 / m) • L_ric := by
    ext w
    change g.leviCivitaConnection.curvatureTensor x w v (lorentzGrad g ψ x) =
      -(g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x w v -
          g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v w) +
        (β / m) • (mvfderiv I ψ x v • w - mvfderiv I ψ x w • v) +
        (1 / m) • (mvfderiv I ψ x w • g.ricciOpCLM x v - mvfderiv I ψ x v • g.ricciOpCLM x w)
    rw [curvatureTensor_lorentzGrad_of_isGradientMQuasiEinsteinSoliton hsol x w v]; abel
  have htr_lin : LinearMap.trace ℝ (TangentSpace I x) L_lin =
      ((Module.finrank ℝ E : ℝ) - 1) * mvfderiv I ψ x v := by
    simp only [L_lin, map_sub, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
      ContinuousLinearMap.coe_coe, (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq,
      smul_eq_mul]; ring
  have htr_ric : LinearMap.trace ℝ (TangentSpace I x) L_ric =
      g.leviCivitaConnection.ricciTensor x v (lorentzGrad g ψ x) -
        g.scalarCurvature g.leviCivitaConnection x * mvfderiv I ψ x v := by
    have hdψQ : mvfderiv I ψ x (g.ricciOpCLM x v) =
        g.leviCivitaConnection.ricciTensor x v (lorentzGrad g ψ x) := by
      rw [← apply_apply_lorentzGrad g ψ x (g.ricciOpCLM x v), g.apply_ricciOpCLM_apply]
    simp only [L_ric, map_sub, map_smul, LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe,
      g.trace_ricciOpCLM, smul_eq_mul, hdψQ]; ring
  conv_lhs =>
    rw [g.leviCivitaConnection.ricciTensor_apply, hmap, map_add, map_add, map_neg, map_smul,
      map_smul, htr_lin, htr_ric]
  simp only [L_Q, smul_eq_mul]; ring
end SolitonIdentities

end ContMDiffNondegenerateMetric

/-! ### 7. Flat Pseudo-Euclidean Curvature and 4D Minkowski Soliton Witnesses -/

section Minkowski4Witnesses

section ConstMetricFlat
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Every constant nondegenerate metric on a finite-dimensional real inner-product space has
vanishing Levi-Civita curvature tensor. -/
@[simp] theorem curvatureTensor_constNondegenerateMetric (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) (x : F) :
    (constNondegenerateMetric B hsymm hnd).leviCivitaConnection.curvatureTensor x = 0 := by
  let g := constNondegenerateMetric B hsymm hnd
  let X (a : F) : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ a
  have hX (a : F) : CMDiff ∞ (T% (X a)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hX₀ (v : TangentSpace 𝓘(ℝ, F) x) : X (tangentSpaceCastModel 𝓘(ℝ, F) x v) x = v := rfl
  have hpar (a : F) : g.leviCivitaConnection (X a) = 0 := by
    funext y; ext w
    rw [leviCivitaConnection_constNondegenerateMetric_apply B hsymm hnd
      ((hX a y).mdifferentiableAt (by simp)) w]
    change (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F (fun _ : F ↦ a) y) w = 0
    rw [leviCivitaConnection_const_model_space a y]; rfl
  have h0 : (fun y : F ↦ (0 : TangentSpace 𝓘(ℝ, F) y)) = X 0 := rfl
  ext u v w
  rw [← hX₀ u, ← hX₀ v, ← hX₀ w,
    g.leviCivitaConnection.curvatureTensor_apply x (hX _) (hX _) (hX _), curvatureOperator_apply]
  simp only [hpar, Pi.zero_apply, zero_apply]; rw [h0, hpar]; simp

/-- Every constant nondegenerate metric on a finite-dimensional real inner-product space is
Ricci-flat. -/
theorem ricciTensor_constNondegenerateMetric (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) (x : F) :
    (constNondegenerateMetric B hsymm hnd).leviCivitaConnection.ricciTensor x = 0 :=
  CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_constNondegenerateMetric B hsymm hnd x)

/-- Every constant nondegenerate metric on a finite-dimensional real inner-product space has
vanishing scalar curvature. -/
theorem scalarCurvature_constNondegenerateMetric (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) (x : F) :
    (constNondegenerateMetric B hsymm hnd).scalarCurvature
      (constNondegenerateMetric B hsymm hnd).leviCivitaConnection x = 0 :=
  (constNondegenerateMetric B hsymm hnd).scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_constNondegenerateMetric B hsymm hnd x)
end ConstMetricFlat

/-- The continuous Minkowski bilinear form `g_M(u, v) = -u₀ v₀ + u₁ v₁ + u₂ v₂ + u₃ v₃` on
`EuclideanSpace ℝ (Fin 4)` (signature `(3, 1)`). -/
def minkowskiBilin4CLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  -(EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 0) +
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 1) +
    (EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 2) +
    (EuclideanSpace.proj 3).smulRight (EuclideanSpace.proj 3)

/-- Unfolding lemma for `minkowskiBilin4CLM`. -/
theorem minkowskiBilin4CLM_def :
    minkowskiBilin4CLM =
      -(EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 0) +
        (EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 1) +
        (EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 2) +
        (EuclideanSpace.proj 3).smulRight (EuclideanSpace.proj 3) := rfl

/-- Coordinate evaluation of `minkowskiBilin4CLM`. -/
@[simp, grind =] theorem minkowskiBilin4CLM_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    minkowskiBilin4CLM u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp only [minkowskiBilin4CLM, add_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]

/-- Symmetry of `minkowskiBilin4CLM.toBilinForm`. -/
theorem minkowskiBilin4CLM_isSymm : minkowskiBilin4CLM.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, minkowskiBilin4CLM_apply]; ring⟩

/-- Nondegeneracy of `minkowskiBilin4CLM.toBilinForm`. -/
theorem minkowskiBilin4CLM_nondegenerate : minkowskiBilin4CLM.toBilinForm.Nondegenerate := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hsep : ∀ u : EuclideanSpace ℝ (Fin 4),
      (∀ v, minkowskiBilin4CLM.toBilinForm u v = 0) → u = 0 := by
    intro u hu; ext i; have hi := hu (b i)
    fin_cases i
    · exact neg_eq_zero.mp (by simpa [b, minkowskiBilin4CLM_apply] using hi)
    · simpa [b, minkowskiBilin4CLM_apply] using hi
    · simpa [b, minkowskiBilin4CLM_apply] using hi
    · simpa [b, minkowskiBilin4CLM_apply] using hi
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [minkowskiBilin4CLM_isSymm.eq]; exact hv u⟩

/-- The algebraic Minkowski bilinear form `-u₀ v₀ + u₁ v₁ + u₂ v₂ + u₃ v₃` on
`EuclideanSpace ℝ (Fin 4)`. -/
def minkowskiBilin4 : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4)) :=
  minkowskiBilin4CLM.toBilinForm

/-- Unfolding lemma for `minkowskiBilin4`. -/
theorem minkowskiBilin4_def : minkowskiBilin4 = minkowskiBilin4CLM.toBilinForm := rfl

/-- Coordinate evaluation of `minkowskiBilin4`. -/
@[simp, grind =] theorem minkowskiBilin4_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    minkowskiBilin4 u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 :=
  minkowskiBilin4CLM_apply u v

/-- Symmetry of `minkowskiBilin4`. -/
theorem minkowskiBilin4_isSymm : minkowskiBilin4.IsSymm := minkowskiBilin4CLM_isSymm

/-- Nondegeneracy of `minkowskiBilin4`. -/
theorem minkowskiBilin4_nondegenerate : minkowskiBilin4.Nondegenerate :=
  minkowskiBilin4CLM_nondegenerate

/-- Four-dimensional smooth Minkowski metric `g_M = -dt² + dx₁² + dx₂² + dx₃²` on
`EuclideanSpace ℝ (Fin 4)`. -/
def minkowskiMetric4 :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) :=
  constNondegenerateMetric minkowskiBilin4CLM minkowskiBilin4CLM_isSymm
    minkowskiBilin4CLM_nondegenerate

/-- Unfolding lemma for `minkowskiMetric4`. -/
theorem minkowskiMetric4_def :
    minkowskiMetric4 =
      constNondegenerateMetric minkowskiBilin4CLM minkowskiBilin4CLM_isSymm
        minkowskiBilin4CLM_nondegenerate := rfl

/-- Pointwise evaluation of `minkowskiMetric4`. -/
@[simp, grind =] theorem minkowskiMetric4_apply (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    minkowskiMetric4 x u v =
      minkowskiBilin4CLM (NormedSpace.fromTangentSpace x u)
        (NormedSpace.fromTangentSpace x v) := rfl

/-- `minkowskiMetric4` has Lorentzian signature `(3, 1)` (`IsLorentzianMetric 3`). -/
theorem isLorentzianMetric_minkowskiMetric4 : IsLorentzianMetric 3 minkowskiMetric4 := by
  rw [isLorentzianMetric_iff]; intro x
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ × ℝ × ℝ) := (-Qsq).prod (Qsq.prod (Qsq.prod Qsq))
  let φ : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] ℝ × ℝ × ℝ × ℝ :=
    { toFun := fun v ↦ (v 0, v 1, v 2, v 3)
      invFun := fun p ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun ⟨a, b, c, d⟩ ↦ by simp
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }
  let e : (minkowskiMetric4 x).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := (NormedSpace.fromTangentSpace x).toLinearEquiv.trans φ
      map_app' := fun v ↦ by
        let w : EuclideanSpace ℝ (Fin 4) := NormedSpace.fromTangentSpace x v
        change -(w 0 * w 0) + (w 1 * w 1 + (w 2 * w 2 + w 3 * w 3)) = minkowskiMetric4 x v v
        rw [minkowskiMetric4_apply, minkowskiBilin4CLM_apply]; ring }
  have hpd1 : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd1).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd1 : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd1).2
    have hsum1 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd1
    rw [hneg1, Module.finrank_self] at hsum1; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos1, hneg1]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hpos1, hneg1]

/-- **Positive soliton witness on 4D Minkowski space**: `ψ = 0` and `β₂ = 0` define a steady
gradient Einstein soliton on `(ℝ⁴, minkowskiMetric4)`. -/
theorem isGradientEinsteinSoliton_minkowskiMetric4_zero :
    minkowskiMetric4.IsGradientEinsteinSoliton (fun _ ↦ 0) 0 ∧ IsSteadySoliton 0 := by
  refine ⟨⟨contMDiff_const, fun x u v ↦ ?_⟩, rfl⟩
  rw [minkowskiMetric4.hessian_const 0 x, minkowskiMetric4_def,
    ricciTensor_constNondegenerateMetric, scalarCurvature_constNondegenerateMetric]; simp

/-- **Positive gradient `η`-Ricci soliton witness on 4D Minkowski space** (`ψ = 0`, `β₁ = β₂ = 0`).
-/
theorem isGradientEtaRicciSoliton_minkowskiMetric4_zero
    (η : (x : EuclideanSpace ℝ (Fin 4)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x → ℝ) :
    minkowskiMetric4.IsGradientEtaRicciSoliton (fun _ ↦ 0) η 0 0 ∧ IsSteadySoliton 0 := by
  refine ⟨⟨contMDiff_const, fun x u v ↦ ?_⟩, rfl⟩
  rw [minkowskiMetric4.hessian_const 0 x, minkowskiMetric4_def,
    ricciTensor_constNondegenerateMetric]; simp

/-- Metric gradient `grad_{g_M}(t²)(x) = (-2 x₀) e₀` on 4D Minkowski space. -/
theorem lorentzGrad_minkowskiMetric4_timeSq (x : EuclideanSpace ℝ (Fin 4)) :
    let e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := EuclideanSpace.basisFun (Fin 4) ℝ 0
    lorentzGrad minkowskiMetric4 (fun y ↦ y 0 ^ 2) x = (-2 * x 0) • e0 := by
  intro e0
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
  refine ((eq_lorentzGrad_iff minkowskiMetric4 (fun y ↦ y 0 ^ 2) x _).2 fun v ↦ ?_).symm
  rw [minkowskiMetric4_apply, map_smul, minkowskiBilin4CLM_apply, mvfderiv_eq_fderiv,
    (hp.pow 2).fderiv]
  have he0 : NormedSpace.fromTangentSpace x e0 = EuclideanSpace.basisFun (Fin 4) ℝ 0 := rfl
  rw [he0]; simp [EuclideanSpace.proj]

/-- Explicit timelike Hessian value `Hess_{g_M}(t²)(∂_t, ∂_t) = 2` on 4D Minkowski space. -/
theorem hessian_minkowskiMetric4_timeSq_e0 (x : EuclideanSpace ℝ (Fin 4)) :
    let e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := EuclideanSpace.basisFun (Fin 4) ℝ 0
    minkowskiMetric4.hessian (fun y ↦ y 0 ^ 2) x e0 e0 = 2 := by
  intro e0
  let W : Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    lorentzGrad minkowskiMetric4 (fun y ↦ y 0 ^ 2)
  have hW_eq : (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      fun y ↦ (-2 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) y) •
        EuclideanSpace.basisFun (Fin 4) ℝ 0 := funext lorentzGrad_minkowskiMetric4_timeSq
  have hdiff : DifferentiableAt ℝ (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x := by
    rw [hW_eq]
    exact (((differentiableAt_const (-2 : ℝ)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt).smul_const _)
  have hmdiff : MDiffAt (T% W) x := mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hdiff
  have hcov : minkowskiMetric4.leviCivitaConnection W x e0 = (-2 : ℝ) • e0 := by
    rw [minkowskiMetric4_def, leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hmdiff e0]
    have hf := leviCivitaConnection_eq_fderiv_model_space (x := x) hdiff
      (EuclideanSpace.basisFun (Fin 4) ℝ 0)
    change CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)) W x e0 = fderiv ℝ W x (EuclideanSpace.basisFun (Fin 4) ℝ 0) at hf
    rw [hf, hW_eq]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦
        (-2 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) y) • EuclideanSpace.basisFun (Fin 4) ℝ 0)
        (((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
          (EuclideanSpace.basisFun (Fin 4) ℝ 0)) x := by
      simpa only [neg_mul] using
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.const_mul (-2 : ℝ)).smul_const
          (EuclideanSpace.basisFun (Fin 4) ℝ 0))
    rw [hd.fderiv]; refine (NormedSpace.fromTangentSpace x).injective ?_; rw [map_smul]
    change (((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 0)) (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
      (-2 : ℝ) • EuclideanSpace.basisFun (Fin 4) ℝ 0
    simp [EuclideanSpace.proj]
  change minkowskiMetric4 x (minkowskiMetric4.leviCivitaConnection W x e0) e0 = 2
  rw [hcov, minkowskiMetric4_apply, map_smul, minkowskiBilin4CLM_apply]
  have he0 : NormedSpace.fromTangentSpace x e0 = EuclideanSpace.basisFun (Fin 4) ℝ 0 := rfl
  rw [he0]; simp

/-- **Negative soliton witness on 4D Minkowski space**: `ψ(t, x₁, x₂, x₃) = t²` with `β₂ = 0`
does **not** define a gradient Einstein soliton on `(ℝ⁴, minkowskiMetric4)`. -/
theorem not_isGradientEinsteinSoliton_minkowskiMetric4_timeSq :
    ¬ minkowskiMetric4.IsGradientEinsteinSoliton (fun y ↦ y 0 ^ 2) 0 := by
  intro hsol
  let x0 : EuclideanSpace ℝ (Fin 4) := 0
  let e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x0 := EuclideanSpace.basisFun (Fin 4) ℝ 0
  have heq := hsol.soliton_eq x0 e0 e0
  have hhess : minkowskiMetric4.hessian (fun y ↦ y 0 ^ 2) x0 e0 e0 = 2 :=
    hessian_minkowskiMetric4_timeSq_e0 x0
  have hric : minkowskiMetric4.leviCivitaConnection.ricciTensor x0 e0 e0 = 0 := by
    rw [minkowskiMetric4_def, ricciTensor_constNondegenerateMetric]; rfl
  have hsc : minkowskiMetric4.scalarCurvature minkowskiMetric4.leviCivitaConnection x0 = 0 := by
    rw [minkowskiMetric4_def, scalarCurvature_constNondegenerateMetric]
  rw [hhess, hric, hsc] at heq; norm_num at heq

end Minkowski4Witnesses

end TauCeti.Manifold
