module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Nonlinear Parabolic Regularity, Hessian Concavity, and Continuation Predicates

Predicate layer and auxiliary calculus lemmas for nonlinear parabolic regularity and maximal
continuation on domains in `EuclideanSpace ℝ (Fin n)`:

1. **Quasilinear operators and Hessian concavity/convexity**: `quasilinearParabolicOp`,
   `matrixPartialDeriv_quasilinearParabolicOp`, `IsHessianConcaveOn`, `IsHessianConvexOn`,
   and `isHessianConcaveOn_quasilinear`.
2. **De-bundled parabolic solution, jet, uniform parabolicity, and a priori bound predicates**:
   `IsParabolicSolutionOn`, `IsParabolicIBVPSolutionOn`, `HasParabolicJetIn`,
   `IsUniformlyParabolicAlongOn`, `HasParabolicC11BoundOn`, `HasParabolicC21BoundOn`, and
   `HasMaximalParabolicContinuation`.
3. **Auxiliary calculus lemmas**: `matrixPartialDeriv_trace_add_const`,
   `matrixPartialDeriv_neg_comp_neg`, `memParabolicHolderC2Beta_neg`,
   `gradient_apply_eq_fderiv`, and `deriv_time_eq_fderiv_uncurry`.

## References

* H. Amann, *Quasilinear parabolic problems via maximal regularity*, Adv. Differential Equations
  10 (2005), 1081–1110.
* M. G. Crandall, M. Kocan, and A. Święch, *$L^p$-theory for fully nonlinear uniformly parabolic
  equations*, Comm. Partial Differential Equations 25 (2000), 1997–2053.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser, 1995.
* J. Prüss and G. Simonett, *Moving Interfaces and Quasilinear Parabolic Evolution Equations*,
  Birkhäuser, 2016.
* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: I*, Comm. Pure Appl.
  Math. 45 (1992), 27–76.
-/

noncomputable section
namespace PaperLib.Analysis.PDE

open Filter Function Matrix Metric Set Topology
open scoped ContDiff
open TauCeti.PDE

variable {n : ℕ}

/-! ### Quasilinear operators, Hessian concavity/convexity, and parabolic predicates -/

section Predicates

/-- Quasilinear second-order parabolic operator
`F(x, t, z, p, R) = ∑ i, ∑ j, a(x, t, z, p)_{ij} R_{ij} + b(x, t, z, p)`. -/
@[expose] public def quasilinearParabolicOp
    (a : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t z : ℝ) (p : EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i, ∑ j, a x t z p i j * R i j) + b x t z p

/-- The matrix partial derivative of `quasilinearParabolicOp a b` with respect to the
Hessian argument equals the principal coefficient matrix `a`. -/
@[simp] public theorem matrixPartialDeriv_quasilinearParabolicOp
    (a : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t z : ℝ) (p : EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) :
    matrixPartialDeriv (quasilinearParabolicOp a b x t z p) R = a x t z p := by
  change matrixPartialDeriv
    (fun M ↦ (∑ i, ∑ j, a x t z p i j * M i j) + b x t z p) R = a x t z p
  rw [matrixPartialDeriv_add_const]
  exact matrixPartialDeriv_trace_mul (fun _ ↦ rfl) R

/-- Concavity of `F(x, t, z, p, R)` in the symmetric Hessian `R` along segments in `Ω_jet`. -/
@[expose] public def IsHessianConcaveOn
    (Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
    (∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet) → ∀ θ ∈ Icc (0 : ℝ) 1,
      (1 - θ) * F x t z p R₁ + θ * F x t z p R₂ ≤ F x t z p ((1 - θ) • R₁ + θ • R₂)

/-- Every operator is vacuously Hessian-concave on the empty 2-jet set `∅`. -/
@[simp] public theorem isHessianConcaveOn_empty
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ} :
    IsHessianConcaveOn (∅ : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)) F :=
  fun _ _ _ _ _ _ _ _ h θ hθ ↦ (h θ hθ).elim

/-- Convexity of `F(x, t, z, p, R)` in the symmetric Hessian `R` along segments in `Ω_jet`. -/
@[expose] public def IsHessianConvexOn
    (Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
    (∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet) → ∀ θ ∈ Icc (0 : ℝ) 1,
      F x t z p ((1 - θ) • R₁ + θ • R₂) ≤ (1 - θ) * F x t z p R₁ + θ * F x t z p R₂

/-- Every operator is vacuously Hessian-convex on the empty 2-jet set `∅`. -/
@[simp] public theorem isHessianConvexOn_empty
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ} :
    IsHessianConvexOn (∅ : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)) F :=
  fun _ _ _ _ _ _ _ _ h θ hθ ↦ (h θ hθ).elim

/-- Every quasilinear operator is affine in `R`, hence Hessian-concave on any `Ω_jet`. -/
public theorem isHessianConcaveOn_quasilinear
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    (a_t : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ)
    (b_t : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHessianConcaveOn Ω_jet (quasilinearParabolicOp a_t b_t) := by
  intro x t z p R₁ R₂ _ _ _ θ _
  have h1 : ∀ c (M : Matrix (Fin n) (Fin n) ℝ),
      ∑ i, ∑ j, a_t x t z p i j * (c * M i j) =
        c * ∑ i, ∑ j, a_t x t z p i j * M i j := fun c M ↦ by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine Eq.ge ?_
  simp only [quasilinearParabolicOp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  rw [h1 (1 - θ) R₁, h1 θ R₂]
  ring

/-- Pointwise classical solution of the fully nonlinear parabolic PDE
`∂_t u = F(x, t, u, ∇ u, D² u)` on the space-time set `S`. -/
@[expose] public def IsParabolicSolutionOn
    (S : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ z ∈ S, deriv (u z.1) z.2 =
    F z.1 z.2 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1)
      (hessianMatrix (fun y ↦ u y z.2) z.1)

/-- Every function vacuously solves any parabolic PDE on the empty space-time set `∅`. -/
@[simp] public theorem isParabolicSolutionOn_empty
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsParabolicSolutionOn (∅ : Set (EuclideanSpace ℝ (Fin n) × ℝ)) F u :=
  fun _ hz ↦ hz.elim

/-- Classical initial-boundary value problem solution on `Q × (0, T]`, with initial datum
`u₀` on `D × {0}` and time-dependent Dirichlet boundary datum `g` on `Γ × [0, T]`. -/
@[expose] public def IsParabolicIBVPSolutionOn
    (Q D Γ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  IsParabolicSolutionOn (Q ×ˢ Ioc 0 T) F u ∧
    (∀ x ∈ D, u x 0 = u₀ x) ∧
    (∀ x ∈ Γ, ∀ t ∈ Icc 0 T, u x t = g x t)

/-- Every function vacuously satisfies the parabolic IBVP on empty interior, initial, and
boundary domains `∅`. -/
@[simp] public theorem isParabolicIBVPSolutionOn_empty
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsParabolicIBVPSolutionOn (∅ : Set (EuclideanSpace ℝ (Fin n))) ∅ ∅ F g u₀ T u :=
  ⟨fun _ hz ↦ hz.1.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩

/-- The parabolic 2-jet `(x, t, u(x, t), ∇ u(x, t), D² u(x, t))` lies in `K_jet` on `S`. -/
@[expose] public def HasParabolicJetIn
    (S : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ z ∈ S, (z.1, z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1,
    hessianMatrix (fun y ↦ u y z.2) z.1) ∈ K_jet

/-- Every function vacuously satisfies `HasParabolicJetIn` on the empty set `∅`. -/
@[simp] public theorem hasParabolicJetIn_empty
    {K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    HasParabolicJetIn (∅ : Set (EuclideanSpace ℝ (Fin n) × ℝ)) K_jet u :=
  fun _ hz ↦ hz.elim

/-- Uniform parabolicity of the linearized operator `∂F / ∂R` evaluated along the 2-jet of `u`
on `S` with ellipticity constants `(λ₀, Λ₀)`. -/
@[expose] public def IsUniformlyParabolicAlongOn
    (S : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (lam₀ Lam₀ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ z ∈ S, IsUniformlyParabolicMatrix lam₀ Lam₀
    (matrixPartialDeriv (F z.1 z.2 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))
      (hessianMatrix (fun y ↦ u y z.2) z.1))

/-- Every function vacuously satisfies `IsUniformlyParabolicAlongOn` on `∅`. -/
@[simp] public theorem isUniformlyParabolicAlongOn_empty
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {lam₀ Lam₀ : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsUniformlyParabolicAlongOn (∅ : Set (EuclideanSpace ℝ (Fin n) × ℝ)) F lam₀ Lam₀ u :=
  fun _ hz ↦ hz.elim

/-- Pointwise `C^{1;1}` bound `|u| + ‖∇ u‖ + |∂_t u| ≤ M` on `S`. -/
@[expose] public def HasParabolicC11BoundOn
    (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (M : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ z ∈ S, |u z.1 z.2| + ‖gradient (fun y ↦ u y z.2) z.1‖ + |deriv (u z.1) z.2| ≤ M

/-- Every function vacuously satisfies `HasParabolicC11BoundOn` on `∅`. -/
@[simp] public theorem hasParabolicC11BoundOn_empty
    {M : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    HasParabolicC11BoundOn (∅ : Set (EuclideanSpace ℝ (Fin n) × ℝ)) M u :=
  fun _ hz ↦ hz.elim

/-- Pointwise `C^{2;1}` bound `|u| + ‖∇ u‖ + |∂_t u| + ∑_{i,j} |D²_{ij} u| ≤ M` on `S`. -/
@[expose] public def HasParabolicC21BoundOn
    (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (M : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ z ∈ S, |u z.1 z.2| + ‖gradient (fun y ↦ u y z.2) z.1‖ + |deriv (u z.1) z.2| +
    (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y z.2) z.1 i j|) ≤ M

/-- Every function vacuously satisfies `HasParabolicC21BoundOn` on `∅`. -/
@[simp] public theorem hasParabolicC21BoundOn_empty
    {M : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    HasParabolicC21BoundOn (∅ : Set (EuclideanSpace ℝ (Fin n) × ℝ)) M u :=
  fun _ hz ↦ hz.elim

/-- Existence of a maximal admissible `C^k` parabolic IBVP solution on `closure Q × [0, T_max)`
(`0 < T_max ≤ ⊤`) satisfying the compact-jet, uniform-parabolicity, and derivative continuation
alternative up to order `k`. -/
@[expose] public def HasMaximalParabolicContinuation
    (k : WithTop ℕ∞) (Q : Set (EuclideanSpace ℝ (Fin n)))
    (Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (T_max : ENNReal) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ), 0 < T_max ∧
    (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ENNReal.ofReal t < T_max → ContDiffAt ℝ k (uncurry u) (x, t)) ∧
    (∀ x ∈ closure Q, ∀ t, 0 ≤ t → ENNReal.ofReal t < T_max →
      (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet) ∧
    (∀ x ∈ Q, ∀ t, 0 < t → ENNReal.ofReal t < T_max → deriv (u x) t =
      F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) ∧
    (∀ x ∈ closure Q, u x 0 = u₀ x) ∧
    (∀ x ∈ frontier Q, ∀ t, 0 ≤ t → ENNReal.ofReal t < T_max → u x t = g x t) ∧
    ((∀ T_star, 0 < T_star → ENNReal.ofReal T_star = T_max →
      (∃ K_jet, IsCompact K_jet ∧ K_jet ⊆ Ω_jet ∧
        HasParabolicJetIn (closure Q ×ˢ Ico 0 T_star) K_jet u) ∧
      (∃ lam₁ Lam₁, 0 < lam₁ ∧ lam₁ ≤ Lam₁ ∧
        IsUniformlyParabolicAlongOn (closure Q ×ˢ Ico 0 T_star) F lam₁ Lam₁ u) ∧
      ∀ m : ℕ, (m : WithTop ℕ∞) ≤ k → ∃ C_m ≥ 0, ∀ x ∈ closure Q, ∀ t ∈ Ico 0 T_star,
        ‖iteratedFDeriv ℝ m (uncurry u) (x, t)‖ ≤ C_m) → T_max = ⊤)

/-- The empty spatial domain `∅` vacuously admits a maximal `C^k` parabolic continuation
with `T_max = ⊤`. -/
@[simp] public theorem hasMaximalParabolicContinuation_empty {k : WithTop ℕ∞}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasMaximalParabolicContinuation k (∅ : Set (EuclideanSpace ℝ (Fin n))) Ω_jet F g u₀ :=
  ⟨⊤, 0, ENNReal.zero_lt_top, fun _ hx ↦ (closure_empty.subset hx).elim,
    fun _ hx ↦ (closure_empty.subset hx).elim, fun _ hx ↦ hx.elim,
    fun _ hx ↦ (closure_empty.subset hx).elim, fun _ hx ↦ (frontier_empty.subset hx).elim,
    fun _ ↦ rfl⟩

end Predicates

/-! ### Auxiliary calculus lemmas -/

section AuxCalculus

/-- The matrix partial derivative of `M ↦ (∑ k, M k k) + c` is the identity matrix. -/
public theorem matrixPartialDeriv_trace_add_const (c : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    matrixPartialDeriv (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (∑ k : Fin n, M k k) + c) R = 1 := by
  rw [matrixPartialDeriv_add_const]
  exact matrixPartialDeriv_trace_mul (fun M ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]) R

/-- Reflecting both the matrix argument and output evaluates `matrixPartialDeriv` at `-R`. -/
public theorem matrixPartialDeriv_neg_comp_neg (G : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    matrixPartialDeriv (fun M ↦ -G (-M)) R = matrixPartialDeriv G (-R) := by
  ext i j
  rw [matrixPartialDeriv_apply, matrixPartialDeriv_apply]
  let h : ℝ → ℝ := fun t ↦ G ((-R) + t • Matrix.single i j 1)
  have hfun : (fun s : ℝ ↦ -G (-(R + s • Matrix.single i j 1))) = fun s ↦ -h (-s) :=
    funext fun s ↦ by
      dsimp only [h]
      congr 2
      ext a b
      simp [Matrix.add_apply]
      ring
  rw [hfun, show deriv (fun s ↦ -h (-s)) 0 = -deriv (fun s ↦ h (-s)) 0 from
    congr_fun (deriv.neg' (f := fun s ↦ h (-s))) 0, deriv_comp_neg (f := h), neg_zero, neg_neg]

/-- Parabolic `C^{2,β}` membership is preserved under negation `u ↦ -u`. -/
public theorem memParabolicHolderC2Beta_neg {β C₂ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : MemParabolicHolderC2Beta β C₂ S (fun x t ↦ -u x t)) :
    MemParabolicHolderC2Beta β C₂ S u := by
  have hgrad_neg : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      gradient (fun y ↦ -f y) x = -gradient f x := fun f x ↦ by
    simp only [gradient, fderiv_fun_neg, map_neg]
  have hderiv_neg : ∀ (g : ℝ → ℝ) (t : ℝ), deriv (fun s ↦ -g s) t = -deriv g t := fun g t ↦
    congr_fun (deriv.neg' (f := g)) t
  have hhess_neg : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      hessianMatrix (fun y ↦ -f y) x = -hessianMatrix f x := hessianMatrix_neg
  obtain ⟨hβ0, hβ1, hC, h0, h1, h2, h3, hreg⟩ := memParabolicHolderC2Beta_iff.mp hu
  refine memParabolicHolderC2Beta_iff.mpr ⟨hβ0, hβ1, hC, fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_,
    fun z₁ hz₁ z₂ hz₂ i j ↦ ?_, fun x t₁ t₂ h₁ h₂ ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h0 z hz
    rw [hgrad_neg, norm_neg] at a2
    rw [hderiv_neg, abs_neg] at a3
    exact ⟨by simpa using a1, a2, a3, fun i j ↦ by
      have hij := a4 i j
      rwa [hhess_neg, Matrix.neg_apply, abs_neg] at hij⟩
  · have h1' := h1 z₁ hz₁ z₂ hz₂
    rwa [hderiv_neg, hderiv_neg, ← neg_sub', abs_neg] at h1'
  · have h2' := h2 z₁ hz₁ z₂ hz₂ i j
    rwa [hhess_neg, hhess_neg, Matrix.neg_apply, Matrix.neg_apply,
      ← neg_sub', abs_neg] at h2'
  · have h3' := h3 x t₁ t₂ h₁ h₂
    rwa [hgrad_neg, hgrad_neg, ← neg_sub', norm_neg] at h3'
  · refine ⟨?_, by simpa using (hreg z hz).2.neg⟩
    have hun : uncurry u = fun p ↦ -uncurry (fun x t ↦ -u x t) p :=
      funext fun p ↦ by simp [uncurry]
    rw [hun]
    exact (hreg z hz).1.neg

/-- The `i`-th coordinate of `gradient f x` equals `fderiv ℝ f x` on the `i`-th basis vector. -/
public theorem gradient_apply_eq_fderiv (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h := congr_arg (fun L ↦ L (EuclideanSpace.single i 1))
    (toDual_gradient (𝕜 := ℝ) (f := f) (x := x))
  have hi : inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) = gradient f x i := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i] <;> simp +contextual
  rwa [InnerProductSpace.toDual_apply_apply, hi] at h

/-- Time derivative `deriv (u x) t` equals `fderiv ℝ (uncurry u) (x, t) (0, 1)` at points of
joint differentiability. -/
public theorem deriv_time_eq_fderiv_uncurry {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hdiff : DifferentiableAt ℝ (uncurry u) (x, t)) :
    deriv (u x) t = fderiv ℝ (uncurry u) (x, t) (0, 1) := by
  have h : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t h).deriv

end AuxCalculus

end PaperLib.Analysis.PDE
end
