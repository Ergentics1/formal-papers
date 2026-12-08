module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.ActionAngle
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Andoyer Resonance Hamiltonians, Symplectic Form, and Three-Regime Bifurcations

This module develops the planar Andoyer Hamiltonian family (second fundamental model of orbital
resonance; Henrard–Lemaître 1983, Borderies–Goldreich 1984, Ferraz-Mello 2007), specializing to
the $k = 2$ mean-motion resonance model in action-angle and canonical Cartesian coordinates:

1. **General and $k = 2$ Andoyer Hamiltonians**: `Dynamics.andoyerHamiltonian`,
   `Dynamics.andoyerHamiltonianTwo`, and `Dynamics.andoyerCartesian`, with general-$k$ symmetries,
   nonvanishing resonant modulation (`Dynamics.andoyerHamiltonian_resonant_oscillation_pos`),
   low-order specializations ($k = 1, 2, 3, 4$, including `Dynamics.andoyerHamiltonian_two_eq` and
   fourth-order coercivity `Dynamics.andoyerHamiltonian_four_ge`), and canonical polar-to-Cartesian
   equivalence `Dynamics.andoyerCartesian_polar` (matching `TauCeti.oscillatorActionAngle 1 1`,
   which preserves `TauCeti.stdSymplecticForm (V := ℝ)`).
2. **Smoothness, Hamiltonian vector field, and Hessian classification**: `C^∞` regularity
   (`Dynamics.contDiff_andoyerCartesian`), Fréchet derivatives, Hamilton's equations for
   `TauCeti.stdSymplecticForm (V := ℝ)` (`Dynamics.hamiltonianVectorField_andoyerCartesian`),
   critical-point equivalence (`Dynamics.andoyerCartesian_critical_iff`), Hessian matrices
   (`Dynamics.andoyerHessianMatrix`), Morse nondegeneracy via
   `TauCeti.IsNondegenerateCriticalPoint`, and a `TauCeti.hessianOperator` bridge on
   `EuclideanSpace ℝ (Fin 2)`.
3. **Three-regime phase-portrait classification and exact separatrix factorization**:
   `Dynamics.AndoyerRegime` (`subcritical` $\delta < -1$, `homoclinic` $-1 < \delta < 0$,
   `innerCirculation` $\delta > 0$) plus the bifurcation boundaries $\delta = -1$ and $\delta = 0$,
   global minima at $(\pm\sqrt{1+\delta}, 0)$, the figure-8 homoclinic separatrix for
   $-1 < \delta < 0$, and the two-circle vesica-piscis separatrix factorization
   $(z_1 \mp 1/\sqrt{2})^2 + z_2^2 = \delta + 1/2$ for $\delta \ge 0$.

## Main declarations

- `Dynamics.andoyerHamiltonian`, `Dynamics.andoyerHamiltonianTwo`, `Dynamics.andoyerCartesian`:
  general $k$-th order Andoyer Hamiltonian, $k = 2$ action-angle form, and Cartesian polynomial
  form.
- `Dynamics.andoyerHamiltonian_resonant_oscillation`, `Dynamics.andoyerHamiltonian_two_eq`,
  `Dynamics.andoyerHamiltonian_four_ge`, `Dynamics.andoyerCartesian_polar`: general-$k$ resonant
  modulation, $k = 1, 2, 3, 4$ specializations, fourth-order coercivity, and canonical
  polar-to-Cartesian equivalence.
- `Dynamics.contDiff_andoyerCartesian`, `Dynamics.hasFDerivAt_andoyerCartesian`,
  `Dynamics.hamiltonianVectorField_andoyerCartesian`, `Dynamics.andoyerCartesian_critical_iff`:
  smoothness, Hamilton's equations on $(\mathbb{R} \times \mathbb{R}, \omega_0)$, and equilibrium
  characterization.
- `Dynamics.fderiv_fderiv_andoyerCartesian_apply`, `Dynamics.andoyerHessianMatrix`,
  `Dynamics.isNondegenerateCriticalPoint_andoyerCartesian_zero_iff`,
  `Dynamics.isNondegenerateCriticalPoint_andoyerCartesian_equatorial`,
  `Dynamics.isNondegenerateCriticalPoint_andoyerCartesian_saddle`: Hessian quadratic forms,
  matrices, determinants, and Morse nondegeneracy at all equilibrium families.
- `Dynamics.AndoyerRegime`, `Dynamics.andoyerCartesian_eq_separatrix_iff`,
  `Dynamics.andoyerSeparatrix_two_circles_inter_iff`, `Dynamics.andoyerRegime_classification`:
  three-regime classification, figure-8 homoclinic separatrix, and vesica-piscis two-circle
  separatrix factorization.
-/

public section

namespace Dynamics

open ContinuousLinearMap Matrix Set
open scoped ContDiff InnerProductSpace

/-! ### General and $k = 2$ Andoyer Hamiltonians -/

section Hamiltonians

/-- The general $k$-th order Andoyer resonance Hamiltonian in action-angle coordinates
$(\gamma, \Gamma)$ (with resonance order $k \ge 1$ and detuning parameter $\delta \in \mathbb{R}$):
$\mathcal{H}_{k,\delta}(\gamma, \Gamma) = -(1 + 2\delta)\Gamma + 2\Gamma^2 +
\Gamma^{k/2}\cos(k\gamma)$.
This normalization places the quadratic term at $2\Gamma^2 = \frac{1}{2}(u^2 + p_u^2)^2$ in
canonical polar coordinates, keeps the resonant coupling nonvanishing ($= 1$) for every $k \ge 1$
(strictly inside the bounded elliptic regime $|\varepsilon/\beta| = \frac{1}{2} < 1$ at $k = 4$),
and specializes verbatim at $k = 2$ to `Dynamics.andoyerHamiltonianTwo`. -/
noncomputable def andoyerHamiltonian (k : ℕ) (δ γ Γ : ℝ) : ℝ :=
  -(1 + 2 * δ) * Γ + 2 * Γ ^ 2 + Γ ^ ((k : ℝ) / 2) * Real.cos ((k : ℝ) * γ)

/-- Definitional equation for `Dynamics.andoyerHamiltonian`. -/
lemma andoyerHamiltonian_def (k : ℕ) (δ γ Γ : ℝ) :
    andoyerHamiltonian k δ γ Γ =
      -(1 + 2 * δ) * Γ + 2 * Γ ^ 2 + Γ ^ ((k : ℝ) / 2) * Real.cos ((k : ℝ) * γ) := by
  rfl

/-- Pointwise evaluation of `Dynamics.andoyerHamiltonian`. -/
@[simp, grind =]
lemma andoyerHamiltonian_apply (k : ℕ) (δ γ Γ : ℝ) :
    andoyerHamiltonian k δ γ Γ =
      -(1 + 2 * δ) * Γ + 2 * Γ ^ 2 + Γ ^ ((k : ℝ) / 2) * Real.cos ((k : ℝ) * γ) := by
  rfl

/-- The $k = 2$ Andoyer resonance Hamiltonian in action-angle coordinates $(\gamma, \Gamma)$:
$H_2(\gamma, \Gamma) = -(1 + 2\delta)\Gamma + 2\Gamma^2 + \Gamma \cos(2\gamma)$. -/
noncomputable def andoyerHamiltonianTwo (δ γ Γ : ℝ) : ℝ :=
  -(1 + 2 * δ) * Γ + 2 * Γ ^ 2 + Γ * Real.cos (2 * γ)

/-- Definitional equation for `Dynamics.andoyerHamiltonianTwo`. -/
lemma andoyerHamiltonianTwo_def (δ γ Γ : ℝ) :
    andoyerHamiltonianTwo δ γ Γ = -(1 + 2 * δ) * Γ + 2 * Γ ^ 2 + Γ * Real.cos (2 * γ) := by
  rfl

/-- Pointwise evaluation of `Dynamics.andoyerHamiltonianTwo`. -/
@[simp, grind =]
lemma andoyerHamiltonianTwo_apply (δ γ Γ : ℝ) :
    andoyerHamiltonianTwo δ γ Γ = -(1 + 2 * δ) * Γ + 2 * Γ ^ 2 + Γ * Real.cos (2 * γ) := by
  rfl

/-- At $k = 2$ on the physical domain $\Gamma \ge 0$, `Dynamics.andoyerHamiltonian` specializes to
`Dynamics.andoyerHamiltonianTwo`. -/
theorem andoyerHamiltonian_two_eq (δ γ Γ : ℝ) (hΓ : 0 ≤ Γ) :
    andoyerHamiltonian 2 δ γ Γ = andoyerHamiltonianTwo δ γ Γ := by
  rw [andoyerHamiltonian_apply, andoyerHamiltonianTwo_apply]
  have hrpow : Γ ^ ((2 : ℝ) / 2) = Γ := by
    have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
    rw [hdiv]
    rcases hΓ.eq_or_lt with rfl | _
    · simp
    · exact Real.rpow_one Γ
  simp only [Nat.cast_ofNat]
  rw [hrpow]

/-- For every resonance order $k \ge 1$, `Dynamics.andoyerHamiltonian` vanishes at $\Gamma = 0$. -/
theorem andoyerHamiltonian_zero_action {k : ℕ} (hk : k ≠ 0) (δ γ : ℝ) :
    andoyerHamiltonian k δ γ 0 = 0 := by
  rw [andoyerHamiltonian_apply]
  have hkpos : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  rw [Real.zero_rpow hkpos.ne']
  ring

/-- Angle-reflection symmetry $\gamma \mapsto -\gamma$ of `Dynamics.andoyerHamiltonian`. -/
theorem andoyerHamiltonian_neg_angle (k : ℕ) (δ γ Γ : ℝ) :
    andoyerHamiltonian k δ (-γ) Γ = andoyerHamiltonian k δ γ Γ := by
  simp only [andoyerHamiltonian_apply, mul_neg, Real.cos_neg]

/-- $k$-fold rotational symmetry $\gamma \mapsto \gamma + 2\pi / k$ of
`Dynamics.andoyerHamiltonian` for $k \ge 1$. -/
theorem andoyerHamiltonian_add_two_pi_div {k : ℕ} (hk : k ≠ 0) (δ γ Γ : ℝ) :
    andoyerHamiltonian k δ (γ + 2 * Real.pi / (k : ℝ)) Γ = andoyerHamiltonian k δ γ Γ := by
  rw [andoyerHamiltonian_apply, andoyerHamiltonian_apply]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hang : (k : ℝ) * (γ + 2 * Real.pi / (k : ℝ)) = (k : ℝ) * γ + 2 * Real.pi := by
    field_simp [hkR]
  rw [hang, Real.cos_add_two_pi]

/-- Exact resonant peak-to-trough modulation amplitude of `Dynamics.andoyerHamiltonian` for any
order $k \ge 1$: $\mathcal{H}_{k,\delta}(0, \Gamma) - \mathcal{H}_{k,\delta}(\pi/k, \Gamma) =
2\Gamma^{k/2}$. -/
theorem andoyerHamiltonian_resonant_oscillation {k : ℕ} (hk : k ≠ 0) (δ Γ : ℝ) :
    andoyerHamiltonian k δ 0 Γ - andoyerHamiltonian k δ (Real.pi / (k : ℝ)) Γ =
      2 * Γ ^ ((k : ℝ) / 2) := by
  rw [andoyerHamiltonian_apply, andoyerHamiltonian_apply]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hpi : (k : ℝ) * (Real.pi / (k : ℝ)) = Real.pi := mul_div_cancel₀ Real.pi hkR
  rw [mul_zero, Real.cos_zero, hpi, Real.cos_pi]
  ring

/-- For every resonance order $k \ge 1$ and positive action $\Gamma > 0$, the resonant harmonic in
`Dynamics.andoyerHamiltonian` is strictly nonvanishing. -/
theorem andoyerHamiltonian_resonant_oscillation_pos {k : ℕ} (hk : k ≠ 0) (δ : ℝ) {Γ : ℝ}
    (hΓ : 0 < Γ) :
    0 < andoyerHamiltonian k δ 0 Γ - andoyerHamiltonian k δ (Real.pi / (k : ℝ)) Γ := by
  rw [andoyerHamiltonian_resonant_oscillation hk]
  have hrpow : 0 < Γ ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hΓ _
  linarith

/-- Specialization of `Dynamics.andoyerHamiltonian` at $k = 1$ (first-order resonance). -/
theorem andoyerHamiltonian_one_eq (δ γ Γ : ℝ) :
    andoyerHamiltonian 1 δ γ Γ = -(1 + 2 * δ) * Γ + 2 * Γ ^ 2 + Real.sqrt Γ * Real.cos γ := by
  rw [andoyerHamiltonian_apply]
  simp only [Nat.cast_one, one_mul]
  rw [← Real.sqrt_eq_rpow]

/-- Specialization of `Dynamics.andoyerHamiltonian` at $k = 3$ (third-order resonance) for
$\Gamma \ge 0$. -/
theorem andoyerHamiltonian_three_eq (δ γ Γ : ℝ) (hΓ : 0 ≤ Γ) :
    andoyerHamiltonian 3 δ γ Γ =
      -(1 + 2 * δ) * Γ + 2 * Γ ^ 2 + Γ * Real.sqrt Γ * Real.cos (3 * γ) := by
  rw [andoyerHamiltonian_apply]
  simp only [Nat.cast_ofNat]
  have hrpow : Γ ^ ((3 : ℝ) / 2) = Γ * Real.sqrt Γ := by
    have hsplit : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [hsplit]
    rcases hΓ.eq_or_lt with rfl | hpos
    · have hne : (1 : ℝ) + 1 / 2 ≠ 0 := by norm_num
      rw [Real.zero_rpow hne]
      simp
    · rw [Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hrpow]

/-- Specialization of `Dynamics.andoyerHamiltonian` at $k = 4$ (fourth-order resonance). -/
theorem andoyerHamiltonian_four_eq (δ γ Γ : ℝ) :
    andoyerHamiltonian 4 δ γ Γ = -(1 + 2 * δ) * Γ + (2 + Real.cos (4 * γ)) * Γ ^ 2 := by
  rw [andoyerHamiltonian_apply]
  simp only [Nat.cast_ofNat]
  have hrpow : Γ ^ ((4 : ℝ) / 2) = Γ ^ 2 := by
    have hdiv : (4 : ℝ) / 2 = (2 : ℕ) := by norm_num
    rw [hdiv, Real.rpow_natCast]
  rw [hrpow]
  ring

/-- Coercivity lower bound at $k = 4$: since $2 + \cos(4\gamma) \ge 1$, the fourth-order
`Dynamics.andoyerHamiltonian` lies in the bounded elliptic regime for all $\delta, \gamma, \Gamma$
in $\mathbb{R}$. -/
theorem andoyerHamiltonian_four_ge (δ γ Γ : ℝ) :
    -(1 + 2 * δ) * Γ + Γ ^ 2 ≤ andoyerHamiltonian 4 δ γ Γ := by
  rw [andoyerHamiltonian_four_eq]
  nlinarith [Real.neg_one_le_cos (4 * γ), sq_nonneg Γ]

/-- The $k = 2$ Andoyer Hamiltonian in canonical Cartesian coordinates $z = (u, p_u) \in
\mathbb{R} \times \mathbb{R}$:
$H_\delta(u, p_u) = -(1 + \delta)u^2 - \delta p_u^2 + \frac{1}{2}(u^2 + p_u^2)^2$. -/
noncomputable def andoyerCartesian (δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  -(1 + δ) * z.1 ^ 2 - δ * z.2 ^ 2 + (1 / 2 : ℝ) * (z.1 ^ 2 + z.2 ^ 2) ^ 2

/-- Definitional equation for `Dynamics.andoyerCartesian`. -/
lemma andoyerCartesian_def (δ : ℝ) :
    andoyerCartesian δ = fun z : ℝ × ℝ ↦
      -(1 + δ) * z.1 ^ 2 - δ * z.2 ^ 2 + (1 / 2 : ℝ) * (z.1 ^ 2 + z.2 ^ 2) ^ 2 := by
  rfl

/-- Pointwise evaluation of `Dynamics.andoyerCartesian`. -/
@[simp, grind =]
lemma andoyerCartesian_apply (δ : ℝ) (z : ℝ × ℝ) :
    andoyerCartesian δ z =
      -(1 + δ) * z.1 ^ 2 - δ * z.2 ^ 2 + (1 / 2 : ℝ) * (z.1 ^ 2 + z.2 ^ 2) ^ 2 := by
  rfl

/-- Energy of `Dynamics.andoyerCartesian` at the origin $(0, 0)$. -/
theorem andoyerCartesian_zero (δ : ℝ) : andoyerCartesian δ (0, 0) = 0 := by
  simp [andoyerCartesian_apply]

/-- Central $\mathbb{Z}_2$-symmetry of `Dynamics.andoyerCartesian`. -/
theorem andoyerCartesian_neg (δ : ℝ) (z : ℝ × ℝ) :
    andoyerCartesian δ (-z) = andoyerCartesian δ z := by
  simp only [andoyerCartesian_apply, Prod.fst_neg, Prod.snd_neg, neg_sq]

/-- Reflection symmetry across the momentum axis $u \mapsto -u$. -/
theorem andoyerCartesian_neg_fst (δ u p : ℝ) :
    andoyerCartesian δ (-u, p) = andoyerCartesian δ (u, p) := by
  simp only [andoyerCartesian_apply, neg_sq]

/-- Reflection symmetry across the position axis $p_u \mapsto -p_u$. -/
theorem andoyerCartesian_neg_snd (δ u p : ℝ) :
    andoyerCartesian δ (u, -p) = andoyerCartesian δ (u, p) := by
  simp only [andoyerCartesian_apply, neg_sq]

/-- Polar-to-Cartesian equivalence for the $k = 2$ Andoyer Hamiltonian under
$(u, p_u) = (\sqrt{2\Gamma}\sin\gamma,\, \sqrt{2\Gamma}\cos\gamma)$ for $\Gamma \ge 0$. -/
theorem andoyerCartesian_polar (δ γ Γ : ℝ) (hΓ : 0 ≤ Γ) :
    andoyerCartesian δ (Real.sqrt (2 * Γ) * Real.sin γ, Real.sqrt (2 * Γ) * Real.cos γ) =
      andoyerHamiltonianTwo δ γ Γ := by
  have hsq : Real.sqrt (2 * Γ) ^ 2 = 2 * Γ := Real.sq_sqrt (by linarith)
  have hcos2 : Real.cos (2 * γ) = Real.cos γ ^ 2 - Real.sin γ ^ 2 := Real.cos_two_mul' γ
  have hsc : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
  rw [andoyerCartesian_apply, andoyerHamiltonianTwo_apply]
  dsimp only
  rw [mul_pow, mul_pow, hsq]
  calc
    -(1 + δ) * (2 * Γ * Real.sin γ ^ 2) - δ * (2 * Γ * Real.cos γ ^ 2) +
        (1 / 2 : ℝ) * (2 * Γ * Real.sin γ ^ 2 + 2 * Γ * Real.cos γ ^ 2) ^ 2
      = -(1 + δ) * (2 * Γ * Real.sin γ ^ 2) - δ * (2 * Γ * Real.cos γ ^ 2) +
          (1 / 2 : ℝ) * (2 * Γ * (Real.sin γ ^ 2 + Real.cos γ ^ 2)) ^ 2 := by ring
    _ = -(1 + δ) * (2 * Γ * Real.sin γ ^ 2) - δ * (2 * Γ * Real.cos γ ^ 2) +
          (1 / 2 : ℝ) * (2 * Γ * 1) ^ 2 := by rw [hsc]
    _ = -(1 + 2 * δ) * Γ * (Real.sin γ ^ 2 + Real.cos γ ^ 2) + 2 * Γ ^ 2 +
          Γ * (Real.cos γ ^ 2 - Real.sin γ ^ 2) := by ring
    _ = -(1 + 2 * δ) * Γ + 2 * Γ ^ 2 + Γ * Real.cos (2 * γ) := by rw [hsc, hcos2]; ring

/-- Identification of the Andoyer canonical polar map with `TauCeti.oscillatorActionAngle 1 1`. -/
theorem oscillatorActionAngle_one_one (y : ℝ × ℝ) :
    TauCeti.oscillatorActionAngle 1 1 y =
      (Real.sqrt (2 * y.2) * Real.sin y.1, Real.sqrt (2 * y.2) * Real.cos y.1) := by
  rw [TauCeti.oscillatorActionAngle_apply]
  simp

/-- For $\Gamma > 0$, the polar map $(\gamma, \Gamma) \mapsto (\sqrt{2\Gamma}\sin\gamma,
\sqrt{2\Gamma}\cos\gamma)$ is symplectic for `TauCeti.stdSymplecticForm (V := ℝ)`. -/
theorem stdSymplecticForm_fderiv_andoyerPolar {y : ℝ × ℝ} (hy : 0 < y.2) (u v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm
        (fderiv ℝ (fun w : ℝ × ℝ ↦
          (Real.sqrt (2 * w.2) * Real.sin w.1, Real.sqrt (2 * w.2) * Real.cos w.1)) y u)
        (fderiv ℝ (fun w : ℝ × ℝ ↦
          (Real.sqrt (2 * w.2) * Real.sin w.1, Real.sqrt (2 * w.2) * Real.cos w.1)) y v) =
      TauCeti.stdSymplecticForm u v := by
  have heq : (fun w : ℝ × ℝ ↦
      (Real.sqrt (2 * w.2) * Real.sin w.1, Real.sqrt (2 * w.2) * Real.cos w.1)) =
      TauCeti.oscillatorActionAngle 1 1 :=
    (funext oscillatorActionAngle_one_one).symm
  rw [heq]
  exact TauCeti.stdSymplecticForm_fderiv_oscillatorActionAngle one_pos one_pos hy u v

end Hamiltonians

/-! ### Regularity, Hamiltonian Vector Field, and Hessian -/

section CalculusAndHessian

/-- The Cartesian $k = 2$ Andoyer Hamiltonian is $C^\infty$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_andoyerCartesian (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (andoyerCartesian δ) := by
  rw [andoyerCartesian_def]
  fun_prop

/-- Explicit Fréchet derivative of `Dynamics.andoyerCartesian δ` at $z = (u, p_u)$, formatted with
`innerSL` coproduct partials for `TauCeti.stdSymplecticForm_hamiltonianVectorField`. -/
theorem hasFDerivAt_andoyerCartesian (δ : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (andoyerCartesian δ)
      ((innerSL ℝ (-2 * (1 + δ) * z.1 + 2 * (z.1 ^ 2 + z.2 ^ 2) * z.1)).coprod
        (innerSL ℝ (-2 * δ * z.2 + 2 * (z.1 ^ 2 + z.2 ^ 2) * z.2))) z := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) (snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hr2 := (h1.pow 2).add (h2.pow 2)
  have htot := (((h1.pow 2).const_mul (-(1 + δ))).sub ((h2.pow 2).const_mul δ)).add
    ((hr2.pow 2).const_mul (1 / 2 : ℝ))
  refine (htot.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun w ↦ by
    simp [andoyerCartesian_apply])
  apply ContinuousLinearMap.ext
  intro v
  simp [smul_eq_mul]
  ring

/-- Pointwise evaluation of `fderiv ℝ (andoyerCartesian δ) z v`. -/
theorem fderiv_andoyerCartesian_apply (δ : ℝ) (z v : ℝ × ℝ) :
    fderiv ℝ (andoyerCartesian δ) z v =
      (-2 * (1 + δ) * z.1 + 2 * (z.1 ^ 2 + z.2 ^ 2) * z.1) * v.1 +
        (-2 * δ * z.2 + 2 * (z.1 ^ 2 + z.2 ^ 2) * z.2) * v.2 := by
  rw [(hasFDerivAt_andoyerCartesian δ z).fderiv]
  simp
  ring

/-- Hamilton's equations for `Dynamics.andoyerCartesian δ` under
`TauCeti.stdSymplecticForm (V := ℝ)`:
$\dot{u} = \partial_{p_u} H_\delta$ and $\dot{p}_u = -\partial_u H_\delta$. -/
theorem hamiltonianVectorField_andoyerCartesian (δ : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (andoyerCartesian δ) z =
      (-2 * δ * z.2 + 2 * (z.1 ^ 2 + z.2 ^ 2) * z.2,
        -(-2 * (1 + δ) * z.1 + 2 * (z.1 ^ 2 + z.2 ^ 2) * z.1)) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_andoyerCartesian δ z)

/-- Algebraic characterization of critical points `fderiv ℝ (andoyerCartesian δ) z = 0`. -/
theorem andoyerCartesian_fderiv_eq_zero_iff (δ : ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (andoyerCartesian δ) z = 0 ↔
      ((z.1 ^ 2 + z.2 ^ 2 - (1 + δ)) * z.1 = 0 ∧ (z.1 ^ 2 + z.2 ^ 2 - δ) * z.2 = 0) := by
  constructor
  · intro hz
    have hv1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) hz
    have hv2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) hz
    rw [fderiv_andoyerCartesian_apply] at hv1 hv2
    simp only [zero_apply, mul_one, mul_zero, add_zero, zero_add] at hv1 hv2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_andoyerCartesian_apply]
    simp only [zero_apply]
    linear_combination 2 * v.1 * h1 + 2 * v.2 * h2

/-- Critical-point equivalence between equilibria of the Hamiltonian vector field and zeros of the
critical equations $(u^2 + p_u^2 - (1 + \delta))u = 0$ and $(u^2 + p_u^2 - \delta)p_u = 0$. -/
theorem andoyerCartesian_critical_iff (δ : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (andoyerCartesian δ) z = 0 ↔
      ((z.1 ^ 2 + z.2 ^ 2 - (1 + δ)) * z.1 = 0 ∧ (z.1 ^ 2 + z.2 ^ 2 - δ) * z.2 = 0) := by
  rw [TauCeti.SymplecticForm.hamiltonianVectorField_eq_zero_iff,
    andoyerCartesian_fderiv_eq_zero_iff]

/-- Exact formula for the second Fréchet derivative bilinear form
$D^2 H_\delta(z)(v, w)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem fderiv_fderiv_andoyerCartesian_apply (δ : ℝ) (z v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) z v w =
      (-2 * (1 + δ) + 6 * z.1 ^ 2 + 2 * z.2 ^ 2) * (v.1 * w.1) +
        4 * z.1 * z.2 * (v.1 * w.2 + v.2 * w.1) +
        (-2 * δ + 2 * z.1 ^ 2 + 6 * z.2 ^ 2) * (v.2 * w.2) := by
  have hf_eq : fderiv ℝ (andoyerCartesian δ) = fun p : ℝ × ℝ ↦
      (-2 * (1 + δ) * p.1 + 2 * (p.1 ^ 2 + p.2 ^ 2) * p.1) • fst ℝ ℝ ℝ +
        (-2 * δ * p.2 + 2 * (p.1 ^ 2 + p.2 ^ 2) * p.2) • snd ℝ ℝ ℝ := by
    apply funext
    intro p
    apply ContinuousLinearMap.ext
    intro q
    rw [fderiv_andoyerCartesian_apply]
    simp only [add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul]
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hr2 := (h1.pow 2).add (h2.pow 2)
  have ha := (h1.const_mul (-2 * (1 + δ))).add ((hr2.mul h1).const_mul 2)
  have hb := (h2.const_mul (-2 * δ)).add ((hr2.mul h2).const_mul 2)
  have hdf := ((ha.smul_const (fst ℝ ℝ ℝ)).add (hb.smul_const (snd ℝ ℝ ℝ))).congr_of_eventuallyEq
    (show fderiv ℝ (andoyerCartesian δ) =ᶠ[nhds z] _ from
      Filter.Eventually.of_forall fun p ↦ by
        rw [hf_eq]
        apply ContinuousLinearMap.ext
        intro q
        simp only [add_apply, smul_apply, Pi.add_apply, Pi.mul_apply, coe_fst', coe_snd',
          smul_eq_mul]
        ring)
  rw [hdf.fderiv]
  simp only [add_apply, smulRight_apply, smul_apply, Pi.add_apply, coe_fst', coe_snd', smul_eq_mul]
  ring

/-- The $2 \times 2$ Hessian matrix of `Dynamics.andoyerCartesian δ` at $z = (u, p_u)$ in the
standard basis $((1, 0), (0, 1))$. -/
noncomputable def andoyerHessianMatrix (δ : ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-2 * (1 + δ) + 6 * z.1 ^ 2 + 2 * z.2 ^ 2, 4 * z.1 * z.2;
    4 * z.1 * z.2, -2 * δ + 2 * z.1 ^ 2 + 6 * z.2 ^ 2]

/-- Definitional equation for `Dynamics.andoyerHessianMatrix`. -/
lemma andoyerHessianMatrix_def (δ : ℝ) (z : ℝ × ℝ) :
    andoyerHessianMatrix δ z =
      !![-2 * (1 + δ) + 6 * z.1 ^ 2 + 2 * z.2 ^ 2, 4 * z.1 * z.2;
        4 * z.1 * z.2, -2 * δ + 2 * z.1 ^ 2 + 6 * z.2 ^ 2] := by
  rfl

/-- Coordinate entries of `Dynamics.andoyerHessianMatrix`. -/
@[simp, grind =]
lemma andoyerHessianMatrix_apply (δ : ℝ) (z : ℝ × ℝ) (i j : Fin 2) :
    andoyerHessianMatrix δ z i j =
      !![-2 * (1 + δ) + 6 * z.1 ^ 2 + 2 * z.2 ^ 2, 4 * z.1 * z.2;
        4 * z.1 * z.2, -2 * δ + 2 * z.1 ^ 2 + 6 * z.2 ^ 2] i j := by
  rfl

/-- `Dynamics.andoyerHessianMatrix δ z` agrees entrywise with the second Fréchet derivative
evaluated on the standard basis of $\mathbb{R} \times \mathbb{R}$. -/
theorem andoyerHessianMatrix_eq_fderiv_fderiv (δ : ℝ) (z : ℝ × ℝ) (i j : Fin 2) :
    andoyerHessianMatrix δ z i j =
      fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) z
        (if i = 0 then (1, 0) else (0, 1))
        (if j = 0 then (1, 0) else (0, 1)) := by
  fin_cases i <;> fin_cases j <;>
    simp [andoyerHessianMatrix_apply, fderiv_fderiv_andoyerCartesian_apply]

/-- Determinant of `Dynamics.andoyerHessianMatrix δ z`. -/
theorem det_andoyerHessianMatrix (δ : ℝ) (z : ℝ × ℝ) :
    (andoyerHessianMatrix δ z).det =
      (-2 * (1 + δ) + 6 * z.1 ^ 2 + 2 * z.2 ^ 2) *
          (-2 * δ + 2 * z.1 ^ 2 + 6 * z.2 ^ 2) -
        (4 * z.1 * z.2) ^ 2 := by
  rw [andoyerHessianMatrix_def, Matrix.det_fin_two_of]
  ring

/-- The $k = 2$ Andoyer Hamiltonian pulled back to the inner-product space
`EuclideanSpace ℝ (Fin 2)` for direct compatibility with `TauCeti.hessianOperator`. -/
noncomputable def andoyerCartesianEuclidean (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  andoyerCartesian δ (x 0, x 1)

/-- Definitional equation for `Dynamics.andoyerCartesianEuclidean`. -/
lemma andoyerCartesianEuclidean_def (δ : ℝ) :
    andoyerCartesianEuclidean δ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      andoyerCartesian δ (x 0, x 1) := by
  rfl

/-- Pointwise evaluation of `Dynamics.andoyerCartesianEuclidean`. -/
@[simp, grind =]
lemma andoyerCartesianEuclidean_apply (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    andoyerCartesianEuclidean δ x = andoyerCartesian δ (x 0, x 1) := by
  rfl

private noncomputable def coordPairCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))

private lemma andoyerCartesianEuclidean_eq_comp (δ : ℝ) :
    andoyerCartesianEuclidean δ = andoyerCartesian δ ∘ coordPairCLM := by
  funext x
  simp [andoyerCartesianEuclidean_apply, coordPairCLM]

/-- Smoothness of `Dynamics.andoyerCartesianEuclidean` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_andoyerCartesianEuclidean (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (andoyerCartesianEuclidean δ) := by
  rw [andoyerCartesianEuclidean_eq_comp]
  exact (contDiff_andoyerCartesian δ).comp coordPairCLM.contDiff

private lemma fderiv_fderiv_andoyerCartesianEuclidean (δ : ℝ)
    (x v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (andoyerCartesianEuclidean δ)) x v w =
      fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (x 0, x 1) (v 0, v 1) (w 0, w 1) := by
  rw [andoyerCartesianEuclidean_eq_comp]
  have hf : ContDiffAt ℝ 2 (andoyerCartesian δ) (coordPairCLM x) :=
    ((contDiff_andoyerCartesian δ).of_le (by simp)).contDiffAt
  have hL : ContDiffAt ℝ 2 (coordPairCLM : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) x :=
    coordPairCLM.contDiff.contDiffAt
  have hd1 : fderiv ℝ (coordPairCLM : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) = fun _ ↦ coordPairCLM :=
    funext fun y ↦ coordPairCLM.hasFDerivAt.fderiv
  have hd2 : fderiv ℝ (fderiv ℝ (coordPairCLM : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)) x = 0 := by
    rw [hd1]
    exact fderiv_const_apply coordPairCLM
  rw [TauCeti.fderiv_fderiv_comp_apply hf hL v w, hd2, hd1]
  simp [coordPairCLM]

/-- Matrix entries of `TauCeti.hessianOperator (andoyerCartesianEuclidean δ)` in the standard
orthonormal basis coincide with `Dynamics.andoyerHessianMatrix`. -/
theorem hessianOperator_andoyerCartesianEuclidean_single_apply (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    TauCeti.hessianOperator (andoyerCartesianEuclidean δ) x (EuclideanSpace.single j 1) i =
      andoyerHessianMatrix δ (x 0, x 1) i j := by
  have hcd : ContDiffAt ℝ 2 (andoyerCartesianEuclidean δ) x :=
    ((contDiff_andoyerCartesianEuclidean δ).of_le (by simp)).contDiffAt
  rw [TauCeti.hessianOperator_single_apply hcd i j, fderiv_fderiv_andoyerCartesianEuclidean,
    andoyerHessianMatrix_eq_fderiv_fderiv]
  fin_cases i <;> fin_cases j <;> simp

/-- The determinant of `TauCeti.hessianOperator (andoyerCartesianEuclidean δ) x` equals
`(Dynamics.andoyerHessianMatrix δ (x 0, x 1)).det`. -/
theorem det_hessianOperator_andoyerCartesianEuclidean (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.hessianOperator (andoyerCartesianEuclidean δ) x).det =
      (andoyerHessianMatrix δ (x 0, x 1)).det := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [b.det_hessianOperator]
  congr 1
  ext i j
  simp only [Matrix.of_apply, b, EuclideanSpace.basisFun_apply]
  rw [fderiv_fderiv_andoyerCartesianEuclidean, andoyerHessianMatrix_eq_fderiv_fderiv]
  fin_cases i <;> fin_cases j <;> simp [fderiv_fderiv_andoyerCartesian_apply]

/-! ### Hessian Signatures and Morse Nondegeneracy at Critical Points -/

/-- Second derivative bilinear form of `Dynamics.andoyerCartesian δ` at the origin $(0, 0)$. -/
theorem fderiv_fderiv_andoyerCartesian_zero (δ : ℝ) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (0, 0) v w =
      -2 * (1 + δ) * (v.1 * w.1) - 2 * δ * (v.2 * w.2) := by
  rw [fderiv_fderiv_andoyerCartesian_apply]
  ring

/-- At $(0, 0)$, the Hessian matrix is diagonal with entries $-2(1 + \delta)$ and $-2\delta$. -/
theorem andoyerHessianMatrix_zero (δ : ℝ) :
    andoyerHessianMatrix δ (0, 0) = Matrix.diagonal ![-2 * (1 + δ), -2 * δ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [andoyerHessianMatrix_apply]

/-- Determinant of the Hessian at $(0, 0)$: $\det D^2 H_\delta(0, 0) = 4\delta(1 + \delta)$. -/
theorem det_andoyerHessianMatrix_zero (δ : ℝ) :
    (andoyerHessianMatrix δ (0, 0)).det = 4 * δ * (1 + δ) := by
  rw [det_andoyerHessianMatrix]
  ring

/-- Exact Morse nondegeneracy characterization at the origin: $(0, 0)$ is a nondegenerate critical
point of `Dynamics.andoyerCartesian δ` if and only if $\delta \ne -1$ and $\delta \ne 0$. -/
theorem isNondegenerateCriticalPoint_andoyerCartesian_zero_iff (δ : ℝ) :
    TauCeti.IsNondegenerateCriticalPoint (andoyerCartesian δ) (0, 0) ↔ δ ≠ -1 ∧ δ ≠ 0 := by
  rw [TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft]
  have hcd : ContDiffAt ℝ 2 (andoyerCartesian δ) (0, 0) :=
    ((contDiff_andoyerCartesian δ).of_le (by simp)).contDiffAt
  have hfd : fderiv ℝ (andoyerCartesian δ) (0, 0) = 0 := by
    rw [andoyerCartesian_fderiv_eq_zero_iff]
    simp
  constructor
  · intro ⟨_, _, hsep⟩
    refine ⟨?_, ?_⟩
    · intro h1
      have hv : ((1 : ℝ), (0 : ℝ)) = 0 := hsep (1, 0) fun w ↦ by
        simp [fderiv_fderiv_andoyerCartesian_zero, h1]
      exact one_ne_zero (congrArg Prod.fst hv)
    · intro h0
      have hv : ((0 : ℝ), (1 : ℝ)) = 0 := hsep (0, 1) fun w ↦ by
        simp [fderiv_fderiv_andoyerCartesian_zero, h0]
      exact one_ne_zero (congrArg Prod.snd hv)
  · rintro ⟨h1, h0⟩
    refine ⟨hcd, hfd, fun v hv ↦ ?_⟩
    have hv1 := hv (1, 0)
    have hv2 := hv (0, 1)
    change fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (0, 0) v (1, 0) = 0 at hv1
    change fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (0, 0) v (0, 1) = 0 at hv2
    rw [fderiv_fderiv_andoyerCartesian_zero] at hv1 hv2
    have h1' : -2 * (1 + δ) ≠ 0 := fun h ↦ h1 (by linarith)
    have h2' : -2 * δ ≠ 0 := fun h ↦ h0 (by linarith)
    have hx : v.1 = 0 := (mul_eq_zero.mp (by linarith : (-2 * (1 + δ)) * v.1 = 0)).resolve_left h1'
    have hy : v.2 = 0 := (mul_eq_zero.mp (by linarith : (-2 * δ) * v.2 = 0)).resolve_left h2'
    exact Prod.ext hx hy

/-- For $\delta < -1$, the Hessian quadratic form at $(0, 0)$ is strictly positive definite. -/
theorem fderiv_fderiv_andoyerCartesian_zero_pos {δ : ℝ} (hδ : δ < -1) {v : ℝ × ℝ}
    (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (0, 0) v v := by
  rw [fderiv_fderiv_andoyerCartesian_zero]
  have ha : 0 < -2 * (1 + δ) := by linarith
  have hb : 0 < -2 * δ := by linarith
  have hne : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Prod.ext h.1 h.2)
  rcases hne with hv1 | hv2
  · nlinarith [mul_self_pos.mpr hv1, mul_self_nonneg v.2]
  · nlinarith [mul_self_nonneg v.1, mul_self_pos.mpr hv2]

/-- For $-1 < \delta < 0$, the Hessian at $(0, 0)$ is indefinite (hyperbolic saddle). -/
theorem fderiv_fderiv_andoyerCartesian_zero_indefinite {δ : ℝ} (hδ₁ : -1 < δ) (hδ₀ : δ < 0) :
    fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (0, 0) (1, 0) (1, 0) < 0 ∧
      0 < fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (0, 0) (0, 1) (0, 1) ∧
      (andoyerHessianMatrix δ (0, 0)).det < 0 := by
  rw [fderiv_fderiv_andoyerCartesian_zero, fderiv_fderiv_andoyerCartesian_zero,
    det_andoyerHessianMatrix_zero]
  exact ⟨by linarith, by linarith, by nlinarith⟩

/-- For $\delta > 0$, the Hessian quadratic form at $(0, 0)$ is strictly negative definite. -/
theorem fderiv_fderiv_andoyerCartesian_zero_neg {δ : ℝ} (hδ : 0 < δ) {v : ℝ × ℝ}
    (hv : v ≠ 0) :
    fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (0, 0) v v < 0 := by
  rw [fderiv_fderiv_andoyerCartesian_zero]
  have ha : 0 < 2 * (1 + δ) := by linarith
  have hb : 0 < 2 * δ := by linarith
  have hne : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Prod.ext h.1 h.2)
  rcases hne with hv1 | hv2
  · nlinarith [mul_self_pos.mpr hv1, mul_self_nonneg v.2]
  · nlinarith [mul_self_nonneg v.1, mul_self_pos.mpr hv2]

/-- Second derivative bilinear form at an equatorial equilibrium $(u, 0)$ with
$u^2 = 1 + \delta$. -/
theorem fderiv_fderiv_andoyerCartesian_equatorial {δ u : ℝ} (hu : u ^ 2 = 1 + δ)
    (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (u, 0) v w =
      4 * (1 + δ) * (v.1 * w.1) + 2 * (v.2 * w.2) := by
  rw [fderiv_fderiv_andoyerCartesian_apply]
  dsimp only
  rw [hu]
  ring

/-- Hessian matrix at an equatorial equilibrium $(u, 0)$ with $u^2 = 1 + \delta$: diagonal with
entries $4(1 + \delta)$ and $2$. -/
theorem andoyerHessianMatrix_equatorial {δ u : ℝ} (hu : u ^ 2 = 1 + δ) :
    andoyerHessianMatrix δ (u, 0) = Matrix.diagonal ![4 * (1 + δ), 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [andoyerHessianMatrix_apply, hu] <;> ring

/-- Determinant of the Hessian at an equatorial equilibrium $(u, 0)$ with $u^2 = 1 + \delta$. -/
theorem det_andoyerHessianMatrix_equatorial {δ u : ℝ} (hu : u ^ 2 = 1 + δ) :
    (andoyerHessianMatrix δ (u, 0)).det = 8 * (1 + δ) := by
  rw [det_andoyerHessianMatrix]
  dsimp only
  rw [hu]
  ring

/-- For $-1 < \delta$, every equatorial equilibrium $(u, 0)$ with $u^2 = 1 + \delta$ is a
nondegenerate critical point. -/
theorem isNondegenerateCriticalPoint_andoyerCartesian_equatorial {δ u : ℝ} (hδ : -1 < δ)
    (hu : u ^ 2 = 1 + δ) :
    TauCeti.IsNondegenerateCriticalPoint (andoyerCartesian δ) (u, 0) := by
  rw [TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft]
  have hcd : ContDiffAt ℝ 2 (andoyerCartesian δ) (u, 0) :=
    ((contDiff_andoyerCartesian δ).of_le (by simp)).contDiffAt
  have hfd : fderiv ℝ (andoyerCartesian δ) (u, 0) = 0 := by
    rw [andoyerCartesian_fderiv_eq_zero_iff]
    dsimp only
    rw [hu]
    simp
  refine ⟨hcd, hfd, fun v hv ↦ ?_⟩
  have hv1 := hv (1, 0)
  have hv2 := hv (0, 1)
  change fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (u, 0) v (1, 0) = 0 at hv1
  change fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (u, 0) v (0, 1) = 0 at hv2
  rw [fderiv_fderiv_andoyerCartesian_equatorial hu] at hv1 hv2
  have h1' : 4 * (1 + δ) ≠ 0 := by linarith
  have hx : v.1 = 0 := (mul_eq_zero.mp (by linarith : (4 * (1 + δ)) * v.1 = 0)).resolve_left h1'
  have hy : v.2 = 0 := by linarith
  exact Prod.ext hx hy

/-- For $-1 < \delta$, the Hessian quadratic form at $(u, 0)$ ($u^2 = 1 + \delta$) is strictly
positive definite (elliptic minimum). -/
theorem fderiv_fderiv_andoyerCartesian_equatorial_pos {δ u : ℝ} (hδ : -1 < δ) (hu : u ^ 2 = 1 + δ)
    {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (u, 0) v v := by
  rw [fderiv_fderiv_andoyerCartesian_equatorial hu]
  have ha : 0 < 4 * (1 + δ) := by linarith
  have hne : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Prod.ext h.1 h.2)
  rcases hne with hv1 | hv2
  · nlinarith [mul_self_pos.mpr hv1, mul_self_nonneg v.2]
  · nlinarith [mul_self_nonneg v.1, mul_self_pos.mpr hv2]

/-- Second derivative bilinear form at a vertical saddle $(0, p)$ with $p^2 = \delta$. -/
theorem fderiv_fderiv_andoyerCartesian_saddle {δ p : ℝ} (hp : p ^ 2 = δ) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (0, p) v w =
      -2 * (v.1 * w.1) + 4 * δ * (v.2 * w.2) := by
  rw [fderiv_fderiv_andoyerCartesian_apply]
  dsimp only
  rw [hp]
  ring

/-- Hessian matrix at a vertical saddle $(0, p)$ with $p^2 = \delta$: diagonal with entries $-2$
and $4\delta$. -/
theorem andoyerHessianMatrix_saddle {δ p : ℝ} (hp : p ^ 2 = δ) :
    andoyerHessianMatrix δ (0, p) = Matrix.diagonal ![-2, 4 * δ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [andoyerHessianMatrix_apply, hp] <;> ring

/-- Determinant of the Hessian at a vertical saddle $(0, p)$ with $p^2 = \delta$. -/
theorem det_andoyerHessianMatrix_saddle {δ p : ℝ} (hp : p ^ 2 = δ) :
    (andoyerHessianMatrix δ (0, p)).det = -8 * δ := by
  rw [det_andoyerHessianMatrix]
  dsimp only
  rw [hp]
  ring

/-- For $\delta > 0$, every vertical saddle $(0, p)$ with $p^2 = \delta$ is a nondegenerate
critical point. -/
theorem isNondegenerateCriticalPoint_andoyerCartesian_saddle {δ p : ℝ} (hδ : 0 < δ)
    (hp : p ^ 2 = δ) :
    TauCeti.IsNondegenerateCriticalPoint (andoyerCartesian δ) (0, p) := by
  rw [TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft]
  have hcd : ContDiffAt ℝ 2 (andoyerCartesian δ) (0, p) :=
    ((contDiff_andoyerCartesian δ).of_le (by simp)).contDiffAt
  have hfd : fderiv ℝ (andoyerCartesian δ) (0, p) = 0 := by
    rw [andoyerCartesian_fderiv_eq_zero_iff]
    dsimp only
    rw [hp]
    simp
  refine ⟨hcd, hfd, fun v hv ↦ ?_⟩
  have hv1 := hv (1, 0)
  have hv2 := hv (0, 1)
  change fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (0, p) v (1, 0) = 0 at hv1
  change fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (0, p) v (0, 1) = 0 at hv2
  rw [fderiv_fderiv_andoyerCartesian_saddle hp] at hv1 hv2
  have hx : v.1 = 0 := by linarith
  have h2' : 4 * δ ≠ 0 := by linarith
  have hy : v.2 = 0 := (mul_eq_zero.mp (by linarith : (4 * δ) * v.2 = 0)).resolve_left h2'
  exact Prod.ext hx hy

/-- For $\delta > 0$, the Hessian at $(0, p)$ ($p^2 = \delta$) is indefinite (hyperbolic saddle). -/
theorem fderiv_fderiv_andoyerCartesian_saddle_indefinite {δ p : ℝ} (hδ : 0 < δ) (hp : p ^ 2 = δ) :
    fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (0, p) (1, 0) (1, 0) < 0 ∧
      0 < fderiv ℝ (fderiv ℝ (andoyerCartesian δ)) (0, p) (0, 1) (0, 1) ∧
      (andoyerHessianMatrix δ (0, p)).det < 0 := by
  rw [fderiv_fderiv_andoyerCartesian_saddle hp, fderiv_fderiv_andoyerCartesian_saddle hp,
    det_andoyerHessianMatrix_saddle hp]
  exact ⟨by norm_num, by linarith, by linarith⟩

end CalculusAndHessian

/-! ### Three-Regime Classification, Global Extrema, and Separatrix Topology -/

section ThreeRegimes

/-- The three non-bifurcation qualitative regimes of the $k = 2$ Andoyer Hamiltonian:
- `subcritical`: $\delta < -1$ (single global elliptic minimum at the origin);
- `homoclinic`: $-1 < \delta < 0$ (hyperbolic saddle at the origin with figure-8 separatrix and two
  global minima);
- `innerCirculation`: $\delta > 0$ (elliptic local maximum at the origin, two hyperbolic saddles,
  two global minima, and a two-circle vesica-piscis separatrix). -/
inductive AndoyerRegime : Type
  | subcritical
  | homoclinic
  | innerCirculation
  deriving DecidableEq, Repr

/-- Parameter interval in $\mathbb{R}$ associated to each `Dynamics.AndoyerRegime`. -/
def AndoyerRegime.paramSet : AndoyerRegime → Set ℝ
  | .subcritical => Set.Iio (-1)
  | .homoclinic => Set.Ioo (-1) 0
  | .innerCirculation => Set.Ioi 0

/-- Definitional equation for `Dynamics.AndoyerRegime.paramSet`. -/
lemma AndoyerRegime.paramSet_def (r : AndoyerRegime) :
    r.paramSet = match r with
      | .subcritical => Set.Iio (-1)
      | .homoclinic => Set.Ioo (-1) 0
      | .innerCirculation => Set.Ioi 0 := by
  cases r <;> rfl

/-- Membership characterization for `AndoyerRegime.subcritical`. -/
@[simp, grind =]
lemma mem_paramSet_subcritical (δ : ℝ) :
    δ ∈ AndoyerRegime.subcritical.paramSet ↔ δ < -1 :=
  Iff.rfl

/-- Membership characterization for `AndoyerRegime.homoclinic`. -/
@[simp, grind =]
lemma mem_paramSet_homoclinic (δ : ℝ) :
    δ ∈ AndoyerRegime.homoclinic.paramSet ↔ -1 < δ ∧ δ < 0 :=
  Iff.rfl

/-- Membership characterization for `AndoyerRegime.innerCirculation`. -/
@[simp, grind =]
lemma mem_paramSet_innerCirculation (δ : ℝ) :
    δ ∈ AndoyerRegime.innerCirculation.paramSet ↔ 0 < δ :=
  Iff.rfl

/-- The parameter intervals of the three regimes are pairwise disjoint. -/
theorem AndoyerRegime.paramSet_pairwiseDisjoint :
    Pairwise (fun r₁ r₂ : AndoyerRegime ↦ Disjoint r₁.paramSet r₂.paramSet) := by
  intro r₁ r₂ hne
  rw [Set.disjoint_iff]
  intro δ ⟨h₁, h₂⟩
  cases r₁ <;> cases r₂ <;> simp_all <;> linarith

/-- The three non-bifurcation regimes partition $\mathbb{R} \setminus \{-1, 0\}$. -/
theorem iUnion_andoyerRegime_paramSet :
    (⋃ r : AndoyerRegime, r.paramSet) = ({-1, 0} : Set ℝ)ᶜ := by
  ext δ
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, hr⟩
    cases r <;>
      simp only [mem_paramSet_subcritical, mem_paramSet_homoclinic,
        mem_paramSet_innerCirculation] at hr <;>
      rintro (rfl | rfl) <;> linarith
  · intro h
    push Not at h
    rcases lt_trichotomy δ (-1) with hlt1 | heq1 | hgt1
    · exact ⟨.subcritical, hlt1⟩
    · exact (h.1 heq1).elim
    · rcases lt_trichotomy δ 0 with hlt0 | heq0 | hgt0
      · exact ⟨.homoclinic, hgt1, hlt0⟩
      · exact (h.2 heq0).elim
      · exact ⟨.innerCirculation, hgt0⟩

/-- Every $\delta \in \mathbb{R} \setminus \{-1, 0\}$ belongs to a unique
`Dynamics.AndoyerRegime`. -/
theorem andoyerRegime_trichotomy {δ : ℝ} (h1 : δ ≠ -1) (h0 : δ ≠ 0) :
    ∃! r : AndoyerRegime, δ ∈ r.paramSet := by
  have hmem : δ ∈ ⋃ r : AndoyerRegime, r.paramSet := by
    rw [iUnion_andoyerRegime_paramSet]
    exact fun h ↦ by rcases h with rfl | rfl <;> contradiction
  rcases Set.mem_iUnion.mp hmem with ⟨r, hr⟩
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  by_contra hne
  exact (AndoyerRegime.paramSet_pairwiseDisjoint (Ne.symm hne)).le_bot ⟨hr, hr'⟩

/-- Exact completion-of-squares identity around the equatorial minima:
$H_\delta(u, p_u) = -\frac{(1+\delta)^2}{2} + \frac{1}{2}(u^2 + p_u^2 - (1 + \delta))^2 + p_u^2$. -/
theorem andoyerCartesian_eq_min_form (δ : ℝ) (z : ℝ × ℝ) :
    andoyerCartesian δ z =
      -(1 + δ) ^ 2 / 2 + (1 / 2 : ℝ) * (z.1 ^ 2 + z.2 ^ 2 - (1 + δ)) ^ 2 + z.2 ^ 2 := by
  rw [andoyerCartesian_apply]
  ring

/-- Global energy lower bound $H_\delta(z) \ge -\frac{(1+\delta)^2}{2}$ for all $\delta, z$. -/
theorem andoyerCartesian_ge_globalMin (δ : ℝ) (z : ℝ × ℝ) :
    -(1 + δ) ^ 2 / 2 ≤ andoyerCartesian δ z := by
  rw [andoyerCartesian_eq_min_form]
  nlinarith [sq_nonneg (z.1 ^ 2 + z.2 ^ 2 - (1 + δ)), sq_nonneg z.2]

/-- For $-1 < \delta$, equality $H_\delta(z) = -\frac{(1+\delta)^2}{2}$ holds if and only if
$z = (\pm\sqrt{1 + \delta}, 0)$. -/
theorem andoyerCartesian_eq_globalMin_iff {δ : ℝ} (hδ : -1 < δ) (z : ℝ × ℝ) :
    andoyerCartesian δ z = -(1 + δ) ^ 2 / 2 ↔
      (z = (Real.sqrt (1 + δ), 0) ∨ z = (-Real.sqrt (1 + δ), 0)) := by
  have hnonneg : 0 ≤ 1 + δ := by linarith
  rw [andoyerCartesian_eq_min_form]
  constructor
  · intro hz
    have h1 : 0 ≤ (1 / 2 : ℝ) * (z.1 ^ 2 + z.2 ^ 2 - (1 + δ)) ^ 2 := by positivity
    have h2 : 0 ≤ z.2 ^ 2 := sq_nonneg z.2
    have hz2' : z.2 = 0 := sq_eq_zero_iff.mp (by linarith : z.2 ^ 2 = 0)
    have hu2 : z.1 ^ 2 = 1 + δ := by
      have : z.1 ^ 2 + z.2 ^ 2 - (1 + δ) = 0 :=
        sq_eq_zero_iff.mp (by linarith : (z.1 ^ 2 + z.2 ^ 2 - (1 + δ)) ^ 2 = 0)
      rw [hz2'] at this
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (by rw [hu2, Real.sq_sqrt hnonneg] : z.1 ^ 2 = Real.sqrt (1 + δ) ^ 2) with hp | hn
    · left; exact Prod.ext hp hz2'
    · right; exact Prod.ext hn hz2'
  · rintro (rfl | rfl) <;> simp [Real.sq_sqrt hnonneg]

/-- For $-1 < \delta$, the two equatorial equilibria $(\pm\sqrt{1+\delta}, 0)$ are strict global
minima of `Dynamics.andoyerCartesian δ`. -/
theorem andoyerCartesian_strictGlobalMin_equatorial {δ : ℝ} (hδ : -1 < δ) {z : ℝ × ℝ}
    (hz : z ≠ (Real.sqrt (1 + δ), 0) ∧ z ≠ (-Real.sqrt (1 + δ), 0)) :
    -(1 + δ) ^ 2 / 2 < andoyerCartesian δ z := by
  refine lt_of_le_of_ne (andoyerCartesian_ge_globalMin δ z) ?_
  intro heq
  rcases (andoyerCartesian_eq_globalMin_iff hδ z).mp heq.symm with h | h
  · exact hz.1 h
  · exact hz.2 h

/-- On any open disk $0 < u^2 + p_u^2 < 2\delta$ (for $\delta > 0$), $H_\delta(z) < H_\delta(0, 0)$,
exhibiting $(0, 0)$ as a strict local maximum. -/
theorem andoyerCartesian_strictLocalMax_zero {δ : ℝ} {z : ℝ × ℝ}
    (hz0 : z ≠ (0, 0)) (hzr : z.1 ^ 2 + z.2 ^ 2 < 2 * δ) :
    andoyerCartesian δ z < andoyerCartesian δ (0, 0) := by
  rw [andoyerCartesian_zero, andoyerCartesian_apply]
  have hrpos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
    by_contra h
    push Not at h
    have h1 : z.1 ^ 2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    have h2 : z.2 ^ 2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    exact hz0 (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
  have hquad : -(1 + δ) * z.1 ^ 2 - δ * z.2 ^ 2 ≤ -δ * (z.1 ^ 2 + z.2 ^ 2) := by
    nlinarith [sq_nonneg z.1]
  have hrem : -δ * (z.1 ^ 2 + z.2 ^ 2) + (1 / 2 : ℝ) * (z.1 ^ 2 + z.2 ^ 2) ^ 2 < 0 := by
    nlinarith
  linarith

/-- For $\delta > 0$, the critical energy levels satisfy
$-\frac{(1+\delta)^2}{2} < -\frac{\delta^2}{2} < 0$. -/
theorem andoyerCartesian_energy_order {δ : ℝ} (hδ : 0 < δ) :
    -(1 + δ) ^ 2 / 2 < -δ ^ 2 / 2 ∧ -δ ^ 2 / 2 < (0 : ℝ) := by
  constructor <;> nlinarith

/-- Exact two-circle algebraic factorization of the separatrix level $H_\delta = -\delta^2/2$:
$H_\delta(u, p_u) + \frac{\delta^2}{2} = \frac{1}{2}\bigl((u - \frac{1}{\sqrt{2}})^2 + p_u^2 -
(\delta + \frac{1}{2})\bigr)\bigl((u + \frac{1}{\sqrt{2}})^2 + p_u^2 -
(\delta + \frac{1}{2})\bigr)$. -/
theorem andoyerCartesian_eq_separatrix_factor (δ : ℝ) (z : ℝ × ℝ) :
    andoyerCartesian δ z + δ ^ 2 / 2 =
      (1 / 2 : ℝ) * ((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 - (δ + 1 / 2)) *
        ((z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 - (δ + 1 / 2)) := by
  have hinv : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [andoyerCartesian_apply]
  have hprod :
      ((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 - (δ + 1 / 2)) *
        ((z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 - (δ + 1 / 2)) =
      (z.1 ^ 2 + z.2 ^ 2 - δ + (1 / Real.sqrt 2) ^ 2 - 1 / 2) ^ 2 -
        4 * z.1 ^ 2 * (1 / Real.sqrt 2) ^ 2 := by
    ring
  rw [mul_assoc (1 / 2 : ℝ), hprod, hinv]
  ring

/-- **Two-circle vesica-piscis separatrix factorization.** The level set
$H_\delta(z) = -\delta^2/2$ is the union of the two circles of radius $\sqrt{\delta + 1/2}$
centered at $(\pm 1/\sqrt{2}, 0)$. -/
theorem andoyerCartesian_eq_separatrix_iff (δ : ℝ) (z : ℝ × ℝ) :
    andoyerCartesian δ z = -δ ^ 2 / 2 ↔
      ((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = δ + 1 / 2 ∨
        (z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = δ + 1 / 2) := by
  have hfac := andoyerCartesian_eq_separatrix_factor δ z
  constructor
  · intro hz
    have hprod : ((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 - (δ + 1 / 2)) *
        ((z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 - (δ + 1 / 2)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hprod with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (h1 | h2)
    · have : andoyerCartesian δ z + δ ^ 2 / 2 = 0 := by rw [hfac, h1]; ring
      linarith
    · have : andoyerCartesian δ z + δ ^ 2 / 2 = 0 := by rw [hfac, h2]; ring
      linarith

/-- For $\delta \ge 0$, the two separatrix circles intersect precisely at the two points
$(0, \pm\sqrt{\delta})$ (collapsing to $(0, 0)$ at the bifurcation $\delta = 0$). -/
theorem andoyerSeparatrix_two_circles_inter_iff {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ × ℝ) :
    ((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = δ + 1 / 2 ∧
      (z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = δ + 1 / 2) ↔
      (z = (0, Real.sqrt δ) ∨ z = (0, -Real.sqrt δ)) := by
  have hne2 : Real.sqrt 2 ≠ 0 := by positivity
  have hinv : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    have hdiff : (z.1 - 1 / Real.sqrt 2) ^ 2 - (z.1 + 1 / Real.sqrt 2) ^ 2 = 0 := by linarith
    have hz1 : z.1 = 0 := by
      have hmul : (-4 / Real.sqrt 2) * z.1 = 0 := by linear_combination hdiff
      exact (mul_eq_zero.mp hmul).resolve_left (div_ne_zero (by norm_num) hne2)
    rw [hz1, zero_sub, neg_sq, hinv] at h1
    have hp2 : z.2 ^ 2 = δ := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (by rw [hp2, Real.sq_sqrt hδ] : z.2 ^ 2 = Real.sqrt δ ^ 2) with hpos | hneg
    · left; exact Prod.ext hz1 hpos
    · right; exact Prod.ext hz1 hneg
  · rintro (rfl | rfl)
    · dsimp only
      rw [zero_sub, neg_sq, zero_add, hinv, Real.sq_sqrt hδ]
      exact ⟨by ring, by ring⟩
    · dsimp only
      rw [zero_sub, neg_sq, zero_add, neg_sq, hinv, Real.sq_sqrt hδ]
      exact ⟨by ring, by ring⟩

/-- Sub-separatrix libration crescents $\{H_\delta < -\delta^2/2\}$ equal the symmetric difference
of the two open disks centered at $(\pm 1/\sqrt{2}, 0)$ of radius $\sqrt{\delta + 1/2}$. -/
theorem andoyerCartesian_lt_separatrix_iff (δ : ℝ) (z : ℝ × ℝ) :
    andoyerCartesian δ z < -δ ^ 2 / 2 ↔
      (((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 < δ + 1 / 2 ∧
          δ + 1 / 2 < (z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2) ∨
        ((z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 < δ + 1 / 2 ∧
          δ + 1 / 2 < (z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2)) := by
  have hfac := andoyerCartesian_eq_separatrix_factor δ z
  have hiff : andoyerCartesian δ z < -δ ^ 2 / 2 ↔
      ((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 - (δ + 1 / 2)) *
        ((z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 - (δ + 1 / 2)) < 0 := by
    constructor <;> intro h <;> linarith
  rw [hiff, mul_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩

/-- Super-separatrix circulation region $\{H_\delta > -\delta^2/2\}$ decomposes into the open
vesica-piscis intersection of the two disks and the open complement of their union. -/
theorem andoyerCartesian_gt_separatrix_iff (δ : ℝ) (z : ℝ × ℝ) :
    -δ ^ 2 / 2 < andoyerCartesian δ z ↔
      (((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 < δ + 1 / 2 ∧
          (z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 < δ + 1 / 2) ∨
        (δ + 1 / 2 < (z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 ∧
          δ + 1 / 2 < (z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2)) := by
  have hfac := andoyerCartesian_eq_separatrix_factor δ z
  have hiff : -δ ^ 2 / 2 < andoyerCartesian δ z ↔
      0 < ((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 - (δ + 1 / 2)) *
        ((z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 - (δ + 1 / 2)) := by
    constructor <;> intro h <;> linarith
  rw [hiff, mul_pos_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩

/-- Horizontal-axis ($p_u = 0$) crossings of the vesica-piscis separatrix for $\delta \ge 0$. -/
theorem andoyerSeparatrix_snd_eq_zero_iff {δ : ℝ} (hδ : 0 ≤ δ) (u : ℝ) :
    andoyerCartesian δ (u, 0) = -δ ^ 2 / 2 ↔
      (u = 1 / Real.sqrt 2 + Real.sqrt (δ + 1 / 2) ∨
        u = 1 / Real.sqrt 2 - Real.sqrt (δ + 1 / 2) ∨
        u = -1 / Real.sqrt 2 + Real.sqrt (δ + 1 / 2) ∨
        u = -1 / Real.sqrt 2 - Real.sqrt (δ + 1 / 2)) := by
  have hr : 0 ≤ δ + 1 / 2 := by linarith
  rw [andoyerCartesian_eq_separatrix_iff]
  dsimp only
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have h1 : (u - 1 / Real.sqrt 2) ^ 2 = δ + 1 / 2 ↔
      u = 1 / Real.sqrt 2 + Real.sqrt (δ + 1 / 2) ∨
        u = 1 / Real.sqrt 2 - Real.sqrt (δ + 1 / 2) := by
    have hsq : (u - 1 / Real.sqrt 2) ^ 2 = δ + 1 / 2 ↔
        (u - 1 / Real.sqrt 2) ^ 2 = Real.sqrt (δ + 1 / 2) ^ 2 := by
      rw [Real.sq_sqrt hr]
    rw [hsq, sq_eq_sq_iff_eq_or_eq_neg]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have h2 : (u + 1 / Real.sqrt 2) ^ 2 = δ + 1 / 2 ↔
      u = -1 / Real.sqrt 2 + Real.sqrt (δ + 1 / 2) ∨
        u = -1 / Real.sqrt 2 - Real.sqrt (δ + 1 / 2) := by
    have hsq : (u + 1 / Real.sqrt 2) ^ 2 = δ + 1 / 2 ↔
        (u + 1 / Real.sqrt 2) ^ 2 = Real.sqrt (δ + 1 / 2) ^ 2 := by
      rw [Real.sq_sqrt hr]
    rw [hsq, sq_eq_sq_iff_eq_or_eq_neg]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;>
      · simp only [neg_div] at *; linarith
  rw [h1, h2]
  tauto

/-- Algebraic equation of the zero-energy figure-8 separatrix
$(u^2 + p_u^2)^2 = 2(1+\delta)u^2 + 2\delta p_u^2$. -/
theorem andoyerCartesian_eq_zero_iff (δ : ℝ) (z : ℝ × ℝ) :
    andoyerCartesian δ z = 0 ↔
      (z.1 ^ 2 + z.2 ^ 2) ^ 2 = 2 * (1 + δ) * z.1 ^ 2 + 2 * δ * z.2 ^ 2 := by
  rw [andoyerCartesian_apply]
  constructor <;> intro h <;> linarith

/-- For $-1 \le \delta$, every point in the sublevel set $\{H_\delta \le 0\}$ satisfies the disk
bound $u^2 + p_u^2 \le 2(1 + \delta)$ and the sector wedge bound
$(-\delta) p_u^2 \le (1 + \delta) u^2$. -/
theorem andoyerCartesian_homoclinic_bounds {δ : ℝ} (hδ₁ : -1 ≤ δ) {z : ℝ × ℝ}
    (hz : andoyerCartesian δ z ≤ 0) :
    z.1 ^ 2 + z.2 ^ 2 ≤ 2 * (1 + δ) ∧ (-δ) * z.2 ^ 2 ≤ (1 + δ) * z.1 ^ 2 := by
  rw [andoyerCartesian_apply] at hz
  have hwedge : (-δ) * z.2 ^ 2 ≤ (1 + δ) * z.1 ^ 2 := by
    nlinarith [sq_nonneg (z.1 ^ 2 + z.2 ^ 2)]
  refine ⟨?_, hwedge⟩
  by_cases hz0 : z.1 ^ 2 + z.2 ^ 2 = 0
  · linarith
  · have hrpos : 0 < z.1 ^ 2 + z.2 ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg z.1) (sq_nonneg z.2)) (Ne.symm hz0)
    have hquad : (z.1 ^ 2 + z.2 ^ 2) ^ 2 ≤ 2 * (1 + δ) * (z.1 ^ 2 + z.2 ^ 2) := by
      nlinarith [sq_nonneg z.2]
    nlinarith

/-- For $-1 < \delta < 0$, the homoclinic figure-8 separatrix meets the vertical axis $u = 0$
exclusively at the origin $(0, 0)$. -/
theorem andoyerCartesian_homoclinic_fst_eq_zero {δ : ℝ} (hδ₁ : -1 < δ) (hδ₀ : δ < 0)
    {z : ℝ × ℝ} (hz : andoyerCartesian δ z = 0) (hz1 : z.1 = 0) :
    z = (0, 0) := by
  have hwedge := (andoyerCartesian_homoclinic_bounds hδ₁.le hz.le).2
  rw [hz1] at hwedge
  have hp2 : z.2 ^ 2 ≤ 0 := by nlinarith
  exact Prod.ext hz1 (sq_eq_zero_iff.mp (le_antisymm hp2 (sq_nonneg z.2)))

/-- For $-1 \le \delta$, the zero-level set meets the horizontal axis $p_u = 0$ precisely at
$u \in \{0, \pm\sqrt{2(1 + \delta)}\}$. -/
theorem andoyerCartesian_homoclinic_snd_eq_zero_iff {δ : ℝ} (hδ : -1 ≤ δ) (u : ℝ) :
    andoyerCartesian δ (u, 0) = 0 ↔
      (u = 0 ∨ u = Real.sqrt (2 * (1 + δ)) ∨ u = -Real.sqrt (2 * (1 + δ))) := by
  have hnonneg : 0 ≤ 2 * (1 + δ) := by linarith
  rw [andoyerCartesian_apply]
  dsimp only
  have heq : -(1 + δ) * u ^ 2 - δ * 0 ^ 2 + (1 / 2 : ℝ) * (u ^ 2 + 0 ^ 2) ^ 2 =
      (1 / 2 : ℝ) * u ^ 2 * (u ^ 2 - 2 * (1 + δ)) := by ring
  rw [heq]
  constructor
  · intro h
    rcases mul_eq_zero.mp (by linarith : u ^ 2 * (u ^ 2 - 2 * (1 + δ)) = 0) with hu2 | hu2
    · left; exact sq_eq_zero_iff.mp hu2
    · right
      exact sq_eq_sq_iff_eq_or_eq_neg.mp
        (by rw [Real.sq_sqrt hnonneg]; linarith : u ^ 2 = Real.sqrt (2 * (1 + δ)) ^ 2)
  · rintro (rfl | rfl | rfl)
    · simp
    · rw [Real.sq_sqrt hnonneg]; ring
    · rw [neg_sq, Real.sq_sqrt hnonneg]; ring

/-- For $\delta \le -1$, $(0, 0)$ is the unique critical point of `Dynamics.andoyerCartesian δ`. -/
theorem andoyerCartesian_critical_eq_zero_of_le_neg_one {δ : ℝ} (hδ : δ ≤ -1) {z : ℝ × ℝ}
    (hz : fderiv ℝ (andoyerCartesian δ) z = 0) :
    z = (0, 0) := by
  rw [andoyerCartesian_fderiv_eq_zero_iff] at hz
  rcases hz with ⟨h1, h2⟩
  have hz1 : z.1 = 0 := by
    rcases mul_eq_zero.mp h1 with hr | h
    · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
    · exact h
  have hz2 : z.2 = 0 := by
    rcases mul_eq_zero.mp h2 with hr | h
    · nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    · exact h
  exact Prod.ext hz1 hz2

/-- In Regime (i) ($\delta < -1$), $(0, 0)$ is the unique critical point of
`Dynamics.andoyerCartesian δ`. -/
theorem andoyerCartesian_critical_eq_zero_of_lt_neg_one {δ : ℝ} (hδ : δ < -1) {z : ℝ × ℝ}
    (hz : (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (andoyerCartesian δ) z = 0) :
    z = (0, 0) := by
  rw [TauCeti.SymplecticForm.hamiltonianVectorField_eq_zero_iff] at hz
  exact andoyerCartesian_critical_eq_zero_of_le_neg_one hδ.le hz

/-- For $\delta \le -1$, $(0, 0)$ is the strict global minimum of `Dynamics.andoyerCartesian δ`. -/
theorem andoyerCartesian_strictGlobalMin_zero_of_le_neg_one {δ : ℝ} (hδ : δ ≤ -1) {z : ℝ × ℝ}
    (hz : z ≠ (0, 0)) :
    andoyerCartesian δ (0, 0) < andoyerCartesian δ z := by
  rw [andoyerCartesian_zero, andoyerCartesian_apply]
  have h1 : 0 ≤ -(1 + δ) * z.1 ^ 2 := by nlinarith [sq_nonneg z.1]
  have hne : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (Prod.ext h.1 h.2)
  rcases hne with hz1 | hz2
  · have hrpos : 0 < z.1 ^ 2 + z.2 ^ 2 := by positivity
    nlinarith [sq_pos_iff.mpr hrpos.ne', sq_nonneg z.2]
  · nlinarith [mul_self_pos.mpr hz2, sq_nonneg (z.1 ^ 2 + z.2 ^ 2)]

/-- In Regime (i) ($\delta < -1$), $(0, 0)$ is the strict global minimum with value $0$. -/
theorem andoyerCartesian_strictGlobalMin_zero {δ : ℝ} (hδ : δ < -1) {z : ℝ × ℝ}
    (hz : z ≠ (0, 0)) :
    0 < andoyerCartesian δ z := by
  simpa [andoyerCartesian_zero] using andoyerCartesian_strictGlobalMin_zero_of_le_neg_one hδ.le hz

/-- Exact enumeration of critical points for $-1 < \delta \le 0$: precisely the 3 points
$(0, 0)$ and $(\pm\sqrt{1 + \delta}, 0)$. -/
theorem andoyerCartesian_critical_iff_of_Ioc {δ : ℝ} (hδ₁ : -1 < δ) (hδ₀ : δ ≤ 0) (z : ℝ × ℝ) :
    fderiv ℝ (andoyerCartesian δ) z = 0 ↔
      (z = (0, 0) ∨ z = (Real.sqrt (1 + δ), 0) ∨ z = (-Real.sqrt (1 + δ), 0)) := by
  have hnonneg : 0 ≤ 1 + δ := by linarith
  rw [andoyerCartesian_fderiv_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hz2 : z.2 = 0 := by
      rcases mul_eq_zero.mp h2 with hr | h
      · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
      · exact h
    rw [hz2] at h1
    rcases mul_eq_zero.mp h1 with hu2 | hu
    · right
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (by rw [Real.sq_sqrt hnonneg]; linarith : z.1 ^ 2 = Real.sqrt (1 + δ) ^ 2) with hp | hn
      · left; exact Prod.ext hp hz2
      · right; exact Prod.ext hn hz2
    · left; exact Prod.ext hu hz2
  · rintro (rfl | rfl | rfl) <;> simp [Real.sq_sqrt hnonneg]

/-- Exact enumeration of critical points for $\delta > 0$: precisely the 5 points
$(0, 0)$, $(\pm\sqrt{1 + \delta}, 0)$, and $(0, \pm\sqrt{\delta})$. -/
theorem andoyerCartesian_critical_iff_of_pos {δ : ℝ} (hδ : 0 < δ) (z : ℝ × ℝ) :
    fderiv ℝ (andoyerCartesian δ) z = 0 ↔
      (z = (0, 0) ∨ z = (Real.sqrt (1 + δ), 0) ∨ z = (-Real.sqrt (1 + δ), 0) ∨
        z = (0, Real.sqrt δ) ∨ z = (0, -Real.sqrt δ)) := by
  have hnonneg1 : 0 ≤ 1 + δ := by linarith
  have hnonneg0 : 0 ≤ δ := hδ.le
  rw [andoyerCartesian_fderiv_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases mul_eq_zero.mp h1 with hu_circ | hz1
    · have hz2 : z.2 = 0 := by
        rcases mul_eq_zero.mp h2 with hp_circ | hp
        · linarith
        · exact hp
      rw [hz2] at hu_circ
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (by rw [Real.sq_sqrt hnonneg1]; linarith : z.1 ^ 2 = Real.sqrt (1 + δ) ^ 2) with hp | hn
      · right; left; exact Prod.ext hp hz2
      · right; right; left; exact Prod.ext hn hz2
    · rw [hz1] at h2
      rcases mul_eq_zero.mp h2 with hp_circ | hz2
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp
            (by rw [Real.sq_sqrt hnonneg0]; linarith : z.2 ^ 2 = Real.sqrt δ ^ 2) with hp | hn
        · right; right; right; left; exact Prod.ext hz1 hp
        · right; right; right; right; exact Prod.ext hz1 hn
      · left; exact Prod.ext hz1 hz2
  · rintro (rfl | rfl | rfl | rfl | rfl) <;>
      simp [Real.sq_sqrt hnonneg1, Real.sq_sqrt hnonneg0]

/-- Pitchfork bifurcation boundary $\delta = -1$: $(0, 0)$ is the unique critical point and is
degenerate with Hessian matrix $\mathrm{diag}(0, 2)$. -/
theorem andoyerCartesian_critical_neg_one_degenerate :
    (∀ z : ℝ × ℝ, fderiv ℝ (andoyerCartesian (-1)) z = 0 ↔ z = (0, 0)) ∧
      ¬ TauCeti.IsNondegenerateCriticalPoint (andoyerCartesian (-1)) (0, 0) ∧
      andoyerHessianMatrix (-1) (0, 0) = Matrix.diagonal ![0, 2] := by
  refine ⟨fun z ↦ ⟨andoyerCartesian_critical_eq_zero_of_le_neg_one le_rfl, fun h ↦ by
    rw [h, andoyerCartesian_fderiv_eq_zero_iff]; simp⟩, ?_, ?_⟩
  · rw [isNondegenerateCriticalPoint_andoyerCartesian_zero_iff]
    simp
  · rw [andoyerHessianMatrix_zero]
    simp

/-- Saddle-node / figure-8 bifurcation boundary $\delta = 0$: $(0, 0)$ is degenerate with Hessian
$\mathrm{diag}(-2, 0)$ and the zero level set factors into two circles tangent at $(0, 0)$. -/
theorem andoyerCartesian_critical_zero_degenerate :
    ¬ TauCeti.IsNondegenerateCriticalPoint (andoyerCartesian 0) (0, 0) ∧
      andoyerHessianMatrix 0 (0, 0) = Matrix.diagonal ![-2, 0] ∧
      ∀ z : ℝ × ℝ, (andoyerCartesian 0 z = 0 ↔
        ((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = 1 / 2 ∨
          (z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = 1 / 2)) := by
  refine ⟨?_, ?_, fun z ↦ ?_⟩
  · rw [isNondegenerateCriticalPoint_andoyerCartesian_zero_iff]
    simp
  · rw [andoyerHessianMatrix_zero]
    simp
  · simpa using andoyerCartesian_eq_separatrix_iff 0 z

/-- Unified three-regime classification theorem for `Dynamics.andoyerCartesian δ` across
`Dynamics.AndoyerRegime` ($\delta \in \mathbb{R} \setminus \{-1, 0\}$). -/
theorem andoyerRegime_classification {r : AndoyerRegime} {δ : ℝ} (hδ : δ ∈ r.paramSet) :
    match r with
    | .subcritical =>
        (∀ z : ℝ × ℝ, fderiv ℝ (andoyerCartesian δ) z = 0 ↔ z = (0, 0)) ∧
          (∀ z : ℝ × ℝ, z ≠ (0, 0) → 0 < andoyerCartesian δ z) ∧
          TauCeti.IsNondegenerateCriticalPoint (andoyerCartesian δ) (0, 0)
    | .homoclinic =>
        (∀ z : ℝ × ℝ, fderiv ℝ (andoyerCartesian δ) z = 0 ↔
          (z = (0, 0) ∨ z = (Real.sqrt (1 + δ), 0) ∨ z = (-Real.sqrt (1 + δ), 0))) ∧
          (andoyerHessianMatrix δ (0, 0)).det < 0 ∧
          (∀ z : ℝ × ℝ, z ≠ (Real.sqrt (1 + δ), 0) ∧ z ≠ (-Real.sqrt (1 + δ), 0) →
            -(1 + δ) ^ 2 / 2 < andoyerCartesian δ z) ∧
          (∀ z : ℝ × ℝ, andoyerCartesian δ z = 0 →
            z.1 ^ 2 + z.2 ^ 2 ≤ 2 * (1 + δ) ∧ (z.1 = 0 → z = (0, 0)))
    | .innerCirculation =>
        (∀ z : ℝ × ℝ, fderiv ℝ (andoyerCartesian δ) z = 0 ↔
          (z = (0, 0) ∨ z = (Real.sqrt (1 + δ), 0) ∨ z = (-Real.sqrt (1 + δ), 0) ∨
            z = (0, Real.sqrt δ) ∨ z = (0, -Real.sqrt δ))) ∧
          (∀ z : ℝ × ℝ, andoyerCartesian δ z = -δ ^ 2 / 2 ↔
            ((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = δ + 1 / 2 ∨
              (z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = δ + 1 / 2)) ∧
          (∀ z : ℝ × ℝ, z ≠ (0, 0) → z.1 ^ 2 + z.2 ^ 2 < 2 * δ →
            andoyerCartesian δ z < 0) ∧
          (∀ z : ℝ × ℝ, z ≠ (Real.sqrt (1 + δ), 0) ∧ z ≠ (-Real.sqrt (1 + δ), 0) →
            -(1 + δ) ^ 2 / 2 < andoyerCartesian δ z) := by
  cases r with
  | subcritical =>
    rw [mem_paramSet_subcritical] at hδ
    refine ⟨fun z ↦ ⟨andoyerCartesian_critical_eq_zero_of_le_neg_one hδ.le, fun h ↦ by
      rw [h, andoyerCartesian_fderiv_eq_zero_iff]; simp⟩,
      fun _ hz ↦ andoyerCartesian_strictGlobalMin_zero hδ hz, ?_⟩
    rw [isNondegenerateCriticalPoint_andoyerCartesian_zero_iff]
    exact ⟨by linarith, by linarith⟩
  | homoclinic =>
    rw [mem_paramSet_homoclinic] at hδ
    refine ⟨andoyerCartesian_critical_iff_of_Ioc hδ.1 hδ.2.le,
      (fderiv_fderiv_andoyerCartesian_zero_indefinite hδ.1 hδ.2).2.2,
      fun _ hz ↦ andoyerCartesian_strictGlobalMin_equatorial hδ.1 hz,
      fun z hz ↦ ⟨(andoyerCartesian_homoclinic_bounds hδ.1.le hz.le).1,
        andoyerCartesian_homoclinic_fst_eq_zero hδ.1 hδ.2 hz⟩⟩
  | innerCirculation =>
    rw [mem_paramSet_innerCirculation] at hδ
    refine ⟨andoyerCartesian_critical_iff_of_pos hδ,
      andoyerCartesian_eq_separatrix_iff δ,
      fun z hz0 hzr ↦ by
        simpa [andoyerCartesian_zero] using andoyerCartesian_strictLocalMax_zero hz0 hzr,
      fun _ hz ↦ andoyerCartesian_strictGlobalMin_equatorial (by linarith) hz⟩

end ThreeRegimes

end Dynamics
