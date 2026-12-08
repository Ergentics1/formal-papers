/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.Analysis.Complex.FiniteOrder
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LSeries.MellinGrowth

/-!
# The Selberg Class of $L$-Functions

Foundational (under standard Lean axioms) interface for the Selberg class $\mathcal{S}$ of analytic
$L$-functions:

1. **Punctured-limit desingularization** (`desingularizedEval`): evaluates meromorphic or
   pole-cleared expressions via `Filter.limUnder (nhdsWithin s {s}ᶜ)`, bypassing totalized junk
   values at isolated singularities (`0`, `1`, and the poles of $\Gamma$).
2. **Core record and invariants** (`SelbergLFunction`): bundles Dirichlet coefficients $a_F(n)$,
   meromorphic values $F(s)$, pole order $m_F$ at $s = 1$, conductor $Q_F$, Gamma parameters
   $(\lambda_j, \mu_j)_{j=1}^r$, root number $\omega$, and Euler-product logarithm coefficients
   $b_F(n)$, together with the degree $d_F$, archimedean products $\lambda$ and $\lambda^{1/2}$,
   structural conductor $q_F = (2\pi)^{d_F} Q_F^2 \lambda$, zero-counting constant $c_1$, Li
   asymptotic constant $c_F$, Riemann–von Mangoldt main term, generalized von Mangoldt function
   $\Lambda_F(n) = b_F(n)\log n$, Chebyshev function $\psi_F(x)$, Gamma factor $\gamma_F(s)$, and
   desingularized completions $\Phi_F(s)$ and $\xi_F(s)$.
3. **Axioms and predicates**: `IsSelbergClass` formalizes the Selberg axioms (holomorphy on
   $\mathbb{C} \setminus \{1\}$, analytic continuation, entirety and finite order of $\xi_F$,
   pole-order minimality via divergence to $+\infty$, functional equations for $\xi_F$ and
   $\Phi_F$, Ramanujan bound, and Euler product) and yields zero reflection symmetry, agreement
   of zeros of $F$ and $\xi_F$ on $\mathrm{Re}(s) > 0$ ($s \ne 1$), and critical-strip confinement
   $0 \le \mathrm{Re}(\rho) \le 1$. Additional predicates define zero-free regions
   (`HasZeroFreeRegion`), the Smajlović subclass (`IsSmajlovicClass`), the generalized Riemann
   hypothesis (`SelbergRiemannHypothesis`), half-plane zero bounds (`HasZeroHalfPlaneBound`),
   zero-counting asymptotics (`HasZeroCountAsymptotic`), and zero-set parameterizations
   (`IsSelbergZeroSet`).
4. **Canonical witnesses and non-vacuity**: instantiates $1 \in \mathcal{S}$ (`one`) and the
   Riemann zeta function $\zeta \in \mathcal{S}$ (`riemannZeta`), proves global agreement
   `riemannZeta.xiFunction = TauCeti.LFunctions.zetaEntireCompletion`, establishes the exact
   equivalence `selbergRiemannHypothesis_riemannZeta_iff` with `_root_.RiemannHypothesis`, and
   provides negative witnesses (`zeroConductor`, `zeroRootNumber`, `identicallyZero`,
   `puncturedOne`).

## Main declarations

- `SelbergClass.desingularizedEval`, `SelbergClass.SelbergLFunction`
- `SelbergClass.SelbergLFunction.degree`, `archLambdaProd`, `archHalfProd`,
  `structuralConductor`, `zeroCountCoeff`, `liAsymptoticConst`, `zeroCountMainTerm`,
  `genVonMangoldt`, `chebyshevPsi`, `gammaFactor`, `rawPhiFunction`, `rawXiFunction`,
  `phiFunction`, `xiFunction`
- `SelbergClass.SelbergLFunction.IsSelbergClass`, `HasZeroFreeRegion`, `IsSmajlovicClass`,
  `SelbergRiemannHypothesis`, `HasZeroHalfPlaneBound`, `HasZeroCountAsymptotic`,
  `IsSelbergZeroSet`
- `SelbergClass.SelbergLFunction.one`, `isSelbergClass_one`, `isSmajlovicClass_one`,
  `hasZeroFreeRegion_one`, `selbergRiemannHypothesis_one`
- `SelbergClass.SelbergLFunction.riemannZeta`, `riemannZeta_gammaFactor_eq_Gammaℝ`,
  `riemannZeta_phiFunction_eq_completedRiemannZeta`,
  `riemannZeta_xiFunction_eq_zetaEntireCompletion`, `isSelbergClass_riemannZeta`,
  `selbergRiemannHypothesis_riemannZeta_iff`
-/

public section

open Complex Filter Topology
open scoped ComplexConjugate

namespace SelbergClass

/-! ### 1. Punctured-limit desingularization -/

/-- Desingularized evaluation of `g : ℂ → ℂ` at `s` via `Filter.limUnder (nhdsWithin s {s}ᶜ)`. -/
noncomputable def desingularizedEval (g : ℂ → ℂ) (s : ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin s {s}ᶜ) g

theorem desingularizedEval_def (g : ℂ → ℂ) (s : ℂ) :
    desingularizedEval g s = Filter.limUnder (nhdsWithin s {s}ᶜ) g := (rfl)

/-- If `g` tends to `w` along `𝓝[≠] s`, then `desingularizedEval g s = w`. -/
theorem desingularizedEval_eq_of_tendsto {g : ℂ → ℂ} {s w : ℂ}
    (h : Tendsto g (𝓝[≠] s) (𝓝 w)) : desingularizedEval g s = w := h.limUnder_eq

/-- At a point of continuity of `g`, `desingularizedEval g s = g s`. -/
theorem desingularizedEval_eq_of_continuousAt {g : ℂ → ℂ} {s : ℂ} (h : ContinuousAt g s) :
    desingularizedEval g s = g s :=
  desingularizedEval_eq_of_tendsto (h.tendsto.mono_left nhdsWithin_le_nhds)

/-- Functions agreeing on a punctured neighborhood of `s` share the same desingularized value. -/
theorem desingularizedEval_congr {g₁ g₂ : ℂ → ℂ} {s : ℂ} (h : g₁ =ᶠ[𝓝[≠] s] g₂) :
    desingularizedEval g₁ s = desingularizedEval g₂ s := by
  simp only [desingularizedEval_def, Filter.limUnder]
  rw [Filter.map_congr h]

@[simp]
theorem desingularizedEval_const (c s : ℂ) : desingularizedEval (fun _ ↦ c) s = c :=
  desingularizedEval_eq_of_tendsto tendsto_const_nhds

/-- If `g =ᶠ[𝓝[≠] s] h` and `ContinuousAt h s`, then `desingularizedEval g s = h s`. -/
theorem desingularizedEval_eq_of_eventuallyEq_continuousAt {g h : ℂ → ℂ} {s : ℂ}
    (heq : g =ᶠ[𝓝[≠] s] h) (hc : ContinuousAt h s) : desingularizedEval g s = h s :=
  (desingularizedEval_congr heq).trans (desingularizedEval_eq_of_continuousAt hc)

/-! ### 2. The `SelbergLFunction` structure -/

/-- A candidate element of the Selberg class $\mathcal{S}$ carrying its Dirichlet coefficients,
meromorphic values, pole order at $s = 1$, conductor, Gamma-factor parameters, root number, and
Euler-product logarithm coefficients. Axioms are collected in `SelbergLFunction.IsSelbergClass`. -/
@[ext]
structure SelbergLFunction where
  /-- Dirichlet series coefficients $a_F(n)$. -/
  coeff : ℕ → ℂ
  /-- Meromorphic $L$-function values $F(s)$. -/
  funVal : ℂ → ℂ
  /-- Order $m_F$ of the pole of $F$ at $s = 1$. -/
  poleOrder : ℕ
  /-- Archimedean conductor parameter $Q_F > 0$. -/
  conductor : ℝ
  /-- Number $r$ of Gamma factors $\Gamma(\lambda_j s + \mu_j)$. -/
  numGamma : ℕ
  /-- Real scaling parameters $\lambda_j > 0$. -/
  gammaScale : Fin numGamma → ℝ
  /-- Complex shift parameters $\mu_j$ with $\mathrm{Re}(\mu_j) \ge 0$. -/
  gammaShift : Fin numGamma → ℂ
  /-- Root number $\omega$ with $\|\omega\| = 1$. -/
  rootNumber : ℂ
  /-- Euler-product logarithm coefficients $b_F(n)$. -/
  logDerivCoeff : ℕ → ℂ

namespace SelbergLFunction

/-! ### 3. Derived invariants and completed functions -/

/-- The degree $d_F = 2 \sum_{j=1}^r \lambda_j$. -/
def degree (F : SelbergLFunction) : ℝ :=
  2 * ∑ j : Fin F.numGamma, F.gammaScale j

theorem degree_def (F : SelbergLFunction) :
    F.degree = 2 * ∑ j : Fin F.numGamma, F.gammaScale j := (rfl)

/-- Nonnegativity of `degree` when all Gamma scales are nonnegative. -/
theorem degree_nonneg {F : SelbergLFunction} (hscale : ∀ j, 0 ≤ F.gammaScale j) : 0 ≤ F.degree :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦ hscale j)

/-- Positivity of `degree` when there is at least one positive Gamma scale. -/
theorem degree_pos {F : SelbergLFunction} (hr : 0 < F.numGamma) (hscale : ∀ j, 0 < F.gammaScale j) :
    0 < F.degree :=
  mul_pos zero_lt_two
    (Finset.sum_pos (fun j _ ↦ hscale j) ⟨⟨0, hr⟩, Finset.mem_univ _⟩)

/-- The archimedean scale product $\lambda = \prod_{j=1}^r \lambda_j^{2\lambda_j}$. -/
noncomputable def archLambdaProd (F : SelbergLFunction) : ℝ :=
  ∏ j : Fin F.numGamma, (F.gammaScale j) ^ (2 * F.gammaScale j)

theorem archLambdaProd_def (F : SelbergLFunction) :
    F.archLambdaProd = ∏ j : Fin F.numGamma, (F.gammaScale j) ^ (2 * F.gammaScale j) := (rfl)

/-- Positivity of $\lambda$ when every $\lambda_j > 0$. -/
theorem archLambdaProd_pos {F : SelbergLFunction} (hscale : ∀ j, 0 < F.gammaScale j) :
    0 < F.archLambdaProd :=
  Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hscale j) _

/-- Nonnegativity of $\lambda$ when every $\lambda_j \ge 0$. -/
theorem archLambdaProd_nonneg {F : SelbergLFunction} (hscale : ∀ j, 0 ≤ F.gammaScale j) :
    0 ≤ F.archLambdaProd :=
  Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hscale j) _

/-- The half-power archimedean product $\prod_{j=1}^r \lambda_j^{\lambda_j}$. -/
noncomputable def archHalfProd (F : SelbergLFunction) : ℝ :=
  ∏ j : Fin F.numGamma, (F.gammaScale j) ^ (F.gammaScale j)

theorem archHalfProd_def (F : SelbergLFunction) :
    F.archHalfProd = ∏ j : Fin F.numGamma, (F.gammaScale j) ^ (F.gammaScale j) := (rfl)

/-- Positivity of $\prod_j \lambda_j^{\lambda_j}$ when every $\lambda_j > 0$. -/
theorem archHalfProd_pos {F : SelbergLFunction} (hscale : ∀ j, 0 < F.gammaScale j) :
    0 < F.archHalfProd :=
  Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hscale j) _

/-- Squaring `archHalfProd` recovers `archLambdaProd`. -/
theorem archHalfProd_sq {F : SelbergLFunction} (hscale : ∀ j, 0 ≤ F.gammaScale j) :
    F.archHalfProd ^ 2 = F.archLambdaProd := by
  rw [archHalfProd_def, archLambdaProd_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hscale j)]
  congr 1; push_cast; ring

/-- The structural conductor $q_F = (2\pi)^{d_F} Q_F^2 \lambda$. -/
noncomputable def structuralConductor (F : SelbergLFunction) : ℝ :=
  (2 * Real.pi) ^ F.degree * F.conductor ^ 2 * F.archLambdaProd

theorem structuralConductor_def (F : SelbergLFunction) :
    F.structuralConductor = (2 * Real.pi) ^ F.degree * F.conductor ^ 2 * F.archLambdaProd := (rfl)

/-- Positivity of $q_F$ when $Q_F > 0$ and every $\lambda_j > 0$. -/
theorem structuralConductor_pos {F : SelbergLFunction} (hQ : 0 < F.conductor)
    (hscale : ∀ j, 0 < F.gammaScale j) : 0 < F.structuralConductor :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (pow_pos hQ 2))
    (archLambdaProd_pos hscale)

/-- The linear coefficient $c_1 = \frac{1}{2\pi}(\log q_F - d_F(\log(2\pi) + 1))$ in the
Riemann–von Mangoldt zero-counting formula. -/
noncomputable def zeroCountCoeff (F : SelbergLFunction) : ℝ :=
  (1 / (2 * Real.pi)) * (Real.log F.structuralConductor - F.degree * (Real.log (2 * Real.pi) + 1))

theorem zeroCountCoeff_def (F : SelbergLFunction) :
    F.zeroCountCoeff =
      (1 / (2 * Real.pi)) *
        (Real.log F.structuralConductor - F.degree * (Real.log (2 * Real.pi) + 1)) := (rfl)

/-- Simplified identity for $c_1$ when $Q_F > 0$ and every $\lambda_j > 0$. -/
theorem zeroCountCoeff_eq {F : SelbergLFunction} (hQ : 0 < F.conductor)
    (hscale : ∀ j, 0 < F.gammaScale j) :
    F.zeroCountCoeff =
      (1 / (2 * Real.pi)) * (Real.log (F.archLambdaProd * F.conductor ^ 2) - F.degree) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpow : (2 * Real.pi) ^ F.degree ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
  have hQ2 : F.conductor ^ 2 ≠ 0 := (pow_pos hQ 2).ne'
  have hlam : F.archLambdaProd ≠ 0 := (archLambdaProd_pos hscale).ne'
  rw [zeroCountCoeff_def, structuralConductor_def, mul_assoc,
    Real.log_mul hpow (mul_ne_zero hQ2 hlam), Real.log_rpow h2pi,
    mul_comm (F.conductor ^ 2) F.archLambdaProd]
  ring

/-- The Li asymptotic constant
$c_F = \frac{d_F}{2}(\gamma - 1) + \frac{1}{2}\log(\lambda Q_F^2)$. -/
noncomputable def liAsymptoticConst (F : SelbergLFunction) : ℝ :=
  (F.degree / 2) * (Real.eulerMascheroniConstant - 1) +
    (1 / 2) * Real.log (F.archLambdaProd * F.conductor ^ 2)

theorem liAsymptoticConst_def (F : SelbergLFunction) :
    F.liAsymptoticConst =
      (F.degree / 2) * (Real.eulerMascheroniConstant - 1) +
        (1 / 2) * Real.log (F.archLambdaProd * F.conductor ^ 2) := (rfl)

/-- Exact relation $c_F = \pi c_1 + \frac{d_F}{2}\gamma$ between `liAsymptoticConst` and
`zeroCountCoeff`. -/
theorem liAsymptoticConst_eq_pi_mul_zeroCountCoeff_add {F : SelbergLFunction}
    (hQ : 0 < F.conductor) (hscale : ∀ j, 0 < F.gammaScale j) :
    F.liAsymptoticConst =
      Real.pi * F.zeroCountCoeff + (F.degree / 2) * Real.eulerMascheroniConstant := by
  rw [liAsymptoticConst_def, zeroCountCoeff_eq hQ hscale]
  field_simp [Real.pi_ne_zero]; ring

/-- The Riemann–von Mangoldt main term $\frac{d_F}{2\pi} T \log T + c_1 T$. -/
noncomputable def zeroCountMainTerm (F : SelbergLFunction) (T : ℝ) : ℝ :=
  (F.degree / (2 * Real.pi)) * T * Real.log T + F.zeroCountCoeff * T

theorem zeroCountMainTerm_def (F : SelbergLFunction) (T : ℝ) :
    F.zeroCountMainTerm T =
      (F.degree / (2 * Real.pi)) * T * Real.log T + F.zeroCountCoeff * T := (rfl)

@[simp] theorem zeroCountMainTerm_zero (F : SelbergLFunction) : F.zeroCountMainTerm 0 = 0 := by
  simp [zeroCountMainTerm_def]

@[simp] theorem zeroCountMainTerm_one (F : SelbergLFunction) :
    F.zeroCountMainTerm 1 = F.zeroCountCoeff := by simp [zeroCountMainTerm_def]

/-- The generalized von Mangoldt function $\Lambda_F(n) = b_F(n) \log n$. -/
noncomputable def genVonMangoldt (F : SelbergLFunction) (n : ℕ) : ℂ :=
  F.logDerivCoeff n * (Real.log n : ℂ)

theorem genVonMangoldt_def (F : SelbergLFunction) (n : ℕ) :
    F.genVonMangoldt n = F.logDerivCoeff n * (Real.log n : ℂ) := (rfl)

@[simp] theorem genVonMangoldt_zero (F : SelbergLFunction) : F.genVonMangoldt 0 = 0 := by
  simp [genVonMangoldt_def]

@[simp] theorem genVonMangoldt_one (F : SelbergLFunction) : F.genVonMangoldt 1 = 0 := by
  simp [genVonMangoldt_def]

/-- If $b_F(n) = 0$, then $\Lambda_F(n) = 0$. -/
theorem genVonMangoldt_eq_zero_of_logDerivCoeff_eq_zero {F : SelbergLFunction} {n : ℕ}
    (h : F.logDerivCoeff n = 0) : F.genVonMangoldt n = 0 := by simp [genVonMangoldt_def, h]

/-- The generalized Chebyshev summatory function $\psi_F(x) = \sum_{1 \le n \le x} \Lambda_F(n)$. -/
noncomputable def chebyshevPsi (F : SelbergLFunction) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F.genVonMangoldt n

theorem chebyshevPsi_def (F : SelbergLFunction) (x : ℝ) :
    F.chebyshevPsi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F.genVonMangoldt n := (rfl)

/-- For $x < 1$, the summation range is empty and $\psi_F(x) = 0$. -/
theorem chebyshevPsi_eq_zero_of_lt_one (F : SelbergLFunction) {x : ℝ} (hx : x < 1) :
    F.chebyshevPsi x = 0 := by simp [chebyshevPsi_def, Nat.floor_eq_zero.mpr hx]

/-- For $x < 2$, $\psi_F(x) = 0$ because $\Lambda_F(1) = 0$. -/
theorem chebyshevPsi_eq_zero_of_lt_two (F : SelbergLFunction) {x : ℝ} (hx : x < 2) :
    F.chebyshevPsi x = 0 := by
  rw [chebyshevPsi_def]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hlt : ⌊x⌋₊ < 2 := by
    by_cases h0 : 0 ≤ x
    · exact (Nat.floor_lt h0).mpr (by norm_cast)
    · rw [Nat.floor_of_nonpos (le_of_not_ge h0)]; omega
  obtain rfl : n = 1 := by omega
  exact genVonMangoldt_one F

/-- The archimedean Gamma factor $\gamma_F(s) = Q_F^s \prod_{j=1}^r \Gamma(\lambda_j s + \mu_j)$. -/
noncomputable def gammaFactor (F : SelbergLFunction) (s : ℂ) : ℂ :=
  (F.conductor : ℂ) ^ s * ∏ j : Fin F.numGamma, Complex.Gamma (F.gammaScale j * s + F.gammaShift j)

theorem gammaFactor_def (F : SelbergLFunction) (s : ℂ) :
    F.gammaFactor s = (F.conductor : ℂ) ^ s *
      ∏ j : Fin F.numGamma, Complex.Gamma (F.gammaScale j * s + F.gammaShift j) := (rfl)

/-- The raw completed product $\gamma_F(s) F(s)$ before desingularization. -/
noncomputable def rawPhiFunction (F : SelbergLFunction) (s : ℂ) : ℂ :=
  F.gammaFactor s * F.funVal s

theorem rawPhiFunction_def (F : SelbergLFunction) (s : ℂ) :
    F.rawPhiFunction s = F.gammaFactor s * F.funVal s := (rfl)

/-- The raw pole-cleared product $s^{m_F}(s - 1)^{m_F}\gamma_F(s) F(s)$ before desingularization. -/
noncomputable def rawXiFunction (F : SelbergLFunction) (s : ℂ) : ℂ :=
  s ^ F.poleOrder * (s - 1) ^ F.poleOrder * F.rawPhiFunction s

theorem rawXiFunction_def (F : SelbergLFunction) (s : ℂ) :
    F.rawXiFunction s = s ^ F.poleOrder * (s - 1) ^ F.poleOrder * F.rawPhiFunction s := (rfl)

/-- The desingularized completed $L$-function $\Phi_F(s)$. -/
noncomputable def phiFunction (F : SelbergLFunction) (s : ℂ) : ℂ :=
  desingularizedEval F.rawPhiFunction s

theorem phiFunction_def (F : SelbergLFunction) (s : ℂ) :
    F.phiFunction s = desingularizedEval F.rawPhiFunction s := (rfl)

/-- Evaluating `phiFunction` from a punctured limit of `rawPhiFunction`. -/
theorem phiFunction_eq_of_tendsto {F : SelbergLFunction} {s w : ℂ}
    (h : Tendsto F.rawPhiFunction (𝓝[≠] s) (𝓝 w)) : F.phiFunction s = w :=
  desingularizedEval_eq_of_tendsto h

/-- Evaluating `phiFunction` by comparison with a continuous function on `𝓝[≠] s`. -/
theorem phiFunction_eq_of_eventuallyEq_nhdsWithin {F : SelbergLFunction} {h : ℂ → ℂ} {s : ℂ}
    (heq : F.rawPhiFunction =ᶠ[𝓝[≠] s] h) (hc : ContinuousAt h s) : F.phiFunction s = h s :=
  desingularizedEval_eq_of_eventuallyEq_continuousAt heq hc

/-- At a point of continuity of `rawPhiFunction`, `phiFunction` equals `rawPhiFunction`. -/
theorem phiFunction_eq_raw_of_continuousAt {F : SelbergLFunction} {s : ℂ}
    (hc : ContinuousAt F.rawPhiFunction s) : F.phiFunction s = F.rawPhiFunction s :=
  desingularizedEval_eq_of_continuousAt hc

/-- The desingularized entire completion $\xi_F(s)$. -/
noncomputable def xiFunction (F : SelbergLFunction) (s : ℂ) : ℂ :=
  desingularizedEval F.rawXiFunction s

theorem xiFunction_def (F : SelbergLFunction) (s : ℂ) :
    F.xiFunction s = desingularizedEval F.rawXiFunction s := (rfl)

/-- Evaluating `xiFunction` from a punctured limit of `rawXiFunction`. -/
theorem xiFunction_eq_of_tendsto {F : SelbergLFunction} {s w : ℂ}
    (h : Tendsto F.rawXiFunction (𝓝[≠] s) (𝓝 w)) : F.xiFunction s = w :=
  desingularizedEval_eq_of_tendsto h

/-- Evaluating `xiFunction` by comparison with a continuous function on `𝓝[≠] s`. -/
theorem xiFunction_eq_of_eventuallyEq_nhdsWithin {F : SelbergLFunction} {h : ℂ → ℂ} {s : ℂ}
    (heq : F.rawXiFunction =ᶠ[𝓝[≠] s] h) (hc : ContinuousAt h s) : F.xiFunction s = h s :=
  desingularizedEval_eq_of_eventuallyEq_continuousAt heq hc

/-- At a point of continuity of `rawXiFunction`, `xiFunction` equals `rawXiFunction`. -/
theorem xiFunction_eq_raw_of_continuousAt {F : SelbergLFunction} {s : ℂ}
    (hc : ContinuousAt F.rawXiFunction s) : F.xiFunction s = F.rawXiFunction s :=
  desingularizedEval_eq_of_continuousAt hc

/-! ### 4. Selberg class axioms and canonical predicates -/

/-- The Selberg class axioms for `F : SelbergLFunction`: `F.funVal` is holomorphic on
$\mathbb{C} \setminus \{1\}$ (matching its analytic continuation away from $s = 1$), while
totalized junk values at poles are bypassed via `desingularizedEval` for analytic continuation,
$\Phi_F$, and $\xi_F$, and via divergence to $+\infty$ along `𝓝[≠] 1` for pole-order minimality. -/
structure IsSelbergClass (F : SelbergLFunction) : Prop where
  /-- Positivity of the conductor parameter $Q_F > 0$. -/
  conductor_pos : 0 < F.conductor
  /-- Positivity of every Gamma scaling parameter $\lambda_j > 0$. -/
  gammaScale_pos : ∀ j, 0 < F.gammaScale j
  /-- Nonnegativity of $\mathrm{Re}(\mu_j) \ge 0$. -/
  gammaShift_re_nonneg : ∀ j, 0 ≤ (F.gammaShift j).re
  /-- Unimodularity $\|\omega\| = 1$ of the root number. -/
  rootNumber_norm : ‖F.rootNumber‖ = 1
  /-- Normalization $a_F(1) = 1$. -/
  coeff_one : F.coeff 1 = 1
  /-- Absolute convergence of the Dirichlet series on $\mathrm{Re}(s) > 1$. -/
  dirichlet_summable : ∀ s : ℂ, 1 < s.re → LSeriesSummable F.coeff s
  /-- Agreement of the Dirichlet series with $F(s)$ on $\mathrm{Re}(s) > 1$. -/
  dirichlet_eq : ∀ s : ℂ, 1 < s.re → LSeries F.coeff s = F.funVal s
  /-- Analyticity of $F$ away from $s = 1$. -/
  differentiableOn : DifferentiableOn ℂ F.funVal {1}ᶜ
  /-- Analytic continuation: the desingularized product $(z - 1)^{m_F} F(z)$ is entire. -/
  analyticContinuation :
    Differentiable ℂ (fun s ↦ desingularizedEval (fun z ↦ (z - 1) ^ F.poleOrder * F.funVal z) s)
  /-- Entirety of $\xi_F$. -/
  xiEntire : Differentiable ℂ F.xiFunction
  /-- Finite growth order of $\xi_F$ in the sense of `TauCeti.IsFiniteOrder`. -/
  xi_finiteOrder : TauCeti.IsFiniteOrder F.xiFunction
  /-- Minimality of $m_F$: $\|(z - 1)^m F(z)\| \to +\infty$ along `𝓝[≠] 1` for every $m < m_F$. -/
  poleOrder_minimal :
    ∀ m < F.poleOrder, Tendsto (fun z ↦ ‖(z - 1) ^ m * F.funVal z‖) (𝓝[≠] 1) atTop
  /-- Global functional equation $\xi_F(s) = \omega \overline{\xi_F(1 - \overline{s})}$. -/
  functionalEquation :
    ∀ s : ℂ, F.xiFunction s = F.rootNumber * starRingEnd ℂ (F.xiFunction (1 - starRingEnd ℂ s))
  /-- Completed functional equation away from $0$ and $1$. -/
  phi_functionalEquation :
    ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
      F.phiFunction s = F.rootNumber * starRingEnd ℂ (F.phiFunction (1 - starRingEnd ℂ s))
  /-- Ramanujan bound: $a_F(n) = O_\varepsilon(n^\varepsilon)$ for every $\varepsilon > 0$. -/
  ramanujan : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖F.coeff n‖ ≤ C * (n : ℝ) ^ ε
  /-- Support of $b_F(n)$: nonzero only at prime powers. -/
  eulerProduct_support : ∀ n : ℕ, F.logDerivCoeff n ≠ 0 → IsPrimePow n
  /-- Growth bound on $b_F(n)$ with exponent $\theta < 1/2$. -/
  eulerProduct_bound :
    ∃ θ : ℝ, θ < 1 / 2 ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖F.logDerivCoeff n‖ ≤ C * (n : ℝ) ^ θ
  /-- Logarithmic Euler product $\exp(\sum b_F(n) n^{-s}) = F(s)$ on $\mathrm{Re}(s) > 1$. -/
  eulerProduct_eq : ∀ s : ℂ, 1 < s.re → Complex.exp (LSeries F.logDerivCoeff s) = F.funVal s

/-- Existence of a classical logarithmic zero-free region to the left of $\mathrm{Re}(s) = 1$. -/
def HasZeroFreeRegion (F : SelbergLFunction) : Prop :=
  ∃ c > 0, ∀ s : ℂ,
    1 - c / Real.log (F.conductor + 1 + |s.im|) ≤ s.re → s ≠ 1 → F.funVal s ≠ 0

theorem hasZeroFreeRegion_def (F : SelbergLFunction) :
    F.HasZeroFreeRegion ↔
      ∃ c > 0, ∀ s : ℂ,
        1 - c / Real.log (F.conductor + 1 + |s.im|) ≤ s.re → s ≠ 1 → F.funVal s ≠ 0 := Iff.rfl

/-- The Smajlović subclass: elements of $\mathcal{S}$ that are nonvanishing on
$\mathrm{Re}(s) = 1$ ($s \ne 1$) and satisfy
$(\log x)^l (m_F - \psi_F(x) / x) \to 0$ as $x \to \infty$ for every $l \in \mathbb{N}$. -/
def IsSmajlovicClass (F : SelbergLFunction) : Prop :=
  F.IsSelbergClass ∧
    (∀ t : ℝ, 1 + (t : ℂ) * Complex.I ≠ 1 → F.funVal (1 + (t : ℂ) * Complex.I) ≠ 0) ∧
    (∀ l : ℕ, Tendsto
      (fun x : ℝ ↦ (Real.log x : ℂ) ^ l * ((F.poleOrder : ℂ) - F.chebyshevPsi x / (x : ℂ)))
      atTop (𝓝 0))

theorem isSmajlovicClass_def (F : SelbergLFunction) :
    F.IsSmajlovicClass ↔
      F.IsSelbergClass ∧
        (∀ t : ℝ, 1 + (t : ℂ) * Complex.I ≠ 1 → F.funVal (1 + (t : ℂ) * Complex.I) ≠ 0) ∧
        (∀ l : ℕ, Tendsto
          (fun x : ℝ ↦
            (Real.log x : ℂ) ^ l * ((F.poleOrder : ℂ) - F.chebyshevPsi x / (x : ℂ)))
          atTop (𝓝 0)) := Iff.rfl

/-- Every element of the Smajlović subclass belongs to the Selberg class. -/
theorem IsSmajlovicClass.isSelbergClass {F : SelbergLFunction} (h : F.IsSmajlovicClass) :
    F.IsSelbergClass := h.1

/-- Nonvanishing on the punctured line $\mathrm{Re}(s) = 1$ for elements of `IsSmajlovicClass`. -/
theorem IsSmajlovicClass.funVal_ne_zero_on_line_one {F : SelbergLFunction}
    (h : F.IsSmajlovicClass) {t : ℝ} (ht : t ≠ 0) : F.funVal (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  apply h.2.1 t
  intro h1
  have h0 : (t : ℂ) * Complex.I = 0 := by linear_combination h1
  exact ht (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right Complex.I_ne_zero))

/-- Generalized Riemann hypothesis for `F`: every zero of $\xi_F$ has real part $1/2$. -/
def SelbergRiemannHypothesis (F : SelbergLFunction) : Prop :=
  ∀ ρ : ℂ, F.xiFunction ρ = 0 → ρ.re = 1 / 2

theorem selbergRiemannHypothesis_def (F : SelbergLFunction) :
    F.SelbergRiemannHypothesis ↔ ∀ ρ : ℂ, F.xiFunction ρ = 0 → ρ.re = 1 / 2 := Iff.rfl

/-- Half-plane bound on the zeros of $\xi_F$: every zero satisfies $\mathrm{Re}(\rho) \le \beta$. -/
def HasZeroHalfPlaneBound (F : SelbergLFunction) (β : ℝ) : Prop :=
  ∀ ρ : ℂ, F.xiFunction ρ = 0 → ρ.re ≤ β

theorem hasZeroHalfPlaneBound_def (F : SelbergLFunction) (β : ℝ) :
    F.HasZeroHalfPlaneBound β ↔ ∀ ρ : ℂ, F.xiFunction ρ = 0 → ρ.re ≤ β := Iff.rfl

/-- Monotonicity of `HasZeroHalfPlaneBound` in $\beta$. -/
theorem HasZeroHalfPlaneBound.mono {F : SelbergLFunction} {β₁ β₂ : ℝ}
    (h : F.HasZeroHalfPlaneBound β₁) (hle : β₁ ≤ β₂) : F.HasZeroHalfPlaneBound β₂ :=
  fun ρ hρ ↦ (h ρ hρ).trans hle

/-- The Riemann–von Mangoldt asymptotic bound $|N(T) - M_F(T)| \le C \log T$ for $T \ge T_0$. -/
def HasZeroCountAsymptotic (F : SelbergLFunction) (N : ℝ → ℝ) : Prop :=
  ∃ C T₀ : ℝ, ∀ T ≥ T₀, |N T - F.zeroCountMainTerm T| ≤ C * Real.log T

theorem hasZeroCountAsymptotic_def (F : SelbergLFunction) (N : ℝ → ℝ) :
    F.HasZeroCountAsymptotic N ↔
      ∃ C T₀ : ℝ, ∀ T ≥ T₀, |N T - F.zeroCountMainTerm T| ≤ C * Real.log T := Iff.rfl

/-- Equivalence with the explicitly guarded form $C \ge 0$, $T_0 \ge 2$ (where $\log T > 0$). -/
theorem hasZeroCountAsymptotic_iff_exists_nonneg_of_two_le (F : SelbergLFunction) (N : ℝ → ℝ) :
    F.HasZeroCountAsymptotic N ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧
        ∀ T ≥ T₀, |N T - F.zeroCountMainTerm T| ≤ C * Real.log T := by
  constructor
  · rintro ⟨C, T₀, h⟩
    let T₁ : ℝ := max T₀ 2
    have hlog : 0 < Real.log T₁ := Real.log_pos (by linarith [le_max_right T₀ 2])
    have hC : 0 ≤ C :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h T₁ (le_max_left T₀ 2))) hlog
    exact ⟨C, hC, T₁, le_max_right T₀ 2, fun T hT ↦ h T ((le_max_left T₀ 2).trans hT)⟩
  · rintro ⟨C, _, T₀, _, h⟩; exact ⟨C, T₀, h⟩

/-- Parameterization predicate for the zero set of `F.xiFunction`. -/
def IsSelbergZeroSet (F : SelbergLFunction) {ι : Type*} (ρ : ι → ℂ) : Prop :=
  (∀ k : ι, F.xiFunction (ρ k) = 0) ∧ (∀ z : ℂ, F.xiFunction z = 0 → z ∈ Set.range ρ)

theorem isSelbergZeroSet_def (F : SelbergLFunction) {ι : Type*} (ρ : ι → ℂ) :
    F.IsSelbergZeroSet ρ ↔
      (∀ k : ι, F.xiFunction (ρ k) = 0) ∧ (∀ z : ℂ, F.xiFunction z = 0 → z ∈ Set.range ρ) :=
  Iff.rfl

/-- The canonical subtype inclusion parameterizes the zero set of `F.xiFunction`. -/
theorem isSelbergZeroSet_subtype (F : SelbergLFunction) :
    F.IsSelbergZeroSet (fun z : {z : ℂ // F.xiFunction z = 0} ↦ z.1) :=
  ⟨fun z ↦ z.2, fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩

/-- Reparameterizing a zero set by an equivalence preserves `IsSelbergZeroSet`. -/
theorem IsSelbergZeroSet.comp_equiv {F : SelbergLFunction} {ι ι' : Type*} {ρ : ι → ℂ}
    (h : F.IsSelbergZeroSet ρ) (e : ι' ≃ ι) : F.IsSelbergZeroSet (ρ ∘ e) := by
  refine ⟨fun k ↦ h.1 (e k), fun z hz ↦ ?_⟩
  obtain ⟨k, rfl⟩ := h.2 z hz
  exact ⟨e.symm k, by simp⟩

/-- Along any zero-set parameterization, `SelbergRiemannHypothesis` is equivalent to
`∀ k, (ρ k).re = 1 / 2`. -/
theorem IsSelbergZeroSet.selbergRiemannHypothesis_iff {F : SelbergLFunction} {ι : Type*}
    {ρ : ι → ℂ} (h : F.IsSelbergZeroSet ρ) :
    F.SelbergRiemannHypothesis ↔ ∀ k : ι, (ρ k).re = 1 / 2 :=
  ⟨fun hrh k ↦ hrh (ρ k) (h.1 k), fun hk z hz ↦ let ⟨k, hkz⟩ := h.2 z hz; hkz ▸ hk k⟩

/-- Along any zero-set parameterization, `HasZeroHalfPlaneBound β` is equivalent to
`∀ k, (ρ k).re ≤ β`. -/
theorem IsSelbergZeroSet.hasZeroHalfPlaneBound_iff {F : SelbergLFunction} {ι : Type*}
    {ρ : ι → ℂ} (h : F.IsSelbergZeroSet ρ) (β : ℝ) :
    F.HasZeroHalfPlaneBound β ↔ ∀ k : ι, (ρ k).re ≤ β :=
  ⟨fun hb k ↦ hb (ρ k) (h.1 k), fun hk z hz ↦ let ⟨k, hkz⟩ := h.2 z hz; hkz ▸ hk k⟩

/-! ### 5. Structural consequences of `IsSelbergClass` -/

namespace IsSelbergClass

variable {F : SelbergLFunction}

/-- The root number of a Selberg-class $L$-function is nonzero. -/
theorem rootNumber_ne_zero (hF : F.IsSelbergClass) : F.rootNumber ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hF.rootNumber_norm]; exact one_ne_zero)

/-- Nonnegativity of the degree of a Selberg-class $L$-function. -/
theorem degree_nonneg (hF : F.IsSelbergClass) : 0 ≤ F.degree :=
  SelbergLFunction.degree_nonneg fun j ↦ (hF.gammaScale_pos j).le

/-- Positivity of $\lambda$ for a Selberg-class $L$-function. -/
theorem archLambdaProd_pos (hF : F.IsSelbergClass) : 0 < F.archLambdaProd :=
  SelbergLFunction.archLambdaProd_pos hF.gammaScale_pos

/-- Positivity of the structural conductor $q_F$ for a Selberg-class $L$-function. -/
theorem structuralConductor_pos (hF : F.IsSelbergClass) : 0 < F.structuralConductor :=
  SelbergLFunction.structuralConductor_pos hF.conductor_pos hF.gammaScale_pos

/-- Simplified zero-counting coefficient formula for a Selberg-class $L$-function. -/
theorem zeroCountCoeff_eq (hF : F.IsSelbergClass) :
    F.zeroCountCoeff =
      (1 / (2 * Real.pi)) * (Real.log (F.archLambdaProd * F.conductor ^ 2) - F.degree) :=
  SelbergLFunction.zeroCountCoeff_eq hF.conductor_pos hF.gammaScale_pos

/-- Exact link between $c_F$ and $c_1$ for a Selberg-class $L$-function. -/
theorem liAsymptoticConst_eq (hF : F.IsSelbergClass) :
    F.liAsymptoticConst =
      Real.pi * F.zeroCountCoeff + (F.degree / 2) * Real.eulerMascheroniConstant :=
  SelbergLFunction.liAsymptoticConst_eq_pi_mul_zeroCountCoeff_add hF.conductor_pos hF.gammaScale_pos

/-- Functional-equation symmetry of zeros of $\xi_F$: $\xi_F(\rho) = 0 \iff
\xi_F(1 - \overline{\rho}) = 0$. -/
theorem xiFunction_zero_iff_one_sub_conj (hF : F.IsSelbergClass) (ρ : ℂ) :
    F.xiFunction ρ = 0 ↔ F.xiFunction (1 - starRingEnd ℂ ρ) = 0 := by
  rw [hF.functionalEquation ρ, mul_eq_zero]
  simp [hF.rootNumber_ne_zero]

/-- Functional-equation symmetry of zeros of $\Phi_F$ away from $0$ and $1$. -/
theorem phiFunction_zero_iff_one_sub_conj (hF : F.IsSelbergClass) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    F.phiFunction s = 0 ↔ F.phiFunction (1 - starRingEnd ℂ s) = 0 := by
  rw [hF.phi_functionalEquation s hs0 hs1, mul_eq_zero]
  simp [hF.rootNumber_ne_zero]

/-- Pole-order minimality implies that $(z - 1)^m F(z)$ is discontinuous at $1$ for $m < m_F$. -/
theorem not_continuousAt_of_lt_poleOrder (hF : F.IsSelbergClass) {m : ℕ} (hm : m < F.poleOrder) :
    ¬ ContinuousAt (fun z ↦ (z - 1) ^ m * F.funVal z) 1 := fun hc ↦
  not_tendsto_nhds_of_tendsto_atTop (hF.poleOrder_minimal m hm) _
    (hc.norm.tendsto.mono_left nhdsWithin_le_nhds)

/-- Nonvanishing of $F(s)$ on $\mathrm{Re}(s) > 1$. -/
theorem funVal_ne_zero_of_one_lt_re (hF : F.IsSelbergClass) {s : ℂ} (hs : 1 < s.re) :
    F.funVal s ≠ 0 := by
  rw [← hF.eulerProduct_eq s hs]
  exact Complex.exp_ne_zero _

/-- Nonvanishing of the Gamma factor $\gamma_F(s)$ on $\mathrm{Re}(s) > 0$. -/
theorem gammaFactor_ne_zero_of_re_pos (hF : F.IsSelbergClass) {s : ℂ} (hs : 0 < s.re) :
    F.gammaFactor s ≠ 0 := by
  rw [gammaFactor_def]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hF.conductor_pos.ne')]
    exact Complex.exp_ne_zero _
  · apply Complex.Gamma_ne_zero_of_re_pos
    have hre : ((F.gammaScale j : ℂ) * s + F.gammaShift j).re =
        F.gammaScale j * s.re + (F.gammaShift j).re := by simp
    rw [hre]
    exact add_pos_of_pos_of_nonneg (mul_pos (hF.gammaScale_pos j) hs) (hF.gammaShift_re_nonneg j)

/-- Complex differentiability of $F$ away from $s = 1$. -/
theorem differentiableAt_funVal_of_ne_one (hF : F.IsSelbergClass) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ F.funVal s :=
  hF.differentiableOn.differentiableAt (isOpen_compl_singleton.mem_nhds hs)

/-- Continuity of $F$ away from $s = 1$. -/
theorem continuousAt_funVal_of_ne_one (hF : F.IsSelbergClass) {s : ℂ} (hs : s ≠ 1) :
    ContinuousAt F.funVal s :=
  (hF.differentiableAt_funVal_of_ne_one hs).continuousAt

/-- Away from $s = 1$, the desingularized pole-cleared product agrees with
$(s - 1)^{m_F} F(s)$. -/
theorem desingularizedEval_poleCleared_eq_of_ne_one (hF : F.IsSelbergClass) {s : ℂ} (hs : s ≠ 1) :
    desingularizedEval (fun z ↦ (z - 1) ^ F.poleOrder * F.funVal z) s =
      (s - 1) ^ F.poleOrder * F.funVal s :=
  desingularizedEval_eq_of_continuousAt
    ((by fun_prop : ContinuousAt (fun z : ℂ ↦ (z - 1) ^ F.poleOrder) s).mul
      (hF.continuousAt_funVal_of_ne_one hs))

/-- Continuity of $F$ on $\mathrm{Re}(s) > 1$. -/
theorem continuousAt_funVal_of_one_lt_re (hF : F.IsSelbergClass) {s : ℂ} (hs : 1 < s.re) :
    ContinuousAt F.funVal s :=
  hF.continuousAt_funVal_of_ne_one (fun h ↦ by rw [h, one_re] at hs; linarith)

/-- Continuity of $\gamma_F$ on $\mathrm{Re}(s) > 0$. -/
theorem continuousAt_gammaFactor_of_re_pos (hF : F.IsSelbergClass) {s : ℂ} (hs : 0 < s.re) :
    ContinuousAt F.gammaFactor s := by
  have hQ : (F.conductor : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF.conductor_pos.ne'
  have hcQ : ContinuousAt (fun z : ℂ ↦ (F.conductor : ℂ) ^ z) s := by
    have hcp : (fun z : ℂ ↦ (F.conductor : ℂ) ^ z) =
        fun z ↦ Complex.exp (Complex.log (F.conductor : ℂ) * z) :=
      funext (Complex.cpow_def_of_ne_zero hQ)
    rw [hcp]; fun_prop
  have hcp : ContinuousAt
      (fun z : ℂ ↦ ∏ j : Fin F.numGamma, Complex.Gamma (F.gammaScale j * z + F.gammaShift j)) s :=
    tendsto_finsetProd _ fun j _ ↦ by
      have hre : 0 < F.gammaScale j * s.re + (F.gammaShift j).re :=
        add_pos_of_pos_of_nonneg (mul_pos (hF.gammaScale_pos j) hs) (hF.gammaShift_re_nonneg j)
      have hne : ∀ m : ℕ, (F.gammaScale j : ℂ) * s + F.gammaShift j ≠ -↑m := fun m hm ↦ by
        have hrem := congr_arg Complex.re hm
        simp at hrem
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (Complex.differentiableAt_Gamma _ hne).continuousAt.comp (g := Complex.Gamma)
        (f := fun z : ℂ ↦ (F.gammaScale j : ℂ) * z + F.gammaShift j) (by fun_prop)
  exact hcQ.mul hcp

/-- On $\mathrm{Re}(s) > 0$ with $s \ne 1$, $\Phi_F(s) = \gamma_F(s) F(s)$. -/
theorem phiFunction_eq_raw_of_re_pos (hF : F.IsSelbergClass) {s : ℂ} (hs0 : 0 < s.re)
    (hs1 : s ≠ 1) : F.phiFunction s = F.rawPhiFunction s :=
  phiFunction_eq_raw_of_continuousAt
    ((hF.continuousAt_gammaFactor_of_re_pos hs0).mul (hF.continuousAt_funVal_of_ne_one hs1))

/-- On $\mathrm{Re}(s) > 1$, $\Phi_F(s) = \gamma_F(s) F(s)$. -/
theorem phiFunction_eq_raw_of_one_lt_re (hF : F.IsSelbergClass) {s : ℂ} (hs : 1 < s.re) :
    F.phiFunction s = F.rawPhiFunction s :=
  hF.phiFunction_eq_raw_of_re_pos (zero_lt_one.trans hs)
    (fun h ↦ by rw [h, one_re] at hs; linarith)

/-- On $\mathrm{Re}(s) > 0$ with $s \ne 1$,
$\xi_F(s) = s^{m_F}(s - 1)^{m_F}\gamma_F(s) F(s)$. -/
theorem xiFunction_eq_raw_of_re_pos (hF : F.IsSelbergClass) {s : ℂ} (hs0 : 0 < s.re)
    (hs1 : s ≠ 1) : F.xiFunction s = F.rawXiFunction s :=
  xiFunction_eq_raw_of_continuousAt
    ((by fun_prop : ContinuousAt (fun z : ℂ ↦ z ^ F.poleOrder * (z - 1) ^ F.poleOrder) s).mul
      ((hF.continuousAt_gammaFactor_of_re_pos hs0).mul (hF.continuousAt_funVal_of_ne_one hs1)))

/-- On $\mathrm{Re}(s) > 1$, $\xi_F(s) = s^{m_F}(s - 1)^{m_F}\gamma_F(s) F(s)$. -/
theorem xiFunction_eq_raw_of_one_lt_re (hF : F.IsSelbergClass) {s : ℂ} (hs : 1 < s.re) :
    F.xiFunction s = F.rawXiFunction s :=
  hF.xiFunction_eq_raw_of_re_pos (zero_lt_one.trans hs)
    (fun h ↦ by rw [h, one_re] at hs; linarith)

/-- On $\mathrm{Re}(s) > 0$ with $s \ne 1$, zeros of $\xi_F$ coincide with zeros of $F$. -/
theorem xiFunction_eq_zero_iff_funVal_eq_zero_of_re_pos (hF : F.IsSelbergClass) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s ≠ 1) : F.xiFunction s = 0 ↔ F.funVal s = 0 := by
  rw [hF.xiFunction_eq_raw_of_re_pos hs0 hs1, rawXiFunction_def, rawPhiFunction_def]
  have hs0' : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs0; linarith
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hpre : s ^ F.poleOrder * (s - 1) ^ F.poleOrder ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hs0') (pow_ne_zero _ hs1')
  have hγ : F.gammaFactor s ≠ 0 := hF.gammaFactor_ne_zero_of_re_pos hs0
  simp only [mul_eq_zero, hpre, hγ, false_or]

/-- Nonvanishing of $\xi_F(s)$ on $\mathrm{Re}(s) > 1$. -/
theorem xiFunction_ne_zero_of_one_lt_re (hF : F.IsSelbergClass) {s : ℂ} (hs : 1 < s.re) :
    F.xiFunction s ≠ 0 := by
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; linarith
  rw [ne_eq, hF.xiFunction_eq_zero_iff_funVal_eq_zero_of_re_pos (zero_lt_one.trans hs) hs1]
  exact hF.funVal_ne_zero_of_one_lt_re hs

/-- Nonvanishing of $\xi_F(s)$ on $\mathrm{Re}(s) < 0$ by the functional equation. -/
theorem xiFunction_ne_zero_of_re_lt_zero (hF : F.IsSelbergClass) {s : ℂ} (hs : s.re < 0) :
    F.xiFunction s ≠ 0 := fun hzero ↦ by
  have hre : 1 < (1 - starRingEnd ℂ s).re := by simp only [sub_re, one_re, conj_re]; linarith
  exact hF.xiFunction_ne_zero_of_one_lt_re hre ((hF.xiFunction_zero_iff_one_sub_conj s).mp hzero)

/-- Critical-strip confinement: every zero $\rho$ of $\xi_F$ satisfies
$0 \le \mathrm{Re}(\rho) \le 1$. -/
theorem re_mem_Icc_of_xiFunction_eq_zero (hF : F.IsSelbergClass) {ρ : ℂ}
    (hρ : F.xiFunction ρ = 0) : 0 ≤ ρ.re ∧ ρ.re ≤ 1 :=
  ⟨by by_contra hlt; exact hF.xiFunction_ne_zero_of_re_lt_zero (lt_of_not_ge hlt) hρ,
   by by_contra hgt; exact hF.xiFunction_ne_zero_of_one_lt_re (lt_of_not_ge hgt) hρ⟩

/-- Every Selberg-class $L$-function satisfies `HasZeroHalfPlaneBound 1`. -/
theorem hasZeroHalfPlaneBound_one (hF : F.IsSelbergClass) : F.HasZeroHalfPlaneBound 1 :=
  fun _ hρ ↦ (hF.re_mem_Icc_of_xiFunction_eq_zero hρ).2

/-- A Selberg-class $L$-function with a zero-free region has a zero-free region for $\xi_F$. -/
theorem exists_xiFunction_zeroFreeRegion (hF : F.IsSelbergClass) (hZ : F.HasZeroFreeRegion) :
    ∃ c > 0, ∀ s : ℂ,
      1 - c / Real.log (F.conductor + 1 + |s.im|) ≤ s.re → s ≠ 1 → F.xiFunction s ≠ 0 := by
  obtain ⟨c, hc, hfree⟩ := hZ
  have hlog_pos : 0 < Real.log (F.conductor + 1) :=
    Real.log_pos (by linarith [hF.conductor_pos])
  refine ⟨min c (Real.log (F.conductor + 1) / 2), lt_min hc (half_pos hlog_pos), fun s hre hs1 ↦ ?_⟩
  have hlog_le : Real.log (F.conductor + 1) ≤ Real.log (F.conductor + 1 + |s.im|) :=
    Real.log_le_log (by linarith [hF.conductor_pos]) (le_add_of_nonneg_right (abs_nonneg _))
  have hlog_s : 0 < Real.log (F.conductor + 1 + |s.im|) := hlog_pos.trans_le hlog_le
  have hdiv_le : min c (Real.log (F.conductor + 1) / 2) / Real.log (F.conductor + 1 + |s.im|) ≤
      1 / 2 := by
    rw [div_le_iff₀ hlog_s]
    calc min c (Real.log (F.conductor + 1) / 2)
        ≤ Real.log (F.conductor + 1) / 2 := min_le_right _ _
      _ ≤ 1 / 2 * Real.log (F.conductor + 1 + |s.im|) := by linarith
  have hs_pos : 0 < s.re := by linarith
  have hre_c : 1 - c / Real.log (F.conductor + 1 + |s.im|) ≤ s.re := by
    have hdiv_c :
        min c (Real.log (F.conductor + 1) / 2) / Real.log (F.conductor + 1 + |s.im|) ≤
          c / Real.log (F.conductor + 1 + |s.im|) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hlog_s.le
    linarith
  rw [ne_eq, hF.xiFunction_eq_zero_iff_funVal_eq_zero_of_re_pos hs_pos hs1]
  exact hfree s hre_c hs1

/-- For a Selberg-class $L$-function, `SelbergRiemannHypothesis` is equivalent to
`HasZeroHalfPlaneBound (1 / 2)`. -/
theorem selbergRiemannHypothesis_iff_hasZeroHalfPlaneBound_half (hF : F.IsSelbergClass) :
    F.SelbergRiemannHypothesis ↔ F.HasZeroHalfPlaneBound (1 / 2) := by
  refine ⟨fun hrh ρ hρ ↦ (hrh ρ hρ).le, fun hb ρ hρ ↦ ?_⟩
  have hle : ρ.re ≤ 1 / 2 := hb ρ hρ
  have hge : (1 - starRingEnd ℂ ρ).re ≤ 1 / 2 :=
    hb _ ((hF.xiFunction_zero_iff_one_sub_conj ρ).mp hρ)
  simp only [sub_re, one_re, conj_re] at hge
  linarith

/-- For a Selberg-class $L$-function, $\Lambda_F(n) = 0$ off prime powers. -/
theorem genVonMangoldt_eq_zero_of_not_isPrimePow (hF : F.IsSelbergClass) {n : ℕ}
    (hn : ¬ IsPrimePow n) : F.genVonMangoldt n = 0 :=
  genVonMangoldt_eq_zero_of_logDerivCoeff_eq_zero (by_contra fun hne ↦
    hn (hF.eulerProduct_support n hne))

end IsSelbergClass

/-- Nonvanishing of $\xi_F$ on the punctured line $\mathrm{Re}(s) = 1$ for elements of
`IsSmajlovicClass`. -/
theorem IsSmajlovicClass.xiFunction_ne_zero_on_line_one {F : SelbergLFunction}
    (h : F.IsSmajlovicClass) {t : ℝ} (ht : t ≠ 0) :
    F.xiFunction (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  have hre : 0 < (1 + (t : ℂ) * Complex.I).re := by simp
  have hne1 : 1 + (t : ℂ) * Complex.I ≠ 1 := fun h1 ↦ by
    have h0 : (t : ℂ) * Complex.I = 0 := by linear_combination h1
    exact ht (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right Complex.I_ne_zero))
  rw [ne_eq, h.isSelbergClass.xiFunction_eq_zero_iff_funVal_eq_zero_of_re_pos hre hne1]
  exact h.funVal_ne_zero_on_line_one ht

/-! ### 6. Canonical witness `SelbergLFunction.one` ($F \equiv 1$) -/

/-- The trivial element $1 \in \mathcal{S}$ of degree $0$. -/
def one : SelbergLFunction where
  coeff n := if n = 1 then 1 else 0
  funVal _ := 1
  poleOrder := 0
  conductor := 1
  numGamma := 0
  gammaScale j := j.elim0
  gammaShift j := j.elim0
  rootNumber := 1
  logDerivCoeff _ := 0

@[simp] theorem one_coeff (n : ℕ) : one.coeff n = if n = 1 then 1 else 0 := (rfl)

@[simp] theorem one_funVal (s : ℂ) : one.funVal s = 1 := (rfl)

@[simp] theorem one_poleOrder : one.poleOrder = 0 := (rfl)

@[simp] theorem one_conductor : one.conductor = 1 := (rfl)

@[simp] theorem one_numGamma : one.numGamma = 0 := (rfl)

@[simp] theorem one_rootNumber : one.rootNumber = 1 := (rfl)

@[simp] theorem one_logDerivCoeff (n : ℕ) : one.logDerivCoeff n = 0 := (rfl)

@[simp] theorem one_degree : one.degree = 0 := by simp [degree_def]

@[simp] theorem one_archLambdaProd : one.archLambdaProd = 1 := by simp [archLambdaProd_def]

@[simp] theorem one_archHalfProd : one.archHalfProd = 1 := by simp [archHalfProd_def]

@[simp] theorem one_structuralConductor : one.structuralConductor = 1 := by
  simp [structuralConductor_def]

@[simp] theorem one_zeroCountCoeff : one.zeroCountCoeff = 0 := by simp [zeroCountCoeff_def]

@[simp] theorem one_liAsymptoticConst : one.liAsymptoticConst = 0 := by simp [liAsymptoticConst_def]

@[simp] theorem one_zeroCountMainTerm (T : ℝ) : one.zeroCountMainTerm T = 0 := by
  simp [zeroCountMainTerm_def]

@[simp] theorem one_genVonMangoldt (n : ℕ) : one.genVonMangoldt n = 0 := by
  simp [genVonMangoldt_def]

@[simp] theorem one_chebyshevPsi (x : ℝ) : one.chebyshevPsi x = 0 := by simp [chebyshevPsi_def]

@[simp] theorem one_gammaFactor (s : ℂ) : one.gammaFactor s = 1 := by simp [gammaFactor_def]

@[simp] theorem one_rawPhiFunction (s : ℂ) : one.rawPhiFunction s = 1 := by
  simp [rawPhiFunction_def]

@[simp] theorem one_rawXiFunction (s : ℂ) : one.rawXiFunction s = 1 := by simp [rawXiFunction_def]

/-- The completed function $\Phi_1(s)$ of the trivial element is identically $1$. -/
@[simp]
theorem one_phiFunction (s : ℂ) : one.phiFunction s = 1 := by
  rw [phiFunction_def, show one.rawPhiFunction = fun _ ↦ (1 : ℂ) from funext one_rawPhiFunction]
  exact desingularizedEval_const 1 s

/-- The entire completion $\xi_1(s)$ of the trivial element is identically $1$. -/
@[simp]
theorem one_xiFunction (s : ℂ) : one.xiFunction s = 1 := by
  rw [xiFunction_def, show one.rawXiFunction = fun _ ↦ (1 : ℂ) from funext one_rawXiFunction]
  exact desingularizedEval_const 1 s

/-- The constant function $1$ belongs to the Selberg class $\mathcal{S}$. -/
theorem isSelbergClass_one : one.IsSelbergClass where
  conductor_pos := zero_lt_one
  gammaScale_pos j := j.elim0
  gammaShift_re_nonneg j := j.elim0
  rootNumber_norm := by simp
  coeff_one := by simp
  dirichlet_summable s _ :=
    summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      have hn1 : n ≠ 1 := by simpa using hn
      simp [LSeries.term, hn1]
  dirichlet_eq s _ := by
    rw [LSeries, tsum_eq_single 1]
    · simp [LSeries.term]
    · intro n hn; simp [LSeries.term, hn]
  differentiableOn := by
    rw [show one.funVal = fun _ ↦ (1 : ℂ) from funext one_funVal]
    exact (differentiable_const (1 : ℂ)).differentiableOn
  analyticContinuation := by
    have heq : (fun s : ℂ ↦ desingularizedEval (fun z ↦ (z - 1) ^ one.poleOrder * one.funVal z) s) =
        fun _ ↦ (1 : ℂ) := funext fun s ↦ by simp
    rw [heq]; exact differentiable_const 1
  xiEntire := by
    rw [show one.xiFunction = fun _ ↦ 1 from funext one_xiFunction]
    exact differentiable_const 1
  xi_finiteOrder := by
    rw [show one.xiFunction = fun _ ↦ 1 from funext one_xiFunction]
    exact TauCeti.isFiniteOrder_const 1
  poleOrder_minimal m hm := absurd hm (Nat.not_lt_zero m)
  functionalEquation s := by simp
  phi_functionalEquation s _ _ := by simp
  ramanujan ε hε := ⟨1, fun n _ ↦ by
    by_cases h1 : n = 1
    · subst h1; simp
    · simp only [one_coeff, h1, ↓reduceIte, norm_zero]
      exact mul_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) ε)⟩
  eulerProduct_support n hn := by simp at hn
  eulerProduct_bound := ⟨0, by norm_num, 0, fun _ _ ↦ by simp⟩
  eulerProduct_eq s _ := by
    have hL : LSeries one.logDerivCoeff s = 0 := by simp [LSeries, LSeries.term]
    simp [hL]

/-- The constant function $1$ belongs to the Smajlović subclass. -/
theorem isSmajlovicClass_one : one.IsSmajlovicClass := by
  refine ⟨isSelbergClass_one, fun _ _ ↦ by simp, fun l ↦ ?_⟩
  have hzero : (fun x : ℝ ↦
      (Real.log x : ℂ) ^ l * ((one.poleOrder : ℂ) - one.chebyshevPsi x / (x : ℂ))) =
      fun _ ↦ (0 : ℂ) := funext fun x ↦ by simp
  rw [hzero]; exact tendsto_const_nhds

/-- The constant function $1$ has a zero-free region. -/
theorem hasZeroFreeRegion_one : one.HasZeroFreeRegion := ⟨1, zero_lt_one, fun _ _ _ ↦ by simp⟩

/-- The constant function $1$ satisfies `SelbergRiemannHypothesis` (it has no zeros). -/
theorem selbergRiemannHypothesis_one : one.SelbergRiemannHypothesis :=
  fun ρ hρ ↦ absurd (one_xiFunction ρ ▸ hρ) one_ne_zero

/-- The identically zero counting function satisfies `HasZeroCountAsymptotic` for `one`. -/
theorem hasZeroCountAsymptotic_one : one.HasZeroCountAsymptotic (fun _ ↦ 0) :=
  ⟨0, 2, fun _ _ ↦ by simp⟩

/-- The empty type parameterizes the zero set of `one`. -/
theorem isSelbergZeroSet_one : one.IsSelbergZeroSet Empty.elim :=
  ⟨fun k ↦ k.elim, fun z hz ↦ absurd (one_xiFunction z ▸ hz) one_ne_zero⟩

/-! ### 7. Canonical witness `SelbergLFunction.riemannZeta` ($F = \zeta$) -/

/-- The Riemann zeta function $\zeta(s)$ as a canonical `SelbergLFunction` of degree $1$,
pole order $1$, conductor $Q_\zeta = \pi^{-1/2}$, Gamma parameters $\lambda_0 = 1/2$, $\mu_0 = 0$,
root number $\omega = 1$, and $b_\zeta(n) = \Lambda(n) / \log n$. -/
noncomputable def riemannZeta : SelbergLFunction where
  coeff n := if n = 0 then 0 else 1
  funVal := _root_.riemannZeta
  poleOrder := 1
  conductor := Real.pi ^ (-(1 / 2 : ℝ))
  numGamma := 1
  gammaScale _ := 1 / 2
  gammaShift _ := 0
  rootNumber := 1
  logDerivCoeff n := (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)

@[simp] theorem riemannZeta_coeff (n : ℕ) : riemannZeta.coeff n = if n = 0 then 0 else 1 := (rfl)

@[simp] theorem riemannZeta_funVal (s : ℂ) : riemannZeta.funVal s = _root_.riemannZeta s := (rfl)

@[simp] theorem riemannZeta_poleOrder : riemannZeta.poleOrder = 1 := (rfl)

@[simp] theorem riemannZeta_conductor : riemannZeta.conductor = Real.pi ^ (-(1 / 2 : ℝ)) := (rfl)

@[simp] theorem riemannZeta_numGamma : riemannZeta.numGamma = 1 := (rfl)

@[simp] theorem riemannZeta_gammaScale (j : Fin riemannZeta.numGamma) :
    riemannZeta.gammaScale j = 1 / 2 := (rfl)

@[simp] theorem riemannZeta_gammaShift (j : Fin riemannZeta.numGamma) :
    riemannZeta.gammaShift j = 0 := (rfl)

@[simp] theorem riemannZeta_rootNumber : riemannZeta.rootNumber = 1 := (rfl)

@[simp] theorem riemannZeta_logDerivCoeff (n : ℕ) :
    riemannZeta.logDerivCoeff n = (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ) :=
  (rfl)

/-- The Riemann zeta function has Selberg degree $d_\zeta = 1$. -/
@[simp] theorem riemannZeta_degree : riemannZeta.degree = 1 := by
  rw [degree_def]
  change 2 * ∑ j : Fin 1, (1 / 2 : ℝ) = 1
  norm_num

/-- The archimedean scale product of $\zeta$ is $\lambda = (1/2)^1 = 1/2$. -/
@[simp] theorem riemannZeta_archLambdaProd : riemannZeta.archLambdaProd = 1 / 2 := by
  rw [archLambdaProd_def]
  change ∏ j : Fin 1, ((1 / 2 : ℝ) ^ (2 * (1 / 2 : ℝ))) = 1 / 2
  norm_num

/-- The half-power archimedean product of $\zeta$ is $(1/2)^{1/2}$. -/
theorem riemannZeta_archHalfProd :
    riemannZeta.archHalfProd = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [archHalfProd_def]
  change ∏ j : Fin 1, ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  simp

private theorem riemannZeta_conductor_sq : riemannZeta.conductor ^ 2 = Real.pi⁻¹ := by
  rw [riemannZeta_conductor, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  norm_num [Real.rpow_neg_one]

/-- The structural conductor of $\zeta$ is $q_\zeta = (2\pi)^1 \pi^{-1} (1/2) = 1$. -/
@[simp] theorem riemannZeta_structuralConductor : riemannZeta.structuralConductor = 1 := by
  rw [structuralConductor_def, riemannZeta_degree, riemannZeta_conductor_sq,
    riemannZeta_archLambdaProd, Real.rpow_one]
  field_simp [Real.pi_ne_zero]

/-- Linear zero-counting constant $c_1 = -(\log(2\pi) + 1) / (2\pi)$ for $\zeta(s)$. -/
theorem riemannZeta_zeroCountCoeff :
    riemannZeta.zeroCountCoeff = -(Real.log (2 * Real.pi) + 1) / (2 * Real.pi) := by
  rw [zeroCountCoeff_def, riemannZeta_structuralConductor, riemannZeta_degree, Real.log_one]; ring

/-- Li asymptotic constant $c_\zeta = (\gamma - 1 - \log(2\pi)) / 2$ for $\zeta(s)$. -/
theorem riemannZeta_liAsymptoticConst :
    riemannZeta.liAsymptoticConst =
      (Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)) / 2 := by
  rw [liAsymptoticConst_def, riemannZeta_degree, riemannZeta_archLambdaProd,
    riemannZeta_conductor_sq]
  have heq : (1 / 2 : ℝ) * Real.pi⁻¹ = (2 * Real.pi)⁻¹ := by field_simp [Real.pi_ne_zero]
  rw [heq, Real.log_inv]; ring

/-- The Gamma factor of `SelbergLFunction.riemannZeta` coincides with `Complex.Gammaℝ` globally. -/
theorem riemannZeta_gammaFactor_eq_Gammaℝ (s : ℂ) :
    riemannZeta.gammaFactor s = Complex.Gammaℝ s := by
  rw [gammaFactor_def, Complex.Gammaℝ_def]
  have hpow : ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ^ s = (Real.pi : ℂ) ^ (-s / 2) := by
    have hpos : (0 : ℝ) < Real.pi ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos Real.pi_pos _
    have hne : ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hpi]
    congr 1
    rw [← Complex.ofReal_log hpos.le, Real.log_rpow Real.pi_pos,
      ← Complex.ofReal_log Real.pi_pos.le]
    push_cast; ring
  have hprod :
      (∏ j : Fin riemannZeta.numGamma,
          Complex.Gamma (riemannZeta.gammaScale j * s + riemannZeta.gammaShift j)) =
        Complex.Gamma (s / 2) := by
    change (∏ _ : Fin 1, Complex.Gamma (((1 / 2 : ℝ) : ℂ) * s + 0)) = Complex.Gamma (s / 2)
    rw [Fin.prod_univ_one]
    congr 1; push_cast; ring
  rw [riemannZeta_conductor, hpow, hprod]

/-- The generalized von Mangoldt function of `riemannZeta` is `ArithmeticFunction.vonMangoldt`. -/
@[simp]
theorem riemannZeta_genVonMangoldt (n : ℕ) :
    riemannZeta.genVonMangoldt n = (ArithmeticFunction.vonMangoldt n : ℂ) := by
  rw [genVonMangoldt_def, riemannZeta_logDerivCoeff]
  rcases le_or_gt n 1 with hn | hn
  · interval_cases n <;> simp
  · exact div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hn)).ne')

/-- The Chebyshev summatory function of `riemannZeta` is `Chebyshev.psi`. -/
@[simp]
theorem riemannZeta_chebyshevPsi (x : ℝ) :
    riemannZeta.chebyshevPsi x = (Chebyshev.psi x : ℂ) := by
  rw [chebyshevPsi_def, Chebyshev.psi, Complex.ofReal_sum]
  have hset : Finset.Icc (1 : ℕ) ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hset]
  exact Finset.sum_congr rfl fun n _ ↦ riemannZeta_genVonMangoldt n

/-- Every punctured neighborhood `𝓝[≠] s` avoids `0`, `1`, and all non-positive even integers. -/
private theorem eventually_avoid_poles_nhdsNE (s : ℂ) :
    ∀ᶠ z in 𝓝[≠] s, z ≠ 0 ∧ z ≠ 1 ∧ Complex.Gammaℝ z ≠ 0 := by
  let N : ℕ := ⌊‖s‖ + 1⌋₊ + 1
  let bad : Set ℂ := ({0, 1} : Set ℂ) ∪ (fun n : ℕ ↦ -(2 * (n : ℂ))) '' Set.Iio N
  have hbad_fin : bad.Finite :=
    ((Set.finite_singleton (0 : ℂ)).union (Set.finite_singleton (1 : ℂ))).union
      ((Set.finite_Iio N).image _)
  have havoid : badᶜ ∈ 𝓝[≠] s := by
    have hmem : (bad \ {s})ᶜ ∈ 𝓝 s := (hbad_fin.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
    exact Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds hmem) self_mem_nhdsWithin)
      fun z ⟨hz1, hz2⟩ hzb ↦ hz1 ⟨hzb, hz2⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds s zero_lt_one), havoid] with z hzb hza
  refine ⟨fun h ↦ hza (Or.inl (Or.inl h)), fun h ↦ hza (Or.inl (Or.inr h)), fun hΓ ↦ ?_⟩
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hΓ
  have hnorm_z : ‖z‖ = 2 * (n : ℝ) := by
    rw [hn, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  have hdist : ‖z - s‖ < 1 := by simpa [Complex.dist_eq] using hzb
  have htri : ‖z‖ ≤ ‖z - s‖ + ‖s‖ := by simpa using norm_add_le (z - s) s
  have hfl : n ≤ ⌊‖s‖ + 1⌋₊ := Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact hza (Or.inr ⟨n, Nat.lt_succ_of_le hfl, hn.symm⟩)

/-- On `𝓝[≠] s`, `riemannZeta.rawPhiFunction` agrees with `completedRiemannZeta`. -/
theorem riemannZeta_rawPhiFunction_eventuallyEq (s : ℂ) :
    riemannZeta.rawPhiFunction =ᶠ[𝓝[≠] s] completedRiemannZeta := by
  filter_upwards [eventually_avoid_poles_nhdsNE s] with z ⟨hz0, _, hΓ⟩
  rw [rawPhiFunction_def, riemannZeta_gammaFactor_eq_Gammaℝ, riemannZeta_funVal,
    riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ hΓ]

/-- Away from $0$ and $1$, `riemannZeta.phiFunction` equals `completedRiemannZeta`. -/
theorem riemannZeta_phiFunction_eq_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannZeta.phiFunction s = completedRiemannZeta s :=
  phiFunction_eq_of_eventuallyEq_nhdsWithin (riemannZeta_rawPhiFunction_eventuallyEq s)
    (differentiableAt_completedZeta hs0 hs1).continuousAt

/-- On `𝓝[≠] s`, `riemannZeta.rawXiFunction` agrees with `zetaEntireCompletion`. -/
theorem riemannZeta_rawXiFunction_eventuallyEq (s : ℂ) :
    riemannZeta.rawXiFunction =ᶠ[𝓝[≠] s] TauCeti.LFunctions.zetaEntireCompletion := by
  filter_upwards [eventually_avoid_poles_nhdsNE s] with z ⟨hz0, hz1, hΓ⟩
  rw [rawXiFunction_def, riemannZeta_poleOrder, pow_one, pow_one,
    rawPhiFunction_def, riemannZeta_gammaFactor_eq_Gammaℝ, riemannZeta_funVal,
    riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ hΓ,
    TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1]

/-- Globally on `ℂ`, `riemannZeta.xiFunction` equals `TauCeti.LFunctions.zetaEntireCompletion`. -/
@[simp]
theorem riemannZeta_xiFunction_eq_zetaEntireCompletion (s : ℂ) :
    riemannZeta.xiFunction s = TauCeti.LFunctions.zetaEntireCompletion s :=
  xiFunction_eq_of_eventuallyEq_nhdsWithin (riemannZeta_rawXiFunction_eventuallyEq s)
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.continuous.continuousAt

private theorem norm_evenKernel_zero_sub_one_le {u : ℝ} (hu : 1 < u) :
    ‖(HurwitzZeta.evenKernel 0 u : ℂ) - 1‖ ≤ 4 * Real.exp (-Real.pi * u ^ (1 : ℝ)) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hsum := HurwitzZeta.hasSum_int_evenKernel₀ (0 : ℝ) hu0
  simp only [QuotientAddGroup.mk_zero, ↓reduceIte, add_zero] at hsum
  let f : ℤ → ℝ := fun n ↦ if n = 0 then (0 : ℝ) else Real.exp (-Real.pi * (n : ℝ) ^ 2 * u)
  have hf_sum : HasSum f (HurwitzZeta.evenKernel 0 u - 1) :=
    hsum.congr_fun fun n ↦ by by_cases hn : n = 0 <;> simp [f, hn]
  have hf_even : ∀ n : ℤ, f (-n) = f n := fun n ↦ by simp [f]
  have hsum_pos : Summable fun k : ℕ ↦ Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * u) :=
    (hf_sum.summable.comp_injective fun a b (h : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) ↦ by
      omega).congr fun k ↦ by
        have hk : ((k : ℤ) + 1) ≠ 0 := by omega
        simp [f, Nat.cast_add, Nat.cast_one, hk]
  have hr : Real.exp (-Real.pi * u) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hgeom : Summable fun k : ℕ ↦ Real.exp (-Real.pi * u) ^ (k + 1) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
      (Real.exp (-Real.pi * u))).congr fun k ↦ by rw [pow_succ']
  have hsplit : HurwitzZeta.evenKernel 0 u - 1 =
      2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * u) := by
    rw [← hf_sum.tsum_eq, tsum_int_eq_zero_add_two_mul_tsum_pnat hf_even hf_sum.summable]
    simp only [f, ↓reduceIte, zero_add, nsmul_eq_mul, Nat.cast_ofNat]
    congr 1; rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hk : ((k : ℤ) + 1) ≠ 0 := by omega
    simp [Nat.cast_add, Nat.cast_one, hk]
  have hterm_le (k : ℕ) :
      Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * u) ≤ Real.exp (-Real.pi * u) ^ (k + 1) := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have hk : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hpu : 0 ≤ Real.pi * u := by positivity
    push_cast; nlinarith
  have hge0 : 0 ≤ HurwitzZeta.evenKernel 0 u - 1 :=
    hsplit ▸ mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hgeom_val : ∑' k : ℕ, Real.exp (-Real.pi * u) ^ (k + 1) =
      Real.exp (-Real.pi * u) * (1 - Real.exp (-Real.pi * u))⁻¹ := by
    rw [show (fun k : ℕ ↦ Real.exp (-Real.pi * u) ^ (k + 1)) =
        fun k ↦ Real.exp (-Real.pi * u) * Real.exp (-Real.pi * u) ^ k from
          funext fun k ↦ pow_succ' _ _,
      tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
  have hexp_half : Real.exp (-Real.pi * u) ≤ 1 / 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpu : Real.pi * u + 1 ≤ Real.exp (Real.pi * u) := Real.add_one_le_exp (Real.pi * u)
    rw [show -Real.pi * u = -(Real.pi * u) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by nlinarith)
  have hnorm_eq :
      ‖(HurwitzZeta.evenKernel 0 u : ℂ) - 1‖ = HurwitzZeta.evenKernel 0 u - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hge0]
  rw [hnorm_eq, hsplit, Real.rpow_one]
  calc 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * u)
      ≤ 2 * ∑' k : ℕ, Real.exp (-Real.pi * u) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (hsum_pos.tsum_le_tsum hterm_le hgeom) zero_le_two
    _ = 2 * (Real.exp (-Real.pi * u) * (1 - Real.exp (-Real.pi * u))⁻¹) := by rw [hgeom_val]
    _ ≤ 2 * (Real.exp (-Real.pi * u) * 2) := by
        have hpos : 0 < 1 - Real.exp (-Real.pi * u) := by linarith
        have hinv : (1 - Real.exp (-Real.pi * u))⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hpos two_pos]; linarith
        gcongr
    _ = 4 * Real.exp (-Real.pi * u) := by ring

private theorem orderLE_zetaEntireCompletion :
    TauCeti.OrderLE TauCeti.LFunctions.zetaEntireCompletion 1 := by
  have hΛ₀_fe : TauCeti.OrderLE (HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ 1 :=
    (HurwitzZeta.hurwitzEvenFEPair 0).orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow
      (C₁ := 4) (c₁ := Real.pi) (α₁ := 1) (C₂ := 4) (c₂ := Real.pi) (α₂ := 1)
      (by norm_num) Real.pi_pos zero_lt_one (by norm_num) Real.pi_pos zero_lt_one
      (fun _ hu ↦ by simpa [HurwitzZeta.hurwitzEvenFEPair] using norm_evenKernel_zero_sub_one_le hu)
      (fun _ hu ↦ by
        simpa [HurwitzZeta.hurwitzEvenFEPair, ← HurwitzZeta.evenKernel_eq_cosKernel_of_zero] using
          norm_evenKernel_zero_sub_one_le hu)
  have hΛ₀ : TauCeti.OrderLE completedRiemannZeta₀ 1 := by
    have heq : completedRiemannZeta₀ =
        fun s : ℂ ↦ (2 : ℂ)⁻¹ * (HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ ((2 : ℂ)⁻¹ * s + 0) :=
      funext fun s ↦ by
        rw [completedRiemannZeta₀, HurwitzZeta.completedHurwitzZetaEven₀, add_zero, div_eq_inv_mul,
          div_eq_inv_mul]
    rw [heq]; exact (hΛ₀_fe.comp_mul_add (2 : ℂ)⁻¹ 0).const_mul (2 : ℂ)⁻¹
  have hpoly : TauCeti.OrderLE (fun s : ℂ ↦ s * (s - 1)) 1 := by
    have hp : TauCeti.OrderLE (Polynomial.X * (Polynomial.X - 1 : Polynomial ℂ)).eval 1 :=
      (Polynomial.orderLE_eval _).mono zero_le_one
    have hfun : (Polynomial.X * (Polynomial.X - 1 : Polynomial ℂ)).eval =
        fun s : ℂ ↦ s * (s - 1) := funext fun s ↦ by simp
    rwa [hfun] at hp
  rw [show TauCeti.LFunctions.zetaEntireCompletion =
    fun s : ℂ ↦ (s * (s - 1)) * completedRiemannZeta₀ s + 1 from
      funext TauCeti.LFunctions.zetaEntireCompletion_def]
  exact (hpoly.mul hΛ₀).add (TauCeti.orderLE_const 1 1)

private theorem zetaEntireCompletion_conj (s : ℂ) :
    TauCeti.LFunctions.zetaEntireCompletion (conj s) =
      conj (TauCeti.LFunctions.zetaEntireCompletion s) := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  by_cases hs1 : s = 1
  · subst hs1; simp
  have hcs0 : conj s ≠ 0 := by simpa using hs0
  have hcs1 : conj s ≠ 1 := fun h ↦ hs1 (by simpa using congr_arg (starRingEnd ℂ) h)
  rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hcs0 hcs1,
    TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1, completedRiemannZeta_conj]
  simp [map_mul, map_sub]

/-- **The Riemann zeta function belongs to the Selberg class $\mathcal{S}$.** -/
theorem isSelbergClass_riemannZeta : riemannZeta.IsSelbergClass where
  conductor_pos := Real.rpow_pos_of_pos Real.pi_pos _
  gammaScale_pos _ := by norm_num
  gammaShift_re_nonneg _ := by simp
  rootNumber_norm := by simp
  coeff_one := by simp
  dirichlet_summable s hs :=
    (LSeriesSummable_congr s fun {n} hn ↦ by simp [riemannZeta_coeff, hn]).mp
      (LSeriesSummable_one_iff.mpr hs)
  dirichlet_eq s hs := by
    rw [LSeries_congr (g := 1) (fun {n} hn ↦ by simp [riemannZeta_coeff, hn]) s,
      LSeries_one_eq_riemannZeta hs, riemannZeta_funVal]
  differentiableOn := fun s hs ↦ by
    rw [show riemannZeta.funVal = _root_.riemannZeta from funext riemannZeta_funVal]
    exact (differentiableAt_riemannZeta hs).differentiableWithinAt
  analyticContinuation := by
    have heq : (fun s : ℂ ↦
        desingularizedEval (fun z ↦ (z - 1) ^ riemannZeta.poleOrder * riemannZeta.funVal z) s) =
        riemannZeta₁ := funext fun s ↦ by
      refine desingularizedEval_eq_of_eventuallyEq_continuousAt ?_
        differentiable_riemannZeta₁.continuous.continuousAt
      have hne1 : ∀ᶠ z in 𝓝[≠] s, z ≠ (1 : ℂ) := by
        have hmem : ({(1 : ℂ)} \ {s})ᶜ ∈ 𝓝 s :=
          ((Set.finite_singleton (1 : ℂ)).sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with z hz1 hz2 h1
        exact hz1 ⟨h1, hz2⟩
      filter_upwards [hne1] with z hz1
      rw [riemannZeta_poleOrder, pow_one, riemannZeta_funVal,
        riemannZeta_eq_inv_sub_mul hz1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz1), one_mul]
    rw [heq]; exact differentiable_riemannZeta₁
  xiEntire := by
    rw [show riemannZeta.xiFunction = TauCeti.LFunctions.zetaEntireCompletion from
      funext riemannZeta_xiFunction_eq_zetaEntireCompletion]
    exact TauCeti.LFunctions.differentiable_zetaEntireCompletion
  xi_finiteOrder := by
    rw [show riemannZeta.xiFunction = TauCeti.LFunctions.zetaEntireCompletion from
      funext riemannZeta_xiFunction_eq_zetaEntireCompletion]
    exact orderLE_zetaEntireCompletion.isFiniteOrder
  poleOrder_minimal m hm := by
    obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
    have hnum : Tendsto (fun z : ℂ ↦ ‖(z - 1) * _root_.riemannZeta z‖) (𝓝[≠] 1) (𝓝 1) := by
      simpa using riemannZeta_residue_one.norm
    have hden : Tendsto (fun z : ℂ ↦ ‖z - 1‖) (𝓝[≠] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun z : ℂ ↦ ‖z - 1‖) 1 := by fun_prop
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    refine (Filter.Tendsto.pos_mul_atTop zero_lt_one hnum
      (tendsto_inv_nhdsGT_zero.comp hden)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz1 : ‖z - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
    simp only [pow_zero, one_mul, riemannZeta_funVal, norm_mul, Function.comp_apply]
    field_simp [hz1]
  functionalEquation s := by
    rw [riemannZeta_xiFunction_eq_zetaEntireCompletion,
      riemannZeta_xiFunction_eq_zetaEntireCompletion, riemannZeta_rootNumber, one_mul,
      TauCeti.LFunctions.zetaEntireCompletion_one_sub, zetaEntireCompletion_conj,
      Complex.conj_conj]
  phi_functionalEquation s hs0 hs1 := by
    have h10 : 1 - conj s ≠ 0 := fun h ↦
      hs1 (by simpa using congr_arg (starRingEnd ℂ) (sub_eq_zero.mp h).symm)
    have h11 : 1 - conj s ≠ 1 := fun h ↦
      hs0 (by simpa using congr_arg (starRingEnd ℂ) (by linear_combination -h : conj s = 0))
    rw [riemannZeta_phiFunction_eq_completedRiemannZeta hs0 hs1,
      riemannZeta_phiFunction_eq_completedRiemannZeta h10 h11, riemannZeta_rootNumber, one_mul,
      completedRiemannZeta_one_sub, completedRiemannZeta_conj, Complex.conj_conj]
  ramanujan ε hε := ⟨1, fun n hn ↦ by
    have hn0 : n ≠ 0 := by omega
    simp only [riemannZeta_coeff, hn0, ↓reduceIte, norm_one, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hn) hε.le⟩
  eulerProduct_support n hn := by_contra fun hnot ↦
    hn (by simp [riemannZeta_logDerivCoeff, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot])
  eulerProduct_bound := ⟨0, by norm_num, 1, fun n hn1 ↦ by
    rw [Real.rpow_zero, mul_one, riemannZeta_logDerivCoeff]
    rcases le_or_gt n 1 with hn | hn
    · obtain rfl : n = 1 := le_antisymm hn hn1
      simp
    · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      rw [norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Real.norm_of_nonneg hlog.le, div_le_one hlog]
      exact ArithmeticFunction.vonMangoldt_le_log⟩
  eulerProduct_eq s hs := by
    have hL : LSeries riemannZeta.logDerivCoeff s =
        LSeries (fun n : ℕ ↦ ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ)) s :=
      LSeries_congr (fun {n} _ ↦ by rw [riemannZeta_logDerivCoeff, Complex.ofReal_div]) s
    rw [hL, riemannZeta_funVal]
    simpa [Complex.ofReal_div] using riemannZeta_eq_exp_LSeries hs

/-- Exact characterization of the zeros of `riemannZeta.xiFunction` as the nontrivial zeros of
`_root_.riemannZeta`. -/
theorem riemannZeta_xiFunction_eq_zero_iff {ρ : ℂ} :
    riemannZeta.xiFunction ρ = 0 ↔
      _root_.riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1 := by
  rw [riemannZeta_xiFunction_eq_zetaEntireCompletion]
  by_cases h0 : ρ = 0
  · subst h0; simp [riemannZeta_zero]
  by_cases h1 : ρ = 1
  · subst h1; simp
  by_cases htriv : ∃ n : ℕ, ρ = -2 * (n + 1)
  · obtain ⟨n, rfl⟩ := htriv
    refine ⟨fun hzero ↦ ?_, fun ⟨_, hno, _⟩ ↦ absurd ⟨n, rfl⟩ hno⟩
    have hsym : TauCeti.LFunctions.zetaEntireCompletion (1 - (-2 * ((n : ℂ) + 1))) = 0 := by
      rwa [TauCeti.LFunctions.zetaEntireCompletion_one_sub]
    have hw_re : 1 < (1 - (-2 * ((n : ℂ) + 1))).re := by
      norm_num; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne := isSelbergClass_riemannZeta.xiFunction_ne_zero_of_one_lt_re hw_re
    rw [riemannZeta_xiFunction_eq_zetaEntireCompletion] at hw_ne
    exact absurd hsym hw_ne
  · have hΓ : Complex.Gammaℝ ρ ≠ 0 := fun hzero ↦ by
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hzero
      rcases n with _ | k
      · exact h0 (by simpa using hn)
      · exact htriv ⟨k, by rw [hn]; push_cast; ring⟩
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul h0 h1]
    have hcomp : completedRiemannZeta ρ = Complex.Gammaℝ ρ * _root_.riemannZeta ρ := by
      rw [riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ hΓ]
    rw [hcomp]
    have hρ1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr h1
    constructor
    · intro hz
      simp only [mul_eq_zero, h0, hρ1, hΓ, false_or] at hz
      exact ⟨hz, htriv, h1⟩
    · rintro ⟨hζ, _, _⟩
      simp [hζ]

/-- Every zero of `SelbergLFunction.riemannZeta.xiFunction` lies in the open critical strip
$0 < \mathrm{Re}(\rho) < 1$. -/
theorem riemannZeta_xiFunction_zero_re_mem_Ioo {ρ : ℂ} (hρ : riemannZeta.xiFunction ρ = 0) :
    0 < ρ.re ∧ ρ.re < 1 := by
  refine ⟨?_, ?_⟩
  · have hsym := (isSelbergClass_riemannZeta.xiFunction_zero_iff_one_sub_conj ρ).mp hρ
    by_contra hle
    have hge : 1 ≤ (1 - starRingEnd ℂ ρ).re := by
      simp only [sub_re, one_re, conj_re]; linarith [not_lt.mp hle]
    exact riemannZeta_ne_zero_of_one_le_re hge (riemannZeta_xiFunction_eq_zero_iff.mp hsym).1
  · by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge)
      (riemannZeta_xiFunction_eq_zero_iff.mp hρ).1

/-- **Exact equivalence between `SelbergRiemannHypothesis` for `riemannZeta` and Mathlib's
canonical `_root_.RiemannHypothesis`.** -/
theorem selbergRiemannHypothesis_riemannZeta_iff :
    riemannZeta.SelbergRiemannHypothesis ↔ _root_.RiemannHypothesis :=
  ⟨fun hrh s hs htriv hs1 ↦ hrh s (riemannZeta_xiFunction_eq_zero_iff.mpr ⟨hs, htriv, hs1⟩),
   fun hrh ρ hρ ↦
    let ⟨hζ, htriv, h1⟩ := riemannZeta_xiFunction_eq_zero_iff.mp hρ
    hrh ρ hζ htriv h1⟩

/-! ### 8. Negative and non-vacuity witnesses -/

/-- A concrete `SelbergLFunction` with vanishing conductor $Q_F = 0$. -/
def zeroConductor : SelbergLFunction := { one with conductor := 0 }

/-- `zeroConductor` fails `IsSelbergClass` (`conductor = 0`). -/
theorem not_isSelbergClass_zeroConductor : ¬ zeroConductor.IsSelbergClass :=
  fun h ↦ lt_irrefl (0 : ℝ) h.conductor_pos

/-- A concrete `SelbergLFunction` with vanishing root number $\omega = 0$. -/
def zeroRootNumber : SelbergLFunction := { one with rootNumber := 0 }

/-- `zeroRootNumber` fails `IsSelbergClass` (`‖rootNumber‖ = 0 ≠ 1`). -/
theorem not_isSelbergClass_zeroRootNumber : ¬ zeroRootNumber.IsSelbergClass := fun h ↦ by
  have hn : ‖zeroRootNumber.rootNumber‖ = 1 := h.rootNumber_norm
  simp [zeroRootNumber] at hn

/-- A concrete `SelbergLFunction` with identically zero `funVal` (hence $\xi_F \equiv 0$). -/
def identicallyZero : SelbergLFunction := { one with funVal := fun _ ↦ 0 }

@[simp] theorem identicallyZero_funVal (s : ℂ) : identicallyZero.funVal s = 0 := (rfl)

@[simp] theorem identicallyZero_rawXiFunction (s : ℂ) : identicallyZero.rawXiFunction s = 0 := by
  simp [rawXiFunction_def, rawPhiFunction_def, identicallyZero]

@[simp] theorem identicallyZero_xiFunction (s : ℂ) : identicallyZero.xiFunction s = 0 := by
  rw [xiFunction_def, show identicallyZero.rawXiFunction = fun _ ↦ (0 : ℂ) from
    funext identicallyZero_rawXiFunction]
  exact desingularizedEval_const 0 s

/-- `identicallyZero` fails `IsSelbergClass` ($F(2) = 0$ violates `eulerProduct_eq`). -/
theorem not_isSelbergClass_identicallyZero : ¬ identicallyZero.IsSelbergClass := fun h ↦
  h.funVal_ne_zero_of_one_lt_re (s := 2) (by norm_num) (identicallyZero_funVal 2)

/-- `identicallyZero` fails `SelbergRiemannHypothesis` because $\xi_F(0) = 0$ with
$\mathrm{Re}(0) = 0$. -/
theorem not_selbergRiemannHypothesis_identicallyZero :
    ¬ identicallyZero.SelbergRiemannHypothesis := fun hrh ↦ by
  have hre : (0 : ℂ).re = 1 / 2 := hrh 0 (identicallyZero_xiFunction 0)
  norm_num at hre

/-- `identicallyZero` fails `HasZeroFreeRegion` ($F(2) = 0$ in every region). -/
theorem not_hasZeroFreeRegion_identicallyZero : ¬ identicallyZero.HasZeroFreeRegion := by
  rintro ⟨c, hc, hfree⟩
  have harg : (1 : ℝ) < identicallyZero.conductor + 1 + |(2 : ℂ).im| := by simp [identicallyZero]
  have hdiv : 0 ≤ c / Real.log (identicallyZero.conductor + 1 + |(2 : ℂ).im|) :=
    div_nonneg hc.le (Real.log_pos harg).le
  have hle : 1 - c / Real.log (identicallyZero.conductor + 1 + |(2 : ℂ).im|) ≤ (2 : ℂ).re := by
    have hre : (2 : ℂ).re = 2 := by norm_num
    linarith
  exact hfree 2 hle (by norm_num) (identicallyZero_funVal 2)

/-- `identicallyZero` fails `IsSmajlovicClass`. -/
theorem not_isSmajlovicClass_identicallyZero : ¬ identicallyZero.IsSmajlovicClass :=
  fun h ↦ not_isSelbergClass_identicallyZero h.isSelbergClass

open Classical in
/-- A concrete `SelbergLFunction` obtained from `one` by altering `funVal` at the isolated point
$s = 0$ (leaving `desingularizedEval` and `xiFunction` unchanged everywhere). -/
noncomputable def puncturedOne : SelbergLFunction :=
  { one with funVal := fun s ↦ if s = 0 then 0 else 1 }

/-- `puncturedOne` fails `IsSelbergClass` because `funVal` is discontinuous at $0 \ne 1$. -/
theorem not_isSelbergClass_puncturedOne : ¬ puncturedOne.IsSelbergClass := fun h ↦ by
  classical
  have hc : ContinuousAt puncturedOne.funVal 0 :=
    h.continuousAt_funVal_of_ne_one (by norm_num)
  have hev : puncturedOne.funVal =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    simp [puncturedOne, hz0]
  have h1 : desingularizedEval puncturedOne.funVal 0 = 1 :=
    desingularizedEval_eq_of_eventuallyEq_continuousAt hev continuousAt_const
  have h0 : desingularizedEval puncturedOne.funVal 0 = 0 := by
    rw [desingularizedEval_eq_of_continuousAt hc]
    simp [puncturedOne]
  exact zero_ne_one (h0.symm.trans h1)

/-- Non-vacuity witness: `IsSelbergClass` admits a nontrivial degree-$1$ element (`riemannZeta`). -/
theorem exists_isSelbergClass_degree_one :
    ∃ F : SelbergLFunction, F.IsSelbergClass ∧ F.degree = 1 :=
  ⟨riemannZeta, isSelbergClass_riemannZeta, riemannZeta_degree⟩

/-- Non-tautology witness: some `SelbergLFunction` fails `IsSelbergClass`. -/
theorem exists_not_isSelbergClass : ∃ F : SelbergLFunction, ¬ F.IsSelbergClass :=
  ⟨zeroConductor, not_isSelbergClass_zeroConductor⟩

/-- Non-tautology witness: some `SelbergLFunction` fails `SelbergRiemannHypothesis`. -/
theorem exists_not_selbergRiemannHypothesis :
    ∃ F : SelbergLFunction, ¬ F.SelbergRiemannHypothesis :=
  ⟨identicallyZero, not_selbergRiemannHypothesis_identicallyZero⟩

/-- Non-tautology witness: some `SelbergLFunction` fails `HasZeroFreeRegion`. -/
theorem exists_not_hasZeroFreeRegion : ∃ F : SelbergLFunction, ¬ F.HasZeroFreeRegion :=
  ⟨identicallyZero, not_hasZeroFreeRegion_identicallyZero⟩

/-- Non-tautology witness: some `SelbergLFunction` fails `IsSmajlovicClass`. -/
theorem exists_not_isSmajlovicClass : ∃ F : SelbergLFunction, ¬ F.IsSmajlovicClass :=
  ⟨identicallyZero, not_isSmajlovicClass_identicallyZero⟩

end SelbergLFunction

end SelbergClass
