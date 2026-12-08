module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import TauCeti.Analysis.Fourier.PhaseGroup
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp

/-!
# Fourier Multipliers, Differentiation, Embeddings, and Real Subspaces on `H^{s}(E, F)`

This module develops bounded `L^∞` Fourier multipliers, unitary dispersive phase propagators,
directional and 1D differentiation, continuous `C₀` / `L^∞` Sobolev embeddings, log-convexity
interpolation, and real-valued subspaces on `H^{s}(E, F)`.

## Main declarations

* `BesselPotentialSpace.fourier_toLp_inclusion`, `BesselPotentialSpace.fourierMultiplierCLM`,
  `BesselPotentialSpace.phasePropagator`: bounded `L^∞` Fourier multipliers and unitary phase
  propagators on `H^{s}(E, F)`.
* `BesselPotentialSpace.derivCLM`, `BesselPotentialSpace.fourier_toLp_lineDerivCLM`:
  Fourier-side properties of `BesselPotentialSpace.besselLineDerivCLM` and 1D differentiation
  `H^{s} →L[ℂ] H^{s - 1}` with skew-symmetry in the `H^{s}` inner product.
* `BesselPotentialSpace.toLinftyCLM`, `BesselPotentialSpace.hasDerivAt_toZeroAtInftyCLM`,
  `BesselPotentialSpace.norm_inclusion_le_rpow_interpolate`, `BesselPotentialSpace.IsRealValued`:
  Sobolev `L^∞` embedding (via `BesselPotentialSpace.toZeroAtInftyCLM`), classical derivative
  compatibility (`s > 3/2`), log-convexity interpolation, and real-valued subspace with
  positive/negative `[Nontrivial]` witnesses.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology ContinuousLinearMap
open scoped ENNReal SchwartzMap BesselPotentialSpace ComplexInnerProductSpace ZeroAtInfty
  LineDeriv RealInnerProductSpace

namespace BesselPotentialSpace

/-! ### 1. `L^∞` Fourier Multipliers and Phase Propagators on `H^{s}(E, F)` -/

section MultipliersAndPropagators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- For `0 ≤ s`, the tempered distribution of the `L²` inclusion `inclusion hs u` agrees with
`u.toDistr`. -/
theorem toDistr_toLp_inclusion {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, F)) :
    ((inclusion hs u).toLp : 𝓢'(E, F)) = u.toDistr := by
  have h1 := toDistr_toLpₗᵢ_zero_symm_apply (E := E) (F := F) (inclusion hs u).toLp
  have h2 : (toLpₗᵢ E F 0 2).symm (inclusion hs u).toLp = inclusion hs u := by
    rw [← toLpₗᵢ_apply]; exact (toLpₗᵢ E F 0 2).symm_apply_apply _
  rw [h2, toDistr_inclusion] at h1; exact h1.symm

private theorem lp_smul_comm (m₁ m₂ : Lp ℂ ∞ (volume : Measure E)) :
    (m₁ • m₂ : Lp ℂ ∞ (volume : Measure E)) = (m₂ • m₁ : Lp ℂ ∞ (volume : Measure E)) :=
  Lp.ext <| by
    filter_upwards [Lp.coeFn_lpSMul (r := ∞) m₁ m₂, Lp.coeFn_lpSMul (r := ∞) m₂ m₁] with ξ h₁ h₂
    rw [h₁, h₂, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, mul_comm]

private theorem memLp_besselShift {t : ℝ} (ht : t ≤ 0) :
    MemLp (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) ∞ (volume : Measure E) :=
  memLp_top_of_bound (Complex.continuous_ofReal.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (t / 2)).1.continuous).aestronglyMeasurable
    1 (.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith))

private theorem toLp_inclusion_eq_fourierMultiplierCLM {r s : ℝ} (h : r ≤ s) (u : H^{s}(E, F)) :
    (inclusion h u).toLp =
      Lp.fourierMultiplierCLM F ((memLp_besselShift (E := E) (sub_nonpos.2 h)).toLp _) u.toLp := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := F)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  rw [← Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp (by fun_prop)
      (memLp_besselShift (E := E) (sub_nonpos.2 h)),
    ← u.bessel_toDistr_eq_toLp, ← (inclusion h u).bessel_toDistr_eq_toLp, toDistr_inclusion]
  change besselPotential E F r u.toDistr =
    besselPotential E F (r - s) (besselPotential E F s u.toDistr)
  rw [besselPotential_besselPotential_apply, add_sub_cancel]

/-- On the Fourier side, `inclusion h u` multiplies `𝓕 u.toLp` by
`(1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2)`. -/
theorem fourier_toLp_inclusion {r s : ℝ} (h : r ≤ s) (u : H^{s}(E, F)) :
    (𝓕 (inclusion h u).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) •
        (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  rw [toLp_inclusion_eq_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2)
      ((memLp_besselShift (E := E) (sub_nonpos.2 h)).toLp _) (𝓕 u.toLp),
    (memLp_besselShift (E := E) (sub_nonpos.2 h)).coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂]

/-- The **Fourier multiplier** on `H^{s}(E, F)` with symbol `m ∈ L^∞(E)`. -/
def fourierMultiplierCLM (s : ℝ) (m : Lp ℂ ∞ (volume : Measure E)) :
    H^{s}(E, F) →L[ℂ] H^{s}(E, F) :=
  ((toLpₗᵢ E F s 2).symm.toContinuousLinearEquiv : Lp F 2 (volume : Measure E) →L[ℂ] H^{s}(E, F)) ∘L
    Lp.fourierMultiplierCLM F m ∘L
    ((toLpₗᵢ E F s 2).toContinuousLinearEquiv : H^{s}(E, F) →L[ℂ] Lp F 2 (volume : Measure E))

/-- Defining factorization of `BesselPotentialSpace.fourierMultiplierCLM`. -/
theorem fourierMultiplierCLM_def (s : ℝ) (m : Lp ℂ ∞ (volume : Measure E)) :
    fourierMultiplierCLM (F := F) s m =
      ((toLpₗᵢ E F s 2).symm.toContinuousLinearEquiv :
          Lp F 2 (volume : Measure E) →L[ℂ] H^{s}(E, F)) ∘L
        Lp.fourierMultiplierCLM F m ∘L
        ((toLpₗᵢ E F s 2).toContinuousLinearEquiv :
          H^{s}(E, F) →L[ℂ] Lp F 2 (volume : Measure E)) := by rfl

@[simp, grind =] theorem toLp_fourierMultiplierCLM (s : ℝ) (m : Lp ℂ ∞ (volume : Measure E))
    (u : H^{s}(E, F)) : (fourierMultiplierCLM s m u).toLp = Lp.fourierMultiplierCLM F m u.toLp := by
  rw [← toLpₗᵢ_apply, fourierMultiplierCLM]; simp

/-- On the Fourier side, `fourierMultiplierCLM s m u` multiplies `𝓕 u.toLp` by `m`. -/
theorem fourier_toLp_fourierMultiplierCLM (s : ℝ) (m : Lp ℂ ∞ (volume : Measure E))
    (u : H^{s}(E, F)) :
    𝓕 (fourierMultiplierCLM s m u).toLp = (m • 𝓕 u.toLp : Lp F 2 (volume : Measure E)) := by
  rw [toLp_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM]

theorem norm_fourierMultiplierCLM_apply_le (s : ℝ) (m : Lp ℂ ∞ (volume : Measure E))
    (u : H^{s}(E, F)) : ‖fourierMultiplierCLM s m u‖ ≤ ‖m‖ * ‖u‖ := by
  rw [← norm_toLp_eq, toLp_fourierMultiplierCLM, ← norm_toLp_eq u]
  exact Lp.norm_fourierMultiplierCLM_apply_le m u.toLp

/-- Operator norm bound for `fourierMultiplierCLM`: `‖T_m‖ ≤ ‖m‖_∞`. -/
theorem norm_fourierMultiplierCLM_le (s : ℝ) (m : Lp ℂ ∞ (volume : Measure E)) :
    ‖fourierMultiplierCLM (F := F) s m‖ ≤ ‖m‖ :=
  opNorm_le_bound _ (norm_nonneg m) (norm_fourierMultiplierCLM_apply_le s m)

@[simp] theorem fourierMultiplierCLM_zero (s : ℝ) :
    fourierMultiplierCLM (F := F) s (0 : Lp ℂ ∞ (volume : Measure E)) = 0 := by
  ext1 u; exact injective_toLp E F s 2 (by simp)

theorem fourierMultiplierCLM_add (s : ℝ) (m₁ m₂ : Lp ℂ ∞ (volume : Measure E)) :
    fourierMultiplierCLM (F := F) s (m₁ + m₂) =
      fourierMultiplierCLM s m₁ + fourierMultiplierCLM s m₂ := by
  ext1 u; exact injective_toLp E F s 2 (by simp [Lp.fourierMultiplierCLM_add])

theorem fourierMultiplierCLM_smul (s : ℝ) (c : ℂ) (m : Lp ℂ ∞ (volume : Measure E)) :
    fourierMultiplierCLM (F := F) s (c • m) = c • fourierMultiplierCLM s m := by
  ext1 u; exact injective_toLp E F s 2 (by simp [Lp.fourierMultiplierCLM_smul])

theorem fourierMultiplierCLM_of_ae_eq_const (s : ℝ) {m : Lp ℂ ∞ (volume : Measure E)} {c : ℂ}
    (hm : m =ᵐ[volume] fun _ ↦ c) :
    fourierMultiplierCLM (F := F) s m = c • ContinuousLinearMap.id ℂ H^{s}(E, F) := by
  ext1 u; exact injective_toLp E F s 2 (by simp [Lp.fourierMultiplierCLM_of_ae_eq_const hm])

/-- Composition of Fourier multipliers on `H^{s}(E, F)` multiplies their symbols. -/
theorem fourierMultiplierCLM_compL (s : ℝ) (m₁ m₂ : Lp ℂ ∞ (volume : Measure E)) :
    fourierMultiplierCLM (F := F) s m₁ ∘L fourierMultiplierCLM s m₂ =
      fourierMultiplierCLM s (m₁ • m₂ : Lp ℂ ∞ (volume : Measure E)) := by
  ext1 u; exact injective_toLp E F s 2 <| by
    simp only [comp_apply, toLp_fourierMultiplierCLM]
    exact Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply m₁ m₂ u.toLp

theorem fourierMultiplierCLM_comm (s : ℝ) (m₁ m₂ : Lp ℂ ∞ (volume : Measure E)) :
    fourierMultiplierCLM (F := F) s m₁ ∘L fourierMultiplierCLM s m₂ =
      fourierMultiplierCLM s m₂ ∘L fourierMultiplierCLM s m₁ := by
  rw [fourierMultiplierCLM_compL, fourierMultiplierCLM_compL, lp_smul_comm]

/-- The Hilbert-space adjoint of `fourierMultiplierCLM s m` is `fourierMultiplierCLM s (star m)`. -/
theorem adjoint_fourierMultiplierCLM (s : ℝ) (m : Lp ℂ ∞ (volume : Measure E)) :
    ContinuousLinearMap.adjoint (fourierMultiplierCLM (F := F) s m) =
      fourierMultiplierCLM s (star m) := by
  refine ((eq_adjoint_iff _ _).2 fun u v ↦ ?_).symm
  change inner ℂ (fourierMultiplierCLM s (star m) u).toLp v.toLp =
    inner ℂ u.toLp (fourierMultiplierCLM s m v).toLp
  rw [toLp_fourierMultiplierCLM, toLp_fourierMultiplierCLM, ← Lp.adjoint_fourierMultiplierCLM,
    ContinuousLinearMap.adjoint_inner_left]

/-- `L^∞` Fourier multipliers commute with Sobolev inclusions `H^{s} ↪ H^{r}` (`r ≤ s`). -/
theorem inclusion_fourierMultiplierCLM {r s : ℝ} (h : r ≤ s) (m : Lp ℂ ∞ (volume : Measure E))
    (u : H^{s}(E, F)) :
    inclusion h (fourierMultiplierCLM s m u) = fourierMultiplierCLM r m (inclusion h u) := by
  refine injective_toLp E F r 2 ?_
  rw [toLp_inclusion_eq_fourierMultiplierCLM, toLp_fourierMultiplierCLM, toLp_fourierMultiplierCLM,
    toLp_inclusion_eq_fourierMultiplierCLM, Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply, lp_smul_comm]

theorem toDistr_fourierMultiplierCLM_of_nonneg {s : ℝ} (hs : 0 ≤ s)
    (m : Lp ℂ ∞ (volume : Measure E)) (u : H^{s}(E, F)) :
    (fourierMultiplierCLM s m u).toDistr =
      ((fourierMultiplierCLM 0 m (inclusion hs u)).toLp : 𝓢'(E, F)) := by
  rw [← toDistr_toLp_inclusion hs (fourierMultiplierCLM s m u), inclusion_fourierMultiplierCLM]

/-- For a bounded temperate-growth symbol `g`, `fourierMultiplierCLM s` agrees on tempered
distributions with `TemperedDistribution.fourierMultiplierCLM F g`. -/
theorem toDistr_fourierMultiplierCLM_of_hasTemperateGrowth {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (hg' : MemLp g ∞ (volume : Measure E)) (s : ℝ) (u : H^{s}(E, F)) :
    (fourierMultiplierCLM s (hg'.toLp g) u).toDistr =
      TemperedDistribution.fourierMultiplierCLM F g u.toDistr := by
  have hb : besselPotential E F s (fourierMultiplierCLM s (hg'.toLp g) u).toDistr =
      besselPotential E F s (TemperedDistribution.fourierMultiplierCLM F g u.toDistr) := by
    rw [bessel_toDistr_eq_toLp, toLp_fourierMultiplierCLM,
      ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp hg hg', ← u.bessel_toDistr_eq_toLp]
    simp only [besselPotential]
    rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) hg,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hg (by fun_prop),
      mul_comm]
  simpa using congrArg (besselPotential E F (-s)) hb

/-- The **unitary phase propagator** `exp(i t ω(D))` on `H^{s}(E, F)` for `ω : C(E, ℝ)`. -/
def phasePropagator (s : ℝ) (ω : C(E, ℝ)) (t : ℝ) : H^{s}(E, F) →L[ℂ] H^{s}(E, F) :=
  fourierMultiplierCLM s ((TauCeti.memLp_phaseSymbol ω t).toLp _)

/-- Defining formula for `BesselPotentialSpace.phasePropagator`. -/
theorem phasePropagator_def (s : ℝ) (ω : C(E, ℝ)) (t : ℝ) :
    phasePropagator (F := F) s ω t =
      fourierMultiplierCLM s ((TauCeti.memLp_phaseSymbol ω t).toLp _) := by rfl

@[simp, grind =] theorem toLp_phasePropagator (s : ℝ) (ω : C(E, ℝ)) (t : ℝ) (u : H^{s}(E, F)) :
    (phasePropagator s ω t u).toLp = TauCeti.phasePropagator F ω t u.toLp := by
  rw [phasePropagator_def, toLp_fourierMultiplierCLM, TauCeti.phasePropagator_def]

@[simp] theorem norm_phasePropagator_apply (s : ℝ) (ω : C(E, ℝ)) (t : ℝ) (u : H^{s}(E, F)) :
    ‖phasePropagator s ω t u‖ = ‖u‖ := by
  rw [← norm_toLp_eq, toLp_phasePropagator, TauCeti.norm_phasePropagator_apply, norm_toLp_eq]

@[simp] theorem phasePropagator_zero (s : ℝ) (ω : C(E, ℝ)) :
    phasePropagator (F := F) s ω 0 = ContinuousLinearMap.id ℂ H^{s}(E, F) := by
  ext1 u; refine injective_toLp E F s 2 ?_
  rw [toLp_phasePropagator, TauCeti.phasePropagator_zero]; rfl

/-- Group law `exp(i (t₁ + t₂) ω(D)) = exp(i t₁ ω(D)) ∘ exp(i t₂ ω(D))` on `H^{s}(E, F)`. -/
theorem phasePropagator_add (s : ℝ) (ω : C(E, ℝ)) (t₁ t₂ : ℝ) :
    phasePropagator (F := F) s ω (t₁ + t₂) =
      phasePropagator s ω t₁ ∘L phasePropagator s ω t₂ := by
  ext1 u; exact injective_toLp E F s 2 <| by
    simp only [comp_apply, toLp_phasePropagator, TauCeti.phasePropagator_add_apply]

@[simp] theorem phasePropagator_neg_apply_phasePropagator_apply (s : ℝ) (ω : C(E, ℝ)) (t : ℝ)
    (u : H^{s}(E, F)) : phasePropagator s ω (-t) (phasePropagator s ω t u) = u :=
  injective_toLp E F s 2 (by simp)

@[simp] theorem phasePropagator_apply_phasePropagator_neg_apply (s : ℝ) (ω : C(E, ℝ)) (t : ℝ)
    (u : H^{s}(E, F)) : phasePropagator s ω t (phasePropagator s ω (-t) u) = u :=
  injective_toLp E F s 2 (by simp)

/-- Strong continuity: `t ↦ phasePropagator s ω t u` is continuous in `H^{s}(E, F)`. -/
theorem continuous_phasePropagator_apply (s : ℝ) (ω : C(E, ℝ)) (u : H^{s}(E, F)) :
    Continuous fun t ↦ phasePropagator s ω t u := by
  have heq : (fun t ↦ phasePropagator s ω t u) =
      (toLpₗᵢ E F s 2).symm ∘ fun t ↦ TauCeti.phasePropagator F ω t u.toLp :=
    funext fun t ↦ injective_toLp E F s 2 (by
      rw [toLp_phasePropagator, Function.comp_apply, ← toLpₗᵢ_apply ((toLpₗᵢ E F s 2).symm _),
        LinearIsometryEquiv.apply_symm_apply])
  rw [heq]
  exact (toLpₗᵢ E F s 2).symm.continuous.comp (TauCeti.continuous_phasePropagator_apply ω u.toLp)

theorem inclusion_phasePropagator {r s : ℝ} (h : r ≤ s) (ω : C(E, ℝ)) (t : ℝ) (u : H^{s}(E, F)) :
    inclusion h (phasePropagator s ω t u) = phasePropagator r ω t (inclusion h u) :=
  inclusion_fourierMultiplierCLM h _ u

theorem phasePropagator_comp_fourierMultiplierCLM (s : ℝ) (ω : C(E, ℝ)) (t : ℝ)
    (m : Lp ℂ ∞ (volume : Measure E)) :
    phasePropagator (F := F) s ω t ∘L fourierMultiplierCLM s m =
      fourierMultiplierCLM s m ∘L phasePropagator s ω t := fourierMultiplierCLM_comm s _ m

end MultipliersAndPropagators

/-! ### 2. Differentiation, `C₀` / `L^∞` Embeddings, Interpolation, and Real-Valued Subspace -/

section Differentiation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private def lineDerivSymbol (v ξ : E) : ℂ :=
  (2 * Real.pi * Complex.I) * (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_lineDerivSymbol_le (v ξ : E) : ‖lineDerivSymbol v ξ‖ ≤ 2 * Real.pi * ‖v‖ := by
  have h1 : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) := by positivity
  have h2 : ‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ 1 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by positivity),
      ← div_eq_mul_inv, div_le_one (by positivity), ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  rw [lineDerivSymbol, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
  have hle : |inner ℝ ξ v| * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ ‖v‖ :=
    calc |inner ℝ ξ v| * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)
        ≤ (‖ξ‖ * ‖v‖) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) := by gcongr; exact abs_real_inner_le_norm ξ v
      _ = (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) * ‖v‖ := by ring
      _ ≤ 1 * ‖v‖ := by gcongr
      _ = ‖v‖ := one_mul _
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

private theorem memLp_lineDerivSymbol (v : E) :
    MemLp (lineDerivSymbol v) ∞ (volume : Measure E) :=
  memLp_top_of_bound (by unfold lineDerivSymbol; fun_prop :
    (lineDerivSymbol v).HasTemperateGrowth).1.continuous.aestronglyMeasurable
    (2 * Real.pi * ‖v‖) (.of_forall (norm_lineDerivSymbol_le v))

private theorem toLp_besselLineDerivCLM (s : ℝ) (v : E) (u : H^{s}(E, F)) :
    (besselLineDerivCLM s v u).toLp =
      Lp.fourierMultiplierCLM F ((memLp_lineDerivSymbol v).toLp _) u.toLp := by
  let w : H^{s - 1}(E, F) :=
    (toLpₗᵢ E F (s - 1) 2).symm
      (Lp.fourierMultiplierCLM F ((memLp_lineDerivSymbol v).toLp _) u.toLp)
  have hw_toLp : w.toLp = Lp.fourierMultiplierCLM F ((memLp_lineDerivSymbol v).toLp _) u.toLp := by
    rw [← toLpₗᵢ_apply]; simp [w]
  have htg : (lineDerivSymbol v).HasTemperateGrowth := by unfold lineDerivSymbol; fun_prop
  have hb : besselPotential E F (s - 1) w.toDistr =
      besselPotential E F (s - 1) (∂_{v} u.toDistr) := by
    rw [bessel_toDistr_eq_toLp, hw_toLp,
      ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp htg (memLp_lineDerivSymbol v),
      ← u.bessel_toDistr_eq_toLp, show besselPotential E F (s - 1) (∂_{v} u.toDistr) =
        besselPotential E F s (besselPotential E F (-1) (∂_{v} u.toDistr)) by
        rw [besselPotential_besselPotential_apply, neg_add_eq_sub],
      besselPotential_neg_one_lineDerivOp_eq, map_smul]
    have hcomm : besselPotential E F s
        (TemperedDistribution.fourierMultiplierCLM F
          (fun x : E ↦ (((inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) u.toDistr) =
        TemperedDistribution.fourierMultiplierCLM F
          (fun x : E ↦ (((inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)))
          (besselPotential E F s u.toDistr) := by
      simp only [besselPotential]
      rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop)
        (by fun_prop),
        TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop)
        (by fun_prop), mul_comm]
    rw [hcomm, TemperedDistribution.fourierMultiplierCLM_apply,
      TemperedDistribution.fourierMultiplierCLM_apply, ← FourierTransform.fourierInv_smul]
    congr 1; ext ψ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, smul_apply,
      TemperedDistribution.smulLeftCLM_apply_apply, ← map_smul]
    congr 1; ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), lineDerivSymbol, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_assoc]
  have hEq : besselLineDerivCLM s v u = w := ext <| by
    rw [toDistr_besselLineDerivCLM]
    simpa using (congrArg (besselPotential E F (-(s - 1))) hb).symm
  rw [hEq, hw_toLp]

/-- Characterization of `besselLineDerivCLM` via `MemSobolev.lineDerivOp`. -/
theorem lineDerivCLM_def (s : ℝ) (v : E) (u : H^{s}(E, F)) :
    besselLineDerivCLM s v u = (u.memSobolev_toDistr.lineDerivOp (m := v)).toBesselPotentialSpace :=
  ext (by rw [toDistr_besselLineDerivCLM, MemSobolev.toBesselPotentialSpace_toDistr])

theorem norm_lineDerivCLM_apply_le (s : ℝ) (v : E) (u : H^{s}(E, F)) :
    ‖besselLineDerivCLM s v u‖ ≤ 2 * Real.pi * ‖v‖ * ‖u‖ :=
  (besselLineDerivCLM s v).le_of_opNorm_le (norm_besselLineDerivCLM_le s v) u

/-- Operator norm bound for `besselLineDerivCLM`: `‖besselLineDerivCLM s v‖ ≤ 2 * π * ‖v‖`. -/
theorem norm_lineDerivCLM_le (s : ℝ) (v : E) :
    ‖besselLineDerivCLM (E := E) (F := F) s v‖ ≤ 2 * Real.pi * ‖v‖ :=
  norm_besselLineDerivCLM_le s v

/-- On the Fourier side, `besselLineDerivCLM s v u` multiplies `𝓕 u.toLp` by
`2π i ⟪ξ, v⟫ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2)`. -/
theorem fourier_toLp_lineDerivCLM (s : ℝ) (v : E) (u : H^{s}(E, F)) :
    (𝓕 (besselLineDerivCLM s v u).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ ((2 * Real.pi * Complex.I) *
          (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) •
          (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  rw [toLp_besselLineDerivCLM, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_lineDerivSymbol v).toLp _) (𝓕 u.toLp),
    (memLp_lineDerivSymbol v).coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂]; rfl

theorem lineDerivCLM_fourierMultiplierCLM (s : ℝ) (v : E) (m : Lp ℂ ∞ (volume : Measure E))
    (u : H^{s}(E, F)) :
    besselLineDerivCLM s v (fourierMultiplierCLM s m u) =
      fourierMultiplierCLM (s - 1) m (besselLineDerivCLM s v u) := by
  refine injective_toLp E F (s - 1) 2 ?_
  rw [toLp_besselLineDerivCLM, toLp_fourierMultiplierCLM, toLp_fourierMultiplierCLM,
    toLp_besselLineDerivCLM, Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply, lp_smul_comm]

theorem lineDerivCLM_phasePropagator (s : ℝ) (v : E) (ω : C(E, ℝ)) (t : ℝ) (u : H^{s}(E, F)) :
    besselLineDerivCLM s v (phasePropagator s ω t u) =
      phasePropagator (s - 1) ω t (besselLineDerivCLM s v u) :=
  lineDerivCLM_fourierMultiplierCLM s v _ u

theorem inclusion_lineDerivCLM {r s : ℝ} (h : r ≤ s) (v : E) (u : H^{s}(E, F)) :
    inclusion (sub_le_sub_right h 1) (besselLineDerivCLM s v u) =
      besselLineDerivCLM r v (inclusion h u) :=
  ext (by simp)

/-- **One-dimensional differentiation** `∂_x : H^{s}(ℝ, F) →L[ℂ] H^{s - 1}(ℝ, F)`. -/
def derivCLM (s : ℝ) : H^{s}(ℝ, F) →L[ℂ] H^{s - 1}(ℝ, F) := besselLineDerivCLM s (1 : ℝ)

/-- Defining specialization of `BesselPotentialSpace.derivCLM`. -/
theorem derivCLM_def (s : ℝ) : derivCLM (F := F) s = besselLineDerivCLM s (1 : ℝ) := by rfl

@[simp, grind =] theorem toDistr_derivCLM (s : ℝ) (u : H^{s}(ℝ, F)) :
    (derivCLM s u).toDistr = ∂_{(1 : ℝ)} u.toDistr := toDistr_besselLineDerivCLM s (1 : ℝ) u

theorem norm_derivCLM_le (s : ℝ) : ‖derivCLM (F := F) s‖ ≤ 2 * Real.pi := by
  simpa [derivCLM_def] using norm_lineDerivCLM_le (E := ℝ) (F := F) s (1 : ℝ)

theorem norm_derivCLM_apply_le (s : ℝ) (u : H^{s}(ℝ, F)) : ‖derivCLM s u‖ ≤ 2 * Real.pi * ‖u‖ :=
  (derivCLM s).le_of_opNorm_le (norm_derivCLM_le s) u

/-- On the Fourier side, `derivCLM s u` multiplies `𝓕 u.toLp` by
`2π i ξ (1 + ξ ^ 2) ^ (-1 / 2)`. -/
theorem fourier_toLp_derivCLM (s : ℝ) (u : H^{s}(ℝ, F)) :
    (𝓕 (derivCLM s u).toLp : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((2 * Real.pi * Complex.I) * (((ξ * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) •
          (𝓕 u.toLp : Lp F 2 (volume : Measure ℝ)) ξ := by
  filter_upwards [fourier_toLp_lineDerivCLM s (1 : ℝ) u] with ξ hξ
  simpa [derivCLM_def, Real.norm_eq_abs, sq_abs] using hξ

theorem derivCLM_fourierMultiplierCLM (s : ℝ) (m : Lp ℂ ∞ (volume : Measure ℝ)) (u : H^{s}(ℝ, F)) :
    derivCLM s (fourierMultiplierCLM s m u) = fourierMultiplierCLM (s - 1) m (derivCLM s u) :=
  lineDerivCLM_fourierMultiplierCLM s (1 : ℝ) m u

theorem derivCLM_phasePropagator (s : ℝ) (ω : C(ℝ, ℝ)) (t : ℝ) (u : H^{s}(ℝ, F)) :
    derivCLM s (phasePropagator s ω t u) = phasePropagator (s - 1) ω t (derivCLM s u) :=
  lineDerivCLM_phasePropagator s (1 : ℝ) ω t u

theorem inclusion_derivCLM {r s : ℝ} (h : r ≤ s) (u : H^{s}(ℝ, F)) :
    inclusion (sub_le_sub_right h 1) (derivCLM s u) = derivCLM r (inclusion h u) :=
  inclusion_lineDerivCLM h (1 : ℝ) u

private theorem re_inner_eq_zero_of_fourier_pure_imag {r : ℝ} {u v : H^{r}(ℝ, F)}
    {f : ℝ → F} {a b : ℝ → ℝ}
    (hu : (𝓕 u.toLp : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume] fun ξ ↦ ((a ξ : ℂ) * Complex.I) • f ξ)
    (hv : (𝓕 v.toLp : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume] fun ξ ↦ (b ξ : ℂ) • f ξ) :
    Complex.re (inner ℂ u v) = 0 := by
  have hinner : inner ℂ u v = inner ℂ (𝓕 u.toLp) (𝓕 v.toLp) := by
    change inner ℂ u.toLp v.toLp = _; exact (Lp.inner_fourier_eq u.toLp v.toLp).symm
  rw [hinner, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝓕 u.toLp) (𝓕 v.toLp))]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu, hv] with ξ h₁ h₂
  rw [h₁, h₂, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.reCLM_apply,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  change ((a ξ : ℂ) * -Complex.I * ((b ξ : ℂ) * ((‖f ξ‖ : ℂ) ^ 2))).re = 0
  rw [show (a ξ : ℂ) * -Complex.I * ((b ξ : ℂ) * ((‖f ξ‖ : ℂ) ^ 2)) =
      -(((a ξ * b ξ * ‖f ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.neg_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, neg_zero]

/-- **Skew-symmetry of `∂_x` in the `H^{s}` inner product**: `Re ⟪∂_x u, u⟫_{H^s} = 0`. -/
theorem re_inner_derivCLM_eq_zero (s : ℝ) (u : H^{s + 1}(ℝ, F)) :
    Complex.re (inner ℂ (derivCLM (s + 1) u) (inclusion (by linarith) u)) = 0 :=
  re_inner_eq_zero_of_fourier_pure_imag
    (f := fun ξ ↦ (𝓕 u.toLp : Lp F 2 (volume : Measure ℝ)) ξ)
    (a := fun ξ ↦ 2 * Real.pi * (ξ * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ)))
    (b := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((s + 1 - 1 - (s + 1)) / 2))
    (by
      filter_upwards [fourier_toLp_derivCLM (s + 1) u] with ξ hξ
      rw [hξ]; congr 1; push_cast; ring)
    (fourier_toLp_inclusion (r := s + 1 - 1) (s := s + 1) (by linarith) u)

/-- **Skew-symmetry of `i ∂_x²` in the `H^{s}` inner product**: `Re ⟪i ∂_x² u, u⟫_{H^s} = 0`. -/
theorem re_inner_I_smul_derivCLM_derivCLM_eq_zero (s : ℝ) (u : H^{s + 2}(ℝ, F)) :
    Complex.re (inner ℂ (Complex.I • derivCLM (s + 2 - 1) (derivCLM (s + 2) u))
      (inclusion (by linarith) u)) = 0 :=
  re_inner_eq_zero_of_fourier_pure_imag
    (f := fun ξ ↦ (𝓕 u.toLp : Lp F 2 (volume : Measure ℝ)) ξ)
    (a := fun ξ ↦ -(2 * Real.pi * (ξ * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ))) ^ 2)
    (b := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((s + 2 - 1 - 1 - (s + 2)) / 2))
    (by
      rw [toLp_smul, FourierTransform.fourier_smul]
      filter_upwards [Lp.coeFn_smul Complex.I (𝓕 (derivCLM (s + 2 - 1) (derivCLM (s + 2) u)).toLp),
        fourier_toLp_derivCLM (s + 2 - 1) (derivCLM (s + 2) u),
        fourier_toLp_derivCLM (s + 2) u] with ξ hsm h₁ h₂
      rw [hsm, Pi.smul_apply, h₁, h₂, smul_smul, smul_smul]; congr 1
      set b : ℝ := ξ * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ)
      simp only [Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination (4 * (Real.pi : ℂ) ^ 2 * (b : ℂ) ^ 2 * Complex.I) * Complex.I_sq)
    (fourier_toLp_inclusion (r := s + 2 - 1 - 1) (s := s + 2) (by linarith) u)

end Differentiation

section EmbeddingsAndInterpolation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem nonneg_of_finrank_lt_two_mul {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    0 ≤ s := by have := (Module.finrank ℝ E).cast_nonneg (α := ℝ); linarith

/-- The `L²` part of `inclusion hs0 u` agrees a.e. with `toZeroAtInftyCLM hs u`. -/
theorem inclusion_toLp_ae_eq_toZeroAtInftyCLM {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (hs0 : 0 ≤ s) (u : H^{s}(E, F)) :
    (inclusion hs0 u).toLp =ᵐ[volume] toZeroAtInftyCLM hs u :=
  ae_eq_toZeroAtInftyCLM hs u

@[simp] theorem toZeroAtInftyCLM_inclusion {r s : ℝ} (hr : (Module.finrank ℝ E : ℝ) < 2 * r)
    (hrs : r ≤ s) (u : H^{s}(E, F)) :
    toZeroAtInftyCLM hr (inclusion hrs u) =
      toZeroAtInftyCLM (lt_of_lt_of_le hr (by linarith)) u := by
  rw [toZeroAtInftyCLM_eq_iff, inclusion_inclusion]
  exact ae_eq_toZeroAtInftyCLM _ u

/-- **Sobolev embedding `H^{s}(E, F) →L[ℂ] L^∞(E, F)`** for `dim E < 2 * s`. -/
def toLinftyCLM {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    H^{s}(E, F) →L[ℂ] Lp F ∞ (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun u := ((toZeroAtInftyCLM hs u).toBCF.memLp_top (μ := volume)).toLp _
      map_add' u v := Lp.ext <| by
        filter_upwards [((toZeroAtInftyCLM hs (u + v)).toBCF.memLp_top (μ := volume)).coeFn_toLp,
          Lp.coeFn_add (((toZeroAtInftyCLM hs u).toBCF.memLp_top (μ := volume)).toLp _)
            (((toZeroAtInftyCLM hs v).toBCF.memLp_top (μ := volume)).toLp _),
          ((toZeroAtInftyCLM hs u).toBCF.memLp_top (μ := volume)).coeFn_toLp,
          ((toZeroAtInftyCLM hs v).toBCF.memLp_top (μ := volume)).coeFn_toLp] with x h₁ h₂ h₃ h₄
        rw [h₁, h₂, Pi.add_apply, h₃, h₄, map_add]; rfl
      map_smul' c u := Lp.ext <| by
        filter_upwards [((toZeroAtInftyCLM hs (c • u)).toBCF.memLp_top (μ := volume)).coeFn_toLp,
          Lp.coeFn_smul c (((toZeroAtInftyCLM hs u).toBCF.memLp_top (μ := volume)).toLp _),
          ((toZeroAtInftyCLM hs u).toBCF.memLp_top (μ := volume)).coeFn_toLp] with x h₁ h₂ h₃
        rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃, map_smul]; rfl }
    ‖toZeroAtInftyCLM (E := E) (F := F) hs‖ fun u ↦ by
      have hle : ‖((toZeroAtInftyCLM hs u).toBCF.memLp_top (μ := volume)).toLp _‖ ≤
          ‖toZeroAtInftyCLM hs u‖ := by
        rw [Lp.norm_toLp, eLpNorm_exponent_top
          ((toZeroAtInftyCLM hs u).toBCF.memLp_top (μ := volume)).aestronglyMeasurable]
        refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
          (eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ ?_))
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs u).toBCF x
      exact hle.trans ((toZeroAtInftyCLM hs).le_opNorm u)

/-- Almost-everywhere evaluation of `toLinftyCLM hs u` agrees with `toZeroAtInftyCLM hs u`. -/
theorem coeFn_toLinftyCLM {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : H^{s}(E, F)) :
    (toLinftyCLM hs u : E → F) =ᵐ[volume] (toZeroAtInftyCLM hs u : E → F) :=
  ((toZeroAtInftyCLM hs u).toBCF.memLp_top (μ := volume)).coeFn_toLp

theorem norm_toLinftyCLM_le_norm_toZeroAtInftyCLM {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : H^{s}(E, F)) :
    ‖toLinftyCLM hs u‖ ≤ ‖toZeroAtInftyCLM hs u‖ := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [coeFn_toLinftyCLM hs u] with x hx
  rw [hx, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs u).toBCF x

@[simp, grind =] theorem toTemperedDistribution_toLinftyCLM {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : H^{s}(E, F)) :
    ((toLinftyCLM hs u : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) = u.toDistr := by
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  rw [← toDistr_toLp_inclusion hs0 u]
  ext φ; rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLinftyCLM hs u,
    inclusion_toLp_ae_eq_toZeroAtInftyCLM hs hs0 u] with x h₁ h₂; rw [h₁, h₂]

@[simp] theorem toLinftyCLM_inclusion {r s : ℝ} (hr : (Module.finrank ℝ E : ℝ) < 2 * r)
    (hrs : r ≤ s) (u : H^{s}(E, F)) :
    toLinftyCLM hr (inclusion hrs u) =
      toLinftyCLM (lt_of_lt_of_le hr (by linarith)) u := Lp.ext <| by
  filter_upwards [coeFn_toLinftyCLM hr (inclusion hrs u),
    coeFn_toLinftyCLM (lt_of_lt_of_le hr (by linarith)) u] with x h₁ h₂
  rw [h₁, h₂, toZeroAtInftyCLM_inclusion]

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
private theorem tendstoUniformly_of_tendsto_zeroAtInfty {ι : Type*} {l : Filter ι}
    {f : ι → C₀(ℝ, F)} {g : C₀(ℝ, F)} (h : Tendsto f l (𝓝 g)) :
    TendstoUniformly (fun n x ↦ f n x) g l := by
  rw [Metric.tendsto_nhds] at h; rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [h ε hε] with n hn x
  have hpt : dist (g x) (f n x) ≤ dist g (f n) := by
    rw [dist_eq_norm, dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm (g - f n).toBCF x
  exact hpt.trans_lt (by rwa [dist_comm])

/-- **Compatibility of `derivCLM` with classical differentiation on `ℝ` (`s > 3/2`)**. -/
theorem hasDerivAt_toZeroAtInftyCLM {s : ℝ} (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s)
    (hs1 : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1)) (u : H^{s}(ℝ, F)) (x : ℝ) :
    HasDerivAt (toZeroAtInftyCLM hs u) (toZeroAtInftyCLM hs1 (derivCLM s u) x) x := by
  have hu_mem : u ∈ closure (Set.range (SchwartzMap.toBesselPotentialSpaceCLM (E := ℝ) (F := F)
      s (2 : ℝ≥0∞))) :=
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := F) (p := (2 : ℝ≥0∞)) s
      ENNReal.ofNat_ne_top).closure_range ▸ Set.mem_univ u
  obtain ⟨v, hv, hvu⟩ := mem_closure_iff_seq_limit.1 hu_mem
  choose φ hφ using hv
  have hφ_tendsto :
      Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (φ n)) atTop (𝓝 u) := by
    convert hvu using 2 with n; exact hφ n
  have h_unif_f : TendstoUniformly (fun n (y : ℝ) ↦ (φ n : ℝ → F) y)
      (toZeroAtInftyCLM hs u) atTop := by
    simpa [Function.comp_def, toZeroAtInftyCLM_toBesselPotentialSpaceCLM] using
      tendstoUniformly_of_tendsto_zeroAtInfty
        (((toZeroAtInftyCLM hs).continuous.tendsto u).comp hφ_tendsto)
  have hderiv_sch : ∀ n, derivCLM s (SchwartzMap.toBesselPotentialSpaceCLM s 2 (φ n)) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 (∂_{(1 : ℝ)} (φ n) : 𝓢(ℝ, F)) := fun n ↦
    ext (by simp [TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq])
  have h_unif_df : TendstoUniformly (fun n (y : ℝ) ↦ ((∂_{(1 : ℝ)} (φ n) : 𝓢(ℝ, F)) : ℝ → F) y)
      (toZeroAtInftyCLM hs1 (derivCLM s u)) atTop := by
    simpa [Function.comp_def, hderiv_sch, toZeroAtInftyCLM_toBesselPotentialSpaceCLM] using
      tendstoUniformly_of_tendsto_zeroAtInfty
        ((((toZeroAtInftyCLM hs1 ∘L derivCLM s).continuous).tendsto u).comp hφ_tendsto)
  refine hasDerivAt_of_tendstoUniformly h_unif_df (.of_forall fun n y ↦ ?_)
    (fun y ↦ h_unif_f.tendsto_at y) x
  simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv] using
    (((φ n).smooth 1).differentiable one_ne_zero y).hasFDerivAt.hasDerivAt

theorem differentiable_toZeroAtInftyCLM {s : ℝ} (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s)
    (hs1 : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1)) (u : H^{s}(ℝ, F)) :
    Differentiable ℝ (toZeroAtInftyCLM hs u) := fun x ↦
  (hasDerivAt_toZeroAtInftyCLM hs hs1 u x).differentiableAt

theorem deriv_toZeroAtInftyCLM {s : ℝ} (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s)
    (hs1 : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1)) (u : H^{s}(ℝ, F)) :
    deriv (toZeroAtInftyCLM hs u) = toZeroAtInftyCLM hs1 (derivCLM s u) :=
  funext fun x ↦ (hasDerivAt_toZeroAtInftyCLM hs hs1 u x).deriv

/-- **Sobolev log-convexity interpolation**: for `r ≤ s`, `α ∈ [0, 1]`, and
`θ = (1 - α) * r + α * s`, `‖inclusion hθs u‖ ≤ ‖inclusion hrs u‖ ^ (1 - α) * ‖u‖ ^ α`. -/
theorem norm_inclusion_le_rpow_interpolate {r θ s α : ℝ} (hrs : r ≤ s) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hθ : θ = (1 - α) * r + α * s) (hθs : θ ≤ s) (u : H^{s}(E, F)) :
    ‖inclusion hθs u‖ ≤ ‖inclusion hrs u‖ ^ (1 - α) * ‖u‖ ^ α := by
  rcases hα0.eq_or_lt with rfl | hα0_pos
  · have : θ = r := by linarith
    subst this; simp
  rcases hα1.eq_or_lt with rfl | hα1_lt
  · have : θ = s := by linarith
    subst this; simp
  have h1α : 0 < 1 - α := sub_pos.2 hα1_lt
  have hconj : (1 - α)⁻¹.HolderConjugate α⁻¹ :=
    Real.holderConjugate_iff.2 ⟨one_lt_inv_iff₀.2 ⟨h1α, by linarith⟩, by simp⟩
  have hnorm_sq : ∀ {t : ℝ} (ht : t ≤ s),
      (‖inclusion ht u‖ₑ : ℝ≥0∞) ^ (2 : ℝ) =
        ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (t - s)) *
          ‖(𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) := fun {t} ht ↦ by
    have h1 : ‖inclusion ht u‖ₑ =
        eLpNorm (𝓕 (inclusion ht u).toLp : Lp F 2 (volume : Measure E)) 2 volume := by
      rw [← ofReal_norm, ← norm_fourier_toLp_eq, ofReal_norm, MeasureTheory.Lp.eNorm_def]
    rw [h1, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
    refine lintegral_congr_ae ?_
    filter_upwards [fourier_toLp_inclusion ht u] with ξ hξ
    rw [hξ, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ _ two_ne_zero]
  let A : E → ℝ≥0∞ := fun ξ ↦
    (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r - s)) *
      ‖(𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)) ^ (1 - α)
  let B : E → ℝ≥0∞ := fun ξ ↦ (‖(𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)) ^ α
  have hA_meas : AEMeasurable A volume :=
    ((((by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun _ ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + _).ne').aemeasurable.ennreal_ofReal).mul
      ((Lp.aestronglyMeasurable (𝓕 u.toLp)).eNorm.pow_const 2)).pow_const _
  have hB_meas : AEMeasurable B volume :=
    ((Lp.aestronglyMeasurable (𝓕 u.toLp)).eNorm.pow_const 2).pow_const _
  have hHolder : (‖inclusion hθs u‖ₑ : ℝ≥0∞) ^ (2 : ℝ) ≤
      ((‖inclusion hrs u‖ₑ : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 - α) *
        ((‖u‖ₑ : ℝ≥0∞) ^ (2 : ℝ)) ^ α := by
    rw [hnorm_sq hθs, hnorm_sq hrs,
      show (‖u‖ₑ : ℝ≥0∞) ^ (2 : ℝ) =
        ∫⁻ ξ : E, ‖(𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) by
          simpa using hnorm_sq le_rfl]
    rw [show (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (θ - s)) *
        ‖(𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ)) = fun ξ ↦ A ξ * B ξ by
      funext ξ; dsimp only [A, B]
      rw [ENNReal.mul_rpow_of_nonneg _ _ h1α.le, mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ h1α.le hα0_pos.le, sub_add_cancel, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) h1α.le, ← Real.rpow_mul (by positivity)]
      congr 3; linarith]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hA_meas hB_meas).trans_eq ?_
    have hA_pow : (∫⁻ a, A a ^ (1 - α)⁻¹) =
        ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r - s)) *
          ‖(𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) :=
      lintegral_congr fun ξ ↦ by
        dsimp only [A]; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ h1α.ne', ENNReal.rpow_one]
    have hB_pow : (∫⁻ a, B a ^ α⁻¹) =
        ∫⁻ ξ, ‖(𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ (2 : ℝ) :=
      lintegral_congr fun ξ ↦ by
        dsimp only [B]; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα0_pos.ne', ENNReal.rpow_one]
    rw [hA_pow, hB_pow, one_div, inv_inv, one_div, inv_inv]
  have hreal : ‖inclusion hθs u‖ ^ (2 : ℝ) ≤ (‖inclusion hrs u‖ ^ (1 - α) * ‖u‖ ^ α) ^ (2 : ℝ) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    calc ENNReal.ofReal (‖inclusion hθs u‖ ^ (2 : ℝ))
        = (‖inclusion hθs u‖ₑ : ℝ≥0∞) ^ (2 : ℝ) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm]
      _ ≤ ((‖inclusion hrs u‖ₑ : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 - α) *
            ((‖u‖ₑ : ℝ≥0∞) ^ (2 : ℝ)) ^ α := hHolder
      _ = ENNReal.ofReal ((‖inclusion hrs u‖ ^ (1 - α) * ‖u‖ ^ α) ^ (2 : ℝ)) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
            ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h1α.le,
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0_pos.le,
            ofReal_norm, ofReal_norm, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            mul_comm (2 : ℝ), mul_comm (2 : ℝ)]
  rw [Real.rpow_two, Real.rpow_two] at hreal; exact le_of_sq_le_sq hreal (by positivity)

end EmbeddingsAndInterpolation

section RealValued

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Real-valued elements of `H^{s}(E)`**: `u ∈ H^{s}(E)` whose `L²` Fourier transform satisfies
conjugate symmetry `star (𝓕 u.toLp ξ) = 𝓕 u.toLp (-ξ)` a.e. -/
def IsRealValued {s : ℝ} (u : H^{s}(E)) : Prop :=
  ∀ᵐ ξ ∂(volume : Measure E),
    star ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ) =
      (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) (-ξ)

/-- Definitional unfolding of `BesselPotentialSpace.IsRealValued`. -/
theorem isRealValued_def {s : ℝ} (u : H^{s}(E)) :
    IsRealValued u =
      (∀ᵐ ξ ∂(volume : Measure E),
        star ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ) =
          (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) (-ξ)) := by rfl

@[grind =] theorem isRealValued_iff {s : ℝ} {u : H^{s}(E)} :
    IsRealValued u ↔
      ∀ᵐ ξ ∂(volume : Measure E),
        star ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ) =
          (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) (-ξ) := Iff.rfl

private theorem ae_comp_neg {α : Type*} {f g : E → α} (h : f =ᵐ[volume] g) :
    ∀ᵐ ξ ∂(volume : Measure E), f (-ξ) = g (-ξ) :=
  (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp h

private theorem continuous_star_L2 :
    Continuous (star : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E)) :=
  (Isometry.of_dist_eq fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]; congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub (star f) (star g), Lp.coeFn_star f, Lp.coeFn_star g,
      Lp.coeFn_sub f g] with x h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.sub_apply, Pi.sub_apply, h₂, h₃, Pi.star_apply, Pi.star_apply, ← star_sub,
      norm_star]).continuous

private theorem fourier_star_ae_eq_star_neg (g : Lp ℂ 2 (volume : Measure E)) :
    (𝓕 (star g) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ star ((𝓕 g : Lp ℂ 2 (volume : Measure E)) (-ξ)) := by
  let negL2 := Lp.compMeasurePreservingₗᵢ (p := (2 : ℝ≥0∞)) (E := ℂ) ℂ
    (fun x : E ↦ -x) (Measure.measurePreserving_neg volume)
  have hneg : ∀ h : Lp ℂ 2 (volume : Measure E), (negL2 h : E → ℂ) =ᵐ[volume] fun ξ ↦ h (-ξ) :=
    fun h ↦ Lp.coeFn_compMeasurePreserving h (Measure.measurePreserving_neg volume)
  have heq : 𝓕 (star g) = star (negL2 (𝓕 g)) := by
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) g
      (isClosed_eq ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp continuous_star_L2)
        (continuous_star_L2.comp (negL2.continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous)))
      fun φ ↦ ?_
    have hstar_sch : star ((SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ) =
        (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap).toLp 2 (volume : Measure E) :=
      Lp.ext <| by
        filter_upwards [Lp.coeFn_star (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
          (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap).coeFn_toLp 2 volume] with x h₁ h₂ h₃
        rw [SchwartzMap.toLpCLM_apply, h₁, Pi.star_apply, h₂, h₃]; rfl
    rw [hstar_sch, SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_fourier_eq,
      SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    filter_upwards [(𝓕 (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap)).coeFn_toLp 2 volume,
      Lp.coeFn_star (negL2 ((𝓕 φ).toLp 2 volume)), hneg ((𝓕 φ).toLp 2 volume),
      ae_comp_neg ((𝓕 φ).coeFn_toLp 2 volume)] with ξ h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.star_apply, h₃, h₄, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      Real.fourier_eq', Real.fourier_eq', Complex.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.postcompCLM_apply, smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, inner_neg_right, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    congr 2; push_cast; ring
  rw [heq]
  filter_upwards [Lp.coeFn_star (negL2 (𝓕 g)), hneg (𝓕 g)] with ξ h₁ h₂
  rw [h₁, Pi.star_apply, h₂]

@[simp] theorem isRealValued_zero {s : ℝ} : (0 : H^{s}(E)).IsRealValued := by
  rw [isRealValued_iff]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E),
    ae_comp_neg (Lp.coeFn_zero ℂ 2 (volume : Measure E))] with ξ h₁ h₂
  rw [toLp_zero, FourierTransform.fourier_zero, h₁, h₂]; simp

theorem IsRealValued.add {s : ℝ} {u v : H^{s}(E)} (hu : u.IsRealValued) (hv : v.IsRealValued) :
    (u + v).IsRealValued := by
  rw [isRealValued_iff] at hu hv ⊢
  filter_upwards [hu, hv, Lp.coeFn_add (𝓕 u.toLp) (𝓕 v.toLp),
    ae_comp_neg (Lp.coeFn_add (𝓕 u.toLp) (𝓕 v.toLp))] with ξ h₁ h₂ h₃ h₄
  rw [toLp_add, FourierTransform.fourier_add, h₃, Pi.add_apply, star_add, h₁, h₂, h₄, Pi.add_apply]

theorem IsRealValued.neg {s : ℝ} {u : H^{s}(E)} (hu : u.IsRealValued) : (-u).IsRealValued := by
  rw [isRealValued_iff] at hu ⊢
  filter_upwards [hu, Lp.coeFn_neg (𝓕 u.toLp),
    ae_comp_neg (Lp.coeFn_neg (𝓕 u.toLp))] with ξ h₁ h₂ h₃
  rw [toLp_neg, FourierTransform.fourier_neg, h₂, Pi.neg_apply, star_neg, h₁, h₃, Pi.neg_apply]

theorem IsRealValued.sub {s : ℝ} {u v : H^{s}(E)} (hu : u.IsRealValued) (hv : v.IsRealValued) :
    (u - v).IsRealValued := by simpa [sub_eq_add_neg] using hu.add hv.neg

theorem IsRealValued.smul_real {s : ℝ} {u : H^{s}(E)} (c : ℝ) (hu : u.IsRealValued) :
    ((c : ℂ) • u).IsRealValued := by
  rw [isRealValued_iff] at hu ⊢
  filter_upwards [hu, Lp.coeFn_smul (c : ℂ) (𝓕 u.toLp),
    ae_comp_neg (Lp.coeFn_smul (c : ℂ) (𝓕 u.toLp))] with ξ h₁ h₂ h₃
  rw [toLp_smul, FourierTransform.fourier_smul, h₂, Pi.smul_apply, smul_eq_mul, star_mul',
    show star (c : ℂ) = (c : ℂ) from Complex.conj_ofReal c, h₁, h₃, Pi.smul_apply, smul_eq_mul,
    mul_comm]

@[simp] theorem isRealValued_inclusion_iff {r s : ℝ} (h : r ≤ s) (u : H^{s}(E)) :
    (inclusion h u).IsRealValued ↔ u.IsRealValued := by
  rw [isRealValued_iff, isRealValued_iff]
  have h1 := fourier_toLp_inclusion h u
  refine ⟨fun hin ↦ ?_, fun hu ↦ ?_⟩
  · filter_upwards [hin, h1, ae_comp_neg h1] with ξ hξ hξ₁ hξ₂
    rw [hξ₁, hξ₂] at hξ
    simp only [smul_eq_mul, norm_neg, star_mul', Complex.star_def, Complex.conj_ofReal] at hξ
    have hpos : (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2)).ne'
    exact mul_left_cancel₀ hpos (by simpa [mul_comm] using hξ)
  · filter_upwards [hu, h1, ae_comp_neg h1] with ξ hξ hξ₁ hξ₂
    rw [hξ₁, hξ₂]
    simp only [smul_eq_mul, norm_neg, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, hξ, mul_comm]

/-- Any `L^∞` Fourier multiplier with `star (m ξ) = m (-ξ)` a.e. preserves `IsRealValued`. -/
theorem IsRealValued.fourierMultiplierCLM {s : ℝ} {m : Lp ℂ ∞ (volume : Measure E)}
    (hm : ∀ᵐ ξ ∂(volume : Measure E), star (m ξ) = m (-ξ)) {u : H^{s}(E)} (hu : u.IsRealValued) :
    (fourierMultiplierCLM s m u).IsRealValued := by
  rw [isRealValued_iff] at hu ⊢
  filter_upwards [hm, hu, Lp.coeFn_lpSMul (r := 2) m (𝓕 u.toLp),
    ae_comp_neg (Lp.coeFn_lpSMul (r := 2) m (𝓕 u.toLp))] with ξ hξm hξu h₁ h₂
  rw [fourier_toLp_fourierMultiplierCLM, h₁, Pi.smul_apply', smul_eq_mul, star_mul', hξm, hξu,
    h₂, Pi.smul_apply', smul_eq_mul, mul_comm]

theorem IsRealValued.lineDerivCLM {s : ℝ} (v : E) {u : H^{s}(E)} (hu : u.IsRealValued) :
    (besselLineDerivCLM s v u).IsRealValued := by
  rw [isRealValued_iff] at hu ⊢
  have h1 := fourier_toLp_lineDerivCLM s v u
  filter_upwards [hu, h1, ae_comp_neg h1] with ξ hξ hξ₁ hξ₂
  rw [hξ₁, hξ₂]
  simp only [smul_eq_mul, inner_neg_left, norm_neg, star_mul', Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
  rw [← Complex.star_def, hξ]; push_cast; ring

theorem IsRealValued.derivCLM {s : ℝ} {u : H^{s}(ℝ)} (hu : u.IsRealValued) :
    (derivCLM s u).IsRealValued := hu.lineDerivCLM (1 : ℝ)

/-- A dispersive phase propagator with an odd dispersion relation preserves `IsRealValued`. -/
theorem IsRealValued.phasePropagator {s : ℝ} {ω : C(E, ℝ)} (hodd : ∀ ξ, ω (-ξ) = -ω ξ) (t : ℝ)
    {u : H^{s}(E)} (hu : u.IsRealValued) : (phasePropagator s ω t u).IsRealValued := by
  rw [phasePropagator_def]; refine hu.fourierMultiplierCLM ?_
  filter_upwards [(TauCeti.memLp_phaseSymbol ω t).coeFn_toLp,
    ae_comp_neg (TauCeti.memLp_phaseSymbol ω t).coeFn_toLp] with ξ h₁ h₂
  rw [h₁, h₂, TauCeti.star_phaseSymbol, TauCeti.phaseSymbol_apply, TauCeti.phaseSymbol_apply, hodd]
  congr 2; push_cast; ring

/-- At order `0`, `u ∈ H^{0}(E)` is real-valued iff its `L²` part has zero imaginary part a.e. -/
theorem isRealValued_zero_iff_im_ae_eq_zero (u : H^{0}(E)) :
    u.IsRealValued ↔ ∀ᵐ x ∂(volume : Measure E), (u.toLp x).im = 0 := by
  have hstar_iff : star u.toLp = u.toLp ↔ ∀ᵐ x ∂(volume : Measure E), (u.toLp x).im = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ Lp.ext ?_⟩
    · filter_upwards [Lp.coeFn_star u.toLp] with x hx
      have him := congrArg Complex.im
        (show star (u.toLp x) = u.toLp x by rw [← Pi.star_apply, ← hx, h])
      simp only [Complex.star_def, Complex.conj_im] at him; linarith
    · filter_upwards [Lp.coeFn_star u.toLp, h] with x hx him
      rw [hx, Pi.star_apply, Complex.star_def]; exact Complex.conj_eq_iff_im.2 him
  rw [← hstar_iff, isRealValued_iff]
  refine ⟨fun h ↦ (Lp.fourierTransformₗᵢ E ℂ).injective (Lp.ext ?_), fun h ↦ ?_⟩
  · filter_upwards [fourier_star_ae_eq_star_neg u.toLp, ae_comp_neg h] with ξ h₁ h₂
    change (𝓕 (star u.toLp) : Lp ℂ 2 (volume : Measure E)) ξ = (𝓕 u.toLp : Lp ℂ 2 volume) ξ
    rw [h₁, show star ((𝓕 u.toLp : Lp ℂ 2 volume) (-ξ)) = (𝓕 u.toLp : Lp ℂ 2 volume) ξ by
      simpa [neg_neg] using h₂]
  · filter_upwards [ae_comp_neg (fourier_star_ae_eq_star_neg u.toLp)] with ξ hξ
    rw [h, neg_neg] at hξ; exact hξ.symm

theorem isRealValued_iff_im_inclusion_ae_eq_zero {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    u.IsRealValued ↔ ∀ᵐ x ∂(volume : Measure E), ((inclusion hs u).toLp x).im = 0 := by
  rw [← isRealValued_inclusion_iff hs, isRealValued_zero_iff_im_ae_eq_zero]

/-- For `0 ≤ s`, `u ∈ H^{s}(E)` is real-valued iff it is the tempered distribution of a real
`L²` function. -/
theorem isRealValued_iff_exists_real_L2 {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E)) :
    u.IsRealValued ↔
      ∃ u_real : Lp ℝ 2 (volume : Measure E),
        (Complex.ofRealCLM.compLp u_real : 𝓢'(E, ℂ)) = u.toDistr := by
  rw [isRealValued_iff_im_inclusion_ae_eq_zero hs]
  refine ⟨fun him ↦ ⟨Complex.reCLM.compLp (inclusion hs u).toLp, ?_⟩, fun ⟨u_real, hu_real⟩ ↦ ?_⟩
  · have hEq : Complex.ofRealCLM.compLp (Complex.reCLM.compLp (inclusion hs u).toLp) =
        (inclusion hs u).toLp := Lp.ext <| by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp (inclusion hs u).toLp),
        Complex.reCLM.coeFn_compLp (inclusion hs u).toLp, him] with x h₁ h₂ h₃
      rw [h₁, h₂, Complex.ofRealCLM_apply, Complex.reCLM_apply]
      exact Complex.ext rfl (by simpa using h₃.symm)
    rw [hEq, toDistr_toLp_inclusion hs u]
  · have hEq : Complex.ofRealCLM.compLp u_real = (inclusion hs u).toLp :=
      LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
        (μ := (volume : Measure E)) (p := 2)) <| by
        simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
        rw [hu_real, toDistr_toLp_inclusion hs u]
    filter_upwards [Complex.ofRealCLM.coeFn_compLp u_real] with x hx
    rw [← hEq, hx, Complex.ofRealCLM_apply, Complex.ofReal_im]

/-- For `dim E < 2 * s`, `u ∈ H^{s}(E)` is real-valued iff `toZeroAtInftyCLM hs u` has everywhere
zero imaginary part. -/
theorem isRealValued_iff_im_toZeroAtInftyCLM_eq_zero {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : H^{s}(E)) :
    u.IsRealValued ↔ ∀ x : E, (toZeroAtInftyCLM hs u x).im = 0 := by
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  rw [isRealValued_iff_im_inclusion_ae_eq_zero hs0]
  refine ⟨fun him x ↦ ?_, fun him ↦ ?_⟩
  · have hae : (fun y ↦ (toZeroAtInftyCLM hs u y).im) =ᵐ[volume] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs hs0 u, him] with y hy₁ hy₂
      rw [← hy₁, hy₂]
    exact congrFun ((Continuous.ae_eq_iff_eq volume
      (Complex.continuous_im.comp (toZeroAtInftyCLM hs u).continuous) continuous_const).1 hae) x
  · filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs hs0 u] with x hx; rw [hx, him x]

/-- Non-vacuity and non-tautology witnesses for `IsRealValued` in `H^{s}(E)`. -/
theorem exists_ne_zero_isRealValued_and_not_isRealValued (s : ℝ) :
    ∃ w : H^{s}(E), w ≠ 0 ∧ w.IsRealValued ∧ ¬ (Complex.I • w).IsRealValued := by
  open scoped ContDiff in
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓢(E, ℂ) :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  have hφ_coe : ∀ x : E, φ x = (χ x : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _
  let s' : ℝ := max s (Module.finrank ℝ E + 1)
  have hs' : (Module.finrank ℝ E : ℝ) < 2 * s' := by
    have := (Module.finrank ℝ E).cast_nonneg (α := ℝ)
    linarith [le_max_right s (Module.finrank ℝ E + 1)]
  let w' : H^{s'}(E) := SchwartzMap.toBesselPotentialSpaceCLM s' 2 φ
  let w : H^{s}(E) := inclusion (le_max_left _ _) w'
  have hφ0 : φ 0 = 1 := by
    rw [hφ_coe, χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one),
      Complex.ofReal_one]
  refine ⟨w, fun h0 ↦ ?_, ?_, fun hI ↦ ?_⟩
  · have hw'0 : w' = 0 := ext (by simpa [w] using congrArg toDistr h0)
    have hval := congrArg (fun u : H^{s'}(E) ↦ toZeroAtInftyCLM hs' u 0) hw'0
    rw [toZeroAtInftyCLM_toBesselPotentialSpaceCLM, show φ.toZeroAtInfty 0 = φ 0 from rfl,
      hφ0] at hval
    have hz : toZeroAtInftyCLM hs' (0 : H^{s'}(E)) = 0 := map_zero _
    rw [hz] at hval; exact one_ne_zero hval
  · rw [isRealValued_inclusion_iff, isRealValued_iff_im_toZeroAtInftyCLM_eq_zero hs']
    intro x
    rw [toZeroAtInftyCLM_toBesselPotentialSpaceCLM, show φ.toZeroAtInfty x = φ x from rfl,
      hφ_coe, Complex.ofReal_im]
  · have hIw' : (Complex.I • w').IsRealValued := by
      rw [← isRealValued_inclusion_iff (le_max_left s (Module.finrank ℝ E + 1))]; simpa [w] using hI
    have h0 := (isRealValued_iff_im_toZeroAtInftyCLM_eq_zero hs' (Complex.I • w')).1 hIw' 0
    rw [map_smul, smul_apply, toZeroAtInftyCLM_toBesselPotentialSpaceCLM,
      show φ.toZeroAtInfty 0 = φ 0 from rfl, hφ0, smul_eq_mul, mul_one, Complex.I_im] at h0
    exact one_ne_zero h0

end RealValued


end BesselPotentialSpace
