module

public import PaperLib.Analysis.Fourier.WeightedRKHS
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.IntegrationLattice

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Randomly Shifted Quadrature in Weighted Anchored and Unanchored Sobolev Spaces

This module develops randomly shifted quasi-Monte Carlo quadrature rules and shift-averaged
worst-case error bounds in reproducing kernel Hilbert spaces on the unit cube `[0, 1]^d`,
together with the anchored and unanchored first-order mixed Sobolev inner products, their ANOVA
reproducing identities, and the positive semidefiniteness and unit-cube kernel mean embeddings
of the corresponding weighted reproducing kernels.

## Main declarations

- `QMC.shiftedNode`, `QMC.shiftedPointSet`, `QMC.equalWeightErrorCLM`,
  `QMC.worstCaseError_eq_norm_equalWeightErrorCLM`, `QMC.shiftAvgWorstCaseErrorSq`,
  `QMC.shiftAvgWorstCaseError`, `QMC.rms_shifted_error_le_shiftAvgWorstCaseError`,
  `QMC.exists_shift_worstCaseError_le`: randomly shifted node configurations on `[0, 1)^d`,
  equal-weight RKHS quadrature error functionals, root-mean-square error bounds, and
  probabilistic existence of good shifts.
- `QMC.subsetMultiIndex`, `QMC.anchorPoint`, `QMC.anchoredSobolevInner`,
  `QMC.unanchoredSobolevInner`: first-order mixed-derivative anchored and unanchored Sobolev
  inner products with general coordinate-subset weights `γ : Finset (Fin d) → ℝ`.
- `QMC.anchoredFeature1D`, `QMC.anchoredKernel1D`, `QMC.unanchoredFeature1D`,
  `QMC.unanchoredKernel1D`, `QMC.anchored_reproducing_one_dim`,
  `QMC.unanchored_reproducing_one_dim`, `QMC.anchored_anova_reproducing`,
  `QMC.unanchored_anova_reproducing`: one-dimensional and `d`-dimensional ANOVA reproducing
  identities for mixed-smooth functions on `[0, 1]^d`.
- `QMC.weightedAnchoredKernel`, `QMC.weightedUnanchoredKernel`,
  `QMC.posSemidef_weightedAnchoredKernel`, `QMC.posSemidef_weightedUnanchoredKernel`,
  `QMC.inner_kernelMeanEmbedding_weightedAnchored`,
  `QMC.inner_kernelMeanEmbedding_weightedUnanchored`: positive semidefiniteness and unit-cube
  kernel mean embeddings in the Kolmogorov reproducing kernel Hilbert space.

## Source correspondence

- J. Dick, F. Y. Kuo, and I. H. Sloan (2013), *High-dimensional integration: The quasi-Monte
  Carlo way*, Acta Numerica 22, 133--288.
- I. H. Sloan and H. Woźniakowski (1998), *When are quasi-Monte Carlo algorithms efficient for
  high dimensional integrals?*, J. Complexity 14, 1--33.
- F. J. Hickernell (1998), *Lattice rules: How well do they measure up?*, in *Random and
  Quasi-Random Point Sets*, Lecture Notes in Statistics 138, Springer, 109--166.
-/

public section

open scoped BigOperators InnerProductSpace
open MeasureTheory Set ContinuousLinearMap InnerProductSpace

namespace QMC

/-! ### 1. Randomly shifted point sets and RKHS shift-averaged worst-case error -/

section ShiftedQuadrature

/-- Torus-shifted quadrature node `({t_1 + Δ_1}, ..., {t_d + Δ_d}) ∈ [0, 1)^d`. -/
noncomputable def shiftedNode {d : ℕ} (t Δ : Fin d → ℝ) : Fin d → ℝ :=
  fractVec (t + Δ)

/-- Definitional unfolding of `QMC.shiftedNode`. -/
theorem shiftedNode_def {d : ℕ} (t Δ : Fin d → ℝ) :
    shiftedNode t Δ = fractVec (t + Δ) := by
  rfl

/-- Coordinatewise evaluation of `QMC.shiftedNode`. -/
@[simp, grind =]
theorem shiftedNode_apply {d : ℕ} (t Δ : Fin d → ℝ) (j : Fin d) :
    shiftedNode t Δ j = Int.fract (t j + Δ j) := by
  rw [shiftedNode, fractVec_apply]; rfl

/-- Every shifted node lies in the half-open unit cube `[0, 1)^d`. -/
theorem shiftedNode_mem_halfOpenUnitCube {d : ℕ} (t Δ : Fin d → ℝ) :
    shiftedNode t Δ ∈ halfOpenUnitCube d :=
  fractVec_mem_halfOpenUnitCube (t + Δ)

/-- Every shifted node lies in the closed unit cube `[0, 1]^d`. -/
theorem shiftedNode_mem_unitCube {d : ℕ} (t Δ : Fin d → ℝ) :
    shiftedNode t Δ ∈ unitCube d :=
  fractVec_mem_unitCube (t + Δ)

/-- Pointwise shift of an `n`-point configuration `P : Fin n → Fin d → ℝ` modulo `1` by `Δ`. -/
noncomputable def shiftedPointSet {n d : ℕ} (P : Fin n → Fin d → ℝ) (Δ : Fin d → ℝ) :
    Fin n → Fin d → ℝ :=
  fun i ↦ shiftedNode (P i) Δ

/-- Definitional unfolding of `QMC.shiftedPointSet`. -/
theorem shiftedPointSet_def {n d : ℕ} (P : Fin n → Fin d → ℝ) (Δ : Fin d → ℝ) :
    shiftedPointSet P Δ = fun i ↦ shiftedNode (P i) Δ := by
  rfl

/-- Indexing into `QMC.shiftedPointSet` shifts the `i`-th node by `Δ` modulo `1`. -/
@[simp, grind =]
theorem shiftedPointSet_apply {n d : ℕ} (P : Fin n → Fin d → ℝ) (Δ : Fin d → ℝ) (i : Fin n) :
    shiftedPointSet P Δ i = shiftedNode (P i) Δ := by
  rfl

section GeneralRKHS

variable {Ω : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H Ω ℝ]

/-- The equal-weight quadrature error continuous linear functional
`f ↦ ⟪f, hμ⟫_ℝ - n⁻¹ ∑_{i < n} f(P_i)` on a real reproducing kernel Hilbert space. -/
noncomputable def equalWeightErrorCLM {n : ℕ} (hμ : H) (P : Fin n → Ω) : H →L[ℝ] ℝ :=
  RKHS.quadratureErrorCLM hμ P (fun _ ↦ (n : ℝ)⁻¹)

/-- Definitional unfolding of `QMC.equalWeightErrorCLM`. -/
theorem equalWeightErrorCLM_def {n : ℕ} (hμ : H) (P : Fin n → Ω) :
    equalWeightErrorCLM hμ P = RKHS.quadratureErrorCLM hμ P (fun _ ↦ (n : ℝ)⁻¹) := by
  rfl

/-- Pointwise evaluation of `QMC.equalWeightErrorCLM` on `f : H`. -/
@[simp, grind =]
theorem equalWeightErrorCLM_apply {n : ℕ} (hμ : H) (P : Fin n → Ω) (f : H) :
    equalWeightErrorCLM hμ P f = ⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i) := by
  rw [equalWeightErrorCLM, RKHS.quadratureErrorCLM_apply, ← Finset.mul_sum]

/-- The worst-case error of an equal-weight quadrature rule on the unit ball of `H` equals the
operator norm of `QMC.equalWeightErrorCLM`. -/
theorem worstCaseError_eq_norm_equalWeightErrorCLM {n : ℕ} (hμ : H) (P : Fin n → Ω) :
    RKHS.worstCaseError (innerSL ℝ hμ) (fun f ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i)) =
      ‖equalWeightErrorCLM hμ P‖ := by
  let Q : H →L[ℝ] ℝ := ∑ i : Fin n, (n : ℝ)⁻¹ • RKHS.eval H (P i)
  have hQ : (⇑Q : H → ℝ) = fun f ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i) := by
    ext f; simp [Q, Finset.mul_sum]
  rw [← hQ, RKHS.worstCaseError_clm_eq_opNorm, equalWeightErrorCLM, RKHS.quadratureErrorCLM_def]

/-- Tightness bound for equal-weight RKHS quadrature error: the absolute error on any `f : H`
is bounded by the worst-case error times `‖f‖`. -/
theorem abs_equalWeightError_le {n : ℕ} (hμ : H) (P : Fin n → Ω) (f : H) :
    |⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i)| ≤ ‖equalWeightErrorCLM hμ P‖ * ‖f‖ := by
  rw [← equalWeightErrorCLM_apply, ← Real.norm_eq_abs]
  exact (equalWeightErrorCLM hμ P).le_opNorm f

end GeneralRKHS

section UnitCubeRKHS

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H (Fin d → ℝ) ℝ]

/-- Pointwise quadrature error bound for a shifted point set `shiftedPointSet P Δ`. -/
theorem abs_shifted_equalWeightError_le {n : ℕ} (hμ : H) (P : Fin n → Fin d → ℝ)
    (Δ : Fin d → ℝ) (f : H) :
    |⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (shiftedPointSet P Δ i)| ≤
      ‖equalWeightErrorCLM hμ (shiftedPointSet P Δ)‖ * ‖f‖ :=
  abs_equalWeightError_le hμ (shiftedPointSet P Δ) f

/-- Shift-averaged squared worst-case error `∫_{Δ ∈ [0, 1]^d} ‖equalWeightErrorCLM hμ (P + Δ)‖^2`
of an equal-weight quadrature rule on `[0, 1]^d`. -/
noncomputable def shiftAvgWorstCaseErrorSq {n : ℕ} (hμ : H) (P : Fin n → Fin d → ℝ) : ℝ :=
  ∫ Δ in unitCube d, ‖equalWeightErrorCLM hμ (shiftedPointSet P Δ)‖ ^ 2

/-- Definitional unfolding of `QMC.shiftAvgWorstCaseErrorSq`. -/
theorem shiftAvgWorstCaseErrorSq_def {n : ℕ} (hμ : H) (P : Fin n → Fin d → ℝ) :
    shiftAvgWorstCaseErrorSq hμ P =
      ∫ Δ in unitCube d, ‖equalWeightErrorCLM hμ (shiftedPointSet P Δ)‖ ^ 2 := by
  rfl

/-- Nonnegativity of the shift-averaged squared worst-case error. -/
theorem shiftAvgWorstCaseErrorSq_nonneg {n : ℕ} (hμ : H) (P : Fin n → Fin d → ℝ) :
    0 ≤ shiftAvgWorstCaseErrorSq hμ P :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Root-mean-square shift-averaged worst-case error `√(shiftAvgWorstCaseErrorSq hμ P)`. -/
noncomputable def shiftAvgWorstCaseError {n : ℕ} (hμ : H) (P : Fin n → Fin d → ℝ) : ℝ :=
  Real.sqrt (shiftAvgWorstCaseErrorSq hμ P)

/-- Definitional unfolding of `QMC.shiftAvgWorstCaseError`. -/
theorem shiftAvgWorstCaseError_def {n : ℕ} (hμ : H) (P : Fin n → Fin d → ℝ) :
    shiftAvgWorstCaseError hμ P = Real.sqrt (shiftAvgWorstCaseErrorSq hμ P) := by
  rfl

/-- Nonnegativity of `QMC.shiftAvgWorstCaseError`. -/
theorem shiftAvgWorstCaseError_nonneg {n : ℕ} (hμ : H) (P : Fin n → Fin d → ℝ) :
    0 ≤ shiftAvgWorstCaseError hμ P :=
  Real.sqrt_nonneg _

/-- Squaring `QMC.shiftAvgWorstCaseError` recovers `QMC.shiftAvgWorstCaseErrorSq`. -/
@[simp, grind =]
theorem shiftAvgWorstCaseError_sq {n : ℕ} (hμ : H) (P : Fin n → Fin d → ℝ) :
    shiftAvgWorstCaseError hμ P ^ 2 = shiftAvgWorstCaseErrorSq hμ P :=
  Real.sq_sqrt (shiftAvgWorstCaseErrorSq_nonneg hμ P)

/-- The root-mean-square quadrature error over random shifts `Δ ∈ [0, 1]^d` for any `f : H` is
at most `shiftAvgWorstCaseError hμ P * ‖f‖`. -/
theorem rms_shifted_error_le_shiftAvgWorstCaseError {n : ℕ} (hμ : H) (P : Fin n → Fin d → ℝ)
    (f : H)
    (hIntW : IntegrableOn (fun Δ ↦ ‖equalWeightErrorCLM hμ (shiftedPointSet P Δ)‖ ^ 2)
      (unitCube d) volume)
    (hIntF : IntegrableOn (fun Δ ↦ (equalWeightErrorCLM hμ (shiftedPointSet P Δ) f) ^ 2)
      (unitCube d) volume) :
    Real.sqrt (∫ Δ in unitCube d,
        (⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (shiftedPointSet P Δ i)) ^ 2) ≤
      shiftAvgWorstCaseError hμ P * ‖f‖ := by
  have hpt : ∀ Δ : Fin d → ℝ,
      (⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (shiftedPointSet P Δ i)) ^ 2 ≤
        ‖equalWeightErrorCLM hμ (shiftedPointSet P Δ)‖ ^ 2 * ‖f‖ ^ 2 := fun Δ ↦ by
    rw [← mul_pow]
    exact sq_le_sq.2 (by
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg f))]
      exact abs_shifted_equalWeightError_le hμ P Δ f)
  have hIntF' : IntegrableOn
      (fun Δ ↦ (⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (shiftedPointSet P Δ i)) ^ 2)
      (unitCube d) volume := by
    simpa only [equalWeightErrorCLM_apply] using hIntF
  have hint_le :
      ∫ Δ in unitCube d,
          (⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (shiftedPointSet P Δ i)) ^ 2 ≤
        shiftAvgWorstCaseErrorSq hμ P * ‖f‖ ^ 2 := by
    calc
      ∫ Δ in unitCube d,
          (⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (shiftedPointSet P Δ i)) ^ 2
        ≤ ∫ Δ in unitCube d, ‖equalWeightErrorCLM hμ (shiftedPointSet P Δ)‖ ^ 2 * ‖f‖ ^ 2 :=
          integral_mono hIntF' (hIntW.mul_const (‖f‖ ^ 2)) hpt
      _ = shiftAvgWorstCaseErrorSq hμ P * ‖f‖ ^ 2 := integral_mul_const _ _
  calc
    Real.sqrt (∫ Δ in unitCube d,
        (⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (shiftedPointSet P Δ i)) ^ 2)
      ≤ Real.sqrt (shiftAvgWorstCaseErrorSq hμ P * ‖f‖ ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = shiftAvgWorstCaseError hμ P * ‖f‖ := by
        rw [Real.sqrt_mul (shiftAvgWorstCaseErrorSq_nonneg hμ P), Real.sqrt_sq (norm_nonneg f),
          shiftAvgWorstCaseError]

/-- Probabilistic method for shifted QMC: there exists at least one deterministic shift
`Δ ∈ [0, 1]^d` whose worst-case error is at most `shiftAvgWorstCaseError hμ P`. -/
theorem exists_shift_worstCaseError_le {n : ℕ} (hμ : H) (P : Fin n → Fin d → ℝ)
    (hIntW : IntegrableOn (fun Δ ↦ ‖equalWeightErrorCLM hμ (shiftedPointSet P Δ)‖ ^ 2)
      (unitCube d) volume) :
    ∃ Δ ∈ unitCube d,
      ‖equalWeightErrorCLM hμ (shiftedPointSet P Δ)‖ ≤ shiftAvgWorstCaseError hμ P := by
  by_contra h
  push Not at h
  let c : ℝ := shiftAvgWorstCaseErrorSq hμ P
  let g : (Fin d → ℝ) → ℝ := fun Δ ↦ ‖equalWeightErrorCLM hμ (shiftedPointSet P Δ)‖ ^ 2 - c
  have hg_pos : ∀ Δ ∈ unitCube d, 0 < g Δ := fun Δ hΔ ↦ by
    have hlt := h Δ hΔ
    have hsq : shiftAvgWorstCaseError hμ P ^ 2 <
        ‖equalWeightErrorCLM hμ (shiftedPointSet P Δ)‖ ^ 2 :=
      sq_lt_sq.2 (by rwa [abs_of_nonneg (shiftAvgWorstCaseError_nonneg hμ P),
        abs_of_nonneg (norm_nonneg _)])
    rw [shiftAvgWorstCaseError_sq] at hsq
    exact sub_pos.2 hsq
  have hconst : IntegrableOn (fun _ : Fin d → ℝ ↦ c) (unitCube d) volume :=
    integrableOn_unitCube_of_continuousOn continuousOn_const
  have hg_int : Integrable g (volume.restrict (unitCube d)) := hIntW.sub hconst
  have hg_ae : 0 ≤ᵐ[volume.restrict (unitCube d)] g :=
    (ae_restrict_mem (measurableSet_unitCube d)).mono fun Δ hΔ ↦ (hg_pos Δ hΔ).le
  have hsupp : unitCube d ⊆ Function.support g := fun Δ hΔ ↦ (hg_pos Δ hΔ).ne'
  have hmeas_pos : 0 < (volume.restrict (unitCube d)) (Function.support g) := by
    calc
      (0 : ENNReal) < 1 := zero_lt_one
      _ = (volume.restrict (unitCube d)) (unitCube d) := by
          rw [Measure.restrict_apply_self, volume_unitCube]
      _ ≤ (volume.restrict (unitCube d)) (Function.support g) := measure_mono hsupp
  have hint_pos : 0 < ∫ Δ in unitCube d, g Δ :=
    (integral_pos_iff_support_of_nonneg_ae hg_ae hg_int).2 hmeas_pos
  have hint_zero : ∫ Δ in unitCube d, g Δ = 0 := by
    rw [integral_sub hIntW hconst, setIntegral_const, Measure.real, volume_unitCube,
      ENNReal.toReal_one, one_smul]
    exact sub_self c
  linarith

end UnitCubeRKHS

end ShiftedQuadrature

/-! ### 2. Mixed-derivative Sobolev inner products and ANOVA reproducing kernels -/

section SobolevAndKernels

/-- First-order indicator multi-index `1_ν : Fin d → ℕ` taking value `1` on `ν` and `0` outside
`ν`. -/
def subsetMultiIndex {d : ℕ} (ν : Finset (Fin d)) : Fin d → ℕ :=
  fun j ↦ if j ∈ ν then 1 else 0

/-- Definitional unfolding of `QMC.subsetMultiIndex`. -/
theorem subsetMultiIndex_def {d : ℕ} (ν : Finset (Fin d)) :
    subsetMultiIndex ν = fun j ↦ if j ∈ ν then 1 else 0 := by
  rfl

/-- Coordinatewise evaluation of `QMC.subsetMultiIndex`. -/
@[simp, grind =]
theorem subsetMultiIndex_apply {d : ℕ} (ν : Finset (Fin d)) (j : Fin d) :
    subsetMultiIndex ν j = if j ∈ ν then 1 else 0 := by
  rfl

/-- The empty subset corresponds to the zero multi-index. -/
@[simp, grind =]
theorem subsetMultiIndex_empty {d : ℕ} :
    subsetMultiIndex (∅ : Finset (Fin d)) = 0 := by
  ext j; simp [subsetMultiIndex]

/-- Anchored evaluation point `(x_ν, c)` agreeing with `x` on `ν` and taking the anchor value `c`
outside `ν`. -/
def anchorPoint {d : ℕ} (ν : Finset (Fin d)) (c : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ if j ∈ ν then x j else c

/-- Definitional unfolding of `QMC.anchorPoint`. -/
theorem anchorPoint_def {d : ℕ} (ν : Finset (Fin d)) (c : ℝ) (x : Fin d → ℝ) :
    anchorPoint ν c x = fun j ↦ if j ∈ ν then x j else c := by
  rfl

/-- Coordinatewise evaluation of `QMC.anchorPoint`. -/
@[simp, grind =]
theorem anchorPoint_apply {d : ℕ} (ν : Finset (Fin d)) (c : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    anchorPoint ν c x j = if j ∈ ν then x j else c := by
  rfl

/-- On `ν = ∅`, `anchorPoint ∅ c x` is the constant vector `(c, ..., c)`. -/
@[simp, grind =]
theorem anchorPoint_empty {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    anchorPoint (∅ : Finset (Fin d)) c x = fun _ ↦ c := by
  ext j; simp [anchorPoint]

/-- On `ν = Finset.univ`, `anchorPoint Finset.univ c x` is `x`. -/
@[simp, grind =]
theorem anchorPoint_univ {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    anchorPoint (Finset.univ : Finset (Fin d)) c x = x := by
  ext j; simp [anchorPoint]

/-- Weighted first-order anchored Sobolev inner product with anchor `c ∈ ℝ` and subset weights
`γ : Finset (Fin d) → ℝ`:
`∑_{ν ⊆ {1, ..., d}} γ_ν⁻¹ ∫_{[0, 1]^d} ∂^ν f(x_ν, c) ∂^ν g(x_ν, c) dx`. -/
noncomputable def anchoredSobolevInner {d : ℕ} (γ : Finset (Fin d) → ℝ) (c : ℝ)
    (f g : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ ν : Finset (Fin d), (γ ν)⁻¹ *
    ∫ x in unitCube d,
      mixedPartialDeriv (subsetMultiIndex ν) f (anchorPoint ν c x) *
        mixedPartialDeriv (subsetMultiIndex ν) g (anchorPoint ν c x)

/-- Definitional unfolding of `QMC.anchoredSobolevInner`. -/
theorem anchoredSobolevInner_def {d : ℕ} (γ : Finset (Fin d) → ℝ) (c : ℝ)
    (f g : (Fin d → ℝ) → ℝ) :
    anchoredSobolevInner γ c f g =
      ∑ ν : Finset (Fin d), (γ ν)⁻¹ *
        ∫ x in unitCube d,
          mixedPartialDeriv (subsetMultiIndex ν) f (anchorPoint ν c x) *
            mixedPartialDeriv (subsetMultiIndex ν) g (anchorPoint ν c x) := by
  rfl

/-- Symmetry of `QMC.anchoredSobolevInner`. -/
theorem anchoredSobolevInner_comm {d : ℕ} (γ : Finset (Fin d) → ℝ) (c : ℝ)
    (f g : (Fin d → ℝ) → ℝ) :
    anchoredSobolevInner γ c f g = anchoredSobolevInner γ c g f := by
  rw [anchoredSobolevInner, anchoredSobolevInner]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  congr 1
  exact setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _

/-- Weighted first-order unanchored (ANOVA) Sobolev inner product with subset weights
`γ : Finset (Fin d) → ℝ`: for each `ν`, `partialCubeIntegral ν` integrates out coordinates
outside `ν` while holding coordinates in `ν` fixed. -/
noncomputable def unanchoredSobolevInner {d : ℕ} (γ : Finset (Fin d) → ℝ)
    (f g : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ ν : Finset (Fin d), (γ ν)⁻¹ *
    ∫ x in unitCube d,
      partialCubeIntegral ν (mixedPartialDeriv (subsetMultiIndex ν) f) x *
        partialCubeIntegral ν (mixedPartialDeriv (subsetMultiIndex ν) g) x

/-- Definitional unfolding of `QMC.unanchoredSobolevInner`. -/
theorem unanchoredSobolevInner_def {d : ℕ} (γ : Finset (Fin d) → ℝ)
    (f g : (Fin d → ℝ) → ℝ) :
    unanchoredSobolevInner γ f g =
      ∑ ν : Finset (Fin d), (γ ν)⁻¹ *
        ∫ x in unitCube d,
          partialCubeIntegral ν (mixedPartialDeriv (subsetMultiIndex ν) f) x *
            partialCubeIntegral ν (mixedPartialDeriv (subsetMultiIndex ν) g) x := by
  rfl

/-- Symmetry of `QMC.unanchoredSobolevInner`. -/
theorem unanchoredSobolevInner_comm {d : ℕ} (γ : Finset (Fin d) → ℝ)
    (f g : (Fin d → ℝ) → ℝ) :
    unanchoredSobolevInner γ f g = unanchoredSobolevInner γ g f := by
  rw [unanchoredSobolevInner, unanchoredSobolevInner]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  congr 1
  exact setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _

/-- One-dimensional signed step feature `1_{[c, x)}(t) - 1_{[x, c)}(t)` for the anchored Sobolev
kernel with anchor `c`. -/
noncomputable def anchoredFeature1D (c x t : ℝ) : ℝ :=
  (if c ≤ t ∧ t < x then 1 else 0) - (if x ≤ t ∧ t < c then 1 else 0)

/-- Definitional unfolding of `QMC.anchoredFeature1D`. -/
theorem anchoredFeature1D_def (c x t : ℝ) :
    anchoredFeature1D c x t =
      (if c ≤ t ∧ t < x then 1 else 0) - (if x ≤ t ∧ t < c then 1 else 0) := by
  rfl

/-- One-dimensional anchored Sobolev reproducing kernel `(|x - c| + |y - c| - |x - y|) / 2`. -/
noncomputable def anchoredKernel1D (c x y : ℝ) : ℝ :=
  (|x - c| + |y - c| - |x - y|) / 2

/-- Definitional unfolding of `QMC.anchoredKernel1D`. -/
theorem anchoredKernel1D_def (c x y : ℝ) :
    anchoredKernel1D c x y = (|x - c| + |y - c| - |x - y|) / 2 := by
  rfl

/-- Symmetry of `QMC.anchoredKernel1D`. -/
theorem anchoredKernel1D_symm (c x y : ℝ) :
    anchoredKernel1D c x y = anchoredKernel1D c y x := by
  rw [anchoredKernel1D, anchoredKernel1D, abs_sub_comm x y]; ring

private lemma anchoredFeature1D_eq_indicator (c x : ℝ) :
    anchoredFeature1D c x =
      (Ico c x).indicator (fun _ ↦ (1 : ℝ)) - (Ico x c).indicator (fun _ ↦ (1 : ℝ)) := by
  ext t
  simp [anchoredFeature1D, Set.indicator, Set.mem_Ico]

private lemma integrable_anchoredFeature1D_mul (c x y : ℝ) :
    Integrable (fun t : ℝ ↦ anchoredFeature1D c x t * anchoredFeature1D c y t) volume := by
  let S : Set ℝ := Icc (min c (min x y)) (max c (max x y))
  have hS_int : Integrable (S.indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ anchoredFeature1D c x t * anchoredFeature1D c y t) volume := by
    rw [anchoredFeature1D_eq_indicator c x, anchoredFeature1D_eq_indicator c y]
    exact (((measurable_const.indicator measurableSet_Ico).sub
      (measurable_const.indicator measurableSet_Ico)).mul
      ((measurable_const.indicator measurableSet_Ico).sub
      (measurable_const.indicator measurableSet_Ico))).aestronglyMeasurable
  refine hS_int.mono' hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ S
  · rw [indicator_of_mem ht, Real.norm_eq_abs, abs_mul]
    have habs : ∀ z : ℝ, |anchoredFeature1D c z t| ≤ 1 := fun z ↦ by
      rw [anchoredFeature1D_def]
      split_ifs with h1 h2
      · exfalso; linarith [h1.1, h2.2]
      · norm_num
      · norm_num
      · norm_num
    nlinarith [habs x, habs y, abs_nonneg (anchoredFeature1D c x t),
      abs_nonneg (anchoredFeature1D c y t)]
  · have hx0 : anchoredFeature1D c x t = 0 := by
      have ht' : t < min c (min x y) ∨ max c (max x y) < t := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht; exact ht
      rw [anchoredFeature1D_def]
      split_ifs with h1 h2
      · exfalso; linarith [h1.1, h2.2]
      · exfalso
        rcases ht' with hlt | hgt
        · linarith [min_le_left c (min x y), h1.1]
        · linarith [(le_max_left x y).trans (le_max_right c (max x y)), h1.2]
      · exfalso
        rename_i h2'
        rcases ht' with hlt | hgt
        · linarith [(min_le_right c (min x y)).trans (min_le_left x y), h2'.1]
        · linarith [le_max_left c (max x y), h2'.2]
      · ring
    rw [hx0, zero_mul, indicator_of_notMem ht, norm_zero]

/-- Global `L^2(ℝ)` feature inner-product representation of `QMC.anchoredKernel1D` for arbitrary
`c, x, y ∈ ℝ`. -/
theorem integral_anchoredFeature1D_mul (c x y : ℝ) :
    ∫ t : ℝ, anchoredFeature1D c x t * anchoredFeature1D c y t = anchoredKernel1D c x y := by
  rcases le_total c x with hcx | hxc <;> rcases le_total c y with hcy | hyc
  · have hprod : (fun t : ℝ ↦ anchoredFeature1D c x t * anchoredFeature1D c y t) =
        (Ico c (min x y)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      have h1 : ¬ (x ≤ t ∧ t < c) := fun h ↦ by linarith
      have h2 : ¬ (y ≤ t ∧ t < c) := fun h ↦ by linarith
      simp only [anchoredFeature1D_def, Set.indicator, Set.mem_Ico, h1, h2, ↓reduceIte, sub_zero,
        lt_min_iff]
      by_cases hct : c ≤ t <;> by_cases htx : t < x <;> by_cases hty : t < y <;> simp [*]
    rw [hprod, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ico, max_eq_left (sub_nonneg.2 (le_min hcx hcy)), anchoredKernel1D]
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, abs_of_nonneg (sub_nonneg.2 hcx), abs_of_nonneg (sub_nonneg.2 hcy),
        abs_of_nonpos (sub_nonpos.2 hxy)]; ring
    · rw [min_eq_right hyx, abs_of_nonneg (sub_nonneg.2 hcx), abs_of_nonneg (sub_nonneg.2 hcy),
        abs_of_nonneg (sub_nonneg.2 hyx)]; ring
  · have hprod : (fun t : ℝ ↦ anchoredFeature1D c x t * anchoredFeature1D c y t) = 0 := by
      ext t; rw [anchoredFeature1D_def, anchoredFeature1D_def]
      have h1 : ¬ (x ≤ t ∧ t < c) := fun h ↦ by linarith
      have h2 : ¬ (c ≤ t ∧ t < y) := fun h ↦ by linarith
      simp only [h1, h2, ↓reduceIte, sub_zero, zero_sub, mul_neg]
      split_ifs with h3 h4
      · exfalso; linarith [h3.1, h4.2]
      all_goals simp
    rw [hprod, Pi.zero_def, integral_zero, anchoredKernel1D, abs_of_nonneg (sub_nonneg.2 hcx),
      abs_of_nonpos (sub_nonpos.2 hyc), abs_of_nonneg (sub_nonneg.2 (hyc.trans hcx))]
    ring
  · have hprod : (fun t : ℝ ↦ anchoredFeature1D c x t * anchoredFeature1D c y t) = 0 := by
      ext t; rw [anchoredFeature1D_def, anchoredFeature1D_def]
      have h1 : ¬ (c ≤ t ∧ t < x) := fun h ↦ by linarith
      have h2 : ¬ (y ≤ t ∧ t < c) := fun h ↦ by linarith
      simp only [h1, h2, ↓reduceIte, zero_sub, sub_zero, neg_mul]
      split_ifs with h3 h4
      · exfalso; linarith [h3.2, h4.1]
      all_goals simp
    rw [hprod, Pi.zero_def, integral_zero, anchoredKernel1D, abs_of_nonpos (sub_nonpos.2 hxc),
      abs_of_nonneg (sub_nonneg.2 hcy), abs_of_nonpos (sub_nonpos.2 (hxc.trans hcy))]
    ring
  · have hprod : (fun t : ℝ ↦ anchoredFeature1D c x t * anchoredFeature1D c y t) =
        (Ico (max x y) c).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      have h1 : ¬ (c ≤ t ∧ t < x) := fun h ↦ by linarith
      have h2 : ¬ (c ≤ t ∧ t < y) := fun h ↦ by linarith
      simp only [anchoredFeature1D_def, Set.indicator, Set.mem_Ico, h1, h2, ↓reduceIte, zero_sub,
        neg_mul_neg, max_le_iff]
      by_cases hxt : x ≤ t <;> by_cases hyt : y ≤ t <;> by_cases htc : t < c <;> simp [*]
    rw [hprod, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ico, max_eq_left (sub_nonneg.2 (max_le hxc hyc)), anchoredKernel1D]
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy, abs_of_nonpos (sub_nonpos.2 hxc), abs_of_nonpos (sub_nonpos.2 hyc),
        abs_of_nonpos (sub_nonpos.2 hxy)]; ring
    · rw [max_eq_left hyx, abs_of_nonpos (sub_nonpos.2 hxc), abs_of_nonpos (sub_nonpos.2 hyc),
        abs_of_nonneg (sub_nonneg.2 hyx)]; ring

/-- For `c, x ∈ [0, 1]` and any `y ∈ ℝ`, the `[0, 1]` inner product of `anchoredFeature1D` equals
`anchoredKernel1D c x y`. -/
theorem setIntegral_anchoredFeature1D_mul {c x : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    ∫ t in Icc (0 : ℝ) 1, anchoredFeature1D c x t * anchoredFeature1D c y t =
      anchoredKernel1D c x y := by
  rw [← integral_anchoredFeature1D_mul c x y, ← integral_indicator measurableSet_Icc]
  refine congrArg (integral volume) (funext fun t ↦ ?_)
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact indicator_of_mem ht _
  · rw [indicator_of_notMem ht]
    have ht' : t < 0 ∨ 1 < t := by rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht; exact ht
    have hx0 : anchoredFeature1D c x t = 0 := by
      rw [anchoredFeature1D_def]
      split_ifs with h1 h2
      · linarith [h1.1, h2.2]
      · rcases ht' with hlt | hgt
        · linarith [hc.1, h1.1]
        · linarith [hx.2, h1.2]
      · rename_i h2'
        rcases ht' with hlt | hgt
        · linarith [hx.1, h2'.1]
        · linarith [hc.2, h2'.2]
      · ring
    rw [hx0, zero_mul]

private lemma integrable_finset_sum_real {ι T : Type*} [MeasurableSpace T] (μ : Measure T)
    (s : Finset ι) {g : ι → T → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun t ↦ ∑ i ∈ s, g i t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι T : Type*} [MeasurableSpace T] (μ : Measure T)
    (s : Finset ι) {g : ι → T → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ t, (∑ i ∈ s, g i t) ∂μ = ∑ i ∈ s, ∫ t, g i t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hga : Integrable (g a) μ := hg a (Finset.mem_insert_self a s)
    have hgs : Integrable (fun t ↦ ∑ i ∈ s, g i t) μ :=
      integrable_finset_sum_real μ s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hga hgs, ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

private lemma posSemidef_of_integral_mul.{u} {Ω : Type u} {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (φ : Ω → T → ℝ) {K : Ω → Ω → ℝ}
    (hint : ∀ x y : Ω, Integrable (fun t ↦ φ x t * φ y t) μ)
    (hK : ∀ x y : Ω, K x y = ∫ t, φ x t * φ y t ∂μ) :
    Matrix.PosSemidef K := by
  rw [TauCeti.posSemidef_iff_finite_sum.{0, u, u}]
  refine ⟨fun a b ↦ ?_, fun {ι} _ v a ↦ ?_⟩
  · simp only [star_trivial, hK]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  · have hterm : ∀ i j : ι,
        star (a i) * K (v i) (v j) * a j = ∫ t, (a i * φ (v i) t) * (a j * φ (v j) t) ∂μ :=
      fun i j ↦ by
        rw [star_trivial, hK, ← integral_const_mul, ← integral_mul_const]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hint_ij : ∀ i j : ι,
        Integrable (fun t ↦ (a i * φ (v i) t) * (a j * φ (v j) t)) μ := fun i j ↦
      ((hint (v i) (v j)).const_mul (a i * a j)).congr
        (Filter.Eventually.of_forall fun _ ↦ by ring)
    simp_rw [hterm]
    have hsum1 : ∀ i : ι,
        ∑ j : ι, ∫ t, (a i * φ (v i) t) * (a j * φ (v j) t) ∂μ =
          ∫ t, (∑ j : ι, (a i * φ (v i) t) * (a j * φ (v j) t)) ∂μ := fun i ↦
      (integral_finset_sum_real μ Finset.univ fun j _ ↦ hint_ij i j).symm
    simp_rw [hsum1]
    rw [← integral_finset_sum_real μ Finset.univ fun i _ ↦
      integrable_finset_sum_real μ Finset.univ fun j _ ↦ hint_ij i j]
    refine integral_nonneg fun t ↦ ?_
    have hsq : (∑ i : ι, ∑ j : ι, (a i * φ (v i) t) * (a j * φ (v j) t)) =
        (∑ i : ι, a i * φ (v i) t) ^ 2 := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsq]
    exact sq_nonneg _

/-- Positive semidefiniteness of `anchoredKernel1D c` on all of `ℝ` for any anchor `c : ℝ`. -/
theorem posSemidef_anchoredKernel1D (c : ℝ) :
    Matrix.PosSemidef (anchoredKernel1D c) :=
  posSemidef_of_integral_mul volume (anchoredFeature1D c)
    (integrable_anchoredFeature1D_mul c) (fun x y ↦ (integral_anchoredFeature1D_mul c x y).symm)

/-- One-dimensional clamped feature `t - 1_{(clamp_{[0, 1]}(x), ∞)}(t)` for the unanchored
Sobolev kernel. -/
noncomputable def unanchoredFeature1D (x t : ℝ) : ℝ :=
  t - if max 0 (min 1 x) < t then 1 else 0

/-- Definitional unfolding of `QMC.unanchoredFeature1D`. -/
theorem unanchoredFeature1D_def (x t : ℝ) :
    unanchoredFeature1D x t = t - if max 0 (min 1 x) < t then 1 else 0 := by
  rfl

/-- One-dimensional unanchored Sobolev reproducing kernel defined as the `L^2([0, 1])` inner
product of `unanchoredFeature1D`. -/
noncomputable def unanchoredKernel1D (x y : ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, unanchoredFeature1D x t * unanchoredFeature1D y t

/-- Definitional unfolding of `QMC.unanchoredKernel1D`. -/
theorem unanchoredKernel1D_def (x y : ℝ) :
    unanchoredKernel1D x y =
      ∫ t in Icc (0 : ℝ) 1, unanchoredFeature1D x t * unanchoredFeature1D y t := by
  rfl

/-- Symmetry of `QMC.unanchoredKernel1D`. -/
theorem unanchoredKernel1D_symm (x y : ℝ) :
    unanchoredKernel1D x y = unanchoredKernel1D y x := by
  rw [unanchoredKernel1D, unanchoredKernel1D]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_comm _ _

private lemma integrableOn_unanchoredFeature1D_mul (x y : ℝ) :
    IntegrableOn (fun t : ℝ ↦ unanchoredFeature1D x t * unanchoredFeature1D y t)
      (Icc (0 : ℝ) 1) volume := by
  have hmeas_feat : ∀ z : ℝ, Measurable (unanchoredFeature1D z) := fun z ↦ by
    have heq : unanchoredFeature1D z =
        fun t : ℝ ↦ t - (Ioi (max 0 (min 1 z))).indicator (fun _ ↦ (1 : ℝ)) t := by
      ext t; simp [unanchoredFeature1D, Set.indicator, Set.mem_Ioi]
    rw [heq]
    exact measurable_id.sub (measurable_const.indicator measurableSet_Ioi)
  refine Integrable.mono'
    (integrableOn_const (C := (4 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
    ((hmeas_feat x).mul (hmeas_feat y)).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  have habs : ∀ z : ℝ, |unanchoredFeature1D z t| ≤ 2 := fun z ↦ by
    rw [unanchoredFeature1D_def]
    split_ifs <;> exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  nlinarith [habs x, habs y, abs_nonneg (unanchoredFeature1D x t),
    abs_nonneg (unanchoredFeature1D y t)]

/-- Positive semidefiniteness of `unanchoredKernel1D` on all of `ℝ`. -/
theorem posSemidef_unanchoredKernel1D :
    Matrix.PosSemidef unanchoredKernel1D :=
  posSemidef_of_integral_mul (volume.restrict (Icc (0 : ℝ) 1)) unanchoredFeature1D
    integrableOn_unanchoredFeature1D_mul (fun _ _ ↦ rfl)

private lemma setIntegral_Icc_mul_indicator_Ioi {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ t in Icc (0 : ℝ) 1, t * (Ioi u).indicator (fun _ ↦ (1 : ℝ)) t = (1 - u ^ 2) / 2 := by
  have hind : EqOn (fun t : ℝ ↦ t * (Ioi u).indicator (fun _ ↦ (1 : ℝ)) t)
      ((Ioc u 1).indicator fun t ↦ t) (Icc (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only
    by_cases htu : u < t
    · rw [indicator_of_mem (Set.mem_Ioi.2 htu), indicator_of_mem (Set.mem_Ioc.2 ⟨htu, ht.2⟩),
        mul_one]
    · rw [indicator_of_notMem (fun h : t ∈ Ioi u ↦ htu h),
        indicator_of_notMem (fun h : t ∈ Ioc u 1 ↦ htu h.1), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Icc hind, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Icc_self.trans (Icc_subset_Icc hu.1 le_rfl)),
    ← intervalIntegral.integral_of_le hu.2]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t ^ 2 / 2) (f' := fun t : ℝ ↦ t) (a := u) (b := 1)
    (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t).div_const 2)
    (continuous_id.intervalIntegrable u 1)
  linarith

private lemma integrableOn_Icc_mul_indicator_Ioi (u : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t * (Ioi u).indicator (fun _ ↦ (1 : ℝ)) t)
      (Icc (0 : ℝ) 1) volume := by
  refine Integrable.mono'
    (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
    (measurable_id.mul (measurable_const.indicator measurableSet_Ioi)).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_
  rw [Real.norm_eq_abs]
  by_cases h : u < t
  · rw [indicator_of_mem (Set.mem_Ioi.2 h), mul_one, abs_of_nonneg ht.1]; exact ht.2
  · rw [indicator_of_notMem (fun hm : t ∈ Ioi u ↦ h hm), mul_zero, abs_zero]; norm_num

/-- Closed-form Bernoulli representation of `unanchoredKernel1D` on `[0, 1]^2`:
`unanchoredKernel1D x y = (1 / 2) B_2(|x - y|) + (x - 1 / 2)(y - 1 / 2)`. -/
theorem unanchoredKernel1D_eq_bernoulli {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    unanchoredKernel1D x y =
      (1 / 2 : ℝ) * bernoulliFun 2 |x - y| + (x - 1 / 2) * (y - 1 / 2) := by
  have hclamp_x : max 0 (min 1 x) = x := by rw [min_eq_right hx.2, max_eq_right hx.1]
  have hclamp_y : max 0 (min 1 y) = y := by rw [min_eq_right hy.2, max_eq_right hy.1]
  let ix : ℝ → ℝ := (Ioi x).indicator (fun _ ↦ (1 : ℝ))
  let iy : ℝ → ℝ := (Ioi y).indicator (fun _ ↦ (1 : ℝ))
  let gx : ℝ → ℝ := fun t ↦ t * ix t
  let gy : ℝ → ℝ := fun t ↦ t * iy t
  let gm : ℝ → ℝ := (Ioi (max x y)).indicator (fun _ ↦ (1 : ℝ))
  let gt2 : ℝ → ℝ := fun t ↦ t ^ 2
  have hpt : EqOn (fun t ↦ unanchoredFeature1D x t * unanchoredFeature1D y t)
      (((gt2 - gx) - gy) + gm) (Icc (0 : ℝ) 1) := fun t _ ↦ by
    simp only [unanchoredFeature1D_def, hclamp_x, hclamp_y, gt2, gx, gy, gm, ix, iy,
      Pi.add_apply, Pi.sub_apply, Set.indicator, Set.mem_Ioi]
    by_cases htx : x < t <;> by_cases hty : y < t
    · have hmax : max x y < t := max_lt htx hty
      simp [htx, hty, hmax]; ring
    · have hmax : ¬ max x y < t := fun h ↦ hty ((le_max_right x y).trans_lt h)
      simp [htx, hty, hmax]; ring
    · have hmax : ¬ max x y < t := fun h ↦ htx ((le_max_left x y).trans_lt h)
      simp [htx, hty, hmax]; ring
    · have hmax : ¬ max x y < t := fun h ↦ htx ((le_max_left x y).trans_lt h)
      simp [htx, hty, hmax]; ring
  have hint_t2 : IntegrableOn gt2 (Icc (0 : ℝ) 1) volume :=
    (continuous_pow 2).continuousOn.integrableOn_Icc
  have hint_ix : IntegrableOn gx (Icc (0 : ℝ) 1) volume := integrableOn_Icc_mul_indicator_Ioi x
  have hint_iy : IntegrableOn gy (Icc (0 : ℝ) 1) volume := integrableOn_Icc_mul_indicator_Ioi y
  have hint_im : IntegrableOn gm (Icc (0 : ℝ) 1) volume :=
    Integrable.mono'
      (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
      (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        simp only [gm, Set.indicator]; split_ifs <;> norm_num)
  rw [unanchoredKernel1D, setIntegral_congr_fun measurableSet_Icc hpt]
  have h1 : ∫ t in Icc (0 : ℝ) 1, (gt2 - gx - gy + gm) t =
      (∫ t in Icc (0 : ℝ) 1, (gt2 - gx - gy) t) + ∫ t in Icc (0 : ℝ) 1, gm t :=
    integral_add ((hint_t2.sub hint_ix).sub hint_iy) hint_im
  have h2 : ∫ t in Icc (0 : ℝ) 1, (gt2 - gx - gy) t =
      (∫ t in Icc (0 : ℝ) 1, (gt2 - gx) t) - ∫ t in Icc (0 : ℝ) 1, gy t :=
    integral_sub (hint_t2.sub hint_ix) hint_iy
  have h3 : ∫ t in Icc (0 : ℝ) 1, (gt2 - gx) t =
      (∫ t in Icc (0 : ℝ) 1, gt2 t) - ∫ t in Icc (0 : ℝ) 1, gx t :=
    integral_sub hint_t2 hint_ix
  rw [h1, h2, h3, setIntegral_Icc_mul_indicator_Ioi hx, setIntegral_Icc_mul_indicator_Ioi hy]
  have ht2_val : ∫ t in Icc (0 : ℝ) 1, gt2 t = 1 / 3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t ^ 3 / 3) (f' := gt2) (a := 0) (b := 1)
      (fun t _ ↦ by simpa [gt2] using (hasDerivAt_pow 3 t).div_const 3)
      ((continuous_pow 2).intervalIntegrable 0 1)
    linarith
  have him_val : ∫ t in Icc (0 : ℝ) 1, gm t = 1 - max x y := by
    have hinter : Ioi (max x y) ∩ Icc (0 : ℝ) 1 = Ioc (max x y) 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨(hx.1.trans (le_max_left x y)).trans h.1.le,
        h.2⟩⟩⟩
    rw [setIntegral_indicator measurableSet_Ioi, inter_comm, hinter, setIntegral_const,
      smul_eq_mul, mul_one, Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.2 (max_le hx.2 hy.2))]
  rw [ht2_val, him_val, bernoulliFun_two, sq_abs]
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, abs_of_nonpos (sub_nonpos.2 hxy)]; ring
  · rw [max_eq_left hyx, abs_of_nonneg (sub_nonneg.2 hyx)]; ring

private lemma anchored_ftc_one_dim {f f' : ℝ → ℝ} {c x : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf' : ContinuousOn f' (Icc (0 : ℝ) 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t) :
    f x = f c + ∫ t in Icc (0 : ℝ) 1, f' t * anchoredFeature1D c x t := by
  rcases le_or_gt c x with hcx | hxc
  · have hsub : Icc c x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc.1 hx.2
    have hpt : EqOn (fun t ↦ f' t * anchoredFeature1D c x t)
        ((Ico c x).indicator f') (Icc (0 : ℝ) 1) := fun t _ ↦ by
      have hnot : ¬ (x ≤ t ∧ t < c) := fun h ↦ by linarith
      simp only [anchoredFeature1D_def, Set.indicator, Set.mem_Ico, hnot, ↓reduceIte, sub_zero]
      split_ifs <;> ring
    rw [setIntegral_congr_fun measurableSet_Icc hpt, setIntegral_indicator measurableSet_Ico,
      inter_eq_self_of_subset_right (Ico_subset_Icc_self.trans hsub),
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcx,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcx (hf.mono hsub)
        (fun t ht ↦ hderiv t ⟨lt_of_le_of_lt hc.1 ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hcx).2 (hf'.mono hsub).integrableOn_Icc)]
    ring
  · have hsub : Icc x c ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx.1 hc.2
    have hpt : EqOn (fun t ↦ f' t * anchoredFeature1D c x t)
        (fun t ↦ -(Ico x c).indicator f' t) (Icc (0 : ℝ) 1) := fun t _ ↦ by
      have hnot : ¬ (c ≤ t ∧ t < x) := fun h ↦ by linarith
      simp only [anchoredFeature1D_def, Set.indicator, Set.mem_Ico, hnot, ↓reduceIte, zero_sub]
      split_ifs <;> ring
    rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_neg,
      setIntegral_indicator measurableSet_Ico,
      inter_eq_self_of_subset_right (Ico_subset_Icc_self.trans hsub),
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxc.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxc.le (hf.mono hsub)
        (fun t ht ↦ hderiv t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hc.2⟩)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hxc.le).2
          (hf'.mono hsub).integrableOn_Icc)]
    ring

private lemma unanchored_ftc_one_dim {f f' : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf' : ContinuousOn f' (Icc (0 : ℝ) 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t) :
    f x = (∫ t in Icc (0 : ℝ) 1, f t) +
      ∫ t in Icc (0 : ℝ) 1, f' t * unanchoredFeature1D x t := by
  have hclamp : max 0 (min 1 x) = x := by rw [min_eq_right hx.2, max_eq_right hx.1]
  have hpt : EqOn (fun t ↦ f' t * unanchoredFeature1D x t)
      (fun t ↦ t * f' t - (Ioc x 1).indicator f' t) (Icc (0 : ℝ) 1) := fun t ht ↦ by
    simp only [unanchoredFeature1D_def, hclamp, Set.indicator, Set.mem_Ioc]
    by_cases hxt : x < t
    · simp [hxt, ht.2]; ring
    · simp [hxt]; ring
  have hint_tf' : IntegrableOn (fun t : ℝ ↦ t * f' t) (Icc (0 : ℝ) 1) volume :=
    (continuousOn_id.mul hf').integrableOn_Icc
  have hint_ind : IntegrableOn ((Ioc x 1).indicator f') (Icc (0 : ℝ) 1) volume :=
    Integrable.mono' (hf'.integrableOn_Icc.norm)
      (hf'.integrableOn_Icc.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Filter.Eventually.of_forall fun t ↦ by
        simp only [Set.indicator]; split_ifs <;> simp)
  rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_sub hint_tf' hint_ind]
  have hparts : ∫ t in Icc (0 : ℝ) 1, (f t + t * f' t) = f 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hint_rhs : IntegrableOn (fun t : ℝ ↦ t • f' t + (1 : ℝ) • f t) (Icc (0 : ℝ) 1) volume :=
      (hf.integrableOn_Icc.add hint_tf').congr_fun
        (fun t _ ↦ by simp [smul_eq_mul, add_comm]) measurableSet_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := (fun t : ℝ ↦ t) • f) (f' := fun t : ℝ ↦ t • f' t + (1 : ℝ) • f t) zero_le_one
      (continuousOn_id.smul hf)
      (fun t ht ↦ (hasDerivAt_id' t).smul (hderiv t ht))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hint_rhs)
    have hcongr : ∫ y in (0 : ℝ)..1, (y • f' y + (1 : ℝ) • f y) =
        ∫ y in (0 : ℝ)..1, (f y + y * f' y) :=
      intervalIntegral.integral_congr fun y _ ↦ by simp [smul_eq_mul, add_comm]
    rw [← hcongr, hftc]
    simp
  have htf'_val : ∫ t in Icc (0 : ℝ) 1, t * f' t = f 1 - ∫ t in Icc (0 : ℝ) 1, f t := by
    rw [integral_add hf.integrableOn_Icc hint_tf'] at hparts; linarith
  have hind_val : ∫ t in Icc (0 : ℝ) 1, (Ioc x 1).indicator f' t = f 1 - f x := by
    have hsub : Icc x 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx.1 le_rfl
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Icc_self.trans hsub),
      ← intervalIntegral.integral_of_le hx.2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 (hf.mono hsub)
      (fun t ht ↦ hderiv t ⟨lt_of_le_of_lt hx.1 ht.1, ht.2⟩)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.2).2 (hf'.mono hsub).integrableOn_Icc)
  rw [htf'_val, hind_val]
  ring

private lemma contDiffOn_one_derivWithin_props {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1)) :
    ContinuousOn f (Icc (0 : ℝ) 1) ∧
      ContinuousOn (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (derivWithin f (Icc (0 : ℝ) 1) t) t := by
  refine ⟨hf.continuousOn,
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc (zero_lt_one' ℝ)) le_rfl, fun t ht ↦ ?_⟩
  have hmem : Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hdiff : DifferentiableAt ℝ f t :=
    (hf.differentiableOn (by simp) t (Ioo_subset_Icc_self ht)).differentiableAt hmem
  rw [derivWithin_of_mem_nhds hmem]
  exact hdiff.hasDerivAt

/-- One-dimensional anchored reproducing identity for `f ∈ C^1([0, 1])` with anchor `c ∈ [0, 1]`. -/
theorem anchored_reproducing_one_dim {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    {c x : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    f x = f c +
      ∫ t in Icc (0 : ℝ) 1, derivWithin f (Icc (0 : ℝ) 1) t * anchoredFeature1D c x t := by
  rcases contDiffOn_one_derivWithin_props hf with ⟨hc0, hc1, hd⟩
  exact anchored_ftc_one_dim hc hx hc0 hc1 hd

/-- One-dimensional unanchored reproducing identity for `f ∈ C^1([0, 1])`. -/
theorem unanchored_reproducing_one_dim {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    f x = (∫ t in Icc (0 : ℝ) 1, f t) +
      ∫ t in Icc (0 : ℝ) 1, derivWithin f (Icc (0 : ℝ) 1) t * unanchoredFeature1D x t := by
  rcases contDiffOn_one_derivWithin_props hf with ⟨hc0, hc1, hd⟩
  exact unanchored_ftc_one_dim hx hc0 hc1 hd

private lemma sum_finset_fin_succ {d : ℕ} (H : Finset (Fin (d + 1)) → ℝ) :
    let emb : Fin d ↪ Fin (d + 1) := ⟨Fin.succ, Fin.succ_injective d⟩
    ∑ ν : Finset (Fin (d + 1)), H ν =
      (∑ ν' : Finset (Fin d), H (ν'.map emb)) +
        ∑ ν' : Finset (Fin d), H (insert 0 (ν'.map emb)) := by
  intro emb
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ν : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∉ ν)]
  congr 1
  · symm
    refine Finset.sum_bij (fun ν' _ ↦ ν'.map emb)
      (fun ν' _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [emb]⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective emb h)
      (fun ν hν ↦ ?_) (fun _ _ ↦ rfl)
    have h0 : (0 : Fin (d + 1)) ∉ ν := (Finset.mem_filter.1 hν).2
    refine ⟨ν.preimage Fin.succ (Fin.succ_injective d).injOn, Finset.mem_univ _, ?_⟩
    ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [emb, h0]
    · simp [emb]
  · symm
    refine Finset.sum_bij (fun ν' _ ↦ insert 0 (ν'.map emb))
      (fun ν' _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩)
      (fun ν₁ _ ν₂ _ h ↦ ?_)
      (fun ν hν ↦ ?_) (fun _ _ ↦ rfl)
    · have h0₁ : (0 : Fin (d + 1)) ∉ ν₁.map emb := by simp [emb]
      have h0₂ : (0 : Fin (d + 1)) ∉ ν₂.map emb := by simp [emb]
      have her := congrArg (fun s : Finset (Fin (d + 1)) ↦ s.erase 0) h
      simp only [Finset.erase_insert h0₁, Finset.erase_insert h0₂] at her
      exact Finset.map_injective emb her
    · have h0 : (0 : Fin (d + 1)) ∈ ν := by simpa using (Finset.mem_filter.1 hν).2
      refine ⟨ν.preimage Fin.succ (Fin.succ_injective d).injOn, Finset.mem_univ _, ?_⟩
      ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [h0]
      · simp [emb]

private lemma integrableOn_mul_prod_feature {d : ℕ} {G : (Fin d → ℝ) → ℝ}
    (hG : ContinuousOn G (unitCube d)) {φ : Fin d → ℝ → ℝ}
    (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_bd : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, |φ j u| ≤ 2) (ν : Finset (Fin d)) :
    IntegrableOn (fun t : Fin d → ℝ ↦ G t * ∏ j ∈ ν, φ j (t j)) (unitCube d) volume := by
  have hG_int : IntegrableOn G (unitCube d) volume := integrableOn_unitCube_of_continuousOn hG
  have hprod_meas : Measurable (fun t : Fin d → ℝ ↦ ∏ j ∈ ν, φ j (t j)) :=
    Finset.measurable_prod ν fun j _ ↦ (hφ_meas j).comp (measurable_pi_apply j)
  refine Integrable.mono' (hG_int.norm.mul_const ((2 : ℝ) ^ ν.card))
    (hG_int.aestronglyMeasurable.mul hprod_meas.aestronglyMeasurable) ?_
  refine (ae_restrict_mem (measurableSet_unitCube d)).mono fun t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    ∏ j ∈ ν, |φ j (t j)| ≤ ∏ _j ∈ ν, (2 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        (fun j _ ↦ hφ_bd j (t j) (ht j (Set.mem_univ j)))
    _ = (2 : ℝ) ^ ν.card := by simp

private lemma measurable_anchoredFeature1D (c x : ℝ) : Measurable (anchoredFeature1D c x) := by
  rw [anchoredFeature1D_eq_indicator]
  exact (measurable_const.indicator measurableSet_Ico).sub
    (measurable_const.indicator measurableSet_Ico)

private lemma abs_anchoredFeature1D_le_two (c x t : ℝ) : |anchoredFeature1D c x t| ≤ 2 := by
  rw [anchoredFeature1D_def]
  split_ifs <;> norm_num

private lemma measurable_unanchoredFeature1D (x : ℝ) : Measurable (unanchoredFeature1D x) := by
  have heq : unanchoredFeature1D x =
      fun t : ℝ ↦ t - (Ioi (max 0 (min 1 x))).indicator (fun _ ↦ (1 : ℝ)) t := by
    ext t; simp [unanchoredFeature1D_def, Set.indicator, Set.mem_Ioi]
  rw [heq]
  exact measurable_id.sub (measurable_const.indicator measurableSet_Ioi)

private lemma abs_unanchoredFeature1D_le_two (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |unanchoredFeature1D x t| ≤ 2 := by
  rw [unanchoredFeature1D_def]
  split_ifs <;> exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma subsetMultiIndex_le_one {d : ℕ} (ν : Finset (Fin d)) (i : Fin d) :
    subsetMultiIndex ν i ≤ 1 := by
  rw [subsetMultiIndex_apply]; split_ifs <;> omega

private lemma anchorPoint_mem_unitCube {d : ℕ} (ν : Finset (Fin d)) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    anchorPoint ν c x ∈ unitCube d := by
  intro j _
  rw [anchorPoint_apply]
  split_ifs
  · exact hx j (Set.mem_univ j)
  · exact hc

private lemma continuous_anchorPoint {d : ℕ} (ν : Finset (Fin d)) (c : ℝ) :
    Continuous (anchorPoint ν c) := by
  refine continuous_pi fun j ↦ ?_
  simp only [anchorPoint_apply]
  split_ifs
  · exact continuous_apply j
  · exact continuous_const

/-- Multivariate anchored ANOVA reproducing identity on `[0, 1]^d` for any `f` satisfying
`IsMixedSmooth 1 f` and anchor `c ∈ [0, 1]`. -/
theorem anchored_anova_reproducing :
    ∀ {d : ℕ} {f : (Fin d → ℝ) → ℝ}, IsMixedSmooth 1 f →
      ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → ∀ {y : Fin d → ℝ}, y ∈ unitCube d →
        f y = ∑ ν : Finset (Fin d),
          ∫ t in unitCube d,
            mixedPartialDeriv (subsetMultiIndex ν) f (anchorPoint ν c t) *
              ∏ j ∈ ν, anchoredFeature1D c (y j) (t j)
  | 0, f, _, c, _, y, _ => by
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext ν; simp [Finset.eq_empty_of_forall_notMem]
    rw [huniv, Finset.sum_singleton]
    have hprod : ∀ t : Fin 0 → ℝ, (∏ j ∈ (∅ : Finset (Fin 0)), anchoredFeature1D c (y j) (t j)) =
        1 := fun _ ↦ Finset.prod_empty
    simp only [hprod, mul_one, subsetMultiIndex_empty, setIntegral_unitCube_zero,
      mixedPartialDeriv_zero_order]
    exact congrArg f (Subsingleton.elim y _)
  | d + 1, f, hf, c, hc, y, hy => by
    let emb : Fin d ↪ Fin (d + 1) := ⟨Fin.succ, Fin.succ_injective d⟩
    have hy0 : y 0 ∈ Icc (0 : ℝ) 1 := hy 0 (Set.mem_univ 0)
    have hytail : Fin.tail y ∈ unitCube d := tail_mem_unitCube hy
    rw [sum_finset_fin_succ]
    have hsum0 : ∑ ν' : Finset (Fin d),
        (∫ t in unitCube (d + 1),
          mixedPartialDeriv (subsetMultiIndex (ν'.map emb)) f
            (anchorPoint (ν'.map emb) c t) *
            ∏ j ∈ ν'.map emb, anchoredFeature1D c (y j) (t j)) =
        f (Fin.cons c (Fin.tail y)) := by
      rw [anchored_anova_reproducing (hf.2.2 c hc) hc hytail]
      refine Finset.sum_congr rfl fun ν' _ ↦ ?_
      have hsub_idx : subsetMultiIndex (ν'.map emb) = Fin.cons 0 (subsetMultiIndex ν') := by
        ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [subsetMultiIndex, emb]
      have hG_cont : ContinuousOn
          (fun t : Fin (d + 1) → ℝ ↦
            mixedPartialDeriv (subsetMultiIndex (ν'.map emb)) f
              (anchorPoint (ν'.map emb) c t)) (unitCube (d + 1)) :=
        (hf.1 _ (subsetMultiIndex_le_one _)).comp (continuous_anchorPoint _ c).continuousOn
          (fun _ ht ↦ anchorPoint_mem_unitCube _ hc ht)
      have hint := integrableOn_mul_prod_feature hG_cont
        (fun j ↦ measurable_anchoredFeature1D c (y j))
        (fun j u _ ↦ abs_anchoredFeature1D_le_two c (y j) u) (ν'.map emb)
      rw [setIntegral_unitCube_succ hint]
      have hconst : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          (∫ z in unitCube d,
            mixedPartialDeriv (subsetMultiIndex (ν'.map emb)) f
              (anchorPoint (ν'.map emb) c (Fin.cons s z)) *
              ∏ j ∈ ν'.map emb, anchoredFeature1D c (y j) ((Fin.cons s z : Fin (d + 1) → ℝ) j)) =
          ∫ z in unitCube d,
            mixedPartialDeriv (subsetMultiIndex ν') (fun w ↦ f (Fin.cons c w))
              (anchorPoint ν' c z) *
              ∏ i ∈ ν', anchoredFeature1D c (Fin.tail y i) (z i) := fun s _ ↦ by
        refine setIntegral_congr_fun (measurableSet_unitCube d) fun z _ ↦ ?_
        have hanc : anchorPoint (ν'.map emb) c (Fin.cons s z) =
            Fin.cons c (anchorPoint ν' c z) := by
          ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [anchorPoint, emb]
        rw [hanc, hsub_idx, mixedPartialDeriv_cons, iteratedDeriv_zero, Finset.prod_map]
        congr 1
      rw [intervalIntegral.integral_congr hconst, intervalIntegral.integral_const, sub_zero,
        one_smul]
    have hsum1 : ∑ ν' : Finset (Fin d),
        (∫ t in unitCube (d + 1),
          mixedPartialDeriv (subsetMultiIndex (insert 0 (ν'.map emb))) f
            (anchorPoint (insert 0 (ν'.map emb)) c t) *
            ∏ j ∈ insert 0 (ν'.map emb), anchoredFeature1D c (y j) (t j)) =
        f y - f (Fin.cons c (Fin.tail y)) := by
      have hy_cons : f y = f (Fin.cons (y 0) (Fin.tail y)) := by rw [Fin.cons_self_tail]
      rw [hy_cons, anchored_anova_reproducing (hf.2.2 (y 0) hy0) hc hytail,
        anchored_anova_reproducing (hf.2.2 c hc) hc hytail, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν' _ ↦ ?_
      have h0_not : (0 : Fin (d + 1)) ∉ ν'.map emb := by simp [emb]
      have hsub_idx1 : subsetMultiIndex (insert 0 (ν'.map emb)) =
          Fin.cons 1 (subsetMultiIndex ν') := by
        ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [subsetMultiIndex, emb]
      have hG_cont1 : ContinuousOn
          (fun t : Fin (d + 1) → ℝ ↦
            mixedPartialDeriv (subsetMultiIndex (insert 0 (ν'.map emb))) f
              (anchorPoint (insert 0 (ν'.map emb)) c t)) (unitCube (d + 1)) :=
        (hf.1 _ (subsetMultiIndex_le_one _)).comp (continuous_anchorPoint _ c).continuousOn
          (fun _ ht ↦ anchorPoint_mem_unitCube _ hc ht)
      have hint1 := integrableOn_mul_prod_feature hG_cont1
        (fun j ↦ measurable_anchoredFeature1D c (y j))
        (fun j u _ ↦ abs_anchoredFeature1D_le_two c (y j) u) (insert 0 (ν'.map emb))
      rw [setIntegral_unitCube_succ_swap hint1]
      have hslice_int : ∀ s ∈ Icc (0 : ℝ) 1,
          IntegrableOn
            (fun z : Fin d → ℝ ↦
              mixedPartialDeriv (subsetMultiIndex ν') (fun w ↦ f (Fin.cons s w))
                (anchorPoint ν' c z) *
                ∏ i ∈ ν', anchoredFeature1D c (Fin.tail y i) (z i))
            (unitCube d) volume := fun s hs ↦ by
        have hcont_s : ContinuousOn
            (fun z : Fin d → ℝ ↦
              mixedPartialDeriv (subsetMultiIndex ν') (fun w ↦ f (Fin.cons s w))
                (anchorPoint ν' c z)) (unitCube d) := by
          have hm : Continuous
              (fun z : Fin d → ℝ ↦ (Fin.cons s (anchorPoint ν' c z) : Fin (d + 1) → ℝ)) :=
            continuous_finCons continuous_const (continuous_anchorPoint ν' c)
          exact ((hf.1 (Fin.cons 0 (subsetMultiIndex ν'))
            (fun j ↦ Fin.cases (Nat.zero_le 1) (subsetMultiIndex_le_one ν') j)).comp
            hm.continuousOn fun z hz ↦
              cons_mem_unitCube hs (anchorPoint_mem_unitCube ν' hc hz)).congr
            fun z _ ↦ by
              dsimp only [Function.comp_apply]
              rw [mixedPartialDeriv_cons, iteratedDeriv_zero]
        exact integrableOn_mul_prod_feature hcont_s
          (fun i ↦ measurable_anchoredFeature1D c (Fin.tail y i))
          (fun i u _ ↦ abs_anchoredFeature1D_le_two c (Fin.tail y i) u) ν'
      rw [← integral_sub (hslice_int (y 0) hy0) (hslice_int c hc)]
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun z hz ↦ ?_
      let zc : Fin d → ℝ := anchorPoint ν' c z
      have hzc : zc ∈ unitCube d := anchorPoint_mem_unitCube ν' hc hz
      have hprod_split : ∀ s : ℝ,
          ∏ j ∈ insert 0 (ν'.map emb),
              anchoredFeature1D c (y j) ((Fin.cons s z : Fin (d + 1) → ℝ) j) =
            anchoredFeature1D c (y 0) s *
              ∏ i ∈ ν', anchoredFeature1D c (Fin.tail y i) (z i) := fun s ↦ by
        rw [Finset.prod_insert h0_not, Finset.prod_map]
        congr 1
      have hinner_congr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          mixedPartialDeriv (subsetMultiIndex (insert 0 (ν'.map emb))) f
              (anchorPoint (insert 0 (ν'.map emb)) c (Fin.cons s z)) *
              (∏ j ∈ insert 0 (ν'.map emb),
                anchoredFeature1D c (y j) ((Fin.cons s z : Fin (d + 1) → ℝ) j)) =
            (mixedPartialDeriv (Fin.cons 1 (subsetMultiIndex ν')) f (Fin.cons s zc) *
              anchoredFeature1D c (y 0) s) *
              ∏ i ∈ ν', anchoredFeature1D c (Fin.tail y i) (z i) := fun s _ ↦ by
        have hanc : anchorPoint (insert 0 (ν'.map emb)) c (Fin.cons s z) = Fin.cons s zc := by
          ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [anchorPoint, emb, zc]
        rw [hanc, hsub_idx1, hprod_split s, mul_assoc]
      rw [intervalIntegral.integral_congr hinner_congr, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      have h0_cont : ContinuousOn
          (fun s : ℝ ↦ mixedPartialDeriv (Fin.cons 0 (subsetMultiIndex ν')) f (Fin.cons s zc))
          (Icc (0 : ℝ) 1) :=
        (hf.1 (Fin.cons 0 (subsetMultiIndex ν'))
          (fun j ↦ Fin.cases (Nat.zero_le 1) (subsetMultiIndex_le_one ν') j)).comp
          (continuous_finCons (X := ℝ) (s := d) continuous_id continuous_const).continuousOn
          fun s hs ↦ cons_mem_unitCube hs hzc
      have h1_cont : ContinuousOn
          (fun s : ℝ ↦ mixedPartialDeriv (Fin.cons 1 (subsetMultiIndex ν')) f (Fin.cons s zc))
          (Icc (0 : ℝ) 1) :=
        (hf.1 (Fin.cons 1 (subsetMultiIndex ν'))
          (fun j ↦ Fin.cases le_rfl (subsetMultiIndex_le_one ν') j)).comp
          (continuous_finCons (X := ℝ) (s := d) continuous_id continuous_const).continuousOn
          fun s hs ↦ cons_mem_unitCube hs hzc
      have hftc := anchored_ftc_one_dim hc hy0 h0_cont h1_cont
        (hf.2.1 0 (subsetMultiIndex ν') zero_lt_one (subsetMultiIndex_le_one ν') zc hzc)
      have hval : ∫ s in Icc (0 : ℝ) 1,
            mixedPartialDeriv (Fin.cons 1 (subsetMultiIndex ν')) f (Fin.cons s zc) *
              anchoredFeature1D c (y 0) s =
          mixedPartialDeriv (subsetMultiIndex ν') (fun w ↦ f (Fin.cons (y 0) w)) zc -
            mixedPartialDeriv (subsetMultiIndex ν') (fun w ↦ f (Fin.cons c w)) zc := by
        simp only [mixedPartialDeriv_cons, iteratedDeriv_zero] at hftc
        simp_rw [mixedPartialDeriv_cons]
        linarith
      rw [hval, sub_mul]
    rw [hsum0, hsum1]; ring

private lemma continuousOn_partialCubeIntegral_slice {d : ℕ} (ν' : Finset (Fin d))
    {G : ℝ → (Fin d → ℝ) → ℝ} (hG : ContinuousOn (Function.uncurry G) (Icc 0 1 ×ˢ unitCube d))
    {z : Fin d → ℝ} (hz : z ∈ unitCube d) :
    ContinuousOn (fun s : ℝ ↦ partialCubeIntegral ν' (G s) z) (Icc (0 : ℝ) 1) :=
  (continuousOn_partialCubeIntegral_param isCompact_Icc ν' hG).comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, hz⟩

/-- Multivariate unanchored (ANOVA) reproducing identity on `[0, 1]^d` for any `f` satisfying
`IsMixedSmooth 1 f`. -/
theorem unanchored_anova_reproducing :
    ∀ {d : ℕ} {f : (Fin d → ℝ) → ℝ}, IsMixedSmooth 1 f →
      ∀ {y : Fin d → ℝ}, y ∈ unitCube d →
        f y = ∑ ν : Finset (Fin d),
          ∫ t in unitCube d,
            partialCubeIntegral ν (mixedPartialDeriv (subsetMultiIndex ν) f) t *
              ∏ j ∈ ν, unanchoredFeature1D (y j) (t j)
  | 0, f, _, y, _ => by
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext ν; simp [Finset.eq_empty_of_forall_notMem]
    rw [huniv, Finset.sum_singleton]
    have hprod : ∀ t : Fin 0 → ℝ, (∏ j ∈ (∅ : Finset (Fin 0)), unanchoredFeature1D (y j) (t j)) =
        1 := fun _ ↦ Finset.prod_empty
    simp only [hprod, mul_one, subsetMultiIndex_empty, setIntegral_unitCube_zero,
      partialCubeIntegral_zero_dim, mixedPartialDeriv_zero_order]
    exact congrArg f (Subsingleton.elim y _)
  | d + 1, f, hf, y, hy => by
    let emb : Fin d ↪ Fin (d + 1) := ⟨Fin.succ, Fin.succ_injective d⟩
    have hy0 : y 0 ∈ Icc (0 : ℝ) 1 := hy 0 (Set.mem_univ 0)
    have hytail : Fin.tail y ∈ unitCube d := tail_mem_unitCube hy
    rw [sum_finset_fin_succ, ← Finset.sum_add_distrib]
    have hy_cons : f y = f (Fin.cons (y 0) (Fin.tail y)) := by rw [Fin.cons_self_tail]
    rw [hy_cons, unanchored_anova_reproducing (hf.2.2 (y 0) hy0) hytail]
    refine Finset.sum_congr rfl fun ν' _ ↦ ?_
    symm
    have h0_not : (0 : Fin (d + 1)) ∉ ν'.map emb := by simp [emb]
    have hpre0 : (ν'.map emb).preimage Fin.succ (Fin.succ_injective d).injOn = ν' := by
      ext i; simp [emb]
    have hpre1 : (insert 0 (ν'.map emb)).preimage Fin.succ (Fin.succ_injective d).injOn = ν' := by
      ext i; simp [emb]
    have hsub0 : subsetMultiIndex (ν'.map emb) = Fin.cons 0 (subsetMultiIndex ν') := by
      ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [subsetMultiIndex, emb]
    have hsub1 : subsetMultiIndex (insert 0 (ν'.map emb)) = Fin.cons 1 (subsetMultiIndex ν') := by
      ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [subsetMultiIndex, emb]
    have hG0_cont : ContinuousOn
        (partialCubeIntegral (ν'.map emb)
          (mixedPartialDeriv (subsetMultiIndex (ν'.map emb)) f)) (unitCube (d + 1)) :=
      continuousOn_partialCubeIntegral _ (hf.1 _ (subsetMultiIndex_le_one _))
    have hG1_cont : ContinuousOn
        (partialCubeIntegral (insert 0 (ν'.map emb))
          (mixedPartialDeriv (subsetMultiIndex (insert 0 (ν'.map emb))) f)) (unitCube (d + 1)) :=
      continuousOn_partialCubeIntegral _ (hf.1 _ (subsetMultiIndex_le_one _))
    have hint0 := integrableOn_mul_prod_feature hG0_cont
      (fun j ↦ measurable_unanchoredFeature1D (y j))
      (fun j _ hu ↦ abs_unanchoredFeature1D_le_two (y j) hu) (ν'.map emb)
    have hint1 := integrableOn_mul_prod_feature hG1_cont
      (fun j ↦ measurable_unanchoredFeature1D (y j))
      (fun j _ hu ↦ abs_unanchoredFeature1D_le_two (y j) hu) (insert 0 (ν'.map emb))
    let G0 : ℝ → (Fin d → ℝ) → ℝ :=
      fun s w ↦ mixedPartialDeriv (Fin.cons 0 (subsetMultiIndex ν')) f (Fin.cons s w)
    let G1 : ℝ → (Fin d → ℝ) → ℝ :=
      fun s w ↦ mixedPartialDeriv (Fin.cons 1 (subsetMultiIndex ν')) f (Fin.cons s w)
    have hmap_cons :
        Continuous (fun p : ℝ × (Fin d → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ)) :=
      continuous_finCons continuous_fst continuous_snd
    have hG0_joint : ContinuousOn (Function.uncurry G0) (Icc (0 : ℝ) 1 ×ˢ unitCube d) :=
      (hf.1 (Fin.cons 0 (subsetMultiIndex ν'))
        (fun j ↦ Fin.cases (Nat.zero_le 1) (subsetMultiIndex_le_one ν') j)).comp
        hmap_cons.continuousOn fun p hp ↦ cons_mem_unitCube hp.1 hp.2
    have hG1_joint : ContinuousOn (Function.uncurry G1) (Icc (0 : ℝ) 1 ×ˢ unitCube d) :=
      (hf.1 (Fin.cons 1 (subsetMultiIndex ν'))
        (fun j ↦ Fin.cases le_rfl (subsetMultiIndex_le_one ν') j)).comp
        hmap_cons.continuousOn fun p hp ↦ cons_mem_unitCube hp.1 hp.2
    let term0 : (Fin d → ℝ) → ℝ := fun z ↦
      (∫ s in (0 : ℝ)..1, partialCubeIntegral ν' (G0 s) z) *
        ∏ i ∈ ν', unanchoredFeature1D (Fin.tail y i) (z i)
    let term_y0 : (Fin d → ℝ) → ℝ := fun z ↦
      partialCubeIntegral ν' (mixedPartialDeriv (subsetMultiIndex ν')
        (fun w ↦ f (Fin.cons (y 0) w))) z *
        ∏ i ∈ ν', unanchoredFeature1D (Fin.tail y i) (z i)
    have hval0 : ∫ t in unitCube (d + 1),
          partialCubeIntegral (ν'.map emb)
            (mixedPartialDeriv (subsetMultiIndex (ν'.map emb)) f) t *
            ∏ j ∈ ν'.map emb, unanchoredFeature1D (y j) (t j) =
        ∫ z in unitCube d, term0 z := by
      rw [setIntegral_unitCube_succ hint0]
      have hconst : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
          (∫ z in unitCube d,
            partialCubeIntegral (ν'.map emb)
              (mixedPartialDeriv (subsetMultiIndex (ν'.map emb)) f) (Fin.cons r z) *
              ∏ j ∈ ν'.map emb,
                unanchoredFeature1D (y j) ((Fin.cons r z : Fin (d + 1) → ℝ) j)) =
          ∫ z in unitCube d, term0 z := fun r _ ↦ by
        refine setIntegral_congr_fun (measurableSet_unitCube d) fun z _ ↦ ?_
        rw [partialCubeIntegral_succ_def, ite_eq_right_iff.mpr (fun h ↦ (h0_not h).elim),
          hpre0, hsub0, Finset.prod_map]
        congr 1
      rw [intervalIntegral.integral_congr hconst, intervalIntegral.integral_const, sub_zero,
        one_smul]
    have hterm0_cont : ContinuousOn (fun z : Fin d → ℝ ↦
        ∫ s in (0 : ℝ)..1, partialCubeIntegral ν' (G0 s) z) (unitCube d) := by
      have hp' := continuousOn_partialCubeIntegral (ν'.map emb)
        (hf.1 (Fin.cons 0 (subsetMultiIndex ν'))
          (fun j ↦ Fin.cases (Nat.zero_le 1) (subsetMultiIndex_le_one ν') j))
      have hm : Continuous (fun z : Fin d → ℝ ↦ (Fin.cons (0 : ℝ) z : Fin (d + 1) → ℝ)) :=
        continuous_finCons continuous_const continuous_id
      exact (hp'.comp hm.continuousOn
        fun z hz ↦ cons_mem_unitCube ⟨le_rfl, zero_le_one⟩ hz).congr fun z _ ↦ by
          dsimp only [Function.comp_apply]
          rw [partialCubeIntegral_succ_def, ite_eq_right_iff.mpr (fun h ↦ (h0_not h).elim),
            hpre0, Fin.tail_cons]
    have hint_term0 : IntegrableOn term0 (unitCube d) volume :=
      integrableOn_mul_prod_feature hterm0_cont
        (fun i ↦ measurable_unanchoredFeature1D (Fin.tail y i))
        (fun i _ hu ↦ abs_unanchoredFeature1D_le_two (Fin.tail y i) hu) ν'
    have hint_termy0 : IntegrableOn term_y0 (unitCube d) volume :=
      integrableOn_mul_prod_feature
        (continuousOn_partialCubeIntegral ν'
          (by
            have hm : Continuous (fun z : Fin d → ℝ ↦ (Fin.cons (y 0) z : Fin (d + 1) → ℝ)) :=
              continuous_finCons continuous_const continuous_id
            exact ((hf.1 (Fin.cons 0 (subsetMultiIndex ν'))
              (fun j ↦ Fin.cases (Nat.zero_le 1) (subsetMultiIndex_le_one ν') j)).comp
              hm.continuousOn fun z hz ↦ cons_mem_unitCube hy0 hz).congr
              fun z _ ↦ by
                dsimp only [Function.comp_apply]
                rw [mixedPartialDeriv_cons, iteratedDeriv_zero]))
        (fun i ↦ measurable_unanchoredFeature1D (Fin.tail y i))
        (fun i _ hu ↦ abs_unanchoredFeature1D_le_two (Fin.tail y i) hu) ν'
    have hval1 : ∫ t in unitCube (d + 1),
          partialCubeIntegral (insert 0 (ν'.map emb))
            (mixedPartialDeriv (subsetMultiIndex (insert 0 (ν'.map emb))) f) t *
            ∏ j ∈ insert 0 (ν'.map emb), unanchoredFeature1D (y j) (t j) =
        (∫ z in unitCube d, term_y0 z) - ∫ z in unitCube d, term0 z := by
      rw [setIntegral_unitCube_succ_swap hint1, ← integral_sub hint_termy0 hint_term0]
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun z hz ↦ ?_
      have hinner : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          partialCubeIntegral (insert 0 (ν'.map emb))
              (mixedPartialDeriv (subsetMultiIndex (insert 0 (ν'.map emb))) f) (Fin.cons s z) *
              (∏ j ∈ insert 0 (ν'.map emb),
                unanchoredFeature1D (y j) ((Fin.cons s z : Fin (d + 1) → ℝ) j)) =
            (partialCubeIntegral ν' (G1 s) z * unanchoredFeature1D (y 0) s) *
              ∏ i ∈ ν', unanchoredFeature1D (Fin.tail y i) (z i) := fun s _ ↦ by
        rw [partialCubeIntegral_succ_def,
          ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_insert_self 0 _)).elim), hpre1, hsub1,
          Finset.prod_insert h0_not, Finset.prod_map, mul_assoc]
        rfl
      rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      have h0_c := continuousOn_partialCubeIntegral_slice ν' hG0_joint hz
      have h1_c := continuousOn_partialCubeIntegral_slice ν' hG1_joint hz
      have hderiv_G : ∀ w ∈ unitCube d, ∀ t ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun u ↦ G0 u w) (G1 t w) t := fun w hw t ht ↦
        hf.2.1 0 (subsetMultiIndex ν') zero_lt_one (subsetMultiIndex_le_one ν') w hw t ht
      have hd_z := hasDerivAt_partialCubeIntegral_param ν' hG0_joint hG1_joint hderiv_G z hz
      have hftc := unanchored_ftc_one_dim hy0 h0_c h1_c hd_z
      have hG0_y0 : partialCubeIntegral ν' (G0 (y 0)) z =
          partialCubeIntegral ν' (mixedPartialDeriv (subsetMultiIndex ν')
            (fun w ↦ f (Fin.cons (y 0) w))) z :=
        congrArg (fun g ↦ partialCubeIntegral ν' g z)
          (funext fun w ↦ by dsimp only [G0]; rw [mixedPartialDeriv_cons, iteratedDeriv_zero])
      have hint_eq : ∫ s in Icc (0 : ℝ) 1, partialCubeIntegral ν' (G0 s) z =
          ∫ s in (0 : ℝ)..1, partialCubeIntegral ν' (G0 s) z := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have hdiff : ∫ s in Icc (0 : ℝ) 1,
            partialCubeIntegral ν' (G1 s) z * unanchoredFeature1D (y 0) s =
          partialCubeIntegral ν' (mixedPartialDeriv (subsetMultiIndex ν')
            (fun w ↦ f (Fin.cons (y 0) w))) z -
            ∫ s in (0 : ℝ)..1, partialCubeIntegral ν' (G0 s) z := by
        rw [← hG0_y0, hftc, hint_eq]; ring
      dsimp only [term_y0, term0]; rw [hdiff, sub_mul]
    rw [hval0, hval1]; ring

/-- Weighted `d`-dimensional anchored Sobolev reproducing kernel
`K_{γ, c}(x, y) = ∑_{ν ⊆ {1, ..., d}} γ_ν ∏_{j ∈ ν} anchoredKernel1D c (x_j) (y_j)`. -/
noncomputable def weightedAnchoredKernel {d : ℕ} (γ : Finset (Fin d) → ℝ) (c : ℝ)
    (x y : Fin d → ℝ) : ℝ :=
  ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, anchoredKernel1D c (x j) (y j)

/-- Definitional unfolding of `QMC.weightedAnchoredKernel`. -/
theorem weightedAnchoredKernel_def {d : ℕ} (γ : Finset (Fin d) → ℝ) (c : ℝ)
    (x y : Fin d → ℝ) :
    weightedAnchoredKernel γ c x y =
      ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, anchoredKernel1D c (x j) (y j) := by
  rfl

/-- Weighted `d`-dimensional unanchored (ANOVA) Sobolev reproducing kernel
`K_γ(x, y) = ∑_{ν ⊆ {1, ..., d}} γ_ν ∏_{j ∈ ν} unanchoredKernel1D (x_j) (y_j)`. -/
noncomputable def weightedUnanchoredKernel {d : ℕ} (γ : Finset (Fin d) → ℝ)
    (x y : Fin d → ℝ) : ℝ :=
  ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, unanchoredKernel1D (x j) (y j)

/-- Definitional unfolding of `QMC.weightedUnanchoredKernel`. -/
theorem weightedUnanchoredKernel_def {d : ℕ} (γ : Finset (Fin d) → ℝ)
    (x y : Fin d → ℝ) :
    weightedUnanchoredKernel γ x y =
      ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, unanchoredKernel1D (x j) (y j) := by
  rfl

private lemma posSemidef_weighted_prod_kernel {d : ℕ} {γ : Finset (Fin d) → ℝ}
    (hγ : ∀ ν, 0 ≤ γ ν) {K1 : ℝ → ℝ → ℝ} (hK1 : Matrix.PosSemidef K1) :
    Matrix.PosSemidef (fun x y : Fin d → ℝ ↦
      ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (x j) (y j)) := by
  have hsum : (∑ ν : Finset (Fin d),
        γ ν • (fun x y : Fin d → ℝ ↦ ∏ j ∈ ν, K1 (x j) (y j))) =
      fun x y : Fin d → ℝ ↦ ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (x j) (y j) := by
    ext x y; simp
  rw [← hsum]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ hA hB ↦ hA.add hB)
    Matrix.PosSemidef.zero fun ν _ ↦ ?_
  have hprod : Matrix.PosSemidef (fun x y : Fin d → ℝ ↦ ∏ j ∈ ν, K1 (x j) (y j)) :=
    TauCeti.posSemidef_schur_finset_prod fun j _ ↦ hK1.submatrix (fun x : Fin d → ℝ ↦ x j)
  exact hprod.smul (hγ ν)

/-- Positive semidefiniteness of `weightedAnchoredKernel γ c` on `ℝ^d` for nonnegative weights. -/
theorem posSemidef_weightedAnchoredKernel {d : ℕ} {γ : Finset (Fin d) → ℝ}
    (hγ : ∀ ν, 0 ≤ γ ν) (c : ℝ) :
    Matrix.PosSemidef (weightedAnchoredKernel γ c) :=
  posSemidef_weighted_prod_kernel hγ (posSemidef_anchoredKernel1D c)

/-- Positive semidefiniteness of `weightedUnanchoredKernel γ` on `ℝ^d` for nonnegative weights. -/
theorem posSemidef_weightedUnanchoredKernel {d : ℕ} {γ : Finset (Fin d) → ℝ}
    (hγ : ∀ ν, 0 ≤ γ ν) :
    Matrix.PosSemidef (weightedUnanchoredKernel γ) :=
  posSemidef_weighted_prod_kernel hγ posSemidef_unanchoredKernel1D

private lemma continuous_uncurry_anchoredKernel1D (c : ℝ) :
    Continuous (Function.uncurry (anchoredKernel1D c)) := by
  have heq : Function.uncurry (anchoredKernel1D c) =
      fun p : ℝ × ℝ ↦ (|p.1 - c| + |p.2 - c| - |p.1 - p.2|) / 2 := by
    ext ⟨x, y⟩; rfl
  rw [heq]
  exact ((((continuous_fst.sub continuous_const).abs.add
    (continuous_snd.sub continuous_const).abs).sub
    (continuous_fst.sub continuous_snd).abs).div_const 2)

private lemma unanchoredKernel1D_eq_clamp (x y : ℝ) :
    unanchoredKernel1D x y =
      unanchoredKernel1D (max 0 (min 1 x)) (max 0 (min 1 y)) := by
  have hfeat : ∀ z t : ℝ, unanchoredFeature1D z t = unanchoredFeature1D (max 0 (min 1 z)) t :=
    fun z t ↦ by
      have h : max 0 (min 1 (max 0 (min 1 z))) = max 0 (min 1 z) := by
        have h0 : 0 ≤ max (0 : ℝ) (min 1 z) := le_max_left 0 _
        have h1 : max (0 : ℝ) (min 1 z) ≤ 1 := max_le zero_le_one (min_le_left 1 z)
        rw [min_eq_right h1, max_eq_right h0]
      simp only [unanchoredFeature1D_def, h]
  simp only [unanchoredKernel1D_def, ← hfeat]

private lemma continuous_uncurry_unanchoredKernel1D :
    Continuous (Function.uncurry unanchoredKernel1D) := by
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Icc (0 : ℝ) 1 := fun u ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩
  have heq : Function.uncurry unanchoredKernel1D = fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * bernoulliFun 2 |clamp p.1 - clamp p.2| +
        (clamp p.1 - 1 / 2) * (clamp p.2 - 1 / 2) := by
    ext ⟨x, y⟩
    dsimp only [Function.uncurry]
    rw [unanchoredKernel1D_eq_clamp x y,
      unanchoredKernel1D_eq_bernoulli (hclamp_mem x) (hclamp_mem y)]
  rw [heq]
  have h1 : Continuous (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * bernoulliFun 2 |clamp p.1 - clamp p.2|) :=
    continuous_const.mul ((continuous_bernoulliFun (k := 2)).comp
      ((hclamp_cont.comp continuous_fst).sub (hclamp_cont.comp continuous_snd)).abs)
  have h2 : Continuous (fun p : ℝ × ℝ ↦ (clamp p.1 - 1 / 2) * (clamp p.2 - 1 / 2)) :=
    ((hclamp_cont.comp continuous_fst).sub continuous_const).mul
      ((hclamp_cont.comp continuous_snd).sub continuous_const)
  exact h1.add h2

private lemma continuous_uncurry_weighted_prod {d : ℕ} (γ : Finset (Fin d) → ℝ)
    {K1 : ℝ → ℝ → ℝ} (hK1 : Continuous (Function.uncurry K1)) :
    Continuous (Function.uncurry fun x y : Fin d → ℝ ↦
      ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (x j) (y j)) := by
  have heq : (Function.uncurry fun x y : Fin d → ℝ ↦
        ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (x j) (y j)) =
      fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (p.1 j) (p.2 j) := by
    ext ⟨x, y⟩; rfl
  rw [heq]
  classical
  have hs : ∀ s : Finset (Finset (Fin d)),
      Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ∑ ν ∈ s, γ ν * ∏ j ∈ ν, K1 (p.1 j) (p.2 j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert ν s hν ih =>
      simp_rw [Finset.sum_insert hν]
      exact (continuous_const.mul (continuous_finsetProd ν fun j _ ↦
        hK1.comp (((continuous_apply j).comp continuous_fst).prodMk
          ((continuous_apply j).comp continuous_snd)))).add ih
  exact hs Finset.univ

private lemma inner_kernelMeanEmbedding_unitCube {d : ℕ} {K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hk : Matrix.PosSemidef K) (hInt : Integrable hk.kolmogorovFeature
      (volume.restrict (unitCube d)))
    (f : hk.KolmogorovSpace) :
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    ⟪f, hk.kernelMeanEmbedding (volume.restrict (unitCube d))⟫_ℝ =
      ∫ x in unitCube d, f x := by
  intro
  rw [Matrix.PosSemidef.kernelMeanEmbedding_def, ← integral_inner hInt f]
  exact setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ by
    rw [real_inner_comm, hk.rkhs_apply f x]

/-- Bochner integrability of `hk.kolmogorovFeature` on `[0, 1]^d` for
`weightedAnchoredKernel γ c`. -/
theorem integrable_kolmogorovFeature_weightedAnchored {d : ℕ} {γ : Finset (Fin d) → ℝ}
    {c : ℝ} (hk : Matrix.PosSemidef (weightedAnchoredKernel γ c)) :
    Integrable hk.kolmogorovFeature (volume.restrict (unitCube d)) :=
  integrableOn_unitCube_of_continuousOn
    (hk.continuous_kolmogorovFeature
      (continuous_uncurry_weighted_prod γ (continuous_uncurry_anchoredKernel1D c))).continuousOn

/-- For every `f` in the Kolmogorov RKHS of `weightedAnchoredKernel γ c`, pairing with the
unit-cube kernel mean embedding evaluates `∫_{[0, 1]^d} f(x) dx`. -/
theorem inner_kernelMeanEmbedding_weightedAnchored {d : ℕ} {γ : Finset (Fin d) → ℝ}
    {c : ℝ} (hk : Matrix.PosSemidef (weightedAnchoredKernel γ c)) (f : hk.KolmogorovSpace) :
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    ⟪f, hk.kernelMeanEmbedding (volume.restrict (unitCube d))⟫_ℝ =
      ∫ x in unitCube d, f x :=
  inner_kernelMeanEmbedding_unitCube hk (integrable_kolmogorovFeature_weightedAnchored hk) f

/-- Bochner integrability of `hk.kolmogorovFeature` on `[0, 1]^d` for
`weightedUnanchoredKernel γ`. -/
theorem integrable_kolmogorovFeature_weightedUnanchored {d : ℕ} {γ : Finset (Fin d) → ℝ}
    (hk : Matrix.PosSemidef (weightedUnanchoredKernel γ)) :
    Integrable hk.kolmogorovFeature (volume.restrict (unitCube d)) :=
  integrableOn_unitCube_of_continuousOn
    (hk.continuous_kolmogorovFeature
      (continuous_uncurry_weighted_prod γ continuous_uncurry_unanchoredKernel1D)).continuousOn

/-- For every `f` in the Kolmogorov RKHS of `weightedUnanchoredKernel γ`, pairing with the
unit-cube kernel mean embedding evaluates `∫_{[0, 1]^d} f(x) dx`. -/
theorem inner_kernelMeanEmbedding_weightedUnanchored {d : ℕ} {γ : Finset (Fin d) → ℝ}
    (hk : Matrix.PosSemidef (weightedUnanchoredKernel γ)) (f : hk.KolmogorovSpace) :
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    ⟪f, hk.kernelMeanEmbedding (volume.restrict (unitCube d))⟫_ℝ =
      ∫ x in unitCube d, f x :=
  inner_kernelMeanEmbedding_unitCube hk (integrable_kolmogorovFeature_weightedUnanchored hk) f

end SobolevAndKernels

end QMC
