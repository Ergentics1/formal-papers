module

public import PaperLib.Analysis.Matrix.BlockPerturbation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
public import TauCeti.Probability.Distributions.Semicircle.Quantile
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Stability
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Generalized Wigner Ensembles, Subexponential Tails, and Low-Dimensional Spectra

Foundations (under standard Lean axioms) for generalized Wigner universality: standard semicircle
density, CDF,
quantiles, classical locations, and variance rescaling; subexponential tails with real-order Gamma
moment bounds and a Pareto counterexample; generalized/asymptotic Wigner ensembles and symmetry
classes; deterministic Hermitian rescaling, resolvent/Stieltjes perturbation bounds, negation,
`1 × 1`/`2 × 2` spectra, and hollow Rayleigh--Ritz; and GOE/GUE witnesses with sub-Gaussian tails.

## Main declarations

* `stdSemicircleDensity`, `integral_stdSemicircleDensity`, `cdf_semicircleReal_zero_one_of_mem_Icc`,
  `hasDerivAt_cdf_semicircleReal_zero_one`, `resolventTransform_semicircleReal_zero`,
  `semicircleQuantile`, `semicircleQuantile_one_sub`, `hasDerivAt_semicircleQuantile`,
  `semicircleClassicalLocation`, `semicircleClassicalLocation_rev`,
  `semicircleClassicalLocation_one_zero`.
* `HasSubexpTail`, `HasSubexpTail.memLp_of_pos`, `HasSubexpTail.integral_norm_rpow_le`,
  `HasSubexpTail.memLp_of_nat`, `HasSubexpTail.integral_norm_pow_le`,
  `not_hasSubexpTail_paretoMeasure`.
* `IsGeneralizedWignerMatrix`, `IsAsymptoticWignerMatrix`, `IsRealSymmetricEnsemble`,
  `IsComplexHermitianEnsemble`, `not_isComplexHermitianEnsemble_of_isRealSymmetricEnsemble`.
* `Matrix.IsHermitian.eigenvalues₀_smul_of_pos`, `resolventTransform_spectralMeasure_smul`,
  `inv_smul_sub_smul_one`, `l2_opNorm_inv_smul_sub_smul_one_sub_le`,
  `norm_resolventTransform_spectralMeasure_smul_sub_le`, `eigenvalues₀_neg_zero`,
  `eigenvalues₀_fin_one`, `resolventTransform_spectralMeasure_fin_one`,
  `eigenvalues₀_fin_two_zero`, `eigenvalues₀_fin_two_one`, `eigenvalues₀_fin_two_gap`,
  `norm_apply_le_eigenvalues₀_zero_of_diag_zero`.
* `gaussianMatrixMeasure`, `isGeneralizedWignerMatrix_gaussianEnsemble_two`,
  `gaussianEnsemble_two_subgaussian_tail`, `isAsymptoticWignerMatrix_gaussianEnsemble_one`,
  `not_isGeneralizedWignerMatrix_gaussianEnsemble_one`, `gaussianEnsemble_one_subgaussian_tail`,
  `isGeneralizedWignerMatrix_rescaled_gaussianEnsemble_one`.
-/

public section
noncomputable section

open Complex Function MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Standard semicircle density and classical eigenvalue locations -/

/-- Density `(2π)⁻¹ √(4 - x²)` of the standard variance-`1` semicircle law on `[-2, 2]`. -/
def stdSemicircleDensity (x : ℝ) : ℝ := (2 * Real.pi)⁻¹ * Real.sqrt (4 - x ^ 2)

/-- Definitional expansion of `ProbabilityTheory.stdSemicircleDensity`. -/
theorem stdSemicircleDensity_def (x : ℝ) :
    stdSemicircleDensity x = (2 * Real.pi)⁻¹ * Real.sqrt (4 - x ^ 2) := (rfl)

/-- The standard semicircle density is everywhere nonnegative. -/
theorem stdSemicircleDensity_nonneg (x : ℝ) : 0 ≤ stdSemicircleDensity x :=
  mul_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- The standard semicircle density evaluates to `π⁻¹` at `0`. -/
@[simp, grind =] theorem stdSemicircleDensity_zero : stdSemicircleDensity 0 = Real.pi⁻¹ := by
  rw [stdSemicircleDensity_def, zero_pow two_ne_zero, sub_zero,
    show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  field_simp

/-- The standard semicircle density is an even function. -/
@[simp, grind =] theorem stdSemicircleDensity_neg (x : ℝ) :
    stdSemicircleDensity (-x) = stdSemicircleDensity x := by simp [stdSemicircleDensity_def]

/-- The standard semicircle density is strictly positive exactly on `(-2, 2)`. -/
theorem stdSemicircleDensity_pos_iff {x : ℝ} :
    0 < stdSemicircleDensity x ↔ x ∈ Ioo (-2 : ℝ) 2 := by
  rw [stdSemicircleDensity_def, mul_pos_iff_of_pos_left (by positivity), Real.sqrt_pos]
  exact ⟨fun hx ↦ ⟨by nlinarith, by nlinarith⟩,
    fun ⟨hl, hr⟩ ↦ by nlinarith [mul_pos (by linarith : 0 < x + 2) (by linarith : 0 < 2 - x)]⟩

/-- The standard semicircle density is uniformly bounded above by `π⁻¹`. -/
theorem stdSemicircleDensity_le_inv_pi (x : ℝ) : stdSemicircleDensity x ≤ Real.pi⁻¹ :=
  calc stdSemicircleDensity x = (2 * Real.pi)⁻¹ * Real.sqrt (4 - x ^ 2) := (rfl)
    _ ≤ (2 * Real.pi)⁻¹ * Real.sqrt 4 := by gcongr; linarith [sq_nonneg x]
    _ = Real.pi⁻¹ := by simpa [stdSemicircleDensity_def] using stdSemicircleDensity_zero

/-- The standard semicircle density is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_stdSemicircleDensity : Continuous stdSemicircleDensity := by
  change Continuous fun x : ℝ ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - x ^ 2); fun_prop

/-- `semicircleReal 0 1` is Lebesgue measure weighted by `stdSemicircleDensity`. -/
theorem semicircleReal_zero_one_eq_withDensity :
    semicircleReal 0 1 = volume.withDensity fun x ↦ ENNReal.ofReal (stdSemicircleDensity x) := by
  rw [semicircleReal_eq_withDensity 0 zero_lt_one]; congr 1; ext x; simp [stdSemicircleDensity_def]

/-- The standard semicircle density integrates to `1` over `ℝ`. -/
theorem integral_stdSemicircleDensity : ∫ x : ℝ, stdSemicircleDensity x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall stdSemicircleDensity_nonneg)
      continuous_stdSemicircleDensity.aestronglyMeasurable,
    ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← semicircleReal_zero_one_eq_withDensity, measure_univ, ENNReal.toReal_one]

/-- The CDF of `semicircleReal 0 1` at `x` equals the unit-radius semicircle CDF at `x / 2`. -/
theorem cdf_semicircleReal_zero_one (x : ℝ) :
    cdf (semicircleReal 0 1) x = cdf semicircleMeasure (x / 2) := by
  rw [semicircleReal_def,
    show (fun y : ℝ ↦ (0 : ℝ) + 2 * Real.sqrt ((1 : ℝ≥0) : ℝ) * y) = fun y ↦ 0 + 2 * y by
      ext; simp,
    cdf_map_affine_of_pos two_pos, sub_zero]

/-- Closed-form CDF of the standard variance-`1` semicircle law on `[-2, 2]`. -/
theorem cdf_semicircleReal_zero_one_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) :
    cdf (semicircleReal 0 1) x =
      1 / 2 + x * Real.sqrt (4 - x ^ 2) / (4 * Real.pi) + Real.arcsin (x / 2) / Real.pi := by
  rw [cdf_semicircleReal_zero_one, cdf_semicircleMeasure_of_mem_Icc ⟨by linarith [hx.1],
    by linarith [hx.2]⟩]
  have hsq : Real.sqrt (1 - (x / 2) ^ 2) = Real.sqrt (4 - x ^ 2) / 2 := by
    rw [show 1 - (x / 2) ^ 2 = (4 - x ^ 2) / 4 by ring,
      Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hsq]; ring

/-- The standard semicircle CDF vanishes on `(-∞, -2]`. -/
@[simp, grind =] theorem cdf_semicircleReal_zero_one_of_le_neg_two {x : ℝ} (hx : x ≤ -2) :
    cdf (semicircleReal 0 1) x = 0 := by
  rw [cdf_semicircleReal_zero_one, cdf_semicircleMeasure_of_le_neg_one (by linarith)]

/-- The standard semicircle CDF evaluates to `1 / 2` at `0`. -/
@[simp, grind =] theorem cdf_semicircleReal_zero_one_zero :
    cdf (semicircleReal 0 1) 0 = 1 / 2 := by
  rw [cdf_semicircleReal_zero_one, zero_div, cdf_semicircleMeasure_zero]

/-- The standard semicircle CDF equals `1` on `[2, ∞)`. -/
@[simp, grind =] theorem cdf_semicircleReal_zero_one_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    cdf (semicircleReal 0 1) x = 1 := by
  rw [cdf_semicircleReal_zero_one, cdf_semicircleMeasure_of_one_le (by linarith)]

/-- Reflection symmetry of the standard semicircle CDF: `F(-x) = 1 - F(x)`. -/
theorem cdf_semicircleReal_zero_one_neg (x : ℝ) :
    cdf (semicircleReal 0 1) (-x) = 1 - cdf (semicircleReal 0 1) x := by
  by_cases hl : x ≤ -2
  · rw [cdf_semicircleReal_zero_one_of_le_neg_two hl,
      cdf_semicircleReal_zero_one_of_two_le (by linarith), sub_zero]
  · by_cases hr : 2 ≤ x
    · rw [cdf_semicircleReal_zero_one_of_two_le hr,
        cdf_semicircleReal_zero_one_of_le_neg_two (by linarith), sub_self]
    · rw [cdf_semicircleReal_zero_one_of_mem_Icc ⟨by linarith, by linarith⟩,
        cdf_semicircleReal_zero_one_of_mem_Icc ⟨by linarith, by linarith⟩,
        neg_sq, neg_div, Real.arcsin_neg]; ring

/-- The standard semicircle CDF is everywhere differentiable with derivative
`stdSemicircleDensity`. -/
theorem hasDerivAt_cdf_semicircleReal_zero_one (x : ℝ) :
    HasDerivAt (cdf (semicircleReal 0 1)) (stdSemicircleDensity x) x := by
  have hcomp := (hasDerivAt_cdf_semicircleMeasure (x / 2)).comp x ((hasDerivAt_id x).div_const 2)
  have hfun : (cdf semicircleMeasure ∘ fun y : ℝ ↦ id y / 2) = cdf (semicircleReal 0 1) :=
    funext fun y ↦ (cdf_semicircleReal_zero_one y).symm
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  rw [semicirclePDFReal_apply, stdSemicircleDensity_def,
    show 1 - (x / 2) ^ 2 = (4 - x ^ 2) / 4 by ring, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- The standard semicircle CDF is strictly increasing on `[-2, 2]`. -/
theorem strictMonoOn_cdf_semicircleReal_zero_one :
    StrictMonoOn (cdf (semicircleReal 0 1)) (Icc (-2 : ℝ) 2) :=
  strictMonoOn_of_deriv_pos (convex_Icc (-2 : ℝ) 2)
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cdf_semicircleReal_zero_one x).continuousAt).continuousOn
    fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(hasDerivAt_cdf_semicircleReal_zero_one x).deriv]
      exact stdSemicircleDensity_pos_iff.mpr hx

/-- Variance rescaling of the centered semicircle Stieltjes transform:
`m_{0, v}(z) = v⁻¹/² m_{0, 1}(v⁻¹/² z)` for all `v > 0`. -/
theorem resolventTransform_semicircleReal_zero {v : ℝ≥0} (hv : 0 < v) (z : ℂ) :
    resolventTransform (semicircleReal 0 v) z =
      (Real.sqrt (v : ℝ) : ℂ)⁻¹ *
        resolventTransform (semicircleReal 0 1) ((Real.sqrt (v : ℝ) : ℂ)⁻¹ * z) := by
  have hs : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)).ne'
  have hmap : semicircleReal 0 v = (semicircleReal 0 1).map (fun x ↦ 0 + Real.sqrt v * x) := by
    rw [map_affine_semicircleReal, mul_zero, add_zero, mul_one,
      Real.sq_sqrt v.coe_nonneg, Real.toNNReal_coe]
  rw [hmap, resolventTransform_map_affine 0 (Real.sqrt v) hs z, Complex.ofReal_zero, sub_zero,
    div_eq_inv_mul]

/-- Quantile function of the standard variance-`1` semicircle law `semicircleReal 0 1`. -/
def semicircleQuantile (u : ℝ) : ℝ := (semicircleReal 0 1).quantile u

/-- Definitional expansion of `ProbabilityTheory.semicircleQuantile`. -/
theorem semicircleQuantile_def (u : ℝ) :
    semicircleQuantile u = (semicircleReal 0 1).quantile u := (rfl)

/-- On `(0, 1)`, `semicircleQuantile u` equals twice the unit-radius semicircle quantile. -/
theorem semicircleQuantile_eq_two_mul {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    semicircleQuantile u = 2 * semicircleMeasure.quantile u := by
  rw [semicircleQuantile_def, semicircleReal_def,
    show (fun x : ℝ ↦ (0 : ℝ) + 2 * Real.sqrt ((1 : ℝ≥0) : ℝ) * x) = fun x ↦ 0 + 2 * x by
      ext; simp,
    quantile_map_affine_pos two_pos hu.1 hu.2, zero_add]

/-- Every interior standard semicircle quantile lies strictly inside `(-2, 2)`. -/
theorem semicircleQuantile_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    semicircleQuantile u ∈ Ioo (-2 : ℝ) 2 := by
  rw [semicircleQuantile_eq_two_mul hu]
  have h := quantile_semicircleMeasure_mem_Ioo hu; exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The standard semicircle CDF inverts `semicircleQuantile` on `(0, 1)`. -/
@[simp] theorem cdf_semicircleQuantile {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf (semicircleReal 0 1) (semicircleQuantile u) = u := by
  rw [cdf_semicircleReal_zero_one, semicircleQuantile_eq_two_mul hu,
    mul_div_cancel_left₀ _ two_ne_zero]
  exact Measure.cdf_quantile_of_noAtoms semicircleMeasure hu.1 hu.2

/-- The standard semicircle quantile function is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_semicircleQuantile : StrictMonoOn semicircleQuantile (Ioo (0 : ℝ) 1) :=
  fun _ hu _ hv huv ↦ by
    rw [semicircleQuantile_eq_two_mul hu, semicircleQuantile_eq_two_mul hv]
    exact mul_lt_mul_of_pos_left (strictMonoOn_quantile_semicircleMeasure hu hv huv) two_pos

/-- Antisymmetry of the standard semicircle quantile function on `(0, 1)`. -/
theorem semicircleQuantile_one_sub {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    semicircleQuantile (1 - u) = -semicircleQuantile u := by
  have hu' : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hq := semicircleQuantile_mem_Ioo hu
  have hq' := semicircleQuantile_mem_Ioo hu'
  refine strictMonoOn_cdf_semicircleReal_zero_one.injOn
    ⟨hq'.1.le, hq'.2.le⟩ ⟨by linarith [hq.2], by linarith [hq.1]⟩ ?_
  rw [cdf_semicircleQuantile hu', cdf_semicircleReal_zero_one_neg, cdf_semicircleQuantile hu]

/-- Derivative of the standard semicircle quantile function on `(0, 1)`:
`γ'(u) = ρ_sc(γ(u))⁻¹`. -/
theorem hasDerivAt_semicircleQuantile {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt semicircleQuantile (stdSemicircleDensity (semicircleQuantile u))⁻¹ u := by
  have hcont : ContinuousOn semicircleQuantile (Ioo (0 : ℝ) 1) :=
    (continuousOn_const.mul continuousOn_quantile_semicircleMeasure).congr
      fun _ hv ↦ semicircleQuantile_eq_two_mul hv
  exact (hasDerivAt_cdf_semicircleReal_zero_one (semicircleQuantile u)).of_local_left_inverse
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hu))
    (stdSemicircleDensity_pos_iff.mpr (semicircleQuantile_mem_Ioo hu)).ne'
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun _ hv ↦ cdf_semicircleQuantile hv)

/-- The `k`-th classical eigenvalue location of the `N`-particle semicircle law. -/
def semicircleClassicalLocation (N : ℕ) (k : Fin N) : ℝ :=
  semicircleQuantile (((N - k.val : ℝ) - 1 / 2) / N)

/-- Definitional expansion of `ProbabilityTheory.semicircleClassicalLocation`. -/
theorem semicircleClassicalLocation_def (N : ℕ) (k : Fin N) :
    semicircleClassicalLocation N k = semicircleQuantile (((N - k.val : ℝ) - 1 / 2) / N) := (rfl)

private lemma classicalLocation_level_mem_Ioo (N : ℕ) (k : Fin N) :
    (((N - k.val : ℝ) - 1 / 2) / N) ∈ Ioo (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos k).ne')
  have hk_le : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
  exact ⟨div_pos (by linarith) hN,
    (div_lt_one hN).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k.val])⟩

/-- Every classical semicircle eigenvalue location lies strictly inside `(-2, 2)`. -/
theorem semicircleClassicalLocation_mem_Ioo (N : ℕ) (k : Fin N) :
    semicircleClassicalLocation N k ∈ Ioo (-2 : ℝ) 2 :=
  semicircleQuantile_mem_Ioo (classicalLocation_level_mem_Ioo N k)

/-- The classical semicircle eigenvalue locations are strictly decreasing in `k`. -/
theorem strictAnti_semicircleClassicalLocation (N : ℕ) :
    StrictAnti (semicircleClassicalLocation N) := fun i j hij ↦
  strictMonoOn_semicircleQuantile (classicalLocation_level_mem_Ioo N j)
    (classicalLocation_level_mem_Ioo N i)
    (div_lt_div_of_pos_right (by linarith [Nat.cast_lt (α := ℝ).mpr hij])
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')))

/-- Reflection symmetry of classical semicircle eigenvalue locations: `γ_{N, N-1-k} = -γ_{N, k}`. -/
theorem semicircleClassicalLocation_rev (N : ℕ) (k : Fin N) :
    semicircleClassicalLocation N k.rev = -semicircleClassicalLocation N k := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  have hk : k.val + 1 ≤ N := k.isLt
  have hrev : ((k.rev.val : ℝ)) = (N : ℝ) - 1 - k.val := by
    rw [Fin.val_rev, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]; ring
  rw [semicircleClassicalLocation_def, semicircleClassicalLocation_def, hrev,
    show ((N : ℝ) - ((N : ℝ) - 1 - k.val) - 1 / 2) / N = 1 - (((N : ℝ) - k.val - 1 / 2) / N) by
      field_simp [hN]; ring]
  exact semicircleQuantile_one_sub (classicalLocation_level_mem_Ioo N k)

/-- The sole classical semicircle eigenvalue location for `N = 1` is `0`. -/
@[simp] theorem semicircleClassicalLocation_one_zero :
    semicircleClassicalLocation 1 0 = 0 := by
  have h := semicircleClassicalLocation_rev 1 0
  simp only [Fin.rev_zero, Fin.last_zero] at h; linarith

/-! ### Subexponential tails, moment bounds, and Pareto counterexample -/

/-- Subexponential tail decay `P.real {ω | t ≤ ‖X ω‖} ≤ B * exp (-t^ϑ)` for all `t ≥ 0`. -/
def HasSubexpTail {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ) (P : Measure Ω) (ϑ B : ℝ) : Prop :=
  0 < ϑ ∧ 0 < B ∧ ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ ‖X ω‖} ≤ B * Real.exp (-(t ^ ϑ))

/-- Definitional expansion of `ProbabilityTheory.HasSubexpTail`. -/
theorem hasSubexpTail_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ) (P : Measure Ω) (ϑ B : ℝ) :
    HasSubexpTail X P ϑ B ↔
      0 < ϑ ∧ 0 < B ∧ ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ ‖X ω‖} ≤ B * Real.exp (-(t ^ ϑ)) := Iff.rfl

section SubexpTail
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℂ} {ϑ B : ℝ}
/-- Increasing the prefactor `B` preserves `HasSubexpTail`. -/
theorem HasSubexpTail.of_le_const (h : HasSubexpTail X P ϑ B) {B' : ℝ} (hBB' : B ≤ B') :
    HasSubexpTail X P ϑ B' :=
  ⟨h.1, h.2.1.trans_le hBB',
    fun t ht ↦ (h.2.2 t ht).trans (mul_le_mul_of_nonneg_right hBB' (Real.exp_pos _).le)⟩

/-- Negation preserves `HasSubexpTail`. -/
theorem HasSubexpTail.neg (h : HasSubexpTail X P ϑ B) : HasSubexpTail (fun ω ↦ -X ω) P ϑ B :=
  ⟨h.1, h.2.1, fun t ht ↦ by simpa only [norm_neg] using h.2.2 t ht⟩

/-- Complex conjugation preserves `HasSubexpTail`. -/
theorem HasSubexpTail.star (h : HasSubexpTail X P ϑ B) :
    HasSubexpTail (fun ω ↦ star (X ω)) P ϑ B :=
  ⟨h.1, h.2.1, fun t ht ↦ by simpa only [norm_star] using h.2.2 t ht⟩

/-- Any variable a.s. bounded in norm by `M` satisfies `HasSubexpTail` with `(ϑ, exp (M ^ ϑ))`. -/
theorem hasSubexpTail_of_ae_norm_le [IsProbabilityMeasure P] {M : ℝ}
    (hbound : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M) (hϑ : 0 < ϑ) : HasSubexpTail X P ϑ (Real.exp (M ^ ϑ)) := by
  refine ⟨hϑ, Real.exp_pos _, fun t ht ↦ ?_⟩
  by_cases htM : t ≤ M
  · calc P.real {ω | t ≤ ‖X ω‖} ≤ P.real univ := measureReal_mono (subset_univ _)
      _ = Real.exp (M ^ ϑ) * Real.exp (-(M ^ ϑ)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; simp [measureReal_def]
      _ ≤ Real.exp (M ^ ϑ) * Real.exp (-(t ^ ϑ)) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow ht htM hϑ.le))) (Real.exp_pos _).le
  · rw [measureReal_def, measure_mono_null
      (fun ω hω ↦ not_le.mpr ((lt_of_not_ge htM).trans_le hω)) (ae_iff.mp hbound),
      ENNReal.toReal_zero]; positivity

private lemma measureReal_ge_le_exp_of_hasLaw_gaussianReal {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) P) {t : ℝ} :
    P.real {ω | t ≤ Y ω} ≤ Real.exp ((v : ℝ) / 2) * Real.exp (-t) := by
  have _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω ↦ (Real.exp_pos (1 * Y ω)).le)
    (mgf_pos_iff.mp (mgf_gaussianReal hY 1 ▸ Real.exp_pos _)) (Real.exp t)
  rw [show {ω | Real.exp t ≤ Real.exp (1 * Y ω)} = {ω | t ≤ Y ω} by ext; simp [Real.exp_le_exp],
    show ∫ ω, Real.exp (1 * Y ω) ∂P = Real.exp ((v : ℝ) / 2) by
      simpa [mgf] using mgf_gaussianReal hY 1] at hmarkov
  simpa [div_eq_mul_inv, Real.exp_neg] using (le_div_iff₀' (Real.exp_pos t)).mpr hmarkov

/-- A real `gaussianReal 0 v` variable coerced to `ℂ` satisfies `HasSubexpTail` (`ϑ = 1`). -/
theorem hasSubexpTail_ofReal_of_hasLaw_gaussianReal {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) P) :
    HasSubexpTail (fun ω ↦ (Y ω : ℂ)) P 1 (2 * Real.exp ((v : ℝ) / 2)) := by
  have _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hYneg : HasLaw (fun ω ↦ -Y ω) (gaussianReal 0 v) P := by
    convert gaussianReal_const_mul hY (-1) using 1 <;> [ext ω; skip] <;> simp
  refine ⟨zero_lt_one, by positivity, fun t _ ↦ ?_⟩
  have hsub : {ω | t ≤ ‖(Y ω : ℂ)‖} ⊆ {ω | t ≤ Y ω} ∪ {ω | t ≤ -Y ω} := fun ω hω ↦ by
    simpa only [mem_ofPred_eq, mem_union, Complex.norm_real, Real.norm_eq_abs, le_abs] using hω
  calc P.real {ω | t ≤ ‖(Y ω : ℂ)‖} ≤ P.real {ω | t ≤ Y ω} + P.real {ω | t ≤ -Y ω} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp ((v : ℝ) / 2) * Real.exp (-t) + Real.exp ((v : ℝ) / 2) * Real.exp (-t) :=
        add_le_add (measureReal_ge_le_exp_of_hasLaw_gaussianReal hY)
          (measureReal_ge_le_exp_of_hasLaw_gaussianReal hYneg)
    _ = 2 * Real.exp ((v : ℝ) / 2) * Real.exp (-(t ^ (1 : ℝ))) := by rw [Real.rpow_one]; ring

/-- `gaussianReal 0 v` coerced to `ℂ` satisfies `HasSubexpTail` with `(1, 2 * exp (v / 2))`. -/
theorem hasSubexpTail_ofReal_gaussianReal (v : ℝ≥0) :
    HasSubexpTail (fun x : ℝ ↦ (x : ℂ)) (gaussianReal 0 v) 1 (2 * Real.exp ((v : ℝ) / 2)) :=
  hasSubexpTail_ofReal_of_hasLaw_gaussianReal (HasLaw.id (μ := gaussianReal 0 v))

/-- For real `gaussianReal 0 v` marginals `Y, Z`, `(Y + I * Z) / √2` has `HasSubexpTail`. -/
theorem hasSubexpTail_complex_gaussian {Y Z : Ω → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) P) (hZ : HasLaw Z (gaussianReal 0 v) P) :
    HasSubexpTail (fun ω ↦ ((Y ω : ℂ) + Complex.I * (Z ω : ℂ)) / (Real.sqrt 2 : ℝ)) P 1
      (4 * Real.exp ((v : ℝ) / 2)) := by
  have _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  refine ⟨zero_lt_one, by positivity, fun t ht ↦ ?_⟩
  have hsub : {ω | t ≤ ‖((Y ω : ℂ) + Complex.I * (Z ω : ℂ)) / (Real.sqrt 2 : ℝ)‖} ⊆
      {ω | t ≤ ‖(Y ω : ℂ)‖} ∪ {ω | t ≤ ‖(Z ω : ℂ)‖} := by
    intro ω hω; simp only [mem_ofPred_eq, mem_union] at hω ⊢; by_contra hnot; push Not at hnot
    have hsq (x : ℝ) (hx : ‖(x : ℂ)‖ < t) : x ^ 2 < t ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ (by simpa [Complex.norm_real, Real.norm_eq_abs] using hx)
        (abs_nonneg _) two_ne_zero
    linarith [pow_le_pow_left₀ ht hω 2, Complex.norm_sq_add_I_mul_div_sqrt_two (Y ω) (Z ω),
      hsq (Y ω) hnot.1, hsq (Z ω) hnot.2]
  calc P.real {ω | t ≤ ‖((Y ω : ℂ) + Complex.I * (Z ω : ℂ)) / (Real.sqrt 2 : ℝ)‖}
      ≤ P.real {ω | t ≤ ‖(Y ω : ℂ)‖} + P.real {ω | t ≤ ‖(Z ω : ℂ)‖} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ 2 * Real.exp ((v : ℝ) / 2) * Real.exp (-(t ^ (1 : ℝ))) +
          2 * Real.exp ((v : ℝ) / 2) * Real.exp (-(t ^ (1 : ℝ))) :=
        add_le_add ((hasSubexpTail_ofReal_of_hasLaw_gaussianReal hY).2.2 t ht)
          ((hasSubexpTail_ofReal_of_hasLaw_gaussianReal hZ).2.2 t ht)
    _ = 4 * Real.exp ((v : ℝ) / 2) * Real.exp (-(t ^ (1 : ℝ))) := by ring

private lemma lintegral_ofReal_norm_rpow_le_of_hasSubexpTail [IsProbabilityMeasure P]
    (h : HasSubexpTail X P ϑ B) (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ p) ∂P ≤ ENNReal.ofReal (B * Real.Gamma (p / ϑ + 1)) := by
  have hϑ := h.1; have hB := h.2.1
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul P (f := fun ω ↦ ‖X ω‖)
    (g := fun t ↦ p * t ^ (p - 1)) (ae_of_all P fun _ ↦ norm_nonneg _) hX.norm
    (fun _ _ ↦
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < p - 1)).const_mul p)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      mul_nonneg hp.le (Real.rpow_nonneg ht.le _))
  simp_rw [show ∀ ω : Ω, ∫ t in (0 : ℝ)..‖X ω‖, p * t ^ (p - 1) = ‖X ω‖ ^ p from fun _ ↦ by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1)), sub_add_cancel,
      Real.zero_rpow hp.ne', sub_zero]; field_simp [hp.ne']] at hlayer
  have hint : IntegrableOn
      (fun t : ℝ ↦ B * p * (t ^ (p - 1) * Real.exp (-(t ^ ϑ)))) (Ioi 0) volume :=
    (show IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(t ^ ϑ))) (Ioi 0) volume by
      simpa [neg_one_mul] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (s := p - 1) (by linarith) hϑ zero_lt_one
    ).const_mul (B * p)
  rw [hlayer]
  calc ∫⁻ t in Ioi (0 : ℝ), P {a | t ≤ ‖X a‖} * ENNReal.ofReal (p * t ^ (p - 1))
      ≤ ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (B * p * (t ^ (p - 1) * Real.exp (-(t ^ ϑ)))) := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
        have htail : P {a | t ≤ ‖X a‖} ≤ ENNReal.ofReal (B * Real.exp (-(t ^ ϑ))) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
          exact ENNReal.ofReal_le_ofReal (h.2.2 t ht.le)
        refine (mul_le_mul_left htail _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ = ENNReal.ofReal (B * Real.Gamma (p / ϑ + 1)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
            mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)),
          integral_const_mul,
          integral_rpow_mul_exp_neg_rpow hϑ (by linarith : (-1 : ℝ) < p - 1),
          sub_add_cancel, Real.Gamma_add_one (div_pos hp hϑ).ne']; congr 1; ring

/-- Every `AEMeasurable` variable with `HasSubexpTail` lies in `L^p(P)` for all real `p > 0`. -/
theorem HasSubexpTail.memLp_of_pos [IsProbabilityMeasure P] (h : HasSubexpTail X P ϑ B)
    (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p) : MemLp X (ENNReal.ofReal p) P := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hX.aestronglyMeasurable]
  simp_rw [ENNReal.toReal_ofReal hp.le,
    show ∀ ω : Ω, ‖X ω‖ₑ ^ p = ENNReal.ofReal (‖X ω‖ ^ p) from fun _ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]]
  exact (lintegral_ofReal_norm_rpow_le_of_hasSubexpTail h hX hp).trans_lt ENNReal.ofReal_lt_top

/-- **Quantitative real-order moment bound.** `HasSubexpTail X P ϑ B` yields
`∫ ‖X‖^p ≤ B Γ(p/ϑ + 1)` for all real `p > 0`. -/
theorem HasSubexpTail.integral_norm_rpow_le [IsProbabilityMeasure P] (h : HasSubexpTail X P ϑ B)
    (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p) :
    ∫ ω, ‖X ω‖ ^ p ∂P ≤ B * Real.Gamma (p / ϑ + 1) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (hX.norm.pow_const p).aestronglyMeasurable]
  have hGnn : 0 ≤ B * Real.Gamma (p / ϑ + 1) :=
    mul_nonneg h.2.1.le (Real.Gamma_pos_of_pos (by have := h.1; positivity)).le
  simpa [ENNReal.toReal_ofReal hGnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_ofReal_norm_rpow_le_of_hasSubexpTail h hX hp)

/-- Every `AEMeasurable` variable with `HasSubexpTail` lies in `L^p(P)` for all `p : ℕ`. -/
theorem HasSubexpTail.memLp_of_nat [IsProbabilityMeasure P] (h : HasSubexpTail X P ϑ B)
    (hX : AEMeasurable X P) (p : ℕ) : MemLp X p P := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simpa using memLp_zero_iff_aestronglyMeasurable.mpr hX.aestronglyMeasurable
  · simpa using h.memLp_of_pos hX (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0))

/-- **Quantitative moment bound.** `HasSubexpTail X P ϑ B` yields `∫ ‖X‖^p ≤ B Γ(p/ϑ + 1)`. -/
theorem HasSubexpTail.integral_norm_pow_le [IsProbabilityMeasure P] (h : HasSubexpTail X P ϑ B)
    (hX : AEMeasurable X P) (p : ℕ) : ∫ ω, ‖X ω‖ ^ p ∂P ≤ B * Real.Gamma ((p : ℝ) / ϑ + 1) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have h0 := h.2.2 0 le_rfl
    rw [show {ω : Ω | (0 : ℝ) ≤ ‖X ω‖} = univ by ext; simp [norm_nonneg],
      Real.zero_rpow h.1.ne', neg_zero, Real.exp_zero, mul_one] at h0
    simpa [measureReal_def, Real.Gamma_one] using h0
  · simpa only [Real.rpow_natCast] using
      h.integral_norm_rpow_le hX (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0))

/-- **Heavy-tail counterexample.** No Pareto law `paretoMeasure t α` (`t, α > 0`) is subexp. -/
theorem not_hasSubexpTail_paretoMeasure {t α : ℝ} (ht : 0 < t) (hα : 0 < α) (ϑ B : ℝ) :
    ¬ HasSubexpTail (fun x : ℝ ↦ (x : ℂ)) (paretoMeasure t α) ϑ B := by
  intro h; have _ := isProbabilityMeasure_paretoMeasure ht hα; let p : ℕ := Nat.floor α + 1
  have hαp : α < (p : ℝ) := by simpa [p, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one α
  have hint_rpow : Integrable (fun x : ℝ ↦ x ^ (p : ℝ)) (paretoMeasure t α) :=
    ((h.memLp_of_nat Complex.measurable_ofReal.aemeasurable p).integrable_norm_pow
      (by positivity)).congr ((ae_paretoMeasure_mem_Ici t α).mono fun x hx ↦ by
      dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht.le.trans hx), Real.rpow_natCast])
  linarith [(integrable_rpow_paretoMeasure_iff ht hα (p : ℝ)).mp hint_rpow]

end SubexpTail

/-! ### Generalized and asymptotic Wigner ensembles and symmetry classes -/

section WignerPredicates
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
  (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)

/-- Generalized Wigner matrix predicate with variance bounds `0 < c₁ ≤ c₂` and unit row sums. -/
def IsGeneralizedWignerMatrix (c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ c₁ ≤ c₂ ∧ (∀ ω, (H ω).IsHermitian) ∧ (∀ i j : Fin N, Measurable fun ω ↦ H ω i j) ∧
  iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H ω p.1.1 p.1.2) P ∧
  (∀ i j : Fin N, MemLp (fun ω ↦ H ω i j) 2 P) ∧ (∀ i j : Fin N, ∫ ω, H ω i j ∂P = 0) ∧
  (∀ i : Fin N, ∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P = 1) ∧
  (∀ i j : Fin N, i ≠ j → c₁ / N ≤ ∫ ω, ‖H ω i j‖ ^ 2 ∂P) ∧
  (∀ i j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P ≤ c₂ / N)

/-- Definitional expansion of `ProbabilityTheory.IsGeneralizedWignerMatrix`. -/
theorem isGeneralizedWignerMatrix_def (c₁ c₂ : ℝ) :
    IsGeneralizedWignerMatrix H P c₁ c₂ ↔
      0 < c₁ ∧ c₁ ≤ c₂ ∧ (∀ ω, (H ω).IsHermitian) ∧ (∀ i j : Fin N, Measurable fun ω ↦ H ω i j) ∧
      iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H ω p.1.1 p.1.2) P ∧
      (∀ i j : Fin N, MemLp (fun ω ↦ H ω i j) 2 P) ∧ (∀ i j : Fin N, ∫ ω, H ω i j ∂P = 0) ∧
      (∀ i : Fin N, ∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P = 1) ∧
      (∀ i j : Fin N, i ≠ j → c₁ / N ≤ ∫ ω, ‖H ω i j‖ ^ 2 ∂P) ∧
      (∀ i j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P ≤ c₂ / N) := Iff.rfl

/-- Asymptotic generalized Wigner predicate allowing row-sum defect `≤ c₃ / N` (`0 ≤ c₃`). -/
def IsAsymptoticWignerMatrix (c₁ c₂ c₃ : ℝ) : Prop :=
  0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 ≤ c₃ ∧ (∀ ω, (H ω).IsHermitian) ∧
  (∀ i j : Fin N, Measurable fun ω ↦ H ω i j) ∧
  iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H ω p.1.1 p.1.2) P ∧
  (∀ i j : Fin N, MemLp (fun ω ↦ H ω i j) 2 P) ∧ (∀ i j : Fin N, ∫ ω, H ω i j ∂P = 0) ∧
  (∀ i : Fin N, |∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P - 1| ≤ c₃ / N) ∧
  (∀ i j : Fin N, i ≠ j → c₁ / N ≤ ∫ ω, ‖H ω i j‖ ^ 2 ∂P) ∧
  (∀ i j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P ≤ c₂ / N)

/-- Definitional expansion of `ProbabilityTheory.IsAsymptoticWignerMatrix`. -/
theorem isAsymptoticWignerMatrix_def (c₁ c₂ c₃ : ℝ) :
    IsAsymptoticWignerMatrix H P c₁ c₂ c₃ ↔
      0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 ≤ c₃ ∧ (∀ ω, (H ω).IsHermitian) ∧
      (∀ i j : Fin N, Measurable fun ω ↦ H ω i j) ∧
      iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H ω p.1.1 p.1.2) P ∧
      (∀ i j : Fin N, MemLp (fun ω ↦ H ω i j) 2 P) ∧ (∀ i j : Fin N, ∫ ω, H ω i j ∂P = 0) ∧
      (∀ i : Fin N, |∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P - 1| ≤ c₃ / N) ∧
      (∀ i j : Fin N, i ≠ j → c₁ / N ≤ ∫ ω, ‖H ω i j‖ ^ 2 ∂P) ∧
      (∀ i j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P ≤ c₂ / N) := Iff.rfl

/-- Complex Hermitian (`β = 2`) symmetry class for strictly upper-triangular entries. -/
def IsComplexHermitianEnsemble : Prop :=
  ∀ i j : Fin N, i < j → IndepFun (fun ω ↦ (H ω i j).re) (fun ω ↦ (H ω i j).im) P ∧
    ∫ ω, (H ω i j).re ^ 2 ∂P = ∫ ω, (H ω i j).im ^ 2 ∂P

/-- Definitional expansion of `ProbabilityTheory.IsComplexHermitianEnsemble`. -/
theorem isComplexHermitianEnsemble_def :
    IsComplexHermitianEnsemble H P ↔
      ∀ i j : Fin N, i < j → IndepFun (fun ω ↦ (H ω i j).re) (fun ω ↦ (H ω i j).im) P ∧
        ∫ ω, (H ω i j).re ^ 2 ∂P = ∫ ω, (H ω i j).im ^ 2 ∂P := Iff.rfl

variable {H P}
/-- Every generalized Wigner matrix is pointwise Hermitian. -/
theorem IsGeneralizedWignerMatrix.isHermitian {c₁ c₂ : ℝ}
    (h : IsGeneralizedWignerMatrix H P c₁ c₂) (ω : Ω) : (H ω).IsHermitian :=
  h.2.2.1 ω

/-- Every asymptotic generalized Wigner matrix is pointwise Hermitian. -/
theorem IsAsymptoticWignerMatrix.isHermitian {c₁ c₂ c₃ : ℝ}
    (h : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (ω : Ω) : (H ω).IsHermitian :=
  h.2.2.2.1 ω

/-- Every generalized Wigner matrix is an asymptotic Wigner matrix with row-sum defect `c₃ = 0`. -/
theorem IsGeneralizedWignerMatrix.isAsymptoticWignerMatrix {c₁ c₂ : ℝ}
    (h : IsGeneralizedWignerMatrix H P c₁ c₂) : IsAsymptoticWignerMatrix H P c₁ c₂ 0 :=
  let ⟨hc₁, hc₁₂, hh, hm, hi, h2, h0, hr, hl, hu⟩ := h
  ⟨hc₁, hc₁₂, le_rfl, hh, hm, hi, h2, h0, fun i ↦ by rw [hr i, sub_self, abs_zero, zero_div],
    hl, hu⟩

/-- Negation preserves the generalized Wigner matrix property. -/
theorem IsGeneralizedWignerMatrix.neg {c₁ c₂ : ℝ} (h : IsGeneralizedWignerMatrix H P c₁ c₂) :
    IsGeneralizedWignerMatrix (fun ω ↦ -H ω) P c₁ c₂ :=
  let ⟨hc₁, hc₁₂, hh, hm, hi, h2, h0, hr, hl, hu⟩ := h
  ⟨hc₁, hc₁₂, fun ω ↦ (hh ω).neg, fun i j ↦ (hm i j).neg,
    by simpa [Function.comp_def] using hi.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg),
    fun i j ↦ (h2 i j).neg, fun i j ↦ by simp [integral_neg, h0 i j],
    fun i ↦ by simpa using hr i, fun i j hij ↦ by simpa using hl i j hij,
    fun i j ↦ by simpa using hu i j⟩

/-- Negation preserves the asymptotic Wigner matrix property. -/
theorem IsAsymptoticWignerMatrix.neg {c₁ c₂ c₃ : ℝ} (h : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) :
    IsAsymptoticWignerMatrix (fun ω ↦ -H ω) P c₁ c₂ c₃ :=
  let ⟨hc₁, hc₁₂, hc₃, hh, hm, hi, h2, h0, hr, hl, hu⟩ := h
  ⟨hc₁, hc₁₂, hc₃, fun ω ↦ (hh ω).neg, fun i j ↦ (hm i j).neg,
    by simpa [Function.comp_def] using hi.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg),
    fun i j ↦ (h2 i j).neg, fun i j ↦ by simp [integral_neg, h0 i j],
    fun i ↦ by simpa using hr i, fun i j hij ↦ by simpa using hl i j hij,
    fun i j ↦ by simpa using hu i j⟩

/-- Negation preserves the complex Hermitian symmetry class. -/
theorem IsComplexHermitianEnsemble.neg (h : IsComplexHermitianEnsemble H P) :
    IsComplexHermitianEnsemble (fun ω ↦ -H ω) P := fun i j hij ↦
  ⟨by simpa [Function.comp_def] using (h i j hij).1.comp measurable_neg measurable_neg,
    by simpa using (h i j hij).2⟩
end WignerPredicates

/-- Real symmetric (`β = 1`) symmetry class: all matrix entries have vanishing imaginary part. -/
def IsRealSymmetricEnsemble {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ ω (i j : Fin N), (H ω i j).im = 0

/-- Definitional expansion of `ProbabilityTheory.IsRealSymmetricEnsemble`. -/
theorem isRealSymmetricEnsemble_def {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) :
    IsRealSymmetricEnsemble H ↔ ∀ ω (i j : Fin N), (H ω i j).im = 0 := Iff.rfl

/-- Negation preserves the real symmetric symmetry class. -/
theorem IsRealSymmetricEnsemble.neg {Ω : Type*} {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (h : IsRealSymmetricEnsemble H) : IsRealSymmetricEnsemble (fun ω ↦ -H ω) :=
  fun ω i j ↦ by simp [h ω i j]

/-- **Symmetry-class separation.** Real symmetric ensembles (`2 ≤ N`, positive `(0, 1)` variance)
are not complex Hermitian. -/
theorem not_isComplexHermitianEnsemble_of_isRealSymmetricEnsemble {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} (hN : 2 ≤ N)
    (hreal : IsRealSymmetricEnsemble H)
    (hvar : 0 < ∫ ω, ‖H ω ⟨0, by omega⟩ ⟨1, by omega⟩‖ ^ 2 ∂P) :
    ¬ IsComplexHermitianEnsemble H P := by
  intro hcplx; let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  rw [show (fun ω ↦ ‖H ω i0 i1‖ ^ 2) = fun ω ↦ (H ω i0 i1).re ^ 2 from funext fun ω ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hreal ω i0 i1]; ring,
    (hcplx i0 i1 (by simp [i0, i1])).2,
    show ∫ ω, (H ω i0 i1).im ^ 2 ∂P = 0 by simp [hreal _ i0 i1]] at hvar
  exact lt_irrefl 0 hvar
end ProbabilityTheory

/-! ### Deterministic matrix rescaling, negation, and low-dimensional Hermitian spectra -/

namespace Matrix.IsHermitian
section GeneralDim
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

private lemma ofReal_sub_ne_zero_of_im_ne_zero (x : ℝ) {w : ℂ} (hw : w.im ≠ 0) :
    (x : ℂ) - w ≠ 0 := fun h0 ↦ by
  have him := congr_arg Complex.im h0
  simp only [sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] at him; exact hw him

private lemma eigenvalues₀_eq_of_roots_charpoly (hA : A.IsHermitian)
    {μ : Fin (Fintype.card n) → ℝ} (hanti : Antitone μ)
    (hroots : A.charpoly.roots = Multiset.map (fun k ↦ (μ k : ℂ)) Finset.univ.val) :
    hA.eigenvalues₀ = μ := by
  have h1 := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Multiset.map_map, show (RCLike.re ∘ fun k ↦ (μ k : ℂ)) = μ from funext fun _ ↦ rfl]
    at h1
  refine List.ofFn_inj.mp (h1.symm.trans ?_)
  rw [Fin.univ_val_map, Multiset.coe_sort]; apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti.sortedGE_ofFn

private lemma charpoly_smul_real_roots (hA : A.IsHermitian) (c : ℝ) :
    ((c : ℂ) • A).charpoly.roots =
      Multiset.map (fun k ↦ ((c * hA.eigenvalues₀ k : ℝ) : ℂ)) Finset.univ.val := by
  have hchar : ((c : ℂ) • A).charpoly = ∏ i, (X - C ((c * hA.eigenvalues i : ℝ) : ℂ)) := by
    rw [show (c : ℂ) • A = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (diagonal fun i ↦ ((c * hA.eigenvalues i : ℝ) : ℂ)) by
        conv_lhs => rw [hA.spectral_theorem, ← map_smul]
        congr 1; ext i j; by_cases hij : i = j <;> simp [hij],
      Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]; simp [charpoly_diagonal]
  rw [hchar, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  let e : n ≃ Fin (Fintype.card n) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  rw [show Multiset.map (fun i : n ↦ ((c * hA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val =
      Multiset.map (fun k ↦ ((c * hA.eigenvalues₀ k : ℝ) : ℂ)) (Multiset.map e Finset.univ.val) by
      rw [Multiset.map_map]; rfl]
  exact congr_arg _ (congr_arg Finset.val (Finset.map_univ_equiv e))

/-- Scaling a Hermitian matrix by `c > 0` scales all decreasingly ordered eigenvalues by `c`. -/
theorem eigenvalues₀_smul_of_pos (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (k : Fin (Fintype.card n)) :
    (hA.smul (Complex.conj_ofReal c)).eigenvalues₀ k = c * hA.eigenvalues₀ k :=
  congr_fun (eigenvalues₀_eq_of_roots_charpoly (hA.smul (Complex.conj_ofReal c))
    (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hc.le)
    (charpoly_smul_real_roots hA c)) k

/-- Scaling a Hermitian matrix by `c > 0` rescales its Stieltjes transform. -/
theorem resolventTransform_spectralMeasure_smul [Nonempty n] (hA : A.IsHermitian) {c : ℝ}
    (hc : 0 < c) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform
        (((c : ℂ) • A).spectralMeasure (hA.smul (Complex.conj_ofReal c)) : Measure ℝ) z =
      (c : ℂ)⁻¹ * resolventTransform (A.spectralMeasure hA : Measure ℝ) ((c : ℂ)⁻¹ * z) := by
  rw [resolventTransform_apply,
    integral_spectralMeasure_eq_sum_eigenvalues₀ _ (hA.smul (Complex.conj_ofReal c)) (resolvent z),
    resolventTransform_apply,
    integral_spectralMeasure_eq_sum_eigenvalues₀ A hA (resolvent ((c : ℂ)⁻¹ * z)),
    Complex.real_smul, Complex.real_smul, mul_left_comm]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hA.eigenvalues₀_smul_of_pos hc k]
  have hcz : ((c : ℂ)⁻¹ * z).im ≠ 0 := by
    rw [← Complex.ofReal_inv, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    exact mul_ne_zero (inv_ne_zero hc.ne') hz
  simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr hc.ne',
    ofReal_sub_ne_zero_of_im_ne_zero (hA.eigenvalues₀ k) hcz,
    ofReal_sub_ne_zero_of_im_ne_zero (c * hA.eigenvalues₀ k) hz]

/-- Scaling a Hermitian matrix by `c > 0` rescales its resolvent `(c A - z I)⁻¹`. -/
theorem inv_smul_sub_smul_one (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z.im ≠ 0) :
    ((c : ℂ) • A - z • (1 : Matrix n n ℂ))⁻¹ =
      (c : ℂ)⁻¹ • (A - ((c : ℂ)⁻¹ * z) • (1 : Matrix n n ℂ))⁻¹ := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hcz : ((c : ℂ)⁻¹ * z).im ≠ 0 := by
    rw [← Complex.ofReal_inv, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    exact mul_ne_zero (inv_ne_zero hc.ne') hz
  have hfac : (c : ℂ) • A - z • (1 : Matrix n n ℂ) =
      (c : ℂ) • (A - ((c : ℂ)⁻¹ * z) • (1 : Matrix n n ℂ)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel_left₀ hcC]
  refine Matrix.inv_eq_right_inv ?_
  rw [hfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hcC, one_smul,
    Matrix.mul_nonsing_inv _ ((hA.isUnit_sub_smul_one_of_im_ne_zero hcz).map Matrix.detMonoidHom)]

open scoped Matrix.Norms.L2Operator in
/-- **Uniform resolvent perturbation bound under positive real rescaling.** -/
theorem l2_opNorm_inv_smul_sub_smul_one_sub_le (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : 0 < z.im) :
    ‖((c : ℂ) • A - z • (1 : Matrix n n ℂ))⁻¹ - (A - z • (1 : Matrix n n ℂ))⁻¹‖ ≤
      |c - 1| * (z.im⁻¹ + ‖z‖ / z.im ^ 2) := by
  set w : ℂ := (c : ℂ)⁻¹ * z
  have hwim : w.im = c⁻¹ * z.im := by
    simp only [w, ← Complex.ofReal_inv, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  have hw : 0 < w.im := hwim ▸ mul_pos (inv_pos.mpr hc) hz
  have hcnorm : ‖(c : ℂ)⁻¹ - 1‖ = |c - 1| / c := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show c⁻¹ - 1 = -(c - 1) / c by field_simp [hc.ne']; ring,
      abs_div, abs_neg, abs_of_pos hc]
  have hsplit : ((c : ℂ) • A - z • (1 : Matrix n n ℂ))⁻¹ - (A - z • (1 : Matrix n n ℂ))⁻¹ =
      ((c : ℂ)⁻¹ - 1) • (A - w • (1 : Matrix n n ℂ))⁻¹ +
        ((A - w • (1 : Matrix n n ℂ))⁻¹ - (A - z • (1 : Matrix n n ℂ))⁻¹) := by
    rw [hA.inv_smul_sub_smul_one hc hz.ne', sub_smul, one_smul]; abel
  have h1 : ‖((c : ℂ)⁻¹ - 1) • (A - w • (1 : Matrix n n ℂ))⁻¹‖ ≤ |c - 1| * z.im⁻¹ := by
    rw [norm_smul, hcnorm]
    refine (mul_le_mul_of_nonneg_left (hA.l2_opNorm_inv_sub_smul_one_le hw.ne')
      (by positivity)).trans_eq ?_
    rw [RCLike.im_eq_complex_im, abs_of_pos hw, hwim, mul_inv, inv_inv]
    field_simp [hc.ne', hz.ne']
  have h2 : ‖(A - w • (1 : Matrix n n ℂ))⁻¹ - (A - z • (1 : Matrix n n ℂ))⁻¹‖ ≤
      |c - 1| * (‖z‖ / z.im ^ 2) := by
    refine (hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_parameter hw.ne' hz.ne').trans_eq ?_
    rw [RCLike.im_eq_complex_im, abs_of_pos hw, abs_of_pos hz, hwim,
      show w - z = ((c : ℂ)⁻¹ - 1) * z by simp only [w]; ring, norm_mul, hcnorm]
    field_simp [hc.ne', hz.ne']
  rw [hsplit]
  calc ‖((c : ℂ)⁻¹ - 1) • (A - w • (1 : Matrix n n ℂ))⁻¹ +
          ((A - w • (1 : Matrix n n ℂ))⁻¹ - (A - z • (1 : Matrix n n ℂ))⁻¹)‖
      ≤ ‖((c : ℂ)⁻¹ - 1) • (A - w • (1 : Matrix n n ℂ))⁻¹‖ +
          ‖(A - w • (1 : Matrix n n ℂ))⁻¹ - (A - z • (1 : Matrix n n ℂ))⁻¹‖ := norm_add_le _ _
    _ ≤ |c - 1| * z.im⁻¹ + |c - 1| * (‖z‖ / z.im ^ 2) := add_le_add h1 h2
    _ = |c - 1| * (z.im⁻¹ + ‖z‖ / z.im ^ 2) := by ring

/-- **Uniform Stieltjes perturbation bound under positive real rescaling.** -/
theorem norm_resolventTransform_spectralMeasure_smul_sub_le [Nonempty n] (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform
        (((c : ℂ) • A).spectralMeasure (hA.smul (Complex.conj_ofReal c)) : Measure ℝ) z -
      resolventTransform (A.spectralMeasure hA : Measure ℝ) z‖ ≤
      |c - 1| * (z.im⁻¹ + ‖z‖ / z.im ^ 2) := by
  have hAc := hA.smul (Complex.conj_ofReal c)
  rw [Matrix.resolventTransform_spectralMeasure _ hAc (hAc.notMem_spectrum_of_im_ne_zero hz.ne'),
    Matrix.resolventTransform_spectralMeasure _ hA (hA.notMem_spectrum_of_im_ne_zero hz.ne'),
    ← mul_sub, ← Matrix.trace_sub]
  exact (Matrix.norm_normalized_trace_le_l2_opNorm _).trans
    (hA.l2_opNorm_inv_smul_sub_smul_one_sub_le hc hz)
end GeneralDim

/-- The largest eigenvalue of `-A` is the negative of the smallest eigenvalue of `A`. -/
theorem eigenvalues₀_neg_zero {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    hA.neg.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hN⟩ =
      -hA.eigenvalues₀ ⟨N - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hN zero_lt_one⟩ :=
  (hA.eigenvalues₀_neg ⟨0, by rw [Fintype.card_fin]; exact hN⟩).trans
    (congr_arg Neg.neg (congr_arg hA.eigenvalues₀ (Fin.ext (by simp [Fin.rev]))))

private lemma diag_eq_ofReal_re {n : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    A i i = ((A i i).re : ℂ) := by
  have him := congr_arg Complex.im
    (show star (A i i) = A i i by simpa [conjTranspose_apply] using congr_fun (congr_fun hA i) i)
  exact Complex.ext rfl (by simp only [Complex.star_def, conj_im, ofReal_im] at him ⊢; linarith)

/-- The sole eigenvalue of a `1 × 1` complex Hermitian matrix `A` is `(A 0 0).re`. -/
theorem eigenvalues₀_fin_one {A : Matrix (Fin 1) (Fin 1) ℂ} (hA : A.IsHermitian) :
    hA.eigenvalues₀ 0 = (A 0 0).re := by
  have hchar : A.charpoly = X - C ((A 0 0).re : ℂ) := by
    rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq, Fin.default_eq_zero]
    conv_lhs => rw [diag_eq_ofReal_re hA 0]
  exact congr_fun (eigenvalues₀_eq_of_roots_charpoly hA (μ := fun _ ↦ (A 0 0).re)
    (fun _ _ _ ↦ le_rfl) (by rw [hchar, Polynomial.roots_X_sub_C]; simp)) 0

/-- The Stieltjes transform of a `1 × 1` complex Hermitian matrix `A` is `((A 0 0).re - z)⁻¹`. -/
theorem resolventTransform_spectralMeasure_fin_one {A : Matrix (Fin 1) (Fin 1) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (A.spectralMeasure hA : Measure ℝ) z = (((A 0 0).re : ℂ) - z)⁻¹ := by
  let B : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (((A 0 0).re : ℂ) - z)⁻¹
  have hmul : (A - z • 1) * B = 1 := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
      smul_eq_mul, mul_one, B]
    conv_lhs => rw [diag_eq_ofReal_re hA 0]
    exact mul_inv_cancel₀ (ofReal_sub_ne_zero_of_im_ne_zero (A 0 0).re hz)
  have hspec : z ∉ spectrum ℂ A := by
    rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one]
    refine (isUnit_iff_exists.mpr ⟨B, hmul, (by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one, mul_comm] :
      B * (A - z • 1) = (A - z • 1) * B).trans hmul⟩).neg |> fun h ↦ by simpa [neg_sub] using h
  rw [Matrix.resolventTransform_spectralMeasure A hA hspec, Fintype.card_fin, Nat.cast_one, inv_one,
    one_mul, Matrix.inv_eq_right_inv hmul]; simp [Matrix.trace, B]

private lemma eigenvalues₀_fin_two_pair {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    hA.eigenvalues₀ 0 = ((A 0 0).re + (A 1 1).re +
        Real.sqrt (((A 0 0).re - (A 1 1).re) ^ 2 + 4 * ‖A 0 1‖ ^ 2)) / 2 ∧
    hA.eigenvalues₀ 1 = ((A 0 0).re + (A 1 1).re -
        Real.sqrt (((A 0 0).re - (A 1 1).re) ^ 2 + 4 * ‖A 0 1‖ ^ 2)) / 2 := by
  set a := (A 0 0).re; set d := (A 1 1).re; set r := ‖A 0 1‖
  set Δ := Real.sqrt ((a - d) ^ 2 + 4 * r ^ 2); set l0 := (a + d + Δ) / 2; set l1 := (a + d - Δ) / 2
  let μ : Fin (Fintype.card (Fin 2)) → ℝ := fun k ↦ if k.val = 0 then l0 else l1
  have hΔ_nn : 0 ≤ Δ := Real.sqrt_nonneg _
  have hΔ_sqC : (Δ : ℂ) ^ 2 = ((a : ℂ) - (d : ℂ)) ^ 2 + 4 * ((r : ℂ)) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (a - d) ^ 2 + 4 * r ^ 2)
  have hchar : A.charpoly = (X - C (l0 : ℂ)) * (X - C (l1 : ℂ)) := by
    have h00 := diag_eq_ofReal_re hA 0; have h11 := diag_eq_ofReal_re hA 1
    have h10 : A 1 0 = star (A 0 1) := by
      simpa [conjTranspose_apply] using (congr_fun (congr_fun hA 1) 0).symm
    rw [Matrix.charpoly_fin_two,
      show A.trace = (l0 : ℂ) + (l1 : ℂ) by
        rw [Matrix.trace_fin_two, h00, h11]; simp only [l0, l1]; push_cast; ring,
      show A.det = (l0 : ℂ) * (l1 : ℂ) by
        rw [Matrix.det_fin_two, h00, h11, h10, Complex.star_def, Complex.mul_conj']
        simp only [l0, l1]; push_cast; linear_combination hΔ_sqC / 4,
      map_add, map_mul]; ring
  have heq : hA.eigenvalues₀ = μ := eigenvalues₀_eq_of_roots_charpoly hA (fun i j hij ↦ by
    have : i.val ≤ j.val := hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;> simp only [hi0, hj0, ↓reduceIte, μ]
      <;> first | exact le_rfl | (simp only [l0, l1]; linarith) | omega) (by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      show (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {⟨0, by simp⟩, ⟨1, by simp⟩} by
        ext k; have hk : k.val < 2 := by simpa using k.isLt
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
        omega,
      Finset.insert_val_of_notMem (by simp), Finset.singleton_val,
      Multiset.map_cons, Multiset.map_singleton]; simp [μ])
  have h1ne : (1 : Fin (Fintype.card (Fin 2))).val ≠ 0 := by simp
  exact ⟨by simpa [μ] using congr_fun heq 0, by simpa [μ, h1ne] using congr_fun heq 1⟩

/-- Closed-form largest eigenvalue of a `2 × 2` complex Hermitian matrix. -/
theorem eigenvalues₀_fin_two_zero {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    hA.eigenvalues₀ 0 = ((A 0 0).re + (A 1 1).re +
      Real.sqrt (((A 0 0).re - (A 1 1).re) ^ 2 + 4 * ‖A 0 1‖ ^ 2)) / 2 :=
  (eigenvalues₀_fin_two_pair hA).1

/-- Closed-form smallest eigenvalue of a `2 × 2` complex Hermitian matrix. -/
theorem eigenvalues₀_fin_two_one {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    hA.eigenvalues₀ 1 = ((A 0 0).re + (A 1 1).re -
      Real.sqrt (((A 0 0).re - (A 1 1).re) ^ 2 + 4 * ‖A 0 1‖ ^ 2)) / 2 :=
  (eigenvalues₀_fin_two_pair hA).2

/-- Exact spectral gap of a `2 × 2` complex Hermitian matrix. -/
theorem eigenvalues₀_fin_two_gap {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    hA.eigenvalues₀ 0 - hA.eigenvalues₀ 1 =
      Real.sqrt (((A 0 0).re - (A 1 1).re) ^ 2 + 4 * ‖A 0 1‖ ^ 2) := by
  rw [hA.eigenvalues₀_fin_two_zero, hA.eigenvalues₀_fin_two_one]; ring

/-- **Rayleigh--Ritz lower bound.** For hollow Hermitian `A`, `‖A i j‖ ≤ λ₀(A)`. -/
theorem norm_apply_le_eigenvalues₀_zero_of_diag_zero {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 0) (i j : Fin N) :
    ‖A i j‖ ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hcard_pos : 0 < Fintype.card (Fin N) := Fintype.card_pos
  by_cases hij : i = j
  · subst hij; rw [hdiag i, norm_zero]
    have htr : ∑ k : Fin (Fintype.card (Fin N)), hA.eigenvalues₀ k = 0 := by
      have h1 := congr_arg Complex.re (hA.trace_pow_eq_sum_eigenvalues_pow 1)
      simp only [pow_one, Matrix.trace, Matrix.diag_apply, hdiag, Finset.sum_const_zero, zero_re,
        Complex.re_sum] at h1
      rw [h1]
      exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm hA.eigenvalues₀).symm
    have hle := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
      hA.eigenvalues₀_antitone (Fin.zero_le k)
    rw [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    exact nonneg_of_mul_nonneg_right hle (Nat.cast_pos.mpr hcard_pos)
  · let f : Fin 2 ↪ Fin N := ⟨![i, j], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    have hf0 : f 0 = i := rfl; have hf1 : f 1 = j := rfl
    have hinter := hA.eigenvalues₀_submatrix_le f 0
    have hsub : (hA.submatrix f).eigenvalues₀ 0 = ‖A i j‖ := by
      rw [eigenvalues₀_fin_two_zero (hA.submatrix f)]
      simp only [Matrix.submatrix_apply, hf0, hf1, hdiag, zero_re, sub_zero, zero_add,
        zero_pow two_ne_zero]
      rw [show 4 * ‖A i j‖ ^ 2 = (2 * ‖A i j‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
    rwa [hsub, show Fin.castLE (Fintype.card_le_of_embedding f) (0 : Fin (Fintype.card (Fin 2))) =
      ⟨0, hcard_pos⟩ from Fin.ext rfl] at hinter

end Matrix.IsHermitian

/-! ### Canonical Gaussian product space and GOE / GUE witnesses -/

namespace ProbabilityTheory

/-- Canonical product probability measure of `N²` independent standard real Gaussians. -/
def gaussianMatrixMeasure (N : ℕ) : Measure (Fin N × Fin N → ℝ) :=
  Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1

/-- Definitional expansion of `ProbabilityTheory.gaussianMatrixMeasure`. -/
theorem gaussianMatrixMeasure_def (N : ℕ) :
    gaussianMatrixMeasure N = Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1 := (rfl)

/-- `gaussianMatrixMeasure N` is a probability measure. -/
instance isProbabilityMeasure_gaussianMatrixMeasure (N : ℕ) :
    IsProbabilityMeasure (gaussianMatrixMeasure N) := by
  rw [gaussianMatrixMeasure_def]; infer_instance

/-- Each coordinate projection under `gaussianMatrixMeasure N` has law `gaussianReal 0 1`. -/
theorem hasLaw_eval_gaussianMatrixMeasure (N : ℕ) (p : Fin N × Fin N) :
    HasLaw (fun g : Fin N × Fin N → ℝ ↦ g p) (gaussianReal 0 1) (gaussianMatrixMeasure N) :=
  (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p).hasLaw

/-- The `N²` coordinate projections under `gaussianMatrixMeasure N` are mutually independent. -/
theorem iIndepFun_eval_gaussianMatrixMeasure (N : ℕ) :
    iIndepFun (fun p : Fin N × Fin N ↦ fun g : Fin N × Fin N → ℝ ↦ g p)
      (gaussianMatrixMeasure N) :=
  iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

section GaussianEnsembles
private lemma norm_inv_sqrt_sq (N : ℕ) : ‖((Real.sqrt N)⁻¹ : ℂ)‖ ^ 2 = (N : ℝ)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma stdGaussian_coord_memLp_two (N : ℕ) (p : Fin N × Fin N) :
    MemLp (fun g : Fin N × Fin N → ℝ ↦ g p) 2 (gaussianMatrixMeasure N) :=
  (hasLaw_eval_gaussianMatrixMeasure N p).memLp (memLp_id_gaussianReal 2)

private lemma stdGaussian_coord_integral (N : ℕ) (p : Fin N × Fin N) :
    ∫ g, g p ∂gaussianMatrixMeasure N = 0 := by
  rw [(hasLaw_eval_gaussianMatrixMeasure N p).integral_eq, integral_id_gaussianReal]

private lemma stdGaussian_coord_integral_sq (N : ℕ) (p : Fin N × Fin N) :
    ∫ g, g p ^ 2 ∂gaussianMatrixMeasure N = 1 :=
  ((hasLaw_eval_gaussianMatrixMeasure N p).integral_comp (f := fun x : ℝ ↦ x ^ 2)
    (measurable_id.pow_const 2).aestronglyMeasurable).trans (by rw [integral_sq_gaussianReal]; simp)

private lemma stdGaussian_scaled_moments (N : ℕ) (p : Fin N × Fin N) (c : ℂ) :
    Measurable (fun g : Fin N × Fin N → ℝ ↦ c * (g p : ℂ)) ∧
    MemLp (fun g : Fin N × Fin N → ℝ ↦ c * (g p : ℂ)) 2 (gaussianMatrixMeasure N) ∧
    ∫ g, c * (g p : ℂ) ∂gaussianMatrixMeasure N = 0 ∧
    ∫ g, ‖c * (g p : ℂ)‖ ^ 2 ∂gaussianMatrixMeasure N = ‖c‖ ^ 2 := by
  refine ⟨by fun_prop,
    (Complex.ofRealCLM.comp_memLp' (stdGaussian_coord_memLp_two N p)).const_mul c,
    by rw [integral_const_mul, integral_complex_ofReal, stdGaussian_coord_integral]; simp, ?_⟩
  simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul, stdGaussian_coord_integral_sq, mul_one]

private abbrev entryMomentSpec (N : ℕ) (f : (Fin N × Fin N → ℝ) → ℂ) (v : ℝ) : Prop :=
  Measurable f ∧ MemLp f 2 (gaussianMatrixMeasure N) ∧
  ∫ g, f g ∂gaussianMatrixMeasure N = 0 ∧ (0 < N → ∫ g, ‖f g‖ ^ 2 ∂gaussianMatrixMeasure N = v)

private lemma entry_moments_of_hermitian {N : ℕ}
    {H : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ} {v : Fin N → Fin N → ℝ}
    (hherm : ∀ g, (H g).IsHermitian) (hv : ∀ i j, v i j = v j i)
    (hle : ∀ {i j : Fin N}, i ≤ j → entryMomentSpec N (fun g ↦ H g i j) (v i j)) (i j : Fin N) :
    entryMomentSpec N (fun g ↦ H g i j) (v i j) := by
  rcases le_total i j with hij | hji
  · exact hle hij
  · have h := hle hji
    simp_rw [show ∀ g, H g i j = star (H g j i) from fun g ↦ by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun (hherm g) i) j).symm]
    exact ⟨Complex.continuous_conj.measurable.comp h.1,
      Complex.conjCLE.toContinuousLinearMap.comp_memLp' h.2.1,
      by simpa [Complex.star_def, integral_conj] using congr_arg star h.2.2.1,
      fun hN ↦ by simpa only [norm_star, hv i j] using h.2.2.2 hN⟩

private lemma hasSubexpTail_gaussianEnsemble_of_le (β N : ℕ) (hN : 0 < N) {B : ℝ}
    (hle : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = 1 → ∀ {a b : Fin N}, a ≤ b →
      HasSubexpTail (fun g ↦ ((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble β N g a b)
        (gaussianMatrixMeasure N) 1 B) (i j : Fin N) :
    HasSubexpTail (fun g ↦ ((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble β N g i j)
      (gaussianMatrixMeasure N) 1 B := by
  have hsq : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne')
  rcases le_total i j with hij | hji
  · exact hle hsq hij
  · simp_rw [show ∀ g, ((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble β N g i j =
      star (((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble β N g j i) from fun g ↦ by
      rw [star_mul', show star ((Real.sqrt N : ℝ) : ℂ) = ((Real.sqrt N : ℝ) : ℂ) by simp,
        show star (gaussianEnsemble β N g j i) = gaussianEnsemble β N g i j by
          simpa [Matrix.conjTranspose_apply] using
            congr_fun (congr_fun (isHermitian_gaussianEnsemble β N g) i) j]]
    exact (hle hsq hji).star

private def upperTriBlock {N : ℕ} (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
    Finset (Fin N × Fin N) := if p.1.1 = p.1.2 then {p.1} else {p.1, (p.1.2, p.1.1)}

private lemma mem_upperTriBlock_iff {N : ℕ} (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2})
    (x : Fin N × Fin N) : x ∈ upperTriBlock p ↔ x = p.1 ∨ x = (p.1.2, p.1.1) := by
  dsimp only [upperTriBlock]; split_ifs with hp
  · simp [show (p.1.2, p.1.1) = p.1 from Prod.ext hp.symm hp]
  · simp

private lemma pairwise_disjoint_upperTriBlock {N : ℕ} :
    Pairwise (Disjoint on (upperTriBlock (N := N))) := by
  rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨a, b⟩, hab⟩ hpq
  change Disjoint (upperTriBlock ⟨(i, j), hij⟩) (upperTriBlock ⟨(a, b), hab⟩)
  rw [Finset.disjoint_left]; intro x hxp hxq; rw [mem_upperTriBlock_iff] at hxp hxq
  apply hpq; apply Subtype.ext; dsimp only at hij hab hxp hxq ⊢
  rcases hxp with rfl | rfl <;> rcases hxq with h | h <;> rcases Prod.mk.inj h with ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · have : i = j := le_antisymm hij (by rw [h1, h2]; exact hab)
    exact Prod.ext (by rw [← h2, ← this]) (by rw [← h1, this])
  · have : i = j := le_antisymm hij (by rw [h1, h2]; exact hab)
    exact Prod.ext (this.trans h1) (this.symm.trans h2)
  · exact Prod.ext h2 h1

private lemma gaussianEnsemble_two_entry_moments (N : ℕ) (i j : Fin N) :
    entryMomentSpec N (fun g ↦ gaussianEnsemble 2 N g i j) (N : ℝ)⁻¹ :=
  entry_moments_of_hermitian (v := fun _ _ ↦ (N : ℝ)⁻¹) (isHermitian_gaussianEnsemble 2 N)
    (fun _ _ ↦ rfl) (fun {i j} hij ↦ by
    have h2 : (2 : ℕ) ≠ 1 := by decide
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp_rw [gaussianEnsemble_apply_self_of_ne_one _ h2 i]
      have hm := stdGaussian_scaled_moments N (i, i) ((Real.sqrt N)⁻¹ : ℂ)
      exact ⟨hm.1, hm.2.1, hm.2.2.1, fun _ ↦ hm.2.2.2.trans (norm_inv_sqrt_sq N)⟩
    · simp_rw [gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hlt]
      have hmi : MemLp (fun g ↦ (g (i, j) : ℂ)) 2 (gaussianMatrixMeasure N) :=
        Complex.ofRealCLM.comp_memLp' (stdGaussian_coord_memLp_two N (i, j))
      have hmj : MemLp (fun g ↦ (g (j, i) : ℂ)) 2 (gaussianMatrixMeasure N) :=
        Complex.ofRealCLM.comp_memLp' (stdGaussian_coord_memLp_two N (j, i))
      refine ⟨by fun_prop, ?_, ?_, fun _ ↦ ?_⟩
      · rw [show (fun g : Fin N × Fin N → ℝ ↦ ((Real.sqrt N)⁻¹ : ℂ) *
              (((g (i, j) : ℂ) + Complex.I * (g (j, i) : ℂ)) / (Real.sqrt 2 : ℝ))) =
            fun g ↦ (((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹)) *
              ((g (i, j) : ℂ) + Complex.I * (g (j, i) : ℂ)) from funext fun _ ↦ by ring]
        exact (hmi.add (hmj.const_mul Complex.I)).const_mul _
      · rw [integral_const_mul, integral_div, integral_add (hmi.integrable one_le_two)
            ((hmj.const_mul Complex.I).integrable one_le_two), integral_const_mul,
          integral_complex_ofReal, integral_complex_ofReal, stdGaussian_coord_integral,
          stdGaussian_coord_integral]; simp
      · simp_rw [norm_mul, mul_pow, norm_inv_sqrt_sq N, Complex.norm_sq_add_I_mul_div_sqrt_two]
        rw [integral_const_mul, integral_div,
          integral_add (stdGaussian_coord_memLp_two N (i, j)).integrable_sq
            (stdGaussian_coord_memLp_two N (j, i)).integrable_sq,
          stdGaussian_coord_integral_sq, stdGaussian_coord_integral_sq]; norm_num) i j

/-- **GUE is a generalized Wigner matrix** with variance bounds `c₁ = c₂ = 1`. -/
theorem isGeneralizedWignerMatrix_gaussianEnsemble_two (N : ℕ) (hN : 0 < N) :
    IsGeneralizedWignerMatrix (gaussianEnsemble 2 N) (gaussianMatrixMeasure N) 1 1 := by
  let φ : (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) → (upperTriBlock p → ℝ) → ℂ := fun p u ↦
    if p.1.1 = p.1.2 then
      ((Real.sqrt N)⁻¹ : ℂ) * (u ⟨p.1, (mem_upperTriBlock_iff p _).mpr (.inl rfl)⟩ : ℂ)
    else ((Real.sqrt N)⁻¹ : ℂ) *
      (((u ⟨p.1, (mem_upperTriBlock_iff p _).mpr (.inl rfl)⟩ : ℂ) + Complex.I *
        (u ⟨(p.1.2, p.1.1), (mem_upperTriBlock_iff p _).mpr (.inr rfl)⟩ : ℂ)) / (Real.sqrt 2 : ℝ))
  have hmom := gaussianEnsemble_two_entry_moments N
  refine ⟨zero_lt_one, le_rfl, isHermitian_gaussianEnsemble 2 N, fun i j ↦ (hmom i j).1, ?_,
    fun i j ↦ (hmom i j).2.1, fun i j ↦ (hmom i j).2.2.1, fun i ↦ ?_,
    fun i j _ ↦ by rw [(hmom i j).2.2.2 hN, one_div],
    fun i j ↦ by rw [(hmom i j).2.2.2 hN, one_div]⟩
  · refine (((iIndepFun_eval_gaussianMatrixMeasure N).finsets_comp
      (fun p ↦ (measurable_pi_apply p).aemeasurable) upperTriBlock
      pairwise_disjoint_upperTriBlock).comp φ
      (fun p ↦ by dsimp only [φ]; split_ifs <;> fun_prop)).congr fun p ↦ .of_forall fun g ↦ ?_
    rcases p with ⟨⟨i, j⟩, hij⟩; dsimp only [Function.comp_def, φ]; split_ifs with hp
    · subst hp; exact (gaussianEnsemble_apply_self_of_ne_one g (by decide) i).symm
    · exact (gaussianEnsemble_apply_of_lt_of_ne_one g (by decide) (lt_of_le_of_ne hij hp)).symm
  · simp_rw [(hmom i _).2.2.2 hN]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-- GUE (`β = 2`) belongs to the complex Hermitian symmetry class. -/
theorem isComplexHermitianEnsemble_gaussianEnsemble_two (N : ℕ) :
    IsComplexHermitianEnsemble (gaussianEnsemble 2 N) (gaussianMatrixMeasure N) := fun i j hij ↦ by
  have hsplit (g : Fin N × Fin N → ℝ) : gaussianEnsemble 2 N g i j =
      ((((Real.sqrt N)⁻¹ / Real.sqrt 2 * g (i, j) : ℝ) : ℂ)) +
        Complex.I * (((Real.sqrt N)⁻¹ / Real.sqrt 2 * g (j, i) : ℝ) : ℂ) := by
    rw [gaussianEnsemble_apply_of_lt_of_ne_one g (by decide) hij]; push_cast; ring
  simp_rw [show ∀ g, (gaussianEnsemble 2 N g i j).re = ((Real.sqrt N)⁻¹ / Real.sqrt 2) * g (i, j)
      from fun g ↦ by
        rw [hsplit g]; simp only [Complex.add_re, Complex.mul_re, ofReal_re, ofReal_im, I_re, I_im]
        ring,
    show ∀ g, (gaussianEnsemble 2 N g i j).im = ((Real.sqrt N)⁻¹ / Real.sqrt 2) * g (j, i)
      from fun g ↦ by
        rw [hsplit g]; simp only [Complex.add_im, Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im,
          zero_mul, one_mul, zero_add]]
  have hind := (iIndepFun_eval_gaussianMatrixMeasure N).indepFun
    (fun h : (i, j) = (j, i) ↦ hij.ne (Prod.mk.inj h).1)
  exact ⟨by simpa [Function.comp_def] using
      hind.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id),
    by simp_rw [mul_pow, integral_const_mul, stdGaussian_coord_integral_sq]⟩

/-- Rescaled GUE entries `√N * H_{ij}` satisfy uniform `HasSubexpTail` with `(1, 4 exp (1/2))`. -/
theorem hasSubexpTail_gaussianEnsemble_two (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    HasSubexpTail (fun g ↦ ((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 2 N g i j)
      (gaussianMatrixMeasure N) 1 (4 * Real.exp (1 / 2)) :=
  hasSubexpTail_gaussianEnsemble_of_le 2 N hN (fun hsq {a b} hab ↦ by
    have h2 : (2 : ℕ) ≠ 1 := by decide
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp_rw [gaussianEnsemble_apply_self_of_ne_one _ h2 a, ← mul_assoc, hsq, one_mul]
      refine (hasSubexpTail_ofReal_of_hasLaw_gaussianReal
        (hasLaw_eval_gaussianMatrixMeasure N (a, a))).of_le_const ?_
      have : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _; norm_num at this ⊢; linarith
    · simp_rw [gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hlt, ← mul_assoc, hsq, one_mul]
      simpa using hasSubexpTail_complex_gaussian
        (hasLaw_eval_gaussianMatrixMeasure N (a, b)) (hasLaw_eval_gaussianMatrixMeasure N (b, a)))
    i j

private lemma measureReal_ge_le_exp_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0} (hY : HasLaw Y (gaussianReal 0 v) P)
    (hv : 0 < (v : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ Y ω} ≤ Real.exp (-(t ^ 2 / (2 * (v : ℝ)))) := by
  have _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])
  · set lam : ℝ := t / (v : ℝ)
    have hlam : 0 < lam := div_pos ht_pos hv
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω ↦ (Real.exp_pos (lam * Y ω)).le)
      (mgf_pos_iff.mp (mgf_gaussianReal hY lam ▸ Real.exp_pos _)) (Real.exp (lam * t))
    rw [show {ω | Real.exp (lam * t) ≤ Real.exp (lam * Y ω)} = {ω | t ≤ Y ω} by
        ext ω; simp only [mem_ofPred_eq, Real.exp_le_exp, mul_le_mul_iff_right₀ hlam],
      show ∫ ω, Real.exp (lam * Y ω) ∂P = Real.exp ((v : ℝ) * lam ^ 2 / 2) by
        simpa [mgf] using mgf_gaussianReal hY lam] at hmarkov
    have hdiv := (le_div_iff₀' (Real.exp_pos (lam * t))).mpr hmarkov
    rw [← Real.exp_sub] at hdiv
    refine hdiv.trans_eq (congrArg Real.exp ?_)
    simp only [lam]; field_simp [hv.ne']; ring

private lemma measureReal_norm_ofReal_ge_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0} (hY : HasLaw Y (gaussianReal 0 v) P)
    (hv : 0 < (v : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖(Y ω : ℂ)‖} ≤ 2 * Real.exp (-(t ^ 2 / (2 * (v : ℝ)))) := by
  have _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hYneg : HasLaw (fun ω ↦ -Y ω) (gaussianReal 0 v) P := by
    convert gaussianReal_const_mul hY (-1) using 1 <;> [ext ω; skip] <;> simp
  have hsub : {ω | t ≤ ‖(Y ω : ℂ)‖} ⊆ {ω | t ≤ Y ω} ∪ {ω | t ≤ -Y ω} := fun ω hω ↦ by
    simpa only [mem_ofPred_eq, mem_union, Complex.norm_real, Real.norm_eq_abs, le_abs] using hω
  calc P.real {ω | t ≤ ‖(Y ω : ℂ)‖} ≤ P.real {ω | t ≤ Y ω} + P.real {ω | t ≤ -Y ω} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-(t ^ 2 / (2 * (v : ℝ)))) + Real.exp (-(t ^ 2 / (2 * (v : ℝ)))) :=
        add_le_add (measureReal_ge_le_exp_sq_of_hasLaw_gaussianReal hY hv ht)
          (measureReal_ge_le_exp_sq_of_hasLaw_gaussianReal hYneg hv ht)
    _ = 2 * Real.exp (-(t ^ 2 / (2 * (v : ℝ)))) := by ring

private lemma gaussianEnsemble_tail_of_le (β N : ℕ) (hN : 0 < N) {t bound : ℝ}
    (hle : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = 1 → ∀ {a b : Fin N}, a ≤ b →
      (gaussianMatrixMeasure N).real
          {g | t ≤ ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble β N g a b‖} ≤ bound)
    (i j : Fin N) :
    (gaussianMatrixMeasure N).real
        {g | t ≤ ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble β N g i j‖} ≤ bound := by
  have hsq : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne')
  rcases le_total i j with hij | hji
  · exact hle hsq hij
  · simp_rw [show ∀ g, ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble β N g i j‖ =
        ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble β N g j i‖ from fun g ↦ by
      rw [← norm_star, star_mul',
        show star ((Real.sqrt N : ℝ) : ℂ) = ((Real.sqrt N : ℝ) : ℂ) by simp,
        show star (gaussianEnsemble β N g i j) = gaussianEnsemble β N g j i by
          simpa [Matrix.conjTranspose_apply] using
            congr_fun (congr_fun (isHermitian_gaussianEnsemble β N g) j) i]]
    exact hle hsq hji

/-- **Exact sub-Gaussian tail for GUE.** Every rescaled entry satisfies
`P(‖√N H_{ij}‖ ≥ t) ≤ 2 exp (-t² / 2)` for all `t ≥ 0`. -/
theorem gaussianEnsemble_two_subgaussian_tail {N : ℕ} (hN : 0 < N) (i j : Fin N) {t : ℝ}
    (ht : 0 ≤ t) :
    (gaussianMatrixMeasure N).real
        {g | t ≤ ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 2 N g i j‖} ≤
      2 * Real.exp (-(t ^ 2 / 2)) :=
  gaussianEnsemble_tail_of_le 2 N hN (fun hsq {a b} hab ↦ by
    have h2 : (2 : ℕ) ≠ 1 := by decide
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp_rw [gaussianEnsemble_apply_self_of_ne_one _ h2 a, ← mul_assoc, hsq, one_mul]
      simpa using measureReal_norm_ofReal_ge_le_of_hasLaw_gaussianReal
        (hasLaw_eval_gaussianMatrixMeasure N (a, a)) zero_lt_one ht
    · simp_rw [gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hlt, ← mul_assoc, hsq, one_mul]
      let idx : Fin 2 → Fin N × Fin N := ![(a, b), (b, a)]
      have hidx : Function.Injective idx := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [idx, hlt.ne, hlt.ne']
      have hchi := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian
        ((iIndepFun_eval_gaussianMatrixMeasure N).precomp hidx)
        (fun k ↦ hasLaw_eval_gaussianMatrixMeasure N (idx k))
      have hsum : HasLaw (fun g : Fin N × Fin N → ℝ ↦ g (a, b) ^ 2 + g (b, a) ^ 2)
          (expMeasure (1 / 2)) (gaussianMatrixMeasure N) := by
        simpa [idx, Fin.sum_univ_two, chiSquaredMeasure_two] using hchi
      have hset : {g : Fin N × Fin N → ℝ |
          t ≤ ‖((g (a, b) : ℂ) + Complex.I * (g (b, a) : ℂ)) / (Real.sqrt 2 : ℝ)‖} =
          (fun g : Fin N × Fin N → ℝ ↦ g (a, b) ^ 2 + g (b, a) ^ 2) ⁻¹' Ici (2 * t ^ 2) := by
        ext g
        simp only [mem_ofPred_eq, mem_preimage, mem_Ici,
          ← sq_le_sq₀ ht (norm_nonneg _), Complex.norm_sq_add_I_mul_div_sqrt_two]
        constructor <;> intro h <;> linarith
      rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Ici, hsum.map_eq,
        ← measureReal_congr (Ioi_ae_eq_Ici (μ := expMeasure (1 / 2))),
        measureReal_Ioi_expMeasure (by positivity), ite_eq_left (by positivity)]
      have hexp : Real.exp (-(1 / 2 * (2 * t ^ 2))) ≤ Real.exp (-(t ^ 2 / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
      linarith [Real.exp_pos (-(t ^ 2 / 2))]) i j

private lemma gaussianEnsemble_one_entry_moments (N : ℕ) (i j : Fin N) :
    entryMomentSpec N (fun g ↦ gaussianEnsemble 1 N g i j)
      (if i = j then 2 / (N : ℝ) else 1 / (N : ℝ)) :=
  entry_moments_of_hermitian (v := fun i j ↦ if i = j then 2 / (N : ℝ) else 1 / (N : ℝ))
    (isHermitian_gaussianEnsemble 1 N) (fun i j ↦ by simp only [eq_comm (a := i) (b := j)])
    (fun {i j} hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · simp_rw [show ∀ g, gaussianEnsemble 1 N g i i =
          (((Real.sqrt N)⁻¹ : ℂ) * (Real.sqrt 2 : ℂ)) * (g (i, i) : ℂ) from fun g ↦ by
            rw [gaussianEnsemble_apply_self_of_eq_one g rfl i]; push_cast; ring]
        have hm := stdGaussian_scaled_moments N (i, i) (((Real.sqrt N)⁻¹ : ℂ) * (Real.sqrt 2 : ℂ))
        refine ⟨hm.1, hm.2.1, hm.2.2.1, fun _ ↦ ?_⟩
        rw [hm.2.2.2, norm_mul, mul_pow, norm_inv_sqrt_sq N, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt zero_le_two, ite_true]; ring
      · simp_rw [gaussianEnsemble_apply_of_lt_of_eq_one _ rfl hlt]
        have hm := stdGaussian_scaled_moments N (i, j) ((Real.sqrt N)⁻¹ : ℂ)
        exact ⟨hm.1, hm.2.1, hm.2.2.1,
          fun _ ↦ by rw [hm.2.2.2, norm_inv_sqrt_sq N, ite_eq_right hlt.ne, one_div]⟩) i j

private lemma row_sum_gaussianEnsemble_one (N : ℕ) (hN : 0 < N) (i : Fin N) :
    ∑ j : Fin N, ∫ g, ‖gaussianEnsemble 1 N g i j‖ ^ 2 ∂gaussianMatrixMeasure N =
      1 + 1 / (N : ℝ) := by
  simp_rw [(gaussianEnsemble_one_entry_moments N i _).2.2.2 hN,
    show ∀ j : Fin N, (if i = j then 2 / (N : ℝ) else 1 / (N : ℝ)) =
      1 / (N : ℝ) + (if i = j then 1 / (N : ℝ) else 0) from fun _ ↦ by split_ifs <;> ring]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')]

/-- **GOE is an asymptotic generalized Wigner matrix** with parameters `(1, 2, 1)`. -/
theorem isAsymptoticWignerMatrix_gaussianEnsemble_one (N : ℕ) (hN : 0 < N) :
    IsAsymptoticWignerMatrix (gaussianEnsemble 1 N) (gaussianMatrixMeasure N) 1 2 1 := by
  let ψ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ → ℂ := fun p x ↦
    if p.1.1 = p.1.2 then ((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt 2 * x : ℝ) : ℂ)
    else ((Real.sqrt N)⁻¹ : ℂ) * (x : ℂ)
  have hmom := gaussianEnsemble_one_entry_moments N
  refine ⟨zero_lt_one, by norm_num, zero_le_one, isHermitian_gaussianEnsemble 1 N,
    fun i j ↦ (hmom i j).1, ?_, fun i j ↦ (hmom i j).2.1, fun i j ↦ (hmom i j).2.2.1,
    fun i ↦ by rw [row_sum_gaussianEnsemble_one N hN i, add_sub_cancel_left,
      abs_of_nonneg (by positivity)], fun i j hij ↦ by rw [(hmom i j).2.2.2 hN, ite_eq_right hij],
    fun i j ↦ by
      rw [(hmom i j).2.2.2 hN]; split_ifs
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)⟩
  refine (((iIndepFun_eval_gaussianMatrixMeasure N).precomp
    (g := Subtype.val (p := fun ij : Fin N × Fin N ↦ ij.1 ≤ ij.2)) Subtype.val_injective).comp ψ
    (fun p ↦ by dsimp only [ψ]; split_ifs <;> fun_prop)).congr fun p ↦ .of_forall fun g ↦ ?_
  rcases p with ⟨⟨i, j⟩, hij⟩; dsimp only [Function.comp_def, ψ]; split_ifs with hp
  · subst hp; exact (gaussianEnsemble_apply_self_of_eq_one g rfl i).symm
  · exact (gaussianEnsemble_apply_of_lt_of_eq_one g rfl (lt_of_le_of_ne hij hp)).symm

/-- **Strictness witness.** Unrescaled GOE (`0 < N`) has row variance sum `1 + 1 / N ≠ 1`. -/
theorem not_isGeneralizedWignerMatrix_gaussianEnsemble_one (N : ℕ) (hN : 0 < N) (c₁ c₂ : ℝ) :
    ¬ IsGeneralizedWignerMatrix (gaussianEnsemble 1 N) (gaussianMatrixMeasure N) c₁ c₂ := by
  intro h; have hrow := h.2.2.2.2.2.2.2.1 ⟨0, hN⟩
  rw [row_sum_gaussianEnsemble_one N hN ⟨0, hN⟩] at hrow
  linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]

/-- Negative witness: for `2 ≤ N`, the zero matrix fails `IsAsymptoticWignerMatrix` for every
parameter triple `(c₁, c₂, c₃)`. -/
theorem not_isAsymptoticWignerMatrix_zero {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ c₃ : ℝ) :
    ¬ IsAsymptoticWignerMatrix
      (fun _ : Fin N × Fin N → ℝ ↦ (0 : Matrix (Fin N) (Fin N) ℂ))
      (gaussianMatrixMeasure N) c₁ c₂ c₃ := by
  intro h
  have hc₁ : 0 < c₁ := h.1
  have hlo := h.2.2.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  simp only [Matrix.zero_apply, norm_zero, zero_pow two_ne_zero, integral_zero] at hlo
  exact not_lt_of_ge hlo (div_pos hc₁ (Nat.cast_pos.mpr (by omega)))

/-- GOE (`β = 1`) belongs to the real symmetric symmetry class. -/
theorem isRealSymmetricEnsemble_gaussianEnsemble_one (N : ℕ) :
    IsRealSymmetricEnsemble (gaussianEnsemble 1 N) := fun g i j ↦ by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [gaussianEnsemble_apply_of_lt_of_eq_one g rfl hij]; simp
  · rw [gaussianEnsemble_apply_self_of_eq_one g rfl i]; simp
  · rw [gaussianEnsemble_apply_of_gt_of_eq_one g rfl hij]; simp

/-- Negative witness: for `2 ≤ N`, GUE (`β = 2`) does not belong to `IsRealSymmetricEnsemble`. -/
theorem not_isRealSymmetricEnsemble_gaussianEnsemble_two {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsRealSymmetricEnsemble (gaussianEnsemble 2 N) := fun hreal ↦
  not_isComplexHermitianEnsemble_of_isRealSymmetricEnsemble hN hreal
    (by
      rw [(gaussianEnsemble_two_entry_moments N ⟨0, by omega⟩ ⟨1, by omega⟩).2.2.2 (by omega)]
      exact inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
    (isComplexHermitianEnsemble_gaussianEnsemble_two N)

/-- Rescaled GOE entries `√N * H_{ij}` satisfy uniform `HasSubexpTail` with `(1, 2 exp 1)`. -/
theorem hasSubexpTail_gaussianEnsemble_one (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    HasSubexpTail (fun g ↦ ((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N g i j)
      (gaussianMatrixMeasure N) 1 (2 * Real.exp 1) :=
  hasSubexpTail_gaussianEnsemble_of_le 1 N hN (fun hsq {a b} hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp_rw [gaussianEnsemble_apply_self_of_eq_one _ rfl a, ← mul_assoc, hsq, one_mul]
      have hlaw : HasLaw (fun g : Fin N × Fin N → ℝ ↦ Real.sqrt 2 * g (a, a))
          (gaussianReal 0 2) (gaussianMatrixMeasure N) := by
        convert gaussianReal_const_mul (hasLaw_eval_gaussianMatrixMeasure N (a, a)) (Real.sqrt 2)
          using 2
        · simp
        · rw [mul_one]; exact NNReal.eq (Real.sq_sqrt zero_le_two).symm
      simpa using hasSubexpTail_ofReal_of_hasLaw_gaussianReal hlaw
    · simp_rw [gaussianEnsemble_apply_of_lt_of_eq_one _ rfl hlt, ← mul_assoc, hsq, one_mul]
      exact (hasSubexpTail_ofReal_of_hasLaw_gaussianReal
        (hasLaw_eval_gaussianMatrixMeasure N (a, b))).of_le_const (by gcongr; norm_num)) i j

/-- **Exact sub-Gaussian tail for GOE.** Every rescaled entry satisfies
`P(‖√N H_{ij}‖ ≥ t) ≤ 2 exp (-t² / 4)` for all `t ≥ 0`. -/
theorem gaussianEnsemble_one_subgaussian_tail {N : ℕ} (hN : 0 < N) (i j : Fin N) {t : ℝ}
    (ht : 0 ≤ t) :
    (gaussianMatrixMeasure N).real
        {g | t ≤ ‖((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N g i j‖} ≤
      2 * Real.exp (-(t ^ 2 / 4)) :=
  gaussianEnsemble_tail_of_le 1 N hN (fun hsq {a b} hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp_rw [gaussianEnsemble_apply_self_of_eq_one _ rfl a, ← mul_assoc, hsq, one_mul]
      have hlaw : HasLaw (fun g : Fin N × Fin N → ℝ ↦ Real.sqrt 2 * g (a, a))
          (gaussianReal 0 2) (gaussianMatrixMeasure N) := by
        convert gaussianReal_const_mul (hasLaw_eval_gaussianMatrixMeasure N (a, a)) (Real.sqrt 2)
          using 2
        · simp
        · rw [mul_one]; exact NNReal.eq (Real.sq_sqrt zero_le_two).symm
      have hbound := measureReal_norm_ofReal_ge_le_of_hasLaw_gaussianReal hlaw (by norm_num) ht
      rw [show (2 : ℝ) * ((2 : ℝ≥0) : ℝ) = 4 by norm_num] at hbound
      exact hbound
    · simp_rw [gaussianEnsemble_apply_of_lt_of_eq_one _ rfl hlt, ← mul_assoc, hsq, one_mul]
      have hbound := measureReal_norm_ofReal_ge_le_of_hasLaw_gaussianReal
        (hasLaw_eval_gaussianMatrixMeasure N (a, b)) zero_lt_one ht
      refine hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
      rw [NNReal.coe_one]; nlinarith [sq_nonneg t]) i j

/-- **Rescaled GOE is an exact generalized Wigner matrix** with bounds `c₁ = 1 / 2`, `c₂ = 2`. -/
theorem isGeneralizedWignerMatrix_rescaled_gaussianEnsemble_one (N : ℕ) (hN : 0 < N) :
    IsGeneralizedWignerMatrix
      (fun g ↦ ((Real.sqrt ((N : ℝ) / (N + 1)) : ℝ) : ℂ) • gaussianEnsemble 1 N g)
      (gaussianMatrixMeasure N) (1 / 2) 2 := by
  set s := Real.sqrt ((N : ℝ) / (N + 1))
  have hs_sq : s ^ 2 = (N : ℝ) / (N + 1) := Real.sq_sqrt (by positivity)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hN1_pos : (0 : ℝ) < N + 1 := by positivity
  have hmul (a : ℝ) : (N : ℝ) / (N + 1) * (a / N) = a / (N + 1) := by
    field_simp [hN_pos.ne', hN1_pos.ne']
  rcases isAsymptoticWignerMatrix_gaussianEnsemble_one N hN with
    ⟨_, _, _, hherm, hmeas, hindep, hmem, hmean, _, _, _⟩
  have hscale (i j : Fin N) :
      ∫ g, ‖((s : ℂ) • gaussianEnsemble 1 N g) i j‖ ^ 2 ∂gaussianMatrixMeasure N =
        s ^ 2 * ∫ g, ‖gaussianEnsemble 1 N g i j‖ ^ 2 ∂gaussianMatrixMeasure N := by
    simp_rw [show ∀ g, ‖((s : ℂ) • gaussianEnsemble 1 N g) i j‖ ^ 2 =
        s ^ 2 * ‖gaussianEnsemble 1 N g i j‖ ^ 2 from fun _ ↦ by
      simp [Matrix.smul_apply, smul_eq_mul, mul_pow], integral_const_mul]
  have hmom := gaussianEnsemble_one_entry_moments N
  refine ⟨by norm_num, by norm_num, fun g ↦ (hherm g).smul (Complex.conj_ofReal s),
    fun i j ↦ (hmeas i j).const_mul (s : ℂ), ?_, fun i j ↦ (hmem i j).const_mul (s : ℂ),
    fun i j ↦ by simp [Matrix.smul_apply, smul_eq_mul, integral_const_mul, hmean i j],
    fun i ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · simpa [Function.comp_def, Matrix.smul_apply, smul_eq_mul] using
      hindep.comp (fun _ ↦ ((s : ℂ) * ·)) (fun _ ↦ measurable_const.mul measurable_id)
  · simp_rw [hscale i _, ← Finset.mul_sum, row_sum_gaussianEnsemble_one N hN i, hs_sq]
    field_simp [hN_pos.ne', hN1_pos.ne']
  · rw [hscale i j, (hmom i j).2.2.2 hN, ite_eq_right hij, hs_sq, hmul,
      div_le_div_iff₀ hN_pos hN1_pos]; linarith [Nat.one_le_cast (α := ℝ).mpr hN]
  · rw [hscale i j, (hmom i j).2.2.2 hN, hs_sq]; split_ifs
    · rw [hmul]; exact div_le_div_of_nonneg_left (by norm_num) hN_pos (by linarith)
    · rw [hmul, div_le_div_iff₀ hN1_pos hN_pos]; linarith
end GaussianEnsembles
end ProbabilityTheory
