module

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import PaperLib.Probability.GaussianDiscrepancy.IsoperimetricProfile
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Quantile

import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Bivariate Gaussian Copula, Copula Density, and Measure Representation

This module develops the bivariate Gaussian copula `ProbabilityTheory.bivariateGaussianCopula` and
its Lebesgue copula density `ProbabilityTheory.gaussianCopulaDensity` on `[0, 1]²` for correlation
parameters `ρ ∈ (-1, 1)` on top of the canonical standard bivariate normal law
`ProbabilityTheory.bivariateStdNormal` and density `ProbabilityTheory.bivariateStdGaussianPDF` from
`PaperLib.Probability.Distributions.BivariateGaussian.Basic` under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.bijOn_cdf_gaussianReal_zero_one`,
  `ProbabilityTheory.bijOn_quantile_gaussianReal_zero_one`: two-sided bijection between `ℝ` and
  `(0, 1)` induced by the standard normal CDF and quantile function.
* `ProbabilityTheory.bivariateStdNormal_zero`, `ProbabilityTheory.fst_bivariateStdNormal`,
  `ProbabilityTheory.snd_bivariateStdNormal`, `ProbabilityTheory.isCoupling_bivariateStdNormal`:
  standard normal marginals, atomlessness, coupling property, and zero-correlation product
  factorization for `ProbabilityTheory.bivariateStdNormal`.
* `ProbabilityTheory.bivariateGaussianCopula`, `ProbabilityTheory.gaussianCopulaDensity`,
  `ProbabilityTheory.bivariateGaussianCopula_zero`, `ProbabilityTheory.gaussianCopulaDensity_zero`:
  bivariate Gaussian copula via Sklar extraction on `bivariateStdNormal`, guarded copula density on
  `(0, 1)²`, symmetry, and specialization to `Copula.indep` and unit density at `ρ = 0`.
* `ProbabilityTheory.mul_gaussianCopulaDensity_cdf`,
  `ProbabilityTheory.integral_gaussianCopulaDensity_right`,
  `ProbabilityTheory.integral_gaussianCopulaDensity_left`,
  `ProbabilityTheory.measure_bivariateGaussianCopula`: Sklar density factorization, unit conditional
  marginal integrals over `[0, 1]`, and canonical copula measure representation via `withDensity`.
* `ProbabilityTheory.gaussianCopulaDensity_one_half`,
  `ProbabilityTheory.bivariateGaussianCopula_eq_iff`,
  `ProbabilityTheory.bivariateGaussianCopula_eq_indep_iff`,
  `ProbabilityTheory.bivariateGaussianCopula_ne_indep`:
  median copula density evaluation, full parameter identifiability, and distinctness from
  `Copula.indep` for nonzero correlation.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Standard Normal CDF and Quantile Bijection on `(0, 1)` -/

/-- Every real value of the standard normal CDF `cdf (gaussianReal 0 1)` lies strictly in
`(0, 1)`. -/
theorem cdf_gaussianReal_zero_one_mem_Ioo (x : ℝ) :
    cdf (gaussianReal 0 1) x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x⟩

/-- The standard normal CDF restricts to a bijection from `Set.univ` onto `Set.Ioo (0 : ℝ) 1`. -/
theorem bijOn_cdf_gaussianReal_zero_one :
    Set.BijOn (cdf (gaussianReal 0 1)) Set.univ (Set.Ioo (0 : ℝ) 1) :=
  ⟨fun x _ ↦ cdf_gaussianReal_zero_one_mem_Ioo x,
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective.injOn,
    fun u hu ↦ ⟨(gaussianReal 0 1).quantile u, trivial, cdf_quantile_gaussianReal_zero_one hu⟩⟩

/-- The standard normal quantile restricts to a bijection from `Set.Ioo (0 : ℝ) 1` onto
`Set.univ`. -/
theorem bijOn_quantile_gaussianReal_zero_one :
    Set.BijOn (gaussianReal 0 1).quantile (Set.Ioo (0 : ℝ) 1) Set.univ :=
  ⟨fun _ _ ↦ trivial,
    fun _ hu₁ _ hu₂ heq ↦ by
      rw [← cdf_quantile_gaussianReal_zero_one hu₁, ← cdf_quantile_gaussianReal_zero_one hu₂, heq],
    fun x _ ↦ ⟨cdf (gaussianReal 0 1) x, cdf_gaussianReal_zero_one_mem_Ioo x,
      quantile_cdf_gaussianReal_zero_one x⟩⟩

/-- Median evaluation of the standard normal quantile at `1 / 2`. -/
theorem quantile_gaussianReal_zero_one_one_half : (gaussianReal 0 1).quantile (1 / 2) = 0 := by
  rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
    quantile_cdf_gaussianReal_zero_one]

/-- Median evaluation of the standard normal quantile at `2⁻¹`. -/
theorem quantile_gaussianReal_zero_one_inv_two : (gaussianReal 0 1).quantile 2⁻¹ = 0 := by
  rw [← one_div, quantile_gaussianReal_zero_one_one_half]

private lemma quantile_gaussianReal_zero_one_one_sub_aux {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).quantile (1 - u) = -(gaussianReal 0 1).quantile u :=
  (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective <| by
    rw [cdf_quantile_gaussianReal_zero_one ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg, cdf_quantile_gaussianReal_zero_one hu]

private lemma continuous_cdf_gaussianReal_zero_one : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

private lemma continuousOn_quantile_gaussianReal_zero_one :
    ContinuousOn (gaussianReal 0 1).quantile (Set.Ioo (0 : ℝ) 1) :=
  (gaussianReal 0 1).continuousOn_quantile
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)

private lemma image_univ_cdf_gaussianReal_zero_one :
    cdf (gaussianReal 0 1) '' Set.univ = Set.Ioo (0 : ℝ) 1 :=
  bijOn_cdf_gaussianReal_zero_one.image_eq

/-- Measure-level change of variables along `x ↦ cdf (gaussianReal 0 1) x` for any nonnegative
extended-real weight `f : ℝ → ℝ≥0∞` (requiring no measurability assumption on `f`). -/
private lemma lintegral_gaussianPDFReal_mul_comp_cdf (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, ENNReal.ofReal (gaussianPDFReal 0 1 x) * f (cdf (gaussianReal 0 1) x) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, f u := by
  let φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  have hφ_meas : Measurable φ := continuous_cdf_gaussianReal_zero_one.measurable
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (φ := φ) (φ' := gaussianPDFReal 0 1) (f := f) MeasurableSet.univ
    (fun x _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).hasDerivWithinAt)
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective.injOn
  rw [Measure.restrict_univ, image_univ_cdf_gaussianReal_zero_one] at hcov
  have habs : (fun t : ℝ ↦ ENNReal.ofReal |gaussianPDFReal 0 1 t| * f (φ t)) =
      fun t : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 t) * f (φ t) :=
    funext fun t ↦ by rw [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
  rw [habs] at hcov
  have heval := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hcov
  simpa only [Measure.map_apply hφ_meas MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.restrict_restrict MeasurableSet.univ, univ_inter] using heval

/-! ### 2. Marginals and Product Factorization of `bivariateStdNormal` -/

/-- At zero correlation `ρ = 0`, `bivariateStdNormal 0` factors as the product of two independent
standard normal laws `(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
@[simp]
theorem bivariateStdNormal_zero :
    bivariateStdNormal 0 = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  rw [bivariateStdGaussian_eq_map_prod_gaussianReal h0]
  have hmap : (fun p : ℝ × ℝ ↦ (p.1, (0 : ℝ) * p.1 + √(1 - (0 : ℝ) ^ 2) * p.2)) = id := by
    ext p <;> simp
  rw [hmap, Measure.map_id]

/-- For `ρ ∈ [-1, 1]`, the first marginal of `bivariateStdNormal ρ` is `gaussianReal 0 1`. -/
theorem fst_bivariateStdNormal {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateStdNormal ρ).fst = gaussianReal 0 1 := by
  rw [Measure.fst, bivariateStdGaussian_eq_map_prod_gaussianReal (abs_le.mpr hρ),
    Measure.map_map measurable_fst (by fun_prop)]
  simp [Function.comp_def]

/-- For `ρ ∈ [-1, 1]`, the second marginal of `bivariateStdNormal ρ` is `gaussianReal 0 1`. -/
theorem snd_bivariateStdNormal {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateStdNormal ρ).snd = gaussianReal 0 1 := by
  rw [Measure.snd, ← bivariateStdGaussian_map_swap ρ,
    Measure.map_map measurable_snd measurable_swap]
  have hcomp : (Prod.snd ∘ Prod.swap : ℝ × ℝ → ℝ) = Prod.fst := rfl
  rw [hcomp, ← Measure.fst]
  exact fst_bivariateStdNormal hρ

/-- For `ρ ∈ (-1, 1)`, the first marginal of `bivariateStdNormal ρ` is `gaussianReal 0 1`. -/
theorem fst_bivariateStdNormal_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (bivariateStdNormal ρ).fst = gaussianReal 0 1 :=
  fst_bivariateStdNormal ⟨hρ.1.le, hρ.2.le⟩

/-- For `ρ ∈ (-1, 1)`, the second marginal of `bivariateStdNormal ρ` is `gaussianReal 0 1`. -/
theorem snd_bivariateStdNormal_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (bivariateStdNormal ρ).snd = gaussianReal 0 1 :=
  snd_bivariateStdNormal ⟨hρ.1.le, hρ.2.le⟩

/-- For `ρ ∈ [-1, 1]`, the first marginal of `bivariateStdNormal ρ` is atomless. -/
theorem nullSingletonClass_fst_bivariateStdNormal {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    NullSingletonClass (bivariateStdNormal ρ).fst := by
  rw [fst_bivariateStdNormal hρ]; exact nullSingletonClass_gaussianReal one_ne_zero

/-- For `ρ ∈ [-1, 1]`, the second marginal of `bivariateStdNormal ρ` is atomless. -/
theorem nullSingletonClass_snd_bivariateStdNormal {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    NullSingletonClass (bivariateStdNormal ρ).snd := by
  rw [snd_bivariateStdNormal hρ]; exact nullSingletonClass_gaussianReal one_ne_zero

/-- For `ρ ∈ [-1, 1]`, `bivariateStdNormal ρ` is a coupling of `gaussianReal 0 1` with itself. -/
theorem isCoupling_bivariateStdNormal {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    TauCeti.IsCoupling (bivariateStdNormal ρ) (gaussianReal 0 1) (gaussianReal 0 1) :=
  ⟨fst_bivariateStdNormal hρ, snd_bivariateStdNormal hρ⟩

/-! ### 3. Bivariate Gaussian Copula and Copula Density -/

/-- The **bivariate Gaussian copula** `bivariateGaussianCopula ρ hρ` with correlation parameter
`ρ ∈ (-1, 1)`, defined as Sklar's copula `sklarCopula (bivariateStdNormal ρ)`. -/
def bivariateGaussianCopula (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : Copula :=
  @sklarCopula (bivariateStdNormal ρ) inferInstance
    (nullSingletonClass_fst_bivariateStdNormal ⟨hρ.1.le, hρ.2.le⟩)
    (nullSingletonClass_snd_bivariateStdNormal ⟨hρ.1.le, hρ.2.le⟩)

/-- Definitional unfolding of `ProbabilityTheory.bivariateGaussianCopula`. -/
theorem bivariateGaussianCopula_def (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    bivariateGaussianCopula ρ hρ =
      @sklarCopula (bivariateStdNormal ρ) inferInstance
        (nullSingletonClass_fst_bivariateStdNormal ⟨hρ.1.le, hρ.2.le⟩)
        (nullSingletonClass_snd_bivariateStdNormal ⟨hρ.1.le, hρ.2.le⟩) := (rfl)

/-- Pointwise evaluation of `bivariateGaussianCopula ρ hρ` as a grade-sublevel probability under
`bivariateStdNormal ρ`. -/
theorem bivariateGaussianCopula_apply (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (u v : unitInterval) :
    bivariateGaussianCopula ρ hρ u v =
      (bivariateStdNormal ρ).real
        {z : ℝ × ℝ | cdf (gaussianReal 0 1) z.1 ≤ u ∧ cdf (gaussianReal 0 1) z.2 ≤ v} := by
  let _ := nullSingletonClass_fst_bivariateStdNormal ⟨hρ.1.le, hρ.2.le⟩
  let _ := nullSingletonClass_snd_bivariateStdNormal ⟨hρ.1.le, hρ.2.le⟩
  rw [bivariateGaussianCopula_def, sklarCopula_apply, fst_bivariateStdNormal_of_mem_Ioo hρ,
    snd_bivariateStdNormal_of_mem_Ioo hρ]

/-- Sklar representation of the joint CDF of `bivariateStdNormal ρ` via
`bivariateGaussianCopula ρ hρ` and standard normal marginals. -/
theorem jointCdf_bivariateStdNormal {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (x y : ℝ) :
    jointCdf (bivariateStdNormal ρ) x y =
      bivariateGaussianCopula ρ hρ (cdfUnit (gaussianReal 0 1) x) (cdfUnit (gaussianReal 0 1) y)
        := by
  let _ := nullSingletonClass_fst_bivariateStdNormal ⟨hρ.1.le, hρ.2.le⟩
  let _ := nullSingletonClass_snd_bivariateStdNormal ⟨hρ.1.le, hρ.2.le⟩
  rw [jointCdf_eq_sklarCopula (bivariateStdNormal ρ), ← bivariateGaussianCopula_def ρ hρ,
    fst_bivariateStdNormal_of_mem_Ioo hρ, snd_bivariateStdNormal_of_mem_Ioo hρ]

/-- Every bivariate Gaussian copula is exchangeable (`(bivariateGaussianCopula ρ hρ).swap =
bivariateGaussianCopula ρ hρ`). -/
@[simp]
theorem swap_bivariateGaussianCopula (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (bivariateGaussianCopula ρ hρ).swap = bivariateGaussianCopula ρ hρ := by
  ext u v
  rw [Copula.swap_apply, bivariateGaussianCopula_apply, bivariateGaussianCopula_apply]
  nth_rw 2 [← bivariateStdGaussian_map_swap ρ]
  have hmeas : MeasurableSet
      {z : ℝ × ℝ | cdf (gaussianReal 0 1) z.1 ≤ (u : ℝ) ∧
        cdf (gaussianReal 0 1) z.2 ≤ (v : ℝ)} :=
    (measurableSet_le ((monotone_cdf _).measurable.comp measurable_fst) measurable_const).inter
      (measurableSet_le ((monotone_cdf _).measurable.comp measurable_snd) measurable_const)
  rw [map_measureReal_apply measurable_swap hmeas]
  congr 1; ext ⟨a, b⟩; simp [and_comm]

/-- The **bivariate Gaussian copula density** `gaussianCopulaDensity ρ u v` on `ℝ × ℝ`, equal for
`ρ ∈ (-1, 1)` and `u, v ∈ (0, 1)` (with `x = (gaussianReal 0 1).quantile u` and
`y = (gaussianReal 0 1).quantile v`) to
`(√(1 - ρ²))⁻¹ * exp (-(ρ² (x² + y²) - 2 ρ x y) / (2 (1 - ρ²)))`, and guarded by `0` outside
`ρ ∈ (-1, 1)` or `(u, v) ∈ (0, 1)²`. -/
def gaussianCopulaDensity (ρ u v : ℝ) : ℝ :=
  @ite ℝ (ρ ∈ Set.Ioo (-1 : ℝ) 1 ∧ u ∈ Set.Ioo (0 : ℝ) 1 ∧ v ∈ Set.Ioo (0 : ℝ) 1)
    (Classical.propDecidable _)
    (let x := (gaussianReal 0 1).quantile u
     let y := (gaussianReal 0 1).quantile v
     (Real.sqrt (1 - ρ ^ 2))⁻¹ *
       Real.exp (-(ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))
    0

/-- Definitional unfolding of `ProbabilityTheory.gaussianCopulaDensity`. -/
theorem gaussianCopulaDensity_def (ρ u v : ℝ) :
    gaussianCopulaDensity ρ u v =
      @ite ℝ (ρ ∈ Set.Ioo (-1 : ℝ) 1 ∧ u ∈ Set.Ioo (0 : ℝ) 1 ∧ v ∈ Set.Ioo (0 : ℝ) 1)
        (Classical.propDecidable _)
        (let x := (gaussianReal 0 1).quantile u
         let y := (gaussianReal 0 1).quantile v
         (Real.sqrt (1 - ρ ^ 2))⁻¹ *
           Real.exp (-(ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))
        0 := (rfl)

/-- Closed-form evaluation of `gaussianCopulaDensity ρ u v` on the interior domain
`ρ ∈ (-1, 1)` and `u, v ∈ (0, 1)`. -/
theorem gaussianCopulaDensity_of_mem_Ioo {ρ u v : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianCopulaDensity ρ u v =
      (Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-(ρ ^ 2 * ((gaussianReal 0 1).quantile u ^ 2 +
            (gaussianReal 0 1).quantile v ^ 2) -
          2 * ρ * (gaussianReal 0 1).quantile u * (gaussianReal 0 1).quantile v) /
          (2 * (1 - ρ ^ 2))) := by
  rw [gaussianCopulaDensity_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hρ, hu, hv⟩ h

/-- Outside `ρ ∈ (-1, 1)`, `gaussianCopulaDensity ρ u v` vanishes. -/
theorem gaussianCopulaDensity_of_notMem_corr {ρ : ℝ} (hρ : ρ ∉ Set.Ioo (-1 : ℝ) 1) (u v : ℝ) :
    gaussianCopulaDensity ρ u v = 0 := by
  rw [gaussianCopulaDensity_def]
  split_ifs with h
  · exact absurd h.1 hρ
  · rfl

/-- Outside `u ∈ (0, 1)`, `gaussianCopulaDensity ρ u v` vanishes. -/
theorem gaussianCopulaDensity_of_notMem_left (ρ : ℝ) {u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1)
    (v : ℝ) : gaussianCopulaDensity ρ u v = 0 := by
  rw [gaussianCopulaDensity_def]
  split_ifs with h
  · exact absurd h.2.1 hu
  · rfl

/-- Outside `v ∈ (0, 1)`, `gaussianCopulaDensity ρ u v` vanishes. -/
theorem gaussianCopulaDensity_of_notMem_right (ρ u : ℝ) {v : ℝ} (hv : v ∉ Set.Ioo (0 : ℝ) 1) :
    gaussianCopulaDensity ρ u v = 0 := by
  rw [gaussianCopulaDensity_def]
  split_ifs with h
  · exact absurd h.2.2 hv
  · rfl

/-- Global nonnegativity of `gaussianCopulaDensity`. -/
theorem gaussianCopulaDensity_nonneg (ρ u v : ℝ) : 0 ≤ gaussianCopulaDensity ρ u v := by
  rw [gaussianCopulaDensity_def]
  split_ifs with h
  · positivity
  · exact le_rfl

/-- Strict positivity of `gaussianCopulaDensity ρ u v` for `ρ ∈ (-1, 1)` and `u, v ∈ (0, 1)`. -/
theorem gaussianCopulaDensity_pos {ρ u v : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    0 < gaussianCopulaDensity ρ u v := by
  rw [gaussianCopulaDensity_of_mem_Ioo hρ hu hv]
  have h12 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  positivity

/-- Exchangeability symmetry of `gaussianCopulaDensity` in `(u, v)`. -/
theorem gaussianCopulaDensity_symm (ρ u v : ℝ) :
    gaussianCopulaDensity ρ v u = gaussianCopulaDensity ρ u v := by
  by_cases hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1
  · by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
      · rw [gaussianCopulaDensity_of_mem_Ioo hρ hv hu, gaussianCopulaDensity_of_mem_Ioo hρ hu hv]
        congr 2; ring
      · rw [gaussianCopulaDensity_of_notMem_left ρ hv, gaussianCopulaDensity_of_notMem_right ρ u hv]
    · rw [gaussianCopulaDensity_of_notMem_right ρ v hu, gaussianCopulaDensity_of_notMem_left ρ hu v]
  · rw [gaussianCopulaDensity_of_notMem_corr hρ, gaussianCopulaDensity_of_notMem_corr hρ]

/-- Negating the correlation parameter reflects the second uniform coordinate:
`gaussianCopulaDensity (-ρ) u (1 - v) = gaussianCopulaDensity ρ u v`. -/
theorem gaussianCopulaDensity_neg_corr (ρ u v : ℝ) :
    gaussianCopulaDensity (-ρ) u (1 - v) = gaussianCopulaDensity ρ u v := by
  by_cases hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1
  · by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
      · have hρ' : -ρ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
        have hv' : 1 - v ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
        rw [gaussianCopulaDensity_of_mem_Ioo hρ' hu hv', gaussianCopulaDensity_of_mem_Ioo hρ hu hv,
          quantile_gaussianReal_zero_one_one_sub_aux hv, neg_sq]
        congr 2; ring
      · have hv' : 1 - v ∉ Set.Ioo (0 : ℝ) 1 := fun ⟨a, b⟩ ↦ hv ⟨by linarith, by linarith⟩
        rw [gaussianCopulaDensity_of_notMem_right _ _ hv',
          gaussianCopulaDensity_of_notMem_right _ _ hv]
    · rw [gaussianCopulaDensity_of_notMem_left _ hu, gaussianCopulaDensity_of_notMem_left _ hu]
  · have hρ' : -ρ ∉ Set.Ioo (-1 : ℝ) 1 := fun ⟨a, b⟩ ↦ hρ ⟨by linarith, by linarith⟩
    rw [gaussianCopulaDensity_of_notMem_corr hρ', gaussianCopulaDensity_of_notMem_corr hρ]

/-- Joint Borel measurability of `(u, v) ↦ gaussianCopulaDensity ρ u v` on `ℝ × ℝ`. -/
theorem measurable_gaussianCopulaDensity (ρ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ gaussianCopulaDensity ρ p.1 p.2) := by
  classical
  by_cases hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1
  · have hq₁ : Measurable (fun p : ℝ × ℝ ↦ (gaussianReal 0 1).quantile p.1) :=
      (gaussianReal 0 1).measurable_quantile.comp measurable_fst
    have hq₂ : Measurable (fun p : ℝ × ℝ ↦ (gaussianReal 0 1).quantile p.2) :=
      (gaussianReal 0 1).measurable_quantile.comp measurable_snd
    have hbody : Measurable (fun p : ℝ × ℝ ↦
        (Real.sqrt (1 - ρ ^ 2))⁻¹ *
          Real.exp (-(ρ ^ 2 * ((gaussianReal 0 1).quantile p.1 ^ 2 +
              (gaussianReal 0 1).quantile p.2 ^ 2) -
            2 * ρ * (gaussianReal 0 1).quantile p.1 * (gaussianReal 0 1).quantile p.2) /
            (2 * (1 - ρ ^ 2)))) :=
      measurable_const.mul (Real.measurable_exp.comp
        (((measurable_const.mul ((hq₁.pow_const 2).add (hq₂.pow_const 2))).sub
          ((measurable_const.mul hq₁).mul hq₂)).neg.div_const _))
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} :=
      (measurableSet_Ioo.preimage measurable_fst).inter
        (measurableSet_Ioo.preimage measurable_snd)
    have heq : (fun p : ℝ × ℝ ↦ gaussianCopulaDensity ρ p.1 p.2) =
        fun p : ℝ × ℝ ↦
          if p ∈ {q : ℝ × ℝ | q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 ∈ Set.Ioo (0 : ℝ) 1} then
            (Real.sqrt (1 - ρ ^ 2))⁻¹ *
              Real.exp (-(ρ ^ 2 * ((gaussianReal 0 1).quantile p.1 ^ 2 +
                  (gaussianReal 0 1).quantile p.2 ^ 2) -
                2 * ρ * (gaussianReal 0 1).quantile p.1 * (gaussianReal 0 1).quantile p.2) /
                (2 * (1 - ρ ^ 2)))
          else 0 := by
      ext p
      by_cases h1 : p.1 ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases h2 : p.2 ∈ Set.Ioo (0 : ℝ) 1
      · rw [gaussianCopulaDensity_of_mem_Ioo hρ h1 h2,
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, h2⟩ h)]
      · rw [gaussianCopulaDensity_of_notMem_right ρ p.1 h2,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2 h2)]
      · rw [gaussianCopulaDensity_of_notMem_left ρ h1 p.2,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1)]
      · rw [gaussianCopulaDensity_of_notMem_left ρ h1 p.2,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1)]
    rw [heq]
    exact Measurable.ite hset hbody measurable_const
  · simp [gaussianCopulaDensity_of_notMem_corr hρ]

/-! ### 4. Independence at `ρ = 0`, Sklar Density Factorization, Marginals, and Copula Measure -/

/-- At zero correlation `ρ = 0`, the bivariate Gaussian copula equals `Copula.indep`. -/
@[simp]
theorem bivariateGaussianCopula_zero : bivariateGaussianCopula 0 (by norm_num) = Copula.indep := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  ext u v
  rw [bivariateGaussianCopula_apply, bivariateStdNormal_zero,
    ← sklarCopula_prod (gaussianReal 0 1) (gaussianReal 0 1), sklarCopula_apply,
    Measure.fst_prod, Measure.snd_prod]

/-- At zero correlation `ρ = 0`, `gaussianCopulaDensity 0 u v = 1` for all `u, v ∈ (0, 1)`. -/
@[simp]
theorem gaussianCopulaDensity_zero {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) : gaussianCopulaDensity 0 u v = 1 := by
  rw [gaussianCopulaDensity_of_mem_Ioo (by norm_num) hu hv]
  simp

/-- **Sklar density factorization** (in terms of `bivariateStdGaussianPDF`): for every
`ρ ∈ (-1, 1)` and `x, y : ℝ`, the joint bivariate standard normal density factors as the product
of the standard normal marginal densities and `gaussianCopulaDensity ρ` evaluated at the standard
normal marginal grades. -/
theorem mul_gaussianCopulaDensity_cdf_eq_bivariateStdGaussianPDF
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (x y : ℝ) :
    gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y *
        gaussianCopulaDensity ρ (cdf (gaussianReal 0 1) x) (cdf (gaussianReal 0 1) y) =
      bivariateStdGaussianPDF x y ρ := by
  have h12 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rw [bivariateStdGaussianPDF_of_abs_lt_one (abs_lt.mpr hρ),
    gaussianCopulaDensity_of_mem_Ioo hρ (cdf_gaussianReal_zero_one_mem_Ioo x)
      (cdf_gaussianReal_zero_one_mem_Ioo y),
    quantile_cdf_gaussianReal_zero_one x, quantile_cdf_gaussianReal_zero_one y,
    gaussianPDFReal_def 0 1]
  dsimp only
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hsqrt : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  calc
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) *
        ((Real.sqrt (1 - ρ ^ 2))⁻¹ *
          Real.exp (-(ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))
      = ((Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * Real.sqrt (1 - ρ ^ 2))⁻¹ *
          (Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2) *
            Real.exp (-(ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2)))) := by
          simp only [mul_inv]; ring
    _ = (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
          Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) := by
          rw [hsqrt, ← Real.exp_add, ← Real.exp_add]
          congr 2; field_simp [h12.ne']; ring

/-- **Sklar density factorization** (closed-form bivariate Gaussian formula): for every
`ρ ∈ (-1, 1)` and `x, y : ℝ`,
`gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y *
  gaussianCopulaDensity ρ (cdf (gaussianReal 0 1) x) (cdf (gaussianReal 0 1) y)` equals
`(2 * π * √(1 - ρ²))⁻¹ * exp (-(x² - 2 ρ x y + y²) / (2 (1 - ρ²)))`. -/
theorem mul_gaussianCopulaDensity_cdf {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (x y : ℝ) :
    gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y *
        gaussianCopulaDensity ρ (cdf (gaussianReal 0 1) x) (cdf (gaussianReal 0 1) y) =
      (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) := by
  rw [mul_gaussianCopulaDensity_cdf_eq_bivariateStdGaussianPDF hρ x y,
    bivariateStdGaussianPDF_of_abs_lt_one (abs_lt.mpr hρ)]

/-- Conditional Gaussian factorization of `gaussianPDFReal 0 1 y * gaussianCopulaDensity ρ u
(cdf (gaussianReal 0 1) y)` into `gaussianPDFReal (ρ * x) ⟨1 - ρ², _⟩ y`. -/
private lemma mul_gaussianCopulaDensity_cdf_right_eq_condGaussianPDFReal
    {ρ u : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ) :
    gaussianPDFReal 0 1 y * gaussianCopulaDensity ρ u (cdf (gaussianReal 0 1) y) =
      gaussianPDFReal (ρ * (gaussianReal 0 1).quantile u)
        ⟨1 - ρ ^ 2, by nlinarith [hρ.1, hρ.2]⟩ y := by
  set x := (gaussianReal 0 1).quantile u
  set v₀ : ℝ≥0 := ⟨1 - ρ ^ 2, by nlinarith [hρ.1, hρ.2]⟩
  have hv₀ : (v₀ : ℝ) = 1 - ρ ^ 2 := rfl
  have h12 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hpdf₁ : gaussianPDFReal 0 1 y = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
    simpa only [NNReal.coe_one, mul_one, sub_zero] using congrFun (gaussianPDFReal_def 0 1) y
  have hpdf₂ : gaussianPDFReal (ρ * x) v₀ y =
      (Real.sqrt (2 * Real.pi * (1 - ρ ^ 2)))⁻¹ *
        Real.exp (-(y - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2))) := by
    simpa only [hv₀] using congrFun (gaussianPDFReal_def (ρ * x) v₀) y
  rw [hpdf₁, hpdf₂, gaussianCopulaDensity_of_mem_Ioo hρ hu (cdf_gaussianReal_zero_one_mem_Ioo y),
    quantile_cdf_gaussianReal_zero_one y,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (1 - ρ ^ 2), mul_inv]
  calc
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) *
        ((Real.sqrt (1 - ρ ^ 2))⁻¹ *
          Real.exp (-(ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 - ρ ^ 2))⁻¹ *
          (Real.exp (-y ^ 2 / 2) *
            Real.exp (-(ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2)))) := by ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 - ρ ^ 2))⁻¹ *
          Real.exp (-(y - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2))) := by
          rw [← Real.exp_add]; congr 2; field_simp [h12.ne']; ring

private lemma lintegral_gaussianCopulaDensity_Ioo_right {ρ u : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ v in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (gaussianCopulaDensity ρ u v) = 1 := by
  rw [← lintegral_gaussianPDFReal_mul_comp_cdf
    (fun v ↦ ENNReal.ofReal (gaussianCopulaDensity ρ u v))]
  have hv_ne : (⟨1 - ρ ^ 2, by nlinarith [hρ.1, hρ.2]⟩ : ℝ≥0) ≠ 0 := by
    intro h0
    have hval : (1 - ρ ^ 2 : ℝ) = 0 := congrArg NNReal.toReal h0
    nlinarith [hρ.1, hρ.2]
  have hpt : (fun y : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 y) *
        ENNReal.ofReal (gaussianCopulaDensity ρ u (cdf (gaussianReal 0 1) y))) =
      fun y : ℝ ↦ ENNReal.ofReal
        (gaussianPDFReal (ρ * (gaussianReal 0 1).quantile u)
          ⟨1 - ρ ^ 2, by nlinarith [hρ.1, hρ.2]⟩ y) := by
    ext y
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y),
      mul_gaussianCopulaDensity_cdf_right_eq_condGaussianPDFReal hρ hu y]
  rw [hpt, lintegral_gaussianPDFReal_eq_one _ hv_ne]

/-- Interval integrability of `v ↦ gaussianCopulaDensity ρ u v` over `[0, 1]` for all `ρ, u : ℝ`. -/
theorem intervalIntegrable_gaussianCopulaDensity_right (ρ u : ℝ) :
    IntervalIntegrable (fun v ↦ gaussianCopulaDensity ρ u v) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  by_cases h : ρ ∈ Set.Ioo (-1 : ℝ) 1 ∧ u ∈ Set.Ioo (0 : ℝ) 1
  · have hmeas : Measurable (fun v : ℝ ↦ gaussianCopulaDensity ρ u v) :=
      (measurable_gaussianCopulaDensity ρ).comp (measurable_const.prodMk measurable_id)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have hnorm : (fun v : ℝ ↦ ‖gaussianCopulaDensity ρ u v‖ₑ) =
        fun v : ℝ ↦ ENNReal.ofReal (gaussianCopulaDensity ρ u v) :=
      funext fun v ↦ Real.eNorm_eq_ofReal (gaussianCopulaDensity_nonneg ρ u v)
    rw [HasFiniteIntegral, hnorm, lintegral_gaussianCopulaDensity_Ioo_right h.1 h.2]
    exact ENNReal.one_lt_top
  · have hzero : (fun v : ℝ ↦ gaussianCopulaDensity ρ u v) = 0 := by
      ext v
      by_cases hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1
      · exact gaussianCopulaDensity_of_notMem_left ρ (fun hu ↦ h ⟨hρ, hu⟩) v
      · exact gaussianCopulaDensity_of_notMem_corr hρ u v
    rw [hzero]; exact integrableOn_zero

/-- Interval integrability of `u ↦ gaussianCopulaDensity ρ u v` over `[0, 1]` for all `ρ, v : ℝ`. -/
theorem intervalIntegrable_gaussianCopulaDensity_left (ρ v : ℝ) :
    IntervalIntegrable (fun u ↦ gaussianCopulaDensity ρ u v) volume 0 1 := by
  simpa only [gaussianCopulaDensity_symm ρ v] using
    intervalIntegrable_gaussianCopulaDensity_right ρ v

/-- **Uniform second marginal of the Gaussian copula density**: for every `ρ ∈ (-1, 1)` and
`u ∈ (0, 1)`, `∫ v in 0..1, gaussianCopulaDensity ρ u v = 1`. -/
theorem integral_gaussianCopulaDensity_right {ρ u : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ v in (0 : ℝ)..1, gaussianCopulaDensity ρ u v) = 1 := by
  have hint : Integrable (fun v ↦ gaussianCopulaDensity ρ u v)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_gaussianCopulaDensity_right ρ u)
  rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun v ↦ gaussianCopulaDensity_nonneg ρ u v)
  rw [lintegral_gaussianCopulaDensity_Ioo_right hρ hu] at hof
  have hnn : 0 ≤ ∫ v in Set.Ioo (0 : ℝ) 1, gaussianCopulaDensity ρ u v :=
    integral_nonneg fun v ↦ gaussianCopulaDensity_nonneg ρ u v
  simpa only [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] using congrArg ENNReal.toReal hof

/-- **Uniform first marginal of the Gaussian copula density**: for every `ρ ∈ (-1, 1)` and
`v ∈ (0, 1)`, `∫ u in 0..1, gaussianCopulaDensity ρ u v = 1`. -/
theorem integral_gaussianCopulaDensity_left {ρ v : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ u in (0 : ℝ)..1, gaussianCopulaDensity ρ u v) = 1 := by
  simpa only [gaussianCopulaDensity_symm ρ v] using integral_gaussianCopulaDensity_right hρ hv

/-- The canonical copula measure `(bivariateGaussianCopula ρ hρ).measure` equals the grade
pushforward of `bivariateStdNormal ρ` along
`(x, y) ↦ (cdf (gaussianReal 0 1) x, cdf (gaussianReal 0 1) y)`. -/
theorem measure_bivariateGaussianCopula_eq_map_bivariateStdNormal {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (bivariateGaussianCopula ρ hρ).measure =
      (bivariateStdNormal ρ).map
        (Prod.map (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1))) := by
  let Φ : ℝ × ℝ → ℝ × ℝ := Prod.map (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1))
  have hΦ : Measurable Φ :=
    continuous_cdf_gaussianReal_zero_one.measurable.prodMap
      continuous_cdf_gaussianReal_zero_one.measurable
  have : IsProbabilityMeasure ((bivariateStdNormal ρ).map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  symm; rw [Copula.eq_measure_iff_jointCdf]; intro u v
  rw [jointCdf_def, map_measureReal_apply hΦ (measurableSet_Iic.prod measurableSet_Iic)]
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [(bivariateGaussianCopula ρ hρ).cdf_of_nonpos_left hu0]
    have hemp : Φ ⁻¹' (Set.Iic u ×ˢ Set.Iic v) = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦
        (cdf_gaussianReal_zero_one_mem_Ioo z.1).1.not_ge (hz.1.trans hu0)
    rw [hemp, measureReal_empty]
  · rcases le_or_gt v 0 with hv0 | hv0
    · rw [(bivariateGaussianCopula ρ hρ).cdf_of_nonpos_right u hv0]
      have hemp : Φ ⁻¹' (Set.Iic u ×ˢ Set.Iic v) = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz ↦
          (cdf_gaussianReal_zero_one_mem_Ioo z.2).1.not_ge (hz.2.trans hv0)
      rw [hemp, measureReal_empty]
    · let u' : unitInterval := Set.projIcc 0 1 zero_le_one u
      let v' : unitInterval := Set.projIcc 0 1 zero_le_one v
      have hu_coe : (u' : ℝ) = min 1 u := by
        rw [Set.coe_projIcc, max_eq_right (le_min zero_le_one hu0.le)]
      have hv_coe : (v' : ℝ) = min 1 v := by
        rw [Set.coe_projIcc, max_eq_right (le_min zero_le_one hv0.le)]
      have hset : Φ ⁻¹' (Set.Iic u ×ˢ Set.Iic v) =
          {z : ℝ × ℝ | cdf (gaussianReal 0 1) z.1 ≤ u' ∧ cdf (gaussianReal 0 1) z.2 ≤ v'} := by
        ext z
        simp only [mem_preimage, mem_prod, mem_Iic, Set.mem_ofPred_eq, Φ, hu_coe, hv_coe,
          le_min_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨cdf_le_one _ z.1, h1⟩, ⟨cdf_le_one _ z.2, h2⟩⟩,
          fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩⟩
      rw [hset, ← bivariateGaussianCopula_apply ρ hρ u' v', ← Copula.cdf_def]

/-- **Lebesgue density representation of the Gaussian copula measure**: for every `ρ ∈ (-1, 1)`,
`(bivariateGaussianCopula ρ hρ).measure` equals Lebesgue measure on `ℝ × ℝ` weighted by
`gaussianCopulaDensity ρ`. -/
theorem measure_bivariateGaussianCopula {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (bivariateGaussianCopula ρ hρ).measure =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gaussianCopulaDensity ρ p.1 p.2)) := by
  let Φ : ℝ × ℝ → ℝ × ℝ := Prod.map (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1))
  have hΦ : Measurable Φ :=
    continuous_cdf_gaussianReal_zero_one.measurable.prodMap
      continuous_cdf_gaussianReal_zero_one.measurable
  let c : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (gaussianCopulaDensity ρ p.1 p.2)
  have hc_meas : Measurable c := ENNReal.measurable_ofReal.comp (measurable_gaussianCopulaDensity ρ)
  rw [measure_bivariateGaussianCopula_eq_map_bivariateStdNormal hρ]
  ext S hS
  rw [Measure.map_apply hΦ hS, bivariateStdGaussian_eq_withDensity (abs_lt.mpr hρ),
    withDensity_apply _ (hS.preimage hΦ), withDensity_apply _ hS,
    ← lintegral_indicator (hS.preimage hΦ), ← lintegral_indicator hS]
  have hfact : ∀ p : ℝ × ℝ,
      Set.indicator (Φ ⁻¹' S) (fun q : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateStdGaussianPDF q.1 q.2 ρ)) p =
      ENNReal.ofReal (gaussianPDFReal 0 1 p.1) *
        (ENNReal.ofReal (gaussianPDFReal 0 1 p.2) *
          Set.indicator S c (cdf (gaussianReal 0 1) p.1, cdf (gaussianReal 0 1) p.2)) := by
    intro ⟨x, y⟩
    by_cases hmem : (cdf (gaussianReal 0 1) x, cdf (gaussianReal 0 1) y) ∈ S
    · have hpre : (x, y) ∈ Φ ⁻¹' S := hmem
      simp only [Set.indicator_of_mem hpre, Set.indicator_of_mem hmem, c,
        ← mul_gaussianCopulaDensity_cdf_eq_bivariateStdGaussianPDF hρ x y]
      rw [ENNReal.ofReal_mul (mul_nonneg (gaussianPDFReal_nonneg 0 1 x)
          (gaussianPDFReal_nonneg 0 1 y)),
        ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x), mul_assoc]
    · have hpre : (x, y) ∉ Φ ⁻¹' S := hmem
      simp [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hmem]
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
  have hmeas_lhs : AEMeasurable (Set.indicator (Φ ⁻¹' S) fun q : ℝ × ℝ ↦
      ENNReal.ofReal (bivariateStdGaussianPDF q.1 q.2 ρ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    ((ENNReal.measurable_ofReal.comp (measurable_bivariateStdGaussianPDF ρ)).indicator
      (hS.preimage hΦ)).aemeasurable
  rw [hvol, lintegral_prod _ hmeas_lhs, lintegral_prod _ (hc_meas.indicator hS).aemeasurable]
  simp_rw [hfact]
  have hinner : ∀ x : ℝ,
      (∫⁻ y : ℝ, ENNReal.ofReal (gaussianPDFReal 0 1 x) *
          (ENNReal.ofReal (gaussianPDFReal 0 1 y) *
            Set.indicator S c (cdf (gaussianReal 0 1) x, cdf (gaussianReal 0 1) y))) =
        ENNReal.ofReal (gaussianPDFReal 0 1 x) *
          ∫⁻ v : ℝ, Set.indicator S c (cdf (gaussianReal 0 1) x, v) := by
    intro x
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_gaussianPDFReal_mul_comp_cdf
        (fun v ↦ Set.indicator S c (cdf (gaussianReal 0 1) x, v)),
      ← lintegral_indicator measurableSet_Ioo]
    congr 1; refine lintegral_congr fun v ↦ ?_
    by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
    · simp [hv]
    · by_cases hmem : (cdf (gaussianReal 0 1) x, v) ∈ S <;>
        simp [hv, hmem, c, gaussianCopulaDensity_of_notMem_right _ _ hv]
  simp_rw [hinner,
    lintegral_gaussianPDFReal_mul_comp_cdf (fun u ↦ ∫⁻ v : ℝ, Set.indicator S c (u, v)),
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · simp [hu]
  · have hz : (fun v : ℝ ↦ Set.indicator S c (u, v)) = fun _ ↦ 0 := funext fun v ↦ by
      by_cases hmem : (u, v) ∈ S <;>
        simp [hmem, c, gaussianCopulaDensity_of_notMem_left ρ hu v]
    simp [hu, hz]

/-! ### 5. Median Density Evaluation, Parameter Identifiability, and Non-Vacuity -/

/-- At the median point `(1 / 2, 1 / 2)`, `gaussianCopulaDensity ρ (1 / 2) (1 / 2) =
(√(1 - ρ²))⁻¹` for all `ρ ∈ (-1, 1)`. -/
theorem gaussianCopulaDensity_one_half {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    gaussianCopulaDensity ρ (1 / 2) (1 / 2) = (Real.sqrt (1 - ρ ^ 2))⁻¹ := by
  rw [gaussianCopulaDensity_of_mem_Ioo hρ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩,
    quantile_gaussianReal_zero_one_one_half]
  simp

private lemma continuousOn_gaussianCopulaDensity {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussianCopulaDensity ρ p.1 p.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  have hq₁ : ContinuousOn (fun p : ℝ × ℝ ↦ (gaussianReal 0 1).quantile p.1)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    continuousOn_quantile_gaussianReal_zero_one.comp continuousOn_fst fun _ hp ↦ hp.1
  have hq₂ : ContinuousOn (fun p : ℝ × ℝ ↦ (gaussianReal 0 1).quantile p.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    continuousOn_quantile_gaussianReal_zero_one.comp continuousOn_snd fun _ hp ↦ hp.2
  have hbody : ContinuousOn (fun p : ℝ × ℝ ↦
      (Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-(ρ ^ 2 * ((gaussianReal 0 1).quantile p.1 ^ 2 +
            (gaussianReal 0 1).quantile p.2 ^ 2) -
          2 * ρ * (gaussianReal 0 1).quantile p.1 * (gaussianReal 0 1).quantile p.2) /
          (2 * (1 - ρ ^ 2))))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (((continuousOn_const.mul ((hq₁.pow 2).add (hq₂.pow 2))).sub
        ((continuousOn_const.mul hq₁).mul hq₂)).neg.div_const _))
  exact hbody.congr fun p hp ↦ gaussianCopulaDensity_of_mem_Ioo hρ hp.1 hp.2

/-- If two continuous nonnegative functions on an open set in `ℝ × ℝ` define the same
`volume.withDensity` measure, then they agree everywhere on that open set. -/
private lemma eqOn_of_withDensity_eq_on_isOpen {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f g : ℝ × ℝ → ℝ} (hf_nn : ∀ p, 0 ≤ f p) (hg_nn : ∀ p, 0 ≤ g p)
    (hf_cont : ContinuousOn f U) (hg_cont : ContinuousOn g U)
    (hmeas : volume.withDensity (fun p ↦ ENNReal.ofReal (f p)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (g p))) :
    Set.EqOn f g U := by
  have hsub : ∀ {a b : ℝ × ℝ → ℝ}, (∀ p, 0 ≤ b p) → ContinuousOn a U → ContinuousOn b U →
      volume.withDensity (fun p ↦ ENNReal.ofReal (a p)) =
        volume.withDensity (fun p ↦ ENNReal.ofReal (b p)) →
      ∀ p ∈ U, a p ≤ b p := by
    intro a b hb_nn ha_c hb_c hab p₀ hp₀
    by_contra hlt; push Not at hlt
    set ε : ℝ := (a p₀ - b p₀) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hnhds : U ∈ 𝓝 p₀ := hU.mem_nhds hp₀
    have ha_ev : ∀ᶠ p in 𝓝 p₀, a p₀ - ε < a p :=
      ((ha_c p₀ hp₀).continuousAt hnhds).tendsto (Ioi_mem_nhds (sub_lt_self _ hε))
    have hb_ev : ∀ᶠ p in 𝓝 p₀, b p < b p₀ + ε :=
      ((hb_c p₀ hp₀).continuousAt hnhds).tendsto (Iio_mem_nhds (lt_add_of_pos_right _ hε))
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp (ha_ev.and hb_ev)
    let B : Set (ℝ × ℝ) := Metric.ball p₀ r
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hB_pos : 0 < volume B := Metric.measure_ball_pos volume p₀ hr_pos
    have hB_top : volume B < ⊤ := measure_ball_lt_top
    have heq_B := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ B) hab
    simp only [withDensity_apply _ hB_meas] at heq_B
    have hupper : (∫⁻ p in B, ENNReal.ofReal (b p)) ≤ ENNReal.ofReal (b p₀ + ε) * volume B := by
      calc ∫⁻ p in B, ENNReal.ofReal (b p)
          ≤ ∫⁻ _ in B, ENNReal.ofReal (b p₀ + ε) :=
            setLIntegral_mono' hB_meas fun p hp ↦ ENNReal.ofReal_le_ofReal (hr_ball p hp).2.le
        _ = ENNReal.ofReal (b p₀ + ε) * volume B := by simp
    have hlower : ENNReal.ofReal (a p₀ - ε) * volume B ≤ ∫⁻ p in B, ENNReal.ofReal (a p) := by
      calc ENNReal.ofReal (a p₀ - ε) * volume B
          = ∫⁻ _ in B, ENNReal.ofReal (a p₀ - ε) := by simp
        _ ≤ ∫⁻ p in B, ENNReal.ofReal (a p) :=
            setLIntegral_mono' hB_meas fun p hp ↦ ENNReal.ofReal_le_ofReal (hr_ball p hp).1.le
    have hstrict : ENNReal.ofReal (b p₀ + ε) * volume B <
        ENNReal.ofReal (a p₀ - ε) * volume B := by
      rw [mul_comm _ (volume B), mul_comm _ (volume B)]
      exact ENNReal.mul_lt_mul_right hB_pos.ne' hB_top.ne
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [hb_nn p₀])).mpr
          (by dsimp [ε]; linarith))
    exact (hstrict.trans_le (hlower.trans (heq_B ▸ hupper))).false
  intro p hp
  exact le_antisymm (hsub hg_nn hf_cont hg_cont hmeas p hp)
    (hsub hf_nn hg_cont hf_cont hmeas.symm p hp)

/-- **Full parameter identifiability of the bivariate Gaussian copula**: for `ρ₁, ρ₂ ∈ (-1, 1)`,
`bivariateGaussianCopula ρ₁ hρ₁ = bivariateGaussianCopula ρ₂ hρ₂` if and only if `ρ₁ = ρ₂`. -/
theorem bivariateGaussianCopula_eq_iff {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
    (hρ₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1) :
    bivariateGaussianCopula ρ₁ hρ₁ = bivariateGaussianCopula ρ₂ hρ₂ ↔ ρ₁ = ρ₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hmeas :
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gaussianCopulaDensity ρ₁ p.1 p.2)) =
        volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gaussianCopulaDensity ρ₂ p.1 p.2)) := by
    rw [← measure_bivariateGaussianCopula hρ₁, ← measure_bivariateGaussianCopula hρ₂, heq]
  have hpt := eqOn_of_withDensity_eq_on_isOpen (isOpen_Ioo.prod isOpen_Ioo)
    (fun p ↦ gaussianCopulaDensity_nonneg ρ₁ p.1 p.2)
    (fun p ↦ gaussianCopulaDensity_nonneg ρ₂ p.1 p.2)
    (continuousOn_gaussianCopulaDensity hρ₁) (continuousOn_gaussianCopulaDensity hρ₂) hmeas
  have hhalf : gaussianCopulaDensity ρ₁ (1 / 2) (1 / 2) =
      gaussianCopulaDensity ρ₂ (1 / 2) (1 / 2) :=
    @hpt (1 / 2, 1 / 2) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  rw [gaussianCopulaDensity_one_half hρ₁, gaussianCopulaDensity_one_half hρ₂, inv_inj] at hhalf
  have h12₁ : 0 < 1 - ρ₁ ^ 2 := by nlinarith [hρ₁.1, hρ₁.2]
  have h12₂ : 0 < 1 - ρ₂ ^ 2 := by nlinarith [hρ₂.1, hρ₂.2]
  have hsq_eq : 1 - ρ₁ ^ 2 = 1 - ρ₂ ^ 2 := by
    have := congrArg (· ^ 2) hhalf
    simpa only [Real.sq_sqrt h12₁.le, Real.sq_sqrt h12₂.le] using this
  have hρ_sq : ρ₁ ^ 2 = ρ₂ ^ 2 := by linarith
  let u₁ : ℝ := cdf (gaussianReal 0 1) 1
  have hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1 := cdf_gaussianReal_zero_one_mem_Ioo 1
  have hdiag : gaussianCopulaDensity ρ₁ u₁ u₁ = gaussianCopulaDensity ρ₂ u₁ u₁ :=
    @hpt (u₁, u₁) ⟨hu₁, hu₁⟩
  rw [gaussianCopulaDensity_of_mem_Ioo hρ₁ hu₁ hu₁, gaussianCopulaDensity_of_mem_Ioo hρ₂ hu₁ hu₁,
    quantile_cdf_gaussianReal_zero_one 1, hsq_eq] at hdiag
  have hexp := mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr h12₂).ne') hdiag
  have harg := Real.exp_injective hexp
  have hnum := (div_left_inj₀ (mul_ne_zero two_ne_zero h12₂.ne')).mp harg
  linarith

/-- Characterization of independence within the bivariate Gaussian copula family:
`bivariateGaussianCopula ρ hρ = Copula.indep ↔ ρ = 0`. -/
theorem bivariateGaussianCopula_eq_indep_iff {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    bivariateGaussianCopula ρ hρ = Copula.indep ↔ ρ = 0 := by
  rw [← bivariateGaussianCopula_zero]
  exact bivariateGaussianCopula_eq_iff hρ (by norm_num)

/-- Non-vacuity and distinctness from independence: for every nonzero `ρ ∈ (-1, 1)`,
`bivariateGaussianCopula ρ hρ ≠ Copula.indep`. -/
theorem bivariateGaussianCopula_ne_indep {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) :
    bivariateGaussianCopula ρ hρ ≠ Copula.indep :=
  mt (bivariateGaussianCopula_eq_indep_iff hρ).mp hρ0

end ProbabilityTheory
