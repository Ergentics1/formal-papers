/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.KmtBoundedMax

/-!
# Truncated Gaussian-Mixture Decomposition and Coupling Kernel

This module formalizes a general truncation-and-Gaussian-replacement decomposition and its
associated Markov coupling kernel for mean-zero, unit-variance real probability measures with a
finite exponential moment, proved unconditionally under standard Lean axioms.

Given a probability measure `ν` on `ℝ` with mean `0`, variance `1`, and
`∫ x, exp (t₀ * |x|) ∂ν < ∞` for some `t₀ > 0`, together with arbitrary target thresholds
`L₀ > 0`, `p₀ < 1`, and `v₀ < 1`, `PaperLib.Probability.exists_bounded_or_gaussianMixtureTruncation`
shows that either `ν` is almost surely supported on `[-L, L]` for some `L ≥ L₀`, or `ν` admits a
`PaperLib.Probability.GaussianMixtureTruncation` with `L ≥ L₀`, core mass `pS ≥ p₀`, and core
variance `vS ≥ v₀`. Replacing the bounded core `νS` by a moment-matched Gaussian `N(μS, vS)` via
`boundedTreeKernel` produces `PaperLib.Probability.truncatedGaussianMixtureKernel`, which achieves
the exact tagged product marginal `Measure.pi (fun _ : Fin n ↦ M.νPair)` while retaining uniform
endpoint and polynomial-in-`n` prefix-max exponential-moment bounds.

## Main definitions

* `PaperLib.Probability.GaussianMixtureTruncation`: structured core-tail decomposition
  `ν = ENNReal.ofReal pS • νS + ENNReal.ofReal pB • νB` with `νS` supported on `[-L, L]`, `νB`
  supported on `[-L, L]ᶜ` with an exponential moment at rate `t₀ > 0`, and core moments `μS`, `vS`.
* `PaperLib.Probability.GaussianMixtureTruncation.vSNN`,
  `PaperLib.Probability.GaussianMixtureTruncation.gS`,
  `PaperLib.Probability.GaussianMixtureTruncation.ν'`,
  `PaperLib.Probability.GaussianMixtureTruncation.νPair`,
  `PaperLib.Probability.GaussianMixtureTruncation.νSStd`: nonnegative core variance, Gaussian core
  replacement `N(μS, vS)`, Gaussian-component mixture `ν'`, tagged pair law `νPair` on
  `ℝ × Bool`, and standardized bounded core `νSStd`.
* `PaperLib.Probability.truncatedGaussianMixtureKernel`: order-preserving Markov kernel coupling the
  core coordinates `|x_i| ≤ L` via `boundedTreeKernel M.νSStd` while leaving tail coordinates
  `|x_i| > L` unchanged and tagging each coordinate with its component indicator `Bool`.

## Main results

* `PaperLib.Probability.exists_bounded_or_gaussianMixtureTruncation`: parameterized dichotomy
  between almost-sure bounded support beyond `L₀` and a `GaussianMixtureTruncation` meeting target
  thresholds `p₀ < 1` and `v₀ < 1`.
* `PaperLib.Probability.truncatedGaussianMixtureKernel_marginal`: exact product marginal
  `(Measure.pi fun _ : Fin n ↦ ν).bind (truncatedGaussianMixtureKernel M n) =
  Measure.pi fun _ : Fin n ↦ M.νPair`.
* `PaperLib.Probability.truncatedGaussianMixtureKernel_exp_moments`: uniform endpoint and
  polynomial-in-`n` prefix-max exponential-moment bounds for `truncatedGaussianMixtureKernel`.

## References

* J. Komlós, P. Major, and G. Tusnády, *An approximation of partial sums of independent RV's, and
  the sample DF. II*, Zeitschrift für Wahrscheinlichkeitstheorie und Verwandte Gebiete (1976),
  `doi:10.1007/bf00532688`.
* U. Einmahl, *Extensions of results of Komlós, Major, and Tusnády to the multivariate case*,
  Journal of Multivariate Analysis (1989), `doi:10.1016/0047-259x(89)90097-3`.
* A. Yu. Zaitsev, *Multidimensional version of the results of Komlós, Major and Tusnády for
  vectors with finite exponential moments*, ESAIM: Probability and Statistics (1998),
  `doi:10.1051/ps:1998103`.
* M. Csörgő and P. Révész, *Strong Approximations in Probability and Statistics*, Academic Press,
  1981, `doi:10.1016/c2013-0-10553-3`.
* M. Csörgő and L. Horváth, *Weighted Approximations in Probability and Statistics*, John Wiley &
  Sons, 1993.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter PaperLib.Probability.Concentration
open scoped NNReal ENNReal Topology

namespace PaperLib.Probability

/-! ### Section 1: Truncated Mixture Decomposition and Dichotomy -/

section MixtureDecomp

/-- Truncated Gaussian-mixture decomposition of a measure `ν` on `ℝ` at exponential rate `t₀ > 0`,
splitting `ν` into a bounded core `νS` on `[-L, L]` with mean `μS` and variance `vS > 0`, and
a tail `νB` on `[-L, L]ᶜ` with finite exponential moment at rate `t₀`. -/
@[ext]
structure GaussianMixtureTruncation (ν : Measure ℝ) (t₀ : ℝ) where
  /-- Truncation radius `L > 0` separating the bounded core from the tail. -/
  L : ℝ
  /-- Mean of the bounded core component `νS`. -/
  μS : ℝ
  /-- Variance of the bounded core component `νS`. -/
  vS : ℝ
  /-- Mixture weight `pS > 0` of the bounded/Gaussian component. -/
  pS : ℝ
  /-- Mixture weight `pB > 0` of the tail component. -/
  pB : ℝ
  /-- Conditional probability law on `[-L, L]`. -/
  νS : Measure ℝ
  /-- Conditional probability law on `[-L, L]ᶜ`. -/
  νB : Measure ℝ
  /-- Positivity of the exponential-moment rate `t₀`. -/
  ht₀_pos : 0 < t₀
  /-- Positivity of the truncation radius `L`. -/
  hL_pos : 0 < L
  /-- Positivity of the core mixture weight `pS`. -/
  hpS_pos : 0 < pS
  /-- Positivity of the tail mixture weight `pB`. -/
  hpB_pos : 0 < pB
  /-- Normalization of the mixture weights `pS + pB = 1`. -/
  hp_sum : pS + pB = 1
  /-- Positivity of the core variance `vS`. -/
  hvS_pos : 0 < vS
  /-- `νS` is a probability measure. -/
  hνS_prob : IsProbabilityMeasure νS
  /-- `νB` is a probability measure. -/
  hνB_prob : IsProbabilityMeasure νB
  /-- `νS` is almost surely supported on `[-L, L]`. -/
  hνS_supp : ∀ᵐ x ∂νS, |x| ≤ L
  /-- `νB` is almost surely supported on `[-L, L]ᶜ`. -/
  hνB_supp : ∀ᵐ x ∂νB, ¬ |x| ≤ L
  /-- Mixture representation `ν = pS • νS + pB • νB`. -/
  hν_eq : ν = ENNReal.ofReal pS • νS + ENNReal.ofReal pB • νB
  /-- Mean of the core component `νS` equals `μS`. -/
  hμS : ∫ x, x ∂νS = μS
  /-- Variance of the core component `νS` equals `vS`. -/
  hvS_eq : ∫ x, (x - μS) ^ 2 ∂νS = vS
  /-- Exponential integrability of `exp (t₀ * |x|)` under `νB`. -/
  hνB_exp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) νB

attribute [instance] GaussianMixtureTruncation.hνS_prob GaussianMixtureTruncation.hνB_prob

namespace GaussianMixtureTruncation

variable {ν : Measure ℝ} {t₀ : ℝ} (M : GaussianMixtureTruncation ν t₀)

/-- Core mixture weight `pS` is at most `1`. -/
lemma pS_le_one : M.pS ≤ 1 := by linarith [M.hpB_pos, M.hp_sum]

/-- Tail mixture weight `pB` is at most `1`. -/
lemma pB_le_one : M.pB ≤ 1 := by linarith [M.hpS_pos, M.hp_sum]

/-- Nonnegative core variance `vS` as `ℝ≥0`. -/
noncomputable def vSNN : ℝ≥0 := ⟨M.vS, M.hvS_pos.le⟩

@[simp]
lemma coe_vSNN : (M.vSNN : ℝ) = M.vS := by rfl

/-- Positivity of `M.vSNN` coerced to `ℝ`. -/
lemma vSNN_pos : 0 < (M.vSNN : ℝ) := M.hvS_pos

/-- Nonvanishing of `M.vSNN` in `ℝ≥0`. -/
lemma vSNN_ne_zero : M.vSNN ≠ 0 := by
  intro h
  have hpos : 0 < (M.vSNN : ℝ) := M.vSNN_pos
  rw [h, NNReal.coe_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Gaussian core replacement component `N(μS, vS)`. -/
noncomputable def gS : Measure ℝ := gaussianReal M.μS M.vSNN

/-- Definitional equation for the Gaussian core component `M.gS`. -/
lemma gS_eq : M.gS = gaussianReal M.μS M.vSNN := by rfl

instance isProbabilityMeasure_gS : IsProbabilityMeasure M.gS := by
  rw [gS_eq]; infer_instance

/-- Mixture measure `ν' = pS • N(μS, vS) + pB • νB` on `ℝ`. -/
noncomputable def ν' : Measure ℝ :=
  ENNReal.ofReal M.pS • M.gS + ENNReal.ofReal M.pB • M.νB

/-- Definitional equation for the Gaussian-component mixture `M.ν'`. -/
lemma ν'_eq : M.ν' = ENNReal.ofReal M.pS • M.gS + ENNReal.ofReal M.pB • M.νB := by rfl

instance isProbabilityMeasure_ν' : IsProbabilityMeasure M.ν' := by
  constructor
  rw [ν'_eq, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add M.hpS_pos.le M.hpB_pos.le, M.hp_sum,
    ENNReal.ofReal_one]

/-- Paired mixture measure on `ℝ × Bool` tagging Gaussian draws `true` and tail draws `false`. -/
noncomputable def νPair : Measure (ℝ × Bool) :=
  ENNReal.ofReal M.pS • (M.gS.map fun y ↦ (y, true)) +
  ENNReal.ofReal M.pB • (M.νB.map fun y ↦ (y, false))

/-- Definitional equation for the tagged pair law `M.νPair`. -/
lemma νPair_eq :
    M.νPair =
      ENNReal.ofReal M.pS • (M.gS.map fun y ↦ (y, true)) +
      ENNReal.ofReal M.pB • (M.νB.map fun y ↦ (y, false)) := by rfl

instance isProbabilityMeasure_νPair : IsProbabilityMeasure M.νPair := by
  constructor
  have h1 : Measurable (fun y : ℝ ↦ (y, true)) := measurable_id.prodMk measurable_const
  have h2 : Measurable (fun y : ℝ ↦ (y, false)) := measurable_id.prodMk measurable_const
  rw [νPair_eq, add_apply, smul_apply, smul_apply, Measure.map_apply h1 MeasurableSet.univ,
    Measure.map_apply h2 MeasurableSet.univ, preimage_univ, preimage_univ, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add M.hpS_pos.le M.hpB_pos.le, M.hp_sum, ENNReal.ofReal_one]

@[simp]
lemma νPair_map_fst : M.νPair.map Prod.fst = M.ν' := by
  ext s hs
  have h1 : Measurable (fun y : ℝ ↦ (y, true)) := measurable_id.prodMk measurable_const
  have h2 : Measurable (fun y : ℝ ↦ (y, false)) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply measurable_fst hs, νPair_eq, ν'_eq, add_apply, add_apply, smul_apply,
    smul_apply, smul_apply, smul_apply, Measure.map_apply h1 (measurable_fst hs),
    Measure.map_apply h2 (measurable_fst hs)]
  rfl

/-- Standardized bounded component `(X - μS) / √vS` for `X ~ νS`. -/
noncomputable def νSStd : Measure ℝ :=
  M.νS.map fun x ↦ (x - M.μS) / Real.sqrt M.vS

instance isProbabilityMeasure_νSStd : IsProbabilityMeasure M.νSStd := by
  rw [νSStd]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable _).aemeasurable).mpr
    inferInstance

/-- The coordinate map `x ↦ x` is integrable with respect to the bounded core `M.νS`. -/
lemma integrable_id_νS : Integrable (fun x : ℝ ↦ x) M.νS := by
  refine Integrable.of_bound (by fun_prop) M.L ?_
  filter_upwards [M.hνS_supp] with x hx
  simpa [Real.norm_eq_abs] using hx

/-- The square map `x ↦ x ^ 2` is integrable with respect to the bounded core `M.νS`. -/
lemma integrable_sq_νS : Integrable (fun x : ℝ ↦ x ^ 2) M.νS := by
  refine Integrable.of_bound (by fun_prop) (M.L ^ 2) ?_
  filter_upwards [M.hνS_supp] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), ← sq_abs x]
  nlinarith [abs_nonneg x]

/-- The second moment of the bounded core `M.νS` equals `M.vS + M.μS ^ 2`. -/
lemma integral_sq_νS : ∫ x, x ^ 2 ∂M.νS = M.vS + M.μS ^ 2 := by
  have hexp : (fun x : ℝ ↦ (x - M.μS) ^ 2) =
      fun x ↦ (x ^ 2 - (2 * M.μS) * x) + M.μS ^ 2 := by ext x; ring
  have h := M.hvS_eq
  rw [hexp,
    integral_add (f := fun x ↦ x ^ 2 - (2 * M.μS) * x) (g := fun _ ↦ M.μS ^ 2)
      (M.integrable_sq_νS.sub (M.integrable_id_νS.const_mul _)) (integrable_const _),
    integral_sub (f := fun x ↦ x ^ 2) (g := fun x ↦ (2 * M.μS) * x)
      M.integrable_sq_νS (M.integrable_id_νS.const_mul _),
    integral_const_mul, M.hμS, integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  linarith

/-- The standardized core `M.νSStd` is almost surely bounded by
`max 1 ((M.L + |M.μS|) / Real.sqrt M.vS)`. -/
lemma νSStd_supp :
    ∀ᵐ u ∂M.νSStd, |u| ≤ max 1 ((M.L + |M.μS|) / Real.sqrt M.vS) := by
  have hmeas : Measurable (fun x : ℝ ↦ (x - M.μS) / Real.sqrt M.vS) := by fun_prop
  refine (ae_map_iff hmeas.aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)).mpr ?_
  filter_upwards [M.hνS_supp] with x hx
  refine le_trans ?_ (le_max_right 1 _)
  have hsq_pos : 0 < Real.sqrt M.vS := Real.sqrt_pos.mpr M.hvS_pos
  rw [abs_div, abs_of_pos hsq_pos]
  refine div_le_div_of_nonneg_right ?_ hsq_pos.le
  calc |x - M.μS| ≤ |x| + |M.μS| := abs_sub _ _
    _ ≤ M.L + |M.μS| := add_le_add hx le_rfl

/-- The standardized core `M.νSStd` has mean `0`. -/
lemma νSStd_mean : ∫ u, u ∂M.νSStd = 0 := by
  have hmeas : Measurable (fun x : ℝ ↦ (x - M.μS) / Real.sqrt M.vS) := by fun_prop
  change ∫ u, id u ∂M.νSStd = 0
  rw [νSStd, integral_map hmeas.aemeasurable measurable_id.aestronglyMeasurable]
  simp only [id_eq, div_eq_inv_mul]
  rw [integral_const_mul, integral_sub M.integrable_id_νS (integrable_const _), M.hμS,
    integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]

/-- The standardized core `M.νSStd` has variance `1`. -/
lemma νSStd_var : ∫ u, u ^ 2 ∂M.νSStd = 1 := by
  have hmeas : Measurable (fun x : ℝ ↦ (x - M.μS) / Real.sqrt M.vS) := by fun_prop
  rw [νSStd, integral_map hmeas.aemeasurable
    (by fun_prop : Measurable (fun u : ℝ ↦ u ^ 2)).aestronglyMeasurable]
  have hpt : (fun x : ℝ ↦ ((x - M.μS) / Real.sqrt M.vS) ^ 2) =
      fun x ↦ (M.vS)⁻¹ * (x - M.μS) ^ 2 := by
    ext x
    rw [div_pow, Real.sq_sqrt M.hvS_pos.le, div_eq_inv_mul]
  rw [hpt, integral_const_mul, M.hvS_eq, inv_mul_cancel₀ M.hvS_pos.ne']

/-- For every `t : ℝ`, `x ↦ Real.exp (t * |x|)` is integrable under the Gaussian core `M.gS`. -/
lemma integrable_exp_abs_gS (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) M.gS := by
  have hp := integrable_exp_mul_gaussianReal (μ := M.μS) (v := M.vSNN) t
  have hn := integrable_exp_mul_gaussianReal (μ := M.μS) (v := M.vSNN) (-t)
  rw [gS_eq]
  refine (hp.add hn).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-t * x)]
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * x)]

/-- The Gaussian-component mixture `M.ν'` has finite exponential moment at rate `t₀`. -/
lemma ν'_exp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) M.ν' := by
  rw [ν'_eq]
  refine Integrable.add_measure ?_ ?_
  · exact (M.integrable_exp_abs_gS t₀).smul_measure ENNReal.ofReal_ne_top
  · exact M.hνB_exp.smul_measure ENNReal.ofReal_ne_top

private lemma integrable_id_of_exp {μ : Measure ℝ} {t : ℝ} (ht : 0 < t)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) μ) :
    Integrable (fun x : ℝ ↦ x) μ := by
  refine (hexp.const_mul t⁻¹).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : t * |x| ≤ Real.exp (t * |x|) := le_trans (by linarith) (Real.add_one_le_exp (t * |x|))
  calc |x| = t⁻¹ * (t * |x|) := by field_simp [ht.ne']
    _ ≤ t⁻¹ * Real.exp (t * |x|) := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma integrable_sq_of_exp {μ : Measure ℝ} {t : ℝ} (ht : 0 < t)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) μ) :
    Integrable (fun x : ℝ ↦ x ^ 2) μ := by
  refine (hexp.const_mul (2 / t ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  have h1 : (t * |x|) ^ 2 / 2 ≤ Real.exp (t * |x|) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t * |x|) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    nlinarith [mul_nonneg ht.le (abs_nonneg x)]
  have h2 : x ^ 2 = (2 / t ^ 2) * ((t * |x|) ^ 2 / 2) := by
    rw [mul_pow, sq_abs]; field_simp [ht.ne']
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- If `ν` has mean `0`, then the Gaussian-component mixture `M.ν'` also has mean `0`. -/
lemma ν'_mean (hmean : ∫ x, x ∂ν = 0) : ∫ x, x ∂M.ν' = 0 := by
  have hib := integrable_id_of_exp M.ht₀_pos M.hνB_exp
  have hig := integrable_id_of_exp M.ht₀_pos (M.integrable_exp_abs_gS t₀)
  have hν_mean : ∫ x, x ∂ν = M.pS * M.μS + M.pB * ∫ x, x ∂M.νB := by
    conv_lhs => rw [M.hν_eq]
    rw [integral_add_measure
        (M.integrable_id_νS.smul_measure ENNReal.ofReal_ne_top)
        (hib.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal M.hpS_pos.le,
      ENNReal.toReal_ofReal M.hpB_pos.le, smul_eq_mul, smul_eq_mul, M.hμS]
  have hg_mean : ∫ x, x ∂M.gS = M.μS := by simp [gS_eq]
  rw [ν'_eq, integral_add_measure
      (hig.smul_measure ENNReal.ofReal_ne_top)
      (hib.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal M.hpS_pos.le,
    ENNReal.toReal_ofReal M.hpB_pos.le, smul_eq_mul, smul_eq_mul, hg_mean]
  linarith

/-- If `ν` has second moment `1`, then the Gaussian-component mixture `M.ν'` also has second
moment `1`. -/
lemma ν'_var (hvar : ∫ x, x ^ 2 ∂ν = 1) : ∫ x, x ^ 2 ∂M.ν' = 1 := by
  have hib := integrable_sq_of_exp M.ht₀_pos M.hνB_exp
  have hig := integrable_sq_of_exp M.ht₀_pos (M.integrable_exp_abs_gS t₀)
  have hν_var : ∫ x, x ^ 2 ∂ν = M.pS * (M.vS + M.μS ^ 2) + M.pB * ∫ x, x ^ 2 ∂M.νB := by
    conv_lhs => rw [M.hν_eq]
    rw [integral_add_measure
        (M.integrable_sq_νS.smul_measure ENNReal.ofReal_ne_top)
        (hib.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal M.hpS_pos.le,
      ENNReal.toReal_ofReal M.hpB_pos.le, smul_eq_mul, smul_eq_mul, M.integral_sq_νS]
  have hg_var : ∫ x, x ^ 2 ∂M.gS = M.vS + M.μS ^ 2 := by
    rw [gS_eq]
    have hv := variance_id_gaussianReal (μ := M.μS) (v := M.vSNN)
    have hmean_g : ∫ x, x ∂(gaussianReal M.μS M.vSNN) = M.μS := by simp
    have hmem : MemLp id 2 (gaussianReal M.μS M.vSNN) := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      simpa [gS_eq] using hig
    have hform := variance_eq_sub hmem
    simp only [id_eq, Pi.pow_apply, hmean_g, coe_vSNN] at hv hform
    linarith
  rw [ν'_eq, integral_add_measure
      (hig.smul_measure ENNReal.ofReal_ne_top)
      (hib.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal M.hpS_pos.le,
    ENNReal.toReal_ofReal M.hpB_pos.le, smul_eq_mul, smul_eq_mul, hg_var]
  linarith

end GaussianMixtureTruncation

private lemma tendsto_setIntegral_Icc {ν : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f ν) :
    Tendsto (fun k : ℕ ↦ ∫ x in Icc (-(k : ℝ)) (k : ℝ), f x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have h : Tendsto (fun k : ℕ ↦ ∫ x, (Icc (-(k : ℝ)) (k : ℝ)).indicator f x ∂ν)
      atTop (𝓝 (∫ x, f x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ ‖f x‖)
      (fun k ↦ hf.aestronglyMeasurable.indicator measurableSet_Icc) hf.norm
      (fun k ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Icc (-(k : ℝ)) (k : ℝ) <;> simp [Set.indicator, hx])
      (ae_of_all _ fun x ↦ by
        obtain ⟨k₀, hk₀⟩ := exists_nat_ge |x|
        refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_
        have hk' : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hmem : x ∈ Icc (-(k : ℝ)) (k : ℝ) :=
          ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
        simp [Set.indicator, hmem])
  simpa only [integral_indicator measurableSet_Icc] using h

/-- **Parameterized truncation dichotomy**: every mean-zero, unit-variance probability measure `ν`
with an exponential moment at rate `t₀ > 0` either is almost surely supported on `[-L, L]` for
some `L ≥ L₀`, or admits a `GaussianMixtureTruncation ν t₀` satisfying `L₀ ≤ M.L`, `p₀ ≤ M.pS`,
and `v₀ ≤ M.vS` for any thresholds `L₀ > 0`, `p₀ < 1`, and `v₀ < 1`. -/
theorem exists_bounded_or_gaussianMixtureTruncation {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν)
    {L₀ p₀ v₀ : ℝ} (hL₀ : 0 < L₀) (hp₀ : p₀ < 1) (hv₀ : v₀ < 1) :
    (∃ L : ℝ, L₀ ≤ L ∧ ∀ᵐ x ∂ν, |x| ≤ L) ∨
      ∃ M : GaussianMixtureTruncation ν t₀, L₀ ≤ M.L ∧ p₀ ≤ M.pS ∧ v₀ ≤ M.vS := by
  have hid_int : Integrable (fun x : ℝ ↦ x) ν :=
    GaussianMixtureTruncation.integrable_id_of_exp ht₀ hexp
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) ν :=
    GaussianMixtureTruncation.integrable_sq_of_exp ht₀ hexp
  let A : ℕ → Set ℝ := fun k ↦ Icc (-(k : ℝ)) (k : ℝ)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun _ ↦ measurableSet_Icc
  have hA_mono : Monotone A := fun i j hij x hx ↦ by
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hA_union : (⋃ k : ℕ, A k) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, A, mem_Icc]
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    exact ⟨k, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have htend_mass : Tendsto (fun k : ℕ ↦ ν.real (A k)) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := ν) hA_mono
    rw [hA_union, measure_univ] at h1
    have h2 : Tendsto (fun k : ℕ ↦ (ν (A k)).toReal) atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h1
    simpa [measureReal_def] using h2
  have htend_mean : Tendsto (fun k : ℕ ↦ ∫ x in A k, x ∂ν) atTop (𝓝 0) := by
    simpa [A, hmean] using tendsto_setIntegral_Icc hid_int
  have htend_sq : Tendsto (fun k : ℕ ↦ ∫ x in A k, x ^ 2 ∂ν) atTop (𝓝 1) := by
    simpa [A, hvar] using tendsto_setIntegral_Icc hsq_int
  have htend_var : Tendsto (fun k : ℕ ↦
      (∫ x in A k, x ^ 2 ∂ν) / ν.real (A k) -
      ((∫ x in A k, x ∂ν) / ν.real (A k)) ^ 2) atTop (𝓝 1) := by
    have h1 := htend_sq.div htend_mass one_ne_zero
    have h2 := (htend_mean.div htend_mass one_ne_zero).pow 2
    simpa using h1.sub h2
  set pT : ℝ := max p₀ (1 / 2)
  have hpT_lt : pT < 1 := max_lt hp₀ (by norm_num)
  set vT : ℝ := max v₀ (1 / 2)
  have hvT_lt : vT < 1 := max_lt hv₀ (by norm_num)
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge L₀
  have hev1 : ∀ᶠ k : ℕ in atTop, pT ≤ ν.real (A k) :=
    (tendsto_order.mp htend_mass).1 pT hpT_lt |>.mono fun _ h ↦ h.le
  have hev2 : ∀ᶠ k : ℕ in atTop,
      vT ≤ (∫ x in A k, x ^ 2 ∂ν) / ν.real (A k) -
        ((∫ x in A k, x ∂ν) / ν.real (A k)) ^ 2 :=
    (tendsto_order.mp htend_var).1 vT hvT_lt |>.mono fun _ h ↦ h.le
  have hev3 : ∀ᶠ k : ℕ in atTop, k₀ ≤ k := eventually_ge_atTop k₀
  obtain ⟨k, hps, hvs, hk_ge⟩ := (hev1.and (hev2.and hev3)).exists
  set L : ℝ := (k : ℝ)
  have hL_ge : L₀ ≤ L := hk₀.trans (Nat.cast_le.mpr hk_ge)
  have hL_pos : 0 < L := lt_of_lt_of_le hL₀ hL_ge
  by_cases hcomp : ν (A k)ᶜ = 0
  · refine Or.inl ⟨L, hL_ge, ?_⟩
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ |x| ≤ L} = (A k)ᶜ := by
      ext x; simp [A, L, abs_le]
    rwa [hsub]
  · set pS : ℝ := ν.real (A k)
    set pB : ℝ := ν.real (A k)ᶜ
    have hpS_ge : p₀ ≤ pS := (le_max_left p₀ (1 / 2)).trans hps
    have hpS_half : 1 / 2 ≤ pS := (le_max_right p₀ (1 / 2)).trans hps
    have hpS_pos : 0 < pS := by linarith
    have hpB_pos : 0 < pB := by
      dsimp only [pB]
      rw [measureReal_def]
      exact ENNReal.toReal_pos hcomp (measure_ne_top ν _)
    have hp_sum : pS + pB = 1 := by
      have h := measureReal_add_measureReal_compl (μ := ν) (s := A k) (hA_meas k)
      simpa [pS, pB] using h
    let νS : Measure ℝ := (ν (A k))⁻¹ • ν.restrict (A k)
    let νB : Measure ℝ := (ν (A k)ᶜ)⁻¹ • ν.restrict (A k)ᶜ
    have hνA_ne0 : ν (A k) ≠ 0 := by
      intro h0
      have : pS = 0 := by simp [pS, measureReal_def, h0]
      linarith
    have hνS_prob : IsProbabilityMeasure νS := by
      constructor
      rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hνA_ne0 (measure_ne_top ν _)]
    have hνB_prob : IsProbabilityMeasure νB := by
      constructor
      rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hcomp (measure_ne_top ν _)]
    have hνS_supp : ∀ᵐ x ∂νS, |x| ≤ L := by
      rw [ae_iff]
      have hsub : {x : ℝ | ¬ |x| ≤ L} = (A k)ᶜ := by ext x; simp [A, L, abs_le]
      rw [hsub, smul_apply, Measure.restrict_apply (hA_meas k).compl, inter_comm,
        inter_compl_self, measure_empty, smul_zero]
    have hνB_supp : ∀ᵐ x ∂νB, ¬ |x| ≤ L := by
      rw [ae_iff]
      have hsub : {x : ℝ | ¬ ¬ |x| ≤ L} = A k := by ext x; simp [A, L, abs_le]
      rw [hsub, smul_apply, Measure.restrict_apply (hA_meas k), inter_compl_self,
        measure_empty, smul_zero]
    have hν_eq : ν = ENNReal.ofReal pS • νS + ENNReal.ofReal pB • νB := by
      have hof_s : ENNReal.ofReal pS = ν (A k) := ENNReal.ofReal_toReal (measure_ne_top ν _)
      have hof_b : ENNReal.ofReal pB = ν (A k)ᶜ := ENNReal.ofReal_toReal (measure_ne_top ν _)
      rw [hof_s, hof_b, smul_smul, smul_smul,
        ENNReal.mul_inv_cancel hνA_ne0 (measure_ne_top ν _),
        ENNReal.mul_inv_cancel hcomp (measure_ne_top ν _), one_smul, one_smul,
        Measure.restrict_add_restrict_compl (hA_meas k)]
    set μS : ℝ := ∫ x, x ∂νS
    set vS : ℝ := ∫ x, (x - μS) ^ 2 ∂νS
    have hμS_val : μS = (∫ x in A k, x ∂ν) / pS := by
      simp only [μS, νS, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        div_eq_inv_mul, pS, measureReal_def]
    have hsq_val : ∫ x, x ^ 2 ∂νS = (∫ x in A k, x ^ 2 ∂ν) / pS := by
      simp only [νS, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        div_eq_inv_mul, pS, measureReal_def]
    have hvS_val : vS = (∫ x in A k, x ^ 2 ∂ν) / pS - ((∫ x in A k, x ∂ν) / pS) ^ 2 := by
      have h1 : Integrable (fun x : ℝ ↦ x) νS :=
        (hid_int.restrict).smul_measure (ENNReal.inv_ne_top.mpr hνA_ne0)
      have h2 : Integrable (fun x : ℝ ↦ x ^ 2) νS :=
        (hsq_int.restrict).smul_measure (ENNReal.inv_ne_top.mpr hνA_ne0)
      have hexp2 : (fun x : ℝ ↦ (x - μS) ^ 2) = fun x ↦ (x ^ 2 - (2 * μS) * x) + μS ^ 2 := by
        ext x; ring
      simp only [vS, hexp2]
      rw [integral_add (f := fun x ↦ x ^ 2 - (2 * μS) * x) (g := fun _ ↦ μS ^ 2)
          (h2.sub (h1.const_mul _)) (integrable_const _),
        integral_sub (f := fun x ↦ x ^ 2) (g := fun x ↦ (2 * μS) * x) h2 (h1.const_mul _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      change (∫ x, x ^ 2 ∂νS) - 2 * μS * μS + μS ^ 2 = _
      rw [hsq_val, hμS_val]; ring
    have hvS_ge_T : vT ≤ vS := by rw [hvS_val]; exact hvs
    have hvS_ge : v₀ ≤ vS := (le_max_left v₀ (1 / 2)).trans hvS_ge_T
    have hvS_half : 1 / 2 ≤ vS := (le_max_right v₀ (1 / 2)).trans hvS_ge_T
    have hvS_pos : 0 < vS := by linarith
    have hνB_exp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) νB :=
      hexp.restrict.smul_measure (ENNReal.inv_ne_top.mpr hcomp)
    refine Or.inr ⟨
      { L := L, μS := μS, vS := vS, pS := pS, pB := pB, νS := νS, νB := νB,
        ht₀_pos := ht₀, hL_pos := hL_pos, hpS_pos := hpS_pos, hpB_pos := hpB_pos,
        hp_sum := hp_sum, hvS_pos := hvS_pos, hνS_prob := hνS_prob, hνB_prob := hνB_prob,
        hνS_supp := hνS_supp, hνB_supp := hνB_supp, hν_eq := hν_eq, hμS := rfl,
        hvS_eq := rfl, hνB_exp := hνB_exp },
      hL_ge, hpS_ge, hvS_ge⟩

end MixtureDecomp

/-! ### Section 2: Truncated Gaussian-Mixture Markov Kernel -/

section TruncatedKernel

variable {ν : Measure ℝ} {t₀ : ℝ} (M : GaussianMixtureTruncation ν t₀)

/-- Bounded-coordinate index set `S(x) = {i : Fin n | |x i| ≤ M.L}`. -/
private noncomputable def coreSet (n : ℕ) (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ |x i| ≤ M.L

/-- Order-preserving standardization of the `S`-coordinates of `x : Fin n → ℝ`. -/
private noncomputable def coreStdVec {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    Fin S.card → ℝ :=
  fun j ↦ (x (S.orderIsoOfFin rfl j).1 - M.μS) / Real.sqrt M.vS

/-- Recombine coupled standardized Gaussians `w : Fin S.card → ℝ` on `S` (tagged `true`) with the
untouched tail coordinates of `x` on `Sᶜ` (tagged `false`). -/
private noncomputable def coreRecombine {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ)
    (w : Fin S.card → ℝ) : Fin n → ℝ × Bool :=
  fun i ↦
    if hi : i ∈ S then
      (M.μS + Real.sqrt M.vS * w ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩), true)
    else
      (x i, false)

private lemma measurable_coreStdVec {n : ℕ} (S : Finset (Fin n)) :
    Measurable (coreStdVec M S) :=
  measurable_pi_iff.mpr fun _ ↦
    (((measurable_pi_apply _).sub measurable_const).div_const _)

private lemma measurable_coreRecombine_snd {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    Measurable (coreRecombine M S x) :=
  measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [coreRecombine, hi, dite_true]
      exact (measurable_const.add (measurable_const.mul (measurable_pi_apply _))).prodMk
        measurable_const
    · simp only [coreRecombine, hi, dite_false]
      exact measurable_const

private lemma measurable_coreRecombine_joint {n : ℕ} (S : Finset (Fin n)) :
    Measurable (fun q : (Fin n → ℝ) × (Fin S.card → ℝ) ↦ coreRecombine M S q.1 q.2) :=
  measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [coreRecombine, hi, dite_true]
      exact (measurable_const.add
        (measurable_const.mul ((measurable_pi_apply _).comp measurable_snd))).prodMk
        measurable_const
    · simp only [coreRecombine, hi, dite_false]
      exact ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_const

/-- Kernel conditioned on a fixed core-coordinate subset `S : Finset (Fin n)`. -/
private noncomputable def truncatedGaussianMixtureKernelAt {n : ℕ} (S : Finset (Fin n))
    (x : Fin n → ℝ) : Measure (Fin n → ℝ × Bool) :=
  (boundedTreeKernel M.νSStd S.card (coreStdVec M S x)).map (coreRecombine M S x)

private instance isProbabilityMeasure_truncatedGaussianMixtureKernelAt {n : ℕ}
    (S : Finset (Fin n)) (x : Fin n → ℝ) :
    IsProbabilityMeasure (truncatedGaussianMixtureKernelAt M S x) := by
  dsimp only [truncatedGaussianMixtureKernelAt]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_coreRecombine_snd M S x).aemeasurable).mpr inferInstance

private lemma measurable_truncatedGaussianMixtureKernelAt {n : ℕ} (S : Finset (Fin n)) :
    Measurable (truncatedGaussianMixtureKernelAt M S) := by
  refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
  have heq : (fun x : Fin n → ℝ ↦ truncatedGaussianMixtureKernelAt M S x t) = fun x ↦
      ∫⁻ w : Fin S.card → ℝ,
        t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (coreRecombine M S x w)
        ∂(boundedTreeKernel M.νSStd S.card (coreStdVec M S x)) := by
    ext x
    rw [truncatedGaussianMixtureKernelAt,
      Measure.map_apply (measurable_coreRecombine_snd M S x) ht,
      ← setLIntegral_one, ← lintegral_indicator (measurable_coreRecombine_snd M S x ht)]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : coreRecombine M S x w ∈ t <;> simp [hw]
  rw [heq]
  have hker : Measurable (fun x : Fin n → ℝ ↦
      boundedTreeKernel M.νSStd S.card (coreStdVec M S x)) :=
    (measurable_boundedTreeKernel M.νSStd S.card).comp (measurable_coreStdVec M S)
  have hind : Measurable (fun q : (Fin n → ℝ) × (Fin S.card → ℝ) ↦
      t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (coreRecombine M S q.1 q.2)) :=
    (measurable_const.indicator ht).comp (measurable_coreRecombine_joint M S)
  exact measurable_lintegral_measure_kernel hker hind

/-- Truncated Gaussian-mixture Markov kernel
`K_n : (Fin n → ℝ) → Measure (Fin n → ℝ × Bool)` replacing the bounded core coordinates
`S(x) = {i | |x i| ≤ M.L}` via `boundedTreeKernel M.νSStd` in increasing coordinate order,
leaving tail coordinates `S(x)ᶜ` untouched, and tagging each coordinate with `Bool`. -/
noncomputable def truncatedGaussianMixtureKernel (n : ℕ) (x : Fin n → ℝ) :
    Measure (Fin n → ℝ × Bool) :=
  truncatedGaussianMixtureKernelAt M (coreSet M n x) x

instance isProbabilityMeasure_truncatedGaussianMixtureKernel (n : ℕ) (x : Fin n → ℝ) :
    IsProbabilityMeasure (truncatedGaussianMixtureKernel M n x) := by
  dsimp only [truncatedGaussianMixtureKernel]; infer_instance

private lemma coreSet_eq_univ_pi (n : ℕ) (S : Finset (Fin n)) :
    {x : Fin n → ℝ | coreSet M n x = S} =
      Set.univ.pi (fun i : Fin n ↦ if i ∈ S then {t | |t| ≤ M.L} else {t | ¬ |t| ≤ M.L}) := by
  ext x
  simp only [Set.mem_ofPred, mem_univ_pi, Finset.ext_iff, coreSet, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, Set.mem_ofPred]; exact (h i).mpr hi
    · simp only [hi, ↓reduceIte, Set.mem_ofPred]; exact fun hle ↦ hi ((h i).mp hle)
  · have hi := h i
    by_cases hS : i ∈ S
    · simp only [hS, ↓reduceIte, Set.mem_ofPred] at hi; exact ⟨fun _ ↦ hS, fun _ ↦ hi⟩
    · simp only [hS, ↓reduceIte, Set.mem_ofPred] at hi
      exact ⟨fun hle ↦ (hi hle).elim, fun h ↦ (hS h).elim⟩

private lemma measurableSet_coreSet_eq (n : ℕ) (S : Finset (Fin n)) :
    MeasurableSet {x : Fin n → ℝ | coreSet M n x = S} := by
  rw [coreSet_eq_univ_pi]
  refine MeasurableSet.univ_pi fun i ↦ ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    exact measurableSet_le continuous_abs.measurable measurable_const
  · simp only [hi, ↓reduceIte]
    exact (measurableSet_le continuous_abs.measurable measurable_const).compl

/-- Measurability of the truncated Gaussian-mixture kernel `truncatedGaussianMixtureKernel M n`. -/
lemma measurable_truncatedGaussianMixtureKernel (n : ℕ) :
    Measurable (truncatedGaussianMixtureKernel M n) := by
  refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
  have heq : (fun x : Fin n → ℝ ↦ truncatedGaussianMixtureKernel M n x t) =
      fun x ↦ ∑ S : Finset (Fin n),
        ({y : Fin n → ℝ | coreSet M n y = S}).indicator
          (fun y ↦ truncatedGaussianMixtureKernelAt M S y t) x := by
    ext x
    rw [Finset.sum_eq_single (coreSet M n x)]
    · simp [Set.indicator, truncatedGaussianMixtureKernel]
    · intro S _ hne
      simp [Set.indicator, Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [heq]
  exact Finset.measurable_sum _ fun S _ ↦
    ((Measure.measurable_coe ht).comp (measurable_truncatedGaussianMixtureKernelAt M S)).indicator
      (measurableSet_coreSet_eq M n S)

private lemma coreRecombine_prefixSum_sub {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ)
    (w : Fin S.card → ℝ) (r : ℕ) :
    ∃ rS : ℕ, rS ≤ S.card ∧
      prefixSum n r x - prefixSum n r (fun i ↦ (coreRecombine M S x w i).1) =
        Real.sqrt M.vS *
          (prefixSum S.card rS (coreStdVec M S x) - prefixSum S.card rS w) := by
  let e : Fin S.card ≃o {i : Fin n // i ∈ S} := S.orderIsoOfFin rfl
  let A : Finset (Fin S.card) := Finset.univ.filter fun j ↦ (e j).1.1 < r
  refine ⟨A.card, by simpa using Finset.card_le_univ A, ?_⟩
  have hA_eq : A = Finset.univ.filter fun j : Fin S.card ↦ j.1 < A.card := by
    have hdown : ∀ j₁ j₂ : Fin S.card, j₂ ∈ A → j₁ ≤ j₂ → j₁ ∈ A := by
      intro j₁ j₂ hj₂ h12
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj₂ ⊢
      have hord : (e j₁).1 ≤ (e j₂).1 := e.monotone h12
      exact lt_of_le_of_lt hord hj₂
    have hcard_lt (m : ℕ) (hm : m ≤ S.card) :
        (Finset.univ.filter fun j : Fin S.card ↦ j.1 < m).card = m := by
      have hbij : (Finset.univ.filter fun j : Fin S.card ↦ j.1 < m).card =
          (Finset.range m).card :=
        Finset.card_bij (fun k _ ↦ k.1)
          (fun k hk ↦ Finset.mem_range.mpr (by simpa using hk))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun a ha ↦ ⟨⟨a, (Finset.mem_range.mp ha).trans_le hm⟩,
            by simp [Finset.mem_range.mp ha], rfl⟩)
      simpa using hbij
    have hlt_imp : ∀ j : Fin S.card, j ∈ A → j.1 < A.card := by
      intro j hj
      have hsub : (Finset.univ.filter fun k : Fin S.card ↦ k.1 < j.1 + 1) ⊆ A := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff] at hk
        exact hdown k j hj (Fin.le_def.mpr hk)
      have hcard_le := Finset.card_le_card hsub
      rw [hcard_lt (j.1 + 1) j.2] at hcard_le
      omega
    exact Finset.eq_of_subset_of_card_le (fun j hj ↦ by simp [hlt_imp j hj])
      (by rw [hcard_lt A.card (by simpa using Finset.card_le_univ A)])
  rw [prefixSum_def, prefixSum_def, prefixSum_def, prefixSum_def, ← hA_eq,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < r),
      (x i - (coreRecombine M S x w i).1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < r ∧ i ∈ S),
        (x i - (coreRecombine M S x w i).1) := by
    symm
    refine Finset.sum_subset (fun i hi ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
    · intro i hi hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hnot
      have hiS : i ∉ S := fun h ↦ hnot ⟨hi, h⟩
      simp [coreRecombine, hiS]
  rw [hzero]
  have hsq_pos : 0 < Real.sqrt M.vS := Real.sqrt_pos.mpr M.hvS_pos
  refine Finset.sum_bij (fun i hi ↦ e.symm ⟨i, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.2⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, OrderIso.apply_symm_apply]
    exact hi.1
  · intro i₁ hi₁ i₂ hi₂ h
    have h1 := congrArg (fun j ↦ (e j).1) h
    simpa [OrderIso.apply_symm_apply] using h1
  · intro j hj
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨(e j).1, by simp [hj, (e j).2], ?_⟩
    exact e.symm_apply_apply j
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hiS : i ∈ S := hi.2
    simp only [coreRecombine, hiS, dite_true, coreStdVec]
    have he_eq : (S.orderIsoOfFin rfl (e.symm ⟨i, hiS⟩)).1 = i := by
      change (e (e.symm ⟨i, hiS⟩)).1 = i
      simp
    rw [he_eq]
    field_simp [hsq_pos.ne']
    ring

private lemma coreRecombine_sum_sub {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ)
    (w : Fin S.card → ℝ) :
    (∑ i : Fin n, x i) - (∑ i : Fin n, (coreRecombine M S x w i).1) =
      Real.sqrt M.vS * ((∑ j : Fin S.card, coreStdVec M S x j) - (∑ j : Fin S.card, w j)) := by
  let e : Fin S.card ≃o {i : Fin n // i ∈ S} := S.orderIsoOfFin rfl
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hzero : ∑ i : Fin n, (x i - (coreRecombine M S x w i).1) =
      ∑ i ∈ S, (x i - (coreRecombine M S x w i).1) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
    simp [coreRecombine, hiS]
  rw [hzero]
  have hsq_pos : 0 < Real.sqrt M.vS := Real.sqrt_pos.mpr M.hvS_pos
  refine Finset.sum_bij (fun i hi ↦ e.symm ⟨i, hi⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ _ i₂ _ h
    have h1 := congrArg (fun j ↦ (e j).1) h
    simpa [OrderIso.apply_symm_apply] using h1
  · intro j _
    exact ⟨(e j).1, (e j).2, e.symm_apply_apply j⟩
  · intro i hi
    simp only [coreRecombine, hi, dite_true, coreStdVec]
    have he_eq : (S.orderIsoOfFin rfl (e.symm ⟨i, hi⟩)).1 = i := by
      change (e (e.symm ⟨i, hi⟩)).1 = i
      simp
    rw [he_eq]
    field_simp [hsq_pos.ne']
    ring

end TruncatedKernel

/-! ### Section 3: Exact Product Marginal and Exponential Moment Bounds -/

section TruncatedMain

variable {ν : Measure ℝ} {t₀ : ℝ} (M : GaussianMixtureTruncation ν t₀)

private lemma nu_restrict_bdd :
    ν.restrict {t : ℝ | |t| ≤ M.L} = ENNReal.ofReal M.pS • M.νS := by
  ext s hs
  have hB : MeasurableSet {t : ℝ | |t| ≤ M.L} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have h1 := congrArg (fun μ : Measure ℝ ↦ μ (s ∩ {t : ℝ | |t| ≤ M.L})) M.hν_eq
  rw [Measure.restrict_apply hs, h1, add_apply, smul_apply, smul_apply]
  have hnull_b : M.νB (s ∩ {t : ℝ | |t| ≤ M.L}) = 0 :=
    measure_mono_null (fun x hx ↦ not_not.mpr hx.2) (ae_iff.mp M.hνB_supp)
  have hfull_s : M.νS (s ∩ {t : ℝ | |t| ≤ M.L}) = M.νS s := by
    have hnull : M.νS (s \ {t : ℝ | |t| ≤ M.L}) = 0 :=
      measure_mono_null (fun x hx ↦ hx.2) (ae_iff.mp M.hνS_supp)
    have h2 := measure_inter_add_sdiff s hB (μ := M.νS)
    rw [hnull, add_zero] at h2
    exact h2
  rw [hnull_b, smul_zero, add_zero, hfull_s, smul_apply]

private lemma nu_restrict_unbdd :
    ν.restrict {t : ℝ | ¬ |t| ≤ M.L} = ENNReal.ofReal M.pB • M.νB := by
  ext s hs
  have hB : MeasurableSet {t : ℝ | ¬ |t| ≤ M.L} :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  have h1 := congrArg (fun μ : Measure ℝ ↦ μ (s ∩ {t : ℝ | ¬ |t| ≤ M.L})) M.hν_eq
  rw [Measure.restrict_apply hs, h1, add_apply, smul_apply, smul_apply]
  have hnull_s : M.νS (s ∩ {t : ℝ | ¬ |t| ≤ M.L}) = 0 :=
    measure_mono_null Set.inter_subset_right (ae_iff.mp M.hνS_supp)
  have hfull_b : M.νB (s ∩ {t : ℝ | ¬ |t| ≤ M.L}) = M.νB s := by
    have hnull : M.νB (s \ {t : ℝ | ¬ |t| ≤ M.L}) = 0 :=
      measure_mono_null (fun x hx ↦ hx.2) (ae_iff.mp M.hνB_supp)
    have h2 := measure_inter_add_sdiff s hB (μ := M.νB)
    rw [hnull, add_zero] at h2
    exact h2
  rw [hnull_s, smul_zero, zero_add, hfull_b, smul_apply]

private lemma nuPair_restrict_true :
    M.νPair.restrict {p : ℝ × Bool | p.2 = true} =
      ENNReal.ofReal M.pS • (M.gS.map fun y ↦ (y, true)) := by
  have hm1 : Measurable (fun y : ℝ ↦ (y, true)) := measurable_id.prodMk measurable_const
  have hm2 : Measurable (fun y : ℝ ↦ (y, false)) := measurable_id.prodMk measurable_const
  ext s hs
  have hT : MeasurableSet {p : ℝ × Bool | p.2 = true} :=
    measurableSet_eq_fun measurable_snd measurable_const
  rw [Measure.restrict_apply hs, GaussianMixtureTruncation.νPair_eq, add_apply, smul_apply,
    smul_apply, Measure.map_apply hm1 (hs.inter hT), Measure.map_apply hm2 (hs.inter hT)]
  have hpre1 : (fun y : ℝ ↦ (y, true)) ⁻¹' (s ∩ {p : ℝ × Bool | p.2 = true}) =
      (fun y : ℝ ↦ (y, true)) ⁻¹' s := by ext y; simp
  have hpre2 : (fun y : ℝ ↦ (y, false)) ⁻¹' (s ∩ {p : ℝ × Bool | p.2 = true}) = ∅ := by
    ext y; simp
  rw [hpre1, hpre2, measure_empty, smul_zero, add_zero, smul_apply, Measure.map_apply hm1 hs]

private lemma nuPair_restrict_false :
    M.νPair.restrict {p : ℝ × Bool | p.2 = false} =
      ENNReal.ofReal M.pB • (M.νB.map fun y ↦ (y, false)) := by
  have hm1 : Measurable (fun y : ℝ ↦ (y, true)) := measurable_id.prodMk measurable_const
  have hm2 : Measurable (fun y : ℝ ↦ (y, false)) := measurable_id.prodMk measurable_const
  ext s hs
  have hF : MeasurableSet {p : ℝ × Bool | p.2 = false} :=
    measurableSet_eq_fun measurable_snd measurable_const
  rw [Measure.restrict_apply hs, GaussianMixtureTruncation.νPair_eq, add_apply, smul_apply,
    smul_apply, Measure.map_apply hm1 (hs.inter hF), Measure.map_apply hm2 (hs.inter hF)]
  have hpre1 : (fun y : ℝ ↦ (y, true)) ⁻¹' (s ∩ {p : ℝ × Bool | p.2 = false}) = ∅ := by
    ext y; simp
  have hpre2 : (fun y : ℝ ↦ (y, false)) ⁻¹' (s ∩ {p : ℝ × Bool | p.2 = false}) =
      (fun y : ℝ ↦ (y, false)) ⁻¹' s := by ext y; simp
  rw [hpre1, hpre2, measure_empty, smul_zero, zero_add, smul_apply, Measure.map_apply hm2 hs]

private lemma pi_restrict_filter_eq {α : Type*} [MeasurableSpace α]
    {μ μT μF : Measure α} [IsProbabilityMeasure μ]
    {A Ac : Set α}
    (hT : μ.restrict A = ENNReal.ofReal M.pS • μT)
    (hF : μ.restrict Ac = ENNReal.ofReal M.pB • μF)
    {n : ℕ} (S : Finset (Fin n)) (μi : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μi i)]
    (hμi : ∀ i, μi i = if i ∈ S then μT else μF) (E : Set (Fin n → α))
    (hE : E = Set.univ.pi fun i : Fin n ↦ if i ∈ S then A else Ac) :
    (Measure.pi fun _ : Fin n ↦ μ).restrict E =
      (ENNReal.ofReal (M.pS ^ S.card * M.pB ^ (n - S.card))) • Measure.pi μi := by
  set c : ℝ≥0∞ := ENNReal.ofReal (M.pS ^ S.card * M.pB ^ (n - S.card))
  have hc_pos : 0 < M.pS ^ S.card * M.pB ^ (n - S.card) :=
    mul_pos (pow_pos M.hpS_pos _) (pow_pos M.hpB_pos _)
  have hc_ne0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_netop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hprod_c : (∏ i : Fin n, if i ∈ S then ENNReal.ofReal M.pS else ENNReal.ofReal M.pB) =
      c := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter fun i : Fin n ↦ i ∈ S).card = S.card := by
      congr 1; ext i; simp
    have h2 : (Finset.univ.filter fun i : Fin n ↦ i ∉ S).card = n - S.card := by
      have hcompl : (Finset.univ.filter fun i : Fin n ↦ i ∉ S) = Sᶜ := by ext i; simp
      rw [hcompl, Finset.card_compl, Fintype.card_fin]
    rw [h1, h2, ← ENNReal.ofReal_pow M.hpS_pos.le, ← ENNReal.ofReal_pow M.hpB_pos.le,
      ← ENNReal.ofReal_mul (pow_nonneg M.hpS_pos.le _)]
  have hinv : c⁻¹ • ((Measure.pi fun _ : Fin n ↦ μ).restrict E) = Measure.pi μi := by
    refine (Measure.pi_eq (μ := μi) fun s hs ↦ ?_).symm
    have hinter : Set.univ.pi s ∩ E =
        Set.univ.pi (fun i : Fin n ↦ s i ∩ (if i ∈ S then A else Ac)) := by
      rw [hE]; ext x; simp [forall_and]
    rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, Measure.pi_pi]
    have hfac (i : Fin n) :
        μ (s i ∩ (if i ∈ S then A else Ac)) =
          (if i ∈ S then ENNReal.ofReal M.pS else ENNReal.ofReal M.pB) * μi i (s i) := by
      rw [hμi i]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        rw [← Measure.restrict_apply (hs i), hT, smul_apply, smul_eq_mul]
      · simp only [hi, ↓reduceIte]
        rw [← Measure.restrict_apply (hs i), hF, smul_apply, smul_eq_mul]
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, hprod_c, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]
  rw [← hinv, smul_smul, ENNReal.mul_inv_cancel hc_ne0 hc_netop, one_smul]

private noncomputable def coreInMeasure {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : Measure ℝ :=
  if i ∈ S then M.νS else M.νB

private noncomputable def coreOutMeasure {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    Measure (ℝ × Bool) :=
  if i ∈ S then M.gS.map (fun y ↦ (y, true)) else M.νB.map (fun y ↦ (y, false))

private instance isProbabilityMeasure_coreInMeasure {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    IsProbabilityMeasure (coreInMeasure M S i) := by
  dsimp [coreInMeasure]; split_ifs <;> infer_instance

private instance isProbabilityMeasure_coreOutMeasure {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    IsProbabilityMeasure (coreOutMeasure M S i) := by
  dsimp [coreOutMeasure]
  split_ifs <;>
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_id.prodMk measurable_const).aemeasurable).mpr inferInstance

private lemma pi_restrict_coreSet_eq [IsProbabilityMeasure ν] (n : ℕ) (S : Finset (Fin n)) :
    (Measure.pi fun _ : Fin n ↦ ν).restrict {x : Fin n → ℝ | coreSet M n x = S} =
      (ENNReal.ofReal (M.pS ^ S.card * M.pB ^ (n - S.card))) •
        Measure.pi (coreInMeasure M S) :=
  pi_restrict_filter_eq M (nu_restrict_bdd M) (nu_restrict_unbdd M) S (coreInMeasure M S)
    (fun _ ↦ rfl) _ (coreSet_eq_univ_pi M n S)

private lemma pair_filter_eq_univ_pi (n : ℕ) (S : Finset (Fin n)) :
    {z : Fin n → ℝ × Bool | Finset.univ.filter (fun i ↦ (z i).2 = true) = S} =
      Set.univ.pi (fun i : Fin n ↦
        if i ∈ S then {p : ℝ × Bool | p.2 = true} else {p : ℝ × Bool | p.2 = false}) := by
  ext z
  simp only [Set.mem_ofPred, mem_univ_pi, Finset.ext_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, Set.mem_ofPred]; exact (h i).mpr hi
    · simp only [hi, ↓reduceIte, Set.mem_ofPred]
      cases hb : (z i).2
      · rfl
      · exact (hi ((h i).mp hb)).elim
  · have hi := h i
    by_cases hS : i ∈ S
    · simp only [hS, ↓reduceIte, Set.mem_ofPred] at hi; exact ⟨fun _ ↦ hS, fun _ ↦ hi⟩
    · simp only [hS, ↓reduceIte, Set.mem_ofPred] at hi
      exact ⟨fun ht ↦ by simp [hi] at ht, fun h ↦ (hS h).elim⟩

private lemma pi_pair_restrict_eq (n : ℕ) (S : Finset (Fin n)) :
    (Measure.pi fun _ : Fin n ↦ M.νPair).restrict
        {z : Fin n → ℝ × Bool | Finset.univ.filter (fun i ↦ (z i).2 = true) = S} =
      (ENNReal.ofReal (M.pS ^ S.card * M.pB ^ (n - S.card))) •
        Measure.pi (coreOutMeasure M S) :=
  pi_restrict_filter_eq M (nuPair_restrict_true M) (nuPair_restrict_false M) S
    (coreOutMeasure M S) (fun _ ↦ rfl) _ (pair_filter_eq_univ_pi n S)

private lemma boundedTreeKernel_marginal_eq_stdGaussPi_all (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ ρ).bind (boundedTreeKernel ρ m) = stdGaussPi m := by
  by_cases hm : 1 ≤ m
  · exact boundedTreeKernel_marginal_eq_stdGaussPi (ν := ρ) hm
  · have hm0 : m = 0 := by omega
    subst hm0
    have hprob : IsProbabilityMeasure
        ((Measure.pi fun _ : Fin 0 ↦ ρ).bind (boundedTreeKernel ρ 0)) := by
      constructor
      rw [Measure.bind_apply MeasurableSet.univ (measurable_boundedTreeKernel ρ 0).aemeasurable]
      simp [measure_univ]
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
        rwa [Subsingleton.elim y x]
      rw [hs_univ, measure_univ, measure_univ]

private lemma map_affine_gaussianReal_eq_gS :
    (gaussianReal 0 1).map (fun w : ℝ ↦ M.μS + Real.sqrt M.vS * w) = M.gS := by
  have h1 : (fun w : ℝ ↦ M.μS + Real.sqrt M.vS * w) =
      (fun u : ℝ ↦ M.μS + u) ∘ (fun w : ℝ ↦ Real.sqrt M.vS * w) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, GaussianMixtureTruncation.gS_eq]
  congr 1
  ext
  simp [Real.sq_sqrt M.hvS_pos.le]

private lemma map_coreStdMap_eq {n : ℕ} (S : Finset (Fin n)) :
    (Measure.pi fun _ : {i : Fin n // i ∈ S} ↦ M.νS).map
        (fun y j ↦ (y (S.orderIsoOfFin rfl j) - M.μS) / Real.sqrt M.vS) =
      Measure.pi (fun _ : Fin S.card ↦ M.νSStd) := by
  let eOrd : {i : Fin n // i ∈ S} ≃ Fin S.card := (S.orderIsoOfFin rfl).toEquiv.symm
  have hcong := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin S.card ↦ M.νS) eOrd
  have hstd_pi : MeasurePreserving
      (fun y : Fin S.card → ℝ ↦ fun j ↦ (y j - M.μS) / Real.sqrt M.vS)
      (Measure.pi fun _ : Fin S.card ↦ M.νS)
      (Measure.pi fun _ : Fin S.card ↦ M.νSStd) :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin S.card ↦ M.νS)
      (fun _ : Fin S.card ↦ M.νSStd) (f := fun _ x ↦ (x - M.μS) / Real.sqrt M.vS)
      fun _ ↦ ⟨by fun_prop, rfl⟩
  rw [← hstd_pi.map_eq, ← hcong.map_eq,
    Measure.map_map (by fun_prop) (MeasurableEquiv.piCongrLeft _ eOrd).measurable]
  congr 1
  ext y j
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eOrd]

private lemma truncatedGaussianMixtureKernelAt_bind_eq (n : ℕ) (S : Finset (Fin n)) :
    (Measure.pi (coreInMeasure M S)).bind (truncatedGaussianMixtureKernelAt M S) =
      Measure.pi (coreOutMeasure M S) := by
  let P : Fin n → Prop := fun i ↦ i ∈ S
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) P
  let eSplitOut := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ × Bool) P
  let eOrd : {i : Fin n // P i} ≃ Fin S.card := (S.orderIsoOfFin rfl).toEquiv.symm
  let recomb : (Fin S.card → ℝ) × ({i : Fin n // ¬ P i} → ℝ) → (Fin n → ℝ × Bool) :=
    fun q i ↦
      if hi : i ∈ S then
        (M.μS + Real.sqrt M.vS * q.1 ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩), true)
      else
        (q.2 ⟨i, hi⟩, false)
  have hrecomb_meas : Measurable recomb :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i ∈ S
      · simp only [recomb, hi, dite_true]
        exact (measurable_const.add
          (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst))).prodMk
          measurable_const
      · simp only [recomb, hi, dite_false]
        exact ((measurable_pi_apply _).comp measurable_snd).prodMk measurable_const
  have hrecomb_push :
      ((stdGaussPi S.card).prod (Measure.pi fun _ : {i : Fin n // ¬ P i} ↦ M.νB)).map recomb =
        Measure.pi (coreOutMeasure M S) := by
    have hmpOut : MeasurePreserving eSplitOut (Measure.pi (coreOutMeasure M S))
        ((Measure.pi fun i : {i : Fin n // P i} ↦ coreOutMeasure M S i.1).prod
          (Measure.pi fun i : {i : Fin n // ¬ P i} ↦ coreOutMeasure M S i.1)) := by
      convert MeasureTheory.measurePreserving_piEquivPiSubtypeProd (coreOutMeasure M S) P
    have hS_out : Measure.pi (fun i : {i : Fin n // P i} ↦ coreOutMeasure M S i.1) =
        Measure.pi (fun _ : {i : Fin n // P i} ↦ M.gS.map (fun y ↦ (y, true))) := by
      congr 1; ext i; simp [coreOutMeasure, P, i.2]
    have hSc_out : Measure.pi (fun i : {i : Fin n // ¬ P i} ↦ coreOutMeasure M S i.1) =
        Measure.pi (fun _ : {i : Fin n // ¬ P i} ↦ M.νB.map (fun y ↦ (y, false))) := by
      congr 1; ext i; simp [coreOutMeasure, P, i.2]
    let mapS : (Fin S.card → ℝ) → ({i : Fin n // P i} → ℝ × Bool) :=
      fun w i ↦ (M.μS + Real.sqrt M.vS * w (eOrd i), true)
    let mapSc : ({i : Fin n // ¬ P i} → ℝ) → ({i : Fin n // ¬ P i} → ℝ × Bool) :=
      fun z i ↦ (z i, false)
    have hmapS_meas : Measurable mapS :=
      measurable_pi_iff.mpr fun i ↦
        (measurable_const.add (measurable_const.mul (measurable_pi_apply _))).prodMk
          measurable_const
    have hmapSc_meas : Measurable mapSc :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).prodMk measurable_const
    have hpushS : (stdGaussPi S.card).map mapS =
        Measure.pi (fun i : {i : Fin n // P i} ↦ coreOutMeasure M S i.1) := by
      rw [hS_out]
      have h1 : (stdGaussPi S.card).map (fun w : Fin S.card → ℝ ↦
          fun j : Fin S.card ↦ (M.μS + Real.sqrt M.vS * w j, true)) =
          Measure.pi (fun _ : Fin S.card ↦ M.gS.map (fun y ↦ (y, true))) := by
        have hstep : MeasurePreserving (fun w : ℝ ↦ (M.μS + Real.sqrt M.vS * w, true))
            (gaussianReal 0 1) (M.gS.map (fun y ↦ (y, true))) := by
          refine ⟨by fun_prop, ?_⟩
          rw [← map_affine_gaussianReal_eq_gS M,
            Measure.map_map (g := fun y : ℝ ↦ (y, true))
              (f := fun w : ℝ ↦ M.μS + Real.sqrt M.vS * w)
              (measurable_id.prodMk measurable_const) (by fun_prop)]
          rfl
        exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦ hstep).map_eq
      have hcong := MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : {i : Fin n // P i} ↦ M.gS.map (fun y ↦ (y, true))) eOrd.symm
      rw [← hcong.map_eq, ← h1,
        Measure.map_map (MeasurableEquiv.piCongrLeft _ eOrd.symm).measurable (by fun_prop)]
      congr 1
      ext w i
      · simp [mapS, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eOrd]
      · simp [mapS, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eOrd]
    have hpushSc : (Measure.pi fun _ : {i : Fin n // ¬ P i} ↦ M.νB).map mapSc =
        Measure.pi (fun i : {i : Fin n // ¬ P i} ↦ coreOutMeasure M S i.1) := by
      rw [hSc_out]
      exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦
        ⟨measurable_id.prodMk measurable_const, rfl⟩).map_eq
    have hfac : recomb = eSplitOut.symm ∘ Prod.map mapS mapSc := by
      ext ⟨w, z⟩ i <;>
        by_cases hi : i ∈ S <;>
        simp [recomb, hi, eSplitOut, mapS, mapSc, eOrd, P]
    rw [hfac, ← Measure.map_map eSplitOut.symm.measurable (hmapS_meas.prodMap hmapSc_meas),
      ← Measure.map_prod_map _ _ hmapS_meas hmapSc_meas, hpushS, hpushSc, hmpOut.symm.map_eq]
  have hmpIn : MeasurePreserving eSplit (Measure.pi (coreInMeasure M S))
      ((Measure.pi fun i : {i : Fin n // P i} ↦ coreInMeasure M S i.1).prod
        (Measure.pi fun i : {i : Fin n // ¬ P i} ↦ coreInMeasure M S i.1)) := by
    convert MeasureTheory.measurePreserving_piEquivPiSubtypeProd (coreInMeasure M S) P
  have hS_in : Measure.pi (fun i : {i : Fin n // P i} ↦ coreInMeasure M S i.1) =
      Measure.pi (fun _ : {i : Fin n // P i} ↦ M.νS) := by
    congr 1; ext i; simp [coreInMeasure, P, i.2]
  have hSc_in : Measure.pi (fun i : {i : Fin n // ¬ P i} ↦ coreInMeasure M S i.1) =
      Measure.pi (fun _ : {i : Fin n // ¬ P i} ↦ M.νB) := by
    congr 1; ext i; simp [coreInMeasure, P, i.2]
  let stdMap : ({i : Fin n // P i} → ℝ) → (Fin S.card → ℝ) :=
    fun y j ↦ (y (S.orderIsoOfFin rfl j) - M.μS) / Real.sqrt M.vS
  have hstdMap_meas : Measurable stdMap :=
    measurable_pi_iff.mpr fun j ↦
      (((measurable_pi_apply _).sub measurable_const).div_const _)
  rw [← hrecomb_push]
  ext t ht
  rw [Measure.bind_apply ht (measurable_truncatedGaussianMixtureKernelAt M S).aemeasurable,
    Measure.map_apply hrecomb_meas ht, Measure.prod_apply (hrecomb_meas ht),
    ← boundedTreeKernel_marginal_eq_stdGaussPi_all M.νSStd S.card,
    Measure.lintegral_bind (measurable_boundedTreeKernel M.νSStd S.card).aemeasurable
      (measurable_measure_prodMk_left (hrecomb_meas ht)).aemeasurable,
    ← map_coreStdMap_eq M S]
  have hlm_meas : Measurable (fun a : Fin S.card → ℝ ↦
      ∫⁻ x : Fin S.card → ℝ,
        (Measure.pi fun _ : {i : Fin n // ¬ P i} ↦ M.νB) (Prod.mk x ⁻¹' (recomb ⁻¹' t))
        ∂boundedTreeKernel M.νSStd S.card a) :=
    measurable_lintegral_measure_kernel (measurable_boundedTreeKernel M.νSStd S.card)
      ((measurable_measure_prodMk_left (hrecomb_meas ht)).comp measurable_snd)
  rw [lintegral_map hlm_meas hstdMap_meas]
  have hm_q : Measurable (fun q : ({i : Fin n // P i} → ℝ) × ({i : Fin n // ¬ P i} → ℝ) ↦
      (boundedTreeKernel M.νSStd S.card (stdMap q.1)).map (fun w ↦ recomb (w, q.2)) t) := by
    have heq : (fun q : ({i : Fin n // P i} → ℝ) × ({i : Fin n // ¬ P i} → ℝ) ↦
        (boundedTreeKernel M.νSStd S.card (stdMap q.1)).map (fun w ↦ recomb (w, q.2)) t) =
        fun q ↦ truncatedGaussianMixtureKernelAt M S (eSplit.symm q) t := by
      ext ⟨y, z⟩
      refine congrArg (fun μ : Measure (Fin n → ℝ × Bool) ↦ μ t) ?_
      dsimp only [truncatedGaussianMixtureKernelAt]
      congr 1
      · ext w i <;> by_cases hi : i ∈ S <;> simp [recomb, coreRecombine, hi, eSplit, P]
      · congr 1; ext j
        simp only [coreStdVec, stdMap, eSplit, P, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
          (S.orderIsoOfFin rfl j).2, dite_true]
    rw [heq]
    exact ((Measure.measurable_coe ht).comp (measurable_truncatedGaussianMixtureKernelAt M S)).comp
      eSplit.symm.measurable
  have hker_lhs :
      ∫⁻ x : Fin n → ℝ, truncatedGaussianMixtureKernelAt M S x t ∂(Measure.pi (coreInMeasure M S)) =
        ∫⁻ q : ({i : Fin n // P i} → ℝ) × ({i : Fin n // ¬ P i} → ℝ),
          (boundedTreeKernel M.νSStd S.card (stdMap q.1)).map (fun w ↦ recomb (w, q.2)) t
          ∂((Measure.pi fun _ : {i : Fin n // P i} ↦ M.νS).prod
            (Measure.pi fun _ : {i : Fin n // ¬ P i} ↦ M.νB)) := by
    rw [← hS_in, ← hSc_in, ← hmpIn.map_eq, lintegral_map hm_q eSplit.measurable]
    refine lintegral_congr fun x ↦ ?_
    refine congrArg (fun μ : Measure (Fin n → ℝ × Bool) ↦ μ t) ?_
    dsimp only [truncatedGaussianMixtureKernelAt]
    congr 1
  rw [hker_lhs, lintegral_prod _ hm_q.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  have hinner_eq (z : {i : Fin n // ¬ P i} → ℝ) :
      (boundedTreeKernel M.νSStd S.card (stdMap y)).map (fun w ↦ recomb (w, z)) t =
        ∫⁻ w : Fin S.card → ℝ,
          (recomb ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, z)
          ∂(boundedTreeKernel M.νSStd S.card (stdMap y)) := by
    have hmw : Measurable (fun w : Fin S.card → ℝ ↦ recomb (w, z)) :=
      hrecomb_meas.comp (measurable_id.prodMk measurable_const)
    rw [Measure.map_apply hmw ht, ← setLIntegral_one, ← lintegral_indicator (hmw ht)]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : recomb (w, z) ∈ t <;> simp [hw]
  simp_rw [hinner_eq]
  have hswap : Measurable (Function.uncurry fun (z : {i : Fin n // ¬ P i} → ℝ)
      (w : Fin S.card → ℝ) ↦ (recomb ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, z)) :=
    (measurable_const.indicator (hrecomb_meas ht)).comp (measurable_snd.prodMk measurable_fst)
  rw [lintegral_lintegral_swap hswap.aemeasurable]
  refine lintegral_congr fun w ↦ ?_
  rw [← setLIntegral_one, ← lintegral_indicator (measurable_prodMk_left (hrecomb_meas ht))]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : recomb (w, z) ∈ t <;> simp [hz]

private lemma coreSet_partition (n : ℕ) :
    (⋃ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      {x : Fin n → ℝ | coreSet M n x = S}) = Set.univ := by
  ext x; simp

private lemma coreSet_pairwiseDisjoint (n : ℕ) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Finset (Fin n)))
      (fun S ↦ {x : Fin n → ℝ | coreSet M n x = S}) := by
  intro S₁ _ S₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x h1 h2; exact hne (h1.symm.trans h2)

private lemma core_prob_sum_eq_one [IsProbabilityMeasure ν] (n : ℕ) :
    ∑ S : Finset (Fin n), ENNReal.ofReal (M.pS ^ S.card * M.pB ^ (n - S.card)) = 1 := by
  have h1 : (Measure.pi fun _ : Fin n ↦ ν) Set.univ = 1 := measure_univ
  rw [← coreSet_partition M n,
    measure_biUnion_finset (coreSet_pairwiseDisjoint M n)
      (fun S _ ↦ measurableSet_coreSet_eq M n S)] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h2 := congrArg (fun μ : Measure (Fin n → ℝ) ↦ μ Set.univ) (pi_restrict_coreSet_eq M n S)
  simp only [Measure.restrict_apply_univ, smul_apply, measure_univ, smul_eq_mul, mul_one] at h2
  exact h2.symm

/-- **Exact product marginal**: binding `Measure.pi (fun _ : Fin n ↦ ν)` through
`truncatedGaussianMixtureKernel M n` yields `Measure.pi (fun _ : Fin n ↦ M.νPair)`. -/
theorem truncatedGaussianMixtureKernel_marginal [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ ν).bind (truncatedGaussianMixtureKernel M n) =
      Measure.pi fun _ : Fin n ↦ M.νPair := by
  ext t ht
  rw [Measure.bind_apply ht (measurable_truncatedGaussianMixtureKernel M n).aemeasurable]
  have hpart_z : (⋃ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      {z : Fin n → ℝ × Bool | Finset.univ.filter (fun i ↦ (z i).2 = true) = S}) = Set.univ := by
    ext z; simp
  have hdisj_z : Set.PairwiseDisjoint (Finset.univ : Finset (Finset (Fin n)))
      (fun S ↦ {z : Fin n → ℝ × Bool | Finset.univ.filter (fun i ↦ (z i).2 = true) = S}) := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z h1 h2; exact hne (h1.symm.trans h2)
  have hmeas_z (S : Finset (Fin n)) :
      MeasurableSet {z : Fin n → ℝ × Bool | Finset.univ.filter (fun i ↦ (z i).2 = true) = S} := by
    rw [pair_filter_eq_univ_pi n S]
    refine MeasurableSet.univ_pi fun i ↦ ?_
    split_ifs <;> exact measurableSet_eq_fun measurable_snd measurable_const
  have hlhs : ∫⁻ x : Fin n → ℝ, truncatedGaussianMixtureKernel M n x t
        ∂(Measure.pi fun _ : Fin n ↦ ν) =
      ∑ S : Finset (Fin n),
        ∫⁻ x in {y : Fin n → ℝ | coreSet M n y = S},
          truncatedGaussianMixtureKernelAt M S x t ∂(Measure.pi fun _ : Fin n ↦ ν) := by
    rw [← setLIntegral_univ, ← coreSet_partition M n,
      lintegral_biUnion_finset (coreSet_pairwiseDisjoint M n)
        (fun S _ ↦ measurableSet_coreSet_eq M n S)]
    refine Finset.sum_congr rfl fun S _ ↦
      setLIntegral_congr_fun (measurableSet_coreSet_eq M n S) fun x hx ↦ ?_
    simp only [Set.mem_ofPred] at hx
    rw [truncatedGaussianMixtureKernel, hx]
  have hrhs : (Measure.pi fun _ : Fin n ↦ M.νPair) t =
      ∑ S : Finset (Fin n),
        ((Measure.pi fun _ : Fin n ↦ M.νPair).restrict
          {z : Fin n → ℝ × Bool | Finset.univ.filter (fun i ↦ (z i).2 = true) = S}) t := by
    have h1 : t = ⋃ S ∈ (Finset.univ : Finset (Finset (Fin n))),
        (t ∩ {z : Fin n → ℝ × Bool | Finset.univ.filter (fun i ↦ (z i).2 = true) = S}) := by
      rw [← Set.inter_iUnion₂, hpart_z, Set.inter_univ]
    conv_lhs => rw [h1]
    rw [measure_biUnion_finset (hdisj_z.mono fun _ ↦ Set.inter_subset_right)
      (fun S _ ↦ ht.inter (hmeas_z S))]
    refine Finset.sum_congr rfl fun S _ ↦ (Measure.restrict_apply ht).symm
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [pi_restrict_coreSet_eq M n S, lintegral_smul_measure,
    ← Measure.bind_apply ht (measurable_truncatedGaussianMixtureKernelAt M S).aemeasurable,
    truncatedGaussianMixtureKernelAt_bind_eq M n S, pi_pair_restrict_eq M n S, smul_apply]

private lemma lintegral_coreStdVec_eq {n : ℕ} (S : Finset (Fin n))
    {f : (Fin S.card → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Fin n → ℝ, f (coreStdVec M S x) ∂(Measure.pi (coreInMeasure M S)) =
      ∫⁻ u : Fin S.card → ℝ, f u ∂(Measure.pi fun _ : Fin S.card ↦ M.νSStd) := by
  let P : Fin n → Prop := fun i ↦ i ∈ S
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) P
  have hmpIn : MeasurePreserving eSplit (Measure.pi (coreInMeasure M S))
      ((Measure.pi fun i : {i : Fin n // P i} ↦ coreInMeasure M S i.1).prod
        (Measure.pi fun i : {i : Fin n // ¬ P i} ↦ coreInMeasure M S i.1)) := by
    convert MeasureTheory.measurePreserving_piEquivPiSubtypeProd (coreInMeasure M S) P
  let stdMap : ({i : Fin n // P i} → ℝ) → (Fin S.card → ℝ) :=
    fun y j ↦ (y (S.orderIsoOfFin rfl j) - M.μS) / Real.sqrt M.vS
  have hstdMap_meas : Measurable stdMap :=
    measurable_pi_iff.mpr fun j ↦
      (((measurable_pi_apply _).sub measurable_const).div_const _)
  have hS_in : Measure.pi (fun i : {i : Fin n // P i} ↦ coreInMeasure M S i.1) =
      Measure.pi (fun _ : {i : Fin n // P i} ↦ M.νS) := by
    congr 1; ext i; simp [coreInMeasure, P, i.2]
  have hSc_in : Measure.pi (fun i : {i : Fin n // ¬ P i} ↦ coreInMeasure M S i.1) =
      Measure.pi (fun _ : {i : Fin n // ¬ P i} ↦ M.νB) := by
    congr 1; ext i; simp [coreInMeasure, P, i.2]
  have hm_prod : Measurable (fun q : ({i : Fin n // P i} → ℝ) × ({i : Fin n // ¬ P i} → ℝ) ↦
      f (stdMap q.1)) := hf.comp (hstdMap_meas.comp measurable_fst)
  have h1 : ∫⁻ x : Fin n → ℝ, f (coreStdVec M S x) ∂(Measure.pi (coreInMeasure M S)) =
      ∫⁻ q : ({i : Fin n // P i} → ℝ) × ({i : Fin n // ¬ P i} → ℝ), f (stdMap q.1)
        ∂((Measure.pi fun _ : {i : Fin n // P i} ↦ M.νS).prod
          (Measure.pi fun _ : {i : Fin n // ¬ P i} ↦ M.νB)) := by
    rw [← hS_in, ← hSc_in, ← hmpIn.map_eq, lintegral_map hm_prod eSplit.measurable]
    rfl
  rw [h1, lintegral_prod _ hm_prod.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [← map_coreStdMap_eq M S, lintegral_map hf hstdMap_meas]

private lemma lintegral_core_le_of_per_set [IsProbabilityMeasure ν] {n : ℕ}
    (F : (Fin n → ℝ) → ℝ≥0∞) (B : ℝ≥0∞)
    (hS : ∀ S : Finset (Fin n),
      ∫⁻ x in {y : Fin n → ℝ | coreSet M n y = S}, F x ∂(Measure.pi fun _ : Fin n ↦ ν) ≤
        ENNReal.ofReal (M.pS ^ S.card * M.pB ^ (n - S.card)) * B) :
    ∫⁻ x : Fin n → ℝ, F x ∂(Measure.pi fun _ : Fin n ↦ ν) ≤ B := by
  rw [← setLIntegral_univ, ← coreSet_partition M n,
    lintegral_biUnion_finset (coreSet_pairwiseDisjoint M n)
      (fun S _ ↦ measurableSet_coreSet_eq M n S)]
  calc ∑ S : Finset (Fin n),
        ∫⁻ x in {y : Fin n → ℝ | coreSet M n y = S}, F x ∂(Measure.pi fun _ : Fin n ↦ ν)
      ≤ ∑ S : Finset (Fin n),
          ENNReal.ofReal (M.pS ^ S.card * M.pB ^ (n - S.card)) * B :=
        Finset.sum_le_sum fun S _ ↦ hS S
    _ = (∑ S : Finset (Fin n), ENNReal.ofReal (M.pS ^ S.card * M.pB ^ (n - S.card))) * B :=
        (Finset.sum_mul _ _ _).symm
    _ = B := by rw [core_prob_sum_eq_one M n, one_mul]

/-- **Exponential moment bounds for the truncated Gaussian-mixture coupling**: there exist
constants `lam₁ > 0`, `C₁ ≥ 1`, `K₁ ≥ 1`, and `A₁ : ℕ` depending only on `M` such that for every
`n ≥ 1`, the endpoint difference has uniform exponential moment `≤ C₁` and the prefix-max
difference has polynomial-in-`n` exponential moment `≤ K₁ * n ^ A₁`. -/
theorem truncatedGaussianMixtureKernel_exp_moments [IsProbabilityMeasure ν] :
    ∃ (lam₁ C₁ K₁ : ℝ) (A₁ : ℕ), 0 < lam₁ ∧ 1 ≤ C₁ ∧ 1 ≤ K₁ ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ∫⁻ x : Fin n → ℝ,
          (∫⁻ z : Fin n → ℝ × Bool,
            ENNReal.ofReal (Real.exp (lam₁ * |(∑ i : Fin n, x i) - (∑ i : Fin n, (z i).1)|))
            ∂(truncatedGaussianMixtureKernel M n x))
          ∂(Measure.pi fun _ : Fin n ↦ ν) ≤ ENNReal.ofReal C₁) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ∫⁻ x : Fin n → ℝ,
          (∫⁻ z : Fin n → ℝ × Bool,
            ENNReal.ofReal (Real.exp (lam₁ *
              Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
                (fun r ↦ |prefixSum n r x - prefixSum n r (fun i ↦ (z i).1)|)))
            ∂(truncatedGaussianMixtureKernel M n x))
          ∂(Measure.pi fun _ : Fin n ↦ ν) ≤ ENNReal.ofReal (K₁ * (n : ℝ) ^ A₁)) := by
  obtain ⟨lam_s, C₁, K₁, A₁, hlam_s, hC₁, hK₁, hend_s, hmax_s⟩ :=
    boundedTreeKernel_exp_moments (ν := M.νSStd) (le_max_left 1 _) M.νSStd_supp
      M.νSStd_mean M.νSStd_var
  have hsq_pos : 0 < Real.sqrt M.vS := Real.sqrt_pos.mpr M.hvS_pos
  set lam₁ : ℝ := lam_s / Real.sqrt M.vS
  have hlam₁ : 0 < lam₁ := div_pos hlam_s hsq_pos
  have hlam_mul : lam₁ * Real.sqrt M.vS = lam_s := div_mul_cancel₀ lam_s hsq_pos.ne'
  refine ⟨lam₁, C₁, K₁, A₁, hlam₁, hC₁, hK₁, fun {n} _hn ↦ ?_, fun {n} hn ↦ ?_⟩
  · -- Endpoint bound
    refine lintegral_core_le_of_per_set M _ (ENNReal.ofReal C₁) fun S ↦ ?_
    have hcongr : ∫⁻ x in {y : Fin n → ℝ | coreSet M n y = S},
        (∫⁻ z : Fin n → ℝ × Bool,
          ENNReal.ofReal (Real.exp (lam₁ * |(∑ i : Fin n, x i) - (∑ i : Fin n, (z i).1)|))
          ∂(truncatedGaussianMixtureKernel M n x))
        ∂(Measure.pi fun _ : Fin n ↦ ν) =
        ∫⁻ x in {y : Fin n → ℝ | coreSet M n y = S},
        (∫⁻ w : Fin S.card → ℝ,
          ENNReal.ofReal (Real.exp (lam_s *
            |(∑ j : Fin S.card, coreStdVec M S x j) - (∑ j : Fin S.card, w j)|))
          ∂(boundedTreeKernel M.νSStd S.card (coreStdVec M S x)))
        ∂(Measure.pi fun _ : Fin n ↦ ν) := by
      refine setLIntegral_congr_fun (measurableSet_coreSet_eq M n S) fun x hx ↦ ?_
      simp only [Set.mem_ofPred] at hx
      rw [truncatedGaussianMixtureKernel, hx, truncatedGaussianMixtureKernelAt]
      have hf_z : Measurable (fun z : Fin n → ℝ × Bool ↦
          ENNReal.ofReal (Real.exp (lam₁ * |(∑ i : Fin n, x i) - (∑ i : Fin n, (z i).1)|))) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (continuous_abs.measurable.comp (measurable_const.sub
            (Finset.measurable_sum _ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i))))))
      rw [lintegral_map hf_z (measurable_coreRecombine_snd M S x)]
      refine lintegral_congr fun w ↦ ?_
      rw [coreRecombine_sum_sub M S x w, abs_mul, abs_of_pos hsq_pos, ← mul_assoc, hlam_mul]
    rw [hcongr, pi_restrict_coreSet_eq M n S, lintegral_smul_measure, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let G : (Fin S.card → ℝ) → ℝ≥0∞ := fun u ↦
      ∫⁻ w : Fin S.card → ℝ,
        ENNReal.ofReal (Real.exp (lam_s * |(∑ j : Fin S.card, u j) - (∑ j : Fin S.card, w j)|))
        ∂(boundedTreeKernel M.νSStd S.card u)
    have hG_meas : Measurable G := by
      let F : (Fin S.card → ℝ) × (Fin S.card → ℝ) → ℝ≥0∞ := fun q ↦
        ENNReal.ofReal (Real.exp (lam_s *
          |(∑ j : Fin S.card, q.1 j) - (∑ j : Fin S.card, q.2 j)|))
      have hF : Measurable F :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (continuous_abs.measurable.comp
            ((Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst).sub
             (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd)))))
      exact measurable_lintegral_measure_kernel (measurable_boundedTreeKernel M.νSStd S.card) hF
    change ∫⁻ x, G (coreStdVec M S x) ∂_ ≤ _
    rw [lintegral_coreStdVec_eq M S hG_meas]
    by_cases hS : 1 ≤ S.card
    · exact hend_s hS
    · have hS0 : S.card = 0 := by omega
      have hG1 : ∀ u : Fin S.card → ℝ, G u = 1 := fun u ↦ by
        dsimp [G]
        have hzero (w : Fin S.card → ℝ) :
            (∑ j : Fin S.card, u j) - (∑ j : Fin S.card, w j) = 0 := by
          rw [Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by omega),
            Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by omega), sub_zero]
        simp_rw [hzero, abs_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
        rw [lintegral_const, measure_univ, one_mul]
      simp_rw [hG1]
      rw [lintegral_const, measure_univ, one_mul, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hC₁
  · -- Prefix-max bound
    refine lintegral_core_le_of_per_set M _ (ENNReal.ofReal (K₁ * (n : ℝ) ^ A₁)) fun S ↦ ?_
    have hle_inner :
        ∫⁻ x in {y : Fin n → ℝ | coreSet M n y = S},
          (∫⁻ z : Fin n → ℝ × Bool,
            ENNReal.ofReal (Real.exp (lam₁ *
              Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
                (fun r ↦ |prefixSum n r x - prefixSum n r (fun i ↦ (z i).1)|)))
            ∂(truncatedGaussianMixtureKernel M n x))
          ∂(Measure.pi fun _ : Fin n ↦ ν) ≤
        ∫⁻ x in {y : Fin n → ℝ | coreSet M n y = S},
          (∫⁻ w : Fin S.card → ℝ,
            ENNReal.ofReal (Real.exp (lam_s *
              Finset.sup' (Finset.range (S.card + 1)) ⟨0, by simp⟩
                (fun rS ↦ |prefixSum S.card rS (coreStdVec M S x) - prefixSum S.card rS w|)))
            ∂(boundedTreeKernel M.νSStd S.card (coreStdVec M S x)))
          ∂(Measure.pi fun _ : Fin n ↦ ν) := by
      refine setLIntegral_mono_ae' (measurableSet_coreSet_eq M n S) (ae_of_all _ fun x hx ↦ ?_)
      simp only [Set.mem_ofPred] at hx
      rw [truncatedGaussianMixtureKernel, hx, truncatedGaussianMixtureKernelAt]
      have hf_z : Measurable (fun z : Fin n → ℝ × Bool ↦
          ENNReal.ofReal (Real.exp (lam₁ *
            Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
              (fun r ↦ |prefixSum n r x - prefixSum n r (fun i ↦ (z i).1)|)))) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (measurable_finset_sup' _ _ fun r _ ↦
            continuous_abs.measurable.comp (measurable_const.sub
              ((measurable_prefixSum n r).comp
                (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)))))))
      rw [lintegral_map hf_z (measurable_coreRecombine_snd M S x)]
      refine lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h1 : Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
            (fun r ↦ |prefixSum n r x -
              prefixSum n r (fun i ↦ (coreRecombine M S x w i).1)|) ≤
          Real.sqrt M.vS * Finset.sup' (Finset.range (S.card + 1)) ⟨0, by simp⟩
            (fun rS ↦ |prefixSum S.card rS (coreStdVec M S x) - prefixSum S.card rS w|) := by
        refine Finset.sup'_le _ _ fun r _ ↦ ?_
        obtain ⟨rS, hrS, heq⟩ := coreRecombine_prefixSum_sub M S x w r
        rw [heq, abs_mul, abs_of_pos hsq_pos]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun s ↦ |prefixSum S.card s (coreStdVec M S x) -
            prefixSum S.card s w|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hrS)))
          hsq_pos.le
      calc lam₁ * _ ≤ lam₁ * (Real.sqrt M.vS * _) := mul_le_mul_of_nonneg_left h1 hlam₁.le
        _ = lam_s * _ := by rw [← mul_assoc, hlam_mul]
    refine hle_inner.trans ?_
    rw [pi_restrict_coreSet_eq M n S, lintegral_smul_measure, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let G : (Fin S.card → ℝ) → ℝ≥0∞ := fun u ↦
      ∫⁻ w : Fin S.card → ℝ,
        ENNReal.ofReal (Real.exp (lam_s *
          Finset.sup' (Finset.range (S.card + 1)) ⟨0, by simp⟩
            (fun rS ↦ |prefixSum S.card rS u - prefixSum S.card rS w|)))
        ∂(boundedTreeKernel M.νSStd S.card u)
    have hG_meas : Measurable G := by
      let F : (Fin S.card → ℝ) × (Fin S.card → ℝ) → ℝ≥0∞ := fun q ↦
        ENNReal.ofReal (Real.exp (lam_s *
          Finset.sup' (Finset.range (S.card + 1)) ⟨0, by simp⟩
            (fun rS ↦ |prefixSum S.card rS q.1 - prefixSum S.card rS q.2|)))
      have hF : Measurable F :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (measurable_finset_sup' _ _ fun rS _ ↦
            continuous_abs.measurable.comp
              (((measurable_prefixSum S.card rS).comp measurable_fst).sub
               ((measurable_prefixSum S.card rS).comp measurable_snd)))))
      exact measurable_lintegral_measure_kernel (measurable_boundedTreeKernel M.νSStd S.card) hF
    change ∫⁻ x, G (coreStdVec M S x) ∂_ ≤ _
    rw [lintegral_coreStdVec_eq M S hG_meas]
    by_cases hS : 1 ≤ S.card
    · refine (hmax_s hS).trans (ENNReal.ofReal_le_ofReal ?_)
      have hSc_le : (S.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show S.card ≤ n by simpa using Finset.card_le_univ S)
      gcongr
    · have hS0 : S.card = 0 := by omega
      have hG1 : ∀ u : Fin S.card → ℝ, G u = 1 := fun u ↦ by
        dsimp [G]
        have hsup0 (w : Fin S.card → ℝ) :
            Finset.sup' (Finset.range (S.card + 1)) ⟨0, by simp⟩
              (fun rS ↦ |prefixSum S.card rS u - prefixSum S.card rS w|) = 0 := by
          refine le_antisymm (Finset.sup'_le _ _ fun rS _ ↦ ?_) ?_
          · rw [prefixSum_def, prefixSum_def,
              Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by omega),
              Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by omega), sub_zero, abs_zero]
          · exact le_trans (abs_nonneg _)
              (Finset.le_sup' (b := 0) (fun rS ↦ |prefixSum S.card rS u - prefixSum S.card rS w|)
                (Finset.mem_range.mpr (Nat.zero_lt_succ S.card)))
        simp_rw [hsup0, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
        rw [lintegral_const, measure_univ, one_mul]
      simp_rw [hG1]
      rw [lintegral_const, measure_univ, one_mul, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow : (1 : ℝ) ≤ (n : ℝ) ^ A₁ := one_le_pow₀ hn1
      nlinarith

end TruncatedMain

example : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∫ x, x ∂ν = 0 ∧ ∫ x, x ^ 2 ∂ν = 1 ∧
    Nonempty (GaussianMixtureTruncation ν 1) := by
  let sym (a : ℝ) : Measure ℝ :=
    ENNReal.ofReal (1 / 2) • Measure.dirac (-a) + ENNReal.ofReal (1 / 2) • Measure.dirac a
  have hprob : ∀ a, IsProbabilityMeasure (sym a) := fun a ↦ ⟨by
    simp only [sym, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num⟩
  have hint_sym : ∀ (a : ℝ) (f : ℝ → ℝ), Integrable f (sym a) := fun a f ↦
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hint_eq : ∀ (a : ℝ) (f : ℝ → ℝ), ∫ x, f x ∂sym a = (f (-a) + f a) / 2 := fun a f ↦ by
    dsimp [sym]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul]; norm_num; ring
  let νS := sym (1 / 2)
  let νB := sym 2
  let ν := ENNReal.ofReal (4 / 5) • νS + ENNReal.ofReal (1 / 5) • νB
  have hprobν : IsProbabilityMeasure ν := ⟨by
    rw [add_apply, smul_apply, smul_apply, (hprob _).measure_univ, (hprob _).measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  refine ⟨ν, hprobν, ?_, ?_, ⟨{
    L := 1, μS := 0, vS := 1 / 4, pS := 4 / 5, pB := 1 / 5, νS := νS, νB := νB,
    ht₀_pos := one_pos, hL_pos := one_pos, hpS_pos := by norm_num, hpB_pos := by norm_num,
    hp_sum := by norm_num, hvS_pos := by norm_num, hνS_prob := hprob _, hνB_prob := hprob _,
    hνS_supp := by rw [ae_iff]; simp [νS, sym]; norm_num,
    hνB_supp := by rw [ae_iff]; simp [νB, sym], hν_eq := rfl,
    hμS := by rw [hint_eq]; norm_num, hvS_eq := by rw [hint_eq]; norm_num,
    hνB_exp := hint_sym 2 _ }⟩⟩ <;>
  · dsimp [ν]
    rw [integral_add_measure ((hint_sym _ _).smul_measure ENNReal.ofReal_ne_top)
      ((hint_sym _ _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, hint_eq, hint_eq]
    norm_num

end PaperLib.Probability
