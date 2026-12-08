module

public import PaperLib.Geometry.Hyperbolic.UpperHalfSpace
public import PaperLib.Probability.Distributions.ExponentialPower.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fisher Information and Hyperbolic Geometry of Exponential Power Families

This module develops the Fisher information matrix, score moment identities, and Poincaré upper
half-space Riemannian geometry for isotropic multivariate exponential power families
`expPowerMeasure μ ((σ ^ 2) • 1) q` on `EuclideanSpace ℝ ι` (`d = Fintype.card ι`).

In dimension `d ≥ 1` and for shape `q > 0` satisfying `(d - 2) / q + 2 > 0` (which holds
unconditionally when `d ≥ 2` and requires `q > 1 / 2` when `d = 1`), the Fisher information matrix
with respect to `(μ, σ)` is block-diagonal:
`g(μ, σ) = σ⁻² diag(c_μ I_d, c_σ)`,
where
`c_μ = 2 ^ (-2 / q) / d * (Γ((d - 2) / q + 2) / Γ(d / q)) * q ^ 2`
and `c_σ = q * d`.
Rescaling the scale coordinate via `(μ, σ) ↦ (μ, √(c_σ / c_μ) * σ)` identifies the Fisher–Rao
metric with `c_σ` times the hyperbolic metric on `TauCeti.UpperHalfSpace (EuclideanSpace ℝ ι)`,
yielding the closed-form Fisher–Rao geodesic distance in terms of `Real.arcosh`.

## Main declarations

* `ProbabilityTheory.expPowerFisherLocConst`, `ProbabilityTheory.expPowerFisherScaleConst`:
  location and scale Fisher information constants `c_μ(d, q)` and `c_σ(d, q)`, with `_def`,
  positivity (`expPowerFisherLocConst_pos`, `expPowerFisherLocConst_pos_of_two_le`,
  `expPowerFisherLocConst_pos_one`, `expPowerFisherScaleConst_pos`), special-value lemmas at
  `q = 2` and `d = 1`, and boundary divergence `tendsto_expPowerFisherLocConst_one_atTop` as
  `q → (1 / 2)⁺`.
* `ProbabilityTheory.isoExpPowerLogDensity`, `ProbabilityTheory.exp_isoExpPowerLogDensity`:
  isotropic log-density and its exponential relation to `expPowerPDFReal`.
* `ProbabilityTheory.hasDerivAt_isoExpPowerLogDensity_scale`,
  `ProbabilityTheory.hasDerivAt_isoExpPowerScoreScale`,
  `ProbabilityTheory.hasGradientAt_isoExpPowerLogDensity_loc`,
  `ProbabilityTheory.hasDerivAt_isoExpPowerScoreLoc_scale`:
  pointwise score and second-order derivatives with respect to `σ` and `μ`.
* `ProbabilityTheory.expPowerScoreLoc`, `ProbabilityTheory.expPowerScoreScale`:
  location and scale score functions, with vanishing mean (`integral_expPowerScoreScale`,
  `integral_expPowerScoreLoc`), block-orthogonality (`integral_expPowerScoreLoc_mul_scoreScale`),
  Bartlett second-derivative identity (`neg_integral_hessScale_isoExpPower`), and exact Fisher
  information covariance (`integral_expPowerScoreScale_sq`, `integral_inner_expPowerScoreLoc`,
  `integral_eval_expPowerScoreLoc`).
* `ProbabilityTheory.expPowerFisherInner`, `ProbabilityTheory.expPowerFisherNormSq`,
  `ProbabilityTheory.expPowerToUpperHalfSpace`, `ProbabilityTheory.expPowerFisherRaoDist`,
  `ProbabilityTheory.expPowerFisherRaoDist_eq_upperHalfSpace_dist`,
  `ProbabilityTheory.expPowerFisherRaoDist_two`:
  Fisher–Rao Riemannian inner product, upper half-space embedding, and exact hyperbolic geodesic
  distance formula.

## Source correspondence

* E. Gómez, M. A. Gómez-Villegas, and J. M. Marín, *A multivariate generalization of the power
  exponential family of distributions*, Communications in Statistics — Theory and Methods 27(3),
  589–600 (1998): isotropic multivariate exponential power density and radial moments.
* C. R. Rao, *Information and accuracy attainable in the estimation of statistical parameters*,
  Bulletin of the Calcutta Mathematical Society 37, 81–91 (1945); S.-I. Amari and H. Nagaoka,
  *Methods of Information Geometry*, AMS (2000): Fisher information metric and Fisher–Rao
  hyperbolic geometry of location–scale families.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Metric Real Set
open scoped ENNReal InnerProductSpace Manifold

namespace ProbabilityTheory

/-! ### Fisher Information Constants -/

section FisherConstants

/-- Location Fisher information constant
`2 ^ (-2 / q) / d * (Γ((d - 2) / q + 2) / Γ(d / q)) * q ^ 2` for the `d`-dimensional isotropic
exponential power family with shape parameter `q` in the regularity regime `0 < d`, `0 < q`, and
`0 < ((d : ℝ) - 2) / q + 2`. Outside this regime (e.g., at `d = 1`, `q = 1 / 2`, where
`Γ(2 - 1 / q)` has a pole), this real-valued formula evaluates Mathlib's junk value for
`Real.Gamma` rather than a finite Fisher information. -/
def expPowerFisherLocConst (d : ℕ) (q : ℝ) : ℝ :=
  2 ^ (-(2 : ℝ) / q) / (d : ℝ) *
    (Real.Gamma (((d : ℝ) - 2) / q + 2) / Real.Gamma ((d : ℝ) / q)) * q ^ 2

/-- Scale Fisher information constant `q * d` for the `d`-dimensional isotropic exponential power
family parametrized by `(μ, σ)` with shape parameter `q`. -/
def expPowerFisherScaleConst (d : ℕ) (q : ℝ) : ℝ :=
  q * (d : ℝ)

/-- Definitional expansion of `expPowerFisherLocConst d q`. -/
theorem expPowerFisherLocConst_def (d : ℕ) (q : ℝ) :
    expPowerFisherLocConst d q =
      2 ^ (-(2 : ℝ) / q) / (d : ℝ) *
        (Real.Gamma (((d : ℝ) - 2) / q + 2) / Real.Gamma ((d : ℝ) / q)) * q ^ 2 :=
  rfl

/-- Definitional expansion of `expPowerFisherScaleConst d q`. -/
theorem expPowerFisherScaleConst_def (d : ℕ) (q : ℝ) :
    expPowerFisherScaleConst d q = q * (d : ℝ) :=
  rfl

/-- For positive dimension `d`, positive shape `q`, and `((d : ℝ) - 2) / q + 2 > 0`, the location
Fisher information constant is strictly positive. -/
theorem expPowerFisherLocConst_pos {d : ℕ} {q : ℝ} (hd : 0 < d) (hq : 0 < q)
    (hqd : 0 < ((d : ℝ) - 2) / q + 2) :
    0 < expPowerFisherLocConst d q := by
  rw [expPowerFisherLocConst]
  have hG1 : 0 < Real.Gamma (((d : ℝ) - 2) / q + 2) := Real.Gamma_pos_of_pos hqd
  have hG2 : 0 < Real.Gamma ((d : ℝ) / q) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- In dimension `d ≥ 2`, the location Fisher information constant is strictly positive for every
`q > 0`. -/
theorem expPowerFisherLocConst_pos_of_two_le {d : ℕ} {q : ℝ} (hd : 2 ≤ d) (hq : 0 < q) :
    0 < expPowerFisherLocConst d q := by
  have hd0 : 0 < d := by omega
  have hd2 : (0 : ℝ) ≤ (d : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hd)
  exact expPowerFisherLocConst_pos hd0 hq (by positivity)

/-- In dimension `d = 1`, the location Fisher information constant is strictly positive whenever
`1 / 2 < q`. -/
theorem expPowerFisherLocConst_pos_one {q : ℝ} (hq : 1 / 2 < q) :
    0 < expPowerFisherLocConst 1 q := by
  have hq0 : 0 < q := by linarith
  have hqd : 0 < (((1 : ℕ) : ℝ) - 2) / q + 2 := by
    rw [show (((1 : ℕ) : ℝ) - 2) / q + 2 = (2 * q - 1) / q by field_simp; ring]
    exact div_pos (by linarith) hq0
  exact expPowerFisherLocConst_pos one_pos hq0 hqd

/-- For positive dimension `d` and positive shape `q`, the scale Fisher information constant is
strictly positive. -/
theorem expPowerFisherScaleConst_pos {d : ℕ} {q : ℝ} (hd : 0 < d) (hq : 0 < q) :
    0 < expPowerFisherScaleConst d q := by
  rw [expPowerFisherScaleConst]
  positivity

/-- At Gaussian shape `q = 2` and positive dimension `d`, the location Fisher information constant
equals `1`. -/
@[simp]
theorem expPowerFisherLocConst_two {d : ℕ} (hd : 0 < d) :
    expPowerFisherLocConst d 2 = 1 := by
  rw [expPowerFisherLocConst]
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hG : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  have harg : ((d : ℝ) - 2) / 2 + 2 = (d : ℝ) / 2 + 1 := by ring
  have h2 : (2 : ℝ) ^ (-(2 : ℝ) / 2) = 2⁻¹ := by
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  rw [harg, Real.Gamma_add_one hd_pos.ne', h2]
  field_simp

/-- At Gaussian shape `q = 2`, the scale Fisher information constant equals `2 * d`. -/
@[simp]
theorem expPowerFisherScaleConst_two (d : ℕ) :
    expPowerFisherScaleConst d 2 = 2 * (d : ℝ) :=
  rfl

/-- In dimension `d = 1`, the location Fisher information constant simplifies to
`2 ^ (-2 / q) * q ^ 2 * (Γ(2 - 1 / q) / Γ(1 / q))`. -/
theorem expPowerFisherLocConst_one (q : ℝ) :
    expPowerFisherLocConst 1 q =
      2 ^ (-(2 : ℝ) / q) * q ^ 2 * (Real.Gamma (2 - 1 / q) / Real.Gamma (1 / q)) := by
  rw [expPowerFisherLocConst, Nat.cast_one, div_one]
  have h : ((1 : ℝ) - 2) / q + 2 = 2 - 1 / q := by ring
  rw [h]
  ring

/-- As `q → (1 / 2)⁺`, the one-dimensional location Fisher information constant diverges to `+∞`,
reflecting the pole of `Γ(2 - 1 / q)` at `q = 1 / 2`. -/
theorem tendsto_expPowerFisherLocConst_one_atTop :
    Filter.Tendsto (fun q : ℝ ↦ expPowerFisherLocConst 1 q)
      (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) Filter.atTop := by
  have hGamma_zero : Filter.Tendsto Real.Gamma (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.Gamma (x + 1)) 0 := by
      have hG1 : ContinuousAt Real.Gamma ((0 : ℝ) + 1) :=
        (Real.hasDerivAt_Gamma_of_pos (by norm_num)).continuousAt
      exact hG1.comp (f := fun x : ℝ ↦ x + 1) (continuousAt_id.add continuousAt_const)
    have hlim : Filter.Tendsto (fun x : ℝ ↦ Real.Gamma (x + 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa [Real.Gamma_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine (hlim.pos_mul_atTop one_pos tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0 : ℝ) < x := hx
    rw [Real.Gamma_add_one hx'.ne', mul_comm x, mul_inv_cancel_right₀ hx'.ne']
  have harg : Filter.Tendsto (fun q : ℝ ↦ 2 - 1 / q)
      (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun q : ℝ ↦ 2 - 1 / q) (1 / 2) :=
        continuousAt_const.sub (continuousAt_const.div continuousAt_id (by norm_num))
      simpa [show (2 : ℝ) - 1 / (1 / 2 : ℝ) = 0 by norm_num] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have hq' : (1 / 2 : ℝ) < q := hq
      have hq0 : 0 < q := by linarith
      change 0 < 2 - 1 / q
      rw [show (2 : ℝ) - 1 / q = (2 * q - 1) / q by field_simp]
      exact div_pos (by linarith) hq0
  have hG_atTop : Filter.Tendsto (fun q : ℝ ↦ Real.Gamma (2 - 1 / q))
      (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) Filter.atTop :=
    hGamma_zero.comp harg
  have hpref : Filter.Tendsto (fun q : ℝ ↦ 2 ^ (-(2 : ℝ) / q) * q ^ 2 / Real.Gamma (1 / q))
      (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds (1 / 64 : ℝ)) := by
    have hcont_pow : ContinuousAt (fun q : ℝ ↦ (2 : ℝ) ^ (-(2 : ℝ) / q)) (1 / 2) :=
      continuousAt_const.rpow (continuousAt_const.div continuousAt_id (by norm_num))
        (Or.inl two_ne_zero)
    have hcont_sq : ContinuousAt (fun q : ℝ ↦ q ^ 2) (1 / 2) :=
      continuousAt_id.pow 2
    have hcont_den : ContinuousAt (fun q : ℝ ↦ Real.Gamma (1 / q)) (1 / 2) := by
      have hG2 : ContinuousAt Real.Gamma (1 / (1 / 2 : ℝ)) :=
        (Real.hasDerivAt_Gamma_of_pos (by norm_num)).continuousAt
      exact hG2.comp (continuousAt_const.div continuousAt_id (by norm_num))
    have hden_ne : Real.Gamma (1 / (1 / 2 : ℝ)) ≠ 0 := by
      rw [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
      exact (Real.Gamma_pos_of_pos two_pos).ne'
    have hcont : ContinuousAt (fun q : ℝ ↦ 2 ^ (-(2 : ℝ) / q) * q ^ 2 / Real.Gamma (1 / q))
        (1 / 2) :=
      (hcont_pow.mul hcont_sq).div hcont_den hden_ne
    have hval : (2 : ℝ) ^ (-(2 : ℝ) / (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ 2 /
        Real.Gamma (1 / (1 / 2 : ℝ)) = 1 / 64 := by
      norm_num [Real.Gamma_two]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine (hpref.pos_mul_atTop (by norm_num) hG_atTop).congr fun q ↦ ?_
  rw [expPowerFisherLocConst_one]
  ring

end FisherConstants

/-! ### Isotropic Log-Density and Pointwise Score Derivatives -/

section LogDensityAndDerivatives

variable {ι : Type*} [Fintype ι]

/-- Log-density of the isotropic multivariate exponential power distribution on
`EuclideanSpace ℝ ι` with location `μ`, scale `σ > 0`, and shape `q > 0`. -/
def isoExpPowerLogDensity (μ : EuclideanSpace ℝ ι) (σ q : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (expPowerNormConst (Fintype.card ι) q) - (Fintype.card ι : ℝ) * Real.log σ -
    (‖x - μ‖ / σ) ^ q / 2

/-- Definitional expansion of `isoExpPowerLogDensity`. -/
theorem isoExpPowerLogDensity_def (μ : EuclideanSpace ℝ ι) (σ q : ℝ)
    (x : EuclideanSpace ℝ ι) :
    isoExpPowerLogDensity μ σ q x =
      Real.log (expPowerNormConst (Fintype.card ι) q) - (Fintype.card ι : ℝ) * Real.log σ -
        (‖x - μ‖ / σ) ^ q / 2 :=
  rfl

/-- For `[Nonempty ι]`, `0 < σ`, and `0 < q`, the exponential of `isoExpPowerLogDensity μ σ q x`
equals `expPowerPDFReal μ ((σ ^ 2) • 1) q x`. -/
theorem exp_isoExpPowerLogDensity [DecidableEq ι] [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (x : EuclideanSpace ℝ ι) :
    Real.exp (isoExpPowerLogDensity μ σ q x) =
      expPowerPDFReal μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q x := by
  rw [isoExpPowerLogDensity, expPowerPDFReal_smul_one hq hσ, sub_sub, Real.exp_sub,
    Real.exp_log (expPowerNormConst_pos Fintype.card_pos hq), Real.exp_add,
    Real.exp_nat_mul, Real.exp_log hσ]
  have hexp : Real.exp (-((‖x - μ‖ / σ) ^ q / 2)) =
      (Real.exp ((‖x - μ‖ / σ) ^ q / 2))⁻¹ :=
    Real.exp_neg _
  have hpow : σ ^ (-(Fintype.card ι : ℝ)) = (σ ^ Fintype.card ι)⁻¹ := by
    rw [Real.rpow_neg hσ.le, Real.rpow_natCast]
  rw [neg_div, hexp, hpow]
  ring

private lemma hasDerivAt_norm_div_rpow {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (p : ℝ) :
    HasDerivAt (fun s ↦ (r / s) ^ p) (-p * (r / σ) ^ p / σ) σ := by
  have hrs : 0 < r / σ := div_pos hr hσ
  have hquot : HasDerivAt (fun s ↦ r / s) (-r / σ ^ 2) σ := by
    refine ((hasDerivAt_const σ r).div (hasDerivAt_id σ) hσ.ne').congr_deriv ?_
    simp only [id_eq]
    ring
  refine ((Real.hasDerivAt_rpow_const (Or.inl hrs.ne')).comp σ hquot).congr_deriv ?_
  have hpow : (r / σ) ^ (p - 1) * (r / σ) = (r / σ) ^ p := by
    rw [← Real.rpow_add_one hrs.ne', sub_add_cancel]
  calc
    p * (r / σ) ^ (p - 1) * (-r / σ ^ 2)
      = -p * ((r / σ) ^ (p - 1) * (r / σ)) / σ := by ring
    _ = -p * (r / σ) ^ p / σ := by rw [hpow]

/-- Pointwise scale score derivative: for `0 < σ`, the derivative of
`s ↦ isoExpPowerLogDensity μ s q x` at `σ` is `(-d + (q / 2) * (‖x - μ‖ / σ) ^ q) / σ`. -/
theorem hasDerivAt_isoExpPowerLogDensity_scale (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    (q : ℝ) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ isoExpPowerLogDensity μ s q x)
      ((-(Fintype.card ι : ℝ) + (q / 2) * (‖x - μ‖ / σ) ^ q) / σ) σ := by
  simp only [isoExpPowerLogDensity_def]
  have hlog : HasDerivAt (fun s ↦ Real.log (expPowerNormConst (Fintype.card ι) q) -
      (Fintype.card ι : ℝ) * Real.log s) (-(Fintype.card ι : ℝ) / σ) σ := by
    refine (((Real.hasDerivAt_log hσ.ne').const_mul (Fintype.card ι : ℝ)).const_sub
      _).congr_deriv ?_
    ring
  rcases eq_or_ne x μ with rfl | hx
  · have h0 : q * (0 : ℝ) ^ q = 0 := by
      by_cases hq0 : q = 0
      · subst hq0; simp
      · simp [hq0]
    simp only [sub_self, norm_zero, zero_div]
    refine (hlog.sub (hasDerivAt_const σ ((0 : ℝ) ^ q / 2))).congr_deriv ?_
    calc
      -(Fintype.card ι : ℝ) / σ - 0
        = (-(Fintype.card ι : ℝ) + (1 / 2) * (q * (0 : ℝ) ^ q)) / σ := by rw [h0]; ring
      _ = (-(Fintype.card ι : ℝ) + (q / 2) * (0 : ℝ) ^ q) / σ := by ring
  · have hpow := (hasDerivAt_norm_div_rpow (norm_sub_pos_iff.mpr hx) hσ q).div_const 2
    refine (hlog.sub hpow).congr_deriv ?_
    ring

/-- Pointwise second derivative of the log-density with respect to the scale parameter `σ > 0`. -/
theorem hasDerivAt_isoExpPowerScoreScale (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    (q : ℝ) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ (-(Fintype.card ι : ℝ) + (q / 2) * (‖x - μ‖ / s) ^ q) / s)
      (((Fintype.card ι : ℝ) - (q / 2) * (1 + q) * (‖x - μ‖ / σ) ^ q) / σ ^ 2) σ := by
  rcases eq_or_ne x μ with rfl | hx
  · simp only [sub_self, norm_zero, zero_div]
    refine ((hasDerivAt_const σ (-(Fintype.card ι : ℝ) + (q / 2) * (0 : ℝ) ^ q)).div
      (hasDerivAt_id σ) hσ.ne').congr_deriv ?_
    simp only [id_eq]
    by_cases hq0 : q = 0
    · subst hq0
      simp
    · simp [hq0]
  · have hnum : HasDerivAt (fun s ↦ -(Fintype.card ι : ℝ) + (q / 2) * (‖x - μ‖ / s) ^ q)
        ((q / 2) * (-q * (‖x - μ‖ / σ) ^ q / σ)) σ :=
      ((hasDerivAt_norm_div_rpow (norm_sub_pos_iff.mpr hx) hσ q).const_mul (q / 2)).const_add _
    refine (hnum.div (hasDerivAt_id σ) hσ.ne').congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring

/-- Pointwise location score gradient: for `0 < σ` and `x ≠ μ`, the gradient of
`m ↦ isoExpPowerLogDensity m σ q x` at `μ` is
`(q / (2 * σ) * (‖x - μ‖ / σ) ^ (q - 1)) • (‖x - μ‖⁻¹ • (x - μ))`. -/
theorem hasGradientAt_isoExpPowerLogDensity_loc {μ : EuclideanSpace ℝ ι} {σ : ℝ}
    (hσ : 0 < σ) (q : ℝ) {x : EuclideanSpace ℝ ι} (hx : x ≠ μ) :
    HasGradientAt (fun m ↦ isoExpPowerLogDensity m σ q x)
      ((q / (2 * σ) * (‖x - μ‖ / σ) ^ (q - 1)) • (‖x - μ‖⁻¹ • (x - μ))) μ := by
  have hr : 0 < ‖x - μ‖ := norm_sub_pos_iff.mpr hx
  have hsub : HasFDerivAt (fun m : EuclideanSpace ℝ ι ↦ x - m)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) μ := by
    refine ((hasFDerivAt_id μ).const_sub x).congr_fderiv ?_
    ext v
    simp
  have hdiv : HasFDerivAt (fun m : EuclideanSpace ℝ ι ↦ ‖x - m‖ ^ 2 / σ ^ 2)
      ((σ ^ 2)⁻¹ • (2 • (innerSL ℝ (x - μ)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))))
      μ := by
    have hfun : (fun m : EuclideanSpace ℝ ι ↦ (σ ^ 2)⁻¹ • ‖x - m‖ ^ 2) =
        fun m ↦ ‖x - m‖ ^ 2 / σ ^ 2 := by
      funext m
      rw [smul_eq_mul, inv_mul_eq_div]
    rw [← hfun]
    exact HasFDerivAt.const_smul hsub.norm_sq (σ ^ 2)⁻¹
  have hpos : 0 < ‖x - μ‖ ^ 2 / σ ^ 2 := div_pos (sq_pos_of_pos hr) (sq_pos_of_pos hσ)
  have hrpow_base : HasDerivAt (fun u : ℝ ↦ u ^ (q / 2))
      ((q / 2) * (‖x - μ‖ ^ 2 / σ ^ 2) ^ (q / 2 - 1)) (‖x - μ‖ ^ 2 / σ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hrpow : HasFDerivAt (fun m : EuclideanSpace ℝ ι ↦ (‖x - m‖ / σ) ^ q)
      (((q / 2) * (‖x - μ‖ ^ 2 / σ ^ 2) ^ (q / 2 - 1)) •
        ((σ ^ 2)⁻¹ • (2 • (innerSL ℝ (x - μ)).comp
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))))) μ := by
    have hrpow_eq : (fun m : EuclideanSpace ℝ ι ↦ (‖x - m‖ ^ 2 / σ ^ 2) ^ (q / 2)) =
        fun m ↦ (‖x - m‖ / σ) ^ q := by
      funext m
      rw [← div_pow, ← Real.rpow_natCast (‖x - m‖ / σ) 2,
        ← Real.rpow_mul (div_nonneg (norm_nonneg _) hσ.le), Nat.cast_ofNat,
        mul_div_cancel₀ q two_ne_zero]
    rw [← hrpow_eq]
    exact hrpow_base.comp_hasFDerivAt μ hdiv
  have hhalf : HasFDerivAt (fun m : EuclideanSpace ℝ ι ↦ (‖x - m‖ / σ) ^ q / 2)
      ((2⁻¹ : ℝ) • (((q / 2) * (‖x - μ‖ ^ 2 / σ ^ 2) ^ (q / 2 - 1)) •
        ((σ ^ 2)⁻¹ • (2 • (innerSL ℝ (x - μ)).comp
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)))))) μ := by
    have hfun : (fun m : EuclideanSpace ℝ ι ↦ (2⁻¹ : ℝ) • ((‖x - m‖ / σ) ^ q)) =
        fun m ↦ (‖x - m‖ / σ) ^ q / 2 := by
      funext m
      rw [smul_eq_mul, inv_mul_eq_div]
    rw [← hfun]
    exact HasFDerivAt.const_smul hrpow (2⁻¹ : ℝ)
  have hlogd : HasFDerivAt (fun m ↦ isoExpPowerLogDensity m σ q x)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        ((q / (2 * σ) * (‖x - μ‖ / σ) ^ (q - 1)) • (‖x - μ‖⁻¹ • (x - μ)))) μ := by
    refine (hhalf.const_sub _).congr_fderiv ?_
    ext v
    have hpow_rel : (‖x - μ‖ ^ 2 / σ ^ 2) ^ (q / 2 - 1) * (‖x - μ‖ / σ) =
        (‖x - μ‖ / σ) ^ (q - 1) := by
      have h1 : (‖x - μ‖ ^ 2 / σ ^ 2) ^ (q / 2 - 1) = (‖x - μ‖ / σ) ^ (q - 2) := by
        rw [← div_pow, ← Real.rpow_natCast (‖x - μ‖ / σ) 2,
          ← Real.rpow_mul (div_nonneg hr.le hσ.le), Nat.cast_ofNat]
        congr 1
        ring
      rw [h1, ← Real.rpow_add_one (div_pos hr hσ).ne']
      congr 1
      ring
    simp only [neg_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, inner_neg_right, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    set a : ℝ := (‖x - μ‖ ^ 2 / σ ^ 2) ^ (q / 2 - 1)
    set b : ℝ := ⟪x - μ, v⟫_ℝ
    calc
      -(2⁻¹ * (q / 2 * a * ((σ ^ 2)⁻¹ * (2 * -b))))
        = q / (2 * σ) * (a * (‖x - μ‖ / σ)) * (‖x - μ‖⁻¹ * b) := by
          field_simp [hr.ne', hσ.ne']
      _ = q / (2 * σ) * (‖x - μ‖ / σ) ^ (q - 1) * (‖x - μ‖⁻¹ * b) := by
          rw [hpow_rel]
  exact hasGradientAt_iff_hasFDerivAt.mpr hlogd

/-- Pointwise mixed derivative of the location score with respect to the scale parameter `σ > 0`
at `x ≠ μ`. -/
theorem hasDerivAt_isoExpPowerScoreLoc_scale (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    (q : ℝ) {x : EuclideanSpace ℝ ι} (hx : x ≠ μ) :
    HasDerivAt
      (fun s ↦ (q / (2 * s) * (‖x - μ‖ / s) ^ (q - 1)) • (‖x - μ‖⁻¹ • (x - μ)))
      ((-q ^ 2 / (2 * σ ^ 2) * (‖x - μ‖ / σ) ^ (q - 1)) • (‖x - μ‖⁻¹ • (x - μ))) σ := by
  have h1 : HasDerivAt (fun s ↦ q / (2 * s)) (-q / (2 * σ ^ 2)) σ := by
    refine ((hasDerivAt_const σ q).div ((hasDerivAt_id σ).const_mul 2)
      (mul_ne_zero two_ne_zero hσ.ne')).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have h2 := hasDerivAt_norm_div_rpow (norm_sub_pos_iff.mpr hx) hσ (q - 1)
  have hscalar : HasDerivAt (fun s ↦ q / (2 * s) * (‖x - μ‖ / s) ^ (q - 1))
      (-q ^ 2 / (2 * σ ^ 2) * (‖x - μ‖ / σ) ^ (q - 1)) σ := by
    refine (h1.mul h2).congr_deriv ?_
    ring
  exact hscalar.smul_const (‖x - μ‖⁻¹ • (x - μ))

end LogDensityAndDerivatives

/-! ### Score Functions and Fisher Information Matrix -/

section ScoreAndFisherMatrix

variable {ι : Type*} [Fintype ι]

/-- Location score vector
`(q / (2 * σ) * (‖x - μ‖ / σ) ^ (q - 1)) • sphereDirection e (x - μ)` for the isotropic
exponential power family, where `e` is a reference unit vector used at `x = μ`. -/
def expPowerScoreLoc (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1)
    (μ : EuclideanSpace ℝ ι) (σ q : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (q / (2 * σ) * (‖x - μ‖ / σ) ^ (q - 1)) •
    (TauCeti.sphereDirection e (x - μ) : EuclideanSpace ℝ ι)

/-- Scale score `(-(d : ℝ) + (q / 2) * (‖x - μ‖ / σ) ^ q) / σ` for the `d`-dimensional
isotropic exponential power family parametrized by `(μ, σ)`. -/
def expPowerScoreScale (d : ℕ) (μ : EuclideanSpace ℝ ι) (σ q : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (-(d : ℝ) + (q / 2) * (‖x - μ‖ / σ) ^ q) / σ

/-- Definitional expansion of `expPowerScoreLoc`. -/
theorem expPowerScoreLoc_def (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1)
    (μ : EuclideanSpace ℝ ι) (σ q : ℝ) (x : EuclideanSpace ℝ ι) :
    expPowerScoreLoc e μ σ q x =
      (q / (2 * σ) * (‖x - μ‖ / σ) ^ (q - 1)) •
        (TauCeti.sphereDirection e (x - μ) : EuclideanSpace ℝ ι) :=
  rfl

/-- Definitional expansion of `expPowerScoreScale`. -/
theorem expPowerScoreScale_def (d : ℕ) (μ : EuclideanSpace ℝ ι) (σ q : ℝ)
    (x : EuclideanSpace ℝ ι) :
    expPowerScoreScale d μ σ q x =
      (-(d : ℝ) + (q / 2) * (‖x - μ‖ / σ) ^ q) / σ :=
  rfl

/-- Away from `x = μ`, `expPowerScoreLoc e μ σ q x` is the exact gradient of
`m ↦ isoExpPowerLogDensity m σ q x` at `μ`. -/
theorem hasGradientAt_isoExpPowerLogDensity_loc_eq_scoreLoc
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) {μ : EuclideanSpace ℝ ι} {σ : ℝ}
    (hσ : 0 < σ) (q : ℝ) {x : EuclideanSpace ℝ ι} (hx : x ≠ μ) :
    HasGradientAt (fun m ↦ isoExpPowerLogDensity m σ q x) (expPowerScoreLoc e μ σ q x) μ := by
  have h := hasGradientAt_isoExpPowerLogDensity_loc hσ q hx
  have hdir : ‖x - μ‖⁻¹ • (x - μ) =
      (TauCeti.sphereDirection e (x - μ) : EuclideanSpace ℝ ι) :=
    (inv_smul_eq_iff₀ (norm_sub_pos_iff.mpr hx).ne').mpr
      (TauCeti.norm_smul_sphereDirection e (x - μ)).symm
  rwa [expPowerScoreLoc_def, ← hdir]

/-- `expPowerScoreLoc e μ σ q` is Borel measurable. -/
@[fun_prop]
theorem measurable_expPowerScoreLoc (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1)
    (μ : EuclideanSpace ℝ ι) (σ q : ℝ) :
    Measurable (expPowerScoreLoc e μ σ q) := by
  change Measurable (fun x ↦ (q / (2 * σ) * (‖x - μ‖ / σ) ^ (q - 1)) •
    (TauCeti.sphereDirection e (x - μ) : EuclideanSpace ℝ ι))
  fun_prop

/-- `expPowerScoreScale d μ σ q` is Borel measurable. -/
@[fun_prop]
theorem measurable_expPowerScoreScale (d : ℕ) (μ : EuclideanSpace ℝ ι) (σ q : ℝ) :
    Measurable (expPowerScoreScale d μ σ q) := by
  change Measurable (fun x ↦ (-(d : ℝ) + (q / 2) * (‖x - μ‖ / σ) ^ q) / σ)
  fun_prop

private lemma sphereDirection_smul_of_pos_vec
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) {σ : ℝ} (hσ : 0 < σ)
    (z : EuclideanSpace ℝ ι) :
    TauCeti.sphereDirection e (σ • z) = TauCeti.sphereDirection e z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hmul : 0 < σ * ‖z‖ := mul_pos hσ (norm_pos_iff.mpr hz)
    have hsmul : σ • z = (σ * ‖z‖) • (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι) := by
      rw [mul_smul, TauCeti.norm_smul_sphereDirection]
    rw [hsmul, TauCeti.sphereDirection_smul_of_pos e hmul]

private lemma neg_card_lt_of_pos [Nonempty ι] {r : ℝ} (hr : 0 < r) :
    -(Fintype.card ι : ℝ) < r :=
  lt_trans (neg_lt_zero.mpr (Nat.cast_pos.mpr Fintype.card_pos)) hr

section ScoreIntegrals

private lemma integral_isoExpPower_map_smul_add [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : EuclideanSpace ℝ ι) {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    {g : EuclideanSpace ℝ ι → V} (hg : Measurable g) :
    ∫ x, g x ∂(expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) =
      ∫ z, g (μ + σ • z) ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) := by
  rw [← map_smul_add_expPowerMeasure_zero_one hq hσ μ]
  exact integral_map (by fun_prop) hg.aestronglyMeasurable

private lemma expPowerScoreScale_sq_smul_add
    (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ) (q : ℝ) :
    (fun z : EuclideanSpace ℝ ι ↦
      expPowerScoreScale (Fintype.card ι) μ σ q (μ + σ • z) ^ 2) =
      fun z ↦ ((Fintype.card ι : ℝ) ^ 2 / σ ^ 2 +
        (-(Fintype.card ι : ℝ) * q / σ ^ 2) * ‖z‖ ^ q) +
        (q ^ 2 / (4 * σ ^ 2)) * ‖z‖ ^ (2 * q) := by
  funext z
  rw [expPowerScoreScale_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ.le,
    mul_div_cancel_left₀ _ hσ.ne']
  have hsq : (‖z‖ ^ q) ^ 2 = ‖z‖ ^ (2 * q) := by
    rw [← Real.rpow_natCast (‖z‖ ^ q) 2, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat,
      mul_comm q 2]
  calc
    ((-(Fintype.card ι : ℝ) + q / 2 * ‖z‖ ^ q) / σ) ^ 2
      = (Fintype.card ι : ℝ) ^ 2 / σ ^ 2 + (-(Fintype.card ι : ℝ) * q / σ ^ 2) * ‖z‖ ^ q +
          (q ^ 2 / (4 * σ ^ 2)) * (‖z‖ ^ q) ^ 2 := by ring
    _ = ((Fintype.card ι : ℝ) ^ 2 / σ ^ 2 +
          (-(Fintype.card ι : ℝ) * q / σ ^ 2) * ‖z‖ ^ q) +
          (q ^ 2 / (4 * σ ^ 2)) * ‖z‖ ^ (2 * q) := by rw [hsq]

private lemma expPowerScoreScale_smul_scoreLoc_smul_add
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (μ : EuclideanSpace ℝ ι)
    {σ : ℝ} (hσ : 0 < σ) (q : ℝ) {z : EuclideanSpace ℝ ι} (hz : z ≠ 0) :
    expPowerScoreScale (Fintype.card ι) μ σ q (μ + σ • z) •
        expPowerScoreLoc e μ σ q (μ + σ • z) =
      (-(Fintype.card ι : ℝ) * q / (2 * σ ^ 2)) •
        (‖z‖ ^ (q - 1) • (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)) +
        (q ^ 2 / (4 * σ ^ 2)) •
        (‖z‖ ^ (2 * q - 1) • (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)) := by
  rw [expPowerScoreScale_def, expPowerScoreLoc_def, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hσ.le, mul_div_cancel_left₀ _ hσ.ne',
    sphereDirection_smul_of_pos_vec e hσ z, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1
  have hrpow : ‖z‖ ^ q * ‖z‖ ^ (q - 1) = ‖z‖ ^ (2 * q - 1) := by
    rw [← Real.rpow_add (norm_pos_iff.mpr hz)]
    congr 1
    ring
  calc
    (-(Fintype.card ι : ℝ) + q / 2 * ‖z‖ ^ q) / σ * (q / (2 * σ) * ‖z‖ ^ (q - 1))
      = (-(Fintype.card ι : ℝ) * q / (2 * σ ^ 2)) * ‖z‖ ^ (q - 1) +
          (q ^ 2 / (4 * σ ^ 2)) * (‖z‖ ^ q * ‖z‖ ^ (q - 1)) := by ring
    _ = (-(Fintype.card ι : ℝ) * q / (2 * σ ^ 2)) * ‖z‖ ^ (q - 1) +
          (q ^ 2 / (4 * σ ^ 2)) * ‖z‖ ^ (2 * q - 1) := by rw [hrpow]

variable [DecidableEq ι] [Nonempty ι]

private lemma integrable_rpow_smul_sphereDirection_zero_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) {q α : ℝ}
    (hq : 0 < q) (hα : -(Fintype.card ι : ℝ) < α)
    (h : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → V)
    (hm : Measurable h) {C : ℝ} (hC : ∀ u, ‖h u‖ ≤ C) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ α • h (TauCeti.sphereDirection e z))
      (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) := by
  refine ((integrable_norm_rpow_expPowerMeasure_zero_one hq hα).const_mul C).mono' ?_ ?_
  · exact ((continuous_norm.measurable.pow_const α).smul
      (hm.comp (TauCeti.measurable_sphereDirection e))).aestronglyMeasurable
  · filter_upwards with z
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.rpow_nonneg (norm_nonneg z) _)

private lemma integral_rpow_smul_sphereDirection_zero_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) {q α : ℝ}
    (hq : 0 < q) (hα : -(Fintype.card ι : ℝ) < α)
    (h : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → V)
    (hm : Measurable h) {C : ℝ} (hC : ∀ u, ‖h u‖ ≤ C) :
    ∫ z : EuclideanSpace ℝ ι, ‖z‖ ^ α • h (TauCeti.sphereDirection e z)
        ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) =
      (∫ z : EuclideanSpace ℝ ι, ‖z‖ ^ α ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q)) •
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, h u
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) := by
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)
  let μR := (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q).map
    (fun z : EuclideanSpace ℝ ι ↦ ‖z‖)
  let φ : ℝ → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal (expPowerNormConst (Fintype.card ι) q * Real.exp (-r ^ q / 2))
  have hφ : Measurable φ := by fun_prop
  have hP₀ : (volume : Measure (EuclideanSpace ℝ ι)).withDensity (fun z ↦ φ ‖z‖) =
      expPowerMeasure 0 (1 : Matrix ι ι ℝ) q := by
    rw [expPowerMeasure_def]
    congr 1
    funext z
    rw [expPowerPDF_def, expPowerPDFReal_zero_one hq]
  have hfin : IsFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ ι)).withDensity (fun z ↦ φ ‖z‖)) :=
    hP₀ ▸ inferInstance
  have hprod : (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q).map
      (fun z : EuclideanSpace ℝ ι ↦ (TauCeti.sphereDirection e z, ‖z‖)) = μS.prod μR := by
    simpa [hP₀, μS, μR] using TauCeti.Probability.map_sphereDirection_prod_norm_withDensity e hφ
  let Φ : EuclideanSpace ℝ ι → Metric.sphere (0 : EuclideanSpace ℝ ι) 1 × ℝ :=
    fun z ↦ (TauCeti.sphereDirection e z, ‖z‖)
  have hΦ : Measurable Φ := (TauCeti.measurable_sphereDirection e).prodMk measurable_norm
  let F : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 × ℝ → V := fun p ↦ p.2 ^ α • h p.1
  have hF_meas : Measurable F := (measurable_snd.pow_const α).smul (hm.comp measurable_fst)
  have hF_int : Integrable F (μS.prod μR) := by
    rw [← hprod, integrable_map_measure hF_meas.aestronglyMeasurable hΦ.aemeasurable]
    exact integrable_rpow_smul_sphereDirection_zero_one e hq hα h hm hC
  have hmap1 : ∫ z : EuclideanSpace ℝ ι, ‖z‖ ^ α • h (TauCeti.sphereDirection e z)
        ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) =
      ∫ p : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 × ℝ, F p ∂(μS.prod μR) := by
    rw [← hprod, integral_map hΦ.aemeasurable hF_meas.aestronglyMeasurable]
  have hrad_int : ∫ r : ℝ, r ^ α ∂μR =
      ∫ z : EuclideanSpace ℝ ι, ‖z‖ ^ α ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) :=
    integral_map measurable_norm.aemeasurable (measurable_id.pow_const α).aestronglyMeasurable
  rw [hmap1, integral_prod F hF_int]
  simp_rw [F, integral_smul_const, hrad_int, integral_smul]
  rfl

private lemma integral_rpow_smul_coe_sphereDirection_zero_one
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) {q α : ℝ}
    (hq : 0 < q) (hα : -(Fintype.card ι : ℝ) < α) :
    ∫ z : EuclideanSpace ℝ ι,
        ‖z‖ ^ α • (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)
        ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) = 0 := by
  rw [integral_rpow_smul_sphereDirection_zero_one e hq hα
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ (u : EuclideanSpace ℝ ι))
    continuous_subtype_val.measurable (C := 1) (fun u ↦ (norm_eq_of_mem_sphere u).le),
    TauCeti.Probability.integral_coe_uniformSphereMeasure, smul_zero]

private lemma integrable_const_smul_rpow_coe_sphereDirection_zero_one
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (c : ℝ) {q α : ℝ}
    (hq : 0 < q) (hα : -(Fintype.card ι : ℝ) < α) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦
        c • (‖z‖ ^ α • (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)))
      (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) :=
  (integrable_rpow_smul_sphereDirection_zero_one e hq hα
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ (u : EuclideanSpace ℝ ι))
    continuous_subtype_val.measurable (C := 1) (fun u ↦ (norm_eq_of_mem_sphere u).le)).smul c

private lemma integral_norm_rpow_q_zero_one {q : ℝ} (hq : 0 < q) :
    ∫ z : EuclideanSpace ℝ ι, ‖z‖ ^ q ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) =
      2 * ((Fintype.card ι : ℝ) / q) := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) / q := by positivity
  have hG : Real.Gamma ((Fintype.card ι : ℝ) / q) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  rw [integral_norm_rpow_expPowerMeasure_zero_one hq (neg_card_lt_of_pos hq)]
  have harg : ((Fintype.card ι : ℝ) + q) / q = (Fintype.card ι : ℝ) / q + 1 := by
    field_simp
  rw [div_self hq.ne', Real.rpow_one, harg, Real.Gamma_add_one hd_pos.ne']
  field_simp

private lemma integral_norm_rpow_two_mul_q_zero_one {q : ℝ} (hq : 0 < q) :
    ∫ z : EuclideanSpace ℝ ι, ‖z‖ ^ (2 * q) ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) =
      4 * ((Fintype.card ι : ℝ) / q + 1) * ((Fintype.card ι : ℝ) / q) := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) / q := by positivity
  have hd1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) / q + 1 := by positivity
  have hG : Real.Gamma ((Fintype.card ι : ℝ) / q) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  rw [integral_norm_rpow_expPowerMeasure_zero_one hq (neg_card_lt_of_pos (by positivity))]
  have h2q : 2 * q / q = 2 := by field_simp
  have harg : ((Fintype.card ι : ℝ) + 2 * q) / q = ((Fintype.card ι : ℝ) / q + 1) + 1 := by
    field_simp
    ring
  rw [h2q, harg, Real.Gamma_add_one hd1_pos.ne', Real.Gamma_add_one hd_pos.ne']
  norm_num
  field_simp

/-- The scale score of `expPowerMeasure μ ((σ ^ 2) • 1) q` has expectation `0`. -/
theorem integral_expPowerScoreScale (μ : EuclideanSpace ℝ ι) {σ q : ℝ}
    (hσ : 0 < σ) (hq : 0 < q) :
    ∫ x, expPowerScoreScale (Fintype.card ι) μ σ q x
      ∂(expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) = 0 := by
  have hprob : IsProbabilityMeasure
      (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q) :=
    isProbabilityMeasure_expPowerMeasure hq Matrix.PosDef.one 0
  rw [integral_isoExpPower_map_smul_add μ hσ hq (measurable_expPowerScoreScale _ μ σ q)]
  have hcongr : (fun z : EuclideanSpace ℝ ι ↦
      expPowerScoreScale (Fintype.card ι) μ σ q (μ + σ • z)) =
      fun z ↦ (-(Fintype.card ι : ℝ) / σ) + (q / (2 * σ)) * ‖z‖ ^ q := by
    funext z
    rw [expPowerScoreScale_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ.le,
      mul_div_cancel_left₀ _ hσ.ne']
    ring
  rw [hcongr, integral_add (integrable_const _)
    ((integrable_norm_rpow_expPowerMeasure_zero_one hq (neg_card_lt_of_pos hq)).const_mul _),
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_norm_rpow_q_zero_one hq]
  field_simp
  ring

private lemma integrable_expPowerScoreScale_sq (μ : EuclideanSpace ℝ ι) {σ q : ℝ}
    (hσ : 0 < σ) (hq : 0 < q) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      expPowerScoreScale (Fintype.card ι) μ σ q x ^ 2)
      (expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦
      expPowerScoreScale (Fintype.card ι) μ σ q x ^ 2) :=
    (measurable_expPowerScoreScale (Fintype.card ι) μ σ q).pow_const 2
  rw [← map_smul_add_expPowerMeasure_zero_one hq hσ μ,
    integrable_map_measure hmeas.aestronglyMeasurable (by fun_prop)]
  change Integrable (fun z ↦ expPowerScoreScale (Fintype.card ι) μ σ q (μ + σ • z) ^ 2)
    (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q)
  rw [expPowerScoreScale_sq_smul_add μ hσ q]
  exact ((integrable_const _).add
    ((integrable_norm_rpow_expPowerMeasure_zero_one hq (neg_card_lt_of_pos hq)).const_mul _)).add
    ((integrable_norm_rpow_expPowerMeasure_zero_one hq
      (neg_card_lt_of_pos (by positivity))).const_mul _)

/-- The second moment of the scale score of `expPowerMeasure μ ((σ ^ 2) • 1) q` equals
`expPowerFisherScaleConst (Fintype.card ι) q / σ ^ 2`. -/
theorem integral_expPowerScoreScale_sq (μ : EuclideanSpace ℝ ι) {σ q : ℝ}
    (hσ : 0 < σ) (hq : 0 < q) :
    ∫ x, (expPowerScoreScale (Fintype.card ι) μ σ q x) ^ 2
        ∂(expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) =
      expPowerFisherScaleConst (Fintype.card ι) q / σ ^ 2 := by
  have hprob : IsProbabilityMeasure
      (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q) :=
    isProbabilityMeasure_expPowerMeasure hq Matrix.PosDef.one 0
  rw [integral_isoExpPower_map_smul_add μ hσ hq
    ((measurable_expPowerScoreScale _ μ σ q).pow_const 2),
    expPowerScoreScale_sq_smul_add μ hσ q, integral_add, integral_add]
  · rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul, integral_const_mul, integral_norm_rpow_q_zero_one hq,
      integral_norm_rpow_two_mul_q_zero_one hq, expPowerFisherScaleConst]
    field_simp
    ring
  · exact integrable_const _
  · exact (integrable_norm_rpow_expPowerMeasure_zero_one hq (neg_card_lt_of_pos hq)).const_mul _
  · exact (integrable_const _).add
      ((integrable_norm_rpow_expPowerMeasure_zero_one hq (neg_card_lt_of_pos hq)).const_mul _)
  · exact (integrable_norm_rpow_expPowerMeasure_zero_one hq
      (neg_card_lt_of_pos (by positivity))).const_mul _

/-- Bartlett second-derivative identity for the scale parameter: the negative expectation of the
second scale derivative of `isoExpPowerLogDensity` equals
`expPowerFisherScaleConst (Fintype.card ι) q / σ ^ 2`. -/
theorem neg_integral_hessScale_isoExpPower (μ : EuclideanSpace ℝ ι) {σ q : ℝ}
    (hσ : 0 < σ) (hq : 0 < q) :
    - ∫ x, ((Fintype.card ι : ℝ) - (q / 2) * (1 + q) * (‖x - μ‖ / σ) ^ q) / σ ^ 2
        ∂(expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) =
      expPowerFisherScaleConst (Fintype.card ι) q / σ ^ 2 := by
  have hprob : IsProbabilityMeasure
      (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q) :=
    isProbabilityMeasure_expPowerMeasure hq Matrix.PosDef.one 0
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦
      ((Fintype.card ι : ℝ) - (q / 2) * (1 + q) * (‖x - μ‖ / σ) ^ q) / σ ^ 2) := by
    fun_prop
  rw [integral_isoExpPower_map_smul_add μ hσ hq hmeas]
  have hcongr : (fun z : EuclideanSpace ℝ ι ↦
      ((Fintype.card ι : ℝ) - (q / 2) * (1 + q) * (‖(μ + σ • z) - μ‖ / σ) ^ q) / σ ^ 2) =
      fun z ↦ (Fintype.card ι : ℝ) / σ ^ 2 + (-(q * (1 + q) / (2 * σ ^ 2))) * ‖z‖ ^ q := by
    funext z
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ.le,
      mul_div_cancel_left₀ _ hσ.ne']
    ring
  rw [hcongr, integral_add (integrable_const _)
    ((integrable_norm_rpow_expPowerMeasure_zero_one hq (neg_card_lt_of_pos hq)).const_mul _),
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_norm_rpow_q_zero_one hq, expPowerFisherScaleConst]
  field_simp
  ring

/-- The location score of `expPowerMeasure μ ((σ ^ 2) • 1) q` has expectation `0`. -/
theorem integral_expPowerScoreLoc (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1)
    (μ : EuclideanSpace ℝ ι) {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) :
    ∫ x, expPowerScoreLoc e μ σ q x
      ∂(expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) = 0 := by
  rw [integral_isoExpPower_map_smul_add μ hσ hq (measurable_expPowerScoreLoc e μ σ q)]
  have hcongr : (fun z : EuclideanSpace ℝ ι ↦ expPowerScoreLoc e μ σ q (μ + σ • z)) =
      fun z ↦ (q / (2 * σ)) • (‖z‖ ^ (q - 1) •
        (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)) := by
    funext z
    rw [expPowerScoreLoc_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ.le,
      mul_div_cancel_left₀ _ hσ.ne', sphereDirection_smul_of_pos_vec e hσ z, smul_smul]
  have hd_lt : -(Fintype.card ι : ℝ) < q - 1 := by
    have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
    linarith
  rw [hcongr, integral_smul, integral_rpow_smul_coe_sphereDirection_zero_one e hq hd_lt, smul_zero]

private lemma integrable_expPowerScoreScale_smul_scoreLoc
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (μ : EuclideanSpace ℝ ι)
    {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      expPowerScoreScale (Fintype.card ι) μ σ q x • expPowerScoreLoc e μ σ q x)
      (expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦
      expPowerScoreScale (Fintype.card ι) μ σ q x • expPowerScoreLoc e μ σ q x) := by
    fun_prop
  rw [← map_smul_add_expPowerMeasure_zero_one hq hσ μ,
    integrable_map_measure hmeas.aestronglyMeasurable (by fun_prop)]
  have hae0 : ∀ᵐ z : EuclideanSpace ℝ ι ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q), z ≠ 0 :=
    ae_iff.mpr (by simp)
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have ha1 : -(Fintype.card ι : ℝ) < q - 1 := by linarith
  have ha2 : -(Fintype.card ι : ℝ) < 2 * q - 1 := by linarith
  have hint : Integrable (fun z : EuclideanSpace ℝ ι ↦
      (-(Fintype.card ι : ℝ) * q / (2 * σ ^ 2)) •
        (‖z‖ ^ (q - 1) • (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)) +
        (q ^ 2 / (4 * σ ^ 2)) •
        (‖z‖ ^ (2 * q - 1) • (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)))
      (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) :=
    (integrable_const_smul_rpow_coe_sphereDirection_zero_one e
      (-(Fintype.card ι : ℝ) * q / (2 * σ ^ 2)) hq ha1).add
      (integrable_const_smul_rpow_coe_sphereDirection_zero_one e
        (q ^ 2 / (4 * σ ^ 2)) hq ha2)
  exact hint.congr (hae0.mono fun z hz ↦
    (expPowerScoreScale_smul_scoreLoc_smul_add e μ hσ q hz).symm)

/-- The location and scale scores of `expPowerMeasure μ ((σ ^ 2) • 1) q` are orthogonal in
`L²`. -/
theorem integral_expPowerScoreLoc_mul_scoreScale
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (μ : EuclideanSpace ℝ ι)
    {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) :
    ∫ x, expPowerScoreScale (Fintype.card ι) μ σ q x • expPowerScoreLoc e μ σ q x
      ∂(expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) = 0 := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦
      expPowerScoreScale (Fintype.card ι) μ σ q x • expPowerScoreLoc e μ σ q x) := by
    fun_prop
  rw [integral_isoExpPower_map_smul_add μ hσ hq hmeas]
  have hae0 : ∀ᵐ z : EuclideanSpace ℝ ι ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q), z ≠ 0 :=
    ae_iff.mpr (by simp)
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have ha1 : -(Fintype.card ι : ℝ) < q - 1 := by linarith
  have ha2 : -(Fintype.card ι : ℝ) < 2 * q - 1 := by linarith
  rw [integral_congr_ae (hae0.mono fun z hz ↦
    expPowerScoreScale_smul_scoreLoc_smul_add e μ hσ q hz), integral_add]
  · rw [integral_smul, integral_smul,
      integral_rpow_smul_coe_sphereDirection_zero_one e hq ha1,
      integral_rpow_smul_coe_sphereDirection_zero_one e hq ha2,
      smul_zero, smul_zero, add_zero]
  · exact integrable_const_smul_rpow_coe_sphereDirection_zero_one e
      (-(Fintype.card ι : ℝ) * q / (2 * σ ^ 2)) hq ha1
  · exact integrable_const_smul_rpow_coe_sphereDirection_zero_one e
      (q ^ 2 / (4 * σ ^ 2)) hq ha2

private lemma integrable_inner_expPowerScoreLoc_sq
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (μ : EuclideanSpace ℝ ι)
    {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (hqd : 0 < ((Fintype.card ι : ℝ) - 2) / q + 2) (w : EuclideanSpace ℝ ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪w, expPowerScoreLoc e μ σ q x⟫_ℝ ^ 2)
      (expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ ⟪w, expPowerScoreLoc e μ σ q x⟫_ℝ ^ 2) := by
    fun_prop
  rw [← map_smul_add_expPowerMeasure_zero_one hq hσ μ,
    integrable_map_measure hmeas.aestronglyMeasurable (by fun_prop)]
  have hae0 : ∀ᵐ z : EuclideanSpace ℝ ι ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q), z ≠ 0 :=
    ae_iff.mpr (by simp)
  have ha2 : -(Fintype.card ι : ℝ) < 2 * q - 2 := by
    have hmul : 0 < (((Fintype.card ι : ℝ) - 2) / q + 2) * q := mul_pos hqd hq
    have heq : (((Fintype.card ι : ℝ) - 2) / q + 2) * q =
        (Fintype.card ι : ℝ) + (2 * q - 2) := by
      field_simp
      ring
    linarith
  refine ((integrable_norm_rpow_expPowerMeasure_zero_one hq ha2).const_mul
    ((q / (2 * σ)) ^ 2 * ‖w‖ ^ 2)).mono' (hmeas.comp (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [hae0] with z hz
  dsimp only [Function.comp_apply]
  rw [expPowerScoreLoc_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ.le,
    mul_div_cancel_left₀ _ hσ.ne', real_inner_smul_right, Real.norm_eq_abs, abs_sq]
  have hcs : ⟪w, (TauCeti.sphereDirection e (σ • z) : EuclideanSpace ℝ ι)⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← sq_abs]
    have habs : |⟪w, (TauCeti.sphereDirection e (σ • z) : EuclideanSpace ℝ ι)⟫_ℝ| ≤ ‖w‖ := by
      simpa [norm_eq_of_mem_sphere] using
        abs_real_inner_le_norm w (TauCeti.sphereDirection e (σ • z) : EuclideanSpace ℝ ι)
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hrpow : (‖z‖ ^ (q - 1)) ^ 2 = ‖z‖ ^ (2 * q - 2) := by
    rw [← Real.rpow_natCast (‖z‖ ^ (q - 1)) 2, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat]
    congr 1
    ring
  simp_rw [mul_pow, hrpow]
  calc
    (q / (2 * σ)) ^ 2 * ‖z‖ ^ (2 * q - 2) *
        ⟪w, (TauCeti.sphereDirection e (σ • z) : EuclideanSpace ℝ ι)⟫_ℝ ^ 2
      ≤ (q / (2 * σ)) ^ 2 * ‖z‖ ^ (2 * q - 2) * ‖w‖ ^ 2 := by
        gcongr
    _ = (q / (2 * σ)) ^ 2 * ‖w‖ ^ 2 * ‖z‖ ^ (2 * q - 2) := by ring

/-- Location Fisher information covariance formula: when `((d - 2) / q + 2) > 0`,
`∫ x, ⟪u, expPowerScoreLoc e μ σ q x⟫_ℝ * ⟪v, expPowerScoreLoc e μ σ q x⟫_ℝ ∂P =`
`(c_μ / σ ^ 2) * ⟪u, v⟫_ℝ`. -/
theorem integral_inner_expPowerScoreLoc
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (μ : EuclideanSpace ℝ ι)
    {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (hqd : 0 < ((Fintype.card ι : ℝ) - 2) / q + 2)
    (u v : EuclideanSpace ℝ ι) :
    ∫ x, ⟪u, expPowerScoreLoc e μ σ q x⟫_ℝ * ⟪v, expPowerScoreLoc e μ σ q x⟫_ℝ
        ∂(expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) =
      (expPowerFisherLocConst (Fintype.card ι) q / σ ^ 2) * ⟪u, v⟫_ℝ := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦
      ⟪u, expPowerScoreLoc e μ σ q x⟫_ℝ * ⟪v, expPowerScoreLoc e μ σ q x⟫_ℝ) := by
    fun_prop
  rw [integral_isoExpPower_map_smul_add μ hσ hq hmeas]
  have hae0 : ∀ᵐ z : EuclideanSpace ℝ ι ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q), z ≠ 0 :=
    ae_iff.mpr (by simp)
  have hcongr : (fun z : EuclideanSpace ℝ ι ↦
      ⟪u, expPowerScoreLoc e μ σ q (μ + σ • z)⟫_ℝ *
        ⟪v, expPowerScoreLoc e μ σ q (μ + σ • z)⟫_ℝ) =ᵐ[expPowerMeasure 0 (1 : Matrix ι ι ℝ) q]
      fun z ↦ (q / (2 * σ)) ^ 2 * (‖z‖ ^ (2 * q - 2) •
        (⟪u, (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)⟫_ℝ *
          ⟪v, (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)⟫_ℝ)) := by
    filter_upwards [hae0] with z hz
    rw [expPowerScoreLoc_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ.le,
      mul_div_cancel_left₀ _ hσ.ne', sphereDirection_smul_of_pos_vec e hσ z,
      real_inner_smul_right, real_inner_smul_right, smul_eq_mul]
    have hrpow : ‖z‖ ^ (q - 1) * ‖z‖ ^ (q - 1) = ‖z‖ ^ (2 * q - 2) := by
      rw [← Real.rpow_add (norm_pos_iff.mpr hz)]
      congr 1
      ring
    calc
      (q / (2 * σ) * ‖z‖ ^ (q - 1) * ⟪u, (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)⟫_ℝ) *
          (q / (2 * σ) * ‖z‖ ^ (q - 1) * ⟪v, (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)⟫_ℝ)
        = (q / (2 * σ)) ^ 2 * ((‖z‖ ^ (q - 1) * ‖z‖ ^ (q - 1)) *
            (⟪u, (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)⟫_ℝ *
              ⟪v, (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)⟫_ℝ)) := by ring
      _ = (q / (2 * σ)) ^ 2 * (‖z‖ ^ (2 * q - 2) *
            (⟪u, (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)⟫_ℝ *
              ⟪v, (TauCeti.sphereDirection e z : EuclideanSpace ℝ ι)⟫_ℝ)) := by rw [hrpow]
  have ha2 : -(Fintype.card ι : ℝ) < 2 * q - 2 := by
    have hmul : 0 < (((Fintype.card ι : ℝ) - 2) / q + 2) * q := mul_pos hqd hq
    have heq : (((Fintype.card ι : ℝ) - 2) / q + 2) * q =
        (Fintype.card ι : ℝ) + (2 * q - 2) := by
      field_simp
      ring
    linarith
  have hm_h : Measurable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      ⟪u, (ω : EuclideanSpace ℝ ι)⟫_ℝ * ⟪v, (ω : EuclideanSpace ℝ ι)⟫_ℝ) := by
    fun_prop
  have hC : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ‖⟪u, (ω : EuclideanSpace ℝ ι)⟫_ℝ * ⟪v, (ω : EuclideanSpace ℝ ι)⟫_ℝ‖ ≤ ‖u‖ * ‖v‖ :=
    fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |⟪u, (ω : EuclideanSpace ℝ ι)⟫_ℝ| ≤ ‖u‖ := by
        simpa [norm_eq_of_mem_sphere ω] using abs_real_inner_le_norm u (ω : EuclideanSpace ℝ ι)
      have h2 : |⟪v, (ω : EuclideanSpace ℝ ι)⟫_ℝ| ≤ ‖v‖ := by
        simpa [norm_eq_of_mem_sphere ω] using abs_real_inner_le_norm v (ω : EuclideanSpace ℝ ι)
      exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg u)
  rw [integral_congr_ae hcongr, integral_const_mul,
    integral_rpow_smul_sphereDirection_zero_one e hq ha2 _ hm_h hC, smul_eq_mul,
    integral_norm_rpow_expPowerMeasure_zero_one hq ha2]
  have hsphere : ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      ⟪u, (ω : EuclideanSpace ℝ ι)⟫_ℝ * ⟪v, (ω : EuclideanSpace ℝ ι)⟫_ℝ
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) =
      ⟪u, v⟫_ℝ / (Fintype.card ι : ℝ) := by
    simp [finrank_euclideanSpace]
  rw [hsphere, expPowerFisherLocConst]
  have h2pow : (2 : ℝ) ^ ((2 * q - 2) / q) = 4 * (2 : ℝ) ^ (-(2 : ℝ) / q) := by
    have hsplit : (2 * q - 2) / q = 2 + -(2 : ℝ) / q := by
      field_simp
      ring
    rw [hsplit, Real.rpow_add two_pos]
    norm_num
  have harg : ((Fintype.card ι : ℝ) + (2 * q - 2)) / q =
      ((Fintype.card ι : ℝ) - 2) / q + 2 := by
    field_simp
    ring
  rw [h2pow, harg]
  ring

/-- Coordinate Fisher information matrix entries for the location parameter:
`∫ x, expPowerScoreLoc e μ σ q x i * expPowerScoreLoc e μ σ q x j ∂P =`
`if i = j then c_μ / σ ^ 2 else 0`. -/
theorem integral_eval_expPowerScoreLoc
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (μ : EuclideanSpace ℝ ι)
    {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (hqd : 0 < ((Fintype.card ι : ℝ) - 2) / q + 2) :
    ∀ i j : ι,
      ∫ x, (expPowerScoreLoc e μ σ q x i) * (expPowerScoreLoc e μ σ q x j)
          ∂(expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) =
        if i = j then expPowerFisherLocConst (Fintype.card ι) q / σ ^ 2 else 0 := by
  intro i j
  have hinner : ∀ x : EuclideanSpace ℝ ι,
      expPowerScoreLoc e μ σ q x i * expPowerScoreLoc e μ σ q x j =
        ⟪EuclideanSpace.single i (1 : ℝ), expPowerScoreLoc e μ σ q x⟫_ℝ *
          ⟪EuclideanSpace.single j (1 : ℝ), expPowerScoreLoc e μ σ q x⟫_ℝ := fun x ↦ by
    simp [EuclideanSpace.inner_single_left]
  simp_rw [hinner]
  rw [integral_inner_expPowerScoreLoc e μ hσ hq hqd]
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply]

end ScoreIntegrals

end ScoreAndFisherMatrix

/-! ### Fisher–Rao Metric and Poincaré Upper Half-Space Geometry -/

section FisherRaoGeometry

variable {ι : Type*} [Fintype ι]

/-- Fisher–Rao Riemannian inner product at scale `σ` on tangent vectors
`u v : EuclideanSpace ℝ ι × ℝ` for the `d`-dimensional isotropic exponential power family with
shape `q`. -/
def expPowerFisherInner (d : ℕ) (q σ : ℝ) (u v : EuclideanSpace ℝ ι × ℝ) : ℝ :=
  (expPowerFisherLocConst d q * ⟪u.1, v.1⟫_ℝ + expPowerFisherScaleConst d q * (u.2 * v.2)) /
    σ ^ 2

/-- Fisher–Rao Riemannian squared norm at scale `σ` on tangent vectors `v : EuclideanSpace ℝ ι × ℝ`
for the `d`-dimensional isotropic exponential power family with shape `q`. -/
def expPowerFisherNormSq (d : ℕ) (q σ : ℝ) (v : EuclideanSpace ℝ ι × ℝ) : ℝ :=
  (expPowerFisherLocConst d q * ‖v.1‖ ^ 2 + expPowerFisherScaleConst d q * v.2 ^ 2) / σ ^ 2

/-- Definitional expansion of `expPowerFisherInner`. -/
theorem expPowerFisherInner_def (d : ℕ) (q σ : ℝ) (u v : EuclideanSpace ℝ ι × ℝ) :
    expPowerFisherInner d q σ u v =
      (expPowerFisherLocConst d q * ⟪u.1, v.1⟫_ℝ + expPowerFisherScaleConst d q * (u.2 * v.2)) /
        σ ^ 2 :=
  rfl

/-- Definitional expansion of `expPowerFisherNormSq`. -/
theorem expPowerFisherNormSq_def (d : ℕ) (q σ : ℝ) (v : EuclideanSpace ℝ ι × ℝ) :
    expPowerFisherNormSq d q σ v =
      (expPowerFisherLocConst d q * ‖v.1‖ ^ 2 + expPowerFisherScaleConst d q * v.2 ^ 2) /
        σ ^ 2 :=
  rfl

/-- The Fisher–Rao squared norm equals the diagonal evaluation of `expPowerFisherInner`. -/
theorem expPowerFisherNormSq_eq_inner (d : ℕ) (q σ : ℝ) (v : EuclideanSpace ℝ ι × ℝ) :
    expPowerFisherNormSq d q σ v = expPowerFisherInner d q σ v v := by
  simp only [expPowerFisherNormSq, expPowerFisherInner, real_inner_self_eq_norm_sq, sq]

/-- The Fisher–Rao squared norm is nonnegative whenever both Fisher constants are nonnegative. -/
theorem expPowerFisherNormSq_nonneg {d : ℕ} {q : ℝ} (σ : ℝ)
    (hμc : 0 ≤ expPowerFisherLocConst d q) (hσc : 0 ≤ expPowerFisherScaleConst d q)
    (v : EuclideanSpace ℝ ι × ℝ) :
    0 ≤ expPowerFisherNormSq d q σ v := by
  rw [expPowerFisherNormSq]
  positivity

/-- The Fisher–Rao squared norm is strictly positive on nonzero tangent vectors when `σ ≠ 0` and
both Fisher constants are strictly positive. -/
theorem expPowerFisherNormSq_pos {d : ℕ} {q σ : ℝ} (hσ : σ ≠ 0)
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    {v : EuclideanSpace ℝ ι × ℝ} (hv : v ≠ 0) :
    0 < expPowerFisherNormSq d q σ v := by
  rw [expPowerFisherNormSq]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  refine div_pos ?_ hσ2
  rcases eq_or_ne v.1 0 with hv1 | hv1
  · have hv2 : v.2 ≠ 0 := fun h ↦ hv (Prod.ext hv1 h)
    have h1 : 0 ≤ expPowerFisherLocConst d q * ‖v.1‖ ^ 2 := by positivity
    have h2 : 0 < expPowerFisherScaleConst d q * v.2 ^ 2 := mul_pos hσc (sq_pos_of_ne_zero hv2)
    linarith
  · have h1 : 0 < expPowerFisherLocConst d q * ‖v.1‖ ^ 2 :=
      mul_pos hμc (sq_pos_of_pos (norm_pos_iff.mpr hv1))
    have h2 : 0 ≤ expPowerFisherScaleConst d q * v.2 ^ 2 := by positivity
    linarith

/-- Covariance of directional scores `⟪u.1, s_μ⟫ + u.2 * s_σ` equals `expPowerFisherInner`. -/
theorem integral_directionalScore_mul_eq_expPowerFisherInner [DecidableEq ι] [Nonempty ι]
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (μ : EuclideanSpace ℝ ι)
    {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (hqd : 0 < ((Fintype.card ι : ℝ) - 2) / q + 2)
    (u v : EuclideanSpace ℝ ι × ℝ) :
    ∫ x, (⟪u.1, expPowerScoreLoc e μ σ q x⟫_ℝ +
          u.2 * expPowerScoreScale (Fintype.card ι) μ σ q x) *
        (⟪v.1, expPowerScoreLoc e μ σ q x⟫_ℝ +
          v.2 * expPowerScoreScale (Fintype.card ι) μ σ q x)
        ∂(expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) =
      expPowerFisherInner (Fintype.card ι) q σ u v := by
  have hint_prod : ∀ w : EuclideanSpace ℝ ι,
      Integrable (fun x : EuclideanSpace ℝ ι ↦
        expPowerScoreScale (Fintype.card ι) μ σ q x * ⟪w, expPowerScoreLoc e μ σ q x⟫_ℝ)
        (expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) := fun w ↦ by
    have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦
        expPowerScoreScale (Fintype.card ι) μ σ q x * ⟪w, expPowerScoreLoc e μ σ q x⟫_ℝ) := by
      fun_prop
    refine ((integrable_expPowerScoreScale_sq μ hσ hq).add
      (integrable_inner_expPowerScoreLoc_sq e μ hσ hq hqd w)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|expPowerScoreScale (Fintype.card ι) μ σ q x| -
      |⟪w, expPowerScoreLoc e μ σ q x⟫_ℝ|),
      abs_mul (expPowerScoreScale (Fintype.card ι) μ σ q x) ⟪w, expPowerScoreLoc e μ σ q x⟫_ℝ,
      sq_abs (expPowerScoreScale (Fintype.card ι) μ σ q x),
      sq_abs ⟪w, expPowerScoreLoc e μ σ q x⟫_ℝ]
  have hint_inner_mul : Integrable (fun x : EuclideanSpace ℝ ι ↦
      ⟪u.1, expPowerScoreLoc e μ σ q x⟫_ℝ * ⟪v.1, expPowerScoreLoc e μ σ q x⟫_ℝ)
      (expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) := by
    have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦
        ⟪u.1, expPowerScoreLoc e μ σ q x⟫_ℝ * ⟪v.1, expPowerScoreLoc e μ σ q x⟫_ℝ) := by
      fun_prop
    refine ((integrable_inner_expPowerScoreLoc_sq e μ hσ hq hqd u.1).add
      (integrable_inner_expPowerScoreLoc_sq e μ hσ hq hqd v.1)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|⟪u.1, expPowerScoreLoc e μ σ q x⟫_ℝ| -
      |⟪v.1, expPowerScoreLoc e μ σ q x⟫_ℝ|),
      abs_mul ⟪u.1, expPowerScoreLoc e μ σ q x⟫_ℝ ⟪v.1, expPowerScoreLoc e μ σ q x⟫_ℝ,
      sq_abs ⟪u.1, expPowerScoreLoc e μ σ q x⟫_ℝ,
      sq_abs ⟪v.1, expPowerScoreLoc e μ σ q x⟫_ℝ]
  have hcross : ∀ w : EuclideanSpace ℝ ι,
      ∫ x, expPowerScoreScale (Fintype.card ι) μ σ q x *
        ⟪w, expPowerScoreLoc e μ σ q x⟫_ℝ
        ∂(expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) = 0 := fun w ↦ by
    have hinner : ∀ x : EuclideanSpace ℝ ι,
        expPowerScoreScale (Fintype.card ι) μ σ q x * ⟪w, expPowerScoreLoc e μ σ q x⟫_ℝ =
          ⟪w, expPowerScoreScale (Fintype.card ι) μ σ q x • expPowerScoreLoc e μ σ q x⟫_ℝ :=
      fun x ↦ (real_inner_smul_right w _ _).symm
    simp_rw [hinner]
    rw [integral_inner (integrable_expPowerScoreScale_smul_scoreLoc e μ hσ hq),
      integral_expPowerScoreLoc_mul_scoreScale e μ hσ hq, inner_zero_right]
  have hexp : (fun x : EuclideanSpace ℝ ι ↦
      (⟪u.1, expPowerScoreLoc e μ σ q x⟫_ℝ +
        u.2 * expPowerScoreScale (Fintype.card ι) μ σ q x) *
      (⟪v.1, expPowerScoreLoc e μ σ q x⟫_ℝ +
        v.2 * expPowerScoreScale (Fintype.card ι) μ σ q x)) =
      fun x ↦ ((⟪u.1, expPowerScoreLoc e μ σ q x⟫_ℝ * ⟪v.1, expPowerScoreLoc e μ σ q x⟫_ℝ +
        u.2 * (expPowerScoreScale (Fintype.card ι) μ σ q x *
          ⟪v.1, expPowerScoreLoc e μ σ q x⟫_ℝ)) +
        v.2 * (expPowerScoreScale (Fintype.card ι) μ σ q x *
          ⟪u.1, expPowerScoreLoc e μ σ q x⟫_ℝ)) +
        (u.2 * v.2) * expPowerScoreScale (Fintype.card ι) μ σ q x ^ 2 := by
    funext x
    ring
  rw [hexp, integral_add, integral_add, integral_add]
  · rw [integral_const_mul, integral_const_mul, integral_const_mul,
      integral_inner_expPowerScoreLoc e μ hσ hq hqd u.1 v.1,
      hcross v.1, hcross u.1, integral_expPowerScoreScale_sq μ hσ hq, expPowerFisherInner]
    ring
  · exact hint_inner_mul
  · exact (hint_prod v.1).const_mul _
  · exact hint_inner_mul.add ((hint_prod v.1).const_mul _)
  · exact (hint_prod u.1).const_mul _
  · exact (hint_inner_mul.add ((hint_prod v.1).const_mul _)).add ((hint_prod u.1).const_mul _)
  · exact (integrable_expPowerScoreScale_sq μ hσ hq).const_mul _

/-- Embedding `(μ, σ) ↦ (μ, √(c_σ / c_μ) * σ)` of the isotropic exponential power location–scale
half-space into `TauCeti.UpperHalfSpace (EuclideanSpace ℝ ι)`. -/
def expPowerToUpperHalfSpace (d : ℕ) (q : ℝ) (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    (hσ : 0 < σ) (hμc : 0 < expPowerFisherLocConst d q)
    (hσc : 0 < expPowerFisherScaleConst d q) :
    TauCeti.UpperHalfSpace (EuclideanSpace ℝ ι) :=
  TauCeti.UpperHalfSpace.mk
    (WithLp.toLp 2 (μ, √(expPowerFisherScaleConst d q / expPowerFisherLocConst d q) * σ))
    (by
      change 0 < √(expPowerFisherScaleConst d q / expPowerFisherLocConst d q) * σ
      exact mul_pos (Real.sqrt_pos.mpr (div_pos hσc hμc)) hσ)

/-- Definitional expansion of `expPowerToUpperHalfSpace`. -/
theorem expPowerToUpperHalfSpace_def (d : ℕ) (q : ℝ) (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    (hσ : 0 < σ) (hμc : 0 < expPowerFisherLocConst d q)
    (hσc : 0 < expPowerFisherScaleConst d q) :
    expPowerToUpperHalfSpace d q μ σ hσ hμc hσc =
      TauCeti.UpperHalfSpace.mk
        (WithLp.toLp 2 (μ, √(expPowerFisherScaleConst d q / expPowerFisherLocConst d q) * σ))
        (mul_pos (Real.sqrt_pos.mpr (div_pos hσc hμc)) hσ) :=
  rfl

/-- Horizontal coordinate of `expPowerToUpperHalfSpace d q μ σ hσ hμc hσc` is `μ`. -/
@[simp]
theorem fst_coe_expPowerToUpperHalfSpace (d : ℕ) (q : ℝ) (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    (hσ : 0 < σ) (hμc : 0 < expPowerFisherLocConst d q)
    (hσc : 0 < expPowerFisherScaleConst d q) :
    ((expPowerToUpperHalfSpace d q μ σ hσ hμc hσc :
      TauCeti.UpperHalfSpace (EuclideanSpace ℝ ι)) :
      WithLp 2 (EuclideanSpace ℝ ι × ℝ)).fst = μ := by
  simp [expPowerToUpperHalfSpace]

/-- Hyperbolic height of `expPowerToUpperHalfSpace d q μ σ hσ hμc hσc` is `√(c_σ / c_μ) * σ`. -/
@[simp]
theorem height_expPowerToUpperHalfSpace (d : ℕ) (q : ℝ) (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    (hσ : 0 < σ) (hμc : 0 < expPowerFisherLocConst d q)
    (hσc : 0 < expPowerFisherScaleConst d q) :
    TauCeti.UpperHalfSpace.height (expPowerToUpperHalfSpace d q μ σ hσ hμc hσc) =
      √(expPowerFisherScaleConst d q / expPowerFisherLocConst d q) * σ := by
  simp [expPowerToUpperHalfSpace]

/-- Infinitesimal Fisher–Rao / hyperbolic metric equivalence: pushing tangent vectors forward by
`(v₁, v₂) ↦ (v₁, √(c_σ / c_μ) * v₂)` identifies `expPowerFisherInner d q σ u v` with
`c_σ` times the upper half-space metric at `expPowerToUpperHalfSpace d q μ σ hσ hμc hσc`. -/
theorem expPowerFisherInner_eq_upperHalfSpace_inner
    (d : ℕ) (q : ℝ) (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    (hσ : 0 < σ) (hμc : 0 < expPowerFisherLocConst d q)
    (hσc : 0 < expPowerFisherScaleConst d q) (u v : EuclideanSpace ℝ ι × ℝ) :
    let p := expPowerToUpperHalfSpace d q μ σ hσ hμc hσc
    let c := √(expPowerFisherScaleConst d q / expPowerFisherLocConst d q)
    expPowerFisherInner d q σ u v =
      expPowerFisherScaleConst d q *
        (⟪WithLp.toLp 2 (u.1, c * u.2), WithLp.toLp 2 (v.1, c * v.2)⟫_ℝ /
          TauCeti.UpperHalfSpace.height p ^ 2) := by
  intro p c
  have hinner : ⟪WithLp.toLp 2 (u.1, c * u.2), WithLp.toLp 2 (v.1, c * v.2)⟫_ℝ =
      ⟪u.1, v.1⟫_ℝ + c ^ 2 * (u.2 * v.2) := by
    rw [WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hinner, height_expPowerToUpperHalfSpace]
  dsimp only [c]
  rw [mul_pow, Real.sq_sqrt (div_nonneg hσc.le hμc.le), expPowerFisherInner]
  field_simp [hμc.ne', hσc.ne', hσ.ne']

/-- Closed-form Fisher–Rao geodesic distance between isotropic exponential power distributions
`expPowerMeasure μ₀ ((σ₀ ^ 2) • 1) q` and `expPowerMeasure μ₁ ((σ₁ ^ 2) • 1) q`. -/
def expPowerFisherRaoDist (d : ℕ) (q : ℝ) (μ₀ : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    (μ₁ : EuclideanSpace ℝ ι) (σ₁ : ℝ) : ℝ :=
  √(expPowerFisherScaleConst d q) *
    Real.arcosh (1 + (expPowerFisherLocConst d q * ‖μ₁ - μ₀‖ ^ 2 +
      expPowerFisherScaleConst d q * |σ₁ - σ₀| ^ 2) /
      (2 * expPowerFisherScaleConst d q * σ₀ * σ₁))

/-- Definitional expansion of `expPowerFisherRaoDist`. -/
theorem expPowerFisherRaoDist_def (d : ℕ) (q : ℝ) (μ₀ : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    (μ₁ : EuclideanSpace ℝ ι) (σ₁ : ℝ) :
    expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁ =
      √(expPowerFisherScaleConst d q) *
        Real.arcosh (1 + (expPowerFisherLocConst d q * ‖μ₁ - μ₀‖ ^ 2 +
          expPowerFisherScaleConst d q * |σ₁ - σ₀| ^ 2) /
          (2 * expPowerFisherScaleConst d q * σ₀ * σ₁)) :=
  rfl

/-- **Poincaré upper half-space isometry (up to `√c_σ`)**: the Fisher–Rao distance
`expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁` equals `√(expPowerFisherScaleConst d q)` times the
hyperbolic distance in `TauCeti.UpperHalfSpace (EuclideanSpace ℝ ι)` between the images under
`expPowerToUpperHalfSpace`. -/
theorem expPowerFisherRaoDist_eq_upperHalfSpace_dist
    (d : ℕ) (q : ℝ) (μ₀ : EuclideanSpace ℝ ι) (σ₀ : ℝ) (μ₁ : EuclideanSpace ℝ ι) (σ₁ : ℝ)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q) :
    let _ : MetricSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ ι)) :=
      TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ ι × ℝ))
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ ι))
    expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁ =
      √(expPowerFisherScaleConst d q) *
        dist (expPowerToUpperHalfSpace d q μ₀ σ₀ hσ₀ hμc hσc)
          (expPowerToUpperHalfSpace d q μ₁ σ₁ hσ₁ hμc hσc) := by
  let _ : MetricSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ ι)) :=
    TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ ι × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ ι))
  dsimp only
  rw [PaperLib.Hyperbolic.UpperHalfSpace.dist_eq_arcosh, expPowerFisherRaoDist,
    fst_coe_expPowerToUpperHalfSpace, fst_coe_expPowerToUpperHalfSpace,
    height_expPowerToUpperHalfSpace, height_expPowerToUpperHalfSpace]
  congr 2
  set c := √(expPowerFisherScaleConst d q / expPowerFisherLocConst d q)
  have hc2 : c ^ 2 = expPowerFisherScaleConst d q / expPowerFisherLocConst d q :=
    Real.sq_sqrt (div_nonneg hσc.le hμc.le)
  have hnorm : ‖μ₀ - μ₁‖ ^ 2 = ‖μ₁ - μ₀‖ ^ 2 := by rw [norm_sub_rev]
  have hht : (c * σ₀ - c * σ₁) ^ 2 =
      (expPowerFisherScaleConst d q / expPowerFisherLocConst d q) * |σ₁ - σ₀| ^ 2 := by
    calc
      (c * σ₀ - c * σ₁) ^ 2 = c ^ 2 * (σ₁ - σ₀) ^ 2 := by ring
      _ = (expPowerFisherScaleConst d q / expPowerFisherLocConst d q) * |σ₁ - σ₀| ^ 2 := by
          rw [hc2, sq_abs]
  have hden : 2 * (c * σ₀) * (c * σ₁) =
      2 * (expPowerFisherScaleConst d q / expPowerFisherLocConst d q) * σ₀ * σ₁ := by
    calc
      2 * (c * σ₀) * (c * σ₁) = 2 * c ^ 2 * σ₀ * σ₁ := by ring
      _ = 2 * (expPowerFisherScaleConst d q / expPowerFisherLocConst d q) * σ₀ * σ₁ := by
          rw [hc2]
  rw [hnorm, hht, hden]
  congr 1
  field_simp [hμc.ne', hσc.ne', hσ₀.ne', hσ₁.ne']

/-- **Gaussian Fisher–Rao distance formula**: at shape `q = 2` and positive dimension `d`,
`expPowerFisherRaoDist d 2 μ₀ σ₀ μ₁ σ₁` specializes to
`√(2 * d) * arcosh (1 + (‖μ₁ - μ₀‖ ^ 2 + 2 * d * |σ₁ - σ₀| ^ 2) / (4 * d * σ₀ * σ₁))`. -/
theorem expPowerFisherRaoDist_two {d : ℕ} (hd : 0 < d) (μ₀ : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    (μ₁ : EuclideanSpace ℝ ι) (σ₁ : ℝ) :
    expPowerFisherRaoDist d 2 μ₀ σ₀ μ₁ σ₁ =
      √(2 * (d : ℝ)) *
        Real.arcosh (1 + (‖μ₁ - μ₀‖ ^ 2 + 2 * (d : ℝ) * |σ₁ - σ₀| ^ 2) /
          (4 * (d : ℝ) * σ₀ * σ₁)) := by
  rw [expPowerFisherRaoDist, expPowerFisherLocConst_two hd, expPowerFisherScaleConst_two, one_mul]
  congr 3
  ring

end FisherRaoGeometry

/-! ### Concrete `Fin 2` and `Fin 1` Examples -/

section Witnesses

/-- Non-Gaussian `Fin 2` witness (`q = 3`): both Fisher information constants are strictly positive,
`expPowerFisherNormSq 2 3 σ` is strictly positive on nonzero tangent vectors, and the upper
half-space distance identity holds. -/
theorem expPowerFisher_fin_two_witness {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (μ₀ μ₁ : EuclideanSpace ℝ (Fin 2)) :
    let hμc := expPowerFisherLocConst_pos_of_two_le (d := 2) (q := 3) le_rfl (by norm_num)
    let hσc := expPowerFisherScaleConst_pos (d := 2) (q := 3) (by norm_num) (by norm_num)
    let _ : MetricSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :=
      TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
    0 < expPowerFisherNormSq 2 3 σ₀ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), 1) ∧
      expPowerFisherRaoDist 2 3 μ₀ σ₀ μ₁ σ₁ =
        √6 * dist (expPowerToUpperHalfSpace 2 3 μ₀ σ₀ hσ₀ hμc hσc)
          (expPowerToUpperHalfSpace 2 3 μ₁ σ₁ hσ₁ hμc hσc) := by
  intro hμc hσc _
  refine ⟨expPowerFisherNormSq_pos hσ₀.ne' hμc hσc (by simp), ?_⟩
  have h := expPowerFisherRaoDist_eq_upperHalfSpace_dist 2 3 μ₀ σ₀ μ₁ σ₁ hσ₀ hσ₁ hμc hσc
  rwa [expPowerFisherScaleConst, show (3 : ℝ) * (2 : ℕ) = 6 by norm_num] at h

/-- One-dimensional regularity threshold witness: `expPowerFisherLocConst 1 1 = 1 / 4` (Laplace),
whereas as `q → (1 / 2)⁺` the location Fisher constant diverges to `+∞`. -/
theorem expPowerFisherLocConst_fin_one_threshold_witness :
    expPowerFisherLocConst 1 1 = 1 / 4 ∧
      Filter.Tendsto (fun q : ℝ ↦ expPowerFisherLocConst 1 q)
        (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) Filter.atTop := by
  refine ⟨?_, tendsto_expPowerFisherLocConst_one_atTop⟩
  rw [expPowerFisherLocConst_one]
  norm_num

end Witnesses

end ProbabilityTheory
