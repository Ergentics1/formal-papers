/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity
public import TauCeti.Probability.Distributions.AsymmetricLaplace.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Sums
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Two-Sided Exponential Family: Densities and Moments

This module develops the one-parameter and two-parameter two-sided exponential probability laws
`X_{a, b} = a (E - 1) - b (E' - 1)` for independent unit-rate exponential random variables `E` and
`E'`, together with the unit-`L₁` normalized family `bar E_t = μ_t⁻¹ (E - 1 - t (E' - 1))` for
`t ∈ [0, 1]`.

## Main declarations

- **Two-sided exponential density and law**:
  `ProbabilityTheory.twoSidedExpPDFReal`, `ProbabilityTheory.twoSidedExpPDF`,
  `ProbabilityTheory.twoSidedExpMeasure`, `ProbabilityTheory.IndepFun.hasLaw_twoSidedExpMeasure`,
  `ProbabilityTheory.twoSidedExpMeasure_eq_asymmetricLaplaceMeasure`,
  `ProbabilityTheory.twoSidedExpMeasure_self`, `ProbabilityTheory.twoSidedExpMeasure_zero_right`,
  `ProbabilityTheory.twoSidedExpMeasure_eq_withDensity`,
  `ProbabilityTheory.hasPDF_of_hasLaw_twoSidedExpMeasure`,
  `ProbabilityTheory.isCenteredDensity_twoSidedExpPDFReal`,
  `ProbabilityTheory.isLogConcaveDensity_twoSidedExpPDFReal`.
- **Tail, `L₁` norm, and parameter bijection**:
  `ProbabilityTheory.measureReal_Ioi_twoSidedExpMeasure`,
  `ProbabilityTheory.integral_abs_twoSidedExpMeasure`,
  `ProbabilityTheory.integral_id_twoSidedExpMeasure`,
  `ProbabilityTheory.strictMonoOn_exp_div_one_add`, `ProbabilityTheory.bijOn_exp_div_one_add`.
- **Unit-`L₁` normalized family and `L_p` moments**:
  `ProbabilityTheory.twoSidedExpNormFactor`, `ProbabilityTheory.normTwoSidedExpMeasure`,
  `ProbabilityTheory.normTwoSidedExpAbsPDFReal`, `ProbabilityTheory.measureLpNorm`,
  `ProbabilityTheory.expLpConst`, `ProbabilityTheory.measureLpNorm_normTwoSidedExpMeasure_one`,
  `ProbabilityTheory.continuousOn_integral_abs_rpow_normTwoSidedExpMeasure`,
  `ProbabilityTheory.integral_abs_rpow_twoSidedExpMeasure_one`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Two-Sided Exponential Density -/

/-- Real-valued probability density `g_{a,b}` of `X_{a,b} = a (E - 1) - b (E' - 1)` for
parameters `a, b ≥ 0` with `a + b > 0`, vanishing outside the valid parameter domain and on empty
branches when `a = 0` or `b = 0`. -/
def twoSidedExpPDFReal (a b x : ℝ) : ℝ :=
  if 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b then
    if -(a - b) ≤ x then
      if 0 < a then (a + b)⁻¹ * Real.exp (-(x + a - b) / a) else 0
    else
      if 0 < b then (a + b)⁻¹ * Real.exp ((x + a - b) / b) else 0
  else 0

/-- `ℝ≥0∞`-valued density of the two-sided exponential law. -/
def twoSidedExpPDF (a b x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (twoSidedExpPDFReal a b x)

/-- Coercion relation between `twoSidedExpPDF` and `twoSidedExpPDFReal`. -/
theorem twoSidedExpPDF_eq_ofReal (a b x : ℝ) :
    twoSidedExpPDF a b x = ENNReal.ofReal (twoSidedExpPDFReal a b x) := rfl

/-- When `a < 0`, `twoSidedExpPDFReal a b x` vanishes. -/
@[simp]
theorem twoSidedExpPDFReal_of_neg_left {a : ℝ} (ha : a < 0) (b x : ℝ) :
    twoSidedExpPDFReal a b x = 0 := by
  rw [twoSidedExpPDFReal, ite_eq_right (fun h ↦ (not_le.mpr ha) h.1)]

/-- When `b < 0`, `twoSidedExpPDFReal a b x` vanishes. -/
@[simp]
theorem twoSidedExpPDFReal_of_neg_right {b : ℝ} (hb : b < 0) (a x : ℝ) :
    twoSidedExpPDFReal a b x = 0 := by
  rw [twoSidedExpPDFReal, ite_eq_right (fun h ↦ (not_le.mpr hb) h.2.1)]

/-- At `a = 0, b = 0`, `twoSidedExpPDFReal 0 0 x` vanishes. -/
@[simp]
theorem twoSidedExpPDFReal_zero_zero (x : ℝ) :
    twoSidedExpPDFReal 0 0 x = 0 := by
  simp [twoSidedExpPDFReal]

/-- Upper branch `-(a - b) ≤ x` of `twoSidedExpPDFReal` when `0 < a` and `0 ≤ b`. -/
theorem twoSidedExpPDFReal_of_le {a b x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hx : -(a - b) ≤ x) :
    twoSidedExpPDFReal a b x = (a + b)⁻¹ * Real.exp (-(x + a - b) / a) := by
  rw [twoSidedExpPDFReal, ite_eq_left ⟨ha.le, hb, add_pos_of_pos_of_nonneg ha hb⟩,
    ite_eq_left hx, ite_eq_left ha]

/-- Lower branch `x < -(a - b)` of `twoSidedExpPDFReal` when `0 ≤ a` and `0 < b`. -/
theorem twoSidedExpPDFReal_of_lt {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hx : x < -(a - b)) :
    twoSidedExpPDFReal a b x = (a + b)⁻¹ * Real.exp ((x + a - b) / b) := by
  rw [twoSidedExpPDFReal, ite_eq_left ⟨ha, hb.le, add_pos_of_nonneg_of_pos ha hb⟩,
    ite_eq_right (not_le.mpr hx), ite_eq_left hb]

/-- Empty lower branch `x < -a` of `twoSidedExpPDFReal a 0 x` for `0 < a`. -/
@[simp]
theorem twoSidedExpPDFReal_zero_right_of_lt {a x : ℝ} (ha : 0 < a) (hx : x < -a) :
    twoSidedExpPDFReal a 0 x = 0 := by
  have hx' : ¬ (-(a - 0) ≤ x) := by linarith
  rw [twoSidedExpPDFReal, ite_eq_left ⟨ha.le, le_rfl, by linarith⟩, ite_eq_right hx']
  simp

/-- Empty upper branch `b ≤ x` of `twoSidedExpPDFReal 0 b x` for `0 < b`. -/
@[simp]
theorem twoSidedExpPDFReal_zero_left_of_le {b x : ℝ} (hb : 0 < b) (hx : b ≤ x) :
    twoSidedExpPDFReal 0 b x = 0 := by
  have hx' : -(0 - b) ≤ x := by linarith
  rw [twoSidedExpPDFReal, ite_eq_left ⟨le_rfl, hb.le, by linarith⟩, ite_eq_left hx']
  simp

/-- Pointwise nonnegativity of `twoSidedExpPDFReal`. -/
@[simp]
theorem twoSidedExpPDFReal_nonneg (a b x : ℝ) : 0 ≤ twoSidedExpPDFReal a b x := by
  rw [twoSidedExpPDFReal]
  split_ifs with h1 h2 h3
  · exact mul_nonneg (inv_nonneg.mpr h1.2.2.le) (Real.exp_pos _).le
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr h1.2.2.le) (Real.exp_pos _).le
  · exact le_rfl
  · exact le_rfl

/-- `ENNReal.toReal` of `twoSidedExpPDF` recovers `twoSidedExpPDFReal`. -/
@[simp]
theorem toReal_twoSidedExpPDF (a b x : ℝ) :
    (twoSidedExpPDF a b x).toReal = twoSidedExpPDFReal a b x :=
  ENNReal.toReal_ofReal (twoSidedExpPDFReal_nonneg a b x)

/-- Measurability of `twoSidedExpPDFReal a b`. -/
@[fun_prop]
theorem measurable_twoSidedExpPDFReal (a b : ℝ) :
    Measurable (twoSidedExpPDFReal a b) := by
  unfold twoSidedExpPDFReal
  split_ifs
  · exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)
  · exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  · exact Measurable.ite measurableSet_Ici measurable_const (by fun_prop)
  · exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  · exact measurable_const

/-- Measurability of `twoSidedExpPDF a b`. -/
@[fun_prop]
theorem measurable_twoSidedExpPDF (a b : ℝ) :
    Measurable (twoSidedExpPDF a b) :=
  (measurable_twoSidedExpPDFReal a b).ennreal_ofReal

private lemma twoSidedExpPDFReal_eq_mul_exp_of_le {a b x : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hx : -(a - b) ≤ x) :
    twoSidedExpPDFReal a b x =
      (a + b)⁻¹ * Real.exp ((b - a) / a) * Real.exp (-a⁻¹ * x) := by
  rw [twoSidedExpPDFReal_of_le ha hb hx, mul_assoc, ← Real.exp_add]
  congr 2
  have ha0 : a ≠ 0 := ha.ne'
  field_simp
  ring

private lemma twoSidedExpPDFReal_eq_mul_exp_of_lt {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hx : x < -(a - b)) :
    twoSidedExpPDFReal a b x =
      (a + b)⁻¹ * Real.exp ((a - b) / b) * Real.exp (b⁻¹ * x) := by
  rw [twoSidedExpPDFReal_of_lt ha hb hx, mul_assoc, ← Real.exp_add]
  congr 2
  have hb0 : b ≠ 0 := hb.ne'
  field_simp
  ring

/-- Lebesgue integrability of `twoSidedExpPDFReal a b` for all `a, b : ℝ`. -/
theorem integrable_twoSidedExpPDFReal (a b : ℝ) :
    Integrable (twoSidedExpPDFReal a b) := by
  rcases lt_or_ge a 0 with ha | ha
  · have h : twoSidedExpPDFReal a b = 0 := funext (twoSidedExpPDFReal_of_neg_left ha b)
    rw [h]
    exact integrable_zero ℝ ℝ volume
  rcases lt_or_ge b 0 with hb | hb
  · have h : twoSidedExpPDFReal a b = 0 := funext (twoSidedExpPDFReal_of_neg_right hb a)
    rw [h]
    exact integrable_zero ℝ ℝ volume
  rcases ha.eq_or_lt with rfl | ha_pos <;> rcases hb.eq_or_lt with rfl | hb_pos
  · have h : twoSidedExpPDFReal 0 0 = 0 := funext twoSidedExpPDFReal_zero_zero
    rw [h]
    exact integrable_zero ℝ ℝ volume
  · rw [← integrableOn_univ, ← Iio_union_Ici (a := b)]
    have hIio : IntegrableOn (twoSidedExpPDFReal 0 b) (Iio b) :=
      IntegrableOn.congr_fun
        (((integrableOn_exp_mul_Iic (inv_pos.mpr hb_pos) b).mono_set
          Iio_subset_Iic_self).const_mul ((0 + b)⁻¹ * Real.exp ((0 - b) / b)))
        (fun x hx ↦ (twoSidedExpPDFReal_eq_mul_exp_of_lt le_rfl hb_pos
          (by simpa using hx)).symm) measurableSet_Iio
    have hIci : IntegrableOn (twoSidedExpPDFReal 0 b) (Ici b) :=
      (integrableOn_zero (μ := volume) (s := Ici b)).congr_fun
        (fun x hx ↦ (twoSidedExpPDFReal_zero_left_of_le hb_pos hx).symm) measurableSet_Ici
    exact hIio.union hIci
  · rw [← integrableOn_univ, ← Iio_union_Ici (a := -a)]
    have hIio : IntegrableOn (twoSidedExpPDFReal a 0) (Iio (-a)) :=
      (integrableOn_zero (μ := volume) (s := Iio (-a))).congr_fun
        (fun x hx ↦ (twoSidedExpPDFReal_zero_right_of_lt ha_pos hx).symm) measurableSet_Iio
    have hIci : IntegrableOn (twoSidedExpPDFReal a 0) (Ici (-a)) :=
      IntegrableOn.congr_fun
        (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ha_pos)) (-a)).congr_set_ae
          (Ioi_ae_eq_Ici (μ := volume)).symm).const_mul ((a + 0)⁻¹ * Real.exp ((0 - a) / a)))
        (fun x hx ↦ (twoSidedExpPDFReal_eq_mul_exp_of_le ha_pos le_rfl
          (by simpa using hx)).symm) measurableSet_Ici
    exact hIio.union hIci
  · rw [← integrableOn_univ, ← Iio_union_Ici (a := -(a - b))]
    have hIio : IntegrableOn (twoSidedExpPDFReal a b) (Iio (-(a - b))) :=
      IntegrableOn.congr_fun
        (((integrableOn_exp_mul_Iic (inv_pos.mpr hb_pos) (-(a - b))).mono_set
          Iio_subset_Iic_self).const_mul ((a + b)⁻¹ * Real.exp ((a - b) / b)))
        (fun x hx ↦ (twoSidedExpPDFReal_eq_mul_exp_of_lt ha_pos.le hb_pos hx).symm)
        measurableSet_Iio
    have hIci : IntegrableOn (twoSidedExpPDFReal a b) (Ici (-(a - b))) :=
      IntegrableOn.congr_fun
        (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ha_pos))
          (-(a - b))).congr_set_ae (Ioi_ae_eq_Ici (μ := volume)).symm).const_mul
          ((a + b)⁻¹ * Real.exp ((b - a) / a)))
        (fun x hx ↦ (twoSidedExpPDFReal_eq_mul_exp_of_le ha_pos hb_pos.le hx).symm)
        measurableSet_Ici
    exact hIio.union hIci

/-! ### Section 2: Two-Sided Exponential Measure and Bridges -/

/-- The two-sided exponential probability measure `X_{a,b} = a (E - 1) - b (E' - 1)` for
independent unit-rate exponential random variables `E, E'`. -/
def twoSidedExpMeasure (a b : ℝ) : Measure ℝ :=
  ((expMeasure 1).prod (expMeasure 1)).map fun z : ℝ × ℝ ↦ a * (z.1 - 1) - b * (z.2 - 1)

/-- For all `a, b : ℝ`, `twoSidedExpMeasure a b` is a probability measure. -/
instance isProbabilityMeasure_twoSidedExpMeasure (a b : ℝ) :
    IsProbabilityMeasure (twoSidedExpMeasure a b) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  rw [twoSidedExpMeasure]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Negating `twoSidedExpMeasure a b` swaps the parameters `a` and `b`. -/
theorem map_neg_twoSidedExpMeasure (a b : ℝ) :
    (twoSidedExpMeasure a b).map Neg.neg = twoSidedExpMeasure b a := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  rw [twoSidedExpMeasure, twoSidedExpMeasure,
    Measure.map_map (f := fun z : ℝ × ℝ ↦ a * (z.1 - 1) - b * (z.2 - 1)) (g := Neg.neg)
      measurable_neg (by fun_prop)]
  nth_rw 2 [← Measure.prod_swap (μ := expMeasure 1) (ν := expMeasure 1)]
  rw [Measure.map_map (f := Prod.swap)
      (g := fun z : ℝ × ℝ ↦ b * (z.1 - 1) - a * (z.2 - 1)) (by fun_prop) measurable_swap]
  congr 1
  ext ⟨x, y⟩
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  ring

/-- For positive parameters `a, b > 0`, `twoSidedExpMeasure a b` is an asymmetric Laplace law. -/
theorem twoSidedExpMeasure_eq_asymmetricLaplaceMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    twoSidedExpMeasure a b = asymmetricLaplaceMeasure (b - a) b⁻¹ a⁻¹ := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  rw [twoSidedExpMeasure, asymmetricLaplaceMeasure_eq_map]
  have h1 : expMeasure a⁻¹ = (expMeasure 1).map (a * ·) := by
    rw [expMeasure_map_const_mul ha, one_div]
  have h2 : expMeasure b⁻¹ = (expMeasure 1).map (b * ·) := by
    rw [expMeasure_map_const_mul hb, one_div]
  rw [h1, h2, Measure.map_prod_map (μa := expMeasure 1) (μc := expMeasure 1)
      (f := (a * ·)) (g := (b * ·)) (by fun_prop) (by fun_prop),
    Measure.map_map (f := Prod.map (a * ·) (b * ·)) (g := fun z : ℝ × ℝ ↦ b - a + z.1 - z.2)
      (by fun_prop) (by fun_prop)]
  congr 1
  ext ⟨x, y⟩
  simp only [Function.comp_apply, Prod.map_apply]
  ring

/-- For equal positive parameters `a = b > 0`, `twoSidedExpMeasure a a` is `laplaceMeasure 0 a`. -/
theorem twoSidedExpMeasure_self {a : ℝ} (ha : 0 < a) :
    twoSidedExpMeasure a a = laplaceMeasure 0 a := by
  rw [twoSidedExpMeasure_eq_asymmetricLaplaceMeasure ha ha, sub_self,
    asymmetricLaplaceMeasure_self, inv_inv]

/-- When `0 < a` and `b = 0`, `twoSidedExpMeasure a 0` is the shifted exponential law. -/
theorem twoSidedExpMeasure_zero_right {a : ℝ} (ha : 0 < a) :
    twoSidedExpMeasure a 0 = (expMeasure a⁻¹).map (· - a) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hfst : ((expMeasure (1 : ℝ)).prod (expMeasure (1 : ℝ))).map Prod.fst = expMeasure 1 := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hscale : (expMeasure 1).map (a * ·) = expMeasure a⁻¹ := by
    rw [expMeasure_map_const_mul ha, one_div]
  calc twoSidedExpMeasure a 0
      = ((expMeasure 1).prod (expMeasure 1)).map (fun z : ℝ × ℝ ↦ a * z.1 - a) := by
          rw [twoSidedExpMeasure]
          congr 1
          ext ⟨x, y⟩
          ring
    _ = (((expMeasure (1 : ℝ)).prod (expMeasure (1 : ℝ))).map Prod.fst).map
          (fun x : ℝ ↦ a * x - a) :=
        (Measure.map_map (f := Prod.fst) (g := fun x : ℝ ↦ a * x - a)
          (by fun_prop) measurable_fst).symm
    _ = (expMeasure 1).map (fun x : ℝ ↦ a * x - a) := by rw [hfst]
    _ = ((expMeasure 1).map (a * ·)).map (· - a) :=
        (Measure.map_map (f := fun x : ℝ ↦ a * x) (g := fun x : ℝ ↦ x - a)
          (by fun_prop) (by fun_prop)).symm
    _ = (expMeasure a⁻¹).map (· - a) := by rw [hscale]

/-- For `a ≥ 0, b ≥ 0` with `0 < a + b`, `twoSidedExpMeasure a b` has density `twoSidedExpPDF a b`
with respect to Lebesgue measure. -/
theorem twoSidedExpMeasure_eq_withDensity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    twoSidedExpMeasure a b = volume.withDensity (twoSidedExpPDF a b) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb_pos : 0 < b := by linarith
    have hzero : twoSidedExpMeasure b 0 = volume.withDensity (twoSidedExpPDF b 0) := by
      rw [twoSidedExpMeasure_zero_right hb_pos, expMeasure_eq_withDensity,
        show (fun x : ℝ ↦ x - b) = (· + (-b)) by funext x; ring,
        Measure.map_add_right_withDensity]
      congr 1
      ext x
      rw [twoSidedExpPDF_eq_ofReal, exponentialPDF_eq, sub_neg_eq_add]
      by_cases hx : -b ≤ x
      · have hx' : 0 ≤ x + b := by linarith
        rw [ite_eq_left hx', twoSidedExpPDFReal_of_le hb_pos le_rfl (by linarith)]
        congr 1
        have hb0 : b ≠ 0 := hb_pos.ne'
        field_simp
        rw [add_zero, sub_zero, mul_comm]
      · have hx' : ¬ (0 ≤ x + b) := by linarith
        rw [ite_eq_right hx', twoSidedExpPDFReal_zero_right_of_lt hb_pos (not_le.mp hx)]
    rw [← map_neg_twoSidedExpMeasure b 0, hzero]
    have hneg : (volume.withDensity (twoSidedExpPDF b 0)).map Neg.neg =
        volume.withDensity fun x ↦ twoSidedExpPDF b 0 (-x) := by
      have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.neg ℝ) volume
        (twoSidedExpPDF b 0)
      have hvol : volume.map (fun x : ℝ ↦ -x) = volume := Measure.map_neg_eq_self volume
      exact h.trans (by rw [show (volume.map (MeasurableEquiv.neg ℝ)) = volume from hvol]; rfl)
    rw [hneg]
    refine withDensity_congr_ae ?_
    have hae : ∀ᵐ x ∂volume, x ≠ b := compl_mem_ae_iff.mpr (measure_singleton b)
    filter_upwards [hae] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [twoSidedExpPDF_eq_ofReal, twoSidedExpPDF_eq_ofReal,
        twoSidedExpPDFReal_of_le hb_pos le_rfl (by linarith),
        twoSidedExpPDFReal_of_lt le_rfl hb_pos (by linarith)]
      congr 1
      ring_nf
    · rw [twoSidedExpPDF_eq_ofReal, twoSidedExpPDF_eq_ofReal,
        twoSidedExpPDFReal_zero_right_of_lt hb_pos (by linarith),
        twoSidedExpPDFReal_zero_left_of_le hb_pos hgt.le]
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [twoSidedExpMeasure_zero_right ha_pos, expMeasure_eq_withDensity,
      show (fun x : ℝ ↦ x - a) = (· + (-a)) by funext x; ring,
      Measure.map_add_right_withDensity]
    congr 1
    ext x
    rw [twoSidedExpPDF_eq_ofReal, exponentialPDF_eq, sub_neg_eq_add]
    by_cases hx : -a ≤ x
    · have hx' : 0 ≤ x + a := by linarith
      rw [ite_eq_left hx', twoSidedExpPDFReal_of_le ha_pos le_rfl (by linarith)]
      congr 1
      have ha0 : a ≠ 0 := ha_pos.ne'
      field_simp
      rw [add_zero, sub_zero, mul_comm]
    · have hx' : ¬ (0 ≤ x + a) := by linarith
      rw [ite_eq_right hx', twoSidedExpPDFReal_zero_right_of_lt ha_pos (not_le.mp hx)]
  · rw [twoSidedExpMeasure_eq_asymmetricLaplaceMeasure ha_pos hb_pos,
      asymmetricLaplaceMeasure_eq_withDensity]
    congr 1
    ext x
    rw [asymmetricLaplacePDF_eq_ofReal, twoSidedExpPDF_eq_ofReal]
    congr 1
    have ha' : 0 < a⁻¹ := inv_pos.mpr ha_pos
    have hb' : 0 < b⁻¹ := inv_pos.mpr hb_pos
    have ha0 : a ≠ 0 := ha_pos.ne'
    have hb0 : b ≠ 0 := hb_pos.ne'
    have hcoeff : b⁻¹ * a⁻¹ / (b⁻¹ + a⁻¹) = (a + b)⁻¹ := by
      field_simp
    rcases le_or_gt (-(a - b)) x with hx | hx
    · rcases hx.eq_or_lt with rfl | hlt
      · rw [asymmetricLaplacePDFReal_of_le hb' ha' (by linarith),
          twoSidedExpPDFReal_of_le ha_pos hb_pos.le le_rfl, hcoeff]
        congr 1
        congr 1
        ring
      · rw [asymmetricLaplacePDFReal_of_lt hb' ha' (by linarith),
          twoSidedExpPDFReal_of_le ha_pos hb_pos.le hx, hcoeff]
        congr 2
        field_simp
        ring
    · rw [asymmetricLaplacePDFReal_of_le hb' ha' (by linarith),
        twoSidedExpPDFReal_of_lt ha_pos.le hb_pos hx, hcoeff]
      congr 2
      field_simp
      ring

/-- Any random variable with law `twoSidedExpMeasure a b` (`a, b ≥ 0`, `a + b > 0`) admits a
Lebesgue probability density. -/
theorem hasPDF_of_hasLaw_twoSidedExpMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hX : HasLaw X (twoSidedExpMeasure a b) P) : HasPDF X P volume :=
  hasPDF_of_hasLaw_withDensity (measurable_twoSidedExpPDF a b).aemeasurable
    (twoSidedExpMeasure_eq_withDensity ha hb hab ▸ hX)

/-- For independent unit-rate exponential variables `E₁, E₂`, `a * (E₁ - 1) - b * (E₂ - 1)` has
law `twoSidedExpMeasure a b`. -/
theorem IndepFun.hasLaw_twoSidedExpMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E₁ E₂ : Ω → ℝ} (hindep : IndepFun E₁ E₂ P)
    (hE₁ : HasLaw E₁ (expMeasure 1) P) (hE₂ : HasLaw E₂ (expMeasure 1) P) (a b : ℝ) :
    HasLaw (fun ω ↦ a * (E₁ ω - 1) - b * (E₂ ω - 1)) (twoSidedExpMeasure a b) P := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsFiniteMeasure P := hE₁.isFiniteMeasure
  have hpair : HasLaw (fun ω ↦ (E₁ ω, E₂ ω)) ((expMeasure 1).prod (expMeasure 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hE₁ hE₂).1 hindep
  rw [twoSidedExpMeasure]
  exact (hasLaw_map (X := fun z : ℝ × ℝ ↦ a * (z.1 - 1) - b * (z.2 - 1))
    (by fun_prop)).fun_comp hpair

/-! ### Section 3: Mean, Tail Mass, First Absolute Moment, and Monotone Ratio Bijection -/

/-- The mean of `twoSidedExpMeasure a b` is `0` for all `a, b : ℝ`. -/
theorem integral_id_twoSidedExpMeasure (a b : ℝ) :
    ∫ x, x ∂twoSidedExpMeasure a b = 0 := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hid_int : Integrable (fun x : ℝ ↦ x) (expMeasure 1) :=
    (memLp_id_expMeasure one_pos).integrable one_le_two
  have hint1 : Integrable (fun x : ℝ ↦ x - 1) (expMeasure 1) :=
    hid_int.sub (integrable_const 1)
  have hmean1 : ∫ x : ℝ, (x - 1) ∂expMeasure 1 = 0 := by
    rw [integral_sub hid_int (integrable_const 1), integral_const, probReal_univ, one_smul]
    have hid : ∫ x : ℝ, x ∂expMeasure 1 = 1 := by simp
    rw [hid, sub_self]
  have hfst : Integrable (fun z : ℝ × ℝ ↦ a * (z.1 - 1)) ((expMeasure 1).prod (expMeasure 1)) :=
    (hint1.const_mul a).comp_fst _
  have hsnd : Integrable (fun z : ℝ × ℝ ↦ b * (z.2 - 1)) ((expMeasure 1).prod (expMeasure 1)) :=
    (hint1.const_mul b).comp_snd _
  rw [twoSidedExpMeasure, integral_map (by fun_prop) (by fun_prop), integral_sub hfst hsnd]
  have h1 : ∫ z : ℝ × ℝ, a * (z.1 - 1) ∂(expMeasure 1).prod (expMeasure 1) = 0 := by
    have h := integral_prod_mul (μ := expMeasure 1) (ν := expMeasure 1)
      (fun x ↦ a * (x - 1)) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h
    rw [h, integral_const_mul, hmean1, mul_zero]
  have h2 : ∫ z : ℝ × ℝ, b * (z.2 - 1) ∂(expMeasure 1).prod (expMeasure 1) = 0 := by
    have h := integral_prod_mul (μ := expMeasure 1) (ν := expMeasure 1)
      (fun _ ↦ (1 : ℝ)) (fun y ↦ b * (y - 1))
    simp only [one_mul, integral_const, probReal_univ, one_smul] at h
    rw [h, integral_const_mul, hmean1, mul_zero]
  rw [h1, h2, sub_zero]

/-- For `0 ≤ a, 0 ≤ b` with `0 < a + b`, `twoSidedExpPDFReal a b` is a centered probability
density. -/
theorem isCenteredDensity_twoSidedExpPDFReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) :
    IsCenteredDensity (twoSidedExpPDFReal a b) := by
  have hmeas := twoSidedExpMeasure_eq_withDensity ha hb hab
  have h1 : ∫ x, twoSidedExpPDFReal a b x = 1 := by
    have h := integral_withDensity_ofReal (μ := volume)
      (measurable_twoSidedExpPDFReal a b).aemeasurable
      (ae_of_all volume (twoSidedExpPDFReal_nonneg a b)) (fun _ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one, ← twoSidedExpPDF_eq_ofReal, ← hmeas, integral_const,
      probReal_univ] at h
    exact h.symm
  have hid : Integrable (fun x ↦ twoSidedExpPDFReal a b x • x) volume := by
    rw [← integrable_withDensity_ofReal_iff (measurable_twoSidedExpPDFReal a b).aemeasurable
      (ae_of_all volume (twoSidedExpPDFReal_nonneg a b))]
    simp only [← twoSidedExpPDF_eq_ofReal, ← hmeas]
    have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    have hint1 : Integrable (fun x : ℝ ↦ x - 1) (expMeasure 1) :=
      ((memLp_id_expMeasure one_pos).integrable one_le_two).sub (integrable_const 1)
    rw [twoSidedExpMeasure, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact ((hint1.const_mul a).comp_fst _).sub ((hint1.const_mul b).comp_snd _)
  have hmean : InformationTheory.densityFirstMoment (twoSidedExpPDFReal a b) = 0 := by
    rw [InformationTheory.densityFirstMoment_def, ← integral_withDensity_ofReal (μ := volume)
      (measurable_twoSidedExpPDFReal a b).aemeasurable
      (ae_of_all volume (twoSidedExpPDFReal_nonneg a b))]
    simp only [← twoSidedExpPDF_eq_ofReal, ← hmeas]
    exact integral_id_twoSidedExpMeasure a b
  exact isCenteredDensity_iff.mpr
    ⟨⟨twoSidedExpPDFReal_nonneg a b, integrable_twoSidedExpPDFReal a b, h1⟩, hid, hmean⟩

/-- For `0 ≤ a, 0 ≤ b` with `0 < a + b`, `twoSidedExpPDFReal a b` is a log-concave probability
density. -/
theorem isLogConcaveDensity_twoSidedExpPDFReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) :
    IsLogConcaveDensity (twoSidedExpPDFReal a b) := by
  have hprob : InformationTheory.IsProbabilityDensity (twoSidedExpPDFReal a b) :=
    (isCenteredDensity_twoSidedExpPDFReal ha hb hab).isProbabilityDensity
  rw [isLogConcaveDensity_iff_concaveOn_log]
  rcases ha.eq_or_lt with rfl | ha_pos <;> rcases hb.eq_or_lt with rfl | hb_pos
  · exact absurd hab (by norm_num)
  · have hsupp : Function.support (twoSidedExpPDFReal 0 b) = Iio b := by
      ext x
      simp only [Function.mem_support, ne_eq]
      rcases lt_or_ge x b with hx | hx
      · rw [twoSidedExpPDFReal_of_lt le_rfl hb_pos (by linarith)]
        exact iff_of_true (mul_pos (inv_pos.mpr hab) (Real.exp_pos _)).ne' hx
      · rw [twoSidedExpPDFReal_zero_left_of_le hb_pos hx]
        exact iff_of_false (not_not.mpr rfl) (not_lt.mpr hx)
    refine ⟨hprob, hsupp ▸ convex_Iio b, hsupp ▸ ?_⟩
    have hconc : ConcaveOn ℝ (Iio b) (fun x ↦ -Real.log b + b⁻¹ * x - 1) :=
      ((concaveOn_const (-Real.log b) (convex_Iio b)).add
        ((LinearMap.mul ℝ ℝ b⁻¹).concaveOn (convex_Iio b))).sub
        (convexOn_const 1 (convex_Iio b))
    refine hconc.congr fun x hx ↦ ?_
    simp only [Function.comp_apply, twoSidedExpPDFReal_of_lt le_rfl hb_pos (by simpa using hx),
      zero_add]
    rw [Real.log_mul (inv_pos.mpr hb_pos).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    have hb0 : b ≠ 0 := hb_pos.ne'
    field_simp
    ring
  · have hsupp : Function.support (twoSidedExpPDFReal a 0) = Ici (-a) := by
      ext x
      simp only [Function.mem_support, ne_eq]
      rcases le_or_gt (-a) x with hx | hx
      · rw [twoSidedExpPDFReal_of_le ha_pos le_rfl (by linarith)]
        exact iff_of_true (mul_pos (inv_pos.mpr hab) (Real.exp_pos _)).ne' hx
      · rw [twoSidedExpPDFReal_zero_right_of_lt ha_pos hx]
        exact iff_of_false (not_not.mpr rfl) (not_le.mpr hx)
    refine ⟨hprob, hsupp ▸ convex_Ici (-a), hsupp ▸ ?_⟩
    have hconc : ConcaveOn ℝ (Ici (-a)) (fun x ↦ -Real.log a - a⁻¹ * x - 1) :=
      ((concaveOn_const (-Real.log a) (convex_Ici (-a))).sub
        ((LinearMap.mul ℝ ℝ a⁻¹).convexOn (convex_Ici (-a)))).sub
        (convexOn_const 1 (convex_Ici (-a)))
    refine hconc.congr fun x hx ↦ ?_
    simp only [Function.comp_apply, twoSidedExpPDFReal_of_le ha_pos le_rfl (by simpa using hx),
      add_zero]
    rw [Real.log_mul (inv_pos.mpr ha_pos).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    have ha0 : a ≠ 0 := ha_pos.ne'
    field_simp
    ring
  · have hsupp : Function.support (twoSidedExpPDFReal a b) = univ := by
      ext x
      simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
      rcases le_or_gt (-(a - b)) x with hx | hx
      · rw [twoSidedExpPDFReal_of_le ha_pos hb_pos.le hx]
        exact (mul_pos (inv_pos.mpr hab) (Real.exp_pos _)).ne'
      · rw [twoSidedExpPDFReal_of_lt ha_pos.le hb_pos hx]
        exact (mul_pos (inv_pos.mpr hab) (Real.exp_pos _)).ne'
    refine ⟨hprob, hsupp ▸ convex_univ, hsupp ▸ ?_⟩
    have hL : ConcaveOn ℝ univ (fun x : ℝ ↦ -Real.log (a + b) - (x + a - b) / a) := by
      have h1 : (fun x : ℝ ↦ -Real.log (a + b) - (x + a - b) / a) =
          fun x ↦ (-Real.log (a + b) - (a - b) / a) - a⁻¹ * x := by
        ext x; ring
      rw [h1]
      exact (concaveOn_const _ convex_univ).sub ((LinearMap.mul ℝ ℝ a⁻¹).convexOn convex_univ)
    have hR : ConcaveOn ℝ univ (fun x : ℝ ↦ -Real.log (a + b) + (x + a - b) / b) := by
      have h1 : (fun x : ℝ ↦ -Real.log (a + b) + (x + a - b) / b) =
          fun x ↦ (-Real.log (a + b) + (a - b) / b) + b⁻¹ * x := by
        ext x; ring
      rw [h1]
      exact (concaveOn_const _ convex_univ).add ((LinearMap.mul ℝ ℝ b⁻¹).concaveOn convex_univ)
    refine (hL.neg.sup hR.neg).neg.congr fun x _ ↦ ?_
    simp only [Function.comp_apply, Pi.neg_apply, Pi.sup_apply, neg_sup, neg_neg]
    rcases le_or_gt (-(a - b)) x with hx | hx
    · rw [twoSidedExpPDFReal_of_le ha_pos hb_pos.le hx,
        Real.log_mul (inv_pos.mpr hab).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
      have hle : -Real.log (a + b) - (x + a - b) / a ≤ -Real.log (a + b) + (x + a - b) / b := by
        have h1 : 0 ≤ (x + a - b) / a := div_nonneg (by linarith) ha_pos.le
        have h2 : 0 ≤ (x + a - b) / b := div_nonneg (by linarith) hb_pos.le
        linarith
      rw [min_eq_left hle]
      ring
    · rw [twoSidedExpPDFReal_of_lt ha_pos.le hb_pos hx,
        Real.log_mul (inv_pos.mpr hab).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
      have hle : -Real.log (a + b) + (x + a - b) / b ≤ -Real.log (a + b) - (x + a - b) / a := by
        have h1 : (x + a - b) / a < 0 := div_neg_of_neg_of_pos (by linarith) ha_pos
        have h2 : (x + a - b) / b < 0 := div_neg_of_neg_of_pos (by linarith) hb_pos
        linarith
      rw [min_eq_right hle]

private lemma twoSidedExpPDFReal_eq_on_Ioi {a b x : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha : 0 < a)
    (hx : x ∈ Ioi (0 : ℝ)) :
    twoSidedExpPDFReal a b x =
      (Real.exp (-1) * (Real.exp (b / a) / (1 + b / a))) * (a⁻¹ * Real.exp (-(a⁻¹ * x))) := by
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hxle : -(a - b) ≤ x := by linarith
  rw [twoSidedExpPDFReal_of_le ha hb0 hxle]
  have ha0 : a ≠ 0 := ha.ne'
  have hab : a + b ≠ 0 := by linarith
  have h1ba : 1 + b / a ≠ 0 := by positivity
  have hexp : Real.exp (-(x + a - b) / a) =
      Real.exp (-1) * Real.exp (b / a) * Real.exp (-(a⁻¹ * x)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hexp]
  field_simp

/-- Upper tail probability `P(X_{a,b} > 0)` for `0 ≤ b ≤ a` (`0 < a`). -/
theorem measureReal_Ioi_twoSidedExpMeasure {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha : 0 < a) :
    (twoSidedExpMeasure a b).real (Ioi 0) =
      Real.exp (-1) * (Real.exp (b / a) / (1 + b / a)) := by
  have hab : 0 < a + b := by linarith
  rw [twoSidedExpMeasure_eq_withDensity ha.le hb0 hab,
    show twoSidedExpPDF a b = fun x ↦ ENNReal.ofReal (twoSidedExpPDFReal a b x) from rfl,
    measureReal_withDensity_ofReal (ae_of_all _ (twoSidedExpPDFReal_nonneg a b))
      measurableSet_Ioi (integrable_twoSidedExpPDFReal a b).aemeasurable.restrict,
    setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ twoSidedExpPDFReal_eq_on_Ioi hb0 hba ha hx),
    integral_const_mul]
  have hexp1 : ∫ x in Ioi (0 : ℝ), a⁻¹ * Real.exp (-(a⁻¹ * x)) = 1 := by
    simp_rw [← neg_mul]
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ha))]
    simp [ha.ne']
  rw [hexp1, mul_one]

/-- First absolute moment `E|X_{a,b}|` for `0 ≤ b ≤ a` (`0 < a`). -/
theorem integral_abs_twoSidedExpMeasure {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha : 0 < a) :
    ∫ x, |x| ∂twoSidedExpMeasure a b =
      2 * a * (Real.exp (-1) * (Real.exp (b / a) / (1 + b / a))) := by
  have hab : 0 < a + b := by linarith
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hint_id : Integrable (fun x : ℝ ↦ x) (twoSidedExpMeasure a b) := by
    have hint1 : Integrable (fun x : ℝ ↦ x - 1) (expMeasure 1) :=
      ((memLp_id_expMeasure one_pos).integrable one_le_two).sub (integrable_const 1)
    rw [twoSidedExpMeasure, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact ((hint1.const_mul a).comp_fst _).sub ((hint1.const_mul b).comp_snd _)
  have hint_abs : Integrable (fun x : ℝ ↦ |x|) (twoSidedExpMeasure a b) := hint_id.abs
  have hIic : ∫ x in Iic (0 : ℝ), x ∂twoSidedExpMeasure a b =
      - ∫ x in Ioi (0 : ℝ), x ∂twoSidedExpMeasure a b := by
    have h := integral_add_compl (μ := twoSidedExpMeasure a b) (s := Iic 0)
      measurableSet_Iic hint_id
    rw [compl_Iic, integral_id_twoSidedExpMeasure] at h
    linarith
  have hsplit : ∫ x, |x| ∂twoSidedExpMeasure a b =
      2 * ∫ x in Ioi (0 : ℝ), x ∂twoSidedExpMeasure a b := by
    rw [← integral_add_compl (μ := twoSidedExpMeasure a b) (s := Iic 0)
        measurableSet_Iic hint_abs, compl_Iic]
    have hL : ∫ x in Iic (0 : ℝ), |x| ∂twoSidedExpMeasure a b =
        - ∫ x in Iic (0 : ℝ), x ∂twoSidedExpMeasure a b := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ abs_of_nonpos hx
    have hR : ∫ x in Ioi (0 : ℝ), |x| ∂twoSidedExpMeasure a b =
        ∫ x in Ioi (0 : ℝ), x ∂twoSidedExpMeasure a b :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ abs_of_pos hx
    rw [hL, hR, hIic]
    ring
  have hIoi : ∫ x in Ioi (0 : ℝ), x ∂twoSidedExpMeasure a b =
      a * (Real.exp (-1) * (Real.exp (b / a) / (1 + b / a))) := by
    rw [twoSidedExpMeasure_eq_withDensity ha.le hb0 hab,
      show twoSidedExpPDF a b = fun x ↦ ENNReal.ofReal (twoSidedExpPDFReal a b x) from rfl,
      ← integral_indicator measurableSet_Ioi,
      integral_withDensity_ofReal (measurable_twoSidedExpPDFReal a b).aemeasurable
        (ae_of_all _ (twoSidedExpPDFReal_nonneg a b))]
    have hind : (fun x : ℝ ↦ twoSidedExpPDFReal a b x • (Ioi (0 : ℝ)).indicator (fun y ↦ y) x) =
        (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ twoSidedExpPDFReal a b x * x) := by
      ext x
      by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx]
    rw [hind, integral_indicator measurableSet_Ioi]
    have hfun : EqOn (fun x : ℝ ↦ twoSidedExpPDFReal a b x * x)
        (fun x : ℝ ↦ (Real.exp (-1) * (Real.exp (b / a) / (1 + b / a))) *
          (a⁻¹ * (x ^ (2 - 1 : ℝ) * Real.exp (-(a⁻¹ * x))))) (Ioi 0) := by
      intro x hx
      simp only [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one,
        twoSidedExpPDFReal_eq_on_Ioi hb0 hba ha hx]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (inv_pos.mpr ha)]
    norm_num
    have ha0 : a ≠ 0 := ha.ne'
    field_simp
  rw [hsplit, hIoi]
  ring

/-- The map `u ↦ exp (-1) * (exp u / (1 + u))` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_exp_div_one_add :
    StrictMonoOn (fun u : ℝ ↦ Real.exp (-1) * (Real.exp u / (1 + u))) (Icc 0 1) := by
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-1) * (Real.exp u / (1 + u))
  have hcont : ContinuousOn φ (Icc 0 1) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.div continuousOn_id.rexp
      (continuousOn_const.add continuousOn_id) fun u hu ↦ by linarith [hu.1])
  have hderiv : ∀ u ∈ interior (Icc (0 : ℝ) 1),
      0 < deriv φ u := by
    intro u hu
    rw [interior_Icc] at hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hd : HasDerivAt φ (Real.exp (-1) * (u * Real.exp u / (1 + u) ^ 2)) u := by
      have hnum : HasDerivAt (fun x : ℝ ↦ Real.exp x) (Real.exp u) u := Real.hasDerivAt_exp u
      have hden : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
      convert (hnum.div hden hu1).const_mul (Real.exp (-1)) using 1
      field_simp
      ring
    rw [hd.deriv]
    exact mul_pos (Real.exp_pos _) (div_pos (mul_pos hu.1 (Real.exp_pos _)) (sq_pos_of_ne_zero hu1))
  exact strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont hderiv

/-- The map `u ↦ exp (-1) * (exp u / (1 + u))` is a bijection from `[0, 1]` onto
`[exp (-1), 1/2]`. -/
theorem bijOn_exp_div_one_add :
    Set.BijOn (fun u : ℝ ↦ Real.exp (-1) * (Real.exp u / (1 + u)))
      (Icc 0 1) (Icc (Real.exp (-1)) (1 / 2)) := by
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-1) * (Real.exp u / (1 + u))
  have h0 : φ 0 = Real.exp (-1) := by simp [φ]
  have h1 : φ 1 = 1 / 2 := by
    simp only [φ]
    have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-1) * (Real.exp 1 / (1 + 1))
        = (Real.exp (-1) * Real.exp 1) / 2 := by ring
      _ = 1 / 2 := by rw [he]
  have himg : φ '' Icc 0 1 = Icc (Real.exp (-1)) (1 / 2) := by
    apply Subset.antisymm
    · rintro y ⟨u, hu, rfl⟩
      exact ⟨h0 ▸ strictMonoOn_exp_div_one_add.monotoneOn (left_mem_Icc.mpr zero_le_one) hu hu.1,
        h1 ▸ strictMonoOn_exp_div_one_add.monotoneOn hu (right_mem_Icc.mpr zero_le_one) hu.2⟩
    · have hcont : ContinuousOn φ (Icc 0 1) :=
        ContinuousOn.mul continuousOn_const (ContinuousOn.div continuousOn_id.rexp
          (continuousOn_const.add continuousOn_id) fun u hu ↦ by linarith [hu.1])
      simpa [h0, h1] using intermediate_value_Icc zero_le_one hcont
  exact ⟨fun u hu ↦ himg ▸ mem_image_of_mem φ hu,
    strictMonoOn_exp_div_one_add.injOn, himg.superset⟩

/-! ### Section 4: Unit-`L₁` Normalized Family and `L_p` Moment Functional -/

/-- `L₁` normalization factor `μ_t = E|X_{1,t}| = 2 exp (t - 1) / (1 + t)`. -/
def twoSidedExpNormFactor (t : ℝ) : ℝ :=
  2 * Real.exp (t - 1) / (1 + t)

/-- Positivity of `twoSidedExpNormFactor t` for `t > -1`. -/
theorem twoSidedExpNormFactor_pos {t : ℝ} (ht : -1 < t) :
    0 < twoSidedExpNormFactor t :=
  div_pos (mul_pos zero_lt_two (Real.exp_pos _)) (by linarith)

/-- At `t = 1`, `twoSidedExpNormFactor 1 = 1`. -/
@[simp]
theorem twoSidedExpNormFactor_one : twoSidedExpNormFactor 1 = 1 := by
  simp [twoSidedExpNormFactor]
  norm_num

/-- `twoSidedExpNormFactor` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_twoSidedExpNormFactor :
    StrictMonoOn twoSidedExpNormFactor (Icc 0 1) := by
  have hfun : twoSidedExpNormFactor =
      fun t : ℝ ↦ 2 * (Real.exp (-1) * (Real.exp t / (1 + t))) := by
    ext t
    rw [twoSidedExpNormFactor, show t - 1 = -1 + t by ring, Real.exp_add]
    ring
  rw [hfun]
  exact fun a b ha hb hab ↦
    mul_lt_mul_of_pos_left (@strictMonoOn_exp_div_one_add a b ha hb hab) zero_lt_two

/-- For `t ∈ [0, 1)`, `twoSidedExpNormFactor t < 1`. -/
theorem twoSidedExpNormFactor_lt_one {t : ℝ} (ht : t ∈ Ico 0 1) :
    twoSidedExpNormFactor t < 1 :=
  twoSidedExpNormFactor_one ▸ strictMonoOn_twoSidedExpNormFactor
    ⟨ht.1, ht.2.le⟩ (right_mem_Icc.mpr zero_le_one) ht.2

/-- Unit-`L₁` normalized two-sided exponential law `bar E_t = μ_t⁻¹ X_{1,t}`. -/
def normTwoSidedExpMeasure (t : ℝ) : Measure ℝ :=
  (twoSidedExpMeasure 1 t).map fun x ↦ (twoSidedExpNormFactor t)⁻¹ * x

/-- For all `t : ℝ`, `normTwoSidedExpMeasure t` is a probability measure. -/
instance isProbabilityMeasure_normTwoSidedExpMeasure (t : ℝ) :
    IsProbabilityMeasure (normTwoSidedExpMeasure t) := by
  rw [normTwoSidedExpMeasure]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- At `t = 1`, `normTwoSidedExpMeasure 1` is the standard Laplace law `laplaceMeasure 0 1`. -/
@[simp]
theorem normTwoSidedExpMeasure_one :
    normTwoSidedExpMeasure 1 = laplaceMeasure 0 1 := by
  rw [normTwoSidedExpMeasure, twoSidedExpNormFactor_one, inv_one]
  simp only [one_mul, Measure.map_id']
  exact twoSidedExpMeasure_self one_pos

/-- The mean of `normTwoSidedExpMeasure t` is `0` for all `t : ℝ`. -/
theorem integral_id_normTwoSidedExpMeasure (t : ℝ) :
    ∫ x, x ∂normTwoSidedExpMeasure t = 0 := by
  rw [normTwoSidedExpMeasure, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_twoSidedExpMeasure, mul_zero]

/-- For `t ∈ [0, 1]`, `normTwoSidedExpMeasure t` has unit `L₁` norm: `E|bar E_t| = 1`. -/
theorem integral_abs_normTwoSidedExpMeasure {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ x, |x| ∂normTwoSidedExpMeasure t = 1 := by
  have hpos : 0 < twoSidedExpNormFactor t := twoSidedExpNormFactor_pos (by linarith [ht.1])
  rw [normTwoSidedExpMeasure, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  rw [integral_const_mul, integral_abs_twoSidedExpMeasure ht.1 ht.2 one_pos]
  have hfac : 2 * 1 * (Real.exp (-1) * (Real.exp (t / 1) / (1 + t / 1))) =
      twoSidedExpNormFactor t := by
    rw [twoSidedExpNormFactor, div_one, show t - 1 = -1 + t by ring, Real.exp_add]
    ring
  rw [hfac, inv_mul_cancel₀ hpos.ne']

/-- Real-valued density `f_t` of `|bar E_t|` on `[0, ∞)` (vanishing on `(-∞, 0)`). -/
def normTwoSidedExpAbsPDFReal (t x : ℝ) : ℝ :=
  if 0 ≤ x then
    twoSidedExpNormFactor t *
      (twoSidedExpPDFReal 1 t (twoSidedExpNormFactor t * x) +
        twoSidedExpPDFReal 1 t (-(twoSidedExpNormFactor t * x)))
  else 0

/-- Pointwise nonnegativity of `normTwoSidedExpAbsPDFReal`. -/
@[simp]
theorem normTwoSidedExpAbsPDFReal_nonneg (t x : ℝ) :
    0 ≤ normTwoSidedExpAbsPDFReal t x := by
  rw [normTwoSidedExpAbsPDFReal]
  split_ifs with hx
  · rcases le_or_gt 0 (twoSidedExpNormFactor t) with hμ | hμ
    · exact mul_nonneg hμ (add_nonneg (twoSidedExpPDFReal_nonneg _ _ _)
        (twoSidedExpPDFReal_nonneg _ _ _))
    · have h0 : ∀ y, twoSidedExpPDFReal 1 t y = 0 := by
        intro y
        have ht0 : ¬ (0 ≤ t ∧ 0 ≤ (1 : ℝ) ∧ 0 < 1 + t) := by
          intro h
          have hpos : 0 < twoSidedExpNormFactor t := twoSidedExpNormFactor_pos (by linarith)
          linarith
        rw [twoSidedExpPDFReal, ite_eq_right (fun h ↦ ht0 ⟨h.2.1, h.1, by linarith⟩)]
      simp [h0]
  · exact le_rfl

/-- For `x < 0`, `normTwoSidedExpAbsPDFReal t x` vanishes. -/
@[simp]
theorem normTwoSidedExpAbsPDFReal_of_neg {t x : ℝ} (hx : x < 0) :
    normTwoSidedExpAbsPDFReal t x = 0 :=
  ite_eq_right (not_le.mpr hx)

/-- At `t = 1` and `0 ≤ x`, `normTwoSidedExpAbsPDFReal 1 x = exp (-x)`. -/
@[simp]
theorem normTwoSidedExpAbsPDFReal_one {x : ℝ} (hx : 0 ≤ x) :
    normTwoSidedExpAbsPDFReal 1 x = Real.exp (-x) := by
  rw [normTwoSidedExpAbsPDFReal, ite_eq_left hx, twoSidedExpNormFactor_one, one_mul, one_mul]
  rcases hx.eq_or_lt with rfl | hpos
  · rw [twoSidedExpPDFReal_of_le zero_lt_one zero_le_one (by norm_num),
      twoSidedExpPDFReal_of_le zero_lt_one zero_le_one (by norm_num)]
    norm_num
  · rw [twoSidedExpPDFReal_of_le zero_lt_one zero_le_one (by linarith),
      twoSidedExpPDFReal_of_lt zero_le_one zero_lt_one (by linarith)]
    simp only [add_sub_cancel_right, div_one]
    ring

private lemma twoSidedExpNormFactor_sq_half {t : ℝ} (ht : -1 < t) :
    twoSidedExpNormFactor t * (1 + t)⁻¹ * Real.exp (t - 1) =
      (1 / 2 : ℝ) * (twoSidedExpNormFactor t) ^ 2 := by
  rw [twoSidedExpNormFactor]
  have h1t : 1 + t ≠ 0 := by linarith
  field_simp

/-- On `0 ≤ x ≤ μ_t⁻¹ (1 - t)` for `t ∈ [0, 1]`, `f_t(x) = μ_t² cosh (μ_t x)`. -/
theorem normTwoSidedExpAbsPDFReal_of_le {t x : ℝ} (ht : t ∈ Icc 0 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ (twoSidedExpNormFactor t)⁻¹ * (1 - t)) :
    normTwoSidedExpAbsPDFReal t x =
      (twoSidedExpNormFactor t) ^ 2 * Real.cosh (twoSidedExpNormFactor t * x) := by
  set μ := twoSidedExpNormFactor t
  have hμ : 0 < μ := twoSidedExpNormFactor_pos (by linarith [ht.1])
  have hy1 : -(1 - t) ≤ μ * x := by nlinarith [ht.2]
  have hy2 : -(1 - t) ≤ -(μ * x) := by
    have hmul : μ * x ≤ 1 - t := by
      calc μ * x ≤ μ * (μ⁻¹ * (1 - t)) := mul_le_mul_of_nonneg_left hx1 hμ.le
        _ = 1 - t := by rw [← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]
    linarith
  rw [normTwoSidedExpAbsPDFReal, ite_eq_left hx0,
    twoSidedExpPDFReal_of_le zero_lt_one ht.1 hy1,
    twoSidedExpPDFReal_of_le zero_lt_one ht.1 hy2, Real.cosh_eq]
  have hexp1 : Real.exp (-(μ * x + 1 - t) / 1) = Real.exp (t - 1) * Real.exp (-(μ * x)) := by
    rw [div_one, ← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp (-(-(μ * x) + 1 - t) / 1) = Real.exp (t - 1) * Real.exp (μ * x) := by
    rw [div_one, ← Real.exp_add]
    congr 1
    ring
  rw [hexp1, hexp2]
  have hsq : μ * ((1 + t)⁻¹ * (Real.exp (t - 1) * Real.exp (-(μ * x))) +
      (1 + t)⁻¹ * (Real.exp (t - 1) * Real.exp (μ * x))) =
      (μ * (1 + t)⁻¹ * Real.exp (t - 1)) * (Real.exp (μ * x) + Real.exp (-(μ * x))) := by
    ring
  rw [hsq, twoSidedExpNormFactor_sq_half (by linarith [ht.1])]
  ring

/-- At `t = 0` and `(twoSidedExpNormFactor 0)⁻¹ < x`, `f_0(x) = μ_0 exp (-1) exp (-μ_0 x)`. -/
theorem normTwoSidedExpAbsPDFReal_zero_of_lt {x : ℝ}
    (hx1 : (twoSidedExpNormFactor 0)⁻¹ < x) :
    normTwoSidedExpAbsPDFReal 0 x =
      twoSidedExpNormFactor 0 * Real.exp (-1) * Real.exp (-(twoSidedExpNormFactor 0 * x)) := by
  set μ := twoSidedExpNormFactor 0
  have hμ : 0 < μ := twoSidedExpNormFactor_pos (by norm_num)
  have hx0 : 0 ≤ x := (lt_trans (inv_pos.mpr hμ) hx1).le
  have hy : 1 < μ * x := by
    calc 1 = μ * μ⁻¹ := (mul_inv_cancel₀ hμ.ne').symm
      _ < μ * x := mul_lt_mul_of_pos_left hx1 hμ
  rw [normTwoSidedExpAbsPDFReal, ite_eq_left hx0,
    twoSidedExpPDFReal_of_le zero_lt_one le_rfl (by linarith),
    twoSidedExpPDFReal_zero_right_of_lt zero_lt_one (by linarith)]
  simp only [add_zero, inv_one, one_mul, div_one]
  dsimp only [μ]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- For `t ∈ (0, 1)` and `μ_t⁻¹ (1 - t) < x`, `f_t(x)` matches the upper two-exponential branch. -/
theorem normTwoSidedExpAbsPDFReal_of_lt {t x : ℝ} (ht : t ∈ Ioo 0 1)
    (hx1 : (twoSidedExpNormFactor t)⁻¹ * (1 - t) < x) :
    normTwoSidedExpAbsPDFReal t x = (1 / 2 : ℝ) * (twoSidedExpNormFactor t) ^ 2 *
      (Real.exp (-(twoSidedExpNormFactor t * x)) +
        Real.exp (-(twoSidedExpNormFactor t * x) / t + 1 / t - t)) := by
  set μ := twoSidedExpNormFactor t
  have hμ : 0 < μ := twoSidedExpNormFactor_pos (by linarith [ht.1])
  have hx0 : 0 ≤ x := by
    have hnn : 0 ≤ μ⁻¹ * (1 - t) := mul_nonneg (inv_nonneg.mpr hμ.le) (by linarith [ht.2])
    exact (lt_of_le_of_lt hnn hx1).le
  have hy : 1 - t < twoSidedExpNormFactor t * x := by
    calc 1 - t = μ * (μ⁻¹ * (1 - t)) := by rw [← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]
      _ < μ * x := mul_lt_mul_of_pos_left hx1 hμ
  rw [normTwoSidedExpAbsPDFReal, ite_eq_left hx0,
    twoSidedExpPDFReal_of_le zero_lt_one ht.1.le (by linarith [ht.2]),
    twoSidedExpPDFReal_of_lt zero_le_one ht.1 (by linarith)]
  dsimp only [μ]
  have hexp1 : Real.exp (-(μ * x + 1 - t) / 1) = Real.exp (t - 1) * Real.exp (-(μ * x)) := by
    rw [div_one, ← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp ((-(μ * x) + 1 - t) / t) =
      Real.exp (t - 1) * Real.exp (-(μ * x) / t + 1 / t - t) := by
    rw [← Real.exp_add]
    congr 1
    have ht0 : t ≠ 0 := ht.1.ne'
    field_simp
    ring
  rw [hexp1, hexp2]
  have hfac : μ * ((1 + t)⁻¹ * (Real.exp (t - 1) * Real.exp (-(μ * x))) +
      (1 + t)⁻¹ * (Real.exp (t - 1) * Real.exp (-(μ * x) / t + 1 / t - t))) =
      (μ * (1 + t)⁻¹ * Real.exp (t - 1)) *
        (Real.exp (-(μ * x)) + Real.exp (-(μ * x) / t + 1 / t - t)) := by
    ring
  rw [hfac, twoSidedExpNormFactor_sq_half (by linarith [ht.1])]

/-- For `t ≥ 0`, the law of `|bar E_t|` has Lebesgue density `normTwoSidedExpAbsPDFReal t`. -/
theorem map_abs_normTwoSidedExpMeasure_eq_withDensity {t : ℝ} (ht : 0 ≤ t) :
    (normTwoSidedExpMeasure t).map abs =
      volume.withDensity fun x ↦ ENNReal.ofReal (normTwoSidedExpAbsPDFReal t x) := by
  set μ := twoSidedExpNormFactor t
  have hμ : 0 < μ := twoSidedExpNormFactor_pos (by linarith)
  have h2s : twoSidedExpMeasure 1 t = volume.withDensity (twoSidedExpPDF 1 t) :=
    twoSidedExpMeasure_eq_withDensity zero_le_one ht (by linarith)
  have hnorm : normTwoSidedExpMeasure t =
      volume.withDensity fun y ↦ ENNReal.ofReal (μ * twoSidedExpPDFReal 1 t (μ * y)) := by
    rw [normTwoSidedExpMeasure, h2s]
    have hm : (volume.withDensity (twoSidedExpPDF 1 t)).map (μ⁻¹ * ·) =
        volume.withDensity fun y ↦ ENNReal.ofReal μ * twoSidedExpPDF 1 t (μ * y) := by
      have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.mulLeft₀ μ⁻¹ (inv_ne_zero hμ.ne'))
        volume (twoSidedExpPDF 1 t)
      have hvol : volume.map (fun x : ℝ ↦ μ⁻¹ * x) = ENNReal.ofReal μ • volume := by
        simpa [← smul_eq_mul, abs_of_pos hμ] using
          Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hμ.ne')
      change (volume.withDensity (twoSidedExpPDF 1 t)).map (μ⁻¹ * ·) = _
      rw [show ((volume.withDensity (twoSidedExpPDF 1 t)).map (μ⁻¹ * ·)) =
          ((volume.withDensity (twoSidedExpPDF 1 t)).map
            (MeasurableEquiv.mulLeft₀ μ⁻¹ (inv_ne_zero hμ.ne'))) from rfl, h]
      simp only [MeasurableEquiv.coe_mulLeft₀, MeasurableEquiv.symm_mulLeft₀, inv_inv]
      rw [show (volume.map (fun x : ℝ ↦ μ⁻¹ * x)) = ENNReal.ofReal μ • volume from hvol,
        withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
      rfl
    rw [hm]
    congr 1
    ext y
    rw [twoSidedExpPDF_eq_ofReal, ENNReal.ofReal_mul hμ.le]
  rw [hnorm, TauCeti.Probability.map_abs_withDensity (by fun_prop)]
  refine withDensity_congr_ae ?_
  filter_upwards [Ioi_ae_eq_Ici (μ := volume)] with x hx
  simp only [mem_Ioi, mem_Ici] at hx
  by_cases hx0 : 0 ≤ x
  · have hxIoi : x ∈ Ioi (0 : ℝ) := hx.mpr hx0
    rw [indicator_of_mem hxIoi, normTwoSidedExpAbsPDFReal, ite_eq_left hx0]
    dsimp only [μ]
    rw [← ENNReal.ofReal_add (mul_nonneg hμ.le (twoSidedExpPDFReal_nonneg _ _ _))
      (mul_nonneg hμ.le (twoSidedExpPDFReal_nonneg _ _ _)), mul_neg, mul_add]
  · have hxIoi : x ∉ Ioi (0 : ℝ) := fun h ↦ hx0 (hx.mp h)
    rw [indicator_of_notMem hxIoi, normTwoSidedExpAbsPDFReal, ite_eq_right hx0, ENNReal.ofReal_zero]

/-- `L_p` moment functional `(E|X|^p)^(1/p)` for `p ≠ 0`, extended to `p = 0` by
`exp (E log |X|)`. -/
def measureLpNorm (μ : Measure ℝ) (p : ℝ) : ℝ :=
  if p = 0 then Real.exp (∫ x, Real.log |x| ∂μ) else (∫ x, |x| ^ p ∂μ) ^ (1 / p)

/-- Reference exponential `L_p` constant `Gamma (p + 1) ^ (1 / p)` for `p ≠ 0` and
`exp (-eulerMascheroniConstant)` at `p = 0`. -/
def expLpConst (p : ℝ) : ℝ :=
  if p = 0 then Real.exp (-Real.eulerMascheroniConstant) else Real.Gamma (p + 1) ^ (1 / p)

/-- At `t = 1`, `measureLpNorm (normTwoSidedExpMeasure 1) p = expLpConst p` for all `-1 < p`. -/
theorem measureLpNorm_normTwoSidedExpMeasure_one {p : ℝ} (hp : -1 < p) :
    measureLpNorm (normTwoSidedExpMeasure 1) p = expLpConst p := by
  have habs : (normTwoSidedExpMeasure 1).map abs = expMeasure 1 := by
    rw [map_abs_normTwoSidedExpMeasure_eq_withDensity zero_le_one, expMeasure_eq_withDensity]
    congr 1
    ext x
    rw [exponentialPDF_eq, one_mul, one_mul]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, normTwoSidedExpAbsPDFReal_one hx]
    · rw [ite_eq_right hx, normTwoSidedExpAbsPDFReal_of_neg (not_le.mp hx)]
  by_cases hp0 : p = 0
  · subst hp0
    rw [measureLpNorm, ite_eq_left rfl, expLpConst, ite_eq_left rfl]
    have hint : ∫ x, Real.log |x| ∂normTwoSidedExpMeasure 1 = ∫ y, Real.log y ∂expMeasure 1 := by
      rw [← habs, integral_map (by fun_prop) (by fun_prop)]
    rw [hint, integral_log_expMeasure one_pos, Real.log_one, sub_zero]
  · rw [measureLpNorm, ite_eq_right hp0, expLpConst, ite_eq_right hp0]
    have hint : ∫ x, |x| ^ p ∂normTwoSidedExpMeasure 1 = ∫ y, y ^ p ∂expMeasure 1 := by
      rw [← habs, integral_map (by fun_prop) (by fun_prop)]
    rw [hint, integral_rpow_expMeasure one_pos hp, Real.one_rpow, div_one, add_comm 1 p]

/-- Exact evaluations of `measureLpNorm (normTwoSidedExpMeasure 1)` at `p = 1, 2, 3`. -/
theorem measureLpNorm_normTwoSidedExpMeasure_one_apply :
    measureLpNorm (normTwoSidedExpMeasure 1) 1 = 1 ∧
      measureLpNorm (normTwoSidedExpMeasure 1) 2 = √2 ∧
      measureLpNorm (normTwoSidedExpMeasure 1) 3 = (6 : ℝ) ^ (1 / 3 : ℝ) := by
  have h1 : measureLpNorm (normTwoSidedExpMeasure 1) 1 = 1 := by
    rw [measureLpNorm_normTwoSidedExpMeasure_one (by norm_num), expLpConst,
      ite_eq_right (by norm_num)]
    norm_num
  have h2 : measureLpNorm (normTwoSidedExpMeasure 1) 2 = √2 := by
    rw [measureLpNorm_normTwoSidedExpMeasure_one (by norm_num), expLpConst,
      ite_eq_right (by norm_num)]
    norm_num
    rw [Real.sqrt_eq_rpow]
  have h3 : measureLpNorm (normTwoSidedExpMeasure 1) 3 = (6 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [measureLpNorm_normTwoSidedExpMeasure_one (by norm_num), expLpConst,
      ite_eq_right (by norm_num)]
    norm_num
  exact ⟨h1, h2, h3⟩

/-! ### Section 5: Explicit `L_p` Moment Formula and Continuity -/

private lemma ae_pos_expMeasure_one : ∀ᵐ x ∂expMeasure (1 : ℝ), 0 < x := by
  have hpdf : exponentialPDF 1 =
      fun x : ℝ ↦ ENNReal.ofReal (if 0 ≤ x then 1 * Real.exp (-(1 * x)) else 0) :=
    funext (exponentialPDF_eq (r := 1))
  have hmeas : Measurable (exponentialPDF 1) := by
    rw [hpdf]
    exact (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).ennreal_ofReal
  rw [expMeasure_eq_withDensity, ae_iff,
    withDensity_apply _ (measurableSet_setOfPred.mpr (by fun_prop)),
    lintegral_eq_zero_iff hmeas]
  filter_upwards [ae_restrict_mem (measurableSet_setOfPred.mpr (by fun_prop)),
    compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx hne
  have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp hx) hne
  simp [hpdf, not_le.mpr hlt]

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * Real.exp (-(r * x))) (Ioi 0) := by
  have hgam : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((p + 1) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith)
  have hcomp : IntegrableOn (fun x : ℝ ↦ Real.exp (-(r * x)) * (r * x) ^ ((p + 1) - 1))
      (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ ((p + 1) - 1)) 0 hr).mpr (by simpa using hgam)
    simpa using h
  refine IntegrableOn.congr_fun (Integrable.const_mul hcomp (r ^ (-p))) (fun x hx ↦ ?_)
    measurableSet_Ioi
  have hx0 : 0 < x := mem_Ioi.mp hx
  simp only [add_sub_cancel_right]
  rw [Real.mul_rpow hr.le hx0.le]
  have hrpow : r ^ (-p) * r ^ p = 1 := by
    rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  calc r ^ (-p) * (Real.exp (-(r * x)) * (r ^ p * x ^ p))
      = (r ^ (-p) * r ^ p) * (x ^ p * Real.exp (-(r * x))) := by ring
    _ = x ^ p * Real.exp (-(r * x)) := by rw [hrpow, one_mul]

private lemma integrable_rpow_expMeasure_one {p : ℝ} (hp : -1 < p) :
    Integrable (fun x : ℝ ↦ x ^ p) (expMeasure 1) := by
  have hpdf : exponentialPDF 1 =
      fun x : ℝ ↦ ENNReal.ofReal (if 0 ≤ x then 1 * Real.exp (-(1 * x)) else 0) :=
    funext (exponentialPDF_eq (r := 1))
  rw [expMeasure_eq_withDensity, hpdf, integrable_withDensity_iff
    (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).ennreal_ofReal (by simp)]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  have hIic : IntegrableOn (fun x : ℝ ↦ x ^ p * (exponentialPDF 1 x).toReal) (Iic 0) := by
    rw [integrableOn_congr_set_ae (Iio_ae_eq_Iic (μ := volume)).symm]
    refine (integrableOn_zero (μ := volume) (s := Iio 0)).congr_fun
      (fun x hx ↦ ?_) measurableSet_Iio
    simp [hpdf, not_le.mpr (mem_Iio.mp hx)]
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ p * (exponentialPDF 1 x).toReal) (Ioi 0) := by
    refine IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_neg_mul_Ioi hp one_pos)
      (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := mem_Ioi.mp hx
    simp [hpdf, hx0.le, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [hpdf] at hIic hIoi
  exact hIic.union hIoi

/-- For `t ∈ [0, 1]` and `-1 < p`, `|x| ^ p` is integrable with respect to `twoSidedExpMeasure 1 t`.
-/
theorem integrable_abs_rpow_twoSidedExpMeasure_one {t p : ℝ} (ht : t ∈ Icc 0 1) (hp : -1 < p) :
    Integrable (fun x : ℝ ↦ |x| ^ p) (twoSidedExpMeasure 1 t) := by
  rw [twoSidedExpMeasure_eq_withDensity zero_le_one ht.1 (by linarith [ht.1]),
    show twoSidedExpPDF 1 t = fun x ↦ ENNReal.ofReal (twoSidedExpPDFReal 1 t x) from rfl,
    integrable_withDensity_ofReal_iff (measurable_twoSidedExpPDFReal 1 t).aemeasurable
      (ae_of_all _ (twoSidedExpPDFReal_nonneg 1 t))]
  simp_rw [smul_eq_mul]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := t - 1)]
  have hIoi : IntegrableOn (fun x : ℝ ↦ twoSidedExpPDFReal 1 t x * |x| ^ p) (Ioi (t - 1)) := by
    rw [← Ioc_union_Ioi_eq_Ioi (sub_nonpos.mpr ht.2)]
    have hIoc : IntegrableOn (fun x : ℝ ↦ twoSidedExpPDFReal 1 t x * |x| ^ p) (Ioc (t - 1) 0) := by
      have hint0 : IntervalIntegrable (fun u : ℝ ↦ u ^ p * Real.exp u) volume 0 (1 - t) :=
        (intervalIntegral.intervalIntegrable_rpow' hp).mul_continuousOn
          Real.continuous_exp.continuousOn
      have hint1 : IntervalIntegrable (fun x : ℝ ↦ (-x) ^ p * Real.exp (-x)) volume (t - 1) 0 := by
        rw [IntervalIntegrable.iff_comp_neg, neg_zero, show -(t - 1) = 1 - t by ring]
        simpa only [neg_neg] using hint0.symm
      have hint2 : IntegrableOn (fun x : ℝ ↦ (-x) ^ p * Real.exp (-x)) (Ioc (t - 1) 0) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonpos.mpr ht.2)).1 hint1
      refine IntegrableOn.congr_fun (Integrable.const_mul hint2 (Real.exp (t - 1) / (1 + t)))
        (fun x hx ↦ ?_) measurableSet_Ioc
      have h2s := twoSidedExpPDFReal_of_le zero_lt_one ht.1 (by linarith [hx.1] : -(1 - t) ≤ x)
      rw [h2s, abs_of_nonpos hx.2, div_one,
        show -(x + 1 - t) = (t - 1) + (-x) by ring, Real.exp_add]
      ring
    have hIoi0 : IntegrableOn (fun x : ℝ ↦ twoSidedExpPDFReal 1 t x * |x| ^ p) (Ioi 0) := by
      refine IntegrableOn.congr_fun
        (Integrable.const_mul (integrableOn_rpow_mul_exp_neg_mul_Ioi hp one_pos)
          (Real.exp (t - 1) / (1 + t))) (fun x hx ↦ ?_) measurableSet_Ioi
      have hx0 : 0 < x := mem_Ioi.mp hx
      have h2s := twoSidedExpPDFReal_of_le zero_lt_one ht.1 (by linarith [ht.2] : -(1 - t) ≤ x)
      rw [h2s, abs_of_pos hx0, div_one, one_mul,
        show -(x + 1 - t) = (t - 1) + (-x) by ring, Real.exp_add]
      ring
    exact hIoc.union hIoi0
  have hIic : IntegrableOn (fun x : ℝ ↦ twoSidedExpPDFReal 1 t x * |x| ^ p) (Iic (t - 1)) := by
    rw [integrableOn_congr_set_ae (Iio_ae_eq_Iic (μ := volume)).symm]
    rcases ht.1.eq_or_lt with rfl | ht0
    · refine (integrableOn_zero (μ := volume) (s := Iio (0 - 1))).congr_fun
        (fun x hx ↦ ?_) measurableSet_Iio
      rw [twoSidedExpPDFReal_zero_right_of_lt zero_lt_one (by linarith [mem_Iio.mp hx]), zero_mul]
    · have hint0 : IntegrableOn (fun u : ℝ ↦ u ^ p * Real.exp (-(t⁻¹ * u))) (Ioi (1 - t)) :=
        (integrableOn_rpow_mul_exp_neg_mul_Ioi hp (inv_pos.mpr ht0)).mono_set
          (Ioi_subset_Ioi (sub_nonneg.mpr ht.2))
      have hint1 : IntegrableOn (fun x : ℝ ↦ (-x) ^ p * Real.exp (t⁻¹ * x)) (Iic (t - 1)) := by
        rw [IntegrableOn, ← Measure.map_neg_eq_self (volume : Measure ℝ),
          Measure.restrict_map measurable_neg measurableSet_Iic,
          integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
        have hpre : Neg.neg ⁻¹' Iic (t - 1) = Ici (1 - t) := by
          ext u
          simp only [mem_preimage, mem_Iic, mem_Ici]
          constructor <;> intro <;> linarith
        rw [hpre]
        change IntegrableOn (fun u : ℝ ↦ (- -u) ^ p * Real.exp (t⁻¹ * -u)) (Ici (1 - t))
        rw [integrableOn_congr_set_ae (Ioi_ae_eq_Ici (μ := volume)).symm]
        refine IntegrableOn.congr_fun hint0 (fun u _ ↦ ?_) measurableSet_Ioi
        simp
      have hint2 : IntegrableOn (fun x : ℝ ↦ (-x) ^ p * Real.exp (t⁻¹ * x)) (Iio (t - 1)) :=
        hint1.mono_set Iio_subset_Iic_self
      refine IntegrableOn.congr_fun
        (Integrable.const_mul hint2 ((1 + t)⁻¹ * Real.exp ((1 - t) / t)))
        (fun x hx ↦ ?_) measurableSet_Iio
      have hxlt : x < -(1 - t) := by linarith [mem_Iio.mp hx]
      have hxle : x ≤ 0 := by linarith [ht.2]
      have h2s := twoSidedExpPDFReal_of_lt zero_le_one ht0 hxlt
      rw [h2s, abs_of_nonpos hxle,
        show (x + 1 - t) / t = (1 - t) / t + t⁻¹ * x by field_simp; ring, Real.exp_add]
      ring
  exact hIic.union hIoi

/-- Explicit formula for `E|X_{1,t}|^p` (`t ∈ [0, 1]`, `-1 < p`). -/
theorem integral_abs_rpow_twoSidedExpMeasure_one {t p : ℝ} (ht : t ∈ Icc 0 1) (hp : -1 < p) :
    ∫ x, |x| ^ p ∂twoSidedExpMeasure 1 t =
      (Real.exp (t - 1) / (1 + t)) *
        ((∫ x in (0 : ℝ)..(1 - t), x ^ p * Real.exp x) + Real.Gamma (p + 1)) +
      (t / (1 + t)) * ∫ x, (t * x + (1 - t)) ^ p ∂expMeasure 1 := by
  have hint_all : Integrable (fun x : ℝ ↦ twoSidedExpPDFReal 1 t x * |x| ^ p) := by
    have h := integrable_abs_rpow_twoSidedExpMeasure_one ht hp
    rw [twoSidedExpMeasure_eq_withDensity zero_le_one ht.1 (by linarith [ht.1]),
      show twoSidedExpPDF 1 t = fun x ↦ ENNReal.ofReal (twoSidedExpPDFReal 1 t x) from rfl,
      integrable_withDensity_ofReal_iff (measurable_twoSidedExpPDFReal 1 t).aemeasurable
        (ae_of_all _ (twoSidedExpPDFReal_nonneg 1 t))] at h
    simpa [smul_eq_mul] using h
  rw [twoSidedExpMeasure_eq_withDensity zero_le_one ht.1 (by linarith [ht.1]),
    show twoSidedExpPDF 1 t = fun x ↦ ENNReal.ofReal (twoSidedExpPDFReal 1 t x) from rfl,
    integral_withDensity_ofReal (measurable_twoSidedExpPDFReal 1 t).aemeasurable
      (ae_of_all _ (twoSidedExpPDFReal_nonneg 1 t))]
  simp_rw [smul_eq_mul]
  rw [← integral_add_compl (s := Iic (t - 1)) measurableSet_Iic hint_all, compl_Iic]
  have hIoi : ∫ x in Ioi (t - 1), twoSidedExpPDFReal 1 t x * |x| ^ p =
      (Real.exp (t - 1) / (1 + t)) *
        ((∫ x in (0 : ℝ)..(1 - t), x ^ p * Real.exp x) + Real.Gamma (p + 1)) := by
    have hdisj : Disjoint (Ioc (t - 1) 0) (Ioi 0) := Ioc_disjoint_Ioi_same
    rw [← Ioc_union_Ioi_eq_Ioi (sub_nonpos.mpr ht.2),
      setIntegral_union hdisj measurableSet_Ioi
        (hint_all.integrableOn.mono_set Ioc_subset_Ioi_self)
        (hint_all.integrableOn.mono_set (Ioi_subset_Ioi (sub_nonpos.mpr ht.2)))]
    have h1 : ∫ x in Ioc (t - 1) 0, twoSidedExpPDFReal 1 t x * |x| ^ p =
        (Real.exp (t - 1) / (1 + t)) * ∫ x in (0 : ℝ)..(1 - t), x ^ p * Real.exp x := by
      have hcongr : EqOn (fun x : ℝ ↦ twoSidedExpPDFReal 1 t x * |x| ^ p)
          (fun x : ℝ ↦ (Real.exp (t - 1) / (1 + t)) * ((-x) ^ p * Real.exp (-x)))
          (Ioc (t - 1) 0) := by
        intro x hx
        dsimp only
        have h2s := twoSidedExpPDFReal_of_le zero_lt_one ht.1 (by linarith [hx.1] : -(1 - t) ≤ x)
        rw [h2s, abs_of_nonpos hx.2, div_one,
          show -(x + 1 - t) = (t - 1) + (-x) by ring, Real.exp_add]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
        ← intervalIntegral.integral_of_le (sub_nonpos.mpr ht.2)]
      congr 1
      simpa [neg_sub] using
        (intervalIntegral.integral_comp_neg (a := t - 1) (b := 0)
          (fun u : ℝ ↦ u ^ p * Real.exp u))
    have h2 : ∫ x in Ioi (0 : ℝ), twoSidedExpPDFReal 1 t x * |x| ^ p =
        (Real.exp (t - 1) / (1 + t)) * Real.Gamma (p + 1) := by
      have hcongr : EqOn (fun x : ℝ ↦ twoSidedExpPDFReal 1 t x * |x| ^ p)
          (fun x : ℝ ↦ (Real.exp (t - 1) / (1 + t)) * (x ^ ((p + 1) - 1) * Real.exp (-(1 * x))))
          (Ioi 0) := by
        intro x hx
        dsimp only
        have hx0 : 0 < x := mem_Ioi.mp hx
        have h2s := twoSidedExpPDFReal_of_le zero_lt_one ht.1 (by linarith [ht.2] : -(1 - t) ≤ x)
        rw [h2s, abs_of_pos hx0, div_one, one_mul, add_sub_cancel_right,
          show -(x + 1 - t) = (t - 1) + (-x) by ring, Real.exp_add]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) one_pos]
      simp
    rw [h1, h2, mul_add]
  have hIic : ∫ x in Iic (t - 1), twoSidedExpPDFReal 1 t x * |x| ^ p =
      (t / (1 + t)) * ∫ x, (t * x + (1 - t)) ^ p ∂expMeasure 1 := by
    rw [Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := volume)).symm]
    rcases ht.1.eq_or_lt with rfl | ht0
    · have h0 : ∫ x in Iio (0 - 1 : ℝ), twoSidedExpPDFReal 1 0 x * |x| ^ p = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        rw [twoSidedExpPDFReal_zero_right_of_lt zero_lt_one (by linarith [mem_Iio.mp hx]), zero_mul]
      simpa using h0
    · have hcongr : EqOn (fun x : ℝ ↦ twoSidedExpPDFReal 1 t x * |x| ^ p)
          (fun x : ℝ ↦ (1 + t)⁻¹ * (Real.exp ((x + 1 - t) / t) * (-x) ^ p)) (Iio (t - 1)) := by
        intro x hx
        dsimp only
        have hxlt : x < -(1 - t) := by linarith [mem_Iio.mp hx]
        have hxle : x ≤ 0 := by linarith [ht.2]
        have h2s := twoSidedExpPDFReal_of_lt zero_le_one ht0 hxlt
        rw [h2s, abs_of_nonpos hxle]
        ring
      rw [setIntegral_congr_fun measurableSet_Iio hcongr, integral_const_mul,
        Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := volume))]
      have hneg : ∫ x in Iic (t - 1), Real.exp ((x + 1 - t) / t) * (-x) ^ p =
          ∫ u in Ioi (1 - t), Real.exp (-(u - (1 - t)) / t) * u ^ p := by
        have h := integral_comp_neg_Iic (t - 1)
          (fun u : ℝ ↦ Real.exp ((-u + 1 - t) / t) * u ^ p)
        simp only [neg_neg, neg_sub] at h
        refine h.trans (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_)
        congr 2
        ring
      have hmap : (expMeasure 1).map (fun y : ℝ ↦ (1 - t) + t * y) =
          volume.withDensity fun u ↦
            ENNReal.ofReal (if 1 - t < u then t⁻¹ * Real.exp (-(u - (1 - t)) / t) else 0) := by
        have hfn : (fun y : ℝ ↦ (1 - t) + t * y) =
            (fun x : ℝ ↦ x + (1 - t)) ∘ (fun x : ℝ ↦ t * x) :=
          funext fun y ↦ add_comm (1 - t) (t * y)
        have hcomp : (expMeasure 1).map (fun y : ℝ ↦ (1 - t) + t * y) =
            ((expMeasure 1).map (t * ·)).map (· + (1 - t)) := by
          rw [hfn, Measure.map_map (by fun_prop) (by fun_prop)]
        have hscale : (expMeasure 1).map (t * ·) = expMeasure t⁻¹ := by
          rw [expMeasure_map_const_mul ht0, one_div]
        rw [hcomp, hscale, expMeasure_eq_withDensity, Measure.map_add_right_withDensity]
        refine withDensity_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 - t))] with u hu_ne
        rw [exponentialPDF_eq (r := t⁻¹)]
        rcases lt_or_gt_of_ne hu_ne with hlt | hgt
        · have hu1 : ¬ (1 - t < u) := not_lt.mpr hlt.le
          have hu0 : ¬ (0 ≤ u - (1 - t)) := by linarith
          rw [ite_eq_right hu1, ite_eq_right hu0]
        · have hu0 : 0 ≤ u - (1 - t) := sub_nonneg.mpr hgt.le
          rw [ite_eq_left hgt, ite_eq_left hu0]
          congr 1
          congr 2
          ring
      have hint_exp : ∫ y, (t * y + (1 - t)) ^ p ∂expMeasure 1 =
          t⁻¹ * ∫ u in Ioi (1 - t), Real.exp (-(u - (1 - t)) / t) * u ^ p := by
        have h1 : (fun y : ℝ ↦ (t * y + (1 - t)) ^ p) =
            fun y : ℝ ↦ ((1 - t) + t * y) ^ p := by ext y; ring_nf
        rw [h1, ← integral_map (μ := expMeasure 1) (φ := fun y : ℝ ↦ (1 - t) + t * y)
            (f := fun u : ℝ ↦ u ^ p)
            (by fun_prop) (continuous_id.measurable.pow_const p).aestronglyMeasurable,
          hmap, integral_withDensity_ofReal
            (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).aemeasurable
            (ae_of_all _ fun u ↦ by
              dsimp only
              split_ifs
              · exact mul_nonneg (inv_pos.mpr ht0).le (Real.exp_pos _).le
              · exact le_rfl)]
        have hfun : (fun u : ℝ ↦
            (if 1 - t < u then t⁻¹ * Real.exp (-(u - (1 - t)) / t) else 0) • u ^ p) =
            (Ioi (1 - t)).indicator
              (fun u : ℝ ↦ t⁻¹ * (Real.exp (-(u - (1 - t)) / t) * u ^ p)) := by
          ext u
          by_cases hu : 1 - t < u
          · simp [hu, mul_assoc]
          · simp [hu]
        rw [hfun, integral_indicator measurableSet_Ioi, integral_const_mul]
      rw [hneg, hint_exp]
      have htne : t ≠ 0 := ht0.ne'
      field_simp
  rw [hIic, hIoi, add_comm]

/-- For `t ∈ [0, 1]` and `-1 < p`, `|x| ^ p` is integrable with respect to
`normTwoSidedExpMeasure t`. -/
theorem integrable_abs_rpow_normTwoSidedExpMeasure {t p : ℝ} (ht : t ∈ Icc 0 1) (hp : -1 < p) :
    Integrable (fun x : ℝ ↦ |x| ^ p) (normTwoSidedExpMeasure t) := by
  have hpos : 0 < twoSidedExpNormFactor t := twoSidedExpNormFactor_pos (by linarith [ht.1])
  rw [normTwoSidedExpMeasure, integrable_map_measure
    (continuous_abs.measurable.pow_const p).aestronglyMeasurable (by fun_prop)]
  change Integrable (fun x : ℝ ↦ |(twoSidedExpNormFactor t)⁻¹ * x| ^ p) (twoSidedExpMeasure 1 t)
  have hfun : (fun x : ℝ ↦ |(twoSidedExpNormFactor t)⁻¹ * x| ^ p) =
      fun x : ℝ ↦ (twoSidedExpNormFactor t)⁻¹ ^ p * |x| ^ p := by
    ext x
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos),
      Real.mul_rpow (inv_pos.mpr hpos).le (abs_nonneg x)]
  rw [hfun]
  exact (integrable_abs_rpow_twoSidedExpMeasure_one ht hp).const_mul _

/-- Scaling relation between `E|bar E_t|^p` and `E|X_{1,t}|^p`. -/
theorem integral_abs_rpow_normTwoSidedExpMeasure {t p : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t =
      (twoSidedExpNormFactor t) ^ (-p) * ∫ x, |x| ^ p ∂twoSidedExpMeasure 1 t := by
  have hpos : 0 < twoSidedExpNormFactor t := twoSidedExpNormFactor_pos (by linarith [ht.1])
  rw [normTwoSidedExpMeasure, integral_map (by fun_prop)
    (continuous_abs.measurable.pow_const p).aestronglyMeasurable]
  have hfun : (fun x : ℝ ↦ |(twoSidedExpNormFactor t)⁻¹ * x| ^ p) =
      fun x : ℝ ↦ (twoSidedExpNormFactor t) ^ (-p) * |x| ^ p := by
    ext x
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos),
      Real.mul_rpow (inv_pos.mpr hpos).le (abs_nonneg x),
      ← Real.rpow_neg_one, ← Real.rpow_mul hpos.le, neg_one_mul]
  rw [hfun, integral_const_mul]

/-- For every `q > -1`, `t ↦ E|bar E_t|^q` is continuous on `[0, 1]`. -/
theorem continuousOn_integral_abs_rpow_normTwoSidedExpMeasure {q : ℝ} (hq : -1 < q) :
    ContinuousOn (fun t : ℝ ↦ ∫ x, |x| ^ q ∂normTwoSidedExpMeasure t) (Icc 0 1) := by
  have hfac_cont : ContinuousOn (fun t : ℝ ↦ (twoSidedExpNormFactor t) ^ (-q)) (Icc 0 1) := by
    refine ContinuousOn.rpow_const ?_ (fun t ht ↦ Or.inl (twoSidedExpNormFactor_pos
      (by linarith [ht.1])).ne')
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).rexp).div
      (continuousOn_const.add continuousOn_id) (fun t ht ↦ by linarith [ht.1])
  have h1_cont : ContinuousOn (fun t : ℝ ↦ Real.exp (t - 1) / (1 + t)) (Icc 0 1) :=
    (continuousOn_id.sub continuousOn_const).rexp.div
      (continuousOn_const.add continuousOn_id) (fun t ht ↦ by linarith [ht.1])
  have h2_cont : ContinuousOn (fun t : ℝ ↦ ∫ x in (0 : ℝ)..(1 - t), x ^ q * Real.exp x)
      (Icc 0 1) := by
    have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ q * Real.exp x) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' hq).mul_continuousOn
        Real.continuous_exp.continuousOn
    have hion : IntegrableOn (fun x : ℝ ↦ x ^ q * Real.exp x) (uIcc 0 1) volume := by
      rw [uIcc_of_le zero_le_one]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hint
    have hprim : ContinuousOn (fun u : ℝ ↦ ∫ x in (0 : ℝ)..u, x ^ q * Real.exp x) (Icc 0 1) :=
      uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
        intervalIntegral.continuousOn_primitive_interval hion
    exact hprim.comp (continuousOn_const.sub continuousOn_id)
      (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have h3_cont : ContinuousOn (fun t : ℝ ↦ ∫ x, (t * x + (1 - t)) ^ q ∂expMeasure 1)
      (Icc 0 1) := by
    refine continuousOn_of_dominated (μ := expMeasure 1)
      (bound := fun x : ℝ ↦ x ^ q + 1) ?_ ?_ ?_ ?_
    · intro t _
      exact (by fun_prop : Measurable fun x : ℝ ↦ (t * x + (1 - t)) ^ q).aestronglyMeasurable
    · intro t ht
      filter_upwards [ae_pos_expMeasure_one] with x hx
      have hpos : 0 < t * x + (1 - t) := by
        rcases le_or_gt x 1 with hx1 | hx1
        · have h1 : (1 - t) * x ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hx1 (by linarith [ht.2])
          linarith
        · have h1 : t * 1 ≤ t * x := mul_le_mul_of_nonneg_left hx1.le ht.1
          linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
      have hxp : 0 ≤ x ^ q := Real.rpow_nonneg hx.le _
      rcases le_or_gt 0 q with hq0 | hq0 <;> rcases le_total x 1 with hx1 | hx1
      · have hle : t * x + (1 - t) ≤ 1 := by
          have h1 : t * x ≤ t * 1 := mul_le_mul_of_nonneg_left hx1 ht.1
          linarith
        linarith [Real.rpow_le_one hpos.le hle hq0]
      · have hle : t * x + (1 - t) ≤ x := by
          have h1 : (1 - t) * 1 ≤ (1 - t) * x :=
            mul_le_mul_of_nonneg_left hx1 (by linarith [ht.2])
          linarith
        linarith [Real.rpow_le_rpow hpos.le hle hq0]
      · have hle : x ≤ t * x + (1 - t) := by
          have h1 : (1 - t) * x ≤ (1 - t) * 1 :=
            mul_le_mul_of_nonneg_left hx1 (by linarith [ht.2])
          linarith
        linarith [Real.rpow_le_rpow_of_nonpos hx hle hq0.le]
      · have hle : 1 ≤ t * x + (1 - t) := by
          have h1 : t * 1 ≤ t * x := mul_le_mul_of_nonneg_left hx1 ht.1
          linarith
        linarith [Real.rpow_le_one_of_one_le_of_nonpos hle hq0.le]
    · have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
      exact (integrable_rpow_expMeasure_one hq).add (integrable_const 1)
    · filter_upwards [ae_pos_expMeasure_one] with x hx
      refine ContinuousOn.rpow_const
        ((continuousOn_id.mul continuousOn_const).add (continuousOn_const.sub continuousOn_id))
        fun t ht ↦ Or.inl ?_
      rcases le_or_gt x 1 with hx1 | hx1
      · have : x ≤ t * x + (1 - t) := by nlinarith [ht.1, ht.2]
        linarith
      · have : (1 : ℝ) ≤ t * x + (1 - t) := by nlinarith [ht.1, ht.2]
        linarith
  have h4_cont : ContinuousOn (fun t : ℝ ↦ t / (1 + t)) (Icc 0 1) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id) (fun t ht ↦ by linarith [ht.1])
  have hmain : ContinuousOn (fun t : ℝ ↦
      (twoSidedExpNormFactor t) ^ (-q) *
        ((Real.exp (t - 1) / (1 + t)) *
          ((∫ x in (0 : ℝ)..(1 - t), x ^ q * Real.exp x) + Real.Gamma (q + 1)) +
        (t / (1 + t)) * ∫ x, (t * x + (1 - t)) ^ q ∂expMeasure 1)) (Icc 0 1) :=
    hfac_cont.mul ((h1_cont.mul (h2_cont.add continuousOn_const)).add (h4_cont.mul h3_cont))
  refine hmain.congr fun t ht ↦ ?_
  rw [integral_abs_rpow_normTwoSidedExpMeasure ht,
    integral_abs_rpow_twoSidedExpMeasure_one ht hq]

end ProbabilityTheory

end
