module

public import PaperLib.Probability.Concentration.KmtRademacherQuantile
public import PaperLib.Probability.Concentration.KmtQuantileCoupling
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate

/-!
# Cramér–Berry–Esseen Quantile Tail Bounds for Rademacher Linear Combinations

This module proves uniform Cramér relative tail approximations and same-variance quadratic
quantile deviation bounds for Rademacher linear combinations `∑ j : Fin k, ε_j * d j` with
bounded entries `|d j| ≤ M` (`radSumLaw k d`).

## Main results

* `radSumLaw_tilted_berry_esseen_le`: Non-i.i.d. Berry–Esseen bound for the exponentially tilted
  Rademacher sum law `(radSumLaw k d).tilted (h * ·)` via product tilted Boolean measures.
* `rad_cramer_rel_tail_bounds`: Uniform Cramér relative tail approximation for `radSumLaw k d`
  on `0 < a ≤ c₂ * V`.
* `rad_quantile_both_same_var_dev_le`: Uniform quadratic deviation bounds for both the lower
  and upper quantiles of `radSumLaw k d` on the moderate-deviation window `|y| ≤ c₁ * V`.
* `rad_quantile_same_var_dev_le`: Uniform quadratic quantile deviation bound
  `|Q(Φ_V(y)) - y| ≤ D * (1 + y^2 / V)` on the moderate-deviation window `|y| ≤ c₁ * V`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Elementary `tanh`, `sech`, and `log ∘ cosh` Inequalities -/

section TanhCalculus

private lemma hasDerivAt_sinh_aux (u : ℝ) : HasDerivAt Real.sinh (Real.cosh u) u := by
  have h1 := ((Real.hasDerivAt_exp u).sub
    ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))).div_const (2 : ℝ)
  convert h1 using 1
  · ext x; exact Real.sinh_eq x
  · rw [Real.cosh_eq]; ring

private lemma hasDerivAt_cosh_aux (u : ℝ) : HasDerivAt Real.cosh (Real.sinh u) u := by
  have h1 := ((Real.hasDerivAt_exp u).add
    ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))).div_const (2 : ℝ)
  convert h1 using 1
  · ext x; exact Real.cosh_eq x
  · rw [Real.sinh_eq]; ring

private lemma hasDerivAt_tanh (u : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh u ^ 2)⁻¹) u := by
  have hdef : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [hdef]
  have hd := (hasDerivAt_sinh_aux u).div (hasDerivAt_cosh_aux u) (Real.cosh_pos u).ne'
  have hnum : Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u = 1 := by
    have h := Real.cosh_sq_sub_sinh_sq u
    linarith [sq (Real.cosh u), sq (Real.sinh u)]
  rwa [hnum, one_div] at hd

private lemma inv_cosh_sq_eq_one_sub_tanh_sq (u : ℝ) :
    (Real.cosh u ^ 2)⁻¹ = 1 - Real.tanh u ^ 2 := by
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have h := Real.cosh_sq_sub_sinh_sq u
  field_simp [hc]
  linarith

private lemma tanh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.tanh u := by
  rw [Real.tanh_eq_sinh_div_cosh]
  refine div_nonneg ?_ (Real.cosh_pos u).le
  rw [Real.sinh_eq]
  have : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma tanh_le_one (u : ℝ) : Real.tanh u ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos u)]
  rw [Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-u)]

private lemma neg_one_le_tanh (u : ℝ) : -1 ≤ Real.tanh u := by
  have h := tanh_le_one (-u)
  rw [Real.tanh_neg] at h
  linarith

private lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 :=
  abs_le.mpr ⟨neg_one_le_tanh u, tanh_le_one u⟩

private lemma tanh_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ t - Real.tanh t) (Real.tanh x ^ 2) x := fun x ↦ by
    have hd := (hasDerivAt_id x).sub (hasDerivAt_tanh x)
    have heq : 1 - (Real.cosh x ^ 2)⁻¹ = Real.tanh x ^ 2 := by
      linarith [inv_cosh_sq_eq_one_sub_tanh_sq x]
    rwa [heq] at hd
  have hmono : MonotoneOn (fun t ↦ t - Real.tanh t) (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      fun x _ ↦ ?_
    rw [(hderiv x).deriv]
    exact sq_nonneg _
  have h0 : (0 : ℝ) - Real.tanh 0 ≤ u - Real.tanh u := hmono (le_refl 0) hu hu
  simp only [Real.tanh_zero, sub_zero] at h0
  linarith

private lemma abs_tanh_le_abs (u : ℝ) : |Real.tanh u| ≤ |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg (tanh_nonneg_of_nonneg hu), abs_of_nonneg hu]
    exact tanh_le_self_of_nonneg hu
  · have h1 : Real.tanh (-u) ≤ -u := tanh_le_self_of_nonneg (neg_nonneg.mpr hu)
    rw [Real.tanh_neg] at h1
    rw [abs_of_nonpos (by
      have := tanh_nonneg_of_nonneg (neg_nonneg.mpr hu)
      rw [Real.tanh_neg] at this; linarith), abs_of_nonpos hu]
    linarith

private lemma one_sub_sq_le_inv_cosh_sq (u : ℝ) : 1 - u ^ 2 ≤ (Real.cosh u ^ 2)⁻¹ := by
  rw [inv_cosh_sq_eq_one_sub_tanh_sq]
  have h : Real.tanh u ^ 2 ≤ u ^ 2 := by
    have h1 := abs_tanh_le_abs u
    nlinarith [sq_abs (Real.tanh u), sq_abs u, abs_nonneg (Real.tanh u), abs_nonneg u]
  linarith

private lemma inv_cosh_sq_le_one (u : ℝ) : (Real.cosh u ^ 2)⁻¹ ≤ 1 := by
  rw [inv_cosh_sq_eq_one_sub_tanh_sq]
  linarith [sq_nonneg (Real.tanh u)]

private lemma self_sub_cube_div_three_le_tanh {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 3 ≤ Real.tanh u := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t ↦ Real.tanh t - (t - t ^ 3 / 3))
        ((Real.cosh x ^ 2)⁻¹ - (1 - x ^ 2)) x := fun x ↦ by
    have h1 := hasDerivAt_tanh x
    have h2 : HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 3) (1 - x ^ 2) x := by
      have hp := ((hasDerivAt_pow 3 x).div_const (3 : ℝ))
      have hd := (hasDerivAt_id x).sub hp
      convert hd using 1
      · ext t; simp
      · norm_num
    exact h1.sub h2
  have hmono : MonotoneOn (fun t ↦ Real.tanh t - (t - t ^ 3 / 3)) (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      fun x _ ↦ ?_
    rw [(hderiv x).deriv]
    linarith [one_sub_sq_le_inv_cosh_sq x]
  have h0 := hmono (le_refl 0) hu hu
  simp only [Real.tanh_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at h0
  linarith

private lemma half_sq_sub_pow_four_div_twelve_le_log_cosh (u : ℝ) :
    u ^ 2 / 2 - u ^ 4 / 12 ≤ Real.log (Real.cosh u) := by
  suffices hpos : ∀ v : ℝ, 0 ≤ v → v ^ 2 / 2 - v ^ 4 / 12 ≤ Real.log (Real.cosh v) by
    rcases le_total 0 u with hu | hu
    · exact hpos u hu
    · have := hpos (-u) (neg_nonneg.mpr hu)
      rwa [Real.cosh_neg, neg_sq, show (-u) ^ 4 = u ^ 4 by ring] at this
  intro v hv
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t ↦ Real.log (Real.cosh t) - (t ^ 2 / 2 - t ^ 4 / 12))
        (Real.tanh x - (x - x ^ 3 / 3)) x := fun x ↦ by
    have hlc : HasDerivAt (fun t ↦ Real.log (Real.cosh t)) (Real.tanh x) x := by
      have h1 := (hasDerivAt_cosh_aux x).log (Real.cosh_pos x).ne'
      rwa [← Real.tanh_eq_sinh_div_cosh] at h1
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t ^ 4 / 12) (x - x ^ 3 / 3) x := by
      have hd := ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).sub
        ((hasDerivAt_pow 4 x).div_const (12 : ℝ))
      convert hd using 1
      norm_num; ring
    exact hlc.sub hp
  have hmono : MonotoneOn (fun t ↦ Real.log (Real.cosh t) - (t ^ 2 / 2 - t ^ 4 / 12))
      (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [(hderiv x).deriv]
    linarith [self_sub_cube_div_three_le_tanh (interior_subset hx)]
  have h0 := hmono (le_refl 0) hv hv
  simp only [Real.cosh_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 4 ≠ 0), zero_div, sub_zero] at h0
  linarith

private lemma log_cosh_le_half_sq (u : ℝ) : Real.log (Real.cosh u) ≤ u ^ 2 / 2 := by
  have h := Real.log_le_log (Real.cosh_pos u) (cosh_le_exp_half_sq u)
  rwa [Real.log_exp] at h

private lemma mul_tanh_mul_eq_abs (h x : ℝ) :
    x * Real.tanh (h * x) = |x| * Real.tanh (h * |x|) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, mul_neg, Real.tanh_neg]
    ring

end TanhCalculus

/-! ### Section 2: Tilted Rademacher Product Measure and Non-i.i.d. Berry–Esseen -/

section RadTiltBE

/-- Exponentially tilted Boolean probability measure with parameter `θ : ℝ`:
assigns probability `exp θ / (2 * cosh θ)` to `true` and `exp (-θ) / (2 * cosh θ)` to `false`. -/
noncomputable def radBoolTilt (θ : ℝ) : Measure Bool :=
  ENNReal.ofReal (Real.exp θ / (2 * Real.cosh θ)) • Measure.dirac true +
    ENNReal.ofReal (Real.exp (-θ) / (2 * Real.cosh θ)) • Measure.dirac false

@[simp]
lemma radBoolTilt_real_true (θ : ℝ) :
    (radBoolTilt θ).real {true} = Real.exp θ / (2 * Real.cosh θ) := by
  have hpos : 0 ≤ Real.exp θ / (2 * Real.cosh θ) := by positivity [Real.cosh_pos θ]
  simp [radBoolTilt, Measure.real, ENNReal.toReal_ofReal hpos]

@[simp]
lemma radBoolTilt_real_false (θ : ℝ) :
    (radBoolTilt θ).real {false} = Real.exp (-θ) / (2 * Real.cosh θ) := by
  have hpos : 0 ≤ Real.exp (-θ) / (2 * Real.cosh θ) := by positivity [Real.cosh_pos θ]
  simp [radBoolTilt, Measure.real, ENNReal.toReal_ofReal hpos]

instance isProbabilityMeasure_radBoolTilt (θ : ℝ) : IsProbabilityMeasure (radBoolTilt θ) := by
  constructor
  have h1 : 0 ≤ Real.exp θ / (2 * Real.cosh θ) := by positivity [Real.cosh_pos θ]
  have h2 : 0 ≤ Real.exp (-θ) / (2 * Real.cosh θ) := by positivity [Real.cosh_pos θ]
  have hsum : Real.exp θ / (2 * Real.cosh θ) + Real.exp (-θ) / (2 * Real.cosh θ) = 1 := by
    rw [← add_div, Real.cosh_eq]
    have hc : 0 < Real.exp θ + Real.exp (-θ) := by positivity
    field_simp [hc.ne']
  simp [radBoolTilt, ← ENNReal.ofReal_add h1 h2, hsum]

private lemma integral_radBoolTilt (θ : ℝ) (f : Bool → ℝ) :
    ∫ b, f b ∂(radBoolTilt θ) =
      (Real.exp θ / (2 * Real.cosh θ)) * f true +
        (Real.exp (-θ) / (2 * Real.cosh θ)) * f false := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [radBoolTilt_real_true, radBoolTilt_real_false]

private lemma integral_radSign_radBoolTilt (θ : ℝ) :
    ∫ b, radSign b ∂(radBoolTilt θ) = Real.tanh θ := by
  rw [integral_radBoolTilt]
  simp only [radSign_true, radSign_false, mul_one, mul_neg]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have hc := (Real.cosh_pos θ).ne'
  field_simp [hc]
  ring

private lemma integral_radSign_sub_tanh_sq_radBoolTilt (θ : ℝ) :
    ∫ b, (radSign b - Real.tanh θ) ^ 2 ∂(radBoolTilt θ) = (Real.cosh θ ^ 2)⁻¹ := by
  rw [integral_radBoolTilt]
  simp only [radSign_true, radSign_false]
  have hc := (Real.cosh_pos θ).ne'
  have h1 : 1 - Real.tanh θ = Real.exp (-θ) / Real.cosh θ := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp θ + Real.exp (-θ) := by positivity
    field_simp [hpos.ne']
    ring
  have h2 : -1 - Real.tanh θ = -(Real.exp θ / Real.cosh θ) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp θ + Real.exp (-θ) := by positivity
    field_simp [hpos.ne']
    ring
  rw [h1, h2]
  have hmul : Real.exp θ * Real.exp (-θ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsum : Real.exp θ + Real.exp (-θ) = 2 * Real.cosh θ := by
    rw [Real.cosh_eq]; ring
  calc Real.exp θ / (2 * Real.cosh θ) * (Real.exp (-θ) / Real.cosh θ) ^ 2 +
        Real.exp (-θ) / (2 * Real.cosh θ) * (-(Real.exp θ / Real.cosh θ)) ^ 2
      = (Real.exp θ * Real.exp (-θ)) * (Real.exp (-θ) + Real.exp θ) /
          (2 * Real.cosh θ ^ 3) := by ring
    _ = 1 * (2 * Real.cosh θ) / (2 * Real.cosh θ ^ 3) := by rw [hmul, add_comm, hsum]
    _ = (Real.cosh θ ^ 2)⁻¹ := by field_simp [hc]

/-- Product tilted Boolean measure on `Fin k → Bool` for vector `d` and tilt `h`. -/
noncomputable def radTiltedMeasure (k : ℕ) (d : Fin k → ℝ) (h : ℝ) : Measure (Fin k → Bool) :=
  Measure.pi fun j : Fin k ↦ radBoolTilt (h * d j)

instance isProbabilityMeasure_radTiltedMeasure (k : ℕ) (d : Fin k → ℝ) (h : ℝ) :
    IsProbabilityMeasure (radTiltedMeasure k d h) := by
  unfold radTiltedMeasure; infer_instance

lemma map_radSum_radTiltedMeasure (k : ℕ) (d : Fin k → ℝ) (h : ℝ) :
    (radTiltedMeasure k d h).map (radSum k d) = (radSumLaw k d).tilted (h * ·) := by
  have hmgf : ∫ x, Real.exp (h * x) ∂(radSumLaw k d) = ∏ j : Fin k, Real.cosh (h * d j) :=
    mgf_radSumLaw k d h
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) hs, tilted_apply' _ _ hs, hmgf]
  rw [radSumLaw_def, setLIntegral_map hs (by fun_prop) (measurable_of_finite _)]
  rw [radUnifMeasure_def, Measure.restrict_smul, lintegral_smul_measure]
  have hcnt : ∀ (μ : Measure (Fin k → Bool)) (t : Set (Fin k → Bool)),
      μ t = ∑ b : Fin k → Bool, t.indicator (fun b ↦ μ {b}) b := fun μ t ↦ by
    have ht : t = ⋃ b ∈ (Finset.univ : Finset (Fin k → Bool)),
        t ∩ ({b} : Set (Fin k → Bool)) := by
      ext b; simp
    conv_lhs => rw [ht]
    rw [measure_biUnion_finset
      (fun a _ b _ hab ↦
        (Set.disjoint_singleton.mpr hab).mono inter_subset_right inter_subset_right)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ∈ t
    · rw [Set.indicator_of_mem hb, show t ∩ {b} = {b} by ext c; simp [hb]]
    · rw [Set.indicator_of_notMem hb, show t ∩ {b} = ∅ by ext c; simp [hb], measure_empty]
  rw [hcnt (radTiltedMeasure k d h) (radSum k d ⁻¹' s)]
  have hlint_cnt : ∫⁻ b in radSum k d ⁻¹' s,
      ENNReal.ofReal (Real.exp (h * radSum k d b) / ∏ j : Fin k, Real.cosh (h * d j))
      ∂(Measure.count : Measure (Fin k → Bool)) =
      ∑ b : Fin k → Bool, (radSum k d ⁻¹' s).indicator (fun b ↦
        ENNReal.ofReal (Real.exp (h * radSum k d b) / ∏ j : Fin k, Real.cosh (h * d j))) b := by
    rw [← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype]
  rw [hlint_cnt, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ radSum k d ⁻¹' s
  · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]
    have hsing : ({b} : Set (Fin k → Bool)) = Set.univ.pi fun j : Fin k ↦ ({b j} : Set Bool) := by
      ext c; simp [funext_iff]
    rw [radTiltedMeasure, hsing, Measure.pi_pi]
    have hwt : ∀ j : Fin k, radBoolTilt (h * d j) {b j} =
        ENNReal.ofReal (Real.exp (h * (radSign (b j) * d j)) / (2 * Real.cosh (h * d j))) := by
      intro j
      cases b j <;> simp [radBoolTilt, mul_neg]
    simp_rw [hwt]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity [Real.cosh_pos (h * d j)])]
    have hinv : ((2 : ℝ≥0∞) ^ k)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [hinv, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum, radSum_def, Finset.mul_sum]
    ring
  · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, mul_zero]

/-- Non-i.i.d. Berry–Esseen bound for `(radSumLaw k d).tilted (h * ·)` when `|d j| ≤ M` and
`|h| ≤ (2 * M)⁻¹`. -/
theorem radSumLaw_tilted_berry_esseen_le {k : ℕ} {d : Fin k → ℝ} {M h : ℝ}
    (hM : 1 ≤ M) (hd : ∀ j : Fin k, |d j| ≤ M)
    (hV_pos : 0 < ∑ j : Fin k, d j ^ 2) (hh : |h| ≤ (2 * M)⁻¹) (x : ℝ) :
    |((radSumLaw k d).tilted (h * ·)).real
        (Iic ((∑ j : Fin k, d j * Real.tanh (h * d j)) +
          Real.sqrt (∑ j : Fin k, d j ^ 2 * (Real.cosh (h * d j) ^ 2)⁻¹) * x)) -
      cdf (gaussianReal 0 1) x| ≤
      72 * M / Real.sqrt (∑ j : Fin k, d j ^ 2) := by
  have hM_pos : 0 < M := by linarith
  set P : Measure (Fin k → Bool) := radTiltedMeasure k d h
  set μh : ℝ := ∑ j : Fin k, d j * Real.tanh (h * d j)
  set Bh : ℝ := ∑ j : Fin k, d j ^ 2 * (Real.cosh (h * d j) ^ 2)⁻¹
  set V : ℝ := ∑ j : Fin k, d j ^ 2
  have hsech_ge : ∀ j : Fin k, (3 / 4 : ℝ) ≤ (Real.cosh (h * d j) ^ 2)⁻¹ := fun j ↦ by
    have hhd : |h * d j| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |h| * |d j| ≤ (2 * M)⁻¹ * M :=
            mul_le_mul hh (hd j) (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hM_pos.ne']
    have hsq : (h * d j) ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_abs (h * d j), abs_nonneg (h * d j)]
    linarith [one_sub_sq_le_inv_cosh_sq (h * d j)]
  have hBh_ge : (3 / 4 : ℝ) * V ≤ Bh := by
    calc (3 / 4 : ℝ) * V = ∑ j : Fin k, d j ^ 2 * (3 / 4 : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j : Fin k, d j ^ 2 * (Real.cosh (h * d j) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hsech_ge j) (sq_nonneg _)
  have hBh_pos : 0 < Bh := by linarith
  let X : ℕ → (Fin k → Bool) → ℝ := fun j b ↦
    if hj : j < k then radSign (b ⟨j, hj⟩) * d ⟨j, hj⟩ - d ⟨j, hj⟩ * Real.tanh (h * d ⟨j, hj⟩)
    else 0
  have hX_meas : ∀ j < k, AEMeasurable (X j) P := fun _ _ ↦ (measurable_of_finite _).aemeasurable
  have hmp (i : Fin k) : MeasurePreserving (fun b : Fin k → Bool ↦ b i) P (radBoolTilt (h * d i)) :=
    measurePreserving_eval (fun j : Fin k ↦ radBoolTilt (h * d j)) i
  have heval (i : Fin k) (f : Bool → ℝ) :
      ∫ b, f (b i) ∂P = ∫ c, f c ∂(radBoolTilt (h * d i)) := by
    have h1 := integral_map (μ := P)
      (measurable_of_finite (fun b : Fin k → Bool ↦ b i)).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable
    rw [(hmp i).map_eq] at h1
    exact h1.symm
  have hX_indep : iIndepFun ((Finset.range k).restrict X) P := by
    have hbase : iIndepFun
        (fun (i : Fin k) (b : Fin k → Bool) ↦
          radSign (b i) * d i - d i * Real.tanh (h * d i)) P :=
      (iIndepFun_pi (μ := fun j : Fin k ↦ radBoolTilt (h * d j))
        (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).comp
        (fun i c ↦ radSign c * d i - d i * Real.tanh (h * d i))
        (fun _ ↦ measurable_of_finite _)
    let f : Finset.range k → Fin k := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hf_inj : Function.Injective f := fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)
    have hreidx := hbase.precomp hf_inj
    have heq : (Finset.range k).restrict X =
        fun (j : Finset.range k) (b : Fin k → Bool) ↦
          radSign (b (f j)) * d (f j) - d (f j) * Real.tanh (h * d (f j)) := by
      ext j b
      simp [Finset.restrict, X, f, Finset.mem_range.mp j.2]
    rwa [heq]
  have hX_mean : ∀ j < k, ∫ b, X j b ∂P = 0 := fun j hj ↦ by
    let i : Fin k := ⟨j, hj⟩
    have h1 : ∀ b, X j b = d i * (radSign (b i) - Real.tanh (h * d i)) := fun b ↦ by
      simp only [X, hj, ↓reduceDIte, i]; ring
    simp_rw [h1, heval i (fun c ↦ d i * (radSign c - Real.tanh (h * d i))), integral_const_mul]
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_radSign_radBoolTilt,
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hX_sq : ∀ j (hj : j < k),
      ∫ b, X j b ^ 2 ∂P = d ⟨j, hj⟩ ^ 2 * (Real.cosh (h * d ⟨j, hj⟩) ^ 2)⁻¹ :=
    fun j hj ↦ by
      let i : Fin k := ⟨j, hj⟩
      have h1 : ∀ b, X j b ^ 2 = d i ^ 2 * (radSign (b i) - Real.tanh (h * d i)) ^ 2 := fun b ↦ by
        simp only [X, hj, ↓reduceDIte, i]; ring
      simp_rw [h1, heval i (fun c ↦ d i ^ 2 * (radSign c - Real.tanh (h * d i)) ^ 2),
        integral_const_mul, integral_radSign_sub_tanh_sq_radBoolTilt]
      rfl
  have hX_int3 : ∀ j < k, Integrable (fun b ↦ |X j b| ^ 3) P := fun _ _ ↦ Integrable.of_finite
  have hX_abs3 : ∀ j (hj : j < k), ∫ b, |X j b| ^ 3 ∂P ≤
      2 * M * (d ⟨j, hj⟩ ^ 2 * (Real.cosh (h * d ⟨j, hj⟩) ^ 2)⁻¹) := fun j hj ↦ by
    let i : Fin k := ⟨j, hj⟩
    have hpt : ∀ b : Fin k → Bool, |X j b| ^ 3 ≤ 2 * M * X j b ^ 2 := fun b ↦ by
      have habs : |X j b| ≤ 2 * M := by
        simp only [X, hj, ↓reduceDIte]
        have h1 : |radSign (b i) * d i - d i * Real.tanh (h * d i)| ≤
            |radSign (b i) * d i| + |d i * Real.tanh (h * d i)| := abs_sub _ _
        have h2 : |radSign (b i) * d i| = |d i| := by rw [abs_mul, abs_radSign, one_mul]
        have h3 : |d i * Real.tanh (h * d i)| ≤ |d i| := by
          rw [abs_mul]
          calc |d i| * |Real.tanh (h * d i)| ≤ |d i| * 1 :=
                mul_le_mul_of_nonneg_left (abs_tanh_le_one _) (abs_nonneg _)
            _ = |d i| := mul_one _
        linarith [hd i]
      calc |X j b| ^ 3 = |X j b| * |X j b| ^ 2 := by ring
        _ = |X j b| * X j b ^ 2 := by rw [sq_abs]
        _ ≤ (2 * M) * X j b ^ 2 := mul_le_mul_of_nonneg_right habs (sq_nonneg _)
    calc ∫ b, |X j b| ^ 3 ∂P ≤ ∫ b, (2 * M * X j b ^ 2) ∂P :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = 2 * M * ∫ b, X j b ^ 2 ∂P := integral_const_mul _ _
      _ = 2 * M * (d i ^ 2 * (Real.cosh (h * d i) ^ 2)⁻¹) := by rw [hX_sq j hj]
  have hsum_sq : ∑ j ∈ Finset.range k, ∫ b, X j b ^ 2 ∂P = Bh := by
    calc ∑ j ∈ Finset.range k, ∫ b, X j b ^ 2 ∂P
        = ∑ j ∈ Finset.range k,
            if hj : j < k then d ⟨j, hj⟩ ^ 2 * (Real.cosh (h * d ⟨j, hj⟩) ^ 2)⁻¹ else 0 :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj' : j < k := Finset.mem_range.mp hj
            simp [hj', hX_sq j hj']
      _ = Bh := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [i.isLt]
  have hsum_abs3 : ∑ j ∈ Finset.range k, ∫ b, |X j b| ^ 3 ∂P ≤ 2 * M * Bh := by
    calc ∑ j ∈ Finset.range k, ∫ b, |X j b| ^ 3 ∂P
        ≤ ∑ j ∈ Finset.range k, (2 * M * (∫ b, X j b ^ 2 ∂P)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [hX_sq j (Finset.mem_range.mp hj)]
          exact hX_abs3 j (Finset.mem_range.mp hj)
      _ = 2 * M * Bh := by rw [← Finset.mul_sum, hsum_sq]
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le hX_meas hX_indep hX_int3 hX_mean
    (hsum_sq.symm ▸ hBh_pos) x
  have hset_eq : P.real {b | (Real.sqrt (∑ j ∈ Finset.range k, ∫ b', X j b' ^ 2 ∂P))⁻¹ *
      ∑ j ∈ Finset.range k, X j b ≤ x} =
      ((radSumLaw k d).tilted (h * ·)).real (Iic (μh + Real.sqrt Bh * x)) := by
    rw [← map_radSum_radTiltedMeasure k d h,
      map_measureReal_apply (measurable_of_finite _) measurableSet_Iic, hsum_sq]
    congr 1
    ext b
    have hsumX : ∑ j ∈ Finset.range k, X j b = radSum k d b - μh := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X j b)]
      have hterm : ∀ i : Fin k, X i.1 b = radSign (b i) * d i - d i * Real.tanh (h * d i) := by
        intro i; simp [X, i.isLt]
      simp_rw [hterm, Finset.sum_sub_distrib, radSum_def, μh]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    rw [hsumX]
    have hsBh : 0 < Real.sqrt Bh := Real.sqrt_pos.mpr hBh_pos
    rw [inv_mul_le_iff₀ hsBh]
    constructor <;> intro h <;> linarith
  rw [hset_eq, hsum_sq] at hbe
  refine hbe.trans ?_
  have hpow : Bh ^ (-(3 / 2 : ℝ)) = (Bh * Real.sqrt Bh)⁻¹ := by
    have h1 : Bh ^ (3 / 2 : ℝ) = Bh * Real.sqrt Bh := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hBh_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [Real.rpow_neg hBh_pos.le, h1]
  have hsqrt_ge : (3 / 4 : ℝ) * Real.sqrt V ≤ Real.sqrt Bh := by
    have hsq : ((3 / 4 : ℝ) * Real.sqrt V) ^ 2 ≤ Bh := by
      rw [mul_pow, Real.sq_sqrt hV_pos.le]
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  have hsqrtV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
  have hsqrtBh_pos : 0 < Real.sqrt Bh := Real.sqrt_pos.mpr hBh_pos
  calc 27 * Bh ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range k, ∫ b, |X j b| ^ 3 ∂P
      ≤ 27 * (Bh * Real.sqrt Bh)⁻¹ * (2 * M * Bh) := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_left hsum_abs3 (by positivity)
    _ = 54 * M / Real.sqrt Bh := by field_simp [hBh_pos.ne', hsqrtBh_pos.ne']; ring
    _ ≤ 54 * M / ((3 / 4 : ℝ) * Real.sqrt V) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge
    _ = 72 * M / Real.sqrt V := by field_simp [hsqrtV_pos.ne']; ring

end RadTiltBE

/-! ### Section 3: Cramér Relative Tail and Same-Variance Quantile Deviation -/

section RadCramerQuantile

private lemma continuous_finset_sum_aux {k : ℕ} {g : Fin k → ℝ → ℝ}
    (hg : ∀ j : Fin k, Continuous (g j)) :
    Continuous (fun t : ℝ ↦ ∑ j : Fin k, g j t) := by
  have haux : ∀ S : Finset (Fin k), Continuous (fun t : ℝ ↦ ∑ j ∈ S, g j t) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      have heq : (fun t : ℝ ↦ ∑ j ∈ insert a s, g j t) = fun t ↦ g a t + ∑ j ∈ s, g j t := by
        ext t; exact Finset.sum_insert ha
      rw [heq]; exact (hg a).add ih
  exact haux Finset.univ

private lemma rad_invert_mean {k : ℕ} {d : Fin k → ℝ} {M a : ℝ} (hM : 1 ≤ M)
    (hd : ∀ j : Fin k, |d j| ≤ M) (hV_pos : 0 < ∑ j : Fin k, d j ^ 2)
    (ha0 : 0 ≤ a) (ha1 : a ≤ (4 * M)⁻¹ * ∑ j : Fin k, d j ^ 2) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ (2 * M)⁻¹ ∧
      ∑ j : Fin k, d j * Real.tanh (h * d j) = a := by
  have hM_pos : 0 < M := by linarith
  set V : ℝ := ∑ j : Fin k, d j ^ 2
  let f : ℝ → ℝ := fun t ↦ ∑ j : Fin k, d j * Real.tanh (t * d j)
  have hf_cont : Continuous f := by
    have heq : f = fun t : ℝ ↦ ∑ j : Fin k, d j * (Real.sinh (t * d j) / Real.cosh (t * d j)) := by
      ext t; dsimp only [f]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.tanh_eq_sinh_div_cosh]
    rw [heq]
    refine continuous_finset_sum_aux fun j ↦ ?_
    exact continuous_const.mul
      ((Real.continuous_sinh.comp (continuous_id.mul continuous_const)).div
        (Real.continuous_cosh.comp (continuous_id.mul continuous_const))
        fun t ↦ (Real.cosh_pos _).ne')
  have hf0 : f 0 = 0 := by simp [f]
  have hf_hi : a ≤ f ((2 * M)⁻¹) := by
    have hterm : ∀ j : Fin k,
        (11 / 24 : ℝ) * M⁻¹ * d j ^ 2 ≤ d j * Real.tanh ((2 * M)⁻¹ * d j) := fun j ↦ by
      rw [mul_tanh_mul_eq_abs]
      set u : ℝ := (2 * M)⁻¹ * |d j|
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 / 2 := by
        dsimp only [u]
        calc (2 * M)⁻¹ * |d j| ≤ (2 * M)⁻¹ * M :=
              mul_le_mul_of_nonneg_left (hd j) (by positivity)
          _ = 1 / 2 := by field_simp [hM_pos.ne']
      have hth : (11 / 12 : ℝ) * u ≤ Real.tanh u := by
        have h1 := self_sub_cube_div_three_le_tanh hu0
        have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
        have hcube : u ^ 3 ≤ (1 / 4 : ℝ) * u := by nlinarith
        linarith
      calc (11 / 24 : ℝ) * M⁻¹ * d j ^ 2
          = |d j| * ((11 / 12 : ℝ) * u) := by
            dsimp only [u]; rw [← sq_abs (d j)]; field_simp [hM_pos.ne']; ring
        _ ≤ |d j| * Real.tanh u := mul_le_mul_of_nonneg_left hth (abs_nonneg _)
    calc a ≤ (4 * M)⁻¹ * V := ha1
      _ ≤ (11 / 24 : ℝ) * M⁻¹ * V := by
          have : (4 * M)⁻¹ ≤ (11 / 24 : ℝ) * M⁻¹ := by
            rw [mul_inv, show (4 : ℝ)⁻¹ * M⁻¹ = (6 / 24 : ℝ) * M⁻¹ by ring]
            nlinarith [inv_pos.mpr hM_pos]
          exact mul_le_mul_of_nonneg_right this hV_pos.le
      _ = ∑ j : Fin k, (11 / 24 : ℝ) * M⁻¹ * d j ^ 2 := by rw [Finset.mul_sum]
      _ ≤ f ((2 * M)⁻¹) := Finset.sum_le_sum fun j _ ↦ hterm j
  have hmem : a ∈ Icc (f 0) (f ((2 * M)⁻¹)) := ⟨by linarith, hf_hi⟩
  obtain ⟨h, hh, hfh⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ (2 * M)⁻¹)
    hf_cont.continuousOn hmem
  exact ⟨h, hh.1, hh.2, hfh⟩

private lemma rad_cramer_tilt_estimates {k : ℕ} {d : Fin k → ℝ} {M a h : ℝ}
    (hM : 1 ≤ M) (hd : ∀ j : Fin k, |d j| ≤ M)
    (hV_pos : 0 < ∑ j : Fin k, d j ^ 2) (ha0 : 0 < a)
    (hh0 : 0 ≤ h) (hh1 : h ≤ (2 * M)⁻¹)
    (hmean_h : ∑ j : Fin k, d j * Real.tanh (h * d j) = a) :
    let V : ℝ := ∑ j : Fin k, d j ^ 2
    let σ : ℝ := Real.sqrt (∑ j : Fin k, d j ^ 2 * (Real.cosh (h * d j) ^ 2)⁻¹)
    0 < h ∧ h ≤ (3 / 2 : ℝ) * (a / V) ∧ 0 < σ ∧ σ ≤ Real.sqrt V ∧
    h ∈ integrableExpSet id (radSumLaw k d) ∧
    |cgf id (radSumLaw k d) h - h * a + a ^ 2 / (2 * V)| ≤ M ^ 2 * (a ^ 4 / V ^ 3) ∧
    |h * σ - a / Real.sqrt V| ≤ 4 * M ^ 2 * (a ^ 3 / V ^ (5 / 2 : ℝ)) := by
  have hM_pos : 0 < M := by linarith
  set V : ℝ := ∑ j : Fin k, d j ^ 2
  set Bh : ℝ := ∑ j : Fin k, d j ^ 2 * (Real.cosh (h * d j) ^ 2)⁻¹
  set σ : ℝ := Real.sqrt Bh
  have hsV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
  have hMh_le : M * h ≤ 1 / 2 := by
    calc M * h ≤ M * (2 * M)⁻¹ := mul_le_mul_of_nonneg_left hh1 hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hMh2 : M ^ 2 * h ^ 2 ≤ 1 / 4 := by
    have hnn : 0 ≤ M * h := mul_nonneg hM_pos.le hh0
    nlinarith [show (M * h) ^ 2 = M ^ 2 * h ^ 2 by ring]
  have ha_le_hV : a ≤ h * V := by
    rw [← hmean_h, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_tanh_mul_eq_abs]
    calc |d j| * Real.tanh (h * |d j|) ≤ |d j| * (h * |d j|) :=
          mul_le_mul_of_nonneg_left (tanh_le_self_of_nonneg (by positivity)) (abs_nonneg _)
      _ = h * d j ^ 2 := by rw [← sq_abs (d j)]; ring
  have hV_sub_a_le : h * V - a ≤ (1 / 3 : ℝ) * M ^ 2 * h ^ 3 * V := by
    rw [← hmean_h, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_tanh_mul_eq_abs]
    have h1 := self_sub_cube_div_three_le_tanh (u := h * |d j|) (by positivity)
    have h2 : |d j| * ((h * |d j|) - Real.tanh (h * |d j|)) ≤
        |d j| * ((h * |d j|) ^ 3 / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hdj2 : |d j| ^ 2 ≤ M ^ 2 := by nlinarith [hd j, abs_nonneg (d j)]
    calc h * d j ^ 2 - |d j| * Real.tanh (h * |d j|)
        = |d j| * (h * |d j| - Real.tanh (h * |d j|)) := by rw [← sq_abs (d j)]; ring
      _ ≤ |d j| * ((h * |d j|) ^ 3 / 3) := h2
      _ = (1 / 3 : ℝ) * |d j| ^ 2 * h ^ 3 * d j ^ 2 := by rw [← sq_abs (d j)]; ring
      _ ≤ (1 / 3 : ℝ) * M ^ 2 * h ^ 3 * d j ^ 2 := by gcongr
  have hh_pos : 0 < h := by
    by_contra hle
    have h0 : h = 0 := le_antisymm (not_lt.mp hle) hh0
    rw [h0, zero_mul] at ha_le_hV
    linarith
  have hh_le_32 : h ≤ (3 / 2 : ℝ) * (a / V) := by
    have hstep : (11 / 12 : ℝ) * (h * V) ≤ a := by
      have h1 : (1 / 3 : ℝ) * (M ^ 2 * h ^ 2) * (h * V) ≤ (1 / 3 : ℝ) * (1 / 4) * (h * V) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMh2 (by positivity)) (by positivity)
      linarith [show (1 / 3 : ℝ) * M ^ 2 * h ^ 3 * V =
        (1 / 3 : ℝ) * (M ^ 2 * h ^ 2) * (h * V) by ring]
    rw [show (3 / 2 : ℝ) * (a / V) = (3 / 2 : ℝ) * a / V by ring, le_div_iff₀ hV_pos]
    linarith
  have hBh_lo : (1 - M ^ 2 * h ^ 2) * V ≤ Bh := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 := one_sub_sq_le_inv_cosh_sq (h * d j)
    have h2 : (h * d j) ^ 2 ≤ M ^ 2 * h ^ 2 := by
      have hdj2 : d j ^ 2 ≤ M ^ 2 := by nlinarith [hd j, sq_abs (d j), abs_nonneg (d j)]
      rw [mul_pow]; nlinarith
    have h3 : 1 - M ^ 2 * h ^ 2 ≤ (Real.cosh (h * d j) ^ 2)⁻¹ := by linarith
    calc (1 - M ^ 2 * h ^ 2) * d j ^ 2 = d j ^ 2 * (1 - M ^ 2 * h ^ 2) := by ring
      _ ≤ d j ^ 2 * (Real.cosh (h * d j) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have hBh_hi : Bh ≤ V := Finset.sum_le_sum fun j _ ↦ by
    calc d j ^ 2 * (Real.cosh (h * d j) ^ 2)⁻¹ ≤ d j ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (inv_cosh_sq_le_one _) (sq_nonneg _)
      _ = d j ^ 2 := mul_one _
  have hBh_pos : 0 < Bh := by nlinarith
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hBh_pos
  have hσ_le : σ ≤ Real.sqrt V := Real.sqrt_le_sqrt hBh_hi
  have hσ_ge : (1 - M ^ 2 * h ^ 2) * Real.sqrt V ≤ σ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hV_pos.le]
    have : (1 - M ^ 2 * h ^ 2) ^ 2 ≤ 1 - M ^ 2 * h ^ 2 := by nlinarith [sq_nonneg (M * h)]
    nlinarith
  have hmem : h ∈ integrableExpSet id (radSumLaw k d) := by
    change Integrable (fun x : ℝ ↦ Real.exp (h * x)) (radSumLaw k d)
    rw [radSumLaw_def, integrable_map_measure (by fun_prop) (measurable_of_finite _).aemeasurable]
    exact Integrable.of_finite
  have hcgf : cgf id (radSumLaw k d) h = ∑ j : Fin k, Real.log (Real.cosh (h * d j)) := by
    rw [cgf, show mgf id (radSumLaw k d) h = ∫ x, Real.exp (h * x) ∂(radSumLaw k d) by rfl,
      mgf_radSumLaw, Real.log_prod fun j _ ↦ (Real.cosh_pos _).ne']
  have hexp_err : |cgf id (radSumLaw k d) h - h * a + a ^ 2 / (2 * V)| ≤
      M ^ 2 * (a ^ 4 / V ^ 3) := by
    have hsum2 : ∑ j : Fin k, (h * d j) ^ 2 / 2 = h ^ 2 * V / 2 := by
      simp_rw [mul_pow, ← Finset.sum_div, ← Finset.mul_sum]; rfl
    have hcgf_hi : cgf id (radSumLaw k d) h ≤ h ^ 2 * V / 2 := by
      rw [hcgf, ← hsum2]
      exact Finset.sum_le_sum fun j _ ↦ log_cosh_le_half_sq _
    have hcgf_lo : h ^ 2 * V / 2 - M ^ 2 * h ^ 4 * V / 12 ≤ cgf id (radSumLaw k d) h := by
      rw [hcgf]
      have hsum : ∑ j : Fin k, ((h * d j) ^ 2 / 2 - (h * d j) ^ 4 / 12) ≤
          ∑ j : Fin k, Real.log (Real.cosh (h * d j)) :=
        Finset.sum_le_sum fun j _ ↦ half_sq_sub_pow_four_div_twelve_le_log_cosh _
      refine le_trans ?_ hsum
      rw [Finset.sum_sub_distrib, hsum2]
      have h2 : ∑ j : Fin k, (h * d j) ^ 4 / 12 ≤ M ^ 2 * h ^ 4 * V / 12 := by
        have hterm : ∀ j : Fin k, (h * d j) ^ 4 / 12 ≤ M ^ 2 * h ^ 4 * d j ^ 2 / 12 := fun j ↦ by
          have hdj2 : d j ^ 2 ≤ M ^ 2 := by nlinarith [hd j, sq_abs (d j), abs_nonneg (d j)]
          have : (h * d j) ^ 4 = d j ^ 2 * h ^ 4 * d j ^ 2 := by ring
          rw [this]; gcongr
        calc ∑ j : Fin k, (h * d j) ^ 4 / 12
            ≤ ∑ j : Fin k, M ^ 2 * h ^ 4 * d j ^ 2 / 12 := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = M ^ 2 * h ^ 4 * V / 12 := by simp_rw [← Finset.sum_div, ← Finset.mul_sum]; rfl
      linarith
    have halg : cgf id (radSumLaw k d) h - h * a + a ^ 2 / (2 * V) =
        (cgf id (radSumLaw k d) h - h ^ 2 * V / 2) + (h * V - a) ^ 2 / (2 * V) := by
      field_simp [hV_pos.ne']; ring
    have hdiff_sq : (h * V - a) ^ 2 / (2 * V) ≤ M ^ 2 * h ^ 4 * V / 12 := by
      have h1 : (h * V - a) ^ 2 ≤ ((1 / 3 : ℝ) * M ^ 2 * h ^ 3 * V) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hV_sub_a_le 2
      have h2 : ((1 / 3 : ℝ) * M ^ 2 * h ^ 3 * V) ^ 2 / (2 * V) =
          (1 / 18 : ℝ) * (M ^ 2 * h ^ 2) * (M ^ 2 * h ^ 4 * V) := by
        field_simp [hV_pos.ne']; ring
      have hnn : 0 ≤ M ^ 2 * h ^ 4 * V := by positivity
      calc (h * V - a) ^ 2 / (2 * V)
          ≤ ((1 / 3 : ℝ) * M ^ 2 * h ^ 3 * V) ^ 2 / (2 * V) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = (1 / 18 : ℝ) * (M ^ 2 * h ^ 2) * (M ^ 2 * h ^ 4 * V) := h2
        _ ≤ (1 / 18 : ℝ) * (1 / 4) * (M ^ 2 * h ^ 4 * V) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMh2 (by positivity)) hnn
        _ ≤ M ^ 2 * h ^ 4 * V / 12 := by linarith
    have hh4 : M ^ 2 * h ^ 4 * V / 12 ≤ M ^ 2 * (a ^ 4 / V ^ 3) := by
      have h1 : h ^ 4 ≤ ((3 / 2 : ℝ) * (a / V)) ^ 4 := pow_le_pow_left₀ hh0 hh_le_32 4
      have h2 : h ^ 4 * V ≤ (81 / 16 : ℝ) * (a ^ 4 / V ^ 3) := by
        calc h ^ 4 * V ≤ ((3 / 2 : ℝ) * (a / V)) ^ 4 * V :=
              mul_le_mul_of_nonneg_right h1 hV_pos.le
          _ = (81 / 16 : ℝ) * (a ^ 4 / V ^ 3) := by field_simp [hV_pos.ne']; ring
      have h3 : M ^ 2 * (h ^ 4 * V) ≤ M ^ 2 * ((81 / 16 : ℝ) * (a ^ 4 / V ^ 3)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      have hnn : 0 ≤ M ^ 2 * (a ^ 4 / V ^ 3) := by positivity
      linarith
    rw [halg, abs_le]
    have hsq_nn : 0 ≤ (h * V - a) ^ 2 / (2 * V) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hmills_arg : |h * σ - a / Real.sqrt V| ≤ 4 * M ^ 2 * (a ^ 3 / V ^ (5 / 2 : ℝ)) := by
    have hV52 : V ^ (5 / 2 : ℝ) = V ^ 2 * Real.sqrt V := by
      rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hV_pos,
        Real.rpow_two, ← Real.sqrt_eq_rpow]
    have hh3 : M ^ 2 * h ^ 3 * Real.sqrt V ≤ 4 * M ^ 2 * (a ^ 3 / V ^ (5 / 2 : ℝ)) := by
      have h1 : h ^ 3 ≤ ((3 / 2 : ℝ) * (a / V)) ^ 3 := pow_le_pow_left₀ hh0 hh_le_32 3
      have h2 : h ^ 3 * Real.sqrt V ≤ (27 / 8 : ℝ) * (a ^ 3 / V ^ (5 / 2 : ℝ)) := by
        calc h ^ 3 * Real.sqrt V ≤ ((3 / 2 : ℝ) * (a / V)) ^ 3 * Real.sqrt V :=
              mul_le_mul_of_nonneg_right h1 hsV_pos.le
          _ = (27 / 8 : ℝ) * (a ^ 3 / (V ^ 2 * Real.sqrt V)) := by
              have hsq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV_pos.le
              field_simp [hV_pos.ne', hsV_pos.ne']
              rw [hsq]; ring
          _ = (27 / 8 : ℝ) * (a ^ 3 / V ^ (5 / 2 : ℝ)) := by rw [hV52]
      have h3 : M ^ 2 * (h ^ 3 * Real.sqrt V) ≤
          M ^ 2 * ((27 / 8 : ℝ) * (a ^ 3 / V ^ (5 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      have hnn : 0 ≤ M ^ 2 * (a ^ 3 / V ^ (5 / 2 : ℝ)) := by positivity
      linarith
    rw [abs_le]
    constructor
    · have h1 : h * ((1 - M ^ 2 * h ^ 2) * Real.sqrt V) ≤ h * σ :=
        mul_le_mul_of_nonneg_left hσ_ge hh0
      have h2 : a / Real.sqrt V ≤ h * Real.sqrt V := by
        rw [div_le_iff₀ hsV_pos, mul_assoc, Real.mul_self_sqrt hV_pos.le]
        exact ha_le_hV
      linarith [show h * ((1 - M ^ 2 * h ^ 2) * Real.sqrt V) =
        h * Real.sqrt V - M ^ 2 * h ^ 3 * Real.sqrt V by ring]
    · have h1 : h * σ ≤ h * Real.sqrt V := mul_le_mul_of_nonneg_left hσ_le hh0
      have h2 : h * Real.sqrt V - a / Real.sqrt V = (h * V - a) / Real.sqrt V := by
        field_simp [hsV_pos.ne']; rw [Real.sq_sqrt hV_pos.le]
      have h3 : (h * V - a) / Real.sqrt V ≤ (1 / 3 : ℝ) * M ^ 2 * h ^ 3 * Real.sqrt V := by
        rw [div_le_iff₀ hsV_pos]
        have hsq : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV_pos.le
        calc h * V - a ≤ (1 / 3 : ℝ) * M ^ 2 * h ^ 3 * V := hV_sub_a_le
          _ = (1 / 3 : ℝ) * M ^ 2 * h ^ 3 * (Real.sqrt V * Real.sqrt V) := by rw [hsq]
          _ = (1 / 3 : ℝ) * M ^ 2 * h ^ 3 * Real.sqrt V * Real.sqrt V := by ring
      have hnn : 0 ≤ M ^ 2 * h ^ 3 * Real.sqrt V := by positivity
      linarith
  exact ⟨hh_pos, hh_le_32, hσ_pos, hσ_le, hmem, hexp_err, hmills_arg⟩

private lemma rad_cramer_be_integral_err {k : ℕ} {d : Fin k → ℝ} {M a h : ℝ}
    (hM : 1 ≤ M) (hd : ∀ j : Fin k, |d j| ≤ M)
    (hV_pos : 0 < ∑ j : Fin k, d j ^ 2) (hh_pos : 0 < h) (hh1 : h ≤ (2 * M)⁻¹)
    (hmean_h : ∑ j : Fin k, d j * Real.tanh (h * d j) = a)
    (hσ_pos : 0 < Real.sqrt (∑ j : Fin k, d j ^ 2 * (Real.cosh (h * d j) ^ 2)⁻¹))
    (hmem : h ∈ integrableExpSet id (radSumLaw k d)) :
    |(∫ t in Ioi (0 : ℝ),
        h * Real.exp (-h * t) * ((radSumLaw k d).tilted (h * ·)).real (Ioc a (a + t))) -
      millsRatio (h * Real.sqrt (∑ j : Fin k, d j ^ 2 * (Real.cosh (h * d j) ^ 2)⁻¹)) /
        Real.sqrt (2 * Real.pi)| ≤
      144 * M / Real.sqrt (∑ j : Fin k, d j ^ 2) := by
  set V : ℝ := ∑ j : Fin k, d j ^ 2
  set μh : Measure ℝ := (radSumLaw k d).tilted (h * ·)
  set σ : ℝ := Real.sqrt (∑ j : Fin k, d j ^ 2 * (Real.cosh (h * d j) ^ 2)⁻¹)
  have hprob_μh : IsProbabilityMeasure μh := isProbabilityMeasure_tilted hmem
  rw [← exp_mul_gaussianQ_eq_millsRatio_div (h * σ),
    ← integral_exp_mul_cdf_gaussianReal_sub_half hh_pos hσ_pos]
  have hbe_cdf (t : ℝ) : |cdf μh (a + t) - cdf (gaussianReal 0 1) (t / σ)| ≤
      72 * M / Real.sqrt V := by
    have harg : a + t = (∑ j : Fin k, d j * Real.tanh (h * d j)) +
        Real.sqrt (∑ j : Fin k, d j ^ 2 * (Real.cosh (h * d j) ^ 2)⁻¹) * (t / σ) := by
      rw [hmean_h]
      change a + t = a + σ * (t / σ)
      rw [mul_div_cancel₀ t hσ_pos.ne']
    rw [cdf_eq_real, harg]
    exact radSumLaw_tilted_berry_esseen_le hM hd hV_pos
      (by rw [abs_of_pos hh_pos]; exact hh1) (t / σ)
  have hbe_ioc (t : ℝ) (ht : 0 < t) :
      |μh.real (Ioc a (a + t)) - (cdf (gaussianReal 0 1) (t / σ) - 1 / 2)| ≤
        144 * M / Real.sqrt V := by
    have hioc : μh.real (Ioc a (a + t)) = cdf μh (a + t) - cdf μh a := by
      have hsub : Ioc a (a + t) = Iic (a + t) \ Iic a := by
        ext x; simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]; tauto
      rw [hsub, measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
        cdf_eq_real, cdf_eq_real]
    have h0 := hbe_cdf 0
    rw [add_zero, zero_div, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at h0
    have h1 := hbe_cdf t
    rw [hioc]
    have hsplit : (cdf μh (a + t) - cdf μh a) - (cdf (gaussianReal 0 1) (t / σ) - 1 / 2) =
        (cdf μh (a + t) - cdf (gaussianReal 0 1) (t / σ)) - (cdf μh a - 1 / 2) := by ring
    rw [hsplit]
    calc |(cdf μh (a + t) - cdf (gaussianReal 0 1) (t / σ)) - (cdf μh a - 1 / 2)|
        ≤ |cdf μh (a + t) - cdf (gaussianReal 0 1) (t / σ)| + |cdf μh a - 1 / 2| := abs_sub _ _
      _ ≤ 72 * M / Real.sqrt V + 72 * M / Real.sqrt V := add_le_add h1 h0
      _ = 144 * M / Real.sqrt V := by ring
  have hint_exp : IntegrableOn (fun t : ℝ ↦ h * Real.exp (-h * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -h < 0) 0).const_mul h
  have hint1 : IntegrableOn (fun t : ℝ ↦ h * Real.exp (-h * t) * μh.real (Ioc a (a + t)))
      (Ioi 0) := by
    have hmeas_ioc : Measurable (fun t : ℝ ↦ μh.real (Ioc a (a + t))) := by
      have hcdf : ∀ t : ℝ, μh.real (Ioc a (a + t)) =
          if 0 ≤ t then cdf μh (a + t) - cdf μh a else 0 := fun t ↦ by
        split_ifs with ht
        · have hsub : Ioc a (a + t) = Iic (a + t) \ Iic a := by
            ext x; simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]; tauto
          rw [hsub, measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
            cdf_eq_real, cdf_eq_real]
        · rw [Ioc_eq_empty (by linarith), measureReal_empty]
      simp_rw [hcdf]
      exact Measurable.ite measurableSet_Ici
        (((cdf μh).mono.measurable.comp (measurable_const.add measurable_id)).sub measurable_const)
        measurable_const
    refine hint_exp.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hh_pos.le (Real.exp_pos _).le)
      measureReal_nonneg)]
    exact mul_le_of_le_one_right (mul_nonneg hh_pos.le (Real.exp_pos _).le)
      ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ h * Real.exp (-h * t) * (cdf (gaussianReal 0 1) (t / σ) - 1 / 2)) (Ioi 0) := by
    have hmeas2 : Measurable (fun t : ℝ ↦ cdf (gaussianReal 0 1) (t / σ) - 1 / 2) :=
      ((cdf (gaussianReal 0 1)).mono.measurable.comp (measurable_id.div_const σ)).sub
        measurable_const
    refine hint_exp.mono'
      ((measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul measurable_id))).mul hmeas2).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hh_pos (Real.exp_pos _))]
    have h0 := cdf_nonneg (gaussianReal 0 1) (t / σ)
    have h1 := cdf_le_one (gaussianReal 0 1) (t / σ)
    have habs : |cdf (gaussianReal 0 1) (t / σ) - 1 / 2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [mul_pos hh_pos (Real.exp_pos (-h * t))]
  rw [← integral_sub hint1 hint2]
  have hnorm_le : ‖∫ t in Ioi (0 : ℝ),
      (h * Real.exp (-h * t) * μh.real (Ioc a (a + t)) -
        h * Real.exp (-h * t) * (cdf (gaussianReal 0 1) (t / σ) - 1 / 2))‖ ≤
      ∫ t in Ioi (0 : ℝ), (144 * M / Real.sqrt V) * (h * Real.exp (-h * t)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (hint1.sub hint2).norm
      (hint_exp.const_mul (144 * M / Real.sqrt V)) measurableSet_Ioi fun t ht ↦ ?_
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hh_pos (Real.exp_pos _)),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hbe_ioc t ht) (mul_pos hh_pos (Real.exp_pos _)).le
  rw [Real.norm_eq_abs, integral_const_mul, integral_mul_exp_neg_Ioi hh_pos, mul_one] at hnorm_le
  exact hnorm_le

private lemma rad_cramer_combine_bounds {M V a h σ cgfVal I tailVal : ℝ}
    (hM : 1 ≤ M) (hV : (2400 * M) ^ 2 ≤ V) (ha0 : 0 < a) (ha1 : a ≤ (2400 * M)⁻¹ * V)
    (hh_pos : 0 < h) (hh_le_32 : h ≤ (3 / 2 : ℝ) * (a / V))
    (hσ_pos : 0 < σ) (hσ_le : σ ≤ Real.sqrt V)
    (hexp_err : |cgfVal - h * a + a ^ 2 / (2 * V)| ≤ M ^ 2 * (a ^ 4 / V ^ 3))
    (hmills_arg : |h * σ - a / Real.sqrt V| ≤ 4 * M ^ 2 * (a ^ 3 / V ^ (5 / 2 : ℝ)))
    (htail : tailVal = Real.exp (cgfVal - h * a) * I)
    (hbe_err : |I - millsRatio (h * σ) / Real.sqrt (2 * Real.pi)| ≤ 144 * M / Real.sqrt V) :
    Real.exp (-(1500 * M ^ 2) * (1 / Real.sqrt V + a / V + a ^ 3 / V ^ 2)) *
      gaussianQ (a / Real.sqrt V) ≤ tailVal ∧
    tailVal ≤
      Real.exp ((1500 * M ^ 2) * (1 / Real.sqrt V + a / V + a ^ 3 / V ^ 2)) *
      gaussianQ (a / Real.sqrt V) := by
  have hM_pos : 0 < M := by linarith
  have hV_ge1 : 1 ≤ V := by nlinarith
  have hV_pos : 0 < V := by linarith
  have hsV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
  have hsV_ge : 2400 * M ≤ Real.sqrt V := Real.le_sqrt_of_sq_le hV
  set s2pi : ℝ := Real.sqrt (2 * Real.pi)
  have hs2pi_pos : 0 < s2pi := Real.sqrt_pos.mpr (by positivity)
  have hs2pi_le3 : s2pi ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_le_four]⟩
  set mr : ℝ := millsRatio (h * σ)
  have hmr_ge : (h * σ + 1)⁻¹ ≤ mr := by
    simpa only [one_div] using inv_add_one_le_millsRatio (mul_nonneg hh_pos.le hσ_pos.le)
  have hmr_pos : 0 < mr := lt_of_lt_of_le (by positivity) hmr_ge
  set ε : ℝ := s2pi * (144 * M / Real.sqrt V) / mr
  have hε0 : 0 ≤ ε := by positivity
  have hhs_le : h * σ ≤ (3 / 2 : ℝ) * (a / Real.sqrt V) := by
    calc h * σ ≤ h * Real.sqrt V := mul_le_mul_of_nonneg_left hσ_le hh_pos.le
      _ ≤ ((3 / 2 : ℝ) * (a / V)) * Real.sqrt V := mul_le_mul_of_nonneg_right hh_le_32 hsV_pos.le
      _ = (3 / 2 : ℝ) * (a / Real.sqrt V) := by
          have hsq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV_pos.le
          field_simp [hV_pos.ne', hsV_pos.ne']; rw [hsq]
  have hε_bound : ε ≤ 432 * M * (1 / Real.sqrt V + (3 / 2 : ℝ) * (a / V)) := by
    have hinv_le : mr⁻¹ ≤ h * σ + 1 := (inv_le_comm₀ hmr_pos (by positivity)).mpr hmr_ge
    calc ε = (s2pi * (144 * M / Real.sqrt V)) * mr⁻¹ := div_eq_mul_inv _ _
      _ ≤ (3 * (144 * M / Real.sqrt V)) * (h * σ + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hs2pi_le3 (by positivity)) hinv_le
            (by positivity) (by positivity)
      _ ≤ (3 * (144 * M / Real.sqrt V)) * ((3 / 2 : ℝ) * (a / Real.sqrt V) + 1) := by gcongr
      _ = 432 * M * (1 / Real.sqrt V + (3 / 2 : ℝ) * (a / V)) := by
          have hsq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV_pos.le
          field_simp [hV_pos.ne', hsV_pos.ne']; nlinarith
  have hε_le_half : ε ≤ 1 / 2 := by
    have h1 : 1 / Real.sqrt V ≤ (2400 * M)⁻¹ := by
      rw [one_div, inv_le_inv₀ hsV_pos (by positivity)]; exact hsV_ge
    have h2 : a / V ≤ (2400 * M)⁻¹ := (div_le_iff₀ hV_pos).mpr ha1
    have hsum : 1 / Real.sqrt V + (3 / 2 : ℝ) * (a / V) ≤ (5 / 2 : ℝ) * (2400 * M)⁻¹ := by
      linarith
    calc ε ≤ 432 * M * ((5 / 2 : ℝ) * (2400 * M)⁻¹) :=
          hε_bound.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = 432 * (5 / 2 : ℝ) / 2400 := by field_simp [hM_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hmills_log : |Real.log mr - Real.log (millsRatio (a / Real.sqrt V))| ≤
      8 * M ^ 2 * (a ^ 3 / V ^ (5 / 2 : ℝ)) := by
    have h1 := abs_log_millsRatio_sub_le (mul_nonneg hh_pos.le hσ_pos.le) (by positivity :
      0 ≤ a / Real.sqrt V)
    have hden : (1 : ℝ) ≤ min (h * σ) (a / Real.sqrt V) + 1 := by
      have : 0 ≤ min (h * σ) (a / Real.sqrt V) := le_min (by positivity) (by positivity)
      linarith
    have h2 : 2 * |h * σ - a / Real.sqrt V| / (min (h * σ) (a / Real.sqrt V) + 1) ≤
        2 * |h * σ - a / Real.sqrt V| := div_le_self (by positivity) hden
    exact (h1.trans h2).trans (by linarith)
  have ha4_le : a ^ 4 / V ^ 3 ≤ a ^ 3 / V ^ 2 := by
    have hc1 : (2400 * M)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by linarith)
    have hav : a / V ≤ 1 := ((div_le_iff₀ hV_pos).mpr ha1).trans hc1
    calc a ^ 4 / V ^ 3 = (a / V) * (a ^ 3 / V ^ 2) := by ring
      _ ≤ 1 * (a ^ 3 / V ^ 2) := mul_le_mul_of_nonneg_right hav (by positivity)
      _ = a ^ 3 / V ^ 2 := one_mul _
  have ha3_le : a ^ 3 / V ^ (5 / 2 : ℝ) ≤ a ^ 3 / V ^ 2 := by
    have hV52 : V ^ (5 / 2 : ℝ) = V ^ 2 * Real.sqrt V := by
      rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hV_pos,
        Real.rpow_two, ← Real.sqrt_eq_rpow]
    have hsV_ge1 : 1 ≤ Real.sqrt V := Real.le_sqrt_of_sq_le (by linarith)
    rw [hV52]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_right (by positivity) hsV_ge1)
  have hI_lo : (1 - ε) * (mr / s2pi) ≤ I := by
    have h1 := (abs_le.mp hbe_err).1
    have h2 : ε * (mr / s2pi) = 144 * M / Real.sqrt V := by
      dsimp only [ε]; field_simp [hs2pi_pos.ne', hmr_pos.ne']
    linarith
  have hI_hi : I ≤ (1 + ε) * (mr / s2pi) := by
    have h1 := (abs_le.mp hbe_err).2
    have h2 : ε * (mr / s2pi) = 144 * M / Real.sqrt V := by
      dsimp only [ε]; field_simp [hs2pi_pos.ne', hmr_pos.ne']
    linarith
  have hQ_eq : gaussianQ (a / Real.sqrt V) =
      Real.exp (-(a ^ 2 / (2 * V))) * (millsRatio (a / Real.sqrt V) / s2pi) := by
    have h1 := exp_mul_gaussianQ_eq_millsRatio_div (a / Real.sqrt V)
    have hsq : (a / Real.sqrt V) ^ 2 / 2 = a ^ 2 / (2 * V) := by
      rw [div_pow, Real.sq_sqrt hV_pos.le]; ring
    rw [hsq] at h1
    calc gaussianQ (a / Real.sqrt V)
        = Real.exp (-(a ^ 2 / (2 * V))) *
            (Real.exp (a ^ 2 / (2 * V)) * gaussianQ (a / Real.sqrt V)) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-(a ^ 2 / (2 * V))) * (millsRatio (a / Real.sqrt V) / s2pi) := by rw [h1]
  have hmr_pos2_val : 0 < millsRatio (a / Real.sqrt V) :=
    lt_of_lt_of_le (by positivity) (inv_add_one_le_millsRatio (by positivity))
  have hmr_eq : mr = Real.exp (Real.log mr - Real.log (millsRatio (a / Real.sqrt V))) *
      millsRatio (a / Real.sqrt V) := by
    rw [Real.exp_sub, Real.exp_log hmr_pos, Real.exp_log hmr_pos2_val,
      div_mul_cancel₀ _ hmr_pos2_val.ne']
  have htotal : 2 * ε + M ^ 2 * (a ^ 4 / V ^ 3) + 8 * M ^ 2 * (a ^ 3 / V ^ (5 / 2 : ℝ)) ≤
      1500 * M ^ 2 * (1 / Real.sqrt V + a / V + a ^ 3 / V ^ 2) := by
    have hM_le_sq : M ≤ M ^ 2 := by nlinarith
    have h1 : 2 * ε ≤ 864 * M * (1 / Real.sqrt V) + 1296 * M * (a / V) := by linarith
    have h2 : 864 * M * (1 / Real.sqrt V) ≤ 1500 * M ^ 2 * (1 / Real.sqrt V) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : 1296 * M * (a / V) ≤ 1500 * M ^ 2 * (a / V) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : M ^ 2 * (a ^ 4 / V ^ 3) ≤ M ^ 2 * (a ^ 3 / V ^ 2) :=
      mul_le_mul_of_nonneg_left ha4_le (sq_nonneg _)
    have h5 : 8 * M ^ 2 * (a ^ 3 / V ^ (5 / 2 : ℝ)) ≤ 8 * M ^ 2 * (a ^ 3 / V ^ 2) :=
      mul_le_mul_of_nonneg_left ha3_le (by positivity)
    have h6 : (9 : ℝ) * (M ^ 2 * (a ^ 3 / V ^ 2)) ≤ 1500 * (M ^ 2 * (a ^ 3 / V ^ 2)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hexp_pos1 : 0 < Real.exp (cgfVal - h * a) := Real.exp_pos _
  have hmr_pos2 : 0 < millsRatio (a / Real.sqrt V) / s2pi := div_pos hmr_pos2_val hs2pi_pos
  set E : ℝ := 2 * ε + M ^ 2 * (a ^ 4 / V ^ 3) + 8 * M ^ 2 * (a ^ 3 / V ^ (5 / 2 : ℝ))
  have hcore_lo : Real.exp (-E) * gaussianQ (a / Real.sqrt V) ≤ tailVal := by
    rw [htail, hQ_eq]
    have h1 : Real.exp (-2 * ε) ≤ 1 - ε := exp_neg_two_mul_le_one_sub hε0 hε_le_half
    have h2 : Real.exp (-(M ^ 2 * (a ^ 4 / V ^ 3))) * Real.exp (-(a ^ 2 / (2 * V))) ≤
        Real.exp (cgfVal - h * a) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hexp_err).1])
    have h3 : Real.exp (-(8 * M ^ 2 * (a ^ 3 / V ^ (5 / 2 : ℝ)))) *
        (millsRatio (a / Real.sqrt V) / s2pi) ≤ mr / s2pi := by
      rw [hmr_eq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hmills_log).1])) hmr_pos2.le
    calc Real.exp (-E) * (Real.exp (-(a ^ 2 / (2 * V))) * (millsRatio (a / Real.sqrt V) / s2pi))
        = (Real.exp (-(M ^ 2 * (a ^ 4 / V ^ 3))) * Real.exp (-(a ^ 2 / (2 * V)))) *
          (Real.exp (-2 * ε) * (Real.exp (-(8 * M ^ 2 * (a ^ 3 / V ^ (5 / 2 : ℝ)))) *
            (millsRatio (a / Real.sqrt V) / s2pi))) := by
          dsimp only [E]
          simp_rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ Real.exp (cgfVal - h * a) * ((1 - ε) * (mr / s2pi)) :=
          mul_le_mul h2 (mul_le_mul h1 h3 (by positivity) (by linarith)) (by positivity)
            hexp_pos1.le
      _ ≤ Real.exp (cgfVal - h * a) * I := mul_le_mul_of_nonneg_left hI_lo hexp_pos1.le
  have hcore_hi : tailVal ≤ Real.exp E * gaussianQ (a / Real.sqrt V) := by
    rw [htail, hQ_eq]
    have h1 : 1 + ε ≤ Real.exp (2 * ε) := by linarith [Real.add_one_le_exp (2 * ε)]
    have h2 : Real.exp (cgfVal - h * a) ≤
        Real.exp (M ^ 2 * (a ^ 4 / V ^ 3)) * Real.exp (-(a ^ 2 / (2 * V))) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hexp_err).2])
    have h3 : mr / s2pi ≤ Real.exp (8 * M ^ 2 * (a ^ 3 / V ^ (5 / 2 : ℝ))) *
        (millsRatio (a / Real.sqrt V) / s2pi) := by
      rw [hmr_eq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hmills_log).2])) hmr_pos2.le
    calc Real.exp (cgfVal - h * a) * I
        ≤ Real.exp (cgfVal - h * a) * ((1 + ε) * (mr / s2pi)) :=
          mul_le_mul_of_nonneg_left hI_hi hexp_pos1.le
      _ ≤ (Real.exp (M ^ 2 * (a ^ 4 / V ^ 3)) * Real.exp (-(a ^ 2 / (2 * V)))) *
          (Real.exp (2 * ε) * (Real.exp (8 * M ^ 2 * (a ^ 3 / V ^ (5 / 2 : ℝ))) *
            (millsRatio (a / Real.sqrt V) / s2pi))) :=
          mul_le_mul h2 (mul_le_mul h1 h3 (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = Real.exp E * (Real.exp (-(a ^ 2 / (2 * V))) * (millsRatio (a / Real.sqrt V) / s2pi)) := by
          dsimp only [E]
          simp_rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hQ_pos : 0 < gaussianQ (a / Real.sqrt V) := gaussianQ_pos _
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hQ_pos.le).trans hcore_lo,
    hcore_hi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htotal) hQ_pos.le)⟩

/-- Uniform Cramér relative tail approximation for `radSumLaw k d` on `0 < a ≤ c₂ * V`. -/
theorem rad_cramer_rel_tail_bounds {M : ℝ} (hM : 1 ≤ M) :
    ∃ (c₂ C₆ V₀ : ℝ), 0 < c₂ ∧ 0 < C₆ ∧ 1 ≤ V₀ ∧
      ∀ {k : ℕ} {d : Fin k → ℝ}, (∀ j : Fin k, |d j| ≤ M) →
        V₀ ≤ ∑ j : Fin k, d j ^ 2 →
        ∀ {a : ℝ}, 0 < a → a ≤ c₂ * (∑ j : Fin k, d j ^ 2) →
          Real.exp (-C₆ * (1 / Real.sqrt (∑ j : Fin k, d j ^ 2) +
              a / (∑ j : Fin k, d j ^ 2) + a ^ 3 / (∑ j : Fin k, d j ^ 2) ^ 2)) *
            gaussianQ (a / Real.sqrt (∑ j : Fin k, d j ^ 2)) ≤
              (radSumLaw k d).real (Ioi a) ∧
          (radSumLaw k d).real (Ioi a) ≤
            Real.exp (C₆ * (1 / Real.sqrt (∑ j : Fin k, d j ^ 2) +
              a / (∑ j : Fin k, d j ^ 2) + a ^ 3 / (∑ j : Fin k, d j ^ 2) ^ 2)) *
            gaussianQ (a / Real.sqrt (∑ j : Fin k, d j ^ 2)) := by
  have hM_pos : 0 < M := by linarith
  let c₂ : ℝ := (2400 * M)⁻¹
  let V₀ : ℝ := (2400 * M) ^ 2
  let C₆ : ℝ := 1500 * M ^ 2
  refine ⟨c₂, C₆, V₀, by dsimp only [c₂]; positivity, by dsimp only [C₆]; positivity,
    by dsimp only [V₀]; nlinarith, fun {k} {d} hd hV {a} ha0 ha1 ↦ ?_⟩
  set V : ℝ := ∑ j : Fin k, d j ^ 2
  have hV_pos : 0 < V := by
    have : 1 ≤ V₀ := by dsimp only [V₀]; nlinarith
    linarith
  have ha_le_4M : a ≤ (4 * M)⁻¹ * V :=
    ha1.trans (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by linarith)) hV_pos.le)
  obtain ⟨h, hh0, hh1, hmean_h⟩ := rad_invert_mean hM hd hV_pos ha0.le ha_le_4M
  obtain ⟨hh_pos, hh_le_32, hσ_pos, hσ_le, hmem, hexp_err, hmills_arg⟩ :=
    rad_cramer_tilt_estimates hM hd hV_pos ha0 hh0 hh1 hmean_h
  have htail := measureReal_Ioi_eq_exp_mul_integral_tilted hh_pos hmem a
  have hbe_err := rad_cramer_be_integral_err hM hd hV_pos hh_pos hh1 hmean_h hσ_pos hmem
  exact rad_cramer_combine_bounds hM hV ha0 ha1 hh_pos hh_le_32 hσ_pos hσ_le
    hexp_err hmills_arg htail hbe_err

/-- Uniform same-variance lower and upper quantile deviation bounds for `radSumLaw k d`
on `|y| ≤ c₁ * V`. -/
theorem rad_quantile_both_same_var_dev_le {M : ℝ} (hM : 1 ≤ M) :
    ∃ (c₁ D V₁ : ℝ), 0 < c₁ ∧ 1 ≤ D ∧ 1 ≤ V₁ ∧
      ∀ {k : ℕ} {d : Fin k → ℝ}, (∀ j : Fin k, |d j| ≤ M) →
        V₁ ≤ ∑ j : Fin k, d j ^ 2 →
        ∀ {y : ℝ}, |y| ≤ c₁ * (∑ j : Fin k, d j ^ 2) →
          |(radSumLaw k d).quantile
              (cdf (gaussianReal 0 ⟨∑ j : Fin k, d j ^ 2,
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩) y) - y| ≤
            D * (1 + y ^ 2 / (∑ j : Fin k, d j ^ 2)) ∧
          |(radSumLaw k d).upperQuantile
              (cdf (gaussianReal 0 ⟨∑ j : Fin k, d j ^ 2,
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩) y) - y| ≤
            D * (1 + y ^ 2 / (∑ j : Fin k, d j ^ 2)) := by
  have hM_pos : 0 < M := by linarith
  obtain ⟨c₂, C₆, V₀, hc₂_pos, hC₆_pos, hV₀_ge1, hrel⟩ := rad_cramer_rel_tail_bounds hM
  let B : ℝ := 72 * M
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let δ₀ : ℝ := 2000 * B
  let D : ℝ := max 1 (max δ₀ (16 * C₆))
  have hD_ge1 : 1 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := by linarith
  have hD_ge_δ₀ : δ₀ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD_ge_C₆ : 16 * C₆ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  let c₁ : ℝ := min (c₂ / 2) (1 / (4 * D))
  have hc₁_pos : 0 < c₁ := lt_min (half_pos hc₂_pos) (by positivity)
  let V₁ : ℝ := max V₀ (D ^ 2)
  have hV₁_ge1 : 1 ≤ V₁ := hV₀_ge1.trans (le_max_left _ _)
  have hright : ∀ {k : ℕ} {d : Fin k → ℝ}, (∀ j : Fin k, |d j| ≤ M) →
      V₁ ≤ ∑ j : Fin k, d j ^ 2 → ∀ {y : ℝ}, 0 ≤ y → y ≤ c₁ * (∑ j : Fin k, d j ^ 2) →
        y - D * (1 + y ^ 2 / (∑ j : Fin k, d j ^ 2)) ≤
          (radSumLaw k d).quantile
            (cdf (gaussianReal 0 ⟨∑ j : Fin k, d j ^ 2,
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩) y) ∧
        (radSumLaw k d).upperQuantile
            (cdf (gaussianReal 0 ⟨∑ j : Fin k, d j ^ 2,
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩) y) ≤
          y + D * (1 + y ^ 2 / (∑ j : Fin k, d j ^ 2)) := by
    intro k d hd hV y hy0 hy1
    set V : ℝ := ∑ j : Fin k, d j ^ 2
    have hV_ge_V₀ : V₀ ≤ V := (le_max_left _ _).trans hV
    have hV_ge1 : 1 ≤ V := hV₁_ge1.trans hV
    have hV_pos : 0 < V := by linarith
    have hsV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
    have hD_le_sV : D ≤ Real.sqrt V := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hV)
    set vNN : ℝ≥0 := ⟨V, hV_pos.le⟩
    have hv_ne : vNN ≠ 0 := by
      intro h0
      have : V = 0 := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h0
      linarith
    have ht0 : 0 < cdf (gaussianReal 0 vNN) y :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 hv_ne y
    have ht1 : cdf (gaussianReal 0 vNN) y < 1 :=
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 hv_ne y
    by_cases hy_ctr : y ≤ 2 * Real.sqrt V
    · -- Center regime: Berry–Esseen at `h = 0`
      have hbe0 : ∀ z : ℝ, |cdf (radSumLaw k d) z - cdf (gaussianReal 0 1) (z / Real.sqrt V)| ≤
          B / Real.sqrt V := fun z ↦ by
        have h1 := radSumLaw_tilted_berry_esseen_le hM hd hV_pos
          (by rw [abs_zero]; positivity : |(0 : ℝ)| ≤ (2 * M)⁻¹) (z / Real.sqrt V)
        have htil0 : (radSumLaw k d).tilted ((0 : ℝ) * ·) = radSumLaw k d := by
          simp
        have harg : (∑ j : Fin k, d j * Real.tanh (0 * d j)) +
            Real.sqrt (∑ j : Fin k, d j ^ 2 * (Real.cosh (0 * d j) ^ 2)⁻¹) * (z / Real.sqrt V) =
            z := by
          simp only [zero_mul, Real.tanh_zero, mul_zero, Finset.sum_const_zero, zero_add,
            Real.cosh_zero, one_pow, inv_one, mul_one]
          exact mul_div_cancel₀ z hsV_pos.ne'
        rw [htil0, harg, ← cdf_eq_real] at h1
        exact h1
      have hcdf_g : cdf (gaussianReal 0 vNN) y = cdf (gaussianReal 0 1) (y / Real.sqrt V) := by
        rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne y,
          sub_zero, show (vNN : ℝ) = V from rfl]
      have hgauss_inc : ∀ a b : ℝ, a ≤ b → -3 ≤ a → b ≤ 3 →
          (b - a) / 1000 ≤ cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a :=
        fun a b hab ha hb ↦ by
          have hderiv : ∀ s ∈ Icc a b,
              HasDerivAt (fun t ↦ cdf (gaussianReal 0 1) t - t / 1000)
                (gaussianPDFReal 0 1 s - 1 / 1000) s := fun s _ ↦
            (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero s).sub
              ((hasDerivAt_id s).div_const 1000)
          have hmono : MonotoneOn (fun t ↦ cdf (gaussianReal 0 1) t - t / 1000) (Icc a b) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
              (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
              (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
              fun s hs ↦ ?_
            rw [(hderiv s (interior_subset hs)).deriv]
            have hs3 : |s| ≤ 3 := abs_le.mpr ⟨by linarith [(interior_subset hs).1],
              by linarith [(interior_subset hs).2]⟩
            linarith [inv_thousand_le_gaussianPDFReal_of_abs_le_three hs3]
          have := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
          linarith
      have hy_div : y / Real.sqrt V ≤ 2 := (div_le_iff₀ hsV_pos).mpr hy_ctr
      have hδ_div : δ₀ / Real.sqrt V ≤ 1 := (div_le_one hsV_pos).mpr (hD_ge_δ₀.trans hD_le_sV)
      have hB_sV : 0 < B / Real.sqrt V := div_pos hB_pos hsV_pos
      have hctr : y - δ₀ ≤ (radSumLaw k d).quantile (cdf (gaussianReal 0 vNN) y) ∧
          (radSumLaw k d).upperQuantile (cdf (gaussianReal 0 vNN) y) ≤ y + δ₀ := by
        refine quantile_sandwich_of_cdf_lt ht0 ht1 ?_ ?_
        · have hbe := (abs_le.mp (hbe0 (y - δ₀))).2
          have hinc := hgauss_inc ((y - δ₀) / Real.sqrt V) (y / Real.sqrt V)
            (div_le_div_of_nonneg_right (by dsimp only [δ₀]; linarith) hsV_pos.le)
            (by rw [sub_div]; linarith [div_nonneg hy0 hsV_pos.le])
            (by linarith)
          have hgap : (y / Real.sqrt V - (y - δ₀) / Real.sqrt V) / 1000 =
              2 * (B / Real.sqrt V) := by
            dsimp only [δ₀, B]; field_simp [hsV_pos.ne']; ring
          rw [hcdf_g]; dsimp only [B] at hgap hB_sV; linarith
        · have hbe := (abs_le.mp (hbe0 (y + δ₀))).1
          have hinc := hgauss_inc (y / Real.sqrt V) ((y + δ₀) / Real.sqrt V)
            (div_le_div_of_nonneg_right (by dsimp only [δ₀]; linarith) hsV_pos.le)
            (by linarith [div_nonneg hy0 hsV_pos.le])
            (by rw [add_div]; linarith)
          have hgap : ((y + δ₀) / Real.sqrt V - y / Real.sqrt V) / 1000 =
              2 * (B / Real.sqrt V) := by
            dsimp only [δ₀, B]; field_simp [hsV_pos.ne']; ring
          rw [hcdf_g]; dsimp only [B] at hgap hB_sV; linarith
      have hδ_le : δ₀ ≤ D * (1 + y ^ 2 / V) := by
        have : 0 ≤ y ^ 2 / V := by positivity
        calc δ₀ ≤ D := hD_ge_δ₀
          _ ≤ D * (1 + y ^ 2 / V) := by nlinarith
      exact ⟨by linarith [hctr.1], by linarith [hctr.2]⟩
    · -- Moderate-deviation regime: `2 * √V < y ≤ c₁ * V`
      have hy_ctr : 2 * Real.sqrt V < y := lt_of_not_ge hy_ctr
      have hy_pos : 0 < y := by linarith
      set δ : ℝ := D * (1 + y ^ 2 / V)
      have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
      have hδ_le_34 : δ ≤ (3 / 4 : ℝ) * y := by
        have h1 : D ≤ y / 2 := by linarith
        have h2 : D * (y ^ 2 / V) ≤ y / 4 := by
          have hc₁D : c₁ ≤ 1 / (4 * D) := min_le_right _ _
          have hyV : y / V ≤ 1 / (4 * D) := ((div_le_iff₀ hV_pos).mpr hy1).trans hc₁D
          calc D * (y ^ 2 / V) = y * (D * (y / V)) := by ring
            _ ≤ y * (D * (1 / (4 * D))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyV hD_pos.le) hy0
            _ = y / 4 := by field_simp [hD_pos.ne']
        calc δ = D + D * (y ^ 2 / V) := by dsimp only [δ]; ring
          _ ≤ y / 2 + y / 4 := add_le_add h1 h2
          _ = (3 / 4 : ℝ) * y := by ring
      have hxm_lo : 0 < y - δ := by linarith
      have hxm_hi : y + δ ≤ c₂ * V := by
        have hc₁c₂ : c₁ ≤ c₂ / 2 := min_le_left _ _
        calc y + δ ≤ 2 * y := by linarith
          _ ≤ 2 * (c₁ * V) := by linarith
          _ ≤ 2 * ((c₂ / 2) * V) := by nlinarith [mul_le_mul_of_nonneg_right hc₁c₂ hV_pos.le]
          _ = c₂ * V := by ring
      have hcdf_g : cdf (gaussianReal 0 vNN) y = 1 - gaussianQ (y / Real.sqrt V) := by
        rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne y,
          sub_zero, show (vNN : ℝ) = V from rfl]
        linarith [gaussianQ_eq_one_sub_cdf (y / Real.sqrt V)]
      have hcdf_sum (z : ℝ) : cdf (radSumLaw k d) z = 1 - (radSumLaw k d).real (Ioi z) := by
        rw [cdf_eq_real]
        have hcompl : (Iic z)ᶜ = Ioi z := compl_Iic
        rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Iic]
        ring
      have h1sV : 1 / Real.sqrt V ≤ y / V := by
        rw [div_le_div_iff₀ hsV_pos hV_pos]
        nlinarith [Real.mul_self_sqrt hV_pos.le]
      have hQ_pos : 0 < gaussianQ (y / Real.sqrt V) := gaussianQ_pos _
      refine quantile_sandwich_of_cdf_lt ht0 ht1 ?_ ?_
      · rw [hcdf_sum, hcdf_g]
        have hlo := (hrel hd hV_ge_V₀ hxm_lo (by linarith)).1
        have hrat := gaussianQ_le_exp_mul_gaussianQ (v := (y - δ) / Real.sqrt V)
          (w := y / Real.sqrt V) (div_le_div_of_nonneg_right (by linarith) hsV_pos.le)
        have hexp_drop : (y / Real.sqrt V - (y - δ) / Real.sqrt V) *
            (y / Real.sqrt V + (y - δ) / Real.sqrt V) / 2 = δ * (2 * y - δ) / (2 * V) := by
          have hsq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV_pos.le
          field_simp [hsV_pos.ne']; rw [hsq]; ring
        have hgain_gt : C₆ * (1 / Real.sqrt V + (y - δ) / V + (y - δ) ^ 3 / V ^ 2) <
            δ * (2 * y - δ) / (2 * V) := by
          have h3 : (y - δ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hxm_lo.le (by linarith) 3
          have herr : 1 / Real.sqrt V + (y - δ) / V + (y - δ) ^ 3 / V ^ 2 ≤
              2 * (y / V + y ^ 3 / V ^ 2) := by
            have ha : (y - δ) / V ≤ y / V := div_le_div_of_nonneg_right (by linarith) hV_pos.le
            have hb : (y - δ) ^ 3 / V ^ 2 ≤ y ^ 3 / V ^ 2 :=
              div_le_div_of_nonneg_right h3 (by positivity)
            linarith [show (0 : ℝ) ≤ y ^ 3 / V ^ 2 by positivity]
          have hdrop_ge : (D / 2) * (y / V + y ^ 3 / V ^ 2) ≤ δ * (2 * y - δ) / (2 * V) := by
            have h2y : y ≤ 2 * y - δ := by linarith
            calc (D / 2) * (y / V + y ^ 3 / V ^ 2) = δ * y / (2 * V) := by
                  dsimp only [δ]; field_simp [hV_pos.ne']
              _ ≤ δ * (2 * y - δ) / (2 * V) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h2y hδ_pos.le) (by positivity)
          have hy_sum_pos : 0 < y / V + y ^ 3 / V ^ 2 := by positivity
          have h1 : C₆ * (1 / Real.sqrt V + (y - δ) / V + (y - δ) ^ 3 / V ^ 2) ≤
              (2 * C₆) * (y / V + y ^ 3 / V ^ 2) := by
            calc C₆ * _ ≤ C₆ * (2 * (y / V + y ^ 3 / V ^ 2)) :=
                  mul_le_mul_of_nonneg_left herr hC₆_pos.le
              _ = (2 * C₆) * (y / V + y ^ 3 / V ^ 2) := by ring
          have h2 : (2 * C₆) * (y / V + y ^ 3 / V ^ 2) < (D / 2) * (y / V + y ^ 3 / V ^ 2) :=
            mul_lt_mul_of_pos_right (by linarith) hy_sum_pos
          linarith
        have hQ_lt : gaussianQ (y / Real.sqrt V) <
            Real.exp (-C₆ * (1 / Real.sqrt V + (y - δ) / V + (y - δ) ^ 3 / V ^ 2)) *
              gaussianQ ((y - δ) / Real.sqrt V) := by
          have hexp_lt : Real.exp (-(δ * (2 * y - δ) / (2 * V))) <
              Real.exp (-C₆ * (1 / Real.sqrt V + (y - δ) / V + (y - δ) ^ 3 / V ^ 2)) :=
            Real.exp_lt_exp.mpr (by linarith)
          have hneg_eq : -(y / Real.sqrt V - (y - δ) / Real.sqrt V) *
              (y / Real.sqrt V + (y - δ) / Real.sqrt V) / 2 = -(δ * (2 * y - δ) / (2 * V)) := by
            rw [← hexp_drop]; ring
          rw [hneg_eq] at hrat
          exact hrat.trans_lt (mul_lt_mul_of_pos_right hexp_lt (gaussianQ_pos _))
        linarith
      · rw [hcdf_sum, hcdf_g]
        have hhi := (hrel hd hV_ge_V₀ (by linarith) hxm_hi).2
        have hrat := gaussianQ_le_exp_mul_gaussianQ (v := y / Real.sqrt V)
          (w := (y + δ) / Real.sqrt V) (div_le_div_of_nonneg_right (by linarith) hsV_pos.le)
        have hexp_drop : ((y + δ) / Real.sqrt V - y / Real.sqrt V) *
            ((y + δ) / Real.sqrt V + y / Real.sqrt V) / 2 = δ * (2 * y + δ) / (2 * V) := by
          have hsq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV_pos.le
          field_simp [hsV_pos.ne']; rw [hsq]; ring
        have hgain_gt : C₆ * (1 / Real.sqrt V + (y + δ) / V + (y + δ) ^ 3 / V ^ 2) <
            δ * (2 * y + δ) / (2 * V) := by
          have h3 : (y + δ) ^ 3 ≤ 8 * y ^ 3 := by
            have hle : y + δ ≤ 2 * y := by linarith
            calc (y + δ) ^ 3 ≤ (2 * y) ^ 3 := pow_le_pow_left₀ (by linarith) hle 3
              _ = 8 * y ^ 3 := by ring
          have herr : 1 / Real.sqrt V + (y + δ) / V + (y + δ) ^ 3 / V ^ 2 ≤
              8 * (y / V + y ^ 3 / V ^ 2) := by
            have ha : (y + δ) / V ≤ 2 * (y / V) := by
              rw [show 2 * (y / V) = (2 * y) / V by ring]
              exact div_le_div_of_nonneg_right (by linarith) hV_pos.le
            have hb : (y + δ) ^ 3 / V ^ 2 ≤ 8 * (y ^ 3 / V ^ 2) := by
              rw [show 8 * (y ^ 3 / V ^ 2) = (8 * y ^ 3) / V ^ 2 by ring]
              exact div_le_div_of_nonneg_right h3 (by positivity)
            linarith [show (0 : ℝ) ≤ y / V by positivity]
          have hdrop_ge : D * (y / V + y ^ 3 / V ^ 2) ≤ δ * (2 * y + δ) / (2 * V) := by
            have h2y : 2 * y ≤ 2 * y + δ := by linarith
            calc D * (y / V + y ^ 3 / V ^ 2) = δ * (2 * y) / (2 * V) := by
                  dsimp only [δ]; field_simp [hV_pos.ne']
              _ ≤ δ * (2 * y + δ) / (2 * V) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h2y hδ_pos.le) (by positivity)
          have hy_sum_pos : 0 < y / V + y ^ 3 / V ^ 2 := by positivity
          have h1 : C₆ * (1 / Real.sqrt V + (y + δ) / V + (y + δ) ^ 3 / V ^ 2) ≤
              (8 * C₆) * (y / V + y ^ 3 / V ^ 2) := by
            calc C₆ * _ ≤ C₆ * (8 * (y / V + y ^ 3 / V ^ 2)) :=
                  mul_le_mul_of_nonneg_left herr hC₆_pos.le
              _ = (8 * C₆) * (y / V + y ^ 3 / V ^ 2) := by ring
          have h2 : (8 * C₆) * (y / V + y ^ 3 / V ^ 2) < D * (y / V + y ^ 3 / V ^ 2) :=
            mul_lt_mul_of_pos_right (by linarith) hy_sum_pos
          linarith
        have hneg_eq : -((y + δ) / Real.sqrt V - y / Real.sqrt V) *
            ((y + δ) / Real.sqrt V + y / Real.sqrt V) / 2 = -(δ * (2 * y + δ) / (2 * V)) := by
          rw [← hexp_drop]; ring
        rw [hneg_eq] at hrat
        have hQ_lt : Real.exp (C₆ * (1 / Real.sqrt V + (y + δ) / V + (y + δ) ^ 3 / V ^ 2)) *
            gaussianQ ((y + δ) / Real.sqrt V) < gaussianQ (y / Real.sqrt V) := by
          have hexp_lt : Real.exp (C₆ * (1 / Real.sqrt V + (y + δ) / V + (y + δ) ^ 3 / V ^ 2)) *
              Real.exp (-(δ * (2 * y + δ) / (2 * V))) < 1 := by
            rw [← Real.exp_add, Real.exp_lt_one_iff]; linarith
          calc Real.exp (C₆ * (1 / Real.sqrt V + (y + δ) / V + (y + δ) ^ 3 / V ^ 2)) *
                gaussianQ ((y + δ) / Real.sqrt V)
              ≤ Real.exp (C₆ * (1 / Real.sqrt V + (y + δ) / V + (y + δ) ^ 3 / V ^ 2)) *
                  (Real.exp (-(δ * (2 * y + δ) / (2 * V))) * gaussianQ (y / Real.sqrt V)) :=
                mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le
            _ = (Real.exp (C₆ * (1 / Real.sqrt V + (y + δ) / V + (y + δ) ^ 3 / V ^ 2)) *
                  Real.exp (-(δ * (2 * y + δ) / (2 * V)))) * gaussianQ (y / Real.sqrt V) := by ring
            _ < 1 * gaussianQ (y / Real.sqrt V) := mul_lt_mul_of_pos_right hexp_lt hQ_pos
            _ = gaussianQ (y / Real.sqrt V) := one_mul _
        linarith
  -- Extend from `y ≥ 0` to all `|y| ≤ c₁ * V` by symmetry `map_neg_radSumLaw`
  refine ⟨c₁, D, V₁, hc₁_pos, hD_ge1, hV₁_ge1, fun {k} {d} hd hV {y} hy ↦ ?_⟩
  set V : ℝ := ∑ j : Fin k, d j ^ 2
  have hV_pos : 0 < V := by linarith
  set vNN : ℝ≥0 := ⟨V, hV_pos.le⟩
  have hv_ne : vNN ≠ 0 := by
    intro h0
    have : V = 0 := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h0
    linarith
  have ht0 : 0 < cdf (gaussianReal 0 vNN) y :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 hv_ne y
  have ht1 : cdf (gaussianReal 0 vNN) y < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 hv_ne y
  rcases le_total 0 y with hy0 | hy0
  · have hr := hright hd hV hy0 (by rwa [abs_of_nonneg hy0] at hy)
    have hqu : (radSumLaw k d).quantile (cdf (gaussianReal 0 vNN) y) ≤
        (radSumLaw k d).upperQuantile (cdf (gaussianReal 0 vNN) y) :=
      Measure.quantile_le_upperQuantile (radSumLaw k d) ht0 ht1
    exact ⟨abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
  · have hny0 : 0 ≤ -y := neg_nonneg.mpr hy0
    have hny1 : -y ≤ c₁ * V := by rwa [abs_of_nonpos hy0] at hy
    have hr := hright hd hV hny0 hny1
    have hsym_cdf : 1 - cdf (gaussianReal 0 vNN) y = cdf (gaussianReal 0 vNN) (-y) := by
      have := cdf_gaussianReal_zero_neg hv_ne (-y)
      rw [neg_neg] at this; linarith
    have hlo := neg_upperQuantile_map_neg_le_quantile (radSumLaw k d) ht0 ht1
    have hhi := upperQuantile_le_neg_quantile_map_neg (radSumLaw k d) ht0 ht1
    rw [map_neg_radSumLaw, hsym_cdf] at hlo hhi
    have hqu : (radSumLaw k d).quantile (cdf (gaussianReal 0 vNN) y) ≤
        (radSumLaw k d).upperQuantile (cdf (gaussianReal 0 vNN) y) :=
      Measure.quantile_le_upperQuantile (radSumLaw k d) ht0 ht1
    have hsq : (-y) ^ 2 = y ^ 2 := neg_sq y
    rw [hsq] at hr
    exact ⟨abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩,
      abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩

/-- Uniform same-variance quantile deviation bound for `radSumLaw k d` on `|y| ≤ c₁ * V`. -/
theorem rad_quantile_same_var_dev_le {M : ℝ} (hM : 1 ≤ M) :
    ∃ (c₁ D V₁ : ℝ), 0 < c₁ ∧ 1 ≤ D ∧ 1 ≤ V₁ ∧
      ∀ {k : ℕ} {d : Fin k → ℝ}, (∀ j : Fin k, |d j| ≤ M) →
        V₁ ≤ ∑ j : Fin k, d j ^ 2 →
        ∀ {y : ℝ}, |y| ≤ c₁ * (∑ j : Fin k, d j ^ 2) →
          |(radSumLaw k d).quantile
              (cdf (gaussianReal 0 ⟨∑ j : Fin k, d j ^ 2,
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩) y) - y| ≤
            D * (1 + y ^ 2 / (∑ j : Fin k, d j ^ 2)) := by
  obtain ⟨c₁, D, V₁, hc₁, hD, hV₁, hboth⟩ := rad_quantile_both_same_var_dev_le hM
  exact ⟨c₁, D, V₁, hc₁, hD, hV₁, fun {_} {_} hd hV {_} hy ↦ (hboth hd hV hy).1⟩

end RadCramerQuantile

end ProbabilityTheory
