module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Complex Incomplete Gamma Functions and Incomplete Pochhammer Symbols

This module extends the real lower and upper incomplete Gamma functions
(`TauCeti.lowerIncompleteGamma` and `Real.upperIncompleteGamma`) to complex shape parameters
`s : ℂ` and real cutoff `x : ℝ`, and develops the associated complex incomplete Pochhammer
symbols `(c; x)_ν` (lower) and `[c; x]_ν` (upper):

* `PaperLib.IncompleteGamma.lowerIncompleteGamma s x`:
  `γ(s, x) = ∫ t in 0..max x 0, exp (-t) * t ^ (s - 1)` for `0 < s.re`, extended by `0` for
  `s.re ≤ 0`.
* `PaperLib.IncompleteGamma.upperIncompleteGamma s x`:
  `Γ(s, x) = ∫ t in Set.Ioi x, t ^ (s - 1) * exp (-t)` for `0 < x` (all `s : ℂ`),
  `Complex.Gamma s` for `x ≤ 0` with `0 < s.re`, and `0` otherwise.
* `Complex.lowerIncompletePochhammer c x ν`: `(c; x)_ν = γ(c + ν, x) / Γ(c)`.
* `Complex.upperIncompletePochhammer c x ν`: `[c; x]_ν = Γ(c + ν, x) / Γ(c)`.

## Main declarations

* `PaperLib.IncompleteGamma.lowerIncompleteGamma`,
  `PaperLib.IncompleteGamma.upperIncompleteGamma`,
  `PaperLib.IncompleteGamma.lowerIncompleteGamma_def`,
  `PaperLib.IncompleteGamma.upperIncompleteGamma_def`: definitions and unfolding lemmas.
* `Complex.ofReal_lowerIncompleteGamma`, `Complex.ofReal_upperIncompleteGamma`: coercions from
  `TauCeti.lowerIncompleteGamma` and `Real.upperIncompleteGamma` on all of `ℝ × ℝ`.
* `Complex.lowerIncompleteGamma_of_nonpos_left`, `Complex.lowerIncompleteGamma_of_nonpos_right`,
  `PaperLib.IncompleteGamma.lowerIncompleteGamma_zero_right`,
  `Complex.upperIncompleteGamma_of_nonpos_right`,
  `PaperLib.IncompleteGamma.upperIncompleteGamma_zero_right`,
  `Complex.upperIncompleteGamma_of_nonpos_left_nonpos_right`: boundary reductions.
* `Complex.integrableOn_cpow_mul_exp_neg_Ioi`,
  `Complex.integrableOn_cpow_mul_exp_neg_Ioi_zero`,
  `Complex.integrableOn_cpow_mul_exp_neg_Ioi_of_re_pos`,
  `Complex.not_integrableOn_cpow_mul_exp_neg_Ioi_zero`,
  `PaperLib.IncompleteGamma.upperIncompleteGamma_eq_integral`: sharp integrability and integral
  formula.
* `Complex.lowerIncompleteGamma_add_upperIncompleteGamma`,
  `Complex.lowerIncompleteGamma_add_upperIncompleteGamma_of_re_pos`,
  `Complex.upperIncompleteGamma_eq_gamma_sub`: complement identities `γ(s, x) + Γ(s, x) = Γ(s)`.
* `Complex.norm_upperIncompleteGamma_le_of_pos`, `Complex.norm_upperIncompleteGamma_le`,
  `Complex.norm_upperIncompleteGamma_le_Gamma_re`,
  `Complex.norm_upperIncompleteGamma_le_Gamma_re_of_re_pos`,
  `Complex.norm_lowerIncompleteGamma_le`, `Complex.norm_lowerIncompleteGamma_le_Gamma_re`:
  modulus bounds in terms of real incomplete and complete Gamma values.
* `Complex.lowerIncompleteGamma_add_one`, `Complex.upperIncompleteGamma_add_one`,
  `Complex.upperIncompleteGamma_add_one_of_pos_right`, `Complex.lowerIncompleteGamma_one_left`,
  `PaperLib.IncompleteGamma.upperIncompleteGamma_one_left`,
  `Complex.upperIncompleteGamma_nat_add_one`, `Complex.lowerIncompleteGamma_nat_add_one`:
  functional recurrences, exponential evaluations, and Erlang finite series.
* `Complex.upperIncompletePochhammer`, `Complex.lowerIncompletePochhammer`,
  `Complex.upperIncompletePochhammer_def`, `Complex.lowerIncompletePochhammer_def`,
  `Complex.upperIncompletePochhammer_zero_nat`,
  `Complex.lowerIncompletePochhammer_add_upperIncompletePochhammer`,
  `Complex.lowerIncompletePochhammer_add_upperIncompletePochhammer_nat`,
  `Complex.norm_upperIncompletePochhammer_nat_le`,
  `Complex.norm_upperIncompletePochhammer_nat_le_ascPochhammer`,
  `Complex.norm_lowerIncompletePochhammer_nat_le`,
  `Complex.upperIncompletePochhammer_one_nat`, `Complex.lowerIncompletePochhammer_one_nat`:
  complex incomplete Pochhammer API.
* `Complex.upperIncompleteGamma_one_one`, `Complex.lowerIncompleteGamma_one_one`,
  `Complex.upperIncompletePochhammer_one_one_two`,
  `Complex.lowerIncompletePochhammer_one_one_two`,
  `Complex.lowerIncompletePochhammer_add_upperIncompletePochhammer_witness`: concrete witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology Interval

namespace PaperLib.IncompleteGamma

/-! ### Core definitions and real coercions -/

/-- The complex lower incomplete Gamma function
`γ(s, x) = ∫ t in 0..max x 0, exp (-t) * t ^ (s - 1)` for `0 < s.re`, extended by `0` when
`s.re ≤ 0`. -/
def lowerIncompleteGamma (s : ℂ) (x : ℝ) : ℂ :=
  if 0 < s.re then Complex.partialGamma s (max x 0) else 0

/-- Unfolding lemma for `PaperLib.IncompleteGamma.lowerIncompleteGamma`. -/
theorem lowerIncompleteGamma_def (s : ℂ) (x : ℝ) :
    lowerIncompleteGamma s x = if 0 < s.re then Complex.partialGamma s (max x 0) else 0 := by
  rfl

/-- The complex upper incomplete Gamma function:
`Γ(s, x) = ∫ t in Set.Ioi x, (t : ℂ) ^ (s - 1) * Complex.exp (-t)` for `0 < x`,
`Complex.Gamma s` for `x ≤ 0` and `0 < s.re`, and `0` when `x ≤ 0` and `s.re ≤ 0`. -/
def upperIncompleteGamma (s : ℂ) (x : ℝ) : ℂ :=
  if 0 < x then ∫ t in Set.Ioi x, (t : ℂ) ^ (s - 1) * Complex.exp (-t)
  else if 0 < s.re then Complex.Gamma s else 0

/-- Unfolding lemma for `PaperLib.IncompleteGamma.upperIncompleteGamma`. -/
theorem upperIncompleteGamma_def (s : ℂ) (x : ℝ) :
    upperIncompleteGamma s x =
      if 0 < x then ∫ t in Set.Ioi x, (t : ℂ) ^ (s - 1) * Complex.exp (-t)
      else if 0 < s.re then Complex.Gamma s else 0 := by
  rfl

end PaperLib.IncompleteGamma

open PaperLib.IncompleteGamma

namespace Complex

private lemma integrand_eq (s : ℂ) (t : ℝ) :
    (t : ℂ) ^ (s - 1) * Complex.exp (-t) = ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
  rw [mul_comm, ← Complex.ofReal_neg, ← Complex.ofReal_exp]

private lemma norm_integrand_eq {s : ℂ} {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) * Complex.exp (-t)‖ = t ^ (s.re - 1) * Real.exp (-t) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp, neg_re, ofReal_re,
    sub_re, one_re]

private lemma norm_partialIntegrand_eq {s : ℂ} {t : ℝ} (ht : 0 < t) :
    ‖((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)‖ = t ^ (s.re - 1) * Real.exp (-t) := by
  rw [← integrand_eq s t, norm_integrand_eq ht]

/-- Coercion of `TauCeti.lowerIncompleteGamma` to `Complex.lowerIncompleteGamma` for all
real `s` and `x`. -/
theorem ofReal_lowerIncompleteGamma (s x : ℝ) :
    (TauCeti.lowerIncompleteGamma s x : ℂ) = lowerIncompleteGamma s x := by
  rw [lowerIncompleteGamma_def, ofReal_re]
  by_cases hs : 0 < s
  · rw [ite_eq_left hs]
    rcases le_or_gt x 0 with hx | hx
    · rw [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right s hx, ofReal_zero, max_eq_right hx,
        Complex.partialGamma, intervalIntegral.integral_same]
    · rw [TauCeti.ofReal_lowerIncompleteGamma_eq_partialGamma hx.le, max_eq_left hx.le]
  · rw [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_left (not_lt.1 hs), ofReal_zero,
      ite_eq_right hs]

/-- Coercion of `Real.upperIncompleteGamma` to `Complex.upperIncompleteGamma` for all
real `s` and `x`. -/
theorem ofReal_upperIncompleteGamma (s x : ℝ) :
    (Real.upperIncompleteGamma s x : ℂ) = upperIncompleteGamma s x := by
  rw [upperIncompleteGamma_def, ofReal_re]
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, Real.upperIncompleteGamma_eq_integral hx.le]
    have hcoe : ∀ r : ℝ, (r : ℂ) = @RCLike.ofReal ℂ _ r := fun _ ↦ rfl
    conv_lhs => rw [hcoe, ← integral_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦ ?_
    change ((t ^ (s - 1) * Real.exp (-t) : ℝ) : ℂ) = (t : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-t)
    rw [ofReal_mul, ofReal_cpow (hx.trans ht).le, ofReal_exp, ofReal_neg, ofReal_sub, ofReal_one]
  · rw [ite_eq_right hx]
    have hx' : x ≤ 0 := not_lt.1 hx
    by_cases hs : 0 < s
    · rw [ite_eq_left hs, Real.upperIncompleteGamma_of_nonpos hs hx', Complex.Gamma_ofReal]
    · rw [ite_eq_right hs, Real.upperIncompleteGamma_eq_zero_of_nonpos (not_lt.1 hs) hx',
        ofReal_zero]

/-- Outside the half-plane `0 < s.re`, `lowerIncompleteGamma s x = 0`. -/
@[simp, grind =]
theorem lowerIncompleteGamma_of_nonpos_left {s : ℂ} (hs : s.re ≤ 0) (x : ℝ) :
    lowerIncompleteGamma s x = 0 := by
  rw [lowerIncompleteGamma_def, ite_eq_right (not_lt.2 hs)]

/-- Below the support `x ≤ 0`, `lowerIncompleteGamma s x = 0`. -/
@[simp, grind =]
theorem lowerIncompleteGamma_of_nonpos_right (s : ℂ) {x : ℝ} (hx : x ≤ 0) :
    lowerIncompleteGamma s x = 0 := by
  rw [lowerIncompleteGamma_def, max_eq_right hx, Complex.partialGamma,
    intervalIntegral.integral_same, ite_self]

/-- For `0 < s.re` and `x ≤ 0`, `upperIncompleteGamma s x = Complex.Gamma s`. -/
@[simp, grind =]
theorem upperIncompleteGamma_of_nonpos_right {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : x ≤ 0) :
    upperIncompleteGamma s x = Complex.Gamma s := by
  rw [upperIncompleteGamma_def, ite_eq_right (not_lt.2 hx), ite_eq_left hs]

end Complex

namespace PaperLib.IncompleteGamma

/-- At `x = 0`, `lowerIncompleteGamma s 0 = 0`. -/
@[grind =]
theorem lowerIncompleteGamma_zero_right (s : ℂ) : lowerIncompleteGamma s 0 = 0 :=
  Complex.lowerIncompleteGamma_of_nonpos_right s le_rfl

/-- For `0 < s.re`, `upperIncompleteGamma s 0 = Complex.Gamma s`. -/
@[grind =]
theorem upperIncompleteGamma_zero_right {s : ℂ} (hs : 0 < s.re) :
    upperIncompleteGamma s 0 = Complex.Gamma s :=
  Complex.upperIncompleteGamma_of_nonpos_right hs le_rfl

end PaperLib.IncompleteGamma

namespace Complex

/-- When `s.re ≤ 0` and `x ≤ 0`, `upperIncompleteGamma s x = 0`. -/
@[simp, grind =]
theorem upperIncompleteGamma_of_nonpos_left_nonpos_right {s : ℂ} (hs : s.re ≤ 0) {x : ℝ}
    (hx : x ≤ 0) : upperIncompleteGamma s x = 0 := by
  rw [upperIncompleteGamma_def, ite_eq_right (not_lt.2 hx), ite_eq_right (not_lt.2 hs)]

/-! ### Integrability, integral representation, and complement identity -/

private lemma continuousOn_cpow_mul_exp_neg (s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (Ioi 0) := by
  refine ContinuousOn.mul ?_ (Complex.continuous_exp.comp continuous_ofReal.neg).continuousOn
  exact continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
    (continuousAt_cpow_const (ofReal_mem_slitPlane.2 ht)).comp continuous_ofReal.continuousAt

/-- For every `s : ℂ` and every `0 < x`, `t ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)` is
integrable on `Set.Ioi x`. -/
theorem integrableOn_cpow_mul_exp_neg_Ioi {s : ℂ} {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (Ioi x) := by
  refine (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s.re) hx).mono' ?_ ?_
  · exact ((continuousOn_cpow_mul_exp_neg s).mono (Ioi_subset_Ioi hx.le)).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
    exact (norm_integrand_eq (hx.trans ht)).le

/-- For `0 < s.re`, `t ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)` is integrable on
`Set.Ioi (0 : ℝ)`. -/
theorem integrableOn_cpow_mul_exp_neg_Ioi_zero {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (Ioi 0) :=
  (Complex.GammaIntegral_convergent hs).congr_fun
    (fun t _ ↦ (integrand_eq s t).symm) measurableSet_Ioi

/-- For `0 < s.re` and `0 ≤ x`, `t ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)` is integrable on
`Set.Ioi x`. -/
theorem integrableOn_cpow_mul_exp_neg_Ioi_of_re_pos {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (Ioi x) :=
  (integrableOn_cpow_mul_exp_neg_Ioi_zero hs).mono_set (Ioi_subset_Ioi hx)

/-- Converse integrability guard: for `s.re ≤ 0`, `t ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)`
is not integrable on `Set.Ioi (0 : ℝ)`. -/
theorem not_integrableOn_cpow_mul_exp_neg_Ioi_zero {s : ℂ} (hs : s.re ≤ 0) :
    ¬ IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (Ioi 0) := fun h ↦ by
  apply Real.not_integrableOn_rpow_mul_exp_neg_Ioi_zero hs
  refine IntegrableOn.congr_fun h.norm ?_ measurableSet_Ioi
  intro t (ht : 0 < t)
  exact norm_integrand_eq ht

private lemma integral_cpow_mul_exp_neg_Ioi_zero {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-t) = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ integrand_eq s t

end Complex

namespace PaperLib.IncompleteGamma

/-- For `0 ≤ x` in the convergent domain `0 < s.re ∨ 0 < x`, `upperIncompleteGamma s x` equals
the tail integral `∫ t in Set.Ioi x, (t : ℂ) ^ (s - 1) * Complex.exp (-t)`. -/
theorem upperIncompleteGamma_eq_integral {s : ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hdom : 0 < s.re ∨ 0 < x) :
    upperIncompleteGamma s x = ∫ t in Ioi x, (t : ℂ) ^ (s - 1) * Complex.exp (-t) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hs : 0 < s.re := hdom.resolve_right (lt_irrefl 0)
    rw [upperIncompleteGamma_zero_right hs, Complex.integral_cpow_mul_exp_neg_Ioi_zero hs]
  · rw [upperIncompleteGamma_def, ite_eq_left hx_pos]

end PaperLib.IncompleteGamma

namespace Complex

/-- For `0 < s.re` and `0 ≤ x`, `lowerIncompleteGamma s x = Complex.partialGamma s x`. -/
theorem lowerIncompleteGamma_eq_partialGamma {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    lowerIncompleteGamma s x = Complex.partialGamma s x := by
  rw [lowerIncompleteGamma_def, ite_eq_left hs, max_eq_left hx]

/-- Complement identity for `0 < s.re` and `0 ≤ x`:
`lowerIncompleteGamma s x + upperIncompleteGamma s x = Complex.Gamma s`. -/
theorem lowerIncompleteGamma_add_upperIncompleteGamma {s : ℂ} (hs : 0 < s.re) {x : ℝ}
    (hx : 0 ≤ x) :
    lowerIncompleteGamma s x + upperIncompleteGamma s x = Complex.Gamma s := by
  rw [lowerIncompleteGamma_eq_partialGamma hs hx, Complex.partialGamma,
    upperIncompleteGamma_eq_integral hx (Or.inl hs), intervalIntegral.integral_of_le hx,
    ← integral_cpow_mul_exp_neg_Ioi_zero hs]
  have hlow : ∫ t in Ioc 0 x, ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) =
      ∫ t in Ioc 0 x, (t : ℂ) ^ (s - 1) * Complex.exp (-t) :=
    setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ (integrand_eq s t).symm
  have hint := integrableOn_cpow_mul_exp_neg_Ioi_zero hs
  rw [hlow, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx)),
    Ioc_union_Ioi_eq_Ioi hx]

/-- Global complement identity for `0 < s.re` and all `x : ℝ`:
`lowerIncompleteGamma s x + upperIncompleteGamma s x = Complex.Gamma s`. -/
theorem lowerIncompleteGamma_add_upperIncompleteGamma_of_re_pos {s : ℂ} (hs : 0 < s.re)
    (x : ℝ) :
    lowerIncompleteGamma s x + upperIncompleteGamma s x = Complex.Gamma s := by
  rcases le_or_gt x 0 with hx | hx
  · rw [lowerIncompleteGamma_of_nonpos_right s hx, zero_add,
      upperIncompleteGamma_of_nonpos_right hs hx]
  · exact lowerIncompleteGamma_add_upperIncompleteGamma hs hx.le

/-- Complement form: for `0 < s.re` and all `x : ℝ`,
`upperIncompleteGamma s x = Complex.Gamma s - lowerIncompleteGamma s x`. -/
theorem upperIncompleteGamma_eq_gamma_sub {s : ℂ} (hs : 0 < s.re) (x : ℝ) :
    upperIncompleteGamma s x = Complex.Gamma s - lowerIncompleteGamma s x :=
  eq_sub_of_add_eq' (lowerIncompleteGamma_add_upperIncompleteGamma_of_re_pos hs x)

/-! ### Norm bounds, functional recurrences, and Erlang closed form -/

/-- For every `s : ℂ` (including `s.re ≤ 0`) and `0 < x`,
`‖upperIncompleteGamma s x‖ ≤ Real.upperIncompleteGamma s.re x`. -/
theorem norm_upperIncompleteGamma_le_of_pos {s : ℂ} {x : ℝ} (hx : 0 < x) :
    ‖upperIncompleteGamma s x‖ ≤ Real.upperIncompleteGamma s.re x := by
  rw [upperIncompleteGamma_eq_integral hx.le (Or.inr hx),
    Real.upperIncompleteGamma_eq_integral hx.le]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦
    norm_integrand_eq (hx.trans ht)

/-- For `0 < s.re` and all `x : ℝ`,
`‖upperIncompleteGamma s x‖ ≤ Real.upperIncompleteGamma s.re x`. -/
theorem norm_upperIncompleteGamma_le {s : ℂ} (hs : 0 < s.re) (x : ℝ) :
    ‖upperIncompleteGamma s x‖ ≤ Real.upperIncompleteGamma s.re x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [upperIncompleteGamma_of_nonpos_right hs hx, Real.upperIncompleteGamma_of_nonpos hs hx]
    exact Complex.norm_Gamma_le_Gamma_re hs
  · exact norm_upperIncompleteGamma_le_of_pos hx

/-- For `0 < s.re` and `0 ≤ x`, `‖upperIncompleteGamma s x‖ ≤ Real.Gamma s.re`. -/
theorem norm_upperIncompleteGamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖upperIncompleteGamma s x‖ ≤ Real.Gamma s.re := by
  rw [upperIncompleteGamma_eq_integral hx (Or.inl hs), Real.Gamma_eq_integral hs]
  calc
    ‖∫ t in Ioi x, (t : ℂ) ^ (s - 1) * Complex.exp (-t)‖
        ≤ ∫ t in Ioi x, ‖(t : ℂ) ^ (s - 1) * Complex.exp (-t)‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ t in Ioi x, Real.exp (-t) * t ^ (s.re - 1) :=
          setIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦ by
            rw [norm_integrand_eq (hx.trans_lt ht), mul_comm]
    _ ≤ ∫ t in Ioi 0, Real.exp (-t) * t ^ (s.re - 1) := by
          refine setIntegral_mono_set (Real.GammaIntegral_convergent hs) ?_
            (Ioi_subset_Ioi hx).eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)

/-- Global norm bound by `Real.Gamma s.re`: for `0 < s.re` and all `x : ℝ`,
`‖upperIncompleteGamma s x‖ ≤ Real.Gamma s.re`. -/
theorem norm_upperIncompleteGamma_le_Gamma_re_of_re_pos {s : ℂ} (hs : 0 < s.re) (x : ℝ) :
    ‖upperIncompleteGamma s x‖ ≤ Real.Gamma s.re :=
  (norm_upperIncompleteGamma_le hs x).trans (Real.upperIncompleteGamma_le_gamma hs x)

/-- For `0 < s.re` and all `x : ℝ`,
`‖lowerIncompleteGamma s x‖ ≤ TauCeti.lowerIncompleteGamma s.re x`. -/
theorem norm_lowerIncompleteGamma_le {s : ℂ} (hs : 0 < s.re) (x : ℝ) :
    ‖lowerIncompleteGamma s x‖ ≤ TauCeti.lowerIncompleteGamma s.re x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [lowerIncompleteGamma_of_nonpos_right s hx,
      TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right s.re hx, norm_zero]
  · rw [lowerIncompleteGamma_eq_partialGamma hs hx.le, Complex.partialGamma,
      TauCeti.lowerIncompleteGamma_eq_integral hx.le]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.le).trans_eq ?_
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [uIoc_of_le hx.le] at ht
    exact norm_partialIntegrand_eq ht.1

/-- For `0 < s.re` and all `x : ℝ`, `‖lowerIncompleteGamma s x‖ ≤ Real.Gamma s.re`. -/
theorem norm_lowerIncompleteGamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) (x : ℝ) :
    ‖lowerIncompleteGamma s x‖ ≤ Real.Gamma s.re :=
  (norm_lowerIncompleteGamma_le hs x).trans (TauCeti.lowerIncompleteGamma_le_Gamma hs x)

/-- Recurrence for `lowerIncompleteGamma`: for `0 < s.re` and `0 ≤ x`,
`γ(s + 1, x) = s * γ(s, x) - (x : ℂ) ^ s * Complex.exp (-x)`. -/
theorem lowerIncompleteGamma_add_one {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    lowerIncompleteGamma (s + 1) x =
      s * lowerIncompleteGamma s x - (x : ℂ) ^ s * Complex.exp (-x) := by
  have hs1 : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  rw [lowerIncompleteGamma_eq_partialGamma hs1 hx, lowerIncompleteGamma_eq_partialGamma hs hx,
    Complex.partialGamma_add_one hs hx, mul_comm ((Real.exp (-x) : ℝ) : ℂ), Complex.ofReal_exp,
    Complex.ofReal_neg]

/-- Recurrence for `upperIncompleteGamma`: for `0 < s.re` and `0 ≤ x`,
`Γ(s + 1, x) = s * Γ(s, x) + (x : ℂ) ^ s * Complex.exp (-x)`. -/
theorem upperIncompleteGamma_add_one {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    upperIncompleteGamma (s + 1) x =
      s * upperIncompleteGamma s x + (x : ℂ) ^ s * Complex.exp (-x) := by
  have hs1 : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  rw [upperIncompleteGamma_eq_gamma_sub hs1 x, upperIncompleteGamma_eq_gamma_sub hs x,
    Complex.Gamma_add_one s hs0, lowerIncompleteGamma_add_one hs hx]
  ring

/-- Recurrence for `upperIncompleteGamma` valid for every `s : ℂ` (including `s.re ≤ 0`)
and `0 < x`: `Γ(s + 1, x) = s * Γ(s, x) + (x : ℂ) ^ s * Complex.exp (-x)`. -/
theorem upperIncompleteGamma_add_one_of_pos_right (s : ℂ) {x : ℝ} (hx : 0 < x) :
    upperIncompleteGamma (s + 1) x =
      s * upperIncompleteGamma s x + (x : ℂ) ^ s * Complex.exp (-x) := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s * Complex.exp (-t)) (Ioi x) := by
    simpa [add_sub_cancel_right] using integrableOn_cpow_mul_exp_neg_Ioi (s := s + 1) hx
  have hint0 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (Ioi x) :=
    integrableOn_cpow_mul_exp_neg_Ioi hx
  have hderiv : ∀ t ∈ Ici x, HasDerivAt (fun u : ℝ ↦ -((u : ℂ) ^ s * Complex.exp (-u)))
      ((t : ℂ) ^ s * Complex.exp (-t) - s * ((t : ℂ) ^ (s - 1) * Complex.exp (-t))) t :=
    fun t (ht : x ≤ t) ↦ by
      have h1' : HasDerivAt (fun y : ℂ ↦ y ^ s) (s * (t : ℂ) ^ (s - 1) * 1) (t : ℂ) :=
        (hasDerivAt_id (t : ℂ)).cpow_const (ofReal_mem_slitPlane.2 (hx.trans_le ht))
      have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t := by
        convert h1'.comp_ofReal using 1
        rw [mul_one]
      have h2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-u)) (-Complex.exp (-t)) t := by
        convert (hasDerivAt_neg (t : ℂ)).cexp.comp_ofReal using 1
        ring
      convert (h1.mul h2).neg using 1
      ring
  have htend : Tendsto (fun u : ℝ ↦ -((u : ℂ) ^ s * Complex.exp (-u))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun u : ℝ ↦ ‖-((u : ℂ) ^ s * Complex.exp (-u))‖) =ᶠ[atTop]
        fun u : ℝ ↦ u ^ s.re * Real.exp (-1 * u) := by
      filter_upwards [Ioi_mem_atTop 0] with u (hu : 0 < u)
      rw [norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp, neg_re,
        ofReal_re, neg_mul, one_mul]
    exact (tendsto_congr' heq).mpr (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s.re 1 zero_lt_one)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub (hint0.const_mul s)) htend
  rw [integral_sub hint1 (hint0.const_mul s), integral_const_mul, zero_sub, neg_neg] at hftc
  rw [upperIncompleteGamma_eq_integral hx.le (Or.inr hx),
    upperIncompleteGamma_eq_integral hx.le (Or.inr hx)]
  have hshift : ∫ t in Ioi x, (t : ℂ) ^ (s + 1 - 1) * Complex.exp (-t) =
      ∫ t in Ioi x, (t : ℂ) ^ s * Complex.exp (-t) := by
    simp only [add_sub_cancel_right]
  rw [hshift]
  linear_combination hftc

/-- Exponential case for `lowerIncompleteGamma`: for `0 ≤ x`,
`lowerIncompleteGamma 1 x = 1 - Complex.exp (-x)`. -/
@[simp, grind =]
theorem lowerIncompleteGamma_one_left {x : ℝ} (hx : 0 ≤ x) :
    lowerIncompleteGamma 1 x = 1 - Complex.exp (-x) := by
  have h := congrArg ((↑) : ℝ → ℂ) (TauCeti.lowerIncompleteGamma_one hx)
  rw [ofReal_lowerIncompleteGamma, ofReal_one, ofReal_sub, ofReal_one, ofReal_exp, ofReal_neg] at h
  exact h

end Complex

namespace PaperLib.IncompleteGamma

/-- Exponential case for `upperIncompleteGamma`: for `0 ≤ x`,
`upperIncompleteGamma 1 x = Complex.exp (-x)`. -/
@[simp, grind =]
theorem upperIncompleteGamma_one_left {x : ℝ} (hx : 0 ≤ x) :
    upperIncompleteGamma 1 x = Complex.exp (-x) := by
  have h := congrArg ((↑) : ℝ → ℂ) (Real.upperIncompleteGamma_one_left hx)
  rw [Complex.ofReal_upperIncompleteGamma, Complex.ofReal_one, Complex.ofReal_exp,
    Complex.ofReal_neg] at h
  exact h

end PaperLib.IncompleteGamma

namespace Complex

/-- Unnormalized Erlang tail series: for every `n : ℕ` and `0 ≤ x`,
`Γ(n + 1, x) = n! * Complex.exp (-x) * ∑ k ∈ Finset.range (n + 1), (x : ℂ) ^ k / k!`. -/
theorem upperIncompleteGamma_nat_add_one (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    upperIncompleteGamma (n + 1 : ℂ) x =
      (n ! : ℂ) * Complex.exp (-x) * ∑ k ∈ Finset.range (n + 1), (x : ℂ) ^ k / k ! := by
  have h := congrArg ((↑) : ℝ → ℂ) (Real.upperIncompleteGamma_nat_add_one n hx)
  rw [ofReal_upperIncompleteGamma, ofReal_natCast, Nat.cast_succ] at h
  push_cast at h
  exact h

/-- Erlang polynomial closed form for `lowerIncompleteGamma`: for every `n : ℕ` and `0 ≤ x`,
`γ(n + 1, x) = n! * (1 - Complex.exp (-x) * ∑ k ∈ Finset.range (n + 1), (x : ℂ) ^ k / k!)`. -/
theorem lowerIncompleteGamma_nat_add_one (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    lowerIncompleteGamma (n + 1 : ℂ) x =
      (n ! : ℂ) * (1 - Complex.exp (-x) * ∑ k ∈ Finset.range (n + 1), (x : ℂ) ^ k / k !) := by
  have hn : 0 < ((n + 1 : ℂ)).re := by
    rw [add_re, natCast_re, one_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcomp := lowerIncompleteGamma_add_upperIncompleteGamma hn hx
  rw [Complex.Gamma_nat_eq_factorial, upperIncompleteGamma_nat_add_one n hx] at hcomp
  linear_combination hcomp

/-! ### Complex incomplete Pochhammer symbols -/

/-- The upper incomplete Pochhammer symbol `[c; x]_ν = Γ(c + ν, x) / Γ(c)`. -/
def upperIncompletePochhammer (c : ℂ) (x : ℝ) (ν : ℂ) : ℂ :=
  upperIncompleteGamma (c + ν) x / Complex.Gamma c

/-- Unfolding lemma for `Complex.upperIncompletePochhammer`. -/
theorem upperIncompletePochhammer_def (c : ℂ) (x : ℝ) (ν : ℂ) :
    upperIncompletePochhammer c x ν = upperIncompleteGamma (c + ν) x / Complex.Gamma c := by
  rfl

/-- The lower incomplete Pochhammer symbol `(c; x)_ν = γ(c + ν, x) / Γ(c)`. -/
def lowerIncompletePochhammer (c : ℂ) (x : ℝ) (ν : ℂ) : ℂ :=
  lowerIncompleteGamma (c + ν) x / Complex.Gamma c

/-- Unfolding lemma for `Complex.lowerIncompletePochhammer`. -/
theorem lowerIncompletePochhammer_def (c : ℂ) (x : ℝ) (ν : ℂ) :
    lowerIncompletePochhammer c x ν = lowerIncompleteGamma (c + ν) x / Complex.Gamma c := by
  rfl

/-- Outside `c.re + ν.re ≤ 0`, `lowerIncompletePochhammer c x ν = 0`. -/
@[simp, grind =]
theorem lowerIncompletePochhammer_of_nonpos_left {c ν : ℂ} (h : c.re + ν.re ≤ 0) (x : ℝ) :
    lowerIncompletePochhammer c x ν = 0 := by
  rw [lowerIncompletePochhammer_def,
    lowerIncompleteGamma_of_nonpos_left (by simpa [add_re] using h), zero_div]

/-- Below the support `x ≤ 0`, `lowerIncompletePochhammer c x ν = 0`. -/
@[simp, grind =]
theorem lowerIncompletePochhammer_zero_right (c : ℂ) {x : ℝ} (hx : x ≤ 0) (ν : ℂ) :
    lowerIncompletePochhammer c x ν = 0 := by
  rw [lowerIncompletePochhammer_def, lowerIncompleteGamma_of_nonpos_right _ hx, zero_div]

/-- For `0 < c.re + ν.re` and `x ≤ 0`,
`upperIncompletePochhammer c x ν = Complex.Gamma (c + ν) / Complex.Gamma c`. -/
@[simp, grind =]
theorem upperIncompletePochhammer_of_nonpos_right {c ν : ℂ} (h : 0 < c.re + ν.re) {x : ℝ}
    (hx : x ≤ 0) :
    upperIncompletePochhammer c x ν = Complex.Gamma (c + ν) / Complex.Gamma c := by
  rw [upperIncompletePochhammer_def,
    upperIncompleteGamma_of_nonpos_right (by simpa [add_re] using h) hx]

/-- For `0 < (c + ν).re`,
`upperIncompletePochhammer c 0 ν = Complex.Gamma (c + ν) / Complex.Gamma c`. -/
@[grind =]
theorem upperIncompletePochhammer_zero_right {c ν : ℂ} (h : 0 < (c + ν).re) :
    upperIncompletePochhammer c 0 ν = Complex.Gamma (c + ν) / Complex.Gamma c :=
  upperIncompletePochhammer_of_nonpos_right (by simpa [add_re] using h) le_rfl

/-- When `c.re + ν.re ≤ 0` and `x ≤ 0`, `upperIncompletePochhammer c x ν = 0`. -/
@[simp, grind =]
theorem upperIncompletePochhammer_of_nonpos_left_nonpos_right {c ν : ℂ} (h : c.re + ν.re ≤ 0)
    {x : ℝ} (hx : x ≤ 0) :
    upperIncompletePochhammer c x ν = 0 := by
  rw [upperIncompletePochhammer_def,
    upperIncompleteGamma_of_nonpos_left_nonpos_right (by simpa [add_re] using h) hx, zero_div]

private lemma re_add_nat_pos {c : ℂ} (hc : 0 < c.re) (n : ℕ) : 0 < (c + n).re := by
  rw [add_re, natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma complex_ne_neg_nat_of_re_pos {c : ℂ} (hc : 0 < c.re) (k : ℕ) : c ≠ -(k : ℂ) := by
  intro h
  have hre := congrArg re h
  rw [neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma real_ne_neg_nat_of_pos {r : ℝ} (hr : 0 < r) (k : ℕ) : r ≠ -(k : ℝ) := by
  intro h
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- At `x = 0` and integer index `n : ℕ`, for `0 < c.re`, the upper incomplete Pochhammer symbol
recovers the classical rising factorial `(ascPochhammer ℂ n).eval c`. -/
@[simp, grind =]
theorem upperIncompletePochhammer_zero_nat {c : ℂ} (hc : 0 < c.re) (n : ℕ) :
    upperIncompletePochhammer c 0 n = (ascPochhammer ℂ n).eval c := by
  rw [upperIncompletePochhammer_zero_right (re_add_nat_pos hc n),
    Complex.Gamma_add_nat_div_Gamma_eq c (complex_ne_neg_nat_of_re_pos hc)]

/-- Decomposition of the incomplete Pochhammer symbols for `0 < (c + ν).re` and `0 ≤ x`:
`(c; x)_ν + [c; x]_ν = Γ(c + ν) / Γ(c)`. -/
theorem lowerIncompletePochhammer_add_upperIncompletePochhammer {c : ℂ} {x : ℝ} {ν : ℂ}
    (h : 0 < (c + ν).re) (hx : 0 ≤ x) :
    lowerIncompletePochhammer c x ν + upperIncompletePochhammer c x ν =
      Complex.Gamma (c + ν) / Complex.Gamma c := by
  rw [lowerIncompletePochhammer_def, upperIncompletePochhammer_def, ← add_div,
    lowerIncompleteGamma_add_upperIncompleteGamma h hx]

/-- Global decomposition of the incomplete Pochhammer symbols for `0 < (c + ν).re` and all
`x : ℝ`: `(c; x)_ν + [c; x]_ν = Γ(c + ν) / Γ(c)`. -/
theorem lowerIncompletePochhammer_add_upperIncompletePochhammer_of_re_pos {c : ℂ} (x : ℝ)
    {ν : ℂ} (h : 0 < (c + ν).re) :
    lowerIncompletePochhammer c x ν + upperIncompletePochhammer c x ν =
      Complex.Gamma (c + ν) / Complex.Gamma c := by
  rw [lowerIncompletePochhammer_def, upperIncompletePochhammer_def, ← add_div,
    lowerIncompleteGamma_add_upperIncompleteGamma_of_re_pos h x]

/-- Integer-order decomposition of the incomplete Pochhammer symbols: for `0 < c.re`, `0 ≤ x`,
and `n : ℕ`, `(c; x)_n + [c; x]_n = (ascPochhammer ℂ n).eval c`. -/
theorem lowerIncompletePochhammer_add_upperIncompletePochhammer_nat {c : ℂ} (hc : 0 < c.re)
    {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    lowerIncompletePochhammer c x n + upperIncompletePochhammer c x n =
      (ascPochhammer ℂ n).eval c := by
  rw [lowerIncompletePochhammer_add_upperIncompletePochhammer (re_add_nat_pos hc n) hx,
    Complex.Gamma_add_nat_div_Gamma_eq c (complex_ne_neg_nat_of_re_pos hc)]

/-- Modulus bound for the integer-order upper incomplete Pochhammer symbol: for `0 < c.re`,
`0 ≤ x`, and `n : ℕ`, `‖[c; x]_n‖ ≤ Real.Gamma (c.re + n) / ‖Complex.Gamma c‖`. -/
theorem norm_upperIncompletePochhammer_nat_le {c : ℂ} (hc : 0 < c.re) {x : ℝ} (hx : 0 ≤ x)
    (n : ℕ) :
    ‖upperIncompletePochhammer c x n‖ ≤ Real.Gamma (c.re + n) / ‖Complex.Gamma c‖ := by
  rw [upperIncompletePochhammer_def, norm_div]
  gcongr
  simpa only [add_re, natCast_re] using
    norm_upperIncompleteGamma_le_Gamma_re (re_add_nat_pos hc n) hx

/-- Modulus bound for `[c; x]_n` expressed in terms of the real rising factorial
`(ascPochhammer ℝ n).eval c.re`: for `0 < c.re`, `0 ≤ x`, and `n : ℕ`,
`‖[c; x]_n‖ ≤ (ascPochhammer ℝ n).eval c.re * Real.Gamma c.re / ‖Complex.Gamma c‖`. -/
theorem norm_upperIncompletePochhammer_nat_le_ascPochhammer {c : ℂ} (hc : 0 < c.re) {x : ℝ}
    (hx : 0 ≤ x) (n : ℕ) :
    ‖upperIncompletePochhammer c x n‖ ≤
      (ascPochhammer ℝ n).eval c.re * Real.Gamma c.re / ‖Complex.Gamma c‖ := by
  have hratio : Real.Gamma (c.re + n) = (ascPochhammer ℝ n).eval c.re * Real.Gamma c.re := by
    have h := Real.Gamma_add_nat_div_Gamma_eq c.re (real_ne_neg_nat_of_pos hc) (n := n)
    rwa [div_eq_iff (Real.Gamma_pos_of_pos hc).ne'] at h
  rw [← hratio]
  exact norm_upperIncompletePochhammer_nat_le hc hx n

/-- Modulus bound for the integer-order lower incomplete Pochhammer symbol: for `0 < c.re`,
`x : ℝ`, and `n : ℕ`, `‖(c; x)_n‖ ≤ Real.Gamma (c.re + n) / ‖Complex.Gamma c‖`. -/
theorem norm_lowerIncompletePochhammer_nat_le {c : ℂ} (hc : 0 < c.re) (x : ℝ) (n : ℕ) :
    ‖lowerIncompletePochhammer c x n‖ ≤ Real.Gamma (c.re + n) / ‖Complex.Gamma c‖ := by
  rw [lowerIncompletePochhammer_def, norm_div]
  gcongr
  simpa only [add_re, natCast_re] using
    norm_lowerIncompleteGamma_le_Gamma_re (re_add_nat_pos hc n) x

/-- Erlang closed form for `[1; x]_n`: for `n : ℕ` and `0 ≤ x`,
`[1; x]_n = n! * Complex.exp (-x) * ∑ k ∈ Finset.range (n + 1), (x : ℂ) ^ k / k!`. -/
theorem upperIncompletePochhammer_one_nat (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    upperIncompletePochhammer 1 x n =
      (n ! : ℂ) * Complex.exp (-x) * ∑ k ∈ Finset.range (n + 1), (x : ℂ) ^ k / k ! := by
  rw [upperIncompletePochhammer_def, Complex.Gamma_one, div_one, add_comm]
  exact upperIncompleteGamma_nat_add_one n hx

/-- Erlang closed form for `(1; x)_n`: for `n : ℕ` and `0 ≤ x`,
`(1; x)_n = n! * (1 - Complex.exp (-x) * ∑ k ∈ Finset.range (n + 1), (x : ℂ) ^ k / k!)`. -/
theorem lowerIncompletePochhammer_one_nat (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    lowerIncompletePochhammer 1 x n =
      (n ! : ℂ) * (1 - Complex.exp (-x) * ∑ k ∈ Finset.range (n + 1), (x : ℂ) ^ k / k !) := by
  rw [lowerIncompletePochhammer_def, Complex.Gamma_one, div_one, add_comm]
  exact lowerIncompleteGamma_nat_add_one n hx

/-! ### Concrete evaluation and non-vacuity witnesses -/

/-- Concrete evaluation `upperIncompleteGamma 1 0 = 1`. -/
theorem upperIncompleteGamma_one_zero : upperIncompleteGamma 1 0 = 1 := by
  rw [upperIncompleteGamma_zero_right (by norm_num), Complex.Gamma_one]

/-- Concrete evaluation `upperIncompleteGamma 1 1 = Complex.exp (-1)`. -/
theorem upperIncompleteGamma_one_one : upperIncompleteGamma 1 1 = Complex.exp (-1) := by
  simp [upperIncompleteGamma_one_left zero_le_one]

/-- Concrete evaluation `lowerIncompleteGamma 1 1 = 1 - Complex.exp (-1)`. -/
theorem lowerIncompleteGamma_one_one : lowerIncompleteGamma 1 1 = 1 - Complex.exp (-1) := by
  simp [lowerIncompleteGamma_one_left zero_le_one]

/-- Concrete complement witness `lowerIncompleteGamma 1 1 + upperIncompleteGamma 1 1 = 1`. -/
theorem lowerIncompleteGamma_add_upperIncompleteGamma_one_one :
    lowerIncompleteGamma 1 1 + upperIncompleteGamma 1 1 = Complex.Gamma 1 :=
  lowerIncompleteGamma_add_upperIncompleteGamma (by norm_num) zero_le_one

/-- Boundary-shape positivity witness: `0 < ‖upperIncompleteGamma 0 1‖` (`E₁(1)`). -/
theorem upperIncompleteGamma_zero_one_pos_norm : 0 < ‖upperIncompleteGamma 0 1‖ := by
  rw [← ofReal_zero, ← ofReal_upperIncompleteGamma, norm_real, Real.norm_of_nonneg
    (Real.upperIncompleteGamma_nonneg 0 1)]
  exact Real.upperIncompleteGamma_zero_one_pos

/-- Concrete evaluation `upperIncompletePochhammer 1 1 2 = 5 * Complex.exp (-1)`. -/
theorem upperIncompletePochhammer_one_one_two :
    upperIncompletePochhammer 1 1 2 = 5 * Complex.exp (-1) := by
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, upperIncompletePochhammer_one_nat 2 zero_le_one]
  norm_num [Finset.sum_range_succ, Nat.factorial]
  ring

/-- Concrete evaluation `lowerIncompletePochhammer 1 1 2 = 2 - 5 * Complex.exp (-1)`. -/
theorem lowerIncompletePochhammer_one_one_two :
    lowerIncompletePochhammer 1 1 2 = 2 - 5 * Complex.exp (-1) := by
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, lowerIncompletePochhammer_one_nat 2 zero_le_one]
  norm_num [Finset.sum_range_succ, Nat.factorial]
  ring

/-- Concrete decomposition witness at `(c, x, ν) = (1, 1, 2)`:
`lowerIncompletePochhammer 1 1 2 + upperIncompletePochhammer 1 1 2 = 2`. -/
theorem lowerIncompletePochhammer_add_upperIncompletePochhammer_witness :
    lowerIncompletePochhammer 1 1 2 + upperIncompletePochhammer 1 1 2 = 2 := by
  have h := lowerIncompletePochhammer_add_upperIncompletePochhammer_nat
    (c := 1) (by norm_num) zero_le_one 2
  norm_num [ascPochhammer_succ_eval] at h
  exact h

/-- Non-real complex parameter decomposition witness at `(c, x, ν) = (1 + I, 1, 1)`:
`(1 + I; 1)_1 + [1 + I; 1]_1 = 1 + I`. -/
theorem lowerIncompletePochhammer_add_upperIncompletePochhammer_complex_witness :
    lowerIncompletePochhammer (1 + Complex.I) 1 1 +
      upperIncompletePochhammer (1 + Complex.I) 1 1 = 1 + Complex.I := by
  have h := lowerIncompletePochhammer_add_upperIncompletePochhammer_nat
    (c := 1 + Complex.I) (by simp) zero_le_one 1
  simpa using h

end Complex

end
