module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fractional-Part Integral Representation and Analytic Continuation of the Riemann Zeta Function

This module establishes the classical Euler--Maclaurin / fractional-part integral representation
of the Riemann zeta function on the open right half-plane $\mathrm{Re}(s) > 0$ away from
$s = 1$:
$$\zeta(s) = 1 + \frac{1}{s - 1} - s \int_1^\infty \{t\}\, t^{-s-1}\, dt \qquad
(\mathrm{Re}(s) > 0,\ s \ne 1),$$
together with its evaluation at the midpoint of the critical strip:
$$\zeta\!\left(\tfrac{1}{2}\right) = -1 - \frac{1}{2} \int_1^\infty \{t\}\, t^{-3/2}\, dt
\in \mathbb{R}.$$

## Main declarations

- `RiemannZeta.integrableOn_fract_cpow_Ioi`: integrability on $(1, \infty)$ of
  $t \mapsto \{t\} t^{-s-1}$ for $\mathrm{Re}(s) > 0$.
- `RiemannZeta.integrableOn_fract_rpow_Ioi`: real-variable integrability on $(1, \infty)$ of
  $t \mapsto \{t\} t^{-\sigma-1}$ for $\sigma > 0$.
- `RiemannZeta.differentiableOn_integral_fract_cpow_Ioi`: holomorphicity of
  $s \mapsto \int_1^\infty \{t\} t^{-s-1}\, dt$ on $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$.
- `RiemannZeta.riemannZeta_eq_one_add_inv_sub_mul_integral_fract`: the analytic continuation
  identity on $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0,\ s \ne 1\}$.
- `RiemannZeta.riemannZeta_one_half_eq`, `RiemannZeta.riemannZeta_one_half_eq_real`,
  `RiemannZeta.riemannZeta_one_half_re_eq`, `RiemannZeta.riemannZeta_one_half_im_eq`:
  evaluation and reality of $\zeta(1/2)$ via the fractional-part integral.
-/

public section

open Complex Filter MeasureTheory
open scoped Topology

namespace RiemannZeta

private lemma aestronglyMeasurable_fract_cpow_Ioi (s : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
  have h1 : AEStronglyMeasurable (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (Complex.continuous_ofReal.measurable.comp measurable_id.fract).aestronglyMeasurable
  have h2 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
    refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_
    exact Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ioi.mp ht])
  exact h1.mul (h2.aestronglyMeasurable measurableSet_Ioi)

/-- For $\mathrm{Re}(s) > 0$, the integrand $t \mapsto \{t\} t^{-s-1}$ is Lebesgue integrable on
$(1, \infty)$. -/
theorem integrableOn_fract_cpow_Ioi {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-s.re - 1)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hdom.mono' (aestronglyMeasurable_fract_cpow_Ioi s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
  have hfract_le : ‖((Int.fract t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  have hpow : ‖(t : ℂ) ^ (-s - 1)‖ = t ^ (-s.re - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp
  rw [norm_mul, hpow]
  calc
    ‖((Int.fract t : ℝ) : ℂ)‖ * t ^ (-s.re - 1) ≤ 1 * t ^ (-s.re - 1) := by
      gcongr
    _ = t ^ (-s.re - 1) := one_mul _

/-- For real $\sigma > 0$, the real integrand $t \mapsto \{t\} t^{-\sigma-1}$ is Lebesgue
integrable on $(1, \infty)$. -/
theorem integrableOn_fract_rpow_Ioi {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ Int.fract t * t ^ (-σ - 1)) (Set.Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-σ - 1)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have h1 : AEStronglyMeasurable (fun t : ℝ ↦ Int.fract t)
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    measurable_id.fract.aestronglyMeasurable
  have h2 : ContinuousOn (fun t : ℝ ↦ t ^ (-σ - 1)) (Set.Ioi (1 : ℝ)) :=
    continuous_id.continuousOn.rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [Set.mem_Ioi.mp ht])
  refine hdom.mono' (h1.mul (h2.aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Int.fract_nonneg t),
    abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
  calc
    Int.fract t * t ^ (-σ - 1) ≤ 1 * t ^ (-σ - 1) := by
      gcongr
      exact (Int.fract_lt_one t).le
    _ = t ^ (-σ - 1) := one_mul _

private lemma intervalIntegral_fract_cpow_unit {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (n : ℕ) :
    -s * ∫ t in (n + 1 : ℝ)..(n + 2 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) =
      (n + 2 : ℂ) ^ (-s) + ((n + 2 : ℂ) ^ (1 - s) - (n + 1 : ℂ) ^ (1 - s)) / (s - 1) := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hfract_eq : Set.EqOn
      (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
      (fun t : ℝ ↦ ((t : ℂ) - (n + 1 : ℂ)) * (t : ℂ) ^ (-s - 1))
      (Set.Ioo (n + 1 : ℝ) (n + 2 : ℝ)) := by
    intro t ht
    have hfl : ⌊t⌋ = (n + 1 : ℤ) := by
      refine Int.floor_eq_on_Ico (n + 1 : ℤ) t ⟨?_, ?_⟩
      · exact_mod_cast ht.1.le
      · exact_mod_cast ht.2
    have hfr : Int.fract t = t - (n + 1 : ℝ) := by
      rw [← Int.self_sub_floor, hfl]
      push_cast
      ring
    dsimp only
    rw [hfr]
    push_cast
    ring
  have hint_eq :
      (∫ t in (n + 1 : ℝ)..(n + 2 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
        ∫ t in (n + 1 : ℝ)..(n + 2 : ℝ), ((t : ℂ) - (n + 1 : ℂ)) * (t : ℂ) ^ (-s - 1) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hfract_eq
  rw [hint_eq]
  have hpos_uIcc : ∀ t ∈ Set.uIcc (n + 1 : ℝ) (n + 2 : ℝ), 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    linarith [ht.1]
  have hcongr_uIcc : Set.EqOn
      (fun t : ℝ ↦ ((t : ℂ) - (n + 1 : ℂ)) * (t : ℂ) ^ (-s - 1))
      (fun t : ℝ ↦ (t : ℂ) ^ (-s) - (n + 1 : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos_uIcc t ht).ne'
    have hmul : (t : ℂ) * (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (-s) := by
      calc
        (t : ℂ) * (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-s - 1) := by
          rw [Complex.cpow_one]
        _ = (t : ℂ) ^ (1 + (-s - 1)) := (Complex.cpow_add _ _ ht0).symm
        _ = (t : ℂ) ^ (-s) := by ring_nf
    calc
      ((t : ℂ) - (n + 1 : ℂ)) * (t : ℂ) ^ (-s - 1) =
          (t : ℂ) * (t : ℂ) ^ (-s - 1) - (n + 1 : ℂ) * (t : ℂ) ^ (-s - 1) := by ring
      _ = (t : ℂ) ^ (-s) - (n + 1 : ℂ) * (t : ℂ) ^ (-s - 1) := by rw [hmul]
  rw [intervalIntegral.integral_congr hcongr_uIcc]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s)) volume (n + 1 : ℝ) (n + 2 : ℝ) :=
    (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦
      Complex.ofReal_mem_slitPlane.mpr (hpos_uIcc t ht)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1))
      volume (n + 1 : ℝ) (n + 2 : ℝ) :=
    (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦
      Complex.ofReal_mem_slitPlane.mpr (hpos_uIcc t ht)).intervalIntegrable
  rw [intervalIntegral.integral_sub hint1 (hint2.const_mul _),
    intervalIntegral.integral_const_mul]
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc (n + 1 : ℝ) (n + 2 : ℝ) :=
    fun h0 ↦ lt_irrefl 0 (hpos_uIcc 0 h0)
  have hcpow1 :
      (∫ t in (n + 1 : ℝ)..(n + 2 : ℝ), (t : ℂ) ^ (-s)) =
        ((n + 2 : ℂ) ^ (1 - s) - (n + 1 : ℂ) ^ (1 - s)) / (1 - s) := by
    rw [integral_cpow (Or.inr ⟨fun h ↦ hs1 (by linear_combination -h), h0_not_mem⟩)]
    push_cast
    ring_nf
  have hcpow2 :
      (∫ t in (n + 1 : ℝ)..(n + 2 : ℝ), (t : ℂ) ^ (-s - 1)) =
        ((n + 2 : ℂ) ^ (-s) - (n + 1 : ℂ) ^ (-s)) / (-s) := by
    rw [integral_cpow (Or.inr ⟨fun h ↦ hs0 (by linear_combination -h), h0_not_mem⟩)]
    push_cast
    ring_nf
  rw [hcpow1, hcpow2]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hb_ne : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have ha_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hb_mul : (n + 2 : ℂ) ^ (1 - s) = (n + 2 : ℂ) * (n + 2 : ℂ) ^ (-s) := by
    calc
      (n + 2 : ℂ) ^ (1 - s) = (n + 2 : ℂ) ^ ((1 : ℂ) + -s) := by ring_nf
      _ = (n + 2 : ℂ) ^ (1 : ℂ) * (n + 2 : ℂ) ^ (-s) := Complex.cpow_add _ _ hb_ne
      _ = (n + 2 : ℂ) * (n + 2 : ℂ) ^ (-s) := by rw [Complex.cpow_one]
  have ha_mul : (n + 1 : ℂ) ^ (1 - s) = (n + 1 : ℂ) * (n + 1 : ℂ) ^ (-s) := by
    calc
      (n + 1 : ℂ) ^ (1 - s) = (n + 1 : ℂ) ^ ((1 : ℂ) + -s) := by ring_nf
      _ = (n + 1 : ℂ) ^ (1 : ℂ) * (n + 1 : ℂ) ^ (-s) := Complex.cpow_add _ _ ha_ne
      _ = (n + 1 : ℂ) * (n + 1 : ℂ) ^ (-s) := by rw [Complex.cpow_one]
  field_simp [hs0, hs1', h1s]
  rw [hb_mul, ha_mul]
  ring

private lemma sum_nat_add_two_cpow {s : ℂ} (N : ℕ) :
    (∑ k ∈ Finset.range N, (k + 2 : ℂ) ^ (-s)) =
      (∑ k ∈ Finset.range N, (k + 1 : ℂ) ^ (-s)) - 1 + (N + 1 : ℂ) ^ (-s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring_nf

private lemma intervalIntegral_fract_cpow_range {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (N : ℕ) :
    -s * ∫ t in (1 : ℝ)..(N + 1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) =
      (∑ k ∈ Finset.range N, (k + 1 : ℂ) ^ (-s)) - 1 - 1 / (s - 1) +
        (N + 1 : ℂ) ^ (-s) + (N + 1 : ℂ) ^ (1 - s) / (s - 1) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hint_adj :
      (∑ k ∈ Finset.range N,
          ∫ t in (k + 1 : ℝ)..(k + 2 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
        ∫ t in (1 : ℝ)..(N + 1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k + 1 : ℝ)) (n := N)
      (f := fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (μ := volume)
      fun k _ ↦ by
        have hle : (k + 1 : ℝ) ≤ ((k + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr ?_
        refine (integrableOn_fract_cpow_Ioi hs).mono_set fun t ht ↦ ?_
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
        exact lt_of_le_of_lt hk1 ht.1
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hadj
  rw [← hint_adj, Finset.mul_sum]
  have hsum_terms :
      (∑ k ∈ Finset.range N,
          -s * ∫ t in (k + 1 : ℝ)..(k + 2 : ℝ),
            ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
        ∑ k ∈ Finset.range N,
          ((k + 2 : ℂ) ^ (-s) +
            ((k + 2 : ℂ) ^ (1 - s) - (k + 1 : ℂ) ^ (1 - s)) / (s - 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral_fract_cpow_unit hs0 hs1 k
  rw [hsum_terms, Finset.sum_add_distrib]
  have hsum2 :
      (∑ k ∈ Finset.range N, ((k + 2 : ℂ) ^ (1 - s) - (k + 1 : ℂ) ^ (1 - s)) / (s - 1)) =
        (N + 1 : ℂ) ^ (1 - s) / (s - 1) - 1 / (s - 1) := by
    rw [← Finset.sum_div]
    have htel :
        (∑ k ∈ Finset.range N, ((k + 2 : ℂ) ^ (1 - s) - (k + 1 : ℂ) ^ (1 - s))) =
          (N + 1 : ℂ) ^ (1 - s) - 1 := by
      have h := Finset.sum_range_sub (fun k : ℕ ↦ (k + 1 : ℂ) ^ (1 - s)) N
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h
    rw [htel, sub_div]
  rw [sum_nat_add_two_cpow, hsum2]
  ring

private lemma riemannZeta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      1 + 1 / (s - 1) -
        s * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hint_tendsto :
      Tendsto
        (fun N : ℕ ↦
          -s * ∫ t in (1 : ℝ)..(N + 1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
        atTop
        (𝓝 (-s * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))) := by
    refine Tendsto.const_mul (-s) ?_
    refine MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1
      (integrableOn_fract_cpow_Ioi hs0) ?_
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hsum_tendsto :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (k + 1 : ℂ) ^ (-s))
        atTop (𝓝 (riemannZeta s)) := by
    have hsum := (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective
      Nat.succ_injective
    have hsum' : Summable (fun k : ℕ ↦ (k + 1 : ℂ) ^ (-s)) := by
      refine hsum.congr fun k ↦ ?_
      simp [Function.comp_apply, Complex.cpow_neg, one_div]
    have hval : (∑' k : ℕ, (k + 1 : ℂ) ^ (-s)) = riemannZeta s := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
      refine tsum_congr fun k ↦ ?_
      rw [one_div, Complex.cpow_neg]
    rw [← hval]
    exact hsum'.hasSum.tendsto_sum_nat
  have htail1 : Tendsto (fun N : ℕ ↦ (N + 1 : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun N : ℕ ↦ ‖(N + 1 : ℂ) ^ (-s)‖) = fun N : ℕ ↦ (N + 1 : ℝ) ^ (-s.re) := by
      ext N
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpos (-s)
    rw [hnorm]
    exact (tendsto_rpow_neg_atTop hs0).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have htail2 : Tendsto (fun N : ℕ ↦ (N + 1 : ℂ) ^ (1 - s) / (s - 1)) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = 0 / (s - 1) by simp]
    refine Tendsto.div_const ?_ (s - 1)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm :
        (fun N : ℕ ↦ ‖(N + 1 : ℂ) ^ (1 - s)‖) = fun N : ℕ ↦ (N + 1 : ℝ) ^ (-(s.re - 1)) := by
      ext N
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h := Complex.norm_cpow_eq_rpow_re_of_pos hpos (1 - s)
      simpa [sub_re, one_re, neg_sub] using h
    rw [hnorm]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hrhs_tendsto :
      Tendsto
        (fun N : ℕ ↦
          (∑ k ∈ Finset.range N, (k + 1 : ℂ) ^ (-s)) - 1 - 1 / (s - 1) +
            (N + 1 : ℂ) ^ (-s) + (N + 1 : ℂ) ^ (1 - s) / (s - 1))
        atTop (𝓝 (riemannZeta s - 1 - 1 / (s - 1))) := by
    have h1 := ((hsum_tendsto.sub (tendsto_const_nhds (x := (1 : ℂ)))).sub
      (tendsto_const_nhds (x := 1 / (s - 1)))).add htail1
    have h2 := h1.add htail2
    simpa using h2
  have heq_fun :
      (fun N : ℕ ↦
        -s * ∫ t in (1 : ℝ)..(N + 1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
        (fun N : ℕ ↦
          (∑ k ∈ Finset.range N, (k + 1 : ℂ) ^ (-s)) - 1 - 1 / (s - 1) +
            (N + 1 : ℂ) ^ (-s) + (N + 1 : ℂ) ^ (1 - s) / (s - 1)) := by
    ext N
    exact intervalIntegral_fract_cpow_range hs0 hs1 N
  rw [heq_fun] at hint_tendsto
  have hlim := tendsto_nhds_unique hint_tendsto hrhs_tendsto
  linear_combination -hlim

/-- The fractional-part integral $s \mapsto \int_1^\infty \{t\} t^{-s-1}\, dt$ is complex
differentiable on the open right half-plane $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$. -/
theorem differentiableOn_integral_fract_cpow_Ioi :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀_re : 0 < s₀.re := hs₀
  let μ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  let F : ℂ → ℝ → ℂ := fun s t ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)
  let F' : ℂ → ℝ → ℂ := fun s t ↦ -((Int.fract t : ℝ) : ℂ) * Complex.log t * (t : ℂ) ^ (-s - 1)
  let bound : ℝ → ℝ := fun t ↦ (4 / s₀.re) * t ^ (-s₀.re / 4 - 1)
  have hball : Metric.ball s₀ (s₀.re / 2) ∈ 𝓝 s₀ :=
    Metric.ball_mem_nhds s₀ (by positivity)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) μ :=
    Filter.Eventually.of_forall fun s ↦ aestronglyMeasurable_fract_cpow_Ioi s
  have hF_int : Integrable (F s₀) μ := integrableOn_fract_cpow_Ioi hs₀_re
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
    have h1 : AEStronglyMeasurable (fun t : ℝ ↦ -((Int.fract t : ℝ) : ℂ)) μ :=
      (Complex.continuous_ofReal.measurable.comp measurable_id.fract).neg.aestronglyMeasurable
    have h2 : ContinuousOn (fun t : ℝ ↦ Complex.log (t : ℂ)) (Set.Ioi (1 : ℝ)) := by
      refine ContinuousOn.clog Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_
      exact Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ioi.mp ht])
    have h3 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s₀ - 1)) (Set.Ioi (1 : ℝ)) := by
      refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_
      exact Complex.ofReal_mem_slitPlane.mpr (by linarith [Set.mem_Ioi.mp ht])
    exact (h1.mul (h2.aestronglyMeasurable measurableSet_Ioi)).mul
      (h3.aestronglyMeasurable measurableSet_Ioi)
  have hbound_int : Integrable bound μ :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (4 / s₀.re)
  have h_bound : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ (s₀.re / 2), ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs_ball
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    have ht0 : 0 < t := by linarith
    have hs_re : s₀.re / 2 < s.re := by
      have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
      have hdist : ‖s - s₀‖ < s₀.re / 2 := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hs_ball
      linarith [(abs_lt.mp (hre.trans_lt hdist)).1]
    have hfract : ‖((Int.fract t : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t)]
      exact (Int.fract_lt_one t).le
    have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hlog : ‖Complex.log (t : ℂ)‖ = Real.log t := by
      rw [← Complex.ofReal_log ht0.le, Complex.norm_real, Real.norm_of_nonneg hlog_nonneg]
    have hlog_le : Real.log t ≤ (4 / s₀.re) * t ^ (s₀.re / 4) := by
      have h := Real.log_le_rpow_div ht0.le (by positivity : 0 < s₀.re / 4)
      calc
        Real.log t ≤ t ^ (s₀.re / 4) / (s₀.re / 4) := h
        _ = (4 / s₀.re) * t ^ (s₀.re / 4) := by ring
    have hpow : ‖(t : ℂ) ^ (-s - 1)‖ ≤ t ^ (-s₀.re / 2 - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [sub_re, neg_re, one_re]
      exact Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hrpow_mul : t ^ (s₀.re / 4) * t ^ (-s₀.re / 2 - 1) = t ^ (-s₀.re / 4 - 1) := by
      rw [← Real.rpow_add ht0]
      ring_nf
    calc
      ‖F' s t‖ =
          ‖((Int.fract t : ℝ) : ℂ)‖ * ‖Complex.log (t : ℂ)‖ * ‖(t : ℂ) ^ (-s - 1)‖ := by
        simp [F']
      _ ≤ 1 * Real.log t * t ^ (-s₀.re / 2 - 1) := by
        rw [hlog]
        gcongr
      _ = Real.log t * t ^ (-s₀.re / 2 - 1) := by rw [one_mul]
      _ ≤ ((4 / s₀.re) * t ^ (s₀.re / 4)) * t ^ (-s₀.re / 2 - 1) := by
        gcongr
      _ = (4 / s₀.re) * (t ^ (s₀.re / 4) * t ^ (-s₀.re / 2 - 1)) := by ring
      _ = bound t := by rw [hrpow_mul]
  have h_diff : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ (s₀.re / 2), HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [Set.mem_Ioi.mp ht])
    have hlin : HasDerivAt (fun z : ℂ ↦ -z - 1) (-1) s := ((hasDerivAt_id s).neg).sub_const 1
    have hpow := (hlin.const_cpow (Or.inl ht0)).const_mul ((Int.fract t : ℝ) : ℂ)
    convert hpow using 1
    simp only [F']
    ring
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hball hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma isPreconnected_re_pos_diff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  let U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have hseg : ∀ (a b : ℂ),
      (∀ t : ℝ, t ∈ Set.Icc 0 1 → (1 - t) • a + t • b ∈ U) → JoinedIn U a b := by
    intro a b hmem
    refine ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩,
      by simp, by simp⟩, fun t ↦ hmem t t.2⟩
  have hre_seg : ∀ (t : ℝ) (a b : ℂ), ((1 - t) • a + t • b).re = (1 - t) * a.re + t * b.re := by
    intro t a b
    simp [Complex.real_smul]
  have him_seg : ∀ (t : ℝ) (a b : ℂ), ((1 - t) • a + t • b).im = (1 - t) * a.im + t * b.im := by
    intro t a b
    simp [Complex.real_smul]
  have hconn_pt : ∀ z ∈ U, JoinedIn U z 2 := by
    intro z hz
    have hz_re : 0 < z.re := hz.1
    have hz_ne : z ≠ 1 := hz.2
    by_cases him : 0 ≤ z.im
    · refine JoinedIn.trans (y := 1 + Complex.I) ?_ ?_
      · refine hseg z (1 + Complex.I) fun t ht ↦ ⟨?_, ?_⟩
        · rw [Set.mem_ofPred_eq]
          rw [hre_seg]
          simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero]
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · norm_num
          · have : 0 < (1 - t) * z.re := mul_pos (sub_pos.mpr ht1) hz_re
            linarith [ht.1]
        · intro h1
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · apply hz_ne
            simpa using h1
          · have him0 := congrArg Complex.im h1
            rw [him_seg] at him0
            simp only [Complex.add_im, Complex.one_im, Complex.I_im, zero_add] at him0
            nlinarith [ht.2]
      · refine hseg (1 + Complex.I) 2 fun t ht ↦ ⟨?_, ?_⟩
        · rw [Set.mem_ofPred_eq]
          rw [hre_seg]
          simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.re_ofNat]
          linarith [ht.1, ht.2]
        · intro h1
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · norm_num at h1
          · have him0 := congrArg Complex.im h1
            rw [him_seg] at him0
            simp only [Complex.add_im, Complex.one_im, Complex.I_im, zero_add,
              Complex.im_ofNat] at him0
            linarith
    · push Not at him
      refine JoinedIn.trans (y := 1 - Complex.I) ?_ ?_
      · refine hseg z (1 - Complex.I) fun t ht ↦ ⟨?_, ?_⟩
        · rw [Set.mem_ofPred_eq]
          rw [hre_seg]
          simp only [Complex.sub_re, Complex.one_re, Complex.I_re, sub_zero]
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · norm_num
          · have : 0 < (1 - t) * z.re := mul_pos (sub_pos.mpr ht1) hz_re
            linarith [ht.1]
        · intro h1
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · apply hz_ne
            simpa using h1
          · have him0 := congrArg Complex.im h1
            rw [him_seg] at him0
            simp only [Complex.sub_im, Complex.one_im, Complex.I_im, zero_sub] at him0
            nlinarith [ht.2]
      · refine hseg (1 - Complex.I) 2 fun t ht ↦ ⟨?_, ?_⟩
        · rw [Set.mem_ofPred_eq]
          rw [hre_seg]
          simp only [Complex.sub_re, Complex.one_re, Complex.I_re, sub_zero, Complex.re_ofNat]
          linarith [ht.1, ht.2]
        · intro h1
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · norm_num at h1
          · have him0 := congrArg Complex.im h1
            rw [him_seg] at him0
            simp only [Complex.sub_im, Complex.one_im, Complex.I_im, zero_sub,
              Complex.im_ofNat] at him0
            linarith
  have hpath : IsPathConnected U := ⟨2, ⟨by simp, by norm_num⟩, fun z hz ↦ (hconn_pt z hz).symm⟩
  exact hpath.isConnected.isPreconnected

/-- For every complex $s$ with $\mathrm{Re}(s) > 0$ and $s \ne 1$, the Riemann zeta function
satisfies $\zeta(s) = 1 + \frac{1}{s - 1} - s \int_1^\infty \{t\} t^{-s-1}\, dt$. -/
theorem riemannZeta_eq_one_add_inv_sub_mul_integral_fract
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 + 1 / (s - 1) -
        s * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  let g : ℂ → ℂ := fun z ↦
    1 + 1 / (z - 1) -
      z * ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)
  have hU_open : IsOpen U := (Complex.isOpen_re_gt 0).sdiff isClosed_singleton
  have h_zeta_an : AnalyticOnNhd ℂ riemannZeta U :=
    (differentiableOn_riemannZeta.mono fun z (hz : z ∈ U) ↦ hz.2).analyticOnNhd hU_open
  have hg_diff : DifferentiableOn ℂ g U := by
    refine ((differentiableOn_const 1).add ?_).sub
      (differentiableOn_id.mul (differentiableOn_integral_fract_cpow_Ioi.mono fun _ hz ↦ hz.1))
    intro z hz
    have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ w - 1) z :=
      (differentiableAt_id).sub (differentiableAt_const 1)
    exact ((differentiableAt_const 1).div hsub (sub_ne_zero.mpr hz.2)).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := ⟨by simp, by norm_num⟩
  have h_ev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] g := by
    have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (Complex.isOpen_re_gt 1).mem_nhds (by simp)
    exact Filter.eventually_of_mem hnhds fun z hz ↦ riemannZeta_eq_of_one_lt_re hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    h_zeta_an hg_an isPreconnected_re_pos_diff_one h2_mem h_ev ⟨hs, hs1⟩

/-- Fractional-part integral representation of $\zeta(1/2)$ over $\mathbb{C}$. -/
theorem riemannZeta_one_half_eq :
    riemannZeta (1 / 2) =
      -1 - (1 / 2) *
        ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(3 : ℂ) / 2) := by
  have h := riemannZeta_eq_one_add_inv_sub_mul_integral_fract (s := (1 / 2 : ℂ))
    (by norm_num) (by norm_num)
  have hconst : (1 : ℂ) + 1 / ((1 / 2 : ℂ) - 1) = -1 := by norm_num
  have hexp : -(1 / 2 : ℂ) - 1 = -(3 : ℂ) / 2 := by norm_num
  rw [h, hconst, hexp]

private lemma integral_fract_cpow_neg_three_halves_eq_ofReal :
    (∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(3 : ℂ) / 2)) =
      ((∫ t in Set.Ioi (1 : ℝ), Int.fract t / t ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(3 : ℂ) / 2))
      (fun t : ℝ ↦ ((Int.fract t / t ^ ((3 : ℝ) / 2) : ℝ) : ℂ))
      (Set.Ioi (1 : ℝ)) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [Set.mem_Ioi.mp ht]
    have hpow : (t : ℂ) ^ (-(3 : ℂ) / 2) = ((t ^ ((3 : ℝ) / 2) : ℝ) : ℂ)⁻¹ := by
      rw [show -(3 : ℂ) / 2 = -((3 : ℂ) / 2) by ring, Complex.cpow_neg]
      have hof : ((t ^ ((3 : ℝ) / 2) : ℝ) : ℂ) = (t : ℂ) ^ (((3 : ℝ) / 2 : ℝ) : ℂ) :=
        Complex.ofReal_cpow ht0 ((3 : ℝ) / 2)
      push_cast at hof
      rw [hof]
    dsimp only
    rw [hpow, Complex.ofReal_div, ← div_eq_mul_inv]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact integral_ofReal (𝕜 := ℂ)

/-- Fractional-part integral representation of $\zeta(1/2)$ as the coercion of a real
expression. -/
theorem riemannZeta_one_half_eq_real :
    riemannZeta (1 / 2) =
      ((-1 - (1 / 2) * ∫ t in Set.Ioi (1 : ℝ), Int.fract t / t ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
  rw [riemannZeta_one_half_eq, integral_fract_cpow_neg_three_halves_eq_ofReal]
  push_cast
  ring

/-- Real part of $\zeta(1/2)$ in terms of the real fractional-part integral. -/
theorem riemannZeta_one_half_re_eq :
    (riemannZeta (1 / 2)).re =
      -1 - (1 / 2) * ∫ t in Set.Ioi (1 : ℝ), Int.fract t / t ^ ((3 : ℝ) / 2) := by
  rw [riemannZeta_one_half_eq_real, Complex.ofReal_re]

/-- The value $\zeta(1/2)$ is real, i.e., its imaginary part vanishes. -/
theorem riemannZeta_one_half_im_eq : (riemannZeta (1 / 2)).im = 0 := by
  rw [riemannZeta_one_half_eq_real, Complex.ofReal_im]

end RiemannZeta
