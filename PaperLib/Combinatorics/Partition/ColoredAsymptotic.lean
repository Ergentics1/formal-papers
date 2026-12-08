/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.Combinatorics.Partition.SaddlePoint
import PaperLib.NumberTheory.QSeries.EtaAsymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Saddle-Point Asymptotics for $t$-Colored Partitions and the Hardy–Ramanujan Formula

This module proves, under standard Lean axioms, the quantitative saddle-point asymptotic formula
with relative error $O(m^{-1/2})$ for `Combinatorics.weightedPartitionCount (fun _ ↦ t) m`
($t \ge 1$), together with explicit specializations to $t = 1$ (Hardy–Ramanujan's asymptotic for
`Fintype.card n.Partition`), $t = 2$, and $t = 3$.

The proof combines Cauchy–Fourier inversion on $q = e^{-\rho - i\theta}$ at
$\rho = \pi \sqrt{t/(6m)}$, Dedekind-eta modular inversion
`QSeries.inv_qPochhammerInf_cexp_neg_eq` on $|\theta| \le m^{-2/3}$ with odd-term cancellation,
and `Nat.Partition.exists_pos_le_sum_one_sub_cos` on the minor arcs.

Following Hardy–Ramanujan,
*Asymptotic Formulae in Combinatory Analysis*, Proc. London Math. Soc. (2) 17 (1918), 75–115,
Meinardus, *Asymptotische Aussagen über Partitionen*, Math. Z. 59 (1954), 388–398, and
Andrews, *The Theory of Partitions* (1976), Theorem 6.2 (`def:part-ca-main-term`,
`prop:part-ca-main-term-props`, `thm:part-ca-colored-asymptotic`, `cor:part-ca-hardy-ramanujan`).
-/

public section

open Asymptotics Complex Filter MeasureTheory
open scoped BigOperators Real Topology

namespace Combinatorics

/-! ### 1. Leading Main Term for $t$-Colored Partitions -/

/-- Leading saddle-point asymptotic main term for the number of $t$-colored partitions of $m$:
$$M_t(m) = \frac{t^{(t+1)/4}}{2^{(3t+5)/4}\, 3^{(t+1)/4}\, m^{(t+3)/4}}
  \exp\!\left(\pi \sqrt{\frac{2 t m}{3}}\right).$$ -/
noncomputable def coloredPartitionMainTerm (t m : ℕ) : ℝ :=
  (t : ℝ) ^ (((t : ℝ) + 1) / 4) /
    ((2 : ℝ) ^ ((3 * (t : ℝ) + 5) / 4) * (3 : ℝ) ^ (((t : ℝ) + 1) / 4) *
      (m : ℝ) ^ (((t : ℝ) + 3) / 4)) *
    Real.exp (Real.pi * Real.sqrt (2 * (t : ℝ) * (m : ℝ) / 3))

/-- Definitional unfolding of `Combinatorics.coloredPartitionMainTerm`. -/
theorem coloredPartitionMainTerm_def (t m : ℕ) :
    coloredPartitionMainTerm t m =
      (t : ℝ) ^ (((t : ℝ) + 1) / 4) /
        ((2 : ℝ) ^ ((3 * (t : ℝ) + 5) / 4) * (3 : ℝ) ^ (((t : ℝ) + 1) / 4) *
          (m : ℝ) ^ (((t : ℝ) + 3) / 4)) *
        Real.exp (Real.pi * Real.sqrt (2 * (t : ℝ) * (m : ℝ) / 3)) := by
  rw [coloredPartitionMainTerm]

/-- At $t = 0$, `coloredPartitionMainTerm 0 m` vanishes for all $m$. -/
@[simp, grind =]
theorem coloredPartitionMainTerm_zero_left (m : ℕ) : coloredPartitionMainTerm 0 m = 0 := by
  rw [coloredPartitionMainTerm_def]; simp

/-- At $m = 0$, `coloredPartitionMainTerm t 0` vanishes by division-by-zero totalization. -/
@[simp, grind =]
theorem coloredPartitionMainTerm_zero_right (t : ℕ) : coloredPartitionMainTerm t 0 = 0 := by
  rw [coloredPartitionMainTerm_def]
  simp [Real.zero_rpow (by positivity : (((t : ℝ) + 3) / 4) ≠ 0)]

/-- Strict positivity of `coloredPartitionMainTerm t m` for integers $t \ge 1$ and $m \ge 1$. -/
theorem coloredPartitionMainTerm_pos {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    0 < coloredPartitionMainTerm t m := by
  have : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [coloredPartitionMainTerm_def]; positivity

/-- At $t = 1$, `coloredPartitionMainTerm 1 m` equals
$\exp(\pi \sqrt{2m/3}) / (4 \sqrt{3}\, m)$. -/
theorem coloredPartitionMainTerm_one (m : ℕ) :
    coloredPartitionMainTerm 1 m =
      Real.exp (Real.pi * Real.sqrt (2 * (m : ℝ) / 3)) / (4 * Real.sqrt 3 * (m : ℝ)) := by
  rw [coloredPartitionMainTerm_def]; norm_num [Real.sqrt_eq_rpow]; ring

/-- At $t = 2$, `coloredPartitionMainTerm 2 m` equals
$\frac{3^{1/4}}{12\, m^{5/4}} \exp(2\pi \sqrt{m/3})$. -/
theorem coloredPartitionMainTerm_two (m : ℕ) :
    coloredPartitionMainTerm 2 m =
      (3 : ℝ) ^ (1 / 4 : ℝ) / (12 * (m : ℝ) ^ (5 / 4 : ℝ)) *
        Real.exp (2 * Real.pi * Real.sqrt ((m : ℝ) / 3)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
  · rw [coloredPartitionMainTerm_def]
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hsqrt : Real.sqrt (2 * ((2 : ℕ) : ℝ) * (m : ℝ) / 3) = 2 * Real.sqrt ((m : ℝ) / 3) := by
      rw [show 2 * ((2 : ℕ) : ℝ) * (m : ℝ) / 3 = (2 : ℝ) ^ 2 * ((m : ℝ) / 3) by norm_num; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have h2 : (2 : ℝ) ^ ((3 * ((2 : ℕ) : ℝ) + 5) / 4) = (2 : ℝ) ^ (3 / 4 : ℝ) * 4 := by
      rw [show (3 * ((2 : ℕ) : ℝ) + 5) / 4 = (3 / 4 : ℝ) + 2 by norm_num, Real.rpow_add two_pos]
      norm_num
    have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) = 3 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
    rw [hsqrt, h2]; norm_num
    refine congrArg₂ (· * ·) ?_ (by congr 1; ring)
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (4 * (2 : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (5 / 4 : ℝ)) * h3.symm

/-- At $t = 3$, `coloredPartitionMainTerm 3 m` equals
$\frac{1}{2^{7/2}\, m^{3/2}} \exp(\pi \sqrt{2m})$. -/
theorem coloredPartitionMainTerm_three (m : ℕ) :
    coloredPartitionMainTerm 3 m =
      1 / ((2 : ℝ) ^ (7 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ)) *
        Real.exp (Real.pi * Real.sqrt (2 * (m : ℝ))) := by
  rw [coloredPartitionMainTerm_def,
    show 2 * ((3 : ℕ) : ℝ) * (m : ℝ) / 3 = 2 * (m : ℝ) by norm_num; ring]
  norm_num; ring

/-! ### 2. Cauchy–Fourier Representation on $q = e^{-\rho - i\theta}$ -/

private lemma inv_qPochhammerInf_self_eq_tprod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (TauCeti.qPochhammerInf q q)⁻¹ = ∏' k : ℕ, (1 - q ^ (k + 1))⁻¹ := by
  have hmp1 : Multipliable (fun k : ℕ ↦ 1 - q ^ (k + 1)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq 1).congr fun k ↦ by ring
  have hmp_inv : Multipliable (fun k : ℕ ↦ (1 - q ^ (k + 1))⁻¹) := by
    simpa [pow_one] using multipliable_inv_one_sub_pow (hasPolyWeightGrowth_const 1) hq
  have hself : TauCeti.qPochhammerInf q q = ∏' k : ℕ, (1 - q ^ (k + 1)) := by
    rw [TauCeti.qPochhammerInf_def, tprod_eq_zero_mul' (f := fun k : ℕ ↦ 1 - q ^ (k + 1))
      ((TauCeti.multipliable_one_sub_pow_mul hq q).congr fun n ↦ by ring)]
    simpa only [zero_add, pow_one] using congrArg ((1 - q) * ·) (tprod_congr fun k ↦ by ring)
  rw [hself]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← (hmp1.hasProd.mul hmp_inv.hasProd).tprod_eq]
  refine (tprod_congr fun k ↦ mul_inv_cancel₀ fun h0 ↦ ?_).trans tprod_one
  have hnorm : ‖q‖ ^ (k + 1) = 1 := by
    rw [← norm_pow, (sub_eq_zero.mp h0).symm, norm_one]
  exact absurd hnorm (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)).ne

private lemma inv_qPochhammerInf_self_pow_eq_tsum (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ((TauCeti.qPochhammerInf q q)⁻¹) ^ t =
      ∑' n : ℕ, (weightedPartitionCount (fun _ ↦ t) n : ℂ) * q ^ n := by
  have hmp_inv : Multipliable (fun k : ℕ ↦ (1 - q ^ (k + 1))⁻¹) := by
    simpa [pow_one] using multipliable_complex_inv_one_sub_pow (hasPolyWeightGrowth_const 1) hq
  rw [inv_qPochhammerInf_self_eq_tprod hq, ← hmp_inv.tprod_pow t,
    tsum_complex_weightedPartitionCount_eq_tprod (hasPolyWeightGrowth_const t) hq]
  exact tprod_congr fun k ↦ inv_pow (1 - q ^ (k + 1)) t

private noncomputable def coloredIntegrand (t m : ℕ) (ρ θ : ℝ) : ℂ :=
  cexp ((m : ℂ) * ((ρ : ℂ) + I * (θ : ℂ))) *
    ((TauCeti.qPochhammerInf (cexp (-((ρ : ℂ) + I * (θ : ℂ))))
      (cexp (-((ρ : ℂ) + I * (θ : ℂ)))))⁻¹) ^ t

private lemma norm_cexp_neg_add_I_mul {ρ : ℝ} (θ : ℝ) :
    ‖cexp (-((ρ : ℂ) + I * (θ : ℂ)))‖ = Real.exp (-ρ) := by
  rw [Complex.norm_exp]; congr 1; simp

private lemma continuous_coloredIntegrand (t m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (coloredIntegrand t m ρ) := by
  have hq_real : |Real.exp (-ρ)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
  have hcont_ser : Continuous (fun θ : ℝ ↦ ∑' n : ℕ, (weightedPartitionCount (fun _ ↦ t) n : ℂ) *
      (cexp (-((ρ : ℂ) + I * (θ : ℂ)))) ^ n) :=
    continuous_tsum (fun _ ↦ by fun_prop)
      (summable_real_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const t) hq_real)
      fun n θ ↦ by rw [norm_mul, Complex.norm_natCast, norm_pow, norm_cexp_neg_add_I_mul]
  refine ((show Continuous (fun θ : ℝ ↦ cexp ((m : ℂ) * ((ρ : ℂ) + I * (θ : ℂ)))) by
      fun_prop).mul hcont_ser).congr fun θ ↦ ?_
  have hq : ‖cexp (-((ρ : ℂ) + I * (θ : ℂ)))‖ < 1 := by
    rw [norm_cexp_neg_add_I_mul, Real.exp_lt_one_iff]; linarith
  simp only [Pi.mul_apply, coloredIntegrand, inv_qPochhammerInf_self_pow_eq_tsum t hq]

private lemma integral_cexp_I_int_mul (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, cexp (I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [two_mul]
  · simp only [hk, ↓reduceIte]; let c : ℂ := I * (k : ℂ)
    have hne : c ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ ↦ cexp (c * (x : ℂ)) / c) (cexp (c * (θ : ℂ))) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      simpa [mul_div_cancel_right₀ _ hne] using h1.cexp.div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _), ← sub_div,
      show cexp (c * (Real.pi : ℂ)) = cexp (c * ((-Real.pi : ℝ) : ℂ)) by
        rw [Complex.ofReal_neg, mul_neg, Complex.exp_eq_exp_iff_exists_int]
        exact ⟨k, by dsimp [c]; ring⟩, sub_self, zero_div]

private lemma weightedPartitionCount_const_eq_fourier_integral (t m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (weightedPartitionCount (fun _ ↦ t) m : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (-Real.pi)..Real.pi, coloredIntegrand t m ρ θ := by
  have hpi : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let F : ℕ → ℝ → ℂ := fun n θ ↦ cexp ((m : ℂ) * ((ρ : ℂ) + I * (θ : ℂ))) *
    ((weightedPartitionCount (fun _ ↦ t) n : ℂ) * (cexp (-((ρ : ℂ) + I * (θ : ℂ)))) ^ n)
  let Bnd : ℕ → ℝ → ℝ := fun n _ ↦
    Real.exp ((m : ℝ) * ρ) * ((weightedPartitionCount (fun _ ↦ t) n : ℝ) * (Real.exp (-ρ)) ^ n)
  have hq_real : |Real.exp (-ρ)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
  have hsum_bnd : Summable (fun n : ℕ ↦ Bnd n 0) :=
    (summable_real_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const t) hq_real).mul_left _
  have hdom := hasSum_integral_of_dominated_convergence (μ := μ) Bnd
    (fun n ↦ (show Continuous (F n) by dsimp [F]; fun_prop).aestronglyMeasurable)
    (fun n ↦ Filter.Eventually.of_forall fun θ ↦ by
      dsimp only [F, Bnd]; rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_natCast, norm_pow,
        norm_cexp_neg_add_I_mul, show ((m : ℂ) * ((ρ : ℂ) + I * (θ : ℂ))).re = (m : ℝ) * ρ by simp])
    (Filter.Eventually.of_forall fun _ ↦ hsum_bnd) (integrable_const (∑' n : ℕ, Bnd n 0))
    (Filter.Eventually.of_forall fun θ ↦ by
      have hq : ‖cexp (-((ρ : ℂ) + I * (θ : ℂ)))‖ < 1 := by
        rw [norm_cexp_neg_add_I_mul, Real.exp_lt_one_iff]; linarith
      have hs :=
        hasSum_complex_weightedPartitionCount_mul_pow_tprod (hasPolyWeightGrowth_const t) hq
      rw [← tsum_complex_weightedPartitionCount_eq_tprod (hasPolyWeightGrowth_const t) hq,
        ← inv_qPochhammerInf_self_pow_eq_tsum t hq] at hs
      exact hs.mul_left _)
  have hint_n : ∀ n : ℕ, ∫ θ, F n θ ∂μ =
      if n = m then (2 * Real.pi : ℂ) * (weightedPartitionCount (fun _ ↦ t) m : ℂ) else 0 := by
    intro n
    have hFn : F n = fun θ : ℝ ↦
        ((weightedPartitionCount (fun _ ↦ t) n : ℂ) * cexp ((((m : ℝ) - (n : ℝ)) * ρ : ℝ))) *
          cexp (I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      ext θ; dsimp only [F]; rw [← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add,
        show (m : ℂ) * ((ρ : ℂ) + I * (θ : ℂ)) + (n : ℂ) * -((ρ : ℂ) + I * (θ : ℂ)) =
          ((((m : ℝ) - (n : ℝ)) * ρ : ℝ) : ℂ) + I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) by
          push_cast; ring, Complex.exp_add]; ring
    rw [hFn, integral_const_mul, ← intervalIntegral.integral_of_le hpi, integral_cexp_I_int_mul]
    by_cases hnm : n = m
    · subst hnm; simp [mul_comm]
    · simp [hnm, show ((m : ℤ) - (n : ℤ)) ≠ 0 by omega]
  have heq : ∫ θ in (-Real.pi)..Real.pi, coloredIntegrand t m ρ θ =
      (2 * Real.pi : ℂ) * (weightedPartitionCount (fun _ ↦ t) m : ℂ) := by
    rw [intervalIntegral.integral_of_le hpi]
    exact hdom.unique (by
      simpa only [hint_n] using
        hasSum_ite_eq m ((2 * Real.pi : ℂ) * (weightedPartitionCount (fun _ ↦ t) m : ℂ)))
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  rw [heq, ← mul_assoc, show ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (2 * Real.pi : ℂ) = 1 by
    push_cast; exact inv_mul_cancel₀ h2pi, one_mul]

/-! ### 3. Minor-Arc Factorwise Cosine Decay -/

private noncomputable def saddleRho (t m : ℕ) : ℝ := Real.pi * Real.sqrt ((t : ℝ) / (6 * (m : ℝ)))

private noncomputable def majorCutoff (m : ℕ) : ℝ := (m : ℝ) ^ (-(2 / 3 : ℝ))

private lemma saddleRho_pos {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) : 0 < saddleRho t m := by
  have : (0 : ℝ) < t := Nat.cast_pos.mpr ht; have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [saddleRho]; positivity

private lemma majorCutoff_pos {m : ℕ} (hm : 1 ≤ m) : 0 < majorCutoff m := by
  have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; rw [majorCutoff]; positivity

private lemma majorCutoff_le_pi {m : ℕ} (hm : 1 ≤ m) : majorCutoff m ≤ Real.pi := by
  have h1 := Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hm)
    (by norm_num : -(2 / 3 : ℝ) ≤ 0)
  rw [majorCutoff]; linarith [Real.pi_gt_three]

private lemma exp_div_eight_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    Real.exp (x / 8) ≤ 1 + x := by
  have h1 : 1 - x / 8 ≤ Real.exp (-x / 8) := by linarith [Real.add_one_le_exp (-x / 8)]
  have h3 : 1 ≤ (1 + x) * Real.exp (-x / 8) :=
    (by nlinarith : 1 ≤ (1 + x) * (1 - x / 8)).trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg (x / 8))
  rwa [one_mul, mul_assoc, ← Real.exp_add, show -x / 8 + x / 8 = 0 by ring, Real.exp_zero,
    mul_one] at h4

private lemma norm_inv_one_sub_mul_cexp_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (φ : ℝ) :
    ‖(1 - (r : ℂ) * cexp (-I * (φ : ℂ)))⁻¹‖ ≤
      (1 - r)⁻¹ * Real.exp (-r * (1 - Real.cos φ) / 8) := by
  let w : ℂ := 1 - (r : ℂ) * cexp (-I * (φ : ℂ))
  have hw_eq : w = 1 - (r : ℂ) * cexp (((-φ : ℝ) : ℂ) * I) := by dsimp [w]; push_cast; ring_nf
  have hsq : ‖w‖ ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos φ) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hw_eq]
    simp only [sub_re, one_re, re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      sub_im, one_im, im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
  have hcos_lo := Real.neg_one_le_cos φ; have hcos_hi := Real.cos_le_one φ
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hexp :=
    exp_div_eight_le_one_add (x := 2 * r * (1 - Real.cos φ)) (by nlinarith) (by nlinarith)
  have hsq_ge : ((1 - r) * Real.exp (r * (1 - Real.cos φ) / 8)) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
      show r * (1 - Real.cos φ) / 8 + r * (1 - Real.cos φ) / 8 = 2 * r * (1 - Real.cos φ) / 8 by
        ring]
    refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans ?_; rw [hsq]
    have h2r : 0 ≤ 2 * r * (1 - Real.cos φ) := by nlinarith
    nlinarith [mul_le_of_le_one_left h2r (by nlinarith : (1 - r) ^ 2 ≤ 1)]
  have hw_ge : (1 - r) * Real.exp (r * (1 - Real.cos φ) / 8) ≤ ‖w‖ := by
    nlinarith [norm_nonneg w, (by positivity : 0 < (1 - r) * Real.exp (r * (1 - Real.cos φ) / 8))]
  rw [norm_inv]; exact (inv_anti₀ (by positivity) hw_ge).trans_eq <| by
    rw [mul_inv, ← Real.exp_neg]; congr 2; ring

private lemma sum_range_succ_eq_sum_Icc (g : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, g (k + 1) = ∑ j ∈ Finset.Icc 1 K, g j := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos K)]

private lemma norm_inv_qPochhammerInf_cexp_le {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) (K : ℕ)
    (hKρ : (K : ℝ) * ρ ≤ 1) :
    ‖(TauCeti.qPochhammerInf (cexp (-((ρ : ℂ) + I * (θ : ℂ))))
        (cexp (-((ρ : ℂ) + I * (θ : ℂ)))))⁻¹‖ ≤
      (TauCeti.qPochhammerInf (Real.exp (-ρ)) (Real.exp (-ρ)))⁻¹ *
        Real.exp (-Real.exp (-1) / 8 * ∑ j ∈ Finset.Icc 1 K, (1 - Real.cos ((j : ℝ) * θ))) := by
  let q : ℂ := cexp (-((ρ : ℂ) + I * (θ : ℂ))); let qR : ℝ := Real.exp (-ρ)
  have hqR0 : 0 < qR := Real.exp_pos _; have hqR1 : qR < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_norm : ‖q‖ < 1 := by dsimp [q]; rwa [norm_cexp_neg_add_I_mul]
  let fC : ℕ → ℂ := fun k ↦ (1 - q ^ (k + 1))⁻¹; let fR : ℕ → ℝ := fun k ↦ (1 - qR ^ (k + 1))⁻¹
  have hmpC : Multipliable fC := by
    simpa [fC, pow_one] using
      multipliable_complex_inv_one_sub_pow (hasPolyWeightGrowth_const 1) hq_norm
  have hmpR : Multipliable fR := by
    simpa [fR, pow_one] using
      multipliable_real_inv_one_sub_pow (hasPolyWeightGrowth_const 1) (by rwa [abs_of_pos hqR0])
  have hfR0 : ∀ k : ℕ, 0 ≤ fR k := fun _ ↦
    inv_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ hqR0.le hqR1.le))
  have hfac : ∀ k : ℕ, ‖fC k‖ ≤ fR k *
      Real.exp (-qR ^ (k + 1) * (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ)) / 8) := fun k ↦ by
    have hqk : q ^ (k + 1) =
        ((qR ^ (k + 1) : ℝ) : ℂ) * cexp (-I * ((((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) := by
      dsimp [q, qR]
      rw [← Complex.exp_nat_mul, ← Real.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp [fC, fR]; rw [hqk]
    exact norm_inv_one_sub_mul_cexp_le (pow_pos hqR0 _)
      (pow_lt_one₀ hqR0.le hqR1 (Nat.succ_ne_zero k)) _
  refine le_of_tendsto_of_tendsto
    (by rw [inv_qPochhammerInf_self_eq_tprod hq_norm]
        exact ((continuous_norm.tendsto _).comp hmpC.hasProd.tendsto_prod_nat).congr fun N ↦
          norm_prod (Finset.range N) fC)
    (by rw [inv_qPochhammerInf_self_eq_tprod (by rwa [Real.norm_eq_abs, abs_of_pos hqR0])]
        exact hmpR.hasProd.tendsto_prod_nat.mul_const _) ?_
  filter_upwards [eventually_ge_atTop K] with N hNK
  have hprod1 : ∏ k ∈ Finset.range K, ‖fC k‖ ≤ (∏ k ∈ Finset.range K, fR k) *
      Real.exp (-Real.exp (-1) / 8 * ∑ j ∈ Finset.Icc 1 K, (1 - Real.cos ((j : ℝ) * θ))) := by
    calc ∏ k ∈ Finset.range K, ‖fC k‖ ≤ ∏ k ∈ Finset.range K,
          (fR k * Real.exp (-Real.exp (-1) / 8 * (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ)))) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_
          have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
          have hkrho := (mul_le_mul_of_nonneg_right hk_le hρ.le).trans hKρ
          have hqR_ge : Real.exp (-1) ≤ qR ^ (k + 1) := by
            dsimp [qR]; rw [← Real.exp_nat_mul, Real.exp_le_exp]; linarith
          have hc : 0 ≤ 1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ) := sub_nonneg.mpr (Real.cos_le_one _)
          exact (hfac k).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hfR0 k))
      _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum,
          sum_range_succ_eq_sum_Icc (fun j : ℕ ↦ 1 - Real.cos ((j : ℝ) * θ)) K]
  have hprod2 : ∏ i ∈ Finset.range (N - K), ‖fC (K + i)‖ ≤
      ∏ i ∈ Finset.range (N - K), fR (K + i) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    let c_i : ℝ := 1 - Real.cos (((K + i + 1 : ℕ) : ℝ) * θ)
    have hc0 : 0 ≤ c_i := sub_nonneg.mpr (Real.cos_le_one _)
    have : 0 ≤ qR ^ (K + i + 1) * c_i / 8 := by positivity
    exact (hfac (K + i)).trans
      (mul_le_of_le_one_right (hfR0 _) (Real.exp_le_one_iff.mpr (by linarith)))
  rw [← Nat.add_sub_of_le hNK, Finset.prod_range_add, Finset.prod_range_add]
  exact (mul_le_mul hprod1 hprod2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (Finset.prod_nonneg fun k _ ↦ hfR0 k) (Real.exp_nonneg _))).trans_eq (by ring)

private lemma six_mul_saddleRho_sq {t m : ℕ} (hm : 1 ≤ m) :
    6 * (m : ℝ) * (saddleRho t m) ^ 2 = Real.pi ^ 2 * (t : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [saddleRho, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hm0.ne']

private lemma two_mul_saddleRho_eq {t m : ℕ} (hm : 1 ≤ m) :
    2 * ((m : ℝ) * saddleRho t m) = Real.pi * Real.sqrt (2 * (t : ℝ) * (m : ℝ) / 3) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [saddleRho, show 2 * ((m : ℝ) * (Real.pi * Real.sqrt ((t : ℝ) / (6 * (m : ℝ))))) =
    Real.pi * (2 * (m : ℝ) * Real.sqrt ((t : ℝ) / (6 * (m : ℝ)))) by ring]; congr 1
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ)), ← Real.sqrt_mul (by positivity)]
  congr 1; field_simp [hm0.ne']; ring

private lemma saddle_exp_ident {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    (m : ℝ) * saddleRho t m + (t : ℝ) * (Real.pi ^ 2 / (6 * saddleRho t m)) =
      Real.pi * Real.sqrt (2 * (t : ℝ) * (m : ℝ) / 3) := by
  have hρ : 0 < saddleRho t m := saddleRho_pos ht hm
  have hterm2 : (t : ℝ) * (Real.pi ^ 2 / (6 * saddleRho t m)) = (m : ℝ) * saddleRho t m := by
    rw [mul_div_assoc', div_eq_iff (by positivity)]
    linear_combination -(six_mul_saddleRho_sq hm (t := t))
  linarith [two_mul_saddleRho_eq hm (t := t)]

private lemma tendsto_saddleRho_nhdsGT_zero {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (saddleRho t) atTop (𝓝[>] 0) := by
  have hdiv : Tendsto (fun m : ℕ ↦ (t : ℝ) / (6 * (m : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h0 : Tendsto (saddleRho t) atTop (𝓝 0) := by
    change Tendsto (fun m : ℕ ↦ Real.pi * Real.sqrt ((t : ℝ) / (6 * (m : ℝ)))) atTop (𝓝 0)
    simpa [Function.comp_def] using ((Real.continuous_sqrt.tendsto 0).comp hdiv).const_mul Real.pi
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
    (by filter_upwards [eventually_ge_atTop 1] with m hm; exact saddleRho_pos ht hm)

private lemma isBigO_minorArc_bound {t : ℕ} (ht : 1 ≤ t) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop, ∀ θ : ℝ, majorCutoff m ≤ |θ| → |θ| ≤ Real.pi →
      ‖coloredIntegrand t m (saddleRho t m) θ‖ ≤
        C * (coloredPartitionMainTerm t m * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := Nat.Partition.exists_pos_le_sum_one_sub_cos
  obtain ⟨C₁, hC₁_pos, hC₁_ev⟩ := QSeries.isEquivalent_inv_qPochhammerInf_exp_neg.isBigO.exists_pos
  have hC₁_m := (tendsto_saddleRho_nhdsGT_zero ht).eventually hC₁_ev.bound
  have hρ_small : ∀ᶠ m : ℕ in atTop, saddleRho t m ≤ 1 / 2 :=
    ((tendsto_saddleRho_nhdsGT_zero ht).mono_right nhdsWithin_le_nhds).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  let κ : ℝ := Real.sqrt 6 / (2 * Real.pi * Real.sqrt t); have hκ_pos : 0 < κ := by positivity
  let c_min : ℝ := min (κ ^ 3) κ; have hc_min_pos : 0 < c_min := lt_min (by positivity) hκ_pos
  let δ : ℝ := (t : ℝ) * (Real.exp (-1) / 8) * c₀ * c_min; have hδ_pos : 0 < δ := by positivity
  have hdecay : ∀ᶠ m : ℕ in atTop,
      Real.exp (-δ * (m : ℝ) ^ (1 / 6 : ℝ)) ≤ (m : ℝ) ^ (-(((t : ℝ) + 5) / 4)) := by
    have ho := (TauCeti.isLittleO_exp_neg_mul_rpow_rpow_atTop hδ_pos
      (by norm_num : (0 : ℝ) < 1 / 6) (-(((t : ℝ) + 5) / 4))).comp_tendsto
      tendsto_natCast_atTop_atTop
    filter_upwards [ho.bound one_pos] with m hm
    simpa [one_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)] using hm
  let P_t : ℝ := (t : ℝ) ^ (((t : ℝ) + 1) / 4) /
    ((2 : ℝ) ^ ((3 * (t : ℝ) + 5) / 4) * (3 : ℝ) ^ (((t : ℝ) + 1) / 4))
  have hPt_pos : 0 < P_t := by positivity
  refine ⟨C₁ ^ t / P_t, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hC₁_m, hρ_small, hdecay] with m hm hC₁ hρ_half hdec
    θ hθ_lo hθ_hi
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hρ_pos : 0 < saddleRho t m := saddleRho_pos ht hm
  let K : ℕ := Nat.floor (1 / saddleRho t m)
  have hinv2 : 2 ≤ 1 / saddleRho t m := by rw [le_div_iff₀ hρ_pos]; linarith
  have hK1 : 1 ≤ K := by have : 2 ≤ K := Nat.le_floor hinv2; omega
  have hKρ_le : (K : ℝ) * saddleRho t m ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hρ_pos.le).trans_eq
      (one_div_mul_cancel hρ_pos.ne')
  have hK_ge : κ * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (K : ℝ) := by
    have heq : (1 / saddleRho t m) / 2 = κ * (m : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp [κ, saddleRho]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]
      have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
      have : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
      have : 0 < Real.sqrt 6 := by positivity
      field_simp
    linarith [Nat.sub_one_lt_floor (1 / saddleRho t m)]
  have hmin_ge : c_min * (m : ℝ) ^ (1 / 6 : ℝ) ≤ min ((K : ℝ) ^ 3 * θ ^ 2) (K : ℝ) := by
    refine le_min ?_ ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
        hκ_pos.le).trans hK_ge))
    have hθ_sq : (majorCutoff m) ^ 2 ≤ θ ^ 2 := by
      rw [← sq_abs θ]; exact pow_le_pow_left₀ (majorCutoff_pos hm).le hθ_lo 2
    have hcut_sq : (majorCutoff m) ^ 2 = (m : ℝ) ^ (-(4 / 3 : ℝ)) := by
      rw [majorCutoff, sq, ← Real.rpow_add hm0]; norm_num
    have hK3 : κ ^ 3 * (m : ℝ) ^ (3 / 2 : ℝ) ≤ (K : ℝ) ^ 3 := by
      have hp := pow_le_pow_left₀ (by positivity) hK_ge 3
      rwa [mul_pow, ← Real.rpow_mul_natCast hm0.le,
        show (1 / 2 : ℝ) * (3 : ℕ) = (3 / 2 : ℝ) by norm_num] at hp
    calc c_min * (m : ℝ) ^ (1 / 6 : ℝ) ≤ (κ ^ 3 * (m : ℝ) ^ (3 / 2 : ℝ)) * (majorCutoff m) ^ 2 := by
          rw [hcut_sq, mul_assoc, ← Real.rpow_add hm0,
            show (3 / 2 : ℝ) + -(4 / 3 : ℝ) = 1 / 6 by norm_num]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (K : ℝ) ^ 3 * θ ^ 2 := mul_le_mul hK3 hθ_sq (by positivity) (by positivity)
  have hcos_sum := (mul_le_mul_of_nonneg_left hmin_ge hc₀_pos.le).trans (hc₀ K hK1 θ hθ_hi)
  have hsqrt1 : Real.sqrt (saddleRho t m / (2 * Real.pi)) ≤ 1 :=
    Real.sqrt_le_one.mpr (div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))] at hC₁
  have hqR_le : (TauCeti.qPochhammerInf (Real.exp (-saddleRho t m))
      (Real.exp (-saddleRho t m)))⁻¹ ≤ C₁ * Real.exp (Real.pi ^ 2 / (6 * saddleRho t m)) :=
    (Real.le_norm_self _).trans (hC₁.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.exp_nonneg _) hsqrt1) hC₁_pos.le))
  have hexp_cos : -Real.exp (-1) / 8 * ∑ j ∈ Finset.Icc 1 K, (1 - Real.cos ((j : ℝ) * θ)) ≤
      -(Real.exp (-1) / 8) * (c₀ * (c_min * (m : ℝ) ^ (1 / 6 : ℝ))) := by
    have := mul_le_mul_of_nonneg_left hcos_sum (by positivity : 0 ≤ Real.exp (-1) / 8); linarith
  have hpow_le : ‖(TauCeti.qPochhammerInf (cexp (-((saddleRho t m : ℂ) + I * (θ : ℂ))))
        (cexp (-((saddleRho t m : ℂ) + I * (θ : ℂ)))))⁻¹‖ ^ t ≤
      C₁ ^ t * Real.exp ((t : ℝ) * (Real.pi ^ 2 / (6 * saddleRho t m))) *
        Real.exp (-δ * (m : ℝ) ^ (1 / 6 : ℝ)) := by
    have h1 := (norm_inv_qPochhammerInf_cexp_le hρ_pos θ K hKρ_le).trans
      (mul_le_mul hqR_le (Real.exp_le_exp.mpr hexp_cos) (Real.exp_nonneg _) (by positivity))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 t).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 2; dsimp [δ]; ring
  have hmain_eq : P_t * (m : ℝ) ^ (-(((t : ℝ) + 5) / 4)) *
      Real.exp (Real.pi * Real.sqrt (2 * (t : ℝ) * (m : ℝ) / 3)) =
      coloredPartitionMainTerm t m * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [coloredPartitionMainTerm_def]
    have hm_pow : (m : ℝ) ^ (-(((t : ℝ) + 5) / 4)) =
        ((m : ℝ) ^ (((t : ℝ) + 3) / 4))⁻¹ * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg hm0.le, ← Real.rpow_add hm0]; congr 1; ring
    dsimp [P_t]; rw [hm_pow]; ring
  rw [coloredIntegrand, norm_mul, Complex.norm_exp, norm_pow,
    show ((m : ℂ) * ((saddleRho t m : ℂ) + I * (θ : ℂ))).re = (m : ℝ) * saddleRho t m by simp]
  calc _ ≤ C₁ ^ t * Real.exp (Real.pi * Real.sqrt (2 * (t : ℝ) * (m : ℝ) / 3)) *
             Real.exp (-δ * (m : ℝ) ^ (1 / 6 : ℝ)) :=
           (mul_le_mul_of_nonneg_left hpow_le (Real.exp_nonneg _)).trans_eq
             (by rw [← saddle_exp_ident ht hm, Real.exp_add]; ring)
    _ ≤ C₁ ^ t * Real.exp (Real.pi * Real.sqrt (2 * (t : ℝ) * (m : ℝ) / 3)) *
          (m : ℝ) ^ (-(((t : ℝ) + 5) / 4)) := mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = _ := by rw [← hmain_eq]; field_simp [hPt_pos.ne']

private lemma isBigO_minorArc_integrals {t : ℕ} (ht : 1 ≤ t) :
    (fun m : ℕ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ((∫ θ in (-Real.pi)..(-majorCutoff m), coloredIntegrand t m (saddleRho t m) θ) +
        (∫ θ in (majorCutoff m)..Real.pi, coloredIntegrand t m (saddleRho t m) θ))) =O[atTop]
    (fun m : ℕ ↦ coloredPartitionMainTerm t m * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C, _, hC_ev⟩ := isBigO_minorArc_bound ht; refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1, hC_ev] with m hm hC
  have hcut_pos : 0 < majorCutoff m := majorCutoff_pos hm
  have hcut_pi : majorCutoff m ≤ Real.pi := majorCutoff_le_pi hm
  let B_m : ℝ := C * (coloredPartitionMainTerm t m * (m : ℝ) ^ (-(1 / 2 : ℝ)))
  have hBm0 : 0 ≤ B_m := by
    dsimp [B_m]; have := (coloredPartitionMainTerm_pos ht hm).le; positivity
  have hleft : ‖∫ θ in (-Real.pi)..(-majorCutoff m), coloredIntegrand t m (saddleRho t m) θ‖ ≤
      B_m * Real.pi := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith)]; linarith) hBm0)
    rw [Set.uIoc_of_le (by linarith)] at hθ
    exact hC θ (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2])
      (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1])
  have hright : ‖∫ θ in (majorCutoff m)..Real.pi, coloredIntegrand t m (saddleRho t m) θ‖ ≤
      B_m * Real.pi := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith)]; linarith) hBm0)
    rw [Set.uIoc_of_le hcut_pi] at hθ
    exact hC θ (by rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.1])
      (by rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.2])
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (mul_nonneg (coloredPartitionMainTerm_pos ht hm).le (by positivity))]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hleft hright))
    (by positivity)).trans_eq (by dsimp [B_m]; field_simp [Real.pi_pos.ne']; ring)

/-! ### 4. Major-Arc Expansion, Odd Cancellation, and Gaussian Moments -/

private lemma norm_cpow_half_sub_linear_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    ‖(1 + I * (u : ℂ)) ^ ((1 : ℂ) / 2) - (1 + I * ((u / 2 : ℝ) : ℂ))‖ ≤ u ^ 2 ∧
      ‖(1 + I * (u : ℂ)) ^ ((1 : ℂ) / 2)‖ ≤ 2 := by
  let z : ℂ := 1 + I * (u : ℂ)
  let s : ℂ := z ^ ((1 : ℂ) / 2)
  have hz_re : z.re = 1 := by simp [z]
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_re
  have hss : s * s = z := by
    dsimp [s]
    rw [← Complex.cpow_add _ _ hz0, show (1 : ℂ) / 2 + (1 : ℂ) / 2 = 1 by ring, Complex.cpow_one]
  have hs_re : 0 ≤ s.re := by
    dsimp [s]; rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re]
    have him : (Complex.log z * ((1 : ℂ) / 2)).im = z.arg / 2 := by
      rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num, mul_comm, im_ofReal_mul,
        Complex.log_im]; ring
    have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith [hz_re])))
    rw [him]
    exact mul_nonneg (Real.exp_nonneg _) (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  have hprod : (s - (1 + I * ((u / 2 : ℝ) : ℂ))) * (s + (1 + I * ((u / 2 : ℝ) : ℂ))) =
      ((u ^ 2 / 4 : ℝ) : ℂ) := by
    have hlin : (1 + I * ((u / 2 : ℝ) : ℂ)) * (1 + I * ((u / 2 : ℝ) : ℂ)) =
        z + (((u ^ 2 / 4 : ℝ) : ℂ)) * (I ^ 2) := by dsimp [z]; push_cast; ring
    calc (s - (1 + I * ((u / 2 : ℝ) : ℂ))) * (s + (1 + I * ((u / 2 : ℝ) : ℂ)))
        = s * s - (1 + I * ((u / 2 : ℝ) : ℂ)) * (1 + I * ((u / 2 : ℝ) : ℂ)) := by ring
      _ = z - (z + (((u ^ 2 / 4 : ℝ) : ℂ)) * (I ^ 2)) := by rw [hss, hlin]
      _ = ((u ^ 2 / 4 : ℝ) : ℂ) := by rw [I_sq]; push_cast; ring
  have hsum_ge : 1 ≤ ‖s + (1 + I * ((u / 2 : ℝ) : ℂ))‖ :=
    (show 1 ≤ (s + (1 + I * ((u / 2 : ℝ) : ℂ))).re by simp [hs_re]).trans (Complex.re_le_norm _)
  have hdiff : ‖s - (1 + I * ((u / 2 : ℝ) : ℂ))‖ ≤ u ^ 2 := by
    calc ‖s - (1 + I * ((u / 2 : ℝ) : ℂ))‖
        ≤ ‖s - (1 + I * ((u / 2 : ℝ) : ℂ))‖ * ‖s + (1 + I * ((u / 2 : ℝ) : ℂ))‖ :=
          le_mul_of_one_le_right (norm_nonneg _) hsum_ge
      _ = ‖((u ^ 2 / 4 : ℝ) : ℂ)‖ := by rw [← norm_mul, hprod]
      _ = u ^ 2 / 4 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ u ^ 2 := by nlinarith
  refine ⟨hdiff, ?_⟩
  have hu_sq : u ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg u) hu 2).trans_eq (by norm_num)
  have h1_norm : ‖(1 : ℂ) + I * ((u / 2 : ℝ) : ℂ)‖ ≤ 5 / 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  calc ‖s‖ = ‖(s - (1 + I * ((u / 2 : ℝ) : ℂ))) + (1 + I * ((u / 2 : ℝ) : ℂ))‖ := by ring_nf
    _ ≤ ‖s - (1 + I * ((u / 2 : ℝ) : ℂ))‖ + ‖(1 : ℂ) + I * ((u / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 := by linarith

private lemma norm_cpow_half_pow_sub_linear_le (t : ℕ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ u : ℝ, |u| ≤ 1 / 2 →
      ‖((1 + I * (u : ℂ)) ^ ((1 : ℂ) / 2)) ^ t - (1 + I * (((t : ℝ) * u / 2 : ℝ) : ℂ))‖ ≤
        C₁ * u ^ 2 ∧
      ‖((1 + I * (u : ℂ)) ^ ((1 : ℂ) / 2)) ^ t‖ ≤ 2 ^ t := by
  induction t with
  | zero => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | succ t ih =>
    obtain ⟨C_t, hCt0, hCt⟩ := ih
    refine ⟨2 * C_t + 1 + (t : ℝ) / 2, by positivity, fun u hu ↦ ?_⟩
    obtain ⟨h1, hs_le⟩ := norm_cpow_half_sub_linear_le hu; obtain ⟨ht_diff, _⟩ := hCt u hu
    let s : ℂ := (1 + I * (u : ℂ)) ^ ((1 : ℂ) / 2)
    let E_t : ℂ := s ^ t - (1 + I * (((t : ℝ) * u / 2 : ℝ) : ℂ))
    let E_1 : ℂ := s - (1 + I * ((u / 2 : ℝ) : ℂ))
    have hid : s ^ (t + 1) - (1 + I * ((((t + 1 : ℕ) : ℝ) * u / 2 : ℝ) : ℂ)) =
        E_t * s + (1 + I * (((t : ℝ) * u / 2 : ℝ) : ℂ)) * E_1 +
          (((t : ℝ) * u ^ 2 / 4 : ℝ) : ℂ) * (I ^ 2) := by
      dsimp [E_t, E_1]; rw [pow_succ]; push_cast; ring
    have hlin_norm : ‖(1 : ℂ) + I * (((t : ℝ) * u / 2 : ℝ) : ℂ)‖ ≤ 1 + (t : ℝ) / 4 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_mul, Nat.abs_cast, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    refine ⟨?_, by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hs_le _⟩
    rw [show ((1 + I * (u : ℂ)) ^ ((1 : ℂ) / 2)) ^ (t + 1) = s ^ (t + 1) from rfl, hid, I_sq,
      mul_neg_one]
    have hp1 := (norm_mul_le _ _).trans (mul_le_mul ht_diff hs_le (norm_nonneg _) (by positivity))
    have hp2 := (norm_mul_le _ _).trans (mul_le_mul hlin_norm h1 (norm_nonneg _) (by positivity))
    have hp3 : ‖-(((t : ℝ) * u ^ 2 / 4 : ℝ) : ℂ)‖ = (t : ℝ) * u ^ 2 / 4 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith [hp1, hp2, hp3]

private lemma norm_inv_qPochhammerInf_pow_sub_one_le (t : ℕ) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ {q : ℂ}, ‖q‖ ≤ 1 / 4 →
      ‖((TauCeti.qPochhammerInf q q)⁻¹) ^ t - 1‖ ≤ C₃ * ‖q‖ := by
  have hsumR := summable_real_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const t)
    (by norm_num : |(1 / 4 : ℝ)| < 1)
  let S_t : ℝ := ∑' n : ℕ, (weightedPartitionCount (fun _ ↦ t) n : ℝ) * (1 / 4 : ℝ) ^ n
  have hSt0 : 0 ≤ S_t := tsum_nonneg fun _ ↦ by positivity
  refine ⟨4 * S_t, by positivity, fun {q} hq ↦ ?_⟩
  have hq1 : ‖q‖ < 1 := by linarith
  let g : ℕ → ℂ := fun n ↦ (weightedPartitionCount (fun _ ↦ t) n : ℂ) * q ^ n
  have hg := summable_complex_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const t) hq1
  have hg_norm : Summable (fun n : ℕ ↦ ‖g (n + 1)‖) :=
    (summable_norm_complex_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const t) hq1)
      |>.comp_injective Nat.succ_injective
  have hsum_succ := hsumR.comp_injective Nat.succ_injective
  have hsub : ((TauCeti.qPochhammerInf q q)⁻¹) ^ t - 1 = ∑' n : ℕ, g (n + 1) := by
    rw [inv_qPochhammerInf_self_pow_eq_tsum t hq1, hg.tsum_eq_zero_add]
    simp [g, weightedPartitionCount_zero]
  have htail_le : (∑' n : ℕ,
      (weightedPartitionCount (fun _ ↦ t) (n + 1) : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) ≤ S_t := by
    have h0 : S_t = 1 + ∑' n : ℕ,
        (weightedPartitionCount (fun _ ↦ t) (n + 1) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := by
      dsimp [S_t]; rw [hsumR.tsum_eq_zero_add]; simp [weightedPartitionCount_zero]
    linarith
  rw [hsub]
  calc ‖∑' n : ℕ, g (n + 1)‖ ≤ ∑' n : ℕ, ‖g (n + 1)‖ := norm_tsum_le_tsum_norm hg_norm
    _ ≤ ∑' n : ℕ, (4 * ‖q‖) *
          ((weightedPartitionCount (fun _ ↦ t) (n + 1) : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) := by
        refine hg_norm.tsum_le_tsum (fun n ↦ ?_) (hsum_succ.mul_left _)
        dsimp [g]; rw [norm_mul, Complex.norm_natCast, norm_pow, pow_succ', pow_succ']
        have hp := pow_le_pow_left₀ (norm_nonneg q) hq n
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (norm_nonneg q))
          (Nat.cast_nonneg _)).trans_eq (by ring)
    _ = (4 * ‖q‖) *
          ∑' n : ℕ, (weightedPartitionCount (fun _ ↦ t) (n + 1) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) :=
        tsum_mul_left
    _ ≤ (4 * S_t) * ‖q‖ := by nlinarith [norm_nonneg q]

private lemma intervalIntegral_odd_eq_zero {a : ℝ} {f : ℝ → ℂ} (hodd : ∀ θ : ℝ, f (-θ) = -f θ) :
    ∫ θ in (-a)..a, f θ = 0 := by
  have h1 : (∫ θ in (-a)..a, f (-θ)) = ∫ θ in (-a)..a, f θ := by
    simp [intervalIntegral.integral_comp_neg]
  have h2 : (∫ θ in (-a)..a, f (-θ)) = -∫ θ in (-a)..a, f θ := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  exact (mul_eq_zero.mp (by rw [two_mul]; linear_combination h1.symm.trans h2 :
    (2 : ℂ) * ∫ θ in (-a)..a, f θ = 0)).resolve_left two_ne_zero

private lemma intervalIntegral_even_eq_two_mul {a : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (heven : ∀ θ : ℝ, f (-θ) = f θ) :
    ∫ θ in (-a)..a, f θ = 2 * ∫ θ in (0 : ℝ)..a, f θ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-a) 0) (hf.intervalIntegrable 0 a)]
  have hc := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a) (f := f)).symm
  rw [neg_zero] at hc; simp_rw [heven] at hc; linarith

private lemma intervalIntegral_even_pow_mul_gaussian_le (k : ℕ) {B a : ℝ} (hB : 0 < B)
    (ha : 0 < a) :
    ∫ θ in (-a)..a, θ ^ (2 * k) * Real.exp (-B * θ ^ 2) ≤
      (Real.Gamma ((((2 * k : ℕ) : ℝ) + 1) / 2) / Real.sqrt Real.pi) *
        (Real.sqrt (Real.pi / B) / B ^ k) := by
  have hev : ∫ θ in (-a)..a, θ ^ (2 * k) * Real.exp (-B * θ ^ 2) =
      2 * ∫ θ in Set.Ioc (0 : ℝ) a, θ ^ (2 * k) * Real.exp (-B * θ ^ 2) := by
    rw [intervalIntegral_even_eq_two_mul (by fun_prop) (fun θ ↦ by rw [pow_mul, pow_mul, neg_sq]),
      intervalIntegral.integral_of_le ha.le]
  have hk_gt : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
  have hint_Ioi := integrableOn_rpow_mul_exp_neg_mul_rpow hk_gt two_pos hB
  have hIoc_eq : ∫ θ in Set.Ioc (0 : ℝ) a, θ ^ (2 * k) * Real.exp (-B * θ ^ 2) =
      ∫ θ in Set.Ioc (0 : ℝ) a, θ ^ ((2 * k : ℕ) : ℝ) * Real.exp (-B * θ ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by rw [Real.rpow_natCast, Real.rpow_two]
  have hmono : ∫ θ in Set.Ioc (0 : ℝ) a, θ ^ ((2 * k : ℕ) : ℝ) * Real.exp (-B * θ ^ (2 : ℝ)) ≤
      ∫ θ in Set.Ioi (0 : ℝ), θ ^ ((2 * k : ℕ) : ℝ) * Real.exp (-B * θ ^ (2 : ℝ)) :=
    setIntegral_mono_set hint_Ioi
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ (hθ : 0 < θ); positivity)
      (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
  have hpowB : B ^ (-(((2 * k : ℕ) : ℝ) + 1) / 2) =
      (Real.sqrt (Real.pi / B) / Real.sqrt Real.pi) / B ^ k := by
    rw [show -(((2 * k : ℕ) : ℝ) + 1) / 2 = -(1 / 2 : ℝ) - (k : ℝ) by push_cast; ring,
      Real.rpow_sub hB, Real.rpow_natCast, Real.sqrt_div Real.pi_pos.le,
      Real.rpow_neg hB.le, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hB).ne']
  rw [hev, hIoc_eq]; refine (mul_le_mul_of_nonneg_left hmono two_pos.le).trans_eq ?_
  rw [_root_.integral_rpow_mul_exp_neg_mul_rpow two_pos hk_gt hB, hpowB]; ring

private lemma abs_integral_gaussian_sub_interval_le {B a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    |Real.sqrt (Real.pi / B) - ∫ θ in (-a)..a, Real.exp (-B * θ ^ 2)| ≤
      2 * Real.sqrt (Real.pi / B) * Real.exp (-(B / 2) * a ^ 2) := by
  have hev : ∫ θ in (-a)..a, Real.exp (-B * θ ^ 2) =
      2 * ∫ θ in Set.Ioc (0 : ℝ) a, Real.exp (-B * θ ^ 2) := by
    rw [intervalIntegral_even_eq_two_mul (by fun_prop) (fun θ ↦ by simp),
      intervalIntegral.integral_of_le ha.le]
  have hint := (integrable_exp_neg_mul_sq hB).integrableOn (s := Set.Ioi (0 : ℝ))
  have hunion : ∫ θ in Set.Ioi (0 : ℝ), Real.exp (-B * θ ^ 2) =
      (∫ θ in Set.Ioc (0 : ℝ) a, Real.exp (-B * θ ^ 2)) +
        ∫ θ in Set.Ioi a, Real.exp (-B * θ ^ 2) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi ha.le))]
  have hdiff_eq : Real.sqrt (Real.pi / B) - ∫ θ in (-a)..a, Real.exp (-B * θ ^ 2) =
      2 * ∫ θ in Set.Ioi a, Real.exp (-B * θ ^ 2) := by linarith [integral_gaussian_Ioi B]
  have htail_nonneg : 0 ≤ ∫ θ in Set.Ioi a, Real.exp (-B * θ ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ Real.exp_nonneg _
  have hint_half := (integrable_exp_neg_mul_sq (half_pos hB)).integrableOn (s := Set.Ioi (0 : ℝ))
  have htail_le : ∫ θ in Set.Ioi a, Real.exp (-B * θ ^ 2) ≤
      Real.exp (-(B / 2) * a ^ 2) * ∫ θ in Set.Ioi (0 : ℝ), Real.exp (-(B / 2) * θ ^ 2) := by
    calc ∫ θ in Set.Ioi a, Real.exp (-B * θ ^ 2)
        ≤ ∫ θ in Set.Ioi a, Real.exp (-(B / 2) * a ^ 2) * Real.exp (-(B / 2) * θ ^ 2) := by
          refine setIntegral_mono_on (hint.mono_set (Set.Ioi_subset_Ioi ha.le))
            ((hint_half.mono_set (Set.Ioi_subset_Ioi ha.le)).const_mul _) measurableSet_Ioi
            fun θ hθ ↦ ?_
          have hsq : a ^ 2 ≤ θ ^ 2 := by nlinarith [Set.mem_Ioi.mp hθ, ha.le]
          rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
      _ = Real.exp (-(B / 2) * a ^ 2) * ∫ θ in Set.Ioi a, Real.exp (-(B / 2) * θ ^ 2) :=
          integral_const_mul _ _
      _ ≤ Real.exp (-(B / 2) * a ^ 2) * ∫ θ in Set.Ioi (0 : ℝ), Real.exp (-(B / 2) * θ ^ 2) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_half
            (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
            (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi ha.le))) (Real.exp_nonneg _)
  have hsqrt2 : Real.sqrt (Real.pi / (B / 2)) ≤ 2 * Real.sqrt (Real.pi / B) := by
    rw [show Real.pi / (B / 2) = 2 * (Real.pi / B) by ring, Real.sqrt_mul two_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq two_pos.le]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [hdiff_eq, abs_of_nonneg (by positivity)]
  calc 2 * ∫ θ in Set.Ioi a, Real.exp (-B * θ ^ 2)
      ≤ Real.sqrt (Real.pi / (B / 2)) * Real.exp (-(B / 2) * a ^ 2) :=
        (mul_le_mul_of_nonneg_left (htail_le.trans_eq (by rw [integral_gaussian_Ioi]))
          two_pos.le).trans_eq (by ring)
    _ ≤ 2 * Real.sqrt (Real.pi / B) * Real.exp (-(B / 2) * a ^ 2) :=
        mul_le_mul_of_nonneg_right hsqrt2 (Real.exp_nonneg _)

private lemma saddle_prefactor_eq_coloredPartitionMainTerm {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    (2 * Real.pi)⁻¹ * ((saddleRho t m / (2 * Real.pi)) ^ ((t : ℝ) / 2) *
        Real.exp (2 * ((m : ℝ) * saddleRho t m))) *
        Real.sqrt (Real.pi / ((m : ℝ) / saddleRho t m)) = coloredPartitionMainTerm t m := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht; have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let ρ : ℝ := saddleRho t m; have hρ : 0 < ρ := saddleRho_pos ht hm
  let X : ℝ := (2 * Real.pi)⁻¹ * (ρ / (2 * Real.pi)) ^ ((t : ℝ) / 2) *
    Real.sqrt (Real.pi / ((m : ℝ) / ρ))
  let Y : ℝ := (t : ℝ) ^ (((t : ℝ) + 1) / 4) /
    ((2 : ℝ) ^ ((3 * (t : ℝ) + 5) / 4) * (3 : ℝ) ^ (((t : ℝ) + 1) / 4) *
      (m : ℝ) ^ (((t : ℝ) + 3) / 4))
  suffices hXY : X = Y by
    rw [coloredPartitionMainTerm_def, two_mul_saddleRho_eq hm]
    calc _ = X * Real.exp (Real.pi * Real.sqrt (2 * (t : ℝ) * (m : ℝ) / 3)) := by dsimp [X]; ring
      _ = Y * Real.exp (Real.pi * Real.sqrt (2 * (t : ℝ) * (m : ℝ) / 3)) := by rw [hXY]
  refine (pow_left_inj₀ (by dsimp [X]; positivity) (by dsimp [Y]; positivity)
    (by norm_num : 4 ≠ 0)).mp ?_
  have hρ2 : ρ ^ 2 = Real.pi ^ 2 * (t : ℝ) / (6 * (m : ℝ)) := by
    dsimp [ρ, saddleRho]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hX1 : (((ρ / (2 * Real.pi)) ^ ((t : ℝ) / 2))) ^ 4 =
      (t : ℝ) ^ t / ((24 : ℝ) ^ t * (m : ℝ) ^ t) := by
    have hρ_div_sq : (ρ / (2 * Real.pi)) ^ 2 = (t : ℝ) / (24 * (m : ℝ)) := by
      rw [div_pow, hρ2]; field_simp [Real.pi_pos.ne', hm0.ne']; ring
    rw [← Real.rpow_mul_natCast (by positivity),
      show ((t : ℝ) / 2) * (4 : ℕ) = ((2 * t : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, hρ_div_sq, div_pow, mul_pow]
  have hX2 : ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ((m : ℝ) / ρ))) ^ 4 =
      (t : ℝ) / (96 * (m : ℝ) ^ 3) := by
    have hsq1 : ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ((m : ℝ) / ρ))) ^ 2 =
        ρ / (4 * Real.pi * (m : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_pos.ne', hm0.ne', hρ.ne']; ring
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq1, div_pow, hρ2]
    field_simp [Real.pi_pos.ne', hm0.ne']; ring
  have hr4 : ∀ {a : ℝ} (ha : 0 ≤ a) (k : ℕ), (a ^ ((k : ℝ) / 4)) ^ 4 = a ^ k := fun ha k ↦ by
    rw [← Real.rpow_mul_natCast ha, show ((k : ℝ) / 4) * (4 : ℕ) = (k : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hY4 : Y ^ 4 = ((t : ℝ) ^ (t + 1)) /
      ((2 : ℝ) ^ (3 * t + 5) * (3 : ℝ) ^ (t + 1) * (m : ℝ) ^ (t + 3)) := by
    dsimp [Y]; rw [div_pow, mul_pow, mul_pow,
      show (t : ℝ) + 1 = ((t + 1 : ℕ) : ℝ) by push_cast; rfl,
      show 3 * (t : ℝ) + 5 = ((3 * t + 5 : ℕ) : ℝ) by push_cast; rfl,
      show (t : ℝ) + 3 = ((t + 3 : ℕ) : ℝ) by push_cast; rfl,
      hr4 ht0.le (t + 1), hr4 two_pos.le (3 * t + 5), hr4 (by norm_num) (t + 1), hr4 hm0.le (t + 3)]
  have h24 : (2 : ℝ) ^ (3 * t + 5) * (3 : ℝ) ^ (t + 1) = 96 * (24 : ℝ) ^ t := by
    calc (2 : ℝ) ^ (3 * t + 5) * (3 : ℝ) ^ (t + 1) = 96 * ((2 : ℝ) ^ 3 * 3) ^ t := by
          rw [pow_add, pow_mul, pow_add, mul_pow]; ring
      _ = 96 * (24 : ℝ) ^ t := by norm_num
  rw [show X ^ 4 = (((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ((m : ℝ) / ρ))) ^ 4) *
      (((ρ / (2 * Real.pi)) ^ ((t : ℝ) / 2)) ^ 4) by dsimp [X]; ring,
    hX2, hX1, hY4, h24, pow_add, pow_one, pow_add]
  field_simp [hm0.ne']

private noncomputable def majorArcFactor (t m : ℕ) (ρ θ : ℝ) : ℂ :=
  let z : ℂ := (ρ : ℂ) + I * (θ : ℂ)
  (((1 + I * ((θ / ρ : ℝ) : ℂ)) ^ ((1 : ℂ) / 2)) ^ t) * cexp (-(t : ℂ) * z / 24) *
    cexp (I * (m : ℂ) * (θ : ℂ) ^ 3 / ((ρ : ℂ) * z)) *
    (((TauCeti.qPochhammerInf (cexp (-4 * (Real.pi : ℂ) ^ 2 / z))
      (cexp (-4 * (Real.pi : ℂ) ^ 2 / z)))⁻¹) ^ t)

private noncomputable def majorArcOdd (t m : ℕ) (ρ θ : ℝ) : ℝ :=
  (t : ℝ) * θ / (2 * ρ) + (m : ℝ) * θ ^ 3 / ρ ^ 2

private noncomputable def majorArcRem (t m : ℕ) (ρ θ : ℝ) : ℂ :=
  majorArcFactor t m ρ θ - 1 - I * (majorArcOdd t m ρ θ : ℂ)

private lemma coloredIntegrand_majorArc_eq {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) (θ : ℝ) :
    coloredIntegrand t m (saddleRho t m) θ =
      (((saddleRho t m / (2 * Real.pi)) ^ ((t : ℝ) / 2) *
          Real.exp (2 * ((m : ℝ) * saddleRho t m)) : ℝ) : ℂ) *
        ((Real.exp (-((m : ℝ) / saddleRho t m) * θ ^ 2) : ℂ) *
          majorArcFactor t m (saddleRho t m) θ) := by
  let ρ : ℝ := saddleRho t m; have hρ : 0 < ρ := saddleRho_pos ht hm
  let z : ℂ := (ρ : ℂ) + I * (θ : ℂ); have hz_re : 0 < z.re := by simpa [z] using hρ
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_re
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hcpow : ((z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)) ^ t =
      (((ρ / (2 * Real.pi)) ^ ((t : ℝ) / 2) : ℝ) : ℂ) *
        (((1 + I * ((θ / ρ : ℝ) : ℂ)) ^ ((1 : ℂ) / 2)) ^ t) := by
    have hsplit : z / (2 * (Real.pi : ℂ)) =
        ((ρ / (2 * Real.pi) : ℝ) : ℂ) * (1 + I * ((θ / ρ : ℝ) : ℂ)) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      dsimp [z]; push_cast; field_simp [hpi, hρC]
    have hreal_pow : (((ρ / (2 * Real.pi) : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) ^ t =
        (((ρ / (2 * Real.pi)) ^ ((t : ℝ) / 2) : ℝ) : ℂ) := by
      rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_pow,
        ← Real.rpow_mul_natCast (by positivity), show (1 / 2 : ℝ) * (t : ℕ) = (t : ℝ) / 2 by ring]
    rw [hsplit, TauCeti.ofReal_mul_cpow (by positivity), mul_pow, hreal_pow]
  have hexp_arg : (m : ℂ) * z + (t : ℂ) * ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24) =
      ((2 * ((m : ℝ) * ρ) : ℝ) : ℂ) + ((-((m : ℝ) / ρ) * θ ^ 2 : ℝ) : ℂ) +
        (-(t : ℂ) * z / 24) + I * (m : ℂ) * (θ : ℂ) ^ 3 / ((ρ : ℂ) * z) := by
    have h6m : (t : ℂ) * (Real.pi : ℂ) ^ 2 = 6 * (m : ℂ) * (ρ : ℂ) ^ 2 := by
      exact_mod_cast (by linarith [six_mul_saddleRho_sq hm (t := t)] :
        (t : ℝ) * Real.pi ^ 2 = 6 * (m : ℝ) * ρ ^ 2)
    push_cast; apply mul_left_cancel₀ (mul_ne_zero hρC hz0)
    calc (ρ : ℂ) * z * ((m : ℂ) * z + (t : ℂ) * ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24))
        = (m : ℂ) * (ρ : ℂ) * z ^ 2 + (ρ : ℂ) * ((t : ℂ) * (Real.pi : ℂ) ^ 2) / 6 -
            (t : ℂ) * (ρ : ℂ) * z ^ 2 / 24 := by field_simp [hz0]; ring
      _ = (m : ℂ) * (ρ : ℂ) * (2 * (ρ : ℂ) ^ 2 + 2 * I * (ρ : ℂ) * (θ : ℂ) - (θ : ℂ) ^ 2) -
            (t : ℂ) * (ρ : ℂ) * z ^ 2 / 24 := by
          rw [h6m]; dsimp [z]; linear_combination (m : ℂ) * (ρ : ℂ) * (θ : ℂ) ^ 2 * I_sq
      _ = (ρ : ℂ) * ((ρ : ℂ) + I * (θ : ℂ)) *
            (2 * ((m : ℂ) * (ρ : ℂ)) + -((m : ℂ) / (ρ : ℂ)) * (θ : ℂ) ^ 2) -
            (t : ℂ) * (ρ : ℂ) * z ^ 2 / 24 + I * (m : ℂ) * (θ : ℂ) ^ 3 := by field_simp [hρC]; ring
      _ = _ := by
          have hz_def : (ρ : ℂ) + I * (θ : ℂ) = z := rfl
          rw [hz_def]; field_simp [hρC, hz0]; ring
  rw [coloredIntegrand, show saddleRho t m = ρ from rfl,
    QSeries.inv_qPochhammerInf_cexp_neg_eq hz_re, mul_pow, mul_pow, ← Complex.exp_nat_mul, hcpow]
  calc _ = (((ρ / (2 * Real.pi)) ^ ((t : ℝ) / 2) : ℝ) : ℂ) *
            cexp ((m : ℂ) * z + (t : ℂ) * ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24)) *
            ((((1 + I * ((θ / ρ : ℝ) : ℂ)) ^ ((1 : ℂ) / 2)) ^ t) *
              (((TauCeti.qPochhammerInf (cexp (-4 * (Real.pi : ℂ) ^ 2 / z))
                (cexp (-4 * (Real.pi : ℂ) ^ 2 / z)))⁻¹) ^ t)) := by rw [Complex.exp_add]; ring
    _ = _ := by
          rw [hexp_arg, Complex.exp_add, Complex.exp_add, Complex.exp_add,
            ← Complex.ofReal_exp, ← Complex.ofReal_exp]
          dsimp [majorArcFactor, z]; push_cast; ring

private lemma norm_cexp_neg_four_pi_sq_div_le {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) {θ : ℝ}
    (hθ : |θ| ≤ saddleRho t m / 2) :
    ‖cexp (-4 * (Real.pi : ℂ) ^ 2 / ((saddleRho t m : ℂ) + I * (θ : ℂ)))‖ ≤
      Real.exp (-(Real.pi * Real.sqrt 6 / Real.sqrt t) * (m : ℝ) ^ (1 / 2 : ℝ)) := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht; have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let ρ : ℝ := saddleRho t m; have hρ : 0 < ρ := saddleRho_pos ht hm
  have hre : (-4 * (Real.pi : ℂ) ^ 2 / ((ρ : ℂ) + I * (θ : ℂ))).re =
      -4 * Real.pi ^ 2 * ρ / (ρ ^ 2 + θ ^ 2) := by
    rw [show (-4 * (Real.pi : ℂ) ^ 2) = ((-4 * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show ((ρ : ℂ) + I * (θ : ℂ)) = (ρ : ℂ) + (θ : ℂ) * I by ring,
      Complex.div_re, Complex.normSq_add_mul_I]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have hθ2 : θ ^ 2 ≤ 3 * ρ ^ 2 := by
    have hsq : θ ^ 2 ≤ (ρ / 2) ^ 2 := by
      rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg θ) hθ 2
    nlinarith
  have h1 : -4 * Real.pi ^ 2 * ρ / (ρ ^ 2 + θ ^ 2) ≤ -Real.pi ^ 2 / ρ := by
    rw [div_le_div_iff₀ (by positivity) hρ]
    have hm4 := mul_le_mul_of_nonneg_left (by linarith : ρ ^ 2 + θ ^ 2 ≤ 4 * ρ ^ 2)
      (sq_nonneg Real.pi)
    linarith
  have h2 : -Real.pi ^ 2 / ρ =
      -(Real.pi * Real.sqrt 6 / Real.sqrt t) * (m : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [ρ, saddleRho]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]
    have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
    have : 0 < Real.sqrt 6 := by positivity
    field_simp [Real.pi_pos.ne']
  rw [Complex.norm_exp, show saddleRho t m = ρ from rfl, hre]
  exact Real.exp_le_exp.mpr (h1.trans_eq h2)

private lemma norm_cexp_cubic_bounds {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) {θ : ℝ}
    (hθ : |θ| ≤ majorCutoff m) :
    let ρ : ℝ := saddleRho t m
    let w : ℂ := I * (m : ℂ) * (θ : ℂ) ^ 3 / ((ρ : ℂ) * ((ρ : ℂ) + I * (θ : ℂ)))
    ‖cexp w‖ ≤ Real.exp 1 ∧
      ‖cexp w - (1 + I * (((m : ℝ) * θ ^ 3 / ρ ^ 2 : ℝ) : ℂ))‖ ≤
        (m : ℝ) / ρ ^ 3 * θ ^ 4 + (m : ℝ) ^ 2 / ρ ^ 4 * θ ^ 6 := by
  intro ρ w
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hρ : 0 < ρ := saddleRho_pos ht hm
  let z : ℂ := (ρ : ℂ) + I * (θ : ℂ)
  have hρ_le_z : ρ ≤ ‖z‖ := by simpa [z] using Complex.re_le_norm z
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hρ.trans_le hρ_le_z).ne'
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hm_θ3 : (m : ℝ) * |θ| ^ 3 / ρ ^ 2 ≤ 1 := by
    have hθ3 : |θ| ^ 3 ≤ ((m : ℝ) ^ 2)⁻¹ := by
      refine (pow_le_pow_left₀ (abs_nonneg θ) hθ 3).trans_eq ?_
      rw [majorCutoff, ← Real.rpow_mul_natCast hm0.le,
        show -(2 / 3 : ℝ) * (3 : ℕ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hm0.le, Real.rpow_natCast]
    have hpi6 : (6 : ℝ) ≤ Real.pi ^ 2 * (t : ℝ) := by
      nlinarith [Real.pi_gt_three, Nat.one_le_cast (α := ℝ).mpr ht]
    calc (m : ℝ) * |θ| ^ 3 / ρ ^ 2 ≤ (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ / ρ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ3 hm0.le) (by positivity)
      _ = 6 / (6 * (m : ℝ) * ρ ^ 2) := by field_simp [hm0.ne', hρ.ne']
      _ = 6 / (Real.pi ^ 2 * (t : ℝ)) := by rw [six_mul_saddleRho_sq hm]
      _ ≤ 1 := div_le_one_of_le₀ hpi6 (by positivity)
  have hw_norm_le : ‖w‖ ≤ (m : ℝ) * |θ| ^ 3 / ρ ^ 2 := by
    dsimp [w]; rw [norm_div, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_natCast, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left hρ_le_z hρ.le)
  have hw_le1 : ‖w‖ ≤ 1 := hw_norm_le.trans hm_θ3
  refine ⟨by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hw_le1),
    ?_⟩
  have hw_sq : ‖w‖ ^ 2 ≤ (m : ℝ) ^ 2 / ρ ^ 4 * θ ^ 6 := by
    refine (pow_le_pow_left₀ (norm_nonneg w) hw_norm_le 2).trans_eq ?_
    have h6 : (|θ| ^ 3) ^ 2 = θ ^ 6 := by
      rw [show (|θ| ^ 3) ^ 2 = (|θ| ^ 2) ^ 3 by ring, sq_abs]; ring
    rw [div_pow, mul_pow, h6]; ring
  have hw_sub : ‖w - I * (((m : ℝ) * θ ^ 3 / ρ ^ 2 : ℝ) : ℂ)‖ ≤ (m : ℝ) / ρ ^ 3 * θ ^ 4 := by
    have hw_id : w - I * (((m : ℝ) * θ ^ 3 / ρ ^ 2 : ℝ) : ℂ) =
        (m : ℂ) * (θ : ℂ) ^ 4 / ((ρ : ℂ) ^ 2 * z) := by
      dsimp [w]; push_cast; apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hρC) hz0)
      calc (ρ : ℂ) ^ 2 * z * (I * (m : ℂ) * (θ : ℂ) ^ 3 / ((ρ : ℂ) * z) -
              I * ((m : ℂ) * (θ : ℂ) ^ 3 / (ρ : ℂ) ^ 2))
          = I * (m : ℂ) * (θ : ℂ) ^ 3 * (ρ : ℂ) -
              I * (m : ℂ) * (θ : ℂ) ^ 3 * ((ρ : ℂ) + I * (θ : ℂ)) := by
            have hz_eq : (ρ : ℂ) + I * (θ : ℂ) = z := rfl; rw [hz_eq]; field_simp [hρC, hz0]
        _ = (m : ℂ) * (θ : ℂ) ^ 4 := by linear_combination -(m : ℂ) * (θ : ℂ) ^ 4 * I_sq
        _ = _ := by field_simp [hρC, hz0]
    have h4 : |θ| ^ 4 = θ ^ 4 := by rw [show |θ| ^ 4 = (|θ| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [hw_id, norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, h4, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [show ρ ^ 3 = ρ ^ 2 * ρ by ring]; exact mul_le_mul_of_nonneg_left hρ_le_z (by positivity)
  have hexp_b := Complex.exp_bound_sq 0 w hw_le1
  simp only [zero_add, Complex.exp_zero, smul_eq_mul, mul_one, norm_one, one_mul] at hexp_b
  rw [show cexp w - (1 + I * (((m : ℝ) * θ ^ 3 / ρ ^ 2 : ℝ) : ℂ)) =
    (cexp w - 1 - w) + (w - I * (((m : ℝ) * θ ^ 3 / ρ ^ 2 : ℝ) : ℂ)) by ring]
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_majorArcRem_le {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) {C₁ C₃ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ u : ℝ, |u| ≤ 1 / 2 →
      ‖((1 + I * (u : ℂ)) ^ ((1 : ℂ) / 2)) ^ t - (1 + I * (((t : ℝ) * u / 2 : ℝ) : ℂ))‖ ≤
        C₁ * u ^ 2 ∧ ‖((1 + I * (u : ℂ)) ^ ((1 : ℂ) / 2)) ^ t‖ ≤ 2 ^ t)
    (hC₃0 : 0 ≤ C₃)
    (hC₃ : ∀ {q : ℂ}, ‖q‖ ≤ 1 / 4 → ‖((TauCeti.qPochhammerInf q q)⁻¹) ^ t - 1‖ ≤ C₃ * ‖q‖)
    (hsmall : majorCutoff m / saddleRho t m ≤ 1 / 2)
    (hρ_small : (t : ℝ) * saddleRho t m / 12 ≤ 1)
    (hq2_quarter : Real.exp (-(Real.pi * Real.sqrt 6 / Real.sqrt t) * (m : ℝ) ^ (1 / 2 : ℝ)) ≤
      1 / 4) {θ : ℝ} (hθ : |θ| ≤ majorCutoff m) :
    ‖majorArcRem t m (saddleRho t m) θ‖ ≤
      (2 ^ t * Real.exp 1 * ((t : ℝ) / 6 + C₃)) * (saddleRho t m +
          Real.exp (-(Real.pi * Real.sqrt 6 / Real.sqrt t) * (m : ℝ) ^ (1 / 2 : ℝ))) +
        (C₁ * Real.exp 1) * (θ ^ 2 / (saddleRho t m) ^ 2) +
        (2 + (t : ℝ)) * ((m : ℝ) / (saddleRho t m) ^ 3 * θ ^ 4) +
        (2 + (t : ℝ)) * ((m : ℝ) ^ 2 / (saddleRho t m) ^ 4 * θ ^ 6) := by
  let ρ : ℝ := saddleRho t m; have hρ : 0 < ρ := saddleRho_pos ht hm
  let c_q : ℝ := Real.pi * Real.sqrt 6 / Real.sqrt t
  have hθ_div_ρ : |θ / ρ| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hρ]; exact (div_le_div_of_nonneg_right hθ hρ.le).trans hsmall
  have hθ_half : |θ| ≤ ρ / 2 := by
    have h1 : |θ| / ρ ≤ 1 / 2 := by rwa [← abs_of_pos hρ, ← abs_div]
    exact ((div_le_iff₀ hρ).mp h1).trans_eq (by ring)
  let z : ℂ := (ρ : ℂ) + I * (θ : ℂ); let w : ℂ := I * (m : ℂ) * (θ : ℂ) ^ 3 / ((ρ : ℂ) * z)
  obtain ⟨hcexp_w_norm, hE2_le⟩ := norm_cexp_cubic_bounds ht hm hθ
  let g₁ : ℂ := ((1 + I * ((θ / ρ : ℝ) : ℂ)) ^ ((1 : ℂ) / 2)) ^ t
  let L₁ : ℝ := (t : ℝ) * θ / (2 * ρ); let L₂ : ℝ := (m : ℝ) * θ ^ 3 / ρ ^ 2
  let E_1 : ℂ := g₁ - (1 + I * (L₁ : ℂ)); let E_2 : ℂ := cexp w - (1 + I * (L₂ : ℂ))
  obtain ⟨hE1_raw, hg₁_norm⟩ := hC₁ (θ / ρ) hθ_div_ρ
  have hE1_le : ‖E_1‖ ≤ C₁ * (θ ^ 2 / ρ ^ 2) := by
    dsimp [E_1, g₁, L₁]
    rw [show (t : ℝ) * θ / (2 * ρ) = (t : ℝ) * (θ / ρ) / 2 by ring, ← div_pow]; exact hE1_raw
  have h1L1_norm : ‖(1 : ℂ) + I * (L₁ : ℂ)‖ ≤ 1 + (t : ℝ) / 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hL1 : |L₁| ≤ (t : ℝ) / 4 := by
      dsimp [L₁]; rw [show (t : ℝ) * θ / (2 * ρ) = (t : ℝ) * (θ / ρ) / 2 by ring,
        abs_div, abs_mul, Nat.abs_cast, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    linarith
  have hg1_ew_diff : ‖g₁ * cexp w - (1 + I * (majorArcOdd t m ρ θ : ℂ))‖ ≤
      (C₁ * Real.exp 1) * (θ ^ 2 / ρ ^ 2) + (2 + (t : ℝ)) * ((m : ℝ) / ρ ^ 3 * θ ^ 4) +
        (2 + (t : ℝ)) * ((m : ℝ) ^ 2 / ρ ^ 4 * θ ^ 6) := by
    have hid : g₁ * cexp w - (1 + I * (majorArcOdd t m ρ θ : ℂ)) =
        E_1 * cexp w + (1 + I * (L₁ : ℂ)) * E_2 + (((L₁ * L₂ : ℝ) : ℂ)) * (I ^ 2) := by
      dsimp [majorArcOdd, E_1, E_2, L₁, L₂]; push_cast; ring
    rw [hid, I_sq, mul_neg_one]
    have hp1 : ‖E_1 * cexp w‖ ≤ (C₁ * Real.exp 1) * (θ ^ 2 / ρ ^ 2) := (norm_mul_le _ _).trans
      ((mul_le_mul hE1_le hcexp_w_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hp2 : ‖(1 + I * (L₁ : ℂ)) * E_2‖ ≤
        (1 + (t : ℝ) / 4) * ((m : ℝ) / ρ ^ 3 * θ ^ 4 + (m : ℝ) ^ 2 / ρ ^ 4 * θ ^ 6) :=
      (norm_mul_le _ _).trans (mul_le_mul h1L1_norm hE2_le (norm_nonneg _) (by positivity))
    have hp3 : ‖-(((L₁ * L₂ : ℝ) : ℂ))‖ = ((t : ℝ) / 2) * ((m : ℝ) / ρ ^ 3 * θ ^ 4) := by
      rw [norm_neg, Complex.norm_real, show L₁ * L₂ = ((t : ℝ) / 2) * ((m : ℝ) / ρ ^ 3 * θ ^ 4) by
        dsimp [L₁, L₂]; ring, Real.norm_of_nonneg (by positivity)]
    have : 0 ≤ (m : ℝ) / ρ ^ 3 * θ ^ 4 := by positivity
    have : 0 ≤ (m : ℝ) ^ 2 / ρ ^ 4 * θ ^ 6 := by positivity
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    nlinarith [hp1, hp2, hp3]
  let u : ℂ := -(t : ℂ) * z / 24; let e_z : ℂ := cexp u
  have hu_norm : ‖u‖ ≤ (t : ℝ) * ρ / 12 := by
    have hz_le : ‖z‖ ≤ 2 * ρ := (norm_add_le _ _).trans <| by
      rw [Complex.norm_real, Real.norm_of_nonneg hρ.le, norm_mul, norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]; linarith
    dsimp [u]; rw [norm_div, norm_mul, norm_neg, Complex.norm_natCast,
      show (24 : ℂ) = ((24 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hu_le1 : ‖u‖ ≤ 1 := hu_norm.trans hρ_small
  have hez_sub : ‖e_z - 1‖ ≤ (t : ℝ) / 6 * ρ := by
    have hexp_u := Complex.exp_bound_sq 0 u hu_le1
    simp only [zero_add, Complex.exp_zero, smul_eq_mul, mul_one, norm_one, one_mul] at hexp_u
    have hu_sq : ‖u‖ ^ 2 ≤ ‖u‖ := by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg u) hu_le1
    rw [show e_z - 1 = (cexp u - 1 - u) + u by dsimp [e_z]; ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hez_norm : ‖e_z‖ ≤ 1 := by
    have hu_re : u.re = -(t : ℝ) * ρ / 24 := by
      rw [show u = ((-(t : ℝ) * ρ / 24 : ℝ) : ℂ) + I * ((-(t : ℝ) * θ / 24 : ℝ) : ℂ) by
        dsimp [u, z]; push_cast; ring]; simp
    dsimp [e_z]; rw [Complex.norm_exp, hu_re, Real.exp_le_one_iff]
    have : 0 ≤ (t : ℝ) * ρ / 24 := by positivity
    linarith
  let q₂ : ℂ := cexp (-4 * (Real.pi : ℂ) ^ 2 / z)
  have hq₂_le : ‖q₂‖ ≤ Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ)) :=
    norm_cexp_neg_four_pi_sq_div_le ht hm hθ_half
  let g₃ : ℂ := ((TauCeti.qPochhammerInf q₂ q₂)⁻¹) ^ t
  have hg₃_sub : ‖g₃ - 1‖ ≤ C₃ * Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ)) :=
    (hC₃ (hq₂_le.trans hq2_quarter)).trans (mul_le_mul_of_nonneg_left hq₂_le hC₃0)
  have hRH_split : majorArcRem t m ρ θ =
      (g₁ * cexp w - (1 + I * (majorArcOdd t m ρ θ : ℂ))) +
        (g₁ * cexp w) * ((e_z - 1) + e_z * (g₃ - 1)) := by
    dsimp [majorArcRem, majorArcFactor, g₁, e_z, u, w, g₃, q₂, z]; ring
  have htail_part : ‖(g₁ * cexp w) * ((e_z - 1) + e_z * (g₃ - 1))‖ ≤
      (2 ^ t * Real.exp 1 * ((t : ℝ) / 6 + C₃)) *
        (ρ + Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ))) := by
    have hg1w : ‖g₁ * cexp w‖ ≤ 2 ^ t * Real.exp 1 :=
      (norm_mul_le _ _).trans (mul_le_mul hg₁_norm hcexp_w_norm (norm_nonneg _) (by positivity))
    have he_g3 : ‖(e_z - 1) + e_z * (g₃ - 1)‖ ≤
        ((t : ℝ) / 6 + C₃) * (ρ + Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ))) := by
      have hm_prod := (norm_mul_le _ _).trans
        ((mul_le_mul hez_norm hg₃_sub (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have h1 := (norm_add_le _ _).trans (add_le_add hez_sub hm_prod)
      have : 0 ≤ C₃ * ρ := mul_nonneg hC₃0 hρ.le
      have : 0 ≤ (t : ℝ) / 6 * Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ)) := by positivity
      linarith
    exact ((norm_mul_le _ _).trans
      (mul_le_mul hg1w he_g3 (norm_nonneg _) (by positivity))).trans_eq (by ring)
  rw [show saddleRho t m = ρ from rfl, hRH_split]
  exact (norm_add_le _ _).trans (by linarith [hg1_ew_diff, htail_part])

private lemma tendsto_majorCutoff_div_saddleRho {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun m : ℕ ↦ majorCutoff m / saddleRho t m) atTop (𝓝 0) := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have heq : (fun m : ℕ ↦ (Real.sqrt 6 / (Real.pi * Real.sqrt t)) * (m : ℝ) ^ (-(1 / 6 : ℝ)))
      =ᶠ[atTop] (fun m : ℕ ↦ majorCutoff m / saddleRho t m) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0; have : (0 : ℝ) < Real.sqrt 6 := by positivity
    have hpow : (m : ℝ) ^ (-(2 / 3 : ℝ)) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_add hm0]; norm_num
    dsimp [majorCutoff, saddleRho]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (m : ℝ),
      ← hpow]
    field_simp [Real.pi_pos.ne']
  exact Tendsto.congr' heq (by simpa [mul_zero] using
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop).const_mul (Real.sqrt 6 / (Real.pi * Real.sqrt t)))

private lemma saddleRho_scaling_identities {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    saddleRho t m = (Real.pi * Real.sqrt t / Real.sqrt 6) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    1 / ((m : ℝ) * saddleRho t m) =
      (Real.sqrt 6 / (Real.pi * Real.sqrt t)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    -(((m : ℝ) / saddleRho t m) / 2) * (majorCutoff m) ^ 2 =
      -(Real.sqrt 6 / (2 * Real.pi * Real.sqrt t)) * (m : ℝ) ^ (1 / 6 : ℝ) := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht; have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0; have : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have : (0 : ℝ) < Real.sqrt 6 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · dsimp [saddleRho]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.rpow_neg hm0.le, ← Real.sqrt_eq_rpow]; ring
  · dsimp [saddleRho]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.rpow_neg hm0.le, ← Real.sqrt_eq_rpow]
    field_simp [Real.pi_pos.ne']; rw [Real.sq_sqrt hm0.le]
  · dsimp [saddleRho, majorCutoff]
    have hθ0_sq : ((m : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 = (m : ℝ) ^ (-(4 / 3 : ℝ)) := by
      rw [sq, ← Real.rpow_add hm0]; norm_num
    have hm_rpow : (m : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-(4 / 3 : ℝ)) =
        (m : ℝ) ^ (1 / 6 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (m : ℝ)]; rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]; norm_num
    rw [hθ0_sq, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow (m : ℝ)]
    calc _ = -(Real.sqrt 6 / (2 * Real.pi * Real.sqrt t)) *
              ((m : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-(4 / 3 : ℝ))) := by
            field_simp [Real.pi_pos.ne']
      _ = _ := by rw [hm_rpow]

private lemma isBigO_majorArc_integral_sub {t : ℕ} (ht : 1 ≤ t) :
    (fun m : ℕ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      (∫ θ in (-majorCutoff m)..(majorCutoff m), coloredIntegrand t m (saddleRho t m) θ) -
      (coloredPartitionMainTerm t m : ℂ)) =O[atTop]
    (fun m : ℕ ↦ coloredPartitionMainTerm t m * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  obtain ⟨C₁, hC₁0, hC₁⟩ := norm_cpow_half_pow_sub_linear_le t
  obtain ⟨C₃, hC₃0, hC₃⟩ := norm_inv_qPochhammerInf_pow_sub_one_le t
  have hev_small : ∀ᶠ m : ℕ in atTop, majorCutoff m / saddleRho t m ≤ 1 / 2 :=
    (tendsto_majorCutoff_div_saddleRho ht).eventually (Iic_mem_nhds (by norm_num))
  have hev_ρ_small : ∀ᶠ m : ℕ in atTop, (t : ℝ) * saddleRho t m / 12 ≤ 1 := by
    have hρ0 := (tendsto_saddleRho_nhdsGT_zero ht).mono_right nhdsWithin_le_nhds
    exact (show Tendsto (fun m : ℕ ↦ (t : ℝ) * saddleRho t m / 12) atTop (𝓝 0) by
      simpa using (hρ0.const_mul (t : ℝ)).div_const 12).eventually (Iic_mem_nhds one_pos)
  let c_q : ℝ := Real.pi * Real.sqrt 6 / Real.sqrt t; have hcq_pos : 0 < c_q := by positivity
  have hev_q2_decay : ∀ᶠ m : ℕ in atTop,
      Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ)) ≤ min (1 / 4) ((m : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have ho1 := (TauCeti.isLittleO_exp_neg_mul_rpow_rpow_atTop hcq_pos
      (by norm_num : (0 : ℝ) < 1 / 2) 0).comp_tendsto tendsto_natCast_atTop_atTop
    have ho2 := (TauCeti.isLittleO_exp_neg_mul_rpow_rpow_atTop hcq_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (-(1 / 2 : ℝ))).comp_tendsto tendsto_natCast_atTop_atTop
    filter_upwards [ho1.bound (by norm_num : (0 : ℝ) < 1 / 4), ho2.bound one_pos] with m hm1 hm2
    refine le_min (by simpa [Real.norm_of_nonneg (Real.exp_nonneg _)] using hm1) ?_
    simpa [one_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)] using hm2
  let c_tail : ℝ := Real.sqrt 6 / (2 * Real.pi * Real.sqrt t)
  have hctail_pos : 0 < c_tail := by positivity
  have hev_gauss_tail : ∀ᶠ m : ℕ in atTop,
      Real.exp (-c_tail * (m : ℝ) ^ (1 / 6 : ℝ)) ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have ho := (TauCeti.isLittleO_exp_neg_mul_rpow_rpow_atTop hctail_pos
      (by norm_num : (0 : ℝ) < 1 / 6) (-(1 / 2 : ℝ))).comp_tendsto tendsto_natCast_atTop_atTop
    filter_upwards [ho.bound one_pos] with m hm
    simpa [one_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)] using hm
  let G : ℕ → ℝ := fun k ↦ Real.Gamma ((((2 * k : ℕ) : ℝ) + 1) / 2) / Real.sqrt Real.pi
  let K_rem : ℝ := 2 ^ t * Real.exp 1 * ((t : ℝ) / 6 + C₃); let K2 : ℝ := C₁ * Real.exp 1
  let K4 : ℝ := 2 + (t : ℝ); let κ_inv : ℝ := Real.sqrt 6 / (Real.pi * Real.sqrt t)
  let C_tot : ℝ := 2 + G 0 * K_rem * ((Real.pi * Real.sqrt t / Real.sqrt 6) + 1) +
    (G 1 * K2 + G 2 * K4 + G 3 * K4) * κ_inv
  have hG0 : 0 ≤ G 0 := by
    dsimp [G]
    have : 0 < Real.Gamma ((((2 * 0 : ℕ) : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  refine Asymptotics.IsBigO.of_bound C_tot ?_
  filter_upwards [eventually_ge_atTop 1, hev_small, hev_ρ_small, hev_q2_decay,
    hev_gauss_tail] with m hm hsmall hρ_sm hq2_dec hgtail
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let ρ : ℝ := saddleRho t m; have hρ : 0 < ρ := saddleRho_pos ht hm
  let θ₀ : ℝ := majorCutoff m; have hθ₀ : 0 < θ₀ := majorCutoff_pos hm
  let B : ℝ := (m : ℝ) / ρ; have hB : 0 < B := div_pos hm0 hρ
  let A₀ : ℝ := (ρ / (2 * Real.pi)) ^ ((t : ℝ) / 2) * Real.exp (2 * ((m : ℝ) * ρ))
  have hA₀ : 0 < A₀ := by positivity
  have hint_eq : ∀ θ : ℝ, coloredIntegrand t m ρ θ =
      (A₀ : ℂ) * ((Real.exp (-B * θ ^ 2) : ℂ) * majorArcFactor t m ρ θ) :=
    coloredIntegrand_majorArc_eq ht hm
  have hcont_gauss : Continuous (fun θ : ℝ ↦ (Real.exp (-B * θ ^ 2) : ℂ)) := by fun_prop
  have hcont_gauss_H : Continuous (fun θ : ℝ ↦
      (Real.exp (-B * θ ^ 2) : ℂ) * majorArcFactor t m ρ θ) := by
    have hA₀_ne : (A₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA₀.ne'
    refine ((continuous_const (y := (A₀ : ℂ)⁻¹).mul (continuous_coloredIntegrand t m hρ)).congr
      fun θ ↦ ?_)
    dsimp only [Pi.mul_apply]; rw [hint_eq θ, ← mul_assoc, inv_mul_cancel₀ hA₀_ne, one_mul]
  have hcont_odd : Continuous (fun θ : ℝ ↦
      (Real.exp (-B * θ ^ 2) : ℂ) * (I * (majorArcOdd t m ρ θ : ℂ))) := by
    unfold majorArcOdd; fun_prop
  have hcont_rem : Continuous (fun θ : ℝ ↦
      (Real.exp (-B * θ ^ 2) : ℂ) * majorArcRem t m ρ θ) :=
    ((hcont_gauss_H.sub hcont_gauss).sub hcont_odd).congr fun θ ↦ by dsimp [majorArcRem]; ring
  have hodd_zero : ∫ θ in (-θ₀)..θ₀,
      (Real.exp (-B * θ ^ 2) : ℂ) * (I * (majorArcOdd t m ρ θ : ℂ)) = 0 :=
    intervalIntegral_odd_eq_zero fun θ ↦ by
      rw [show (-θ) ^ 2 = θ ^ 2 by ring,
        show majorArcOdd t m ρ (-θ) = -majorArcOdd t m ρ θ by dsimp [majorArcOdd]; ring,
        Complex.ofReal_neg, mul_neg, mul_neg]
  have hsplit_int : ∫ θ in (-θ₀)..θ₀, coloredIntegrand t m ρ θ =
      (A₀ : ℂ) * ((∫ θ in (-θ₀)..θ₀, Real.exp (-B * θ ^ 2) : ℝ) : ℂ) +
        (A₀ : ℂ) * ∫ θ in (-θ₀)..θ₀, (Real.exp (-B * θ ^ 2) : ℂ) * majorArcRem t m ρ θ := by
    have hsum_fn : (fun θ : ℝ ↦ (Real.exp (-B * θ ^ 2) : ℂ) * majorArcFactor t m ρ θ) =
        fun θ : ℝ ↦ ((Real.exp (-B * θ ^ 2) : ℂ) +
          (Real.exp (-B * θ ^ 2) : ℂ) * (I * (majorArcOdd t m ρ θ : ℂ))) +
          (Real.exp (-B * θ ^ 2) : ℂ) * majorArcRem t m ρ θ := by
      ext θ; dsimp [majorArcRem]; ring
    rw [show (fun θ : ℝ ↦ coloredIntegrand t m ρ θ) =
        fun θ : ℝ ↦ (A₀ : ℂ) * ((Real.exp (-B * θ ^ 2) : ℂ) * majorArcFactor t m ρ θ) from
        funext hint_eq,
      intervalIntegral.integral_const_mul, hsum_fn,
      intervalIntegral.integral_add
        ((hcont_gauss.intervalIntegrable (-θ₀) θ₀).add (hcont_odd.intervalIntegrable (-θ₀) θ₀))
        (hcont_rem.intervalIntegrable (-θ₀) θ₀),
      intervalIntegral.integral_add
        (hcont_gauss.intervalIntegrable (-θ₀) θ₀) (hcont_odd.intervalIntegrable (-θ₀) θ₀),
      hodd_zero, add_zero, intervalIntegral.integral_ofReal, mul_add]
  let g_dom : ℝ → ℝ := fun θ ↦ Real.exp (-B * θ ^ 2) *
    (K_rem * (ρ + Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ))) + K2 * (θ ^ 2 / ρ ^ 2) +
      K4 * ((m : ℝ) / ρ ^ 3 * θ ^ 4) + K4 * ((m : ℝ) ^ 2 / ρ ^ 4 * θ ^ 6))
  have hrem_int_le : ‖∫ θ in (-θ₀)..θ₀, (Real.exp (-B * θ ^ 2) : ℂ) * majorArcRem t m ρ θ‖ ≤
      ∫ θ in (-θ₀)..θ₀, g_dom θ := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
      ((show Continuous g_dom by dsimp [g_dom]; fun_prop).intervalIntegrable (-θ₀) θ₀)
    refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (norm_majorArcRem_le ht hm hC₁0 hC₁ hC₃0 hC₃ hsmall hρ_sm
        (hq2_dec.trans (min_le_left _ _)) (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩))
      (Real.exp_nonneg _)
  have hg_dom_int : ∫ θ in (-θ₀)..θ₀, g_dom θ ≤
      Real.sqrt (Real.pi / B) *
        (G 0 * K_rem * (ρ + Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ))) +
          (G 1 * K2 + G 2 * K4 + G 3 * K4) * (1 / ((m : ℝ) * ρ))) := by
    have hsplit_g : g_dom = fun θ ↦
        (K_rem * (ρ + Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ)))) *
            (θ ^ (2 * 0) * Real.exp (-B * θ ^ 2)) +
          (K2 / ρ ^ 2) * (θ ^ (2 * 1) * Real.exp (-B * θ ^ 2)) +
          (K4 * (m : ℝ) / ρ ^ 3) * (θ ^ (2 * 2) * Real.exp (-B * θ ^ 2)) +
          (K4 * (m : ℝ) ^ 2 / ρ ^ 4) * (θ ^ (2 * 3) * Real.exp (-B * θ ^ 2)) := by
      ext θ; dsimp [g_dom]; ring
    have hi : ∀ c : ℝ, ∀ k : ℕ,
        IntervalIntegrable (fun θ : ℝ ↦ c * (θ ^ (2 * k) * Real.exp (-B * θ ^ 2)))
          volume (-θ₀) θ₀ := fun c k ↦ Continuous.intervalIntegrable (by fun_prop) (-θ₀) θ₀
    rw [hsplit_g,
      intervalIntegral.integral_add (((hi _ 0).add (hi _ 1)).add (hi _ 2)) (hi _ 3),
      intervalIntegral.integral_add ((hi _ 0).add (hi _ 1)) (hi _ 2),
      intervalIntegral.integral_add (hi _ 0) (hi _ 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hp0 := (mul_le_mul_of_nonneg_left (intervalIntegral_even_pow_mul_gaussian_le 0 hB hθ₀)
      (show 0 ≤ K_rem * (ρ + Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ))) by
        dsimp [K_rem]; positivity)).trans_eq
      (show (K_rem * (ρ + Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ)))) *
          (G 0 * (Real.sqrt (Real.pi / B) / B ^ 0)) =
        Real.sqrt (Real.pi / B) * (G 0 * K_rem * (ρ + Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ)))) by
        rw [pow_zero, div_one]; ring)
    have hp1 := (mul_le_mul_of_nonneg_left (intervalIntegral_even_pow_mul_gaussian_le 1 hB hθ₀)
      (by dsimp [K2]; positivity)).trans_eq (by dsimp [B]; field_simp [hm0.ne', hρ.ne'] :
        (K2 / ρ ^ 2) * (G 1 * (Real.sqrt (Real.pi / B) / B ^ 1)) =
          Real.sqrt (Real.pi / B) * (G 1 * K2 * (1 / ((m : ℝ) * ρ))))
    have hp2 := (mul_le_mul_of_nonneg_left (intervalIntegral_even_pow_mul_gaussian_le 2 hB hθ₀)
      (by dsimp [K4]; positivity)).trans_eq (by dsimp [B]; field_simp [hm0.ne', hρ.ne'] :
        (K4 * (m : ℝ) / ρ ^ 3) * (G 2 * (Real.sqrt (Real.pi / B) / B ^ 2)) =
          Real.sqrt (Real.pi / B) * (G 2 * K4 * (1 / ((m : ℝ) * ρ))))
    have hp3 := (mul_le_mul_of_nonneg_left (intervalIntegral_even_pow_mul_gaussian_le 3 hB hθ₀)
      (by dsimp [K4]; positivity)).trans_eq (by dsimp [B]; field_simp [hm0.ne', hρ.ne'] :
        (K4 * (m : ℝ) ^ 2 / ρ ^ 4) * (G 3 * (Real.sqrt (Real.pi / B) / B ^ 3)) =
          Real.sqrt (Real.pi / B) * (G 3 * K4 * (1 / ((m : ℝ) * ρ))))
    linarith
  obtain ⟨hρ_eq, hmρ_inv, hBθ0_eq⟩ := saddleRho_scaling_identities ht hm
  have hgauss_diff : |(∫ θ in (-θ₀)..θ₀, Real.exp (-B * θ ^ 2)) - Real.sqrt (Real.pi / B)| ≤
      2 * Real.sqrt (Real.pi / B) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [abs_sub_comm]; refine (abs_integral_gaussian_sub_interval_le hB hθ₀).trans ?_
    rw [show -(B / 2) * θ₀ ^ 2 = -c_tail * (m : ℝ) ^ (1 / 6 : ℝ) from hBθ0_eq]
    exact mul_le_mul_of_nonneg_left hgtail (by positivity)
  have hpref : (2 * Real.pi)⁻¹ * A₀ * Real.sqrt (Real.pi / B) = coloredPartitionMainTerm t m :=
    saddle_prefactor_eq_coloredPartitionMainTerm ht hm
  have hmain_split : ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        (∫ θ in (-θ₀)..θ₀, coloredIntegrand t m ρ θ) - (coloredPartitionMainTerm t m : ℂ) =
      (((2 * Real.pi)⁻¹ * A₀ *
          ((∫ θ in (-θ₀)..θ₀, Real.exp (-B * θ ^ 2)) - Real.sqrt (Real.pi / B)) : ℝ) : ℂ) +
        (((2 * Real.pi)⁻¹ * A₀ : ℝ) : ℂ) *
          ∫ θ in (-θ₀)..θ₀, (Real.exp (-B * θ ^ 2) : ℂ) * majorArcRem t m ρ θ := by
    rw [hsplit_int, ← hpref]; push_cast; ring
  rw [show majorCutoff m = θ₀ from rfl, show saddleRho t m = ρ from rfl, hmain_split,
    Real.norm_of_nonneg (mul_nonneg (coloredPartitionMainTerm_pos ht hm).le (by positivity))]
  have hterm1 : ‖(((2 * Real.pi)⁻¹ * A₀ *
        ((∫ θ in (-θ₀)..θ₀, Real.exp (-B * θ ^ 2)) - Real.sqrt (Real.pi / B)) : ℝ) : ℂ)‖ ≤
      2 * (coloredPartitionMainTerm t m * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hgauss_diff (by positivity)).trans_eq (by rw [← hpref]; ring)
  have hterm2 : ‖(((2 * Real.pi)⁻¹ * A₀ : ℝ) : ℂ) *
        ∫ θ in (-θ₀)..θ₀, (Real.exp (-B * θ ^ 2) : ℂ) * majorArcRem t m ρ θ‖ ≤
      (G 0 * K_rem * ((Real.pi * Real.sqrt t / Real.sqrt 6) + 1) +
        (G 1 * K2 + G 2 * K4 + G 3 * K4) * κ_inv) *
        (coloredPartitionMainTerm t m * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hq2_m := hq2_dec.trans (min_le_right _ _)
    have hinner : G 0 * K_rem * (ρ + Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ))) +
          (G 1 * K2 + G 2 * K4 + G 3 * K4) * (1 / ((m : ℝ) * ρ)) ≤
        (G 0 * K_rem * ((Real.pi * Real.sqrt t / Real.sqrt 6) + 1) +
          (G 1 * K2 + G 2 * K4 + G 3 * K4) * κ_inv) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [show 1 / ((m : ℝ) * ρ) = κ_inv * (m : ℝ) ^ (-(1 / 2 : ℝ)) from hmρ_inv,
        show ρ = (Real.pi * Real.sqrt t / Real.sqrt 6) * (m : ℝ) ^ (-(1 / 2 : ℝ)) from hρ_eq]
      have : 0 ≤ G 0 * K_rem := by dsimp [K_rem]; positivity
      nlinarith
    calc (2 * Real.pi)⁻¹ * A₀ *
            ‖∫ θ in (-θ₀)..θ₀, (Real.exp (-B * θ ^ 2) : ℂ) * majorArcRem t m ρ θ‖
        ≤ coloredPartitionMainTerm t m * (G 0 * K_rem * (ρ +
            Real.exp (-c_q * (m : ℝ) ^ (1 / 2 : ℝ))) +
              (G 1 * K2 + G 2 * K4 + G 3 * K4) * (1 / ((m : ℝ) * ρ))) :=
          (mul_le_mul_of_nonneg_left (hrem_int_le.trans hg_dom_int) (by positivity)).trans_eq
            (by rw [← mul_assoc, hpref])
      _ ≤ _ := (mul_le_mul_of_nonneg_left hinner (coloredPartitionMainTerm_pos ht hm).le).trans_eq
            (by ring)
  exact (norm_add_le _ _).trans (by dsimp [C_tot]; linarith [hterm1, hterm2])

/-! ### 5. Main Saddle-Point Asymptotic Theorems and Corollaries -/

/-- **Quantitative Saddle-Point Asymptotic for $t$-Colored Partitions** ($t \ge 1$): the number of
$t$-colored partitions of $m$ satisfies
$$c_t(m) - M_t(m) = O\!\left(M_t(m)\, m^{-1/2}\right) \qquad (m \to \infty).$$ -/
theorem isBigO_weightedPartitionCount_const_sub {t : ℕ} (ht : 1 ≤ t) :
    (fun m : ℕ ↦ (weightedPartitionCount (fun _ ↦ t) m : ℝ) - coloredPartitionMainTerm t m)
      =O[Filter.atTop]
    (fun m : ℕ ↦ coloredPartitionMainTerm t m * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C, hC⟩ := ((isBigO_minorArc_integrals ht).add (isBigO_majorArc_integral_sub ht)).bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1, hC] with m hm hCm
  have hρ : 0 < saddleRho t m := saddleRho_pos ht hm
  have hcont := continuous_coloredIntegrand t m hρ
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hcont.intervalIntegrable (-Real.pi) (-majorCutoff m))
    (hcont.intervalIntegrable (-majorCutoff m) (majorCutoff m))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hcont.intervalIntegrable (-Real.pi) (majorCutoff m))
    (hcont.intervalIntegrable (majorCutoff m) Real.pi)
  have hfour := weightedPartitionCount_const_eq_fourier_integral t m hρ
  have hsplit :
      (((weightedPartitionCount (fun _ ↦ t) m : ℝ) - coloredPartitionMainTerm t m : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ((∫ θ in (-Real.pi)..(-majorCutoff m), coloredIntegrand t m (saddleRho t m) θ) +
          (∫ θ in (majorCutoff m)..Real.pi, coloredIntegrand t m (saddleRho t m) θ)) +
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        (∫ θ in (-majorCutoff m)..(majorCutoff m), coloredIntegrand t m (saddleRho t m) θ) -
        (coloredPartitionMainTerm t m : ℂ)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_natCast, hfour, ← hadj2, ← hadj1]; ring
  rwa [← Complex.norm_real, hsplit]

/-- **Asymptotic Equivalence for $t$-Colored Partitions** ($t \ge 1$):
$c_t(m) \sim M_t(m)$ as $m \to \infty$. -/
theorem isEquivalent_weightedPartitionCount_const {t : ℕ} (ht : 1 ≤ t) :
    (fun m : ℕ ↦ (weightedPartitionCount (fun _ ↦ t) m : ℝ)) ~[Filter.atTop]
      coloredPartitionMainTerm t := by
  rw [Asymptotics.IsEquivalent]
  have ho_pow : (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 2 : ℝ))) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  exact (isBigO_weightedPartitionCount_const_sub ht).trans_isLittleO <| by
    simpa [mul_one] using
      (Asymptotics.isBigO_refl (coloredPartitionMainTerm t) atTop).mul_isLittleO ho_pow

/-- **Multiplicative Relative-Error Decomposition for $t$-Colored Partitions** ($t \ge 1$): there
exists $\beta : \mathbb{N} \to \mathbb{R}$ with $\beta(m) = O(m^{-1/2})$ such that
$c_t(m) = M_t(m)\,(1 + \beta(m))$ for every integer $m \ge 1$. -/
theorem exists_relError_weightedPartitionCount_const {t : ℕ} (ht : 1 ≤ t) :
    ∃ β : ℕ → ℝ,
      (∀ m : ℕ, 1 ≤ m →
        (weightedPartitionCount (fun _ ↦ t) m : ℝ) = coloredPartitionMainTerm t m * (1 + β m)) ∧
      β =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let β : ℕ → ℝ := fun m ↦
    ((weightedPartitionCount (fun _ ↦ t) m : ℝ) - coloredPartitionMainTerm t m) /
      coloredPartitionMainTerm t m
  refine ⟨β, fun m hm ↦ ?_, ?_⟩
  · have hpos := (coloredPartitionMainTerm_pos ht hm).ne'
    dsimp [β]; field_simp [hpos]; ring
  · obtain ⟨C, hC⟩ := (isBigO_weightedPartitionCount_const_sub ht).bound
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1, hC] with m hm hCm
    have hpos := coloredPartitionMainTerm_pos ht hm
    simp only [Real.norm_eq_abs] at hCm ⊢
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    rw [abs_mul, abs_of_pos hpos] at hCm
    linarith

/-- Any relative error sequence $\beta(m) = O(m^{-1/2})$ also satisfies
$\beta(m) = O(m^{-1/4 + \varepsilon})$ for every $\varepsilon \ge 0$. -/
theorem isBigO_relError_rpow_neg_quarter_add {β : ℕ → ℝ}
    (hβ : β =O[Filter.atTop] fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 2 : ℝ))) {ε : ℝ} (hε : 0 ≤ ε) :
    β =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 4 : ℝ) + ε)) := by
  refine hβ.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hm) (by linarith)

/-- Explicit $t = 2$ specialization: the $2$-colored partition count satisfies
$c_2(m) - M_2(m) = O(M_2(m)\, m^{-1/2})$. -/
theorem isBigO_weightedPartitionCount_const_two_sub :
    (fun m : ℕ ↦ (weightedPartitionCount (fun _ ↦ 2) m : ℝ) - coloredPartitionMainTerm 2 m)
      =O[Filter.atTop]
    (fun m : ℕ ↦ coloredPartitionMainTerm 2 m * (m : ℝ) ^ (-(1 / 2 : ℝ))) :=
  isBigO_weightedPartitionCount_const_sub (by decide)

/-- Explicit $t = 3$ specialization: the $3$-colored partition count satisfies
$c_3(m) - M_3(m) = O(M_3(m)\, m^{-1/2})$. -/
theorem isBigO_weightedPartitionCount_const_three_sub :
    (fun m : ℕ ↦ (weightedPartitionCount (fun _ ↦ 3) m : ℝ) - coloredPartitionMainTerm 3 m)
      =O[Filter.atTop]
    (fun m : ℕ ↦ coloredPartitionMainTerm 3 m * (m : ℝ) ^ (-(1 / 2 : ℝ))) :=
  isBigO_weightedPartitionCount_const_sub (by decide)

/-- Concrete evaluation witness: there are $5$ two-colored partitions of $2$. -/
theorem weightedPartitionCount_const_two_two : weightedPartitionCount (fun _ ↦ 2) 2 = 5 := by
  rw [weightedPartitionCount_two]; decide

end Combinatorics

namespace Nat.Partition

/-! ### 6. Hardy–Ramanujan Asymptotic Formula for Ordinary Integer Partitions -/

/-- The classical Hardy–Ramanujan leading asymptotic main term for ordinary integer partitions:
$$M_{\mathrm{HR}}(n) = \frac{\exp\!\bigl(\pi \sqrt{2n/3}\bigr)}{4 \sqrt{3}\, n}.$$ -/
noncomputable def hardyRamanujanMainTerm (n : ℕ) : ℝ :=
  Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / (4 * Real.sqrt 3 * (n : ℝ))

/-- Definitional unfolding of `Nat.Partition.hardyRamanujanMainTerm`. -/
theorem hardyRamanujanMainTerm_def (n : ℕ) : hardyRamanujanMainTerm n =
    Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / (4 * Real.sqrt 3 * (n : ℝ)) := by
  rw [hardyRamanujanMainTerm]

/-- At $n = 0$, `hardyRamanujanMainTerm 0 = 0` by division-by-zero totalization. -/
@[simp, grind =] theorem hardyRamanujanMainTerm_zero : hardyRamanujanMainTerm 0 = 0 := by
  rw [hardyRamanujanMainTerm_def]; simp

/-- Strict positivity of `hardyRamanujanMainTerm n` for $n \ge 1$. -/
theorem hardyRamanujanMainTerm_pos {n : ℕ} (hn : 1 ≤ n) : 0 < hardyRamanujanMainTerm n := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; rw [hardyRamanujanMainTerm_def]; positivity

/-- Agreement of `hardyRamanujanMainTerm` with `Combinatorics.coloredPartitionMainTerm 1`. -/
theorem hardyRamanujanMainTerm_eq_coloredPartitionMainTerm_one (n : ℕ) :
    hardyRamanujanMainTerm n = Combinatorics.coloredPartitionMainTerm 1 n := by
  rw [hardyRamanujanMainTerm_def, Combinatorics.coloredPartitionMainTerm_one]

/-- **Hardy–Ramanujan Quantitative Partition Asymptotic**:
$$p(n) - \frac{\exp(\pi \sqrt{2n/3})}{4 \sqrt{3}\, n} =
  O\!\left(\frac{\exp(\pi \sqrt{2n/3})}{4 \sqrt{3}\, n}\, n^{-1/2}\right)
  \qquad (n \to \infty).$$ -/
theorem isBigO_card_partition_sub :
    (fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) - hardyRamanujanMainTerm n)
      =O[Filter.atTop]
    (fun n : ℕ ↦ hardyRamanujanMainTerm n * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  simpa only [hardyRamanujanMainTerm_eq_coloredPartitionMainTerm_one,
    Combinatorics.weightedPartitionCount_const_one] using
    Combinatorics.isBigO_weightedPartitionCount_const_sub le_rfl

/-- **Hardy–Ramanujan Asymptotic Equivalence**:
$$p(n) \sim \frac{\exp(\pi \sqrt{2n/3})}{4 \sqrt{3}\, n} \qquad (n \to \infty).$$ -/
theorem isEquivalent_card_partition :
    (fun n : ℕ ↦ (Fintype.card n.Partition : ℝ)) ~[Filter.atTop] hardyRamanujanMainTerm := by
  simpa only [show hardyRamanujanMainTerm = Combinatorics.coloredPartitionMainTerm 1 from
      funext hardyRamanujanMainTerm_eq_coloredPartitionMainTerm_one,
    Combinatorics.weightedPartitionCount_const_one] using
    Combinatorics.isEquivalent_weightedPartitionCount_const le_rfl

/-- **Hardy–Ramanujan Multiplicative Relative-Error Decomposition**: there exists
$\beta : \mathbb{N} \to \mathbb{R}$ with $\beta(n) = O(n^{-1/2})$ such that
$p(n) = M_{\mathrm{HR}}(n)\,(1 + \beta(n))$ for all $n \ge 1$. -/
theorem exists_relError_card_partition :
    ∃ β : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → (Fintype.card n.Partition : ℝ) = hardyRamanujanMainTerm n * (1 + β n)) ∧
      β =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨β, hβ_eq, hβ_O⟩ := Combinatorics.exists_relError_weightedPartitionCount_const le_rfl
  refine ⟨β, fun n hn ↦ ?_, hβ_O⟩
  simpa only [hardyRamanujanMainTerm_eq_coloredPartitionMainTerm_one,
    Combinatorics.weightedPartitionCount_const_one] using hβ_eq n hn

end Nat.Partition
