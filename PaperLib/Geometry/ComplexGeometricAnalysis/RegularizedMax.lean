/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.KahlerPotential
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm

/-!
# Demailly's Smooth Regularized Maximum, Convex `i∂∂̄` Composition, and Logarithmic Bump Bounds

This module constructs Demailly's smooth convex regularization of `t ↦ max t 0` and develops the
analytic and exterior-algebraic tools for plurisubharmonic regularization and Lelong–Poincaré local
estimates:

1. **Demailly's smooth regularized maximum**: constructs a smooth, symmetric, unit-integral bump
   kernel `TauCeti.regKernel`, its smooth cumulative distribution `TauCeti.regStep`, and the
   smooth convex regularized maximum `TauCeti.regMax` together with its two-argument version
   `TauCeti.regMax₂` (exact outside `[-ε, ε]`, derivative bounds in `[0, 1]`, convexity
   `0 ≤ deriv (deriv (regMax ε)) t`, and two-sided error bounds `≤ ε`).
2. **Manifold `i∂∂̄` chain rule and convex composition**: proves the pointwise identity
   `TauCeti.realIDelDelBar_comp_eval₂_J` for `realIDelDelBar E (f ∘ g)` on any complex manifold
   `M` modelled on `𝓘(ℂ, E)`, deduces positivity preservation under convex real compositions
   `TauCeti.realIDelDelBar_comp_ge_of_convex`, and proves lower-bound preservation under
   regularized maximum `TauCeti.perturbedForm_regMax_ge`.
3. **Logarithmic quadratic bump on `ℂ × ℂ`**: defines `TauCeti.logQuadBump` and its bundled smooth
   map `TauCeti.logQuadBumpMap`, proves smoothness, exact evaluation at the origin (`c₀ = 2`),
   global positive semidefiniteness via the complex Lagrange identity, uniform `O(ε / r^2)` decay
   away from `0`, and the signature-`(1, 1)` witness `TauCeti.logQuadBump_neg_add_std_signature`.
4. **Rank-1 `(1, 1)`-forms, radial Lelong–Poincaré integrals, and `[Nontrivial]` witnesses**:
   defines `TauCeti.rankOneForm` for `L : E →L[ℂ] ℂ`, proves `J`-invariance, nonnegativity, and
   exterior square nilpotency `TauCeti.rankOneForm_wedge_self`, evaluates the radial improper
   integrals `TauCeti.integral_radial_lelong_one` and `TauCeti.integral_radial_lelong_half`, and
   supplies nontrivial witnesses (`TauCeti.exists_nontrivial_regMax_and_logQuadBump_witnesses`).

## Main declarations

* `TauCeti.regKernel`, `TauCeti.regStep`, `TauCeti.regMax`, `TauCeti.regMax₂`: smooth bump
  kernel, step transition, and regularized maximum functions.
* `TauCeti.contDiff_regMax`, `TauCeti.regMax_eq_zero_of_le_neg`, `TauCeti.regMax_eq_id_of_ge`,
  `TauCeti.deriv_regMax_mem_Icc`, `TauCeti.deriv_deriv_regMax_nonneg`,
  `TauCeti.max_zero_le_regMax`, `TauCeti.regMax_le_max_zero_add`,
  `TauCeti.regMax₂_eq_right_of_le`, `TauCeti.regMax₂_eq_left_of_ge`, `TauCeti.max_le_regMax₂`,
  `TauCeti.regMax₂_le_max_add`.
* `TauCeti.realIDelDelBar_comp_eval₂_J`, `TauCeti.realIDelDelBar_comp_ge_of_convex`,
  `TauCeti.perturbedForm_regMax_ge`: manifold `i∂∂̄` chain rule and convex/regularized-max
  comparison theorems.
* `TauCeti.logQuadBump`, `TauCeti.logQuadBumpMap`, `TauCeti.contDiff_logQuadBump`,
  `TauCeti.realIDelDelBar_logQuadBump_zero`, `TauCeti.realIDelDelBar_logQuadBump_nonneg`,
  `TauCeti.realIDelDelBar_logQuadBump_le_off_zero`, `TauCeti.prodStdKahlerForm`,
  `TauCeti.isKahler_prodStdKahlerForm`, `TauCeti.logQuadBump_neg_add_std_signature`.
* `TauCeti.rankOneForm`, `TauCeti.rankOneForm_invariant`, `TauCeti.rankOneForm_nonneg`,
  `TauCeti.rankOneForm_wedge_self`, `TauCeti.integral_radial_lelong_one`,
  `TauCeti.integral_radial_lelong_half`,
  `TauCeti.exists_nontrivial_regMax_and_logQuadBump_witnesses`.
* `PaperLib.Geometry.ComplexGeometricAnalysis.contDiff_regMax₂_right`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.perturbedForm_regMax₂_const_ge`: smoothness and
  constant-floor regularized-maximum cutoff on complex manifolds.
-/

public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Demailly's Smooth Regularized Maximum -/

section RegularizedMax

private def regBump : ContDiffBump (0 : ℝ) :=
  ⟨(2⁻¹ : ℝ), 1, by norm_num, by norm_num⟩

/-- Smooth, even, nonnegative unit-integral mollifier kernel supported in `(-1, 1)` used to
construct Demailly's regularized maximum. -/
def regKernel (s : ℝ) : ℝ :=
  regBump.normed MeasureTheory.volume s

/-- Definitional formula for `TauCeti.regKernel` in terms of the canonical normalized unit bump on
`ℝ`. -/
theorem regKernel_def (s : ℝ) :
    regKernel s =
      (⟨(2⁻¹ : ℝ), 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).normed
        MeasureTheory.volume s := (rfl)

private lemma regKernel_eq_bump (s : ℝ) : regKernel s = regBump.normed MeasureTheory.volume s :=
  rfl

/-- The mollifier kernel `regKernel` is smooth (`C^∞`). -/
theorem contDiff_regKernel : ContDiff ℝ ∞ regKernel := by
  change ContDiff ℝ ∞ (regBump.normed MeasureTheory.volume)
  exact regBump.contDiff_normed

/-- The mollifier kernel `regKernel` is continuous. -/
theorem continuous_regKernel : Continuous regKernel := by
  change Continuous (regBump.normed MeasureTheory.volume)
  exact regBump.continuous_normed

/-- The mollifier kernel `regKernel` is pointwise nonnegative. -/
theorem regKernel_nonneg (s : ℝ) : 0 ≤ regKernel s := by
  change 0 ≤ regBump.normed MeasureTheory.volume s
  exact regBump.nonneg_normed s

/-- The mollifier kernel `regKernel` is an even function. -/
@[simp]
theorem regKernel_neg (s : ℝ) : regKernel (-s) = regKernel s := by
  change regBump.normed MeasureTheory.volume (-s) = regBump.normed MeasureTheory.volume s
  exact regBump.normed_neg s

private theorem regKernel_eq_zero_of_one_le_abs {s : ℝ} (hs : 1 ≤ |s|) : regKernel s = 0 := by
  by_contra hne
  have hmem : s ∈ Function.support (regBump.normed MeasureTheory.volume) := hne
  rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs] at hmem
  exact absurd hs (not_le_of_gt hmem)

private theorem regKernel_eq_zero_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : regKernel s = 0 :=
  regKernel_eq_zero_of_one_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith)

private theorem regKernel_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : regKernel s = 0 :=
  regKernel_eq_zero_of_one_le_abs (by rw [abs_of_nonneg (by linarith)]; exact hs)

/-- The total integral of `regKernel` over `[-1, 1]` equals `1`. -/
theorem integral_regKernel_neg_one_one : ∫ s in (-1 : ℝ)..1, regKernel s = 1 := by
  have hsupp : Function.support (regBump.normed MeasureTheory.volume) ⊆ Ioc (-1 : ℝ) 1 := by
    intro s hs
    have hball : s ∈ Metric.ball (0 : ℝ) regBump.rOut := by
      rwa [ContDiffBump.support_normed_eq regBump (μ := MeasureTheory.volume)] at hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hball
    exact ⟨hball.1, hball.2.le⟩
  change ∫ s in (-1 : ℝ)..1, regBump.normed MeasureTheory.volume s = 1
  rw [intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  exact regBump.integral_normed

private theorem integral_mul_regKernel_neg_one_one : ∫ s in (-1 : ℝ)..1, s * regKernel s = 0 := by
  have hneg : ∫ s in (-1 : ℝ)..1, (-s) * regKernel (-s) = ∫ s in (-1 : ℝ)..1, s * regKernel s := by
    rw [intervalIntegral.integral_comp_neg (f := fun s ↦ s * regKernel s)]
    norm_num
  have hodd : ∫ s in (-1 : ℝ)..1, (-s) * regKernel (-s) =
      -(∫ s in (-1 : ℝ)..1, s * regKernel s) := by
    simp_rw [regKernel_neg, neg_mul, intervalIntegral.integral_neg]
  linarith

private def regCdf (y : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..y, regKernel s

private theorem hasDerivAt_regCdf (y : ℝ) : HasDerivAt regCdf (regKernel y) y := by
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ continuous_regKernel.continuousAt
  · exact continuous_regKernel.intervalIntegrable (-1) y
  · exact continuous_regKernel.stronglyMeasurableAtFilter _ _

private theorem contDiff_regCdf : ContDiff ℝ ∞ regCdf := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun y ↦ (hasDerivAt_regCdf y).differentiableAt, ?_⟩
  have hd : deriv regCdf = regKernel := funext fun y ↦ (hasDerivAt_regCdf y).deriv
  rw [hd]
  exact contDiff_regKernel

private theorem regCdf_eq_zero_of_le_neg_one {y : ℝ} (hy : y ≤ -1) : regCdf y = 0 := by
  rw [regCdf, intervalIntegral.integral_symm]
  have hz : ∫ s in y..(-1 : ℝ), regKernel s = 0 :=
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le hy] at hs
      exact regKernel_eq_zero_of_le_neg_one hs.2)
  rw [hz, neg_zero]

private theorem regCdf_eq_one_of_one_le {y : ℝ} (hy : 1 ≤ y) : regCdf y = 1 := by
  rw [regCdf, ← intervalIntegral.integral_add_adjacent_intervals
    (continuous_regKernel.intervalIntegrable (-1) 1)
    (continuous_regKernel.intervalIntegrable 1 y),
    integral_regKernel_neg_one_one]
  have hz : ∫ s in (1 : ℝ)..y, regKernel s = 0 :=
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le hy] at hs
      exact regKernel_eq_zero_of_one_le hs.1.le)
  rw [hz, add_zero]

private theorem regCdf_mem_Icc (y : ℝ) : regCdf y ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono : Monotone regCdf :=
    monotone_of_hasDerivAt_nonneg hasDerivAt_regCdf regKernel_nonneg
  rcases le_or_gt y (-1) with hy1 | hy1
  · rw [regCdf_eq_zero_of_le_neg_one hy1]
    exact ⟨le_rfl, zero_le_one⟩
  · rcases le_or_gt 1 y with hy2 | hy2
    · rw [regCdf_eq_one_of_one_le hy2]
      exact ⟨zero_le_one, le_rfl⟩
    · refine ⟨?_, ?_⟩
      · simpa only [regCdf_eq_zero_of_le_neg_one le_rfl] using hmono hy1.le
      · simpa only [regCdf_eq_one_of_one_le le_rfl] using hmono hy2.le

private theorem integral_regCdf_neg_one_one : ∫ y in (-1 : ℝ)..1, regCdf y = 1 := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ ↦ hasDerivAt_id y) (fun y _ ↦ hasDerivAt_regCdf y)
    (continuous_const.intervalIntegrable (-1) 1)
    (continuous_regKernel.intervalIntegrable (-1) 1)
  simp only [id_eq, one_mul, regCdf_eq_one_of_one_le le_rfl,
    regCdf_eq_zero_of_le_neg_one le_rfl, mul_one, mul_zero, sub_zero,
    integral_mul_regKernel_neg_one_one] at hibp
  linarith

/-- Smooth cumulative step function `∫_{-1}^{t/ε} regKernel(s) ds` interpolating smoothly from `0`
on `(-∞, -ε]` to `1` on `[ε, +∞)`. -/
def regStep (ε t : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..(t / ε), regKernel s

/-- Definitional formula for `TauCeti.regStep`. -/
theorem regStep_def (ε t : ℝ) : regStep ε t = ∫ s in (-1 : ℝ)..(t / ε), regKernel s := (rfl)

private theorem regStep_eq_regCdf (ε : ℝ) : regStep ε = fun t ↦ regCdf (t / ε) := rfl

/-- For every `ε : ℝ`, `regStep ε` is `C^∞`. -/
theorem contDiff_regStep (ε : ℝ) : ContDiff ℝ ∞ (regStep ε) := by
  rw [regStep_eq_regCdf]
  exact contDiff_regCdf.comp (contDiff_id.div_const ε)

private theorem hasDerivAt_regStep (ε t : ℝ) :
    HasDerivAt (regStep ε) (ε⁻¹ * regKernel (t / ε)) t := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / ε) (1 / ε) t :=
    (hasDerivAt_id' t).div_const ε
  have hcomp : HasDerivAt (regCdf ∘ fun x : ℝ ↦ x / ε) (regKernel (t / ε) * (1 / ε)) t :=
    (hasDerivAt_regCdf (t / ε)).comp t hdiv
  rw [regStep_eq_regCdf]
  refine hcomp.congr_deriv ?_
  rw [one_div, mul_comm]

/-- For `0 < ε` and `t ≤ -ε`, `regStep ε t = 0`. -/
theorem regStep_eq_zero_of_le_neg {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ -ε) : regStep ε t = 0 := by
  rw [regStep_eq_regCdf]
  exact regCdf_eq_zero_of_le_neg_one (by rw [div_le_iff₀ hε]; linarith)

/-- For `0 < ε` and `ε ≤ t`, `regStep ε t = 1`. -/
theorem regStep_eq_one_of_ge {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) : regStep ε t = 1 := by
  rw [regStep_eq_regCdf]
  exact regCdf_eq_one_of_one_le (by rw [le_div_iff₀ hε]; linarith)

/-- Values of `regStep ε t` lie in `[0, 1]`. -/
theorem regStep_mem_Icc (ε t : ℝ) : regStep ε t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [regStep_eq_regCdf]
  exact regCdf_mem_Icc (t / ε)

/-- Demailly's smooth convex regularized maximum `t ↦ ∫_{-ε}^t regStep ε u du` approximating
`max t 0` uniformly within `ε` for `0 < ε`. -/
def regMax (ε t : ℝ) : ℝ :=
  ∫ u in (-ε)..t, regStep ε u

/-- Definitional formula for `TauCeti.regMax`. -/
theorem regMax_def (ε t : ℝ) : regMax ε t = ∫ u in (-ε)..t, regStep ε u := (rfl)

private theorem continuous_regStep (ε : ℝ) : Continuous (regStep ε) := by
  rw [regStep_eq_regCdf]
  exact contDiff_regCdf.continuous.comp (continuous_id.div_const ε)

private theorem hasDerivAt_regMax (ε t : ℝ) : HasDerivAt (regMax ε) (regStep ε t) t := by
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (continuous_regStep ε).continuousAt
  · exact (continuous_regStep ε).intervalIntegrable (-ε) t
  · exact (continuous_regStep ε).stronglyMeasurableAtFilter _ _

/-- **Smoothness of `regMax`:** for every `ε : ℝ`, `regMax ε` is `C^∞`. -/
theorem contDiff_regMax (ε : ℝ) : ContDiff ℝ ∞ (regMax ε) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_regMax ε t).differentiableAt, ?_⟩
  have hd : deriv (regMax ε) = regStep ε := funext fun t ↦ (hasDerivAt_regMax ε t).deriv
  rw [hd]
  exact contDiff_regStep ε

/-- **Lower exactness of `regMax`:** for `0 < ε` and `t ≤ -ε`, `regMax ε t = 0`. -/
theorem regMax_eq_zero_of_le_neg {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ -ε) : regMax ε t = 0 := by
  rw [regMax_def, intervalIntegral.integral_symm]
  have hz : ∫ u in t..(-ε), regStep ε u = 0 :=
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun u hu ↦ by
      rw [Set.uIoc_of_le ht] at hu
      exact regStep_eq_zero_of_le_neg hε hu.2)
  rw [hz, neg_zero]

private theorem regMax_at_eps {ε : ℝ} (hε : 0 < ε) : regMax ε ε = ε := by
  rw [regMax_def]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun x ↦ regStep ε x) hε.ne'
    (a := (-1 : ℝ)) (b := 1)
  have hfun : (fun x : ℝ ↦ regStep ε (ε * x)) = regCdf := by
    funext y
    rw [regStep_eq_regCdf]
    dsimp only
    rw [mul_div_cancel_left₀ y hε.ne']
  rw [hfun, smul_eq_mul] at hcomp
  have hmul : ε * ∫ x in (-1 : ℝ)..1, regCdf x = ∫ x in (-ε)..ε, regStep ε x := by
    rw [hcomp, mul_neg, mul_one, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  rw [← hmul, integral_regCdf_neg_one_one, mul_one]

/-- **Upper exactness of `regMax`:** for `0 < ε` and `ε ≤ t`, `regMax ε t = t`. -/
theorem regMax_eq_id_of_ge {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) : regMax ε t = t := by
  rw [regMax_def, ← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_regStep ε).intervalIntegrable (-ε) ε)
    ((continuous_regStep ε).intervalIntegrable ε t)]
  change regMax ε ε + ∫ u in ε..t, regStep ε u = t
  rw [regMax_at_eps hε]
  have hconst : ∫ u in ε..t, regStep ε u = ∫ _u in ε..t, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le ht] at hu
    exact regStep_eq_one_of_ge hε hu.1
  rw [hconst, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- **First-derivative bounds:** `0 ≤ (regMax ε)' t ≤ 1` for every `ε` and `t`. -/
theorem deriv_regMax_mem_Icc (ε t : ℝ) : deriv (regMax ε) t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [(hasDerivAt_regMax ε t).deriv]
  exact regStep_mem_Icc ε t

/-- **Convexity of `regMax`:** for `0 < ε`, the second derivative of `regMax ε` is nonnegative
everywhere. -/
theorem deriv_deriv_regMax_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ deriv (deriv (regMax ε)) t := by
  have hd1 : deriv (regMax ε) = regStep ε := funext fun u ↦ (hasDerivAt_regMax ε u).deriv
  rw [hd1, (hasDerivAt_regStep ε t).deriv]
  exact mul_nonneg (inv_nonneg.mpr hε.le) (regKernel_nonneg _)

/-- **Lower bound:** for `0 < ε` and all `t : ℝ`, `max t 0 ≤ regMax ε t`. -/
theorem max_zero_le_regMax {ε : ℝ} (hε : 0 < ε) (t : ℝ) : max t 0 ≤ regMax ε t := by
  refine max_le ?_ ?_
  · let g : ℝ → ℝ := fun u ↦ regMax ε u - u
    have hg_deriv : ∀ u, HasDerivAt g (regStep ε u - 1) u :=
      fun u ↦ (hasDerivAt_regMax ε u).sub (hasDerivAt_id u)
    have hg_anti : Antitone g := antitone_of_hasDerivAt_nonpos hg_deriv fun u ↦
      sub_nonpos.mpr (regStep_mem_Icc ε u).2
    rcases le_or_gt t ε with hle | hgt
    · have h0 : g ε ≤ g t := hg_anti hle
      have hge : g ε = 0 := by simp [g, regMax_at_eps hε]
      linarith
    · rw [regMax_eq_id_of_ge hε hgt.le]
  · have hmono : Monotone (regMax ε) := monotone_of_hasDerivAt_nonneg (hasDerivAt_regMax ε)
      fun u ↦ (regStep_mem_Icc ε u).1
    rcases le_or_gt t (-ε) with hle | hgt
    · rw [regMax_eq_zero_of_le_neg hε hle]
    · have h0 : regMax ε (-ε) ≤ regMax ε t := hmono hgt.le
      rwa [regMax_eq_zero_of_le_neg hε le_rfl] at h0

/-- **Upper error bound:** for `0 < ε` and all `t : ℝ`, `regMax ε t ≤ max t 0 + ε`. -/
theorem regMax_le_max_zero_add {ε : ℝ} (hε : 0 < ε) (t : ℝ) : regMax ε t ≤ max t 0 + ε := by
  rcases le_or_gt t (-ε) with hle | hgt
  · rw [regMax_eq_zero_of_le_neg hε hle]
    exact add_nonneg (le_max_right t 0) hε.le
  · let g : ℝ → ℝ := fun u ↦ regMax ε u - u
    have hg_deriv : ∀ u, HasDerivAt g (regStep ε u - 1) u :=
      fun u ↦ (hasDerivAt_regMax ε u).sub (hasDerivAt_id u)
    have hg_anti : Antitone g := antitone_of_hasDerivAt_nonpos hg_deriv fun u ↦
      sub_nonpos.mpr (regStep_mem_Icc ε u).2
    have hgt' : g t ≤ g (-ε) := hg_anti hgt.le
    have hneg : g (-ε) = ε := by
      simp [g, regMax_eq_zero_of_le_neg hε le_rfl]
    have hle_t : regMax ε t ≤ t + ε := by linarith
    exact hle_t.trans (add_le_add (le_max_left t 0) le_rfl)

/-- Two-argument smooth regularized maximum `regMax₂ ε a b := b + regMax ε (a - b)`. -/
def regMax₂ (ε a b : ℝ) : ℝ :=
  b + regMax ε (a - b)

/-- Definitional formula for `TauCeti.regMax₂`. -/
theorem regMax₂_def (ε a b : ℝ) : regMax₂ ε a b = b + regMax ε (a - b) := (rfl)

/-- When `a ≤ b - ε` and `0 < ε`, `regMax₂ ε a b = b`. -/
theorem regMax₂_eq_right_of_le {ε a b : ℝ} (hε : 0 < ε) (h : a ≤ b - ε) :
    regMax₂ ε a b = b := by
  rw [regMax₂_def, regMax_eq_zero_of_le_neg hε (by linarith), add_zero]

/-- When `b + ε ≤ a` and `0 < ε`, `regMax₂ ε a b = a`. -/
theorem regMax₂_eq_left_of_ge {ε a b : ℝ} (hε : 0 < ε) (h : b + ε ≤ a) :
    regMax₂ ε a b = a := by
  rw [regMax₂_def, regMax_eq_id_of_ge hε (by linarith)]
  ring

/-- Lower bound for the two-argument regularized maximum: `max a b ≤ regMax₂ ε a b`. -/
theorem max_le_regMax₂ {ε a b : ℝ} (hε : 0 < ε) : max a b ≤ regMax₂ ε a b := by
  rw [regMax₂_def]
  have h := max_zero_le_regMax hε (a - b)
  rcases max_cases a b with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax]
  · linarith [le_max_left (a - b) 0]
  · linarith [le_max_right (a - b) 0]

/-- Upper error bound for the two-argument regularized maximum: `regMax₂ ε a b ≤ max a b + ε`. -/
theorem regMax₂_le_max_add {ε a b : ℝ} (hε : 0 < ε) : regMax₂ ε a b ≤ max a b + ε := by
  rw [regMax₂_def]
  have h := regMax_le_max_zero_add hε (a - b)
  rcases max_cases (a - b) 0 with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax] at h
  · linarith [le_max_left a b]
  · linarith [le_max_right a b]

end RegularizedMax

/-! ### Part 2: Manifold `i∂∂̄` Chain Rule and Convex Composition Bounds -/

section ManifoldDDbarChainRule

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma realHalfDC_comp_fun {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (realHalfDC E (⟨f ∘ g, hf.contMDiff.comp g.contMDiff⟩ :
        C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)).1 =
      fun y ↦ deriv f (g y) • (realHalfDC E g).1 y := by
  let fg : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f ∘ g, hf.contMDiff.comp g.contMDiff⟩
  change (realHalfDC E fg).1 = _
  funext y
  ext v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv]
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, realHalfDC_apply fg, realHalfDC_apply g]
  have hfg_fun : (fg : M → ℝ) = f ∘ g := rfl
  rw [hfg_fun, mvfderiv_scalar_comp (g.contMDiff.mdifferentiableAt (by simp))
    ((hf.differentiable (by simp)) (g y))]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Pointwise `i∂∂̄` chain rule on complex manifolds:** for any smooth `f : ℝ → ℝ` and smooth
`g : M → ℝ`, evaluating `realIDelDelBar E (f ∘ g)` on `(v, J v)` splits into `f'(g x)` times
`realIDelDelBar E g` plus the nonnegative gradient-squared Hessian term scaled by
`(1/2) f''(g x)`. -/
theorem realIDelDelBar_comp_eval₂_J {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    let fg : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f ∘ g, hf.contMDiff.comp g.contMDiff⟩
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    (realIDelDelBar E fg).eval₂ x v (J x v) =
      deriv f (g x) * (realIDelDelBar E g).eval₂ x v (J x v) +
        (2⁻¹ : ℝ) * deriv (deriv f) (g x) *
          ((mvfderiv 𝓘(ℝ, E) g x v) ^ 2 + (mvfderiv 𝓘(ℝ, E) g x (J x v)) ^ 2) := by
  intro fg J
  have hcomp_1form : (realHalfDC E fg).1 = fun y ↦ deriv f (g y) • (realHalfDC E g).1 y :=
    realHalfDC_comp_fun hf g
  have hh_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y ↦ deriv f (g y)) :=
    ((contDiff_infty_iff_deriv.mp hf).2.contMDiff).comp g.contMDiff
  have hh_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y ↦ deriv f (g y)) x :=
    hh_smooth.mdifferentiableAt (by simp)
  have hα_diff : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y ((realHalfDC E g).1 y)) x :=
    (realHalfDC E g).mdifferentiableAt x
  rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar, hcomp_1form,
    mextDeriv_fun_smul_apply hh_diff hα_diff v (J x v)]
  have hmvf_h : mvfderiv 𝓘(ℝ, E) (fun y ↦ deriv f (g y)) x =
      deriv (deriv f) (g x) • mvfderiv 𝓘(ℝ, E) g x :=
    mvfderiv_scalar_comp (g.contMDiff.mdifferentiableAt (by simp))
      (((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)) (g x))
  rw [hmvf_h]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [realHalfDC_apply, realHalfDC_apply, J.apply_apply, map_neg,
    SmoothBundleForm.eval₂_apply, coe_realIDelDelBar]
  ring

/-- **Convex composition lower bound for `i∂∂̄`:** if `f : ℝ → ℝ` is smooth and convex
(`∀ t, 0 ≤ f''(t)`), then
`(realIDelDelBar E (f ∘ g))_x(v, J v) ≥ f'(g x) * (realIDelDelBar E g)_x(v, J v)`. -/
theorem realIDelDelBar_comp_ge_of_convex {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hconv : ∀ t : ℝ, 0 ≤ deriv (deriv f) t)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    let fg : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f ∘ g, hf.contMDiff.comp g.contMDiff⟩
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    deriv f (g x) * (realIDelDelBar E g).eval₂ x v (J x v) ≤
      (realIDelDelBar E fg).eval₂ x v (J x v) := by
  intro fg J
  rw [realIDelDelBar_comp_eval₂_J hf g x v]
  have hnonneg : 0 ≤ (2⁻¹ : ℝ) * deriv (deriv f) (g x) *
      ((mvfderiv 𝓘(ℝ, E) g x v) ^ 2 + (mvfderiv 𝓘(ℝ, E) g x (J x v)) ^ 2) := by
    have h2 : 0 ≤ deriv (deriv f) (g x) := hconv (g x)
    positivity
  linarith

/-- **Regularized-max lower bound for perturbed forms:** if both `u₀` and `u₀ + i∂∂̄ g` dominate
`-B` on `(v, J v)`, then so does `u₀ + i∂∂̄ (regMax ε ∘ g)` for every `ε > 0`. -/
theorem perturbedForm_regMax_ge {ε : ℝ} (hε : 0 < ε) (u₀ B : SmoothTwoForm 𝓘(ℝ, E) M)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hu₀ : ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
      -B.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ≤
        u₀.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    (hg : ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
      -B.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ≤
        (u₀.perturbedForm g).eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v)) :
    let fg : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨regMax ε ∘ g, (contDiff_regMax ε).contMDiff.comp g.contMDiff⟩
    ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
      -B.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ≤
        (u₀.perturbedForm fg).eval₂ x v
          (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
  intro fg x v
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hcomp := realIDelDelBar_comp_ge_of_convex (contDiff_regMax ε)
    (deriv_deriv_regMax_nonneg hε) g x v
  have hd_mem := deriv_regMax_mem_Icc ε (g x)
  have hu₀x := hu₀ x v
  have hgx := hg x v
  rw [SmoothTwoForm.perturbedForm_eval₂] at hgx ⊢
  have hcomb : -B.eval₂ x v (J x v) ≤
      u₀.eval₂ x v (J x v) + deriv (regMax ε) (g x) * (realIDelDelBar E g).eval₂ x v (J x v) := by
    have h1 : (1 - deriv (regMax ε) (g x)) * (-B.eval₂ x v (J x v)) ≤
        (1 - deriv (regMax ε) (g x)) * u₀.eval₂ x v (J x v) :=
      mul_le_mul_of_nonneg_left hu₀x (sub_nonneg.mpr hd_mem.2)
    have h2 : deriv (regMax ε) (g x) * (-B.eval₂ x v (J x v)) ≤
        deriv (regMax ε) (g x) * (u₀.eval₂ x v (J x v) + (realIDelDelBar E g).eval₂ x v (J x v)) :=
      mul_le_mul_of_nonneg_left hgx hd_mem.1
    linarith
  exact hcomb.trans (add_le_add le_rfl hcomp)

end ManifoldDDbarChainRule

/-! ### Part 3: Explicit Complex Hessian of the Logarithmic Bump on `ℂ × ℂ` -/

section LogQuadBump

private def quadForm2 (a b : ℝ) (z : ℂ × ℂ) : ℝ :=
  a * (z.1.re * z.1.re + z.1.im * z.1.im) + b * (z.2.re * z.2.re + z.2.im * z.2.im)

private lemma quadForm2_eq_normSq (a b : ℝ) (z : ℂ × ℂ) :
    quadForm2 a b z = a * ‖z.1‖ ^ 2 + b * ‖z.2‖ ^ 2 := by
  simp only [quadForm2, Complex.sq_norm, Complex.normSq_apply]

private lemma quadForm2_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℂ × ℂ) :
    0 ≤ quadForm2 a b z := by
  rw [quadForm2_eq_normSq]
  positivity

private lemma contDiff_quadForm2 (a b : ℝ) : ContDiff ℝ ∞ (quadForm2 a b) := by
  have hre1 : ContDiff ℝ ∞ (fun z : ℂ × ℂ ↦ z.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
  have him1 : ContDiff ℝ ∞ (fun z : ℂ × ℂ ↦ z.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
  have hre2 : ContDiff ℝ ∞ (fun z : ℂ × ℂ ↦ z.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have him2 : ContDiff ℝ ∞ (fun z : ℂ × ℂ ↦ z.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.mul ((hre1.mul hre1).add (him1.mul him1))).add
    (contDiff_const.mul ((hre2.mul hre2).add (him2.mul him2)))

private def quadForm2Lin1 (a b : ℝ) (z : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] ℝ :=
  (2 * a * z.1.re) • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
    (2 * a * z.1.im) • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
    (2 * b * z.2.re) • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) +
    (2 * b * z.2.im) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

private lemma quadForm2Lin1_apply (a b : ℝ) (z w : ℂ × ℂ) :
    quadForm2Lin1 a b z w =
      2 * a * (z.1.re * w.1.re + z.1.im * w.1.im) +
        2 * b * (z.2.re * w.2.re + z.2.im * w.2.im) := by
  simp only [quadForm2Lin1, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_quadForm2 (a b : ℝ) (z : ℂ × ℂ) :
    HasFDerivAt (quadForm2 a b) (quadForm2Lin1 a b z) z := by
  have hre1 : HasFDerivAt (fun w : ℂ × ℂ ↦ w.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) z :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have him1 : HasFDerivAt (fun w : ℂ × ℂ ↦ w.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) z :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have hre2 : HasFDerivAt (fun w : ℂ × ℂ ↦ w.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) z :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have him2 : HasFDerivAt (fun w : ℂ × ℂ ↦ w.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) z :=
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have hsq1 := ((hre1.fun_mul hre1).add (him1.fun_mul him1)).const_mul a
  have hsq2 := ((hre2.fun_mul hre2).add (him2.fun_mul him2)).const_mul b
  refine (hsq1.add hsq2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [quadForm2Lin1_apply]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul]
  ring

/-- Logarithmic quadratic bump function `z ↦ ε * log (1 + ε⁻¹ * (a * ‖z.1‖² + b * ‖z.2‖²))` on
`ℂ × ℂ`. -/
def logQuadBump (a b ε : ℝ) (z : ℂ × ℂ) : ℝ :=
  ε * Real.log (1 + ε⁻¹ * (a * ‖z.1‖ ^ 2 + b * ‖z.2‖ ^ 2))

/-- Definitional formula for `TauCeti.logQuadBump`. -/
theorem logQuadBump_def (a b ε : ℝ) (z : ℂ × ℂ) :
    logQuadBump a b ε z = ε * Real.log (1 + ε⁻¹ * (a * ‖z.1‖ ^ 2 + b * ‖z.2‖ ^ 2)) := (rfl)

/-- Evaluation of `TauCeti.logQuadBump` at the origin vanishes. -/
@[simp]
theorem logQuadBump_zero (a b ε : ℝ) : logQuadBump a b ε 0 = 0 := by
  simp [logQuadBump_def]

private lemma logQuadBump_eq_quadForm2 (a b ε : ℝ) (z : ℂ × ℂ) :
    logQuadBump a b ε z = ε * Real.log (1 + ε⁻¹ * quadForm2 a b z) := by
  rw [logQuadBump_def, quadForm2_eq_normSq]

/-- Smoothness of the logarithmic quadratic bump `logQuadBump a b ε` on `ℂ × ℂ` for `0 < a`,
`0 < b`, and `0 < ε`. -/
theorem contDiff_logQuadBump {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    ContDiff ℝ ∞ (logQuadBump a b ε) := by
  have heq : logQuadBump a b ε = fun z ↦ ε * Real.log (1 + ε⁻¹ * quadForm2 a b z) :=
    funext (logQuadBump_eq_quadForm2 a b ε)
  rw [heq, contDiff_iff_contDiffAt]
  intro z
  have hden : 1 + ε⁻¹ * quadForm2 a b z ≠ 0 := by
    have hq := quadForm2_nonneg ha.le hb.le z
    have hpos : 0 < 1 + ε⁻¹ * quadForm2 a b z := by positivity
    exact hpos.ne'
  have harg : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ ↦ 1 + ε⁻¹ * quadForm2 a b w) z :=
    (contDiff_const.add (contDiff_const.mul (contDiff_quadForm2 a b))).contDiffAt
  exact contDiffAt_const.mul (harg.log hden)

/-- Bundled smooth map `ℂ × ℂ → ℝ` corresponding to `TauCeti.logQuadBump`. -/
def logQuadBumpMap (a b ε : ℝ) (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨logQuadBump a b ε, (contDiff_logQuadBump ha hb hε).contMDiff⟩

/-- Pointwise coercion of `TauCeti.logQuadBumpMap`. -/
@[simp]
theorem logQuadBumpMap_apply (a b ε : ℝ) (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (z : ℂ × ℂ) :
    logQuadBumpMap a b ε ha hb hε z = logQuadBump a b ε z := (rfl)

private lemma fromTangentSpace_ofComplexManifold_prod (z : ℂ × ℂ)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) z) :
    NormedSpace.fromTangentSpace z
        (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) z v) =
      Complex.I • NormedSpace.fromTangentSpace z v :=
  (NormedSpace.fromTangentSpace_apply z _).trans
    (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) (M := ℂ × ℂ) z v)

private lemma realIDelDelBar_logQuadBump_exact (a b ε : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) (z v : ℂ × ℂ) :
    let q : ℝ := a * ‖z.1‖ ^ 2 + b * ‖z.2‖ ^ 2
    let qv : ℝ := a * ‖v.1‖ ^ 2 + b * ‖v.2‖ ^ 2
    let l1 : ℝ := a * (z.1.re * v.1.re + z.1.im * v.1.im) +
      b * (z.2.re * v.2.re + z.2.im * v.2.im)
    let l2 : ℝ := a * (z.1.im * v.1.re - z.1.re * v.1.im) +
      b * (z.2.im * v.2.re - z.2.re * v.2.im)
    (realIDelDelBar (ℂ × ℂ) (logQuadBumpMap a b ε ha hb hε)).eval₂ z v (Complex.I • v) =
      2 * (1 + ε⁻¹ * q)⁻¹ ^ 2 * (qv + ε⁻¹ * (q * qv - (l1 ^ 2 + l2 ^ 2))) := by
  intro q qv l1 l2
  let φ := logQuadBumpMap a b ε ha hb hε
  let denom : (ℂ × ℂ) → ℝ := fun w ↦ 1 + ε⁻¹ * quadForm2 a b w
  have hden_pos (w : ℂ × ℂ) : 0 < denom w := by
    have hq := quadForm2_nonneg ha.le hb.le w
    dsimp [denom]
    positivity
  have hden_fderiv (w : ℂ × ℂ) : HasFDerivAt denom (ε⁻¹ • quadForm2Lin1 a b w) w :=
    ((hasFDerivAt_const (1 : ℝ) w).add ((hasFDerivAt_quadForm2 a b w).const_mul ε⁻¹)).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by simp)
  have hφ_fderiv (w : ℂ × ℂ) (u : ℂ × ℂ) :
      fderiv ℝ φ w u = (denom w)⁻¹ * quadForm2Lin1 a b w u := by
    have hfn : (φ : ℂ × ℂ → ℝ) = fun y ↦ ε * Real.log (denom y) :=
      funext (logQuadBump_eq_quadForm2 a b ε)
    have hd_log : HasDerivAt Real.log (denom w)⁻¹ (denom w) :=
      Real.hasDerivAt_log (hden_pos w).ne'
    have hd_comp := ((hd_log.comp_hasFDerivAt w (hden_fderiv w)).const_mul ε)
    have hfun : (fun y ↦ ε * (Real.log ∘ denom) y) = fun y ↦ ε * Real.log (denom y) := rfl
    rw [hfun] at hd_comp
    rw [hfn, hd_comp.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, ← mul_assoc ε, mul_inv_cancel₀ hε.ne', one_mul]
  let Θ : (ℂ × ℂ) → (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ := (realHalfDC (ℂ × ℂ) φ).1
  have hdΘ : Differentiable ℝ Θ :=
    (isSmoothForm_modelSpace_iff.1 (realHalfDC (ℂ × ℂ) φ).isSmoothForm).differentiable (by simp)
  have hΘ_apply (w u : ℂ × ℂ) :
      Θ w (fun _ ↦ u) = -(2⁻¹ : ℝ) * (denom w)⁻¹ * quadForm2Lin1 a b w (Complex.I • u) := by
    have hu : (fun _ : Fin 1 ↦ (u : TangentSpace 𝓘(ℝ, ℂ × ℂ) w)) =
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u] := by
      ext i <;> fin_cases i <;> rfl
    change (realHalfDC (ℂ × ℂ) φ).1 w (fun _ ↦ u) = _
    rw [hu, realHalfDC_apply, mvfderiv_eq_fderiv_apply]
    have hJu : (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) w
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u) : ℂ × ℂ) = Complex.I • u :=
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) w _).symm.trans
        (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) (M := ℂ × ℂ) w u)
    rw [hJu, hφ_fderiv w (Complex.I • u)]
    ring
  let g1 : (ℂ × ℂ) → ℝ := fun w ↦ Θ w (fun _ ↦ Complex.I • v)
  let g2 : (ℂ × ℂ) → ℝ := fun w ↦ Θ w (fun _ ↦ v)
  have hlin_diff (u : ℂ × ℂ) (w : ℂ × ℂ) :
      HasFDerivAt (fun y : ℂ × ℂ ↦ quadForm2Lin1 a b y u) (quadForm2Lin1 a b u) w := by
    have hre1 : HasFDerivAt (fun y : ℂ × ℂ ↦ y.1.re)
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) w :=
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
    have him1 : HasFDerivAt (fun y : ℂ × ℂ ↦ y.1.im)
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) w :=
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
    have hre2 : HasFDerivAt (fun y : ℂ × ℂ ↦ y.2.re)
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) w :=
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
    have him2 : HasFDerivAt (fun y : ℂ × ℂ ↦ y.2.im)
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) w :=
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
    have hd := (((hre1.const_mul (2 * a * u.1.re)).add
        (him1.const_mul (2 * a * u.1.im))).add
      ((hre2.const_mul (2 * b * u.2.re)).add
        (him2.const_mul (2 * b * u.2.im))))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · rw [quadForm2Lin1_apply]
      simp only [Pi.add_apply]
      ring
    · refine ContinuousLinearMap.ext fun d ↦ ?_
      rw [quadForm2Lin1_apply]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
        Complex.imCLM_apply, smul_eq_mul]
      ring
  have hder (u : ℂ × ℂ) (d : ℂ × ℂ) :
      fderiv ℝ (fun w : ℂ × ℂ ↦ Θ w (fun _ ↦ u)) z d =
        -(2⁻¹ : ℝ) * ((denom z)⁻¹ * quadForm2Lin1 a b (Complex.I • u) d -
          ε⁻¹ * (denom z)⁻¹ ^ 2 * quadForm2Lin1 a b z d * quadForm2Lin1 a b z (Complex.I • u)) := by
    have hinv : HasFDerivAt (fun w : ℂ × ℂ ↦ (denom w)⁻¹)
        ((-(denom z)⁻¹ ^ 2) • (ε⁻¹ • quadForm2Lin1 a b z)) z := by
      have hd_inv : HasDerivAt Inv.inv (-(denom z ^ 2)⁻¹) (denom z) :=
        hasDerivAt_inv (hden_pos z).ne'
      refine (hd_inv.comp_hasFDerivAt z (hden_fderiv z)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun y ↦ ?_
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inv_pow]
    have hprod := (hinv.fun_mul (hlin_diff (Complex.I • u) z)).const_mul (-(2⁻¹ : ℝ))
    have hfn : (fun w : ℂ × ℂ ↦ Θ w (fun _ ↦ u)) =
        fun w ↦ -(2⁻¹ : ℝ) * ((denom w)⁻¹ * quadForm2Lin1 a b w (Complex.I • u)) := by
      funext w
      rw [hΘ_apply w u, mul_assoc]
    rw [hfn, hprod.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, smul_eq_mul]
    ring
  have heval_step :
      (realIDelDelBar (ℂ × ℂ) φ).eval₂ z v (Complex.I • v) =
        fderiv ℝ g1 z v - fderiv ℝ g2 z (Complex.I • v) := by
    change (realIDelDelBar (ℂ × ℂ) φ).eval₂ z
        ((NormedSpace.fromTangentSpace z).symm v)
        ((NormedSpace.fromTangentSpace z).symm (Complex.I • v)) =
      fderiv ℝ g1 z v - fderiv ℝ g2 z (Complex.I • v)
    rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar]
    have hv_eq : (![(NormedSpace.fromTangentSpace z).symm v,
          (NormedSpace.fromTangentSpace z).symm (Complex.I • v)] :
          Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℂ) z) = ![v, Complex.I • v] := by
      ext i
      fin_cases i <;> rfl
    rw [hv_eq]
    exact ((congrArg (fun A : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![v, Complex.I • v])
      (mextDeriv_eq_extDeriv (realHalfDC (ℂ × ℂ) φ).1 z)).trans
      (extDeriv_apply_pair_of_differentiableAt (hdΘ z) v (Complex.I • v)))
  rw [heval_step]
  change fderiv ℝ (fun w : ℂ × ℂ ↦ Θ w (fun _ ↦ Complex.I • v)) z v -
      fderiv ℝ (fun w : ℂ × ℂ ↦ Θ w (fun _ ↦ v)) z (Complex.I • v) = _
  rw [hder (Complex.I • v) v, hder v (Complex.I • v)]
  have hIsmul : Complex.I • (Complex.I • v) = -v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [hIsmul]
  have hL_neg : quadForm2Lin1 a b (-v) v = -quadForm2Lin1 a b v v := by
    rw [quadForm2Lin1_apply, quadForm2Lin1_apply]
    simp only [Prod.fst_neg, Prod.snd_neg, Complex.neg_re, Complex.neg_im]
    ring
  have hL_neg_r : quadForm2Lin1 a b z (-v) = -quadForm2Lin1 a b z v := by
    rw [quadForm2Lin1_apply, quadForm2Lin1_apply]
    simp only [Prod.fst_neg, Prod.snd_neg, Complex.neg_re, Complex.neg_im]
    ring
  have hL_Iv_Iv : quadForm2Lin1 a b (Complex.I • v) (Complex.I • v) = 2 * qv := by
    rw [quadForm2Lin1_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.I_mul, Complex.sq_norm,
      Complex.normSq_apply, qv]
    ring
  have hden_val : denom z = 1 + ε⁻¹ * q := by
    dsimp [denom, q]
    rw [← quadForm2_eq_normSq]
  have hLvv : quadForm2Lin1 a b v v = 2 * qv := by
    rw [quadForm2Lin1_apply]
    simp only [Complex.sq_norm, Complex.normSq_apply, qv]
    ring
  have hL_zv : quadForm2Lin1 a b z v = 2 * l1 := by
    rw [quadForm2Lin1_apply]
    dsimp [l1]
    ring
  have hL_zIv : quadForm2Lin1 a b z (Complex.I • v) = 2 * l2 := by
    rw [quadForm2Lin1_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.I_mul, l2]
    ring
  rw [hL_neg, hL_neg_r, hL_Iv_Iv, hLvv, hL_zv, hL_zIv, hden_val]
  have hdn : (1 + ε⁻¹ * q) ≠ 0 := by
    have hq := quadForm2_nonneg ha.le hb.le z
    rw [quadForm2_eq_normSq] at hq
    positivity
  field_simp [hdn]
  ring

/-- **Exact evaluation at the origin:** at `z = 0`, the real `(1, 1)`-form of `logQuadBump a b ε`
equals `2 * (a * ‖v.1‖² + b * ‖v.2‖²)`, independent of `ε > 0`. -/
theorem realIDelDelBar_logQuadBump_zero {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    (v : ℂ × ℂ) :
    (realIDelDelBar (ℂ × ℂ) (logQuadBumpMap a b ε ha hb hε)).eval₂ 0 v (Complex.I • v) =
      2 * (a * ‖v.1‖ ^ 2 + b * ‖v.2‖ ^ 2) := by
  rw [realIDelDelBar_logQuadBump_exact a b ε ha hb hε 0 v]
  simp

/-- **Global plurisubharmonicity of `logQuadBump`:** for all `z, v : ℂ × ℂ`, the complex Hessian
form `(realIDelDelBar (ℂ × ℂ) (logQuadBumpMap a b ε ...)).eval₂ z v (I • v)` is nonnegative. -/
theorem realIDelDelBar_logQuadBump_nonneg {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    (z v : ℂ × ℂ) :
    0 ≤ (realIDelDelBar (ℂ × ℂ) (logQuadBumpMap a b ε ha hb hε)).eval₂ z v (Complex.I • v) := by
  rw [realIDelDelBar_logQuadBump_exact a b ε ha hb hε z v]
  have hlag : (a * ‖z.1‖ ^ 2 + b * ‖z.2‖ ^ 2) * (a * ‖v.1‖ ^ 2 + b * ‖v.2‖ ^ 2) -
      ((a * (z.1.re * v.1.re + z.1.im * v.1.im) + b * (z.2.re * v.2.re + z.2.im * v.2.im)) ^ 2 +
        (a * (z.1.im * v.1.re - z.1.re * v.1.im) +
          b * (z.2.im * v.2.re - z.2.re * v.2.im)) ^ 2) =
      a * b * ((z.1.re * v.2.re - z.1.im * v.2.im - (z.2.re * v.1.re - z.2.im * v.1.im)) ^ 2 +
        (z.1.re * v.2.im + z.1.im * v.2.re - (z.2.re * v.1.im + z.2.im * v.1.re)) ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hlag]
  positivity

/-- **Uniform `O(ε / r²)` upper bound away from the origin:** whenever `0 < r` and
`r ^ 2 ≤ a * ‖z.1‖ ^ 2 + b * ‖z.2‖ ^ 2`, the complex Hessian of `logQuadBump` is bounded above by
`2 * ε / r ^ 2 * (a * ‖v.1‖ ^ 2 + b * ‖v.2‖ ^ 2)`. -/
theorem realIDelDelBar_logQuadBump_le_off_zero_quad {a b ε r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) (hr : 0 < r) {z : ℂ × ℂ} (hz : r ^ 2 ≤ a * ‖z.1‖ ^ 2 + b * ‖z.2‖ ^ 2)
    (v : ℂ × ℂ) :
    (realIDelDelBar (ℂ × ℂ) (logQuadBumpMap a b ε ha hb hε)).eval₂ z v (Complex.I • v) ≤
      2 * ε / r ^ 2 * (a * ‖v.1‖ ^ 2 + b * ‖v.2‖ ^ 2) := by
  rw [realIDelDelBar_logQuadBump_exact a b ε ha hb hε z v]
  set q := a * ‖z.1‖ ^ 2 + b * ‖z.2‖ ^ 2
  set qv := a * ‖v.1‖ ^ 2 + b * ‖v.2‖ ^ 2
  have hden_pos : 0 < 1 + ε⁻¹ * q := by positivity
  have hq_pos : 0 < q := lt_of_lt_of_le (sq_pos_of_pos hr) hz
  have hdrop : qv + ε⁻¹ * (q * qv -
      ((a * (z.1.re * v.1.re + z.1.im * v.1.im) + b * (z.2.re * v.2.re + z.2.im * v.2.im)) ^ 2 +
        (a * (z.1.im * v.1.re - z.1.re * v.1.im) +
          b * (z.2.im * v.2.re - z.2.re * v.2.im)) ^ 2)) ≤
      (1 + ε⁻¹ * q) * qv := by
    have hsq : 0 ≤ (a * (z.1.re * v.1.re + z.1.im * v.1.im) +
        b * (z.2.re * v.2.re + z.2.im * v.2.im)) ^ 2 +
      (a * (z.1.im * v.1.re - z.1.re * v.1.im) +
        b * (z.2.im * v.2.re - z.2.re * v.2.im)) ^ 2 := by positivity
    nlinarith [inv_nonneg.mpr hε.le]
  calc
    2 * (1 + ε⁻¹ * q)⁻¹ ^ 2 * (qv + ε⁻¹ * (q * qv - _))
        ≤ 2 * (1 + ε⁻¹ * q)⁻¹ ^ 2 * ((1 + ε⁻¹ * q) * qv) := by
            gcongr
    _ = 2 * (1 + ε⁻¹ * q)⁻¹ * qv := by
            field_simp [hden_pos.ne']
    _ ≤ 2 * (ε⁻¹ * q)⁻¹ * qv := by
            gcongr
            linarith
    _ = 2 * ε / q * qv := by
            field_simp [hε.ne', hq_pos.ne']
    _ ≤ 2 * ε / r ^ 2 * qv := by
            gcongr

/-- **Uniform `O(ε / r²)` norm bound away from `0`:** whenever `0 < r ≤ ‖z‖` on `ℂ × ℂ`,
`(realIDelDelBar (ℂ × ℂ) (logQuadBumpMap a b ε ...)).eval₂ z v (I • v)` is bounded by
`2 * (min a b)⁻¹ * ε / r ^ 2 * (a * ‖v.1‖ ^ 2 + b * ‖v.2‖ ^ 2)`. -/
theorem realIDelDelBar_logQuadBump_le_off_zero {a b ε r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) (hr : 0 < r) {z : ℂ × ℂ} (hz : r ≤ ‖z‖) (v : ℂ × ℂ) :
    (realIDelDelBar (ℂ × ℂ) (logQuadBumpMap a b ε ha hb hε)).eval₂ z v (Complex.I • v) ≤
      2 * (min a b)⁻¹ * ε / r ^ 2 * (a * ‖v.1‖ ^ 2 + b * ‖v.2‖ ^ 2) := by
  have hm : 0 < min a b := lt_min ha hb
  have hnorm_sq : r ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
  have hprod : ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax]
    · linarith [sq_nonneg ‖z.2‖]
    · linarith [sq_nonneg ‖z.1‖]
  have hq : min a b * r ^ 2 ≤ a * ‖z.1‖ ^ 2 + b * ‖z.2‖ ^ 2 := by
    calc
      min a b * r ^ 2 ≤ min a b * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hnorm_sq.trans hprod) hm.le
      _ = min a b * ‖z.1‖ ^ 2 + min a b * ‖z.2‖ ^ 2 := mul_add _ _ _
      _ ≤ a * ‖z.1‖ ^ 2 + b * ‖z.2‖ ^ 2 := by
            gcongr
            · exact min_le_left a b
            · exact min_le_right a b
  have hr2 : (r * Real.sqrt (min a b)) ^ 2 ≤ a * ‖z.1‖ ^ 2 + b * ‖z.2‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hm.le, mul_comm]
    exact hq
  have hbound := realIDelDelBar_logQuadBump_le_off_zero_quad ha hb hε
    (mul_pos hr (Real.sqrt_pos.mpr hm)) hr2 v
  have hconst : 2 * ε / (r * Real.sqrt (min a b)) ^ 2 = 2 * (min a b)⁻¹ * ε / r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hm.le]
    field_simp [hr.ne', hm.ne']
  rwa [hconst] at hbound

private def prodStdKahlerBilin : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) -
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
    ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) -
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))

/-- The standard Euclidean Kähler two-form `dx₁ ∧ dy₁ + dx₂ ∧ dy₂` on `ℂ × ℂ`. -/
def prodStdKahlerForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  SmoothTwoForm.const prodStdKahlerBilin

/-- Definitional formula for `TauCeti.prodStdKahlerForm`. -/
theorem prodStdKahlerForm_def :
    prodStdKahlerForm = SmoothTwoForm.const
      ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight
          (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) -
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight
          (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
        ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight
            (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) -
          (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight
            (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))) := (rfl)

private lemma prodStdKahlerBilin_apply (u w : ℂ × ℂ) :
    prodStdKahlerBilin u w = u.1.re * w.1.im - u.1.im * w.1.re +
      (u.2.re * w.2.im - u.2.im * w.2.re) := by
  simp only [prodStdKahlerBilin, add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]

private lemma prodStdKahlerBilin_diag (u : ℂ × ℂ) : prodStdKahlerBilin u u = 0 := by
  rw [prodStdKahlerBilin_apply]
  ring

/-- Pointwise bilinear evaluation of `TauCeti.prodStdKahlerForm` on `ℂ × ℂ`. -/
theorem prodStdKahlerForm_eval₂ (z : ℂ × ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) z) :
    prodStdKahlerForm.eval₂ z v w =
      (NormedSpace.fromTangentSpace z v).1.re * (NormedSpace.fromTangentSpace z w).1.im -
        (NormedSpace.fromTangentSpace z v).1.im * (NormedSpace.fromTangentSpace z w).1.re +
        ((NormedSpace.fromTangentSpace z v).2.re * (NormedSpace.fromTangentSpace z w).2.im -
          (NormedSpace.fromTangentSpace z v).2.im * (NormedSpace.fromTangentSpace z w).2.re) := by
  change (SmoothTwoForm.const prodStdKahlerBilin).eval₂ z v w = _
  rw [SmoothTwoForm.const_apply prodStdKahlerBilin prodStdKahlerBilin_diag,
    prodStdKahlerBilin_apply]

/-- The standard Euclidean two-form `prodStdKahlerForm` is Kähler on `ℂ × ℂ`. -/
theorem isKahler_prodStdKahlerForm : prodStdKahlerForm.IsKahlerForm (ℂ × ℂ) := by
  rw [SmoothTwoForm.isKahlerForm_iff]
  change (SmoothTwoForm.const prodStdKahlerBilin).IsClosed ∧
    (SmoothTwoForm.const prodStdKahlerBilin).Compatible
      (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ))
  refine ⟨SmoothTwoForm.isClosed_const _, ⟨?_, ?_⟩⟩
  · rw [SmoothTwoForm.invariant_iff]
    intro z v w
    change prodStdKahlerForm.eval₂ z _ _ = prodStdKahlerForm.eval₂ z v w
    rw [prodStdKahlerForm_eval₂, prodStdKahlerForm_eval₂,
      fromTangentSpace_ofComplexManifold_prod, fromTangentSpace_ofComplexManifold_prod]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.I_mul]
    ring
  · rw [SmoothTwoForm.tames_iff]
    intro z v hv
    change 0 < prodStdKahlerForm.eval₂ z v _
    rw [prodStdKahlerForm_eval₂, fromTangentSpace_ofComplexManifold_prod]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.I_mul]
    have hsimp : (NormedSpace.fromTangentSpace z v).1.re * (NormedSpace.fromTangentSpace z v).1.re -
        (NormedSpace.fromTangentSpace z v).1.im * -(NormedSpace.fromTangentSpace z v).1.im +
        ((NormedSpace.fromTangentSpace z v).2.re * (NormedSpace.fromTangentSpace z v).2.re -
          (NormedSpace.fromTangentSpace z v).2.im * -(NormedSpace.fromTangentSpace z v).2.im) =
        ‖(NormedSpace.fromTangentSpace z v).1‖ ^ 2 +
          ‖(NormedSpace.fromTangentSpace z v).2‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hsimp]
    have hv' : NormedSpace.fromTangentSpace z v ≠ 0 :=
      fun h0 ↦ hv ((NormedSpace.fromTangentSpace z).injective (h0.trans (map_zero _).symm))
    have hpos : 0 < ‖(NormedSpace.fromTangentSpace z v).1‖ ^ 2 +
        ‖(NormedSpace.fromTangentSpace z v).2‖ ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : ‖(NormedSpace.fromTangentSpace z v).1‖ = 0 := by
        nlinarith [sq_nonneg ‖(NormedSpace.fromTangentSpace z v).2‖]
      have h2 : ‖(NormedSpace.fromTangentSpace z v).2‖ = 0 := by
        nlinarith [sq_nonneg ‖(NormedSpace.fromTangentSpace z v).1‖]
      rw [norm_eq_zero] at h1 h2
      exact hv' (Prod.ext h1 h2)
    exact hpos

/-- **Signature `(1, 1)` witness on `ℂ × ℂ`:** for `a = 1`, `b = 1/4`, and `ε > 0`, adding
`-realIDelDelBar (logQuadBumpMap 1 (1/4) ε ...)` to `prodStdKahlerForm` is strictly negative
at `(1, 0)` (value `-1`) and strictly positive at `(0, 1)` (value `1/2`) at the origin `z = 0`. -/
theorem logQuadBump_neg_add_std_signature {ε : ℝ} (hε : 0 < ε) :
    let φ := logQuadBumpMap 1 (4⁻¹ : ℝ) ε one_pos (by norm_num) hε
    let η : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) := prodStdKahlerForm - realIDelDelBar (ℂ × ℂ) φ
    η.eval₂ (0 : ℂ × ℂ) ((1, 0) : ℂ × ℂ) (Complex.I • ((1, 0) : ℂ × ℂ)) < 0 ∧
      0 < η.eval₂ (0 : ℂ × ℂ) ((0, 1) : ℂ × ℂ) (Complex.I • ((0, 1) : ℂ × ℂ)) := by
  intro φ η
  have heval (v : ℂ × ℂ) :
      η.eval₂ (0 : ℂ × ℂ) v (Complex.I • v) =
        (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) - 2 * (1 * ‖v.1‖ ^ 2 + (4⁻¹ : ℝ) * ‖v.2‖ ^ 2) := by
    have hsub : η.eval₂ (0 : ℂ × ℂ) v (Complex.I • v) =
        prodStdKahlerForm.eval₂ (0 : ℂ × ℂ)
            ((NormedSpace.fromTangentSpace (0 : ℂ × ℂ)).symm v)
            ((NormedSpace.fromTangentSpace (0 : ℂ × ℂ)).symm (Complex.I • v)) -
          (realIDelDelBar (ℂ × ℂ) φ).eval₂ (0 : ℂ × ℂ) v (Complex.I • v) := by
      change (prodStdKahlerForm + -realIDelDelBar (ℂ × ℂ) φ).eval₂ (0 : ℂ × ℂ)
          ((NormedSpace.fromTangentSpace (0 : ℂ × ℂ)).symm v)
          ((NormedSpace.fromTangentSpace (0 : ℂ × ℂ)).symm (Complex.I • v)) = _
      rw [SmoothBundleForm.eval₂_add, SmoothBundleForm.eval₂_neg, ← sub_eq_add_neg]
      rfl
    rw [hsub]
    have hstd : prodStdKahlerForm.eval₂ (0 : ℂ × ℂ)
        ((NormedSpace.fromTangentSpace (0 : ℂ × ℂ)).symm v)
        ((NormedSpace.fromTangentSpace (0 : ℂ × ℂ)).symm (Complex.I • v)) =
        ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
      rw [prodStdKahlerForm_eval₂]
      change v.1.re * (Complex.I • v).1.im - v.1.im * (Complex.I • v).1.re +
        (v.2.re * (Complex.I • v).2.im - v.2.im * (Complex.I • v).2.re) =
        ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.I_mul, Complex.sq_norm,
        Complex.normSq_apply]
      ring
    rw [hstd]
    have hlog :=
      realIDelDelBar_logQuadBump_zero (a := 1) (b := (4⁻¹ : ℝ)) one_pos (by norm_num) hε v
    rw [hlog]
  constructor
  · rw [heval ((1, 0) : ℂ × ℂ)]
    norm_num
  · rw [heval ((0, 1) : ℂ × ℂ)]
    norm_num

end LogQuadBump

/-! ### Part 4: Rank-1 `(1, 1)`-Form Nilpotency, Radial Integrals, and `[Nontrivial]` Witnesses -/

section RankOneAndRadialIntegrals

section RankOneForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Pointwise rank-1 `(1, 1)`-form `(u, v) ↦ (L u).re * (L v).im - (L v).re * (L u).im`
associated to a continuous `ℂ`-linear functional `L : E →L[ℂ] ℂ`. -/
def rankOneForm (L : E →L[ℂ] ℂ) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedge
    (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      (Complex.reCLM.comp (L.restrictScalars ℝ)))
    (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      (Complex.imCLM.comp (L.restrictScalars ℝ)))

/-- Definitional formula for `TauCeti.rankOneForm`. -/
theorem rankOneForm_def (L : E →L[ℂ] ℂ) :
    rankOneForm L =
      ContinuousAlternatingMap.wedge
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
          (Complex.reCLM.comp (L.restrictScalars ℝ)))
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
          (Complex.imCLM.comp (L.restrictScalars ℝ))) := (rfl)

/-- Evaluation of `TauCeti.rankOneForm` on two tangent vectors `u, v : E`. -/
@[simp]
theorem rankOneForm_apply (L : E →L[ℂ] ℂ) (u v : E) :
    rankOneForm L ![u, v] = (L u).re * (L v).im - (L v).re * (L u).im := by
  simp [rankOneForm_def, ContinuousAlternatingMap.wedge_apply_one_one,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]

/-- Evaluation of `TauCeti.rankOneForm` on `(v, i • v)` equals `‖L v‖ ^ 2`. -/
theorem rankOneForm_apply_I (L : E →L[ℂ] ℂ) (v : E) :
    rankOneForm L ![v, Complex.I • v] = ‖L v‖ ^ 2 := by
  rw [rankOneForm_apply, map_smul, smul_eq_mul, Complex.I_mul, Complex.sq_norm,
    Complex.normSq_apply]
  ring

/-- `TauCeti.rankOneForm L` is invariant under complex multiplication `v ↦ i • v`. -/
theorem rankOneForm_invariant (L : E →L[ℂ] ℂ) (u v : E) :
    rankOneForm L ![Complex.I • u, Complex.I • v] = rankOneForm L ![u, v] := by
  rw [rankOneForm_apply, rankOneForm_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    Complex.I_mul, Complex.I_mul]
  ring

/-- `TauCeti.rankOneForm L` is positive semidefinite along complex lines:
`0 ≤ rankOneForm L ![v, i • v]`. -/
theorem rankOneForm_nonneg (L : E →L[ℂ] ℂ) (v : E) :
    0 ≤ rankOneForm L ![v, Complex.I • v] := by
  rw [rankOneForm_apply_I]
  exact sq_nonneg _

/-- **Exterior square nilpotency of rank-1 `(1, 1)`-forms:**
`pairedWedge (mul) (rankOneForm L) (rankOneForm L) = 0`. -/
@[simp]
theorem rankOneForm_wedge_self (L : E →L[ℂ] ℂ) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (rankOneForm L) (rankOneForm L) = 0 := by
  ext v
  rw [show v = ![v 0, v 1, v 2, v 3] from (FinVec.etaExpand_eq v).symm,
    ContinuousAlternatingMap.pairedWedge_mul_apply_two_two]
  change (rankOneForm L) ![v 0, v 1] * (rankOneForm L) ![v 2, v 3] -
      (rankOneForm L) ![v 0, v 2] * (rankOneForm L) ![v 1, v 3] +
    (rankOneForm L) ![v 0, v 3] * (rankOneForm L) ![v 1, v 2] +
    (rankOneForm L) ![v 1, v 2] * (rankOneForm L) ![v 0, v 3] -
    (rankOneForm L) ![v 1, v 3] * (rankOneForm L) ![v 0, v 2] +
    (rankOneForm L) ![v 2, v 3] * (rankOneForm L) ![v 0, v 1] = 0
  simp only [rankOneForm_apply]
  ring

end RankOneForm

section RadialLelongIntegrals

/-- **First radial Lelong–Poincaré integral:** for `0 < ε`,
`∫ r in Ioi 0, 2 * ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2 = 1`. -/
theorem integral_radial_lelong_one {ε : ℝ} (hε : 0 < ε) :
    ∫ r in Set.Ioi (0 : ℝ), 2 * ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2 = 1 := by
  let F : ℝ → ℝ := fun r ↦ -ε ^ 2 * (r ^ 2 + ε ^ 2)⁻¹
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (2 * ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2) r := fun r _ ↦ by
    have hne : r ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ε ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).add_const (ε ^ 2))
    have hinv : HasDerivAt (fun y : ℝ ↦ (y ^ 2 + ε ^ 2)⁻¹)
        (-(2 * r) / (r ^ 2 + ε ^ 2) ^ 2) r :=
      hden.fun_inv hne
    have hmul : HasDerivAt F (-ε ^ 2 * (-(2 * r) / (r ^ 2 + ε ^ 2) ^ 2)) r :=
      hinv.const_mul (-ε ^ 2)
    refine hmul.congr_deriv ?_
    field_simp [hne]
  have hnonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ 2 * ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2 :=
    fun r hr ↦ by
      have hr0 : 0 ≤ r := hr.out.le
      positivity
  have htend : Filter.Tendsto F Filter.atTop (𝓝 0) := by
    have htop : Filter.Tendsto (fun r : ℝ ↦ r ^ 2 + ε ^ 2) Filter.atTop Filter.atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
    have hinv0 : Filter.Tendsto (fun r : ℝ ↦ (r ^ 2 + ε ^ 2)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htop
    simpa only [F, mul_zero] using (tendsto_const_nhds (x := -ε ^ 2)).mul hinv0
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  have hF0 : F 0 = -1 := by
    simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    field_simp [hε.ne']
  rw [hint, hF0]
  norm_num

/-- **Second radial Lelong–Poincaré integral:** for `0 < ε`,
`∫ r in Ioi 0, 2 * ε ^ 4 * r / (r ^ 2 + ε ^ 2) ^ 3 = 1 / 2`. -/
theorem integral_radial_lelong_half {ε : ℝ} (hε : 0 < ε) :
    ∫ r in Set.Ioi (0 : ℝ), 2 * ε ^ 4 * r / (r ^ 2 + ε ^ 2) ^ 3 = 1 / 2 := by
  let G : ℝ → ℝ := fun r ↦ -ε ^ 4 * (2 * (r ^ 2 + ε ^ 2) ^ 2)⁻¹
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt G (2 * ε ^ 4 * r / (r ^ 2 + ε ^ 2) ^ 3) r := fun r _ ↦ by
    have hne : r ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hden1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ε ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).add_const (ε ^ 2))
    have hden2 : HasDerivAt (fun y : ℝ ↦ 2 * (y ^ 2 + ε ^ 2) ^ 2)
        (2 * (2 * (r ^ 2 + ε ^ 2) * (2 * r))) r := by
      have hsq : HasDerivAt (fun y : ℝ ↦ (y ^ 2 + ε ^ 2) ^ 2)
          (2 * (r ^ 2 + ε ^ 2) * (2 * r)) r := by
        simpa using hden1.fun_pow 2
      exact hsq.const_mul (2 : ℝ)
    have hne2 : 2 * (r ^ 2 + ε ^ 2) ^ 2 ≠ 0 := by positivity
    have hinv : HasDerivAt (fun y : ℝ ↦ (2 * (y ^ 2 + ε ^ 2) ^ 2)⁻¹)
        (-(2 * (2 * (r ^ 2 + ε ^ 2) * (2 * r))) / (2 * (r ^ 2 + ε ^ 2) ^ 2) ^ 2) r :=
      hden2.fun_inv hne2
    have hmul : HasDerivAt G
        (-ε ^ 4 * (-(2 * (2 * (r ^ 2 + ε ^ 2) * (2 * r))) / (2 * (r ^ 2 + ε ^ 2) ^ 2) ^ 2)) r :=
      hinv.const_mul (-ε ^ 4)
    refine hmul.congr_deriv ?_
    field_simp [hne, hne2]
  have hnonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ 2 * ε ^ 4 * r / (r ^ 2 + ε ^ 2) ^ 3 :=
    fun r hr ↦ by
      have hr0 : 0 ≤ r := hr.out.le
      positivity
  have htend : Filter.Tendsto G Filter.atTop (𝓝 0) := by
    have htop1 : Filter.Tendsto (fun r : ℝ ↦ r ^ 2 + ε ^ 2) Filter.atTop Filter.atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
    have htop2 : Filter.Tendsto (fun r : ℝ ↦ 2 * (r ^ 2 + ε ^ 2) ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp htop1)
    have hinv0 : Filter.Tendsto (fun r : ℝ ↦ (2 * (r ^ 2 + ε ^ 2) ^ 2)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htop2
    simpa only [G, mul_zero] using (tendsto_const_nhds (x := -ε ^ 4)).mul hinv0
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  have hG0 : G 0 = -(1 / 2) := by
    simp only [G, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    field_simp [hε.ne']
  rw [hint, hG0]
  norm_num

end RadialLelongIntegrals

section NontrivialWitnesses

private lemma regStep_pos_at_zero (ε : ℝ) : 0 < regStep ε 0 := by
  rw [regStep_def, zero_div]
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 0)
    continuous_regKernel.continuousOn (fun s _ ↦ regKernel_nonneg s)
    ⟨0, ⟨by norm_num, le_rfl⟩, ?_⟩
  rw [regKernel_eq_bump, ContDiffBump.normed_def]
  refine div_pos (regBump.pos_of_mem_ball (mem_ball_self regBump.rOut_pos))
    regBump.integral_pos

private lemma regMax_pos_at_zero {ε : ℝ} (hε : 0 < ε) : 0 < regMax ε 0 :=
  intervalIntegral.integral_pos (neg_lt_zero.mpr hε)
    (continuous_regStep ε).continuousOn
    (fun u _ ↦ (regStep_mem_Icc ε u).1)
    ⟨0, ⟨(neg_lt_zero.mpr hε).le, le_rfl⟩, regStep_pos_at_zero ε⟩

/-- Non-vacuity and non-tautology witnesses on `[Nontrivial]` spaces `ℝ` and `ℂ × ℂ` for
`regMax` and `logQuadBump`:
1. On `ℝ`, `regMax 1 2 = 2`, `regMax 1 (-2) = 0`, and `0 < regMax 1 0`.
2. On `ℂ × ℂ`, `logQuadBump 1 1 1 0 = 0`, `0 < logQuadBump 1 1 1 (1, 0)`, and
   `isKahler_prodStdKahlerForm`. -/
theorem exists_nontrivial_regMax_and_logQuadBump_witnesses :
    Nontrivial ℝ ∧ Nontrivial (ℂ × ℂ) ∧
      regMax 1 2 = 2 ∧ regMax 1 (-2) = 0 ∧ 0 < regMax 1 0 ∧
      logQuadBump 1 1 1 0 = 0 ∧ 0 < logQuadBump 1 1 1 (1, 0) ∧
      prodStdKahlerForm.IsKahlerForm (ℂ × ℂ) := by
  refine ⟨inferInstance, inferInstance,
    regMax_eq_id_of_ge one_pos (by norm_num),
    regMax_eq_zero_of_le_neg one_pos (by norm_num),
    regMax_pos_at_zero one_pos, logQuadBump_zero 1 1 1, ?_, isKahler_prodStdKahlerForm⟩
  simp only [logQuadBump_def, inv_one, one_mul, norm_one, one_pow, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  exact Real.log_pos (by norm_num)

end NontrivialWitnesses

end RankOneAndRadialIntegrals

end TauCeti

/-! ### Part 5: Regularized-Maximum Constant-Floor Cutoff on Complex Manifolds -/

namespace PaperLib.Geometry.ComplexGeometricAnalysis

open TauCeti

/-- Smoothness of the two-argument regularized maximum `t ↦ regMax₂ ε t c` in its first argument
for a fixed floor `c : ℝ`. -/
theorem contDiff_regMax₂_right (ε c : ℝ) : ContDiff ℝ ∞ (fun t ↦ regMax₂ ε t c) := by
  rw [show (fun t ↦ regMax₂ ε t c) = fun t ↦ c + regMax ε (t - c) from
    funext fun t ↦ regMax₂_def ε t c]
  exact contDiff_const.add ((contDiff_regMax ε).comp (contDiff_id.sub contDiff_const))

section RegMaxConstCutoff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Regularized-maximum constant-floor cutoff on complex manifolds:** if both `u₀` and
`u₀ + i∂∂̄ g` dominate `-B` on `(v, J v)`, then replacing `g` by the smooth cutoff
`gc(x) = regMax₂ ε (g x) c` preserves `-B ≤ u₀ + i∂∂̄ gc` on `(v, J v)`, agrees with `g` when
`c + ε ≤ g x`, agrees with `c` when `g x ≤ c - ε`, and satisfies
`max (g x) c ≤ gc x ≤ max (g x) c + ε`. -/
theorem perturbedForm_regMax₂_const_ge {ε : ℝ} (hε : 0 < ε) (u₀ B : SmoothTwoForm 𝓘(ℝ, E) M)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ)
    (hu₀ : ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
      -B.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ≤
        u₀.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    (hg : ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
      -B.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ≤
        (u₀.perturbedForm g).eval₂ x v
          (SmoothAlmostComplexStructure.ofComplexManifold E M x v)) :
    let gc : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨fun x ↦ regMax₂ ε (g x) c, (contDiff_regMax₂_right ε c).contMDiff.comp g.contMDiff⟩
    (∀ x (v : TangentSpace 𝓘(ℝ, E) x),
      -B.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ≤
        (u₀.perturbedForm gc).eval₂ x v
          (SmoothAlmostComplexStructure.ofComplexManifold E M x v)) ∧
    (∀ x, c + ε ≤ g x → gc x = g x) ∧
    (∀ x, g x ≤ c - ε → gc x = c) ∧
    (∀ x, max (g x) c ≤ gc x ∧ gc x ≤ max (g x) c + ε) := by
  intro gc
  let gShift : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := g + ContMDiffMap.const (-c)
  have hgShift : ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
      -B.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ≤
        (u₀.perturbedForm gShift).eval₂ x v
          (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := fun x v ↦ by
    simpa only [gShift, SmoothTwoForm.perturbedForm_add_const] using hg x v
  let fgShift : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨regMax ε ∘ gShift, (contDiff_regMax ε).contMDiff.comp gShift.contMDiff⟩
  have hgc_eq : gc = fgShift + ContMDiffMap.const c := by
    ext x
    change regMax₂ ε (g x) c = regMax ε (g x + -c) + c
    rw [regMax₂_def, sub_eq_add_neg, add_comm]
  refine ⟨fun x v ↦ ?_, fun _ hx ↦ regMax₂_eq_left_of_ge hε hx,
    fun _ hx ↦ regMax₂_eq_right_of_le hε hx, fun _ ↦ ⟨max_le_regMax₂ hε, regMax₂_le_max_add hε⟩⟩
  rw [hgc_eq, SmoothTwoForm.perturbedForm_add_const]
  exact perturbedForm_regMax_ge hε u₀ B gShift hu₀ hgShift x v

end RegMaxConstCutoff

end PaperLib.Geometry.ComplexGeometricAnalysis

end
