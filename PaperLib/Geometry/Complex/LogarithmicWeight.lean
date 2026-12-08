/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.ChernConnection
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Logarithmic Barrier Weights, Dini Uniform Convergence, and Griffiths Curvature

Four reusable analytic and Hermitian-geometric tools: (1) Poincaré-type logarithmic barrier weights
and curvature coefficients; (2) exact $i\partial\bar{\partial}$ Hermitian-matrix identity and
Loewner positivity for logarithmic barrier potentials on open `U ⊆ Fin n → ℂ`; (3) Dini's uniform
and supremum convergence theorems on compact spaces; (4) the pointwise Griffiths curvature form,
unit-sphere minimal eigenvalue, positivity characterizations, flat vanishing, and witnesses on `ℂ`.

## Main declarations

- `TauCeti.logWeightFactor`, `TauCeti.normLogWeightFactor`, `TauCeti.logCurvatureCoeff`,
  `TauCeti.scaledLogCurvatureCoeff`, `TauCeti.hasDerivAt_logWeightFactor`,
  `TauCeti.strictMonoOn_logWeightFactor_Icc`, `TauCeti.strictMonoOn_normLogWeightFactor_Icc`,
  `TauCeti.normLogWeightFactor_mem_Icc`, `TauCeti.sSup_logCurvatureCoeff_Ioo`,
  `TauCeti.scaledLogCurvatureCoeff_pos`, `TauCeti.scaledLogCurvatureCoeff_lt_one`,
  `TauCeti.scaledLogCurvatureCoeff_mem_Ioo_of_le_div`.
- `TauCeti.negLogSmooth`, `TauCeti.logWeightPotential`, `TauCeti.hermMat_logWeightPotential_apply`,
  `TauCeti.hermMat_logWeightPotential_sub_posSemidef`, `TauCeti.gaussianWeightSmooth`,
  `TauCeti.exists_nontrivial_logWeightPotential_witness`.
- `TauCeti.antitone_sSup_range_of_antitone_continuous`,
  `TauCeti.tendstoUniformly_of_antitone_continuous`,
  `TauCeti.tendstoUniformly_zero_of_antitone_continuous`,
  `TauCeti.tendsto_sSup_zero_of_antitone_continuous`.
- `TauCeti.griffithsCurvatureForm`, `TauCeti.IsGriffithsSemipositiveAt`,
  `TauCeti.IsGriffithsSemipositiveOn`, `TauCeti.IsGriffithsPositiveAt`, `TauCeti.griffithsUnitSet`,
  `TauCeti.griffithsMinEigenvalue`, `TauCeti.griffithsNegPart`,
  `TauCeti.exists_griffithsMinEigenvalue_attained`, `TauCeti.mul_griffithsMinEigenvalue_le`,
  `TauCeti.isGriffithsSemipositiveAt_iff_griffithsMinEigenvalue_nonneg`,
  `TauCeti.isGriffithsSemipositiveAt_iff_griffithsNegPart_eq_zero`,
  `TauCeti.isGriffithsPositiveAt_iff_griffithsMinEigenvalue_pos`,
  `TauCeti.curvatureTensor_trivial_eq_zero`, `TauCeti.exists_nontrivial_griffiths_witnesses`.
-/

@[expose] public section
noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Matrix Set
open TopologicalSpace VectorField
open scoped Bundle ComplexOrder ContDiff InnerProductSpace Manifold Topology
open scoped TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Logarithmic Weight Calculus -/

section LogarithmicWeightCalculus

/-- Poincaré-type logarithmic weight factor `x * (log (exp (-2α) * x)) ^ (2α)`. -/
def logWeightFactor (α : ℕ) (x : ℝ) : ℝ :=
  x * (Real.log (Real.exp (-2 * (α : ℝ)) * x)) ^ (2 * α)

/-- Normalized logarithmic weight factor sending `[0, 1]` onto `[0, 1]`. -/
def normLogWeightFactor (α : ℕ) (x : ℝ) : ℝ :=
  ((2 * (α : ℝ)) ^ (2 * α))⁻¹ * logWeightFactor α x

/-- Logarithmic curvature coefficient `1 + 2α / log (exp (-2α) * x)`. -/
def logCurvatureCoeff (α : ℕ) (x : ℝ) : ℝ :=
  1 + (2 * (α : ℝ)) / Real.log (Real.exp (-2 * (α : ℝ)) * x)

/-- Scaled logarithmic curvature coefficient `1 + 2α / log (ϑ * x)`. -/
def scaledLogCurvatureCoeff (α : ℕ) (ϑ x : ℝ) : ℝ := 1 + (2 * (α : ℝ)) / Real.log (ϑ * x)

/-- Definitional formula for `TauCeti.logWeightFactor`. -/
theorem logWeightFactor_def (α : ℕ) (x : ℝ) :
    logWeightFactor α x = x * (Real.log (Real.exp (-2 * (α : ℝ)) * x)) ^ (2 * α) := rfl

/-- Definitional formula for `TauCeti.normLogWeightFactor`. -/
theorem normLogWeightFactor_def (α : ℕ) (x : ℝ) :
    normLogWeightFactor α x = ((2 * (α : ℝ)) ^ (2 * α))⁻¹ * logWeightFactor α x := rfl

/-- Definitional formula for `TauCeti.logCurvatureCoeff`. -/
theorem logCurvatureCoeff_def (α : ℕ) (x : ℝ) :
    logCurvatureCoeff α x = 1 + (2 * (α : ℝ)) / Real.log (Real.exp (-2 * (α : ℝ)) * x) := rfl

/-- Definitional formula for `TauCeti.scaledLogCurvatureCoeff`. -/
theorem scaledLogCurvatureCoeff_def (α : ℕ) (ϑ x : ℝ) :
    scaledLogCurvatureCoeff α ϑ x = 1 + (2 * (α : ℝ)) / Real.log (ϑ * x) := rfl

@[simp, grind =] theorem logWeightFactor_zero (α : ℕ) : logWeightFactor α 0 = 0 := by
  simp [logWeightFactor]

@[simp, grind =] theorem logWeightFactor_one (α : ℕ) :
    logWeightFactor α 1 = (2 * (α : ℝ)) ^ (2 * α) := by
  simp only [logWeightFactor, mul_one, Real.log_exp, one_mul, neg_mul]
  rw [Even.neg_pow (even_two_mul α)]

@[simp, grind =] theorem logWeightFactor_zero_alpha (x : ℝ) : logWeightFactor 0 x = x := by
  simp [logWeightFactor]

@[simp, grind =] theorem normLogWeightFactor_zero (α : ℕ) : normLogWeightFactor α 0 = 0 := by
  simp [normLogWeightFactor]

@[simp, grind =] theorem normLogWeightFactor_one (α : ℕ) : normLogWeightFactor α 1 = 1 := by
  rw [normLogWeightFactor, logWeightFactor_one]; by_cases hα : α = 0
  · subst hα; simp
  · exact inv_mul_cancel₀
      (pow_pos (mul_pos two_pos (by exact_mod_cast Nat.pos_of_ne_zero hα)) _).ne'

@[simp, grind =] theorem logCurvatureCoeff_zero_alpha (x : ℝ) : logCurvatureCoeff 0 x = 1 := by
  simp [logCurvatureCoeff]

@[simp, grind =] theorem scaledLogCurvatureCoeff_zero_alpha (ϑ x : ℝ) :
    scaledLogCurvatureCoeff 0 ϑ x = 1 := by simp [scaledLogCurvatureCoeff]

@[simp, grind =] theorem scaledLogCurvatureCoeff_exp_neg (α : ℕ) (x : ℝ) :
    scaledLogCurvatureCoeff α (Real.exp (-2 * (α : ℝ))) x = logCurvatureCoeff α x := rfl

/-- Additive expansion `log (exp (-2α) * x) = log x - 2α` for `x > 0`. -/
theorem log_exp_neg_mul_eq (α : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.log (Real.exp (-2 * (α : ℝ)) * x) = Real.log x - 2 * (α : ℝ) := by
  rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp]; ring

/-- Negativity of `log (exp (-2α) * x)` for `α ≥ 1` and `x ∈ (0, 1]`. -/
theorem log_exp_neg_mul_neg {α : ℕ} (hα : 1 ≤ α) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.log (Real.exp (-2 * (α : ℝ)) * x) < 0 := by
  rw [log_exp_neg_mul_eq α hx0]; have : (1 : ℝ) ≤ α := by exact_mod_cast hα
  linarith [Real.log_nonpos hx0.le hx1]

/-- Exact derivative of `logWeightFactor α` at every `x > 0`. -/
theorem hasDerivAt_logWeightFactor (α : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logWeightFactor α)
      ((Real.log (Real.exp (-2 * (α : ℝ)) * x)) ^ (2 * α) * logCurvatureCoeff α x) x := by
  by_cases hα : α = 0
  · subst hα; rw [show logWeightFactor 0 = id from funext logWeightFactor_zero_alpha]
    simpa [logCurvatureCoeff_zero_alpha] using hasDerivAt_id x
  · have hmul : HasDerivAt (fun y : ℝ ↦ Real.exp (-2 * (α : ℝ)) * y) (Real.exp (-2 * (α : ℝ))) x :=
      by simpa using (hasDerivAt_id x).const_mul (Real.exp (-2 * (α : ℝ)))
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (Real.exp (-2 * (α : ℝ)) * y)) x⁻¹ x :=
      (hmul.log (mul_pos (Real.exp_pos _) hx).ne').congr_deriv
        (by field_simp [(Real.exp_pos (-2 * (α : ℝ))).ne', hx.ne'])
    refine ((hasDerivAt_id x).fun_mul (hlog.fun_pow (2 * α))).congr_deriv ?_
    set u := Real.log (Real.exp (-2 * (α : ℝ)) * x)
    by_cases hu : u = 0
    · simp only [id_eq, hu, zero_pow (by omega : 2 * α ≠ 0),
        zero_pow (by omega : 2 * α - 1 ≠ 0), zero_mul, mul_zero, add_zero]
    · have hp : u ^ (2 * α) = u ^ (2 * α - 1) * u := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      simp only [logCurvatureCoeff, Nat.cast_mul, Nat.cast_ofNat, one_mul, id_eq]
      rw [show Real.log (Real.exp (-2 * (α : ℝ)) * x) = u from rfl, mul_add, mul_one, hp]
      field_simp [hu, hx.ne']

/-- Fractional form `logCurvatureCoeff α x = log x / (log x - 2α)` away from `log x = 2α`. -/
theorem logCurvatureCoeff_eq_div (α : ℕ) {x : ℝ} (hx : 0 < x) (hlog : Real.log x ≠ 2 * (α : ℝ)) :
    logCurvatureCoeff α x = Real.log x / (Real.log x - 2 * (α : ℝ)) := by
  rw [logCurvatureCoeff_def, log_exp_neg_mul_eq α hx]
  have hne : Real.log x - 2 * (α : ℝ) ≠ 0 := sub_ne_zero.mpr hlog
  field_simp [hne]; ring

/-- Fractional form of `logCurvatureCoeff α x` for `α ≥ 1` and `x ∈ (0, 1]`. -/
theorem logCurvatureCoeff_eq_div_of_le_one {α : ℕ} (hα : 1 ≤ α) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    logCurvatureCoeff α x = Real.log x / (Real.log x - 2 * (α : ℝ)) :=
  logCurvatureCoeff_eq_div α hx0 <| by
    have hneg := log_exp_neg_mul_neg hα hx0 hx1; rw [log_exp_neg_mul_eq α hx0] at hneg; linarith

/-- Strict positivity of `logCurvatureCoeff α x` on `(0, 1)` for `α ≥ 1`. -/
theorem logCurvatureCoeff_pos {α : ℕ} (hα : 1 ≤ α) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < logCurvatureCoeff α x := by
  rw [logCurvatureCoeff_eq_div_of_le_one hα hx0 hx1.le]
  have : (1 : ℝ) ≤ α := by exact_mod_cast hα
  exact div_pos_of_neg_of_neg (Real.log_neg hx0 hx1) (by linarith [Real.log_neg hx0 hx1])

/-- Strict upper bound `logCurvatureCoeff α x < 1` on `(0, 1]` for `α ≥ 1`. -/
theorem logCurvatureCoeff_lt_one {α : ℕ} (hα : 1 ≤ α) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    logCurvatureCoeff α x < 1 := by
  rw [logCurvatureCoeff_def]
  have hd : (2 * (α : ℝ)) / Real.log (Real.exp (-2 * (α : ℝ)) * x) < 0 :=
    div_neg_of_pos_of_neg (mul_pos two_pos (by exact_mod_cast (by omega : 0 < α)))
      (log_exp_neg_mul_neg hα hx0 hx1)
  linarith

private theorem tendsto_log_exp_neg_mul_nhdsGT_zero (α : ℕ) :
    Tendsto (fun x : ℝ ↦ Real.log (Real.exp (-2 * (α : ℝ)) * x))
      (nhdsWithin 0 (Ioi 0)) atBot := by
  have hc : ContinuousAt (fun x : ℝ ↦ Real.exp (-2 * (α : ℝ)) * x) 0 :=
    (continuous_const.mul continuous_id).continuousAt
  exact Real.tendsto_log_nhdsGT_zero.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ (by simpa [mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hx ↦ mul_pos (Real.exp_pos _) hx)

/-- Right-hand limit `logWeightFactor α x → 0` as `x → 0⁺`. -/
theorem tendsto_logWeightFactor_zero_right (α : ℕ) :
    Tendsto (logWeightFactor α) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hs : Tendsto (fun y : ℝ ↦ Real.exp (2 * (α : ℝ)) * (y ^ (2 * α) * Real.exp (-y)))
      atTop (nhds 0) := by
    simpa [mul_zero] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * α)).const_mul (Real.exp (2 * (α : ℝ)))
  refine (hs.comp (tendsto_neg_atBot_atTop.comp (tendsto_log_exp_neg_mul_nhdsGT_zero α))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Function.comp_apply, neg_neg, Real.exp_log (mul_pos (Real.exp_pos _) hx),
    logWeightFactor_def]; rw [Even.neg_pow (even_two_mul α)]
  have hexp : Real.exp (2 * (α : ℝ)) * Real.exp (-2 * (α : ℝ)) = 1 := by
    rw [← Real.exp_add, show 2 * (α : ℝ) + -2 * (α : ℝ) = 0 by ring, Real.exp_zero]
  linear_combination (x * Real.log (Real.exp (-2 * (α : ℝ)) * x) ^ (2 * α)) * hexp

/-- Continuity of `logWeightFactor α` on `[0, 1]`. -/
theorem continuousOn_logWeightFactor_Icc (α : ℕ) : ContinuousOn (logWeightFactor α) (Icc 0 1) := by
  intro x hx; rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · rw [ContinuousWithinAt, logWeightFactor_zero, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hm⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (tendsto_logWeightFactor_zero_right α) ε hε
    refine ⟨δ, hδ, fun y hy hd ↦ ?_⟩; rcases eq_or_lt_of_le hy.1 with rfl | hpos
    · simpa [logWeightFactor_zero] using hε
    · exact hm hpos hd
  · exact (hasDerivAt_logWeightFactor α hxpos).continuousAt.continuousWithinAt

/-- Strict monotonicity of `logWeightFactor α` on `[0, 1]` for `α ≥ 1`. -/
theorem strictMonoOn_logWeightFactor_Icc {α : ℕ} (hα : 1 ≤ α) :
    StrictMonoOn (logWeightFactor α) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_logWeightFactor_Icc α)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hasDerivAt_logWeightFactor α hx.1).deriv]
  exact mul_pos (Even.pow_pos (even_two_mul α) (log_exp_neg_mul_neg hα hx.1 hx.2.le).ne)
    (logCurvatureCoeff_pos hα hx.1 hx.2)

/-- Strict monotonicity of `logWeightFactor α` on `(0, 1)` for `α ≥ 1`. -/
theorem strictMonoOn_logWeightFactor_Ioo {α : ℕ} (hα : 1 ≤ α) :
    StrictMonoOn (logWeightFactor α) (Ioo 0 1) :=
  (strictMonoOn_logWeightFactor_Icc hα).mono Ioo_subset_Icc_self

/-- Strict monotonicity of `normLogWeightFactor α` on `[0, 1]` for `α ≥ 1`. -/
theorem strictMonoOn_normLogWeightFactor_Icc {α : ℕ} (hα : 1 ≤ α) :
    StrictMonoOn (normLogWeightFactor α) (Icc 0 1) :=
  fun _ hx _ hy hxy ↦ mul_lt_mul_of_pos_left (strictMonoOn_logWeightFactor_Icc hα hx hy hxy)
    (inv_pos.mpr (pow_pos (mul_pos two_pos (by exact_mod_cast (by omega : 0 < α))) _))

/-- The normalized logarithmic weight maps `[0, 1]` into `[0, 1]` for `α ≥ 1`. -/
theorem normLogWeightFactor_mem_Icc {α : ℕ} (hα : 1 ≤ α) {x : ℝ} (hx : x ∈ Icc 0 1) :
    normLogWeightFactor α x ∈ Icc 0 1 := by
  have hm := (strictMonoOn_normLogWeightFactor_Icc hα).monotoneOn
  exact ⟨by simpa [normLogWeightFactor_zero] using hm ⟨le_rfl, zero_le_one⟩ hx hx.1,
    by simpa [normLogWeightFactor_one] using hm hx ⟨zero_le_one, le_rfl⟩ hx.2⟩

/-- Left-hand limit `normLogWeightFactor α x → 1` as `x → 1⁻`. -/
theorem tendsto_normLogWeightFactor_one (α : ℕ) :
    Tendsto (normLogWeightFactor α) (nhdsWithin 1 (Iic 1)) (nhds 1) := by
  have hc : ContinuousAt (normLogWeightFactor α) 1 :=
    continuousAt_const.mul (hasDerivAt_logWeightFactor α zero_lt_one).continuousAt
  simpa [normLogWeightFactor_one] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand limit `logCurvatureCoeff α x → 1` as `x → 0⁺`. -/
theorem tendsto_logCurvatureCoeff_zero_right (α : ℕ) :
    Tendsto (logCurvatureCoeff α) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hd : Tendsto (fun x : ℝ ↦ (2 * (α : ℝ)) / Real.log (Real.exp (-2 * (α : ℝ)) * x))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [Function.comp_def, ← div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atBot_zero.comp (tendsto_log_exp_neg_mul_nhdsGT_zero α)).const_mul (2 * (α : ℝ))
  rw [show logCurvatureCoeff α =
      fun x : ℝ ↦ 1 + (2 * (α : ℝ)) / Real.log (Real.exp (-2 * (α : ℝ)) * x) from rfl]
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hd

/-- Exact supremum `sSup (logCurvatureCoeff α '' Ioo 0 1) = 1` for `α ≥ 1`. -/
theorem sSup_logCurvatureCoeff_Ioo {α : ℕ} (hα : 1 ≤ α) :
    sSup (logCurvatureCoeff α '' Ioo 0 1) = 1 := by
  have hne : (logCurvatureCoeff α '' Ioo 0 1).Nonempty :=
    ⟨logCurvatureCoeff α (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hbdd : BddAbove (logCurvatureCoeff α '' Ioo 0 1) :=
    ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (logCurvatureCoeff_lt_one hα hx.1 hx.2.le).le⟩
  refine le_antisymm
    (csSup_le hne fun _ ⟨x, hx, h⟩ ↦ h ▸ (logCurvatureCoeff_lt_one hα hx.1 hx.2.le).le)
    (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
  have h2 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), x < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨x, hx1, hx2, hx3⟩ := (((tendsto_logCurvatureCoeff_zero_right α).eventually
    (Ioi_mem_nhds hc)).and (h2.and self_mem_nhdsWithin)).exists
  exact hx1.le.trans (le_csSup hbdd ⟨x, ⟨hx3, hx2⟩, rfl⟩)

/-- Strict positivity of `scaledLogCurvatureCoeff α ϑ x` when `ϑ * x < exp (-2α)` and `α ≥ 1`. -/
theorem scaledLogCurvatureCoeff_pos {α : ℕ} (hα : 1 ≤ α) {ϑ x : ℝ}
    (hϑ : 0 < ϑ) (hx : 0 < x) (hbound : ϑ * x < Real.exp (-2 * (α : ℝ))) :
    0 < scaledLogCurvatureCoeff α ϑ x := by
  have hlt : Real.log (ϑ * x) < -2 * (α : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (mul_pos hϑ hx) hbound
  have hαp : (0 : ℝ) < 2 * (α : ℝ) := mul_pos two_pos (by exact_mod_cast (by omega : 0 < α))
  have hneg : Real.log (ϑ * x) < 0 := by linarith
  rw [scaledLogCurvatureCoeff_def, show 1 + (2 * (α : ℝ)) / Real.log (ϑ * x) =
      (Real.log (ϑ * x) + 2 * (α : ℝ)) / Real.log (ϑ * x) by field_simp [hneg.ne]]
  exact div_pos_of_neg_of_neg (by linarith) hneg

/-- Strict upper bound `scaledLogCurvatureCoeff α ϑ x < 1` when `ϑ * x < 1` and `α ≥ 1`. -/
theorem scaledLogCurvatureCoeff_lt_one {α : ℕ} (hα : 1 ≤ α) {ϑ x : ℝ}
    (hϑ : 0 < ϑ) (hx : 0 < x) (hbound : ϑ * x < 1) : scaledLogCurvatureCoeff α ϑ x < 1 := by
  rw [scaledLogCurvatureCoeff_def]
  have hd : (2 * (α : ℝ)) / Real.log (ϑ * x) < 0 :=
    div_neg_of_pos_of_neg (mul_pos two_pos (by exact_mod_cast (by omega : 0 < α)))
      (Real.log_neg (mul_pos hϑ hx) hbound)
  linarith

/-- Explicit scaling specialization: if `0 < x ≤ M` and `0 < ϑ ≤ exp (-2α) / (2 M)` with `α ≥ 1`,
then `ϑ * x < exp (-2α)` and `scaledLogCurvatureCoeff α ϑ x ∈ (0, 1)`. -/
theorem scaledLogCurvatureCoeff_mem_Ioo_of_le_div {α : ℕ} (hα : 1 ≤ α) {M ϑ x : ℝ}
    (hM : 0 < M) (hx0 : 0 < x) (hxM : x ≤ M)
    (hϑ0 : 0 < ϑ) (hϑM : ϑ ≤ Real.exp (-2 * (α : ℝ)) / (2 * M)) :
    ϑ * x < Real.exp (-2 * (α : ℝ)) ∧ scaledLogCurvatureCoeff α ϑ x ∈ Ioo 0 1 := by
  have hprod : ϑ * x < Real.exp (-2 * (α : ℝ)) := by
    have h1 := mul_le_mul hϑM hxM hx0.le (div_nonneg (Real.exp_pos _).le (by positivity))
    have h2 : (Real.exp (-2 * (α : ℝ)) / (2 * M)) * M = Real.exp (-2 * (α : ℝ)) / 2 := by
      field_simp [hM.ne']
    linarith [Real.exp_pos (-2 * (α : ℝ))]
  have hαR : (1 : ℝ) ≤ α := by exact_mod_cast hα
  exact ⟨hprod, scaledLogCurvatureCoeff_pos hα hϑ0 hx0 hprod, scaledLogCurvatureCoeff_lt_one hα
    hϑ0 hx0 (hprod.trans_le (Real.exp_le_one_iff.mpr (by linarith)))⟩

end LogarithmicWeightCalculus

/-! ### Part 2: Complex Hessian ($i\partial\bar{\partial}$) of Logarithmic Barrier Weights -/

section ComplexHessianLogWeight

variable {n : ℕ} {U : Opens (Fin n → ℂ)}
  (α : ℕ) (ϑ : ℝ) (s : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯)
  (hs : ∀ z : U, 0 < s z) (hϑ : 0 < ϑ) (hϑs : ∀ z : U, ϑ * s z < 1)

/-- Smooth potential `-log s` associated with a smooth strictly positive function `s` on `U`. -/
def negLogSmooth : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ -Real.log (s z), fun z ↦
    (((Real.contDiffAt_log.mpr (hs z).ne').contMDiffAt).comp z (s.contMDiff z)).neg⟩

/-- Definitional formula for `TauCeti.negLogSmooth`. -/
theorem negLogSmooth_def : (negLogSmooth s hs : U → ℝ) = fun z ↦ -Real.log (s z) := rfl

@[simp, grind =] theorem negLogSmooth_apply (z : U) : negLogSmooth s hs z = -Real.log (s z) := rfl

/-- Logarithmic barrier potential `-log s - 2α log (-log (ϑ s))` on `U ⊆ Fin n → ℂ`. -/
def logWeightPotential : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ -Real.log (s z) - 2 * (α : ℝ) * Real.log (-Real.log (ϑ * s z)), fun z ↦ by
    have hp : 0 < ϑ * s z := mul_pos hϑ (hs z)
    exact ((negLogSmooth s hs).contMDiff z).sub (contMDiffAt_const.mul
      (((Real.contDiffAt_log.mpr (neg_pos.mpr (Real.log_neg hp (hϑs z))).ne').contMDiffAt).comp z
        (((Real.contDiffAt_log.mpr hp.ne').contMDiffAt).comp z
          (contMDiffAt_const.mul (s.contMDiff z))).neg))⟩

/-- Definitional formula for `TauCeti.logWeightPotential`. -/
theorem logWeightPotential_def : (logWeightPotential α ϑ s hs hϑ hϑs : U → ℝ) =
    fun z ↦ -Real.log (s z) - 2 * (α : ℝ) * Real.log (-Real.log (ϑ * s z)) := rfl

@[simp, grind =] theorem logWeightPotential_apply (z : U) :
    logWeightPotential α ϑ s hs hϑ hϑs z =
      -Real.log (s z) - 2 * (α : ℝ) * Real.log (-Real.log (ϑ * s z)) := rfl

private theorem wirtDelBar_ofReal_eq_star_wirtDel {f : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (a : Fin n) :
    wirtDelBar (fun w ↦ (f w : ℂ)) z a = star (wirtDel (fun w ↦ (f w : ℂ)) z a) := by
  simp only [wirtDelBar_def, wirtDel_def, fderiv_ofReal_apply hf, smul_eq_mul, star_mul',
    star_sub, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_inv₀, map_ofNat]; ring

private theorem wirtDel_and_bar_ofReal_comp_real {g : ℝ → ℝ} {f : (Fin n → ℂ) → ℝ}
    {z : Fin n → ℂ} {g' : ℝ} (hg : HasDerivAt g g' (f z)) (hf : DifferentiableAt ℝ f z)
    (a : Fin n) :
    wirtDel (fun w ↦ (g (f w) : ℂ)) z a = (g' : ℂ) * wirtDel (fun w ↦ (f w : ℂ)) z a ∧
    wirtDelBar (fun w ↦ (g (f w) : ℂ)) z a = (g' : ℂ) * wirtDelBar (fun w ↦ (f w : ℂ)) z a := by
  have hd (v : Fin n → ℂ) : fderiv ℝ (fun w ↦ g (f w)) z v = g' * fderiv ℝ f z v := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, mul_comm] using
      congrArg (fun L ↦ L v) (hg.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have hgfc : DifferentiableAt ℝ (fun w ↦ g (f w)) z := hg.differentiableAt.comp z hf
  constructor <;> · simp only [wirtDel_def, wirtDelBar_def,
    fderiv_ofReal_apply hgfc, fderiv_ofReal_apply hf, hd,
    Complex.ofReal_mul, smul_eq_mul]; ring

/-- **Exact Hermitian-matrix identity for logarithmic barrier potentials**:
`(hermMat (i∂∂̄ Ψ) z)_{a b} = (1 + 2α / log(ϑ s)) (hermMat (i∂∂̄ φ) z)_{a b}
  + (4α / (log(ϑ s))^2) * star (∂_a φ) * (∂_b φ)`. -/
theorem hermMat_logWeightPotential_apply (z : U) (a b : Fin n) :
    hermMat (realIDelDelBar (Fin n → ℂ) (logWeightPotential α ϑ s hs hϑ hϑs)) z a b =
      (scaledLogCurvatureCoeff α ϑ (s z) : ℂ) *
          hermMat (realIDelDelBar (Fin n → ℂ) (negLogSmooth s hs)) z a b +
        (((4 * (α : ℝ)) / (Real.log (ϑ * s z)) ^ 2 : ℝ) : ℂ) *
          star (wirtDel (fun u ↦ (extZero (F := ℝ) (negLogSmooth s hs : U → ℝ) u : ℂ)) z.1 a) *
          wirtDel (fun u ↦ (extZero (F := ℝ) (negLogSmooth s hs : U → ℝ) u : ℂ)) z.1 b := by
  let φ := negLogSmooth s hs; let Ψ := logWeightPotential α ϑ s hs hϑ hϑs
  let f : (Fin n → ℂ) → ℝ := extZero (F := ℝ) (φ : U → ℝ)
  let g₁ : ℝ → ℝ := fun y ↦ y - 2 * (α : ℝ) * Real.log (y - Real.log ϑ)
  let g₂ : ℝ → ℝ := fun y ↦ 1 - 2 * (α : ℝ) / (y - Real.log ϑ)
  have hf_s (w : U) : ContDiffAt ℝ ∞ f w.1 := contDiffAt_extZero_of_contMDiffAt (φ.contMDiff w)
  have hsub (w : U) : f w.1 - Real.log ϑ = -Real.log (ϑ * s w) := by
    have hfw : f w.1 = -Real.log (s w) := extZero_coe (φ : U → ℝ) w
    linarith [Real.log_mul hϑ.ne' (hs w).ne']
  have hpos (w : U) : 0 < f w.1 - Real.log ϑ :=
    hsub w ▸ neg_pos.mpr (Real.log_neg (mul_pos hϑ (hs w)) (hϑs w))
  have hg₁ (w : U) : HasDerivAt g₁ (g₂ (f w.1)) (f w.1) :=
    ((hasDerivAt_id (f w.1)).fun_sub ((((hasDerivAt_id (f w.1)).sub_const (Real.log ϑ)).log
      (hpos w).ne').const_mul (2 * (α : ℝ)))).congr_deriv (by dsimp only [g₂, id_eq]; ring)
  have hwirt_ev : (fun w ↦ wirtDel (fun u ↦ (extZero (F := ℝ) (Ψ : U → ℝ) u : ℂ)) w b) =ᶠ[nhds z.1]
      fun w ↦ (g₂ (f w) : ℂ) * wirtDel (fun u ↦ (f u : ℂ)) w b := by
    filter_upwards [U.isOpen.mem_nhds z.2] with u hu
    rw [wirtDel_congr_of_eventuallyEq (by
      filter_upwards [U.isOpen.mem_nhds hu] with v hv
      have h2 : f v = -Real.log (s ⟨v, hv⟩) := extZero_of_mem (φ : U → ℝ) hv
      change ((extZero (F := ℝ) (Ψ : U → ℝ) v : ℝ) : ℂ) = (g₁ (f v) : ℂ)
      rw [extZero_of_mem (Ψ : U → ℝ) hv, logWeightPotential_apply, ← hsub ⟨v, hv⟩, ← h2]) b]
    exact (wirtDel_and_bar_ofReal_comp_real (hg₁ ⟨u, hu⟩)
      ((hf_s ⟨u, hu⟩).differentiableAt (by simp)) b).1
  have hg₂ : HasDerivAt g₂ ((2 * (α : ℝ)) / (f z.1 - Real.log ϑ) ^ 2) (f z.1) :=
    ((hasDerivAt_const (f z.1) (1 : ℝ)).fun_sub ((hasDerivAt_const (f z.1) (2 * (α : ℝ))).fun_div
      ((hasDerivAt_id (f z.1)).sub_const (Real.log ϑ)) (hpos z).ne')).congr_deriv
        (by simp only [id_eq]; ring)
  have hf_d : DifferentiableAt ℝ f z.1 := (hf_s z).differentiableAt (by simp)
  have hg₂C : DifferentiableAt ℝ (fun w ↦ (g₂ (f w) : ℂ)) z.1 :=
    Complex.ofRealCLM.differentiableAt.comp z.1 (hg₂.differentiableAt.comp z.1 hf_d)
  have hdel : DifferentiableAt ℝ (fun w ↦ wirtDel (fun u ↦ (f u : ℂ)) w b) z.1 :=
    (contDiffAt_wirtDel (k := 1) (Complex.ofRealCLM.contDiff.contDiffAt.comp z.1
      ((hf_s z).of_le (by simp))) b).differentiableAt (by simp)
  rw [hermMat_realIDelDelBar Ψ z a b, hermMat_realIDelDelBar φ z a b]
  change 2 * wirtDelBar (fun w ↦ wirtDel (fun u ↦ (extZero (F := ℝ) (Ψ : U → ℝ) u : ℂ)) w b)
      z.1 a = _
  rw [wirtDelBar_congr_of_eventuallyEq hwirt_ev a, wirtDelBar_mul hg₂C hdel a,
    (wirtDel_and_bar_ofReal_comp_real hg₂ hf_d a).2, wirtDelBar_ofReal_eq_star_wirtDel hf_d a,
    show g₂ (f z.1) = scaledLogCurvatureCoeff α ϑ (s z) by
      simp only [g₂, scaledLogCurvatureCoeff_def, hsub z, div_neg, sub_neg_eq_add],
    show (f z.1 - Real.log ϑ) ^ 2 = (Real.log (ϑ * s z)) ^ 2 by rw [hsub z, neg_sq]]
  push_cast; ring

/-- **Hermitian Loewner positivity inequality for logarithmic barrier potentials**. -/
theorem hermMat_logWeightPotential_sub_posSemidef (z : U) :
    (hermMat (realIDelDelBar (Fin n → ℂ) (logWeightPotential α ϑ s hs hϑ hϑs)) z -
      (scaledLogCurvatureCoeff α ϑ (s z) : ℂ) •
        hermMat (realIDelDelBar (Fin n → ℂ) (negLogSmooth s hs)) z).PosSemidef := by
  let c : ℝ := (4 * (α : ℝ)) / (Real.log (ϑ * s z)) ^ 2
  let g : Fin n → ℂ := fun b ↦
    wirtDel (fun u ↦ (extZero (F := ℝ) (negLogSmooth s hs : U → ℝ) u : ℂ)) z.1 b
  let D := hermMat (realIDelDelBar (Fin n → ℂ) (logWeightPotential α ϑ s hs hϑ hϑs)) z -
    (scaledLogCurvatureCoeff α ϑ (s z) : ℂ) •
      hermMat (realIDelDelBar (Fin n → ℂ) (negLogSmooth s hs)) z
  have he (a b : Fin n) : D a b = (c : ℂ) * star (g a) * g b := by
    simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      hermMat_logWeightPotential_apply α ϑ s hs hϑ hϑs z a b, add_sub_cancel_left]; rfl
  change D.PosSemidef; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext a b; simp only [Matrix.conjTranspose_apply, he, star_mul', Complex.star_def,
      Complex.conj_ofReal, starRingEnd_self_apply]; ring, fun v ↦ ?_⟩
  have hq : star v ⬝ᵥ (D *ᵥ v) = (c : ℂ) * (star (g ⬝ᵥ v) * (g ⬝ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, he, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
      star_sum, star_mul']; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact Complex.zero_le_real.mpr (mul_nonneg (div_nonneg (by positivity) (sq_nonneg _))
    (sq_nonneg _))

/-- Smooth Gaussian weight `z ↦ exp (-|z 0|^2)` on `⊤ : Opens (Fin 1 → ℂ)`. -/
def gaussianWeightSmooth : C^∞⟮𝓘(ℝ, Fin 1 → ℂ), (⊤ : Opens (Fin 1 → ℂ)); 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ Real.exp (-Complex.normSq (z.1 0)), by
    have he := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).contDiff (n := ∞)
    have hn : ContDiff ℝ ∞ (fun w : Fin 1 → ℂ ↦ Complex.normSq (w 0)) := by
      rw [show (fun w : Fin 1 → ℂ ↦ Complex.normSq (w 0)) = fun w ↦ (w 0).re * (w 0).re +
            (w 0).im * (w 0).im from funext fun w ↦ by simp [Complex.normSq_apply]]
      exact ((Complex.reCLM.contDiff.comp he).mul (Complex.reCLM.contDiff.comp he)).add
        ((Complex.imCLM.contDiff.comp he).mul (Complex.imCLM.contDiff.comp he))
    exact (Real.contDiff_exp.comp hn.neg).contMDiff.comp contMDiff_subtype_val⟩

/-- Definitional formula for `TauCeti.gaussianWeightSmooth`. -/
theorem gaussianWeightSmooth_def : (gaussianWeightSmooth : (⊤ : Opens (Fin 1 → ℂ)) → ℝ) =
    fun z ↦ Real.exp (-Complex.normSq (z.1 0)) := rfl

@[simp, grind =] theorem gaussianWeightSmooth_apply (z : (⊤ : Opens (Fin 1 → ℂ))) :
    gaussianWeightSmooth z = Real.exp (-Complex.normSq (z.1 0)) := rfl

/-- **Nontrivial Gaussian witness for logarithmic barrier potentials on `ℂ`**. -/
theorem exists_nontrivial_logWeightPotential_witness {α : ℕ} (hα : 1 ≤ α) :
    Nontrivial (Fin 1 → ℂ) ∧
      ∃ (ϑ : ℝ) (hϑ : 0 < ϑ) (hs : ∀ z : (⊤ : Opens (Fin 1 → ℂ)), 0 < gaussianWeightSmooth z)
        (hϑs : ∀ z : (⊤ : Opens (Fin 1 → ℂ)), ϑ * gaussianWeightSmooth z < 1),
        let Ψ := logWeightPotential α ϑ gaussianWeightSmooth hs hϑ hϑs
        let Φ := negLogSmooth gaussianWeightSmooth hs
        (∀ z, scaledLogCurvatureCoeff α ϑ (gaussianWeightSmooth z) ∈ Ioo 0 1) ∧
        (∀ z, (hermMat (realIDelDelBar (Fin 1 → ℂ) Ψ) z -
          (scaledLogCurvatureCoeff α ϑ (gaussianWeightSmooth z) : ℂ) •
            hermMat (realIDelDelBar (Fin 1 → ℂ) Φ) z).PosSemidef) ∧
        0 < ((hermMat (realIDelDelBar (Fin 1 → ℂ) Ψ) ⟨fun _ ↦ 1, trivial⟩ -
          (scaledLogCurvatureCoeff α ϑ (gaussianWeightSmooth ⟨fun _ ↦ 1, trivial⟩) : ℂ) •
            hermMat (realIDelDelBar (Fin 1 → ℂ) Φ) ⟨fun _ ↦ 1, trivial⟩) 0 0).re := by
  let s := gaussianWeightSmooth; let ϑ : ℝ := Real.exp (-2 * (α : ℝ) - 1)
  have hϑ : 0 < ϑ := Real.exp_pos _; have hs : ∀ z, 0 < s z := fun _ ↦ Real.exp_pos _
  have hbd (z : (⊤ : Opens (Fin 1 → ℂ))) : ϑ * s z < Real.exp (-2 * (α : ℝ)) := by
    rw [gaussianWeightSmooth_apply, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith [Complex.normSq_nonneg (z.1 0)])
  have hαR : (1 : ℝ) ≤ α := by exact_mod_cast hα
  have hϑs (z : (⊤ : Opens (Fin 1 → ℂ))) : ϑ * s z < 1 :=
    (hbd z).trans_le (Real.exp_le_one_iff.mpr (by linarith))
  refine ⟨inferInstance, ϑ, hϑ, hs, hϑs, fun z ↦ ⟨scaledLogCurvatureCoeff_pos hα hϑ (hs z) (hbd z),
    scaledLogCurvatureCoeff_lt_one hα hϑ (hs z) (hϑs z)⟩,
    fun z ↦ hermMat_logWeightPotential_sub_posSemidef α ϑ s hs hϑ hϑs z, ?_⟩
  let z₁ : (⊤ : Opens (Fin 1 → ℂ)) := ⟨fun _ ↦ 1, trivial⟩
  have hf_eq : extZero (F := ℝ) (negLogSmooth s hs : (⊤ : Opens (Fin 1 → ℂ)) → ℝ) =
      fun w : Fin 1 → ℂ ↦ Complex.normSq (w 0) := by
    ext w; rw [extZero_of_mem _ (by trivial : w ∈ (⊤ : Opens (Fin 1 → ℂ)))]
    simp [s, negLogSmooth_apply, gaussianWeightSmooth_apply]
  have hwirt : wirtDel (fun u : Fin 1 → ℂ ↦
      (extZero (F := ℝ) (negLogSmooth s hs : (⊤ : Opens (Fin 1 → ℂ)) → ℝ) u : ℂ)) z₁.1 0 = 1 := by
    rw [hf_eq]; dsimp only
    let p0 : (Fin 1 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0
    have hre := Complex.reCLM.hasFDerivAt.comp z₁.1 p0.hasFDerivAt
    have him := Complex.imCLM.hasFDerivAt.comp z₁.1 p0.hasFDerivAt
    have hns : HasFDerivAt (fun w : Fin 1 → ℂ ↦ Complex.normSq (w 0))
        (((Complex.reCLM ∘ p0) z₁.1 • (Complex.reCLM.comp p0) +
            (Complex.reCLM ∘ p0) z₁.1 • (Complex.reCLM.comp p0)) +
          ((Complex.imCLM ∘ p0) z₁.1 • (Complex.imCLM.comp p0) +
            (Complex.imCLM ∘ p0) z₁.1 • (Complex.imCLM.comp p0))) z₁.1 :=
      ((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [p0, Complex.normSq_apply])
    rw [wirtDel_def, fderiv_ofReal_apply hns.differentiableAt,
      fderiv_ofReal_apply hns.differentiableAt, hns.fderiv]
    simp [z₁, p0, stdReVec_apply, stdImVec_apply]; norm_num
  change 0 < ((hermMat (realIDelDelBar (Fin 1 → ℂ) (logWeightPotential α ϑ s hs hϑ hϑs)) z₁ -
    (scaledLogCurvatureCoeff α ϑ (s z₁) : ℂ) •
      hermMat (realIDelDelBar (Fin 1 → ℂ) (negLogSmooth s hs)) z₁) 0 0).re
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    hermMat_logWeightPotential_apply α ϑ s hs hϑ hϑs z₁ 0 0,
    add_sub_cancel_left, hwirt, star_one, mul_one, Complex.ofReal_re]
  exact div_pos (mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < α)))
    (sq_pos_of_ne_zero (Real.log_neg (mul_pos hϑ (hs z₁)) (hϑs z₁)).ne)

end ComplexHessianLogWeight

/-! ### Part 3: Dini's Uniform Convergence Theorem on Compact Spaces -/

section DiniCompact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Antitonicity of `ν ↦ sSup (Set.range (f ν))` for antitone continuous functions. -/
theorem antitone_sSup_range_of_antitone_continuous {f : ℕ → X → ℝ}
    (hcont : ∀ ν, Continuous (f ν)) (hanti : ∀ x, Antitone (fun ν ↦ f ν x)) :
    Antitone (fun ν ↦ sSup (Set.range (f ν))) := by
  intro μ ν hμν; rcases isEmpty_or_nonempty X with _ | _
  · simp [Set.range_eq_empty]
  · exact csSup_le (Set.range_nonempty (f ν)) fun _ ⟨x, h⟩ ↦ h ▸ (hanti x hμν).trans
      (le_csSup ((isCompact_univ.image (hcont μ)).bddAbove.mono (by simp [Set.image_univ]))
        ⟨x, rfl⟩)

/-- **Dini's uniform convergence theorem on compact spaces**. -/
theorem tendstoUniformly_of_antitone_continuous {f : ℕ → X → ℝ} {g : X → ℝ}
    (hcont : ∀ ν, Continuous (f ν)) (hg : Continuous g) (hanti : ∀ x, Antitone (fun ν ↦ f ν x))
    (htendsto : ∀ x, Tendsto (fun ν ↦ f ν x) atTop (nhds (g x))) : TendstoUniformly f g atTop :=
  Antitone.tendstoUniformly_of_forall_tendsto hcont (fun _ _ h x ↦ hanti x h) hg htendsto

/-- Uniform convergence to `0` for antitone continuous functions converging pointwise to `0`. -/
theorem tendstoUniformly_zero_of_antitone_continuous {f : ℕ → X → ℝ}
    (hcont : ∀ ν, Continuous (f ν)) (hanti : ∀ x, Antitone (fun ν ↦ f ν x))
    (htendsto : ∀ x, Tendsto (fun ν ↦ f ν x) atTop (nhds 0)) : TendstoUniformly f 0 atTop :=
  tendstoUniformly_of_antitone_continuous hcont continuous_const hanti htendsto

/-- **Dini supremum convergence on compact spaces**: `sSup (Set.range (f ν)) → 0` as `ν → ∞`. -/
theorem tendsto_sSup_zero_of_antitone_continuous {f : ℕ → X → ℝ}
    (hcont : ∀ ν, Continuous (f ν)) (hanti : ∀ x, Antitone (fun ν ↦ f ν x))
    (hnonneg : ∀ ν x, 0 ≤ f ν x) (htendsto : ∀ x, Tendsto (fun ν ↦ f ν x) atTop (nhds 0)) :
    Tendsto (fun ν ↦ sSup (Set.range (f ν))) atTop (nhds 0) := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · simp [Set.range_eq_empty]
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_zero_of_antitone_continuous hcont hanti htendsto)
        (ε / 2) (half_pos hε)).exists_forall_of_atTop
    refine ⟨N, fun ν hν ↦ ?_⟩
    have hs0 : 0 ≤ sSup (Set.range (f ν)) := (hnonneg ν x₀).trans
      (le_csSup ((isCompact_univ.image (hcont ν)).bddAbove.mono (by simp [Set.image_univ]))
        ⟨x₀, rfl⟩)
    have hs_le : sSup (Set.range (f ν)) ≤ ε / 2 := csSup_le ⟨f ν x₀, x₀, rfl⟩ fun _ ⟨x, h⟩ ↦ by
      have hd := hN ν hν x
      simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hnonneg ν x)] at hd
      exact h ▸ hd.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith

end DiniCompact

/-! ### Part 4: Griffiths Curvature Form and Minimal Eigenvalue on Smooth Hermitian Bundles -/

section GriffithsUnitSphere

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Product of unit spheres in `(T_x M, g_σ)` and `(V_x, ‖·‖)` at `x ∈ M`. -/
def griffithsUnitSet (hσ : σ.IsKahlerForm E) (V : M → Type*) [∀ x, NormedAddCommGroup (V x)]
    (x : M) : Set (TangentSpace 𝓘(ℝ, E) x × V x) :=
  {p | hσ.toContMDiffRiemannianMetric.inner x p.1 p.1 = 1 ∧ ‖p.2‖ = 1}

/-- Definitional formula for `TauCeti.griffithsUnitSet`. -/
theorem griffithsUnitSet_def (hσ : σ.IsKahlerForm E) (V : M → Type*) [∀ x, NormedAddCommGroup (V x)]
    (x : M) : griffithsUnitSet hσ V x =
      {p | hσ.toContMDiffRiemannianMetric.inner x p.1 p.1 = 1 ∧ ‖p.2‖ = 1} := rfl

@[simp, grind =] theorem mem_griffithsUnitSet_iff (hσ : σ.IsKahlerForm E) (V : M → Type*)
    [∀ x, NormedAddCommGroup (V x)] (x : M) (p : TangentSpace 𝓘(ℝ, E) x × V x) :
    p ∈ griffithsUnitSet hσ V x ↔
      hσ.toContMDiffRiemannianMetric.inner x p.1 p.1 = 1 ∧ ‖p.2‖ = 1 := Iff.rfl

private theorem kahler_inner_pos (hσ : σ.IsKahlerForm E) (x : M) {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : v ≠ 0) : 0 < hσ.toContMDiffRiemannianMetric.inner x v v := by
  rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
  exact SmoothTwoForm.tames_iff.mp hσ.tames x v hv

private theorem normalize_kahler_tangent (hσ : σ.IsKahlerForm E) (x : M)
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ≠ 0) :
    let r := (Real.sqrt (hσ.toContMDiffRiemannianMetric.inner x v v))⁻¹
    hσ.toContMDiffRiemannianMetric.inner x (r • v) (r • v) = 1 := by
  have hg := kahler_inner_pos hσ x hv; dsimp only; simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hg.le, inv_mul_cancel₀ hg.ne']

/-- Compactness of `griffithsUnitSet hσ V x` when `V x` is finite-dimensional. -/
theorem isCompact_griffithsUnitSet (hσ : σ.IsKahlerForm E) {V : M → Type*}
    [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)] (x : M)
    [FiniteDimensional ℝ (V x)] : IsCompact (griffithsUnitSet hσ V x) := by
  let _ := kahlerRiemannianBundle hσ
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := FiniteDimensional.trans ℝ ℂ E
  have hp : griffithsUnitSet hσ V x =
      Metric.sphere (0 : TangentSpace 𝓘(ℝ, E) x) 1 ×ˢ Metric.sphere (0 : V x) 1 := by
    ext ⟨v, ξ⟩
    simp only [mem_griffithsUnitSet_iff, Set.mem_prod, Metric.mem_sphere, dist_zero_right,
      show hσ.toContMDiffRiemannianMetric.inner x v v = ‖v‖ ^ 2 from real_inner_self_eq_norm_sq v]
    exact ⟨fun ⟨hv, hξ⟩ ↦ ⟨by nlinarith [norm_nonneg v], hξ⟩,
      fun ⟨hv, hξ⟩ ↦ ⟨by rw [hv, one_pow], hξ⟩⟩
  rw [hp]
  exact (isCompact_sphere (0 : TangentSpace 𝓘(ℝ, E) x) 1).prod (isCompact_sphere (0 : V x) 1)

/-- Nonemptiness of `griffithsUnitSet hσ V x` when both base and fiber are nontrivial. -/
theorem nonempty_griffithsUnitSet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, NormedSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [Nontrivial E] [Nontrivial F] (hσ : σ.IsKahlerForm E) (x : M) :
    (griffithsUnitSet hσ V x).Nonempty := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : F)
  let e := (trivializationAt F V x).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt F V x)
  have hξ₀ : e.symm w₀ ≠ 0 := fun h ↦ hw₀ (by simpa using congrArg e h)
  exact ⟨((Real.sqrt (hσ.toContMDiffRiemannianMetric.inner x v₀ v₀))⁻¹ •
      (v₀ : TangentSpace 𝓘(ℝ, E) x), (‖e.symm w₀‖⁻¹ : ℝ) • e.symm w₀),
    normalize_kahler_tangent hσ x hv₀, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ₀)]⟩

end GriffithsUnitSphere

private theorem finiteDimensional_fiber {M : Type*} [TopologicalSpace M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] (x : M) : FiniteDimensional ℝ (V x) :=
  Module.Finite.equiv ((trivializationAt F V x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt F V x)).symm.toLinearEquiv

section GriffithsCurvature

variable {E M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞]

/-- Pointwise Griffiths curvature quadratic form `Θ(v, ξ) = Re ⟪i • R_∇(v, J_M v) ξ, ξ⟫`. -/
def griffithsCurvatureForm (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (ξ : V x) : ℝ :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  (inner ℂ (Complex.I • cov.curvatureTensor x v
    (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ξ) ξ).re

/-- Definitional formula for `TauCeti.griffithsCurvatureForm`. -/
theorem griffithsCurvatureForm_def (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (ξ : V x) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    griffithsCurvatureForm cov x v ξ = (inner ℂ (Complex.I • cov.curvatureTensor x v
      (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ξ) ξ).re := rfl

@[simp, grind =] theorem griffithsCurvatureForm_zero_left (x : M) (ξ : V x) :
    griffithsCurvatureForm cov x 0 ξ = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E; simp [griffithsCurvatureForm]

@[simp, grind =] theorem griffithsCurvatureForm_zero_right (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    griffithsCurvatureForm cov x v 0 = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E; simp [griffithsCurvatureForm]

/-- Quadratic homogeneity of `griffithsCurvatureForm` under real scaling of `v`. -/
theorem griffithsCurvatureForm_smul_left (x : M) (r : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) (ξ : V x) :
    griffithsCurvatureForm cov x (r • v) ξ = r ^ 2 * griffithsCurvatureForm cov x v ξ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have h1 (w : V x) : inner ℂ (r • w) ξ = (r : ℂ) * inner ℂ w ξ := by
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
  simp only [griffithsCurvatureForm, map_smul, LinearMap.smul_apply, smul_comm Complex.I r, h1,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring

/-- Quadratic homogeneity of `griffithsCurvatureForm` under real scaling of `ξ`. -/
theorem griffithsCurvatureForm_smul_right (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (r : ℝ) (ξ : V x) :
    griffithsCurvatureForm cov x v (r • ξ) = r ^ 2 * griffithsCurvatureForm cov x v ξ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have h1 (w : V x) : inner ℂ (r • w) (r • ξ) = (r : ℂ) * ((r : ℂ) * inner ℂ w ξ) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
  simp only [griffithsCurvatureForm, map_smul, smul_comm Complex.I r, h1,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring

/-- Hermitian quadratic homogeneity of `griffithsCurvatureForm` under complex scaling of `ξ`. -/
theorem griffithsCurvatureForm_complex_smul_right
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F V]
    (hcov : cov.IsComplexConnection) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (c : ℂ) (ξ : V x) :
    griffithsCurvatureForm cov x v (c • ξ) = ‖c‖ ^ 2 * griffithsCurvatureForm cov x v ξ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hcurv_c : cov.curvatureTensor x v
      (SmoothAlmostComplexStructure.ofComplexManifold E M x v) (c • ξ) =
      c • cov.curvatureTensor x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ξ := by
    obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
    obtain ⟨Y, hY, hYx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞
      (SmoothAlmostComplexStructure.ofComplexManifold E M x v)
    obtain ⟨σ, hσ, hσx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E) F ∞ ξ
    have hc (Z : Π y : M, TangentSpace 𝓘(ℝ, E) y) :
        (fun y ↦ cov (c • σ) y (Z y)) = c • fun y ↦ cov σ y (Z y) := funext fun y ↦ by
      simp only [Pi.smul_apply, hcov.complex_smul c (hσ.mdifferentiable (by simp) y), smul_apply]
    have hσc : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (c • σ)) :=
      (contMDiff_const (c := c)).smul_totalSpace hσ
    rw [← hYx, ← hXx, ← hσx, show c • σ x = (c • σ) x from rfl,
      cov.curvatureTensor_apply x hX hY hσc,
      cov.curvatureTensor_apply x hX hY hσ, curvatureOperator_apply, curvatureOperator_apply,
      hc Y, hc X, hcov.complex_smul c ((cov.contMDiff_apply hY hσ).mdifferentiable (by simp) x),
      hcov.complex_smul c ((cov.contMDiff_apply hX hσ).mdifferentiable (by simp) x),
      hcov.complex_smul c (hσ.mdifferentiable (by simp) x)]; simp only [smul_apply, smul_sub]
  rw [griffithsCurvatureForm, griffithsCurvatureForm, hcurv_c, smul_comm Complex.I c,
    inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Pointwise Griffiths semipositivity of a smooth connection `cov` at `x ∈ M`. -/
def IsGriffithsSemipositiveAt (x : M) : Prop :=
  ∀ (v : TangentSpace 𝓘(ℝ, E) x) (ξ : V x), 0 ≤ griffithsCurvatureForm cov x v ξ

/-- Definitional formula for `TauCeti.IsGriffithsSemipositiveAt`. -/
theorem isGriffithsSemipositiveAt_def (x : M) : IsGriffithsSemipositiveAt cov x =
    ∀ (v : TangentSpace 𝓘(ℝ, E) x) (ξ : V x), 0 ≤ griffithsCurvatureForm cov x v ξ := rfl

@[simp, grind =] theorem isGriffithsSemipositiveAt_iff (x : M) : IsGriffithsSemipositiveAt cov x ↔
    ∀ (v : TangentSpace 𝓘(ℝ, E) x) (ξ : V x), 0 ≤ griffithsCurvatureForm cov x v ξ := Iff.rfl

/-- Griffiths semipositivity of a smooth connection `cov` on a subset `S ⊆ M`. -/
def IsGriffithsSemipositiveOn (S : Set M) : Prop := ∀ x ∈ S, IsGriffithsSemipositiveAt cov x

/-- Definitional formula for `TauCeti.IsGriffithsSemipositiveOn`. -/
theorem isGriffithsSemipositiveOn_def (S : Set M) :
    IsGriffithsSemipositiveOn cov S = ∀ x ∈ S, IsGriffithsSemipositiveAt cov x := rfl

@[simp, grind =] theorem isGriffithsSemipositiveOn_iff (S : Set M) :
    IsGriffithsSemipositiveOn cov S ↔ ∀ x ∈ S, IsGriffithsSemipositiveAt cov x := Iff.rfl

/-- Pointwise strict Griffiths positivity of a smooth connection `cov` at `x ∈ M`. -/
def IsGriffithsPositiveAt (x : M) : Prop :=
  ∀ (v : TangentSpace 𝓘(ℝ, E) x) (ξ : V x), v ≠ 0 → ξ ≠ 0 → 0 < griffithsCurvatureForm cov x v ξ

/-- Definitional formula for `TauCeti.IsGriffithsPositiveAt`. -/
theorem isGriffithsPositiveAt_def (x : M) : IsGriffithsPositiveAt cov x =
    ∀ (v : TangentSpace 𝓘(ℝ, E) x) (ξ : V x),
      v ≠ 0 → ξ ≠ 0 → 0 < griffithsCurvatureForm cov x v ξ := rfl

@[simp, grind =] theorem isGriffithsPositiveAt_iff (x : M) : IsGriffithsPositiveAt cov x ↔
    ∀ (v : TangentSpace 𝓘(ℝ, E) x) (ξ : V x),
      v ≠ 0 → ξ ≠ 0 → 0 < griffithsCurvatureForm cov x v ξ := Iff.rfl

/-- Strict Griffiths positivity at `x` implies Griffiths semipositivity at `x`. -/
theorem IsGriffithsPositiveAt.isGriffithsSemipositiveAt {x : M}
    (h : IsGriffithsPositiveAt cov x) : IsGriffithsSemipositiveAt cov x := fun v ξ ↦ by
  by_cases hv : v = 0; · simp [hv]
  by_cases hξ : ξ = 0; · simp [hξ]
  exact (h v ξ hv hξ).le

section MinEigenvalue

variable {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Minimal Griffiths curvature eigenvalue over unit pairs `(v, ξ) ∈ S(T_x M) × S(V_x)`. -/
def griffithsMinEigenvalue (hσ : σ.IsKahlerForm E) (x : M) : ℝ :=
  sInf ((fun p : TangentSpace 𝓘(ℝ, E) x × V x ↦ griffithsCurvatureForm cov x p.1 p.2) ''
    griffithsUnitSet hσ V x)

/-- Definitional formula for `TauCeti.griffithsMinEigenvalue`. -/
theorem griffithsMinEigenvalue_def (hσ : σ.IsKahlerForm E) (x : M) :
    griffithsMinEigenvalue cov hσ x =
      sInf ((fun p : TangentSpace 𝓘(ℝ, E) x × V x ↦ griffithsCurvatureForm cov x p.1 p.2) ''
        griffithsUnitSet hσ V x) := rfl

/-- Nonnegative failure of Griffiths semipositivity at `x`: `max 0 (-griffithsMinEigenvalue)`. -/
def griffithsNegPart (hσ : σ.IsKahlerForm E) (x : M) : ℝ := max 0 (-griffithsMinEigenvalue cov hσ x)

/-- Definitional formula for `TauCeti.griffithsNegPart`. -/
theorem griffithsNegPart_def (hσ : σ.IsKahlerForm E) (x : M) :
    griffithsNegPart cov hσ x = max 0 (-griffithsMinEigenvalue cov hσ x) := rfl

/-- `griffithsNegPart` is always nonnegative. -/
theorem griffithsNegPart_nonneg (hσ : σ.IsKahlerForm E) (x : M) :
    0 ≤ griffithsNegPart cov hσ x := le_max_left _ _

/-- `griffithsNegPart` vanishes iff `griffithsMinEigenvalue` is nonnegative. -/
theorem griffithsNegPart_eq_zero_iff (hσ : σ.IsKahlerForm E) (x : M) :
    griffithsNegPart cov hσ x = 0 ↔ 0 ≤ griffithsMinEigenvalue cov hσ x := by
  rw [griffithsNegPart_def, max_eq_left_iff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Joint continuity of `(v, ξ) ↦ griffithsCurvatureForm cov x v ξ` on `T_x M × V_x`. -/
theorem continuous_griffithsCurvatureForm (x : M) :
    Continuous (fun p : TangentSpace 𝓘(ℝ, E) x × V x ↦ griffithsCurvatureForm cov x p.1 p.2) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (V x) := finiteDimensional_fiber F x
  let Jx : E →L[ℝ] E := (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x
  let T0 : E →L[ℝ] E →L[ℝ] V x →L[ℝ] V x := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap.toLinearMap).comp <| LinearMap.mk₂ ℝ
      (fun u v : E ↦ LinearMap.toContinuousLinearMap
        (cov.curvatureTensor x (u : TangentSpace 𝓘(ℝ, E) x) (v : TangentSpace 𝓘(ℝ, E) x)))
      (fun u₁ u₂ v ↦ ContinuousLinearMap.ext fun w ↦
        DFunLike.congr_fun (DFunLike.congr_fun ((cov.curvatureTensor x).map_add u₁ u₂) v) w)
      (fun r u v ↦ ContinuousLinearMap.ext fun w ↦
        DFunLike.congr_fun (DFunLike.congr_fun ((cov.curvatureTensor x).map_smul r u) v) w)
      (fun u v₁ v₂ ↦ ContinuousLinearMap.ext fun w ↦
        DFunLike.congr_fun ((cov.curvatureTensor x (u : TangentSpace 𝓘(ℝ, E) x)).map_add v₁ v₂) w)
      (fun r u v ↦ ContinuousLinearMap.ext fun w ↦
        DFunLike.congr_fun ((cov.curvatureTensor x (u : TangentSpace 𝓘(ℝ, E) x)).map_smul r v) w))
  exact Complex.continuous_re.comp ((continuous_const.smul
    (((T0.continuous.comp continuous_fst).clm_apply
      (Jx.continuous.comp continuous_fst)).clm_apply continuous_snd)).inner continuous_snd)

/-- Attainment of `griffithsMinEigenvalue` on the compact unit sphere product. -/
theorem exists_griffithsMinEigenvalue_attained [Nontrivial E] [Nontrivial F]
    (hσ : σ.IsKahlerForm E) (x : M) : ∃ p ∈ griffithsUnitSet hσ V x,
      griffithsCurvatureForm cov x p.1 p.2 = griffithsMinEigenvalue cov hσ x := by
  have : FiniteDimensional ℝ (V x) := finiteDimensional_fiber F x
  have hc := isCompact_griffithsUnitSet hσ (V := V) x
  have hne := nonempty_griffithsUnitSet (F := F) (V := V) hσ x
  obtain ⟨p, hp, hm⟩ := hc.exists_isMinOn hne (continuous_griffithsCurvatureForm cov x).continuousOn
  exact ⟨p, hp, le_antisymm (le_csInf (hne.image _) fun _ ⟨_, hq, h⟩ ↦ h ▸ hm hq)
    (csInf_le (hc.image (continuous_griffithsCurvatureForm cov x)).bddBelow ⟨p, hp, rfl⟩)⟩

/-- Lower bound `griffithsMinEigenvalue cov hσ x ≤ griffithsCurvatureForm cov x p.1 p.2`. -/
theorem griffithsMinEigenvalue_le_of_mem (hσ : σ.IsKahlerForm E) {x : M}
    {p : TangentSpace 𝓘(ℝ, E) x × V x} (hp : p ∈ griffithsUnitSet hσ V x) :
    griffithsMinEigenvalue cov hσ x ≤ griffithsCurvatureForm cov x p.1 p.2 := by
  have : FiniteDimensional ℝ (V x) := finiteDimensional_fiber F x
  exact csInf_le ((isCompact_griffithsUnitSet hσ (V := V) x).image
    (continuous_griffithsCurvatureForm cov x)).bddBelow ⟨p, hp, rfl⟩

/-- Global quadratic lower bound from `griffithsMinEigenvalue` on arbitrary `(v, ξ)`. -/
theorem mul_griffithsMinEigenvalue_le (hσ : σ.IsKahlerForm E) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) (ξ : V x) :
    hσ.toContMDiffRiemannianMetric.inner x v v * ‖ξ‖ ^ 2 * griffithsMinEigenvalue cov hσ x ≤
      griffithsCurvatureForm cov x v ξ := by
  by_cases hv : v = 0; · subst hv; simp
  by_cases hξ : ξ = 0; · subst hξ; simp
  have hg := kahler_inner_pos hσ x hv; have hξp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let r : ℝ := (Real.sqrt (hσ.toContMDiffRiemannianMetric.inner x v v))⁻¹
  have hm := griffithsMinEigenvalue_le_of_mem cov hσ (p := (r • v, (‖ξ‖⁻¹ : ℝ) • ξ))
    ⟨normalize_kahler_tangent hσ x hv, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hξp.le),
        inv_mul_cancel₀ hξp.ne']⟩
  rw [griffithsCurvatureForm_smul_left, griffithsCurvatureForm_smul_right,
    show r ^ 2 = (hσ.toContMDiffRiemannianMetric.inner x v v)⁻¹ by
      simp only [r, inv_pow, Real.sq_sqrt hg.le], inv_pow] at hm
  calc hσ.toContMDiffRiemannianMetric.inner x v v * ‖ξ‖ ^ 2 * griffithsMinEigenvalue cov hσ x
      ≤ _ := mul_le_mul_of_nonneg_left hm (mul_pos hg (sq_pos_of_pos hξp)).le
    _ = griffithsCurvatureForm cov x v ξ := by field_simp [hg.ne', hξp.ne']

/-- Characterization of Griffiths semipositivity via nonnegativity of `griffithsMinEigenvalue`. -/
theorem isGriffithsSemipositiveAt_iff_griffithsMinEigenvalue_nonneg [Nontrivial E] [Nontrivial F]
    (hσ : σ.IsKahlerForm E) (x : M) :
    IsGriffithsSemipositiveAt cov x ↔ 0 ≤ griffithsMinEigenvalue cov hσ x := by
  refine ⟨fun h ↦ ?_, fun h v ξ ↦ ?_⟩
  · obtain ⟨p, -, hp⟩ := exists_griffithsMinEigenvalue_attained cov hσ x; exact hp ▸ h p.1 p.2
  · have hg : 0 ≤ hσ.toContMDiffRiemannianMetric.inner x v v := by
      by_cases hv : v = 0; · subst hv; simp
      exact (kahler_inner_pos hσ x hv).le
    exact (mul_nonneg (mul_nonneg hg (sq_nonneg _)) h).trans
      (mul_griffithsMinEigenvalue_le cov hσ x v ξ)

/-- Characterization of Griffiths semipositivity via vanishing of `griffithsNegPart`. -/
theorem isGriffithsSemipositiveAt_iff_griffithsNegPart_eq_zero [Nontrivial E] [Nontrivial F]
    (hσ : σ.IsKahlerForm E) (x : M) :
    IsGriffithsSemipositiveAt cov x ↔ griffithsNegPart cov hσ x = 0 :=
  (isGriffithsSemipositiveAt_iff_griffithsMinEigenvalue_nonneg cov hσ x).trans
    (griffithsNegPart_eq_zero_iff cov hσ x).symm

/-- Characterization of strict Griffiths positivity via `0 < griffithsMinEigenvalue`. -/
theorem isGriffithsPositiveAt_iff_griffithsMinEigenvalue_pos [Nontrivial E] [Nontrivial F]
    (hσ : σ.IsKahlerForm E) (x : M) :
    IsGriffithsPositiveAt cov x ↔ 0 < griffithsMinEigenvalue cov hσ x := by
  refine ⟨fun h ↦ ?_, fun h v ξ hv hξ ↦ (mul_pos (mul_pos (kahler_inner_pos hσ x hv)
      (sq_pos_of_pos (norm_pos_iff.mpr hξ))) h).trans_le
        (mul_griffithsMinEigenvalue_le cov hσ x v ξ)⟩
  obtain ⟨p, hp, hpeq⟩ := exists_griffithsMinEigenvalue_attained cov hσ x; rw [← hpeq]
  have hv : p.1 ≠ 0 := fun h0 ↦ by
    have hi := hp.1
    rw [h0, SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
      SmoothBundleForm.eval₂_zero_left] at hi; norm_num at hi
  exact h p.1 p.2 hv (fun h0 ↦ by simpa [h0] using hp.2)

end MinEigenvalue

end GriffithsCurvature

section TrivialAndWitnesses

/-- The canonical flat connection `CovariantDerivative.trivial` has vanishing curvature tensor. -/
theorem curvatureTensor_trivial_eq_zero
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (x : M) :
    (CovariantDerivative.trivial (I := I) (M := M) F).curvatureTensor x = 0 := by
  ext u v w
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ w
  rw [curvatureTensor_apply _ x hX hY hσ, curvatureOperator_apply]
  simp only [CovariantDerivative.trivial_apply, LinearMap.zero_apply]
  have hσf : ContMDiff I 𝓘(ℝ, F) ∞ (σ : M → F) := fun y ↦ by
    simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using hσ y
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  exact sub_eq_zero.mpr (mvfderiv_mlieBracket (𝕜 := ℝ) (I := I) (F := F) (n := ∞)
    (hσf x) (by simp) (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)).symm

private def linearMagneticForm (c : ℝ) (z : ℂ) :
    Bundle.Trivial ℂ ℂ z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] Bundle.Trivial ℂ ℂ z :=
  (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).comp
    ((ContinuousLinearMap.lsmul ℂ ℂ (((c * z.re : ℝ) : ℂ) * Complex.I)).restrictScalars ℝ)

private theorem linearMagneticForm_apply (c : ℝ) (z ξ v : ℂ) :
    linearMagneticForm c z ξ (v : TangentSpace 𝓘(ℝ, ℂ) z) =
      ((c * z.re * v.im : ℝ) : ℂ) * Complex.I * ξ := by
  change v.im • ((((c * z.re : ℝ) : ℂ) * Complex.I) * ξ) = _
  simp only [Complex.real_smul, Complex.ofReal_mul]; ring

private def magneticCov (c : ℝ) : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (Bundle.Trivial ℂ ℂ) :=
  (CovariantDerivative.trivial (I := 𝓘(ℝ, ℂ)) (M := ℂ) ℂ).addOneForm (linearMagneticForm c)

private theorem contMDiffCovariantDerivative_magneticCov (c : ℝ) :
    ContMDiffCovariantDerivative (magneticCov c) ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩; rw [contMDiffOn_univ] at hσ ⊢
  let tr := CovariantDerivative.trivial (I := 𝓘(ℝ, ℂ)) (M := ℂ) ℂ
  have hσf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (σ : ℂ → ℂ) := fun z ↦ by
    simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using (hσ.of_le (by simp)) z
  have htriv : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) ∞
      (fun x : ℂ ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ)
        (E := fun w : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) w →L[ℝ] Bundle.Trivial ℂ ℂ w) x (tr σ x)) :=
    contMDiffOn_univ.mp <|
      (inferInstance : ContMDiffCovariantDerivative tr ∞).contMDiff.contMDiff hσ.contMDiffOn
  have hL : ContDiff ℝ ∞ (fun z : ℂ ↦ (linearMagneticForm c z (σ z) : ℂ →L[ℝ] ℂ)) :=
    contDiff_clm_apply_iff.mpr fun v ↦ by
      have heq : (fun z : ℂ ↦ ((linearMagneticForm c z (σ z) : ℂ →L[ℝ] ℂ)) v) =
          fun z : ℂ ↦ (((c * v.im : ℝ) : ℂ) * Complex.I) * ((z.re : ℂ) * σ z) :=
        funext fun z ↦ by
          rw [linearMagneticForm_apply]; simp only [Complex.ofReal_mul]; ring
      exact heq ▸ contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).mul
        (contMDiff_iff_contDiff.mp hσf))
  exact htriv.add_section fun z ↦ (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id,
    hL.contMDiff.contMDiffAt.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun w ↦ by
      simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization]; ext v; simp; rfl⟩

private theorem griffithsCurvatureForm_magneticCov (c : ℝ) (z : ℂ)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) (ξ : Bundle.Trivial ℂ ℂ z) :
    let _ := contMDiffCovariantDerivative_magneticCov c
    griffithsCurvatureForm (magneticCov c) z v ξ =
      -c * Complex.normSq (v : ℂ) * Complex.normSq (ξ : ℂ) := by
  let _ := contMDiffCovariantDerivative_magneticCov c; dsimp only
  let tr := CovariantDerivative.trivial (I := 𝓘(ℝ, ℂ)) (M := ℂ) ℂ
  have hcurv (u w η : ℂ) : (magneticCov c).curvatureTensor z (u : TangentSpace 𝓘(ℝ, ℂ) z)
      (w : TangentSpace 𝓘(ℝ, ℂ) z) η =
      ((c * (u.re * w.im - w.re * u.im) : ℝ) : ℂ) * Complex.I * η := by
    let mkVF (a : ℂ) : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y := fun _ ↦ a
    let X : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y := mkVF u
    let Y : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y := mkVF w
    let σ : Π y : ℂ, Bundle.Trivial ℂ ℂ y := fun _ ↦ η
    have hvf (a : ℂ) : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (T% (mkVF a)) := fun _ ↦ by
      rw [contMDiffAt_section_iff]
      exact (contMDiffAt_const (c := a)).congr_of_eventuallyEq <|
        Filter.Eventually.of_forall fun y ↦ by
          dsimp only; rw [trivializationAt_model_space_apply]
    have hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (T% σ) := fun _ ↦ by
      simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply] using contMDiffAt_const
    have htriv_curv : tr.curvatureOperator X Y σ z = 0 := by
      rw [← tr.curvatureTensor_apply z (hvf u) (hvf w) hσ, curvatureTensor_trivial_eq_zero z]
      simp only [LinearMap.zero_apply]
    have htriv_c (Z : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y) (y : ℂ) : tr σ y (Z y) = 0 := by
      simp [tr, CovariantDerivative.trivial_apply, σ, mvfderiv_const]
    let k (a : ℂ) : ℂ := ((c * a.im : ℝ) : ℂ) * Complex.I * η
    have hA_eq (a : ℂ) : (fun y : ℂ ↦ linearMagneticForm c y (σ y) (a : TangentSpace 𝓘(ℝ, ℂ) y)) =
        fun y : ℂ ↦ k a * (y.re : ℂ) :=
      funext fun y ↦ by rw [linearMagneticForm_apply]; simp [σ, k, Complex.ofReal_mul]; ring
    have hdA (a : ℂ) : HasFDerivAt (fun y : ℂ ↦ k a * (y.re : ℂ))
        (((ContinuousLinearMap.lsmul ℂ ℂ (k a)).restrictScalars ℝ).comp
          (Complex.ofRealCLM.comp Complex.reCLM)) z :=
      ((ContinuousLinearMap.lsmul ℂ ℂ (k a)).restrictScalars ℝ).hasFDerivAt.comp
        z (Complex.ofRealCLM.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt)
    have hA_d (a : ℂ) : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (T% (fun y : ℂ ↦ linearMagneticForm c y (σ y) (a : TangentSpace 𝓘(ℝ, ℂ) y))) z := by
      simpa only [mdifferentiableAt_section, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply, hA_eq a] using (hdA a).differentiableAt.mdifferentiableAt
    have hd (a b : ℂ) : mvfderiv 𝓘(ℝ, ℂ)
        (fun y : ℂ ↦ linearMagneticForm c y (σ y) (a : TangentSpace 𝓘(ℝ, ℂ) y)) z
        (b : TangentSpace 𝓘(ℝ, ℂ) z) = k a * (b.re : ℂ) := by
      rw [hA_eq a, TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (x := z) (v := b), (hdA a).fderiv]; rfl
    have ht0 (Z : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y) : MDifferentiableAt 𝓘(ℝ, ℂ)
        (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (T% (fun y : ℂ ↦ tr σ y (Z y))) z := by
      simpa only [mdifferentiableAt_section, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply, htriv_c Z] using mdifferentiableAt_const (c := (0 : ℂ))
    change (magneticCov c).curvatureTensor z (X z) (Y z) (σ z) = _
    rw [(magneticCov c).curvatureTensor_apply z (hvf u) (hvf w) hσ, magneticCov,
      curvatureOperator_addOneForm tr (linearMagneticForm c) (ht0 X) (ht0 Y) (hA_d u) (hA_d w),
      htriv_curv, CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply, hd w u,
      hd u w, mlieBracket_const_model_space u w z, map_zero, htriv_c Y z, htriv_c X z, map_zero,
      show (0 : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] Bundle.Trivial ℂ ℂ z) u = 0 from rfl,
      show (0 : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] Bundle.Trivial ℂ ℂ z) w = 0 from rfl]
    simp only [zero_add, sub_zero, k, σ, X, Y, mkVF, linearMagneticForm_apply]; push_cast; ring
  let vc : ℂ := v; let ξc : ℂ := ξ
  have hJv : SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v =
      ((Complex.I * vc : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z) :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) z v
  rw [griffithsCurvatureForm_def, hJv, hcurv vc (Complex.I * vc) ξc]
  have hdet : vc.re * (Complex.I * vc).im - (Complex.I * vc).re * vc.im = Complex.normSq vc := by
    simp [Complex.normSq_apply]
  have hmul : Complex.I • (((c * Complex.normSq vc : ℝ) : ℂ) * Complex.I * ξc) =
      ((-c * Complex.normSq vc : ℝ) : ℂ) • ξc := by
    simp only [smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul]
    linear_combination ((c : ℂ) * (Complex.normSq vc : ℂ) * ξc) * Complex.I_mul_I
  change (inner ℂ (Complex.I • (((c * (vc.re * (Complex.I * vc).im -
    (Complex.I * vc).re * vc.im) : ℝ) : ℂ) * Complex.I * ξc)) ξc).re = _
  rw [hdet, hmul, inner_smul_left, Complex.conj_ofReal, RCLike.inner_apply, Complex.mul_conj]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, vc, ξc]

/-- **Nontrivial Griffiths curvature witnesses on `Bundle.Trivial ℂ ℂ` over `(ℂ, ω_std)`**:
flat, strictly Griffiths positive, and non-semipositive connections. -/
theorem exists_nontrivial_griffiths_witnesses :
    let cov₀ := CovariantDerivative.trivial (I := 𝓘(ℝ, ℂ)) (M := ℂ) ℂ
    Nontrivial ℂ ∧ (∀ (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) (ξ : Bundle.Trivial ℂ ℂ z),
        griffithsCurvatureForm cov₀ z v ξ = 0) ∧
      IsGriffithsSemipositiveOn cov₀ Set.univ ∧ ¬ IsGriffithsPositiveAt cov₀ 0 ∧
      (∀ z, griffithsMinEigenvalue cov₀ isKahler_complexPlaneKahlerForm z = 0) ∧
      (∀ z, griffithsNegPart cov₀ isKahler_complexPlaneKahlerForm z = 0) ∧
      (∃ (cov₁ : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (Bundle.Trivial ℂ ℂ))
        (_ : ContMDiffCovariantDerivative cov₁ ∞), IsGriffithsPositiveAt cov₁ 0 ∧
        0 < griffithsMinEigenvalue cov₁ isKahler_complexPlaneKahlerForm 0 ∧
        griffithsNegPart cov₁ isKahler_complexPlaneKahlerForm 0 = 0) ∧
      (∃ (cov₂ : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (Bundle.Trivial ℂ ℂ))
        (_ : ContMDiffCovariantDerivative cov₂ ∞), ¬ IsGriffithsSemipositiveAt cov₂ 0 ∧
        0 < griffithsNegPart cov₂ isKahler_complexPlaneKahlerForm 0) := by
  let cov₀ := CovariantDerivative.trivial (I := 𝓘(ℝ, ℂ)) (M := ℂ) ℂ
  have hz (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) (ξ : Bundle.Trivial ℂ ℂ z) :
      griffithsCurvatureForm cov₀ z v ξ = 0 := by
    rw [griffithsCurvatureForm_def, curvatureTensor_trivial_eq_zero z]; simp
  have hm₀ (z : ℂ) : griffithsMinEigenvalue cov₀ isKahler_complexPlaneKahlerForm z = 0 := by
    obtain ⟨p, -, hp⟩ :=
      exists_griffithsMinEigenvalue_attained cov₀ isKahler_complexPlaneKahlerForm z
    rw [← hp, hz]
  let v₁ : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := (1 : ℂ)
  refine ⟨inferInstance, hz, fun z _ v ξ ↦ (hz z v ξ).ge, fun hpos ↦ by
    have h0 := hpos v₁ (1 : ℂ) (one_ne_zero : (1 : ℂ) ≠ 0) one_ne_zero
    rw [hz] at h0; exact lt_irrefl 0 h0, hm₀,
    fun z ↦ by rw [griffithsNegPart_def, hm₀ z]; simp, ?_, ?_⟩
  · let _ := contMDiffCovariantDerivative_magneticCov (-1)
    have hp : IsGriffithsPositiveAt (magneticCov (-1)) 0 := fun v ξ hv hξ ↦ by
      rw [griffithsCurvatureForm_magneticCov (-1) 0 v ξ]
      nlinarith [Complex.normSq_pos.mpr hv, Complex.normSq_pos.mpr hξ]
    exact ⟨magneticCov (-1), contMDiffCovariantDerivative_magneticCov (-1), hp,
      (isGriffithsPositiveAt_iff_griffithsMinEigenvalue_pos _ _ 0).mp hp,
      (isGriffithsSemipositiveAt_iff_griffithsNegPart_eq_zero _ _ 0).mp
        hp.isGriffithsSemipositiveAt⟩
  · let _ := contMDiffCovariantDerivative_magneticCov 1
    have hn : ¬ IsGriffithsSemipositiveAt (magneticCov 1) 0 := fun hsemi ↦ by
      have h1 := hsemi v₁ (1 : ℂ)
      rw [griffithsCurvatureForm_magneticCov 1 0 v₁ (1 : ℂ),
        show Complex.normSq (v₁ : ℂ) = 1 from Complex.normSq_one] at h1; norm_num at h1
    exact ⟨magneticCov 1, contMDiffCovariantDerivative_magneticCov 1, hn, lt_of_le_of_ne
      (griffithsNegPart_nonneg _ _ _) (Ne.symm (mt
        (isGriffithsSemipositiveAt_iff_griffithsNegPart_eq_zero _ _ 0).mpr hn))⟩

end TrivialAndWitnesses

end TauCeti
