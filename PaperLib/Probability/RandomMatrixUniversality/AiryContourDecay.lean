module

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge
public import PaperLib.Probability.SpinGlassConformalKPZ.AiryIntegral

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Shifted-Contour Airy Representation and Exponential Strip Decay

This module establishes the analytic foundations for the Airy integral operators underlying the
Painlevé II representation of the Tracy--Widom laws:

1. Macdonald--Airy connection `real_airyAi_eq_besselK`, strict positivity `real_airyAi_pos`,
   large-argument asymptotics of `Real.besselK` and `Real.airyAi`, and strict antitonicity of
   `Real.airyAi` on `[0, ∞)`.
2. Shifted-contour integral representation `airyContour c z = TauCeti.airyAi z` ($c > 0$) and the
   corresponding integral formula for `deriv TauCeti.airyAi`, yielding arbitrary-rate exponential
   decay on horizontal strips $|\mathrm{Im}\,z| \le R$.
3. Improper integral factorization `re_airyKernel_eq_integral_Ioi` of the Airy kernel
   $K_{\mathrm{Ai}}(x, y) = \int_0^\infty \mathrm{Ai}(x + t)\,\mathrm{Ai}(y + t)\,dt$ and
   arbitrary-rate exponential kernel decay `exists_abs_re_airyKernel_le_exp`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Macdonald--Airy connection, positivity, asymptotics, and monotonicity -/

private lemma one_add_add_sq_div_two_le_exp {v : ℝ} (hv : 0 ≤ v) :
    1 + v + v ^ 2 / 2 ≤ Real.exp v := by
  have h := Real.sum_le_exp_of_nonneg hv 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at h
  norm_num at h
  linarith

private lemma sq_div_two_le_cosh_sub_one (u : ℝ) : u ^ 2 / 2 ≤ Real.cosh u - 1 := by
  have hsinh : ∀ v : ℝ, 0 ≤ v → v ≤ Real.sinh v := fun v hv ↦ by
    have hinv : Real.exp (-v) ≤ (1 + v + v ^ 2 / 2)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (one_add_add_sq_div_two_le_exp hv)
    have hbal : (1 + v + v ^ 2 / 2) - (1 + v + v ^ 2 / 2)⁻¹ - 2 * v =
        v ^ 4 / (4 * (1 + v + v ^ 2 / 2)) := by field_simp; ring
    rw [Real.sinh_eq]
    linarith [one_add_add_sq_div_two_le_exp hv,
      show 0 ≤ v ^ 4 / (4 * (1 + v + v ^ 2 / 2)) by positivity]
  have habs : |u / 2| ≤ |Real.sinh (u / 2)| := by
    rcases le_total 0 (u / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (h.trans (hsinh _ h))]
      exact hsinh _ h
    · rw [abs_of_nonpos h, ← abs_neg, ← Real.sinh_neg,
        abs_of_nonneg ((neg_nonneg.mpr h).trans (hsinh _ (neg_nonneg.mpr h)))]
      exact hsinh _ (neg_nonneg.mpr h)
  have h2 : Real.cosh u = 2 * Real.sinh (u / 2) ^ 2 + 1 := by
    rw [show Real.cosh u = Real.cosh (2 * (u / 2)) by congr 1; ring,
      Real.cosh_two_mul, Real.cosh_sq]
    ring
  linarith [sq_le_sq.mpr habs]

private lemma cosh_le_exp_abs_real (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith [Real.exp_le_exp.mpr (show -u ≤ u by linarith)]
  · rw [abs_of_neg hu]
    linarith [Real.exp_le_exp.mpr (show u ≤ -u by linarith)]

/-- **Macdonald--Airy identity**: for every `x > 0`,
`Ai(x) = (1 / π) * √(x / 3) * K_{1/3}((2 / 3) * x ^ (3 / 2))`. -/
theorem real_airyAi_eq_besselK {x : ℝ} (hx : 0 < x) :
    Real.airyAi x =
      (1 / Real.pi) * Real.sqrt (x / 3) * Real.besselK (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) := by
  have hy : 0 < 2 / 3 * x ^ (3 / 2 : ℝ) := by positivity
  have hK := Real.two_mul_sin_pi_mul_besselK (1 / 3) hy
  have hsin : Real.sin (Real.pi * (1 / 3)) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  rw [hsin] at hK
  have hdiff : Real.besselI (-1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) -
      Real.besselI (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) =
      (Real.sqrt 3 / Real.pi) * Real.besselK (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [show (-1 / 3 : ℝ) = -(1 / 3) by ring]
    field_simp [hpi] at hK ⊢
    linarith
  rw [Real.airyAi_eq_besselI hx, hdiff]
  have hrt : Real.sqrt x / 3 * (Real.sqrt 3 / Real.pi) = (1 / Real.pi) * Real.sqrt (x / 3) := by
    rw [Real.sqrt_div hx.le]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [h3ne, hpi]
    nlinarith [h3]
  linear_combination Real.besselK (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) * hrt

/-- `Real.airyAi x` is strictly positive for every `x ≥ 0`. -/
theorem real_airyAi_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Real.airyAi x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.airyAi_zero]
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by norm_num))
  · rw [real_airyAi_eq_besselK hx_pos]
    exact mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity)))
      (Real.besselK_pos (1 / 3) (by positivity))

/-- Leading large-argument asymptotic of Macdonald's function `Real.besselK ν`:
`√(2 x / π) * exp x * K_ν(x) → 1` as `x → +∞`. -/
theorem tendsto_besselK_asymptotic (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.sqrt (2 * x / Real.pi) * Real.exp x * Real.besselK ν x)
      atTop (nhds 1) := by
  have hev : (fun x : ℝ ↦ Real.sqrt (2 * x / Real.pi) * Real.exp x * Real.besselK ν x) =ᶠ[atTop]
      fun x : ℝ ↦ Real.sqrt (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-x * (Real.cosh (t / Real.sqrt x) - 1)) * Real.cosh (ν * (t / Real.sqrt x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Real.exp (-x * (Real.cosh u - 1)) * Real.cosh (ν * u)) 0 (inv_pos.mpr hsq)
    rw [mul_zero, inv_inv, smul_eq_mul,
      show (fun t : ℝ ↦ Real.exp (-x * (Real.cosh ((Real.sqrt x)⁻¹ * t) - 1)) *
          Real.cosh (ν * ((Real.sqrt x)⁻¹ * t))) =
        fun t : ℝ ↦ Real.exp (-x * (Real.cosh (t / Real.sqrt x) - 1)) *
          Real.cosh (ν * (t / Real.sqrt x)) from funext fun _ ↦ by simp only [div_eq_inv_mul]]
      at hsub
    have hexp_in : Real.exp x * Real.besselK ν x =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-x * (Real.cosh u - 1)) * Real.cosh (ν * u) := by
      rw [Real.besselK_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [mul_assoc, hexp_in,
      show Real.sqrt (2 * x / Real.pi) = Real.sqrt (2 / Real.pi) * Real.sqrt x by
        rw [show 2 * x / Real.pi = (2 / Real.pi) * x by ring, Real.sqrt_mul (by positivity)],
      mul_assoc, ← hsub]
  refine Tendsto.congr' hev.symm ?_
  have hdom_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2 + |ν| * t)) (Set.Ioi 0) := by
    refine (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (Real.exp (ν ^ 2))).integrableOn).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t / 2 - |ν|), sq_abs ν])
  have hlim_int : Tendsto
      (fun x : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-x * (Real.cosh (t / Real.sqrt x) - 1)) * Real.cosh (ν * (t / Real.sqrt x)))
      atTop (nhds (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * t ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2 + |ν| * t))
      (Eventually.of_forall fun _ ↦ by fun_prop) ?_ hdom_int ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hsq_ge : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
      have hx_pos : 0 < x := zero_lt_one.trans_le hx
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp1 : -x * (Real.cosh (t / Real.sqrt x) - 1) ≤ -t ^ 2 / 2 := by
        have h1 : x * ((t / Real.sqrt x) ^ 2 / 2) = t ^ 2 / 2 := by
          rw [div_pow, Real.sq_sqrt hx_pos.le]; field_simp
        nlinarith [sq_div_two_le_cosh_sub_one (t / Real.sqrt x)]
      have hcosh_ub : Real.cosh (ν * (t / Real.sqrt x)) ≤ Real.exp (|ν| * t) := by
        refine (cosh_le_exp_abs_real _).trans (Real.exp_le_exp.mpr ?_)
        rw [abs_mul, abs_div, abs_of_pos ht, abs_of_pos (zero_lt_one.trans_le hsq_ge)]
        exact mul_le_mul_of_nonneg_left (div_le_self ht.le hsq_ge) (abs_nonneg ν)
      exact (mul_le_mul (Real.exp_le_exp.mpr hexp1) hcosh_ub (Real.cosh_pos _).le
        (by positivity)).trans_eq (Real.exp_add _ _).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hu0 : Tendsto (fun x : ℝ ↦ t / Real.sqrt x) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x ↦
            (Real.sqrt_eq_rpow x).symm)
      have hsinh_slope : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
        simpa [slope, Real.sinh_zero, Real.cosh_zero, div_eq_inv_mul] using
          hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sinh 0)
      have hu2_0 : Tendsto (fun x : ℝ ↦ t / (2 * Real.sqrt x)) atTop (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by have h := hu0.div_const 2; rw [zero_div] at h; exact h.congr fun _ ↦ by ring) ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact Set.mem_compl_singleton_iff.mpr
          (div_ne_zero ht.ne' (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hx).ne'))
      have hexp_lim : Tendsto (fun x : ℝ ↦ -x * (Real.cosh (t / Real.sqrt x) - 1)) atTop
          (nhds (-(1 / 2) * t ^ 2)) := by
        have hlim := ((hsinh_slope.comp hu2_0).pow 2).const_mul (-(1 / 2) * t ^ 2)
        rw [one_pow, mul_one] at hlim
        refine hlim.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        dsimp [Function.comp]
        rw [show t / Real.sqrt x = 2 * (t / (2 * Real.sqrt x)) by ring, Real.cosh_two_mul,
          Real.cosh_sq]
        have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
        have ht0 : t ≠ 0 := ht.ne'
        have hsq0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
        field_simp; nlinarith
      have hcosh_lim : Tendsto (fun x : ℝ ↦ Real.cosh (ν * (t / Real.sqrt x))) atTop (nhds 1) := by
        have h := (Real.continuous_cosh.tendsto 0).comp (by simpa using hu0.const_mul ν)
        rwa [Real.cosh_zero] at h
      simpa using ((Real.continuous_exp.tendsto _).comp hexp_lim).mul hcosh_lim
  rw [integral_gaussian_Ioi (1 / 2)] at hlim_int
  have hprod : Real.sqrt (2 / Real.pi) * (Real.sqrt (Real.pi / (1 / 2)) / 2) = 1 := by
    rw [← mul_div_assoc, ← Real.sqrt_mul (by positivity),
      show 2 / Real.pi * (Real.pi / (1 / 2)) = 2 ^ 2 by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hfinal := hlim_int.const_mul (Real.sqrt (2 / Real.pi))
  rwa [hprod] at hfinal

/-- Leading large-argument asymptotic of `Real.airyAi`:
`2 * √π * x ^ (1 / 4) * exp ((2 / 3) * x ^ (3 / 2)) * Ai(x) → 1` as `x → +∞`. -/
theorem tendsto_real_airyAi_asymptotic :
    Tendsto
      (fun x : ℝ ↦
        2 * Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) *
          Real.exp (2 / 3 * x ^ (3 / 2 : ℝ)) * Real.airyAi x)
      atTop (nhds 1) := by
  have hy_top : Tendsto (fun t : ℝ ↦ 2 / 3 * t ^ (3 / 2 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_rpow_atTop (by norm_num))
  refine ((tendsto_besselK_asymptotic (1 / 3)).comp hy_top).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp [Function.comp]
  rw [real_airyAi_eq_besselK ht]
  have hsq : Real.sqrt (2 * (2 / 3 * t ^ (3 / 2 : ℝ)) / Real.pi) ^ 2 =
      (2 * Real.sqrt Real.pi * t ^ (1 / 4 : ℝ) * (1 / Real.pi * Real.sqrt (t / 3))) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity),
      show (t ^ (1 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num,
      show t ^ (3 / 2 : ℝ) = t ^ (1 / 2 : ℝ) * t by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add ht, Real.rpow_one]]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  have heq : Real.sqrt (2 * (2 / 3 * t ^ (3 / 2 : ℝ)) / Real.pi) =
      2 * Real.sqrt Real.pi * t ^ (1 / 4 : ℝ) * (1 / Real.pi * Real.sqrt (t / 3)) := by
    have h1 : 0 ≤ Real.sqrt (2 * (2 / 3 * t ^ (3 / 2 : ℝ)) / Real.pi) := by positivity
    have h2 : 0 ≤ 2 * Real.sqrt Real.pi * t ^ (1 / 4 : ℝ) *
        (1 / Real.pi * Real.sqrt (t / 3)) := by positivity
    nlinarith
  rw [heq]; ring

/-- `Real.airyAi x → 0` as `x → +∞`. -/
theorem tendsto_real_airyAi_atTop : Tendsto Real.airyAi atTop (nhds 0) := by
  have hpref_top : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt Real.pi * t ^ (1 / 4 : ℝ) *
      Real.exp (2 / 3 * t ^ (3 / 2 : ℝ))) atTop atTop :=
    Tendsto.atTop_mul_atTop₀
      (Tendsto.const_mul_atTop (by positivity) (tendsto_rpow_atTop (by norm_num)))
      (Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop (by norm_num) (tendsto_rpow_atTop (by norm_num))))
  refine (tendsto_real_airyAi_asymptotic.div_atTop hpref_top).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact mul_div_cancel_left₀ (Real.airyAi t) (by positivity :
    2 * Real.sqrt Real.pi * t ^ (1 / 4 : ℝ) * Real.exp (2 / 3 * t ^ (3 / 2 : ℝ)) ≠ 0)

/-- `deriv Real.airyAi x < 0` for every `x ≥ 0`. -/
theorem deriv_real_airyAi_neg {x : ℝ} (hx : 0 ≤ x) : deriv Real.airyAi x < 0 := by
  have hmono : StrictMonoOn (deriv Real.airyAi) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Real.contDiff_airyAi.continuous_deriv (by simp)).continuousOn fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    rw [Real.deriv_deriv_airyAi t]
    exact mul_pos ht (real_airyAi_pos ht.le)
  by_contra hnot
  push Not at hnot
  have h1 : 0 < deriv Real.airyAi (x + 1) :=
    hnot.trans_lt (hmono hx (show (0 : ℝ) ≤ x + 1 by linarith) (lt_add_one x))
  have haff : MonotoneOn (fun t : ℝ ↦ Real.airyAi t - deriv Real.airyAi (x + 1) * t)
      (Set.Ici (x + 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (x + 1))
      (Real.continuous_airyAi.sub (continuous_const.mul continuous_id)).continuousOn
      ((Real.differentiable_airyAi.sub (differentiable_id.const_mul _)).differentiableOn)
      fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    have hd : HasDerivAt (fun s : ℝ ↦ Real.airyAi s - deriv Real.airyAi (x + 1) * s)
        (deriv Real.airyAi t - deriv Real.airyAi (x + 1)) t :=
      ((Real.differentiable_airyAi t).hasDerivAt.sub
        ((hasDerivAt_id t).const_mul (deriv Real.airyAi (x + 1)))).congr_deriv (by ring)
    rw [hd.deriv, sub_nonneg]
    exact hmono.monotoneOn (by linarith : (0 : ℝ) ≤ x + 1) (by linarith : (0 : ℝ) ≤ t) ht.le
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_order.mp tendsto_real_airyAi_atTop).2 1 zero_lt_one)
  let y : ℝ := max M (x + 1 + 1 / deriv Real.airyAi (x + 1))
  have hy1 : x + 1 ≤ y := le_trans (by linarith [div_pos zero_lt_one h1]) (le_max_right M _)
  have hge := haff (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy1) hy1
  have hbig : 1 ≤ deriv Real.airyAi (x + 1) * (y - (x + 1)) := by
    have hsub : 1 / deriv Real.airyAi (x + 1) ≤ y - (x + 1) := by
      linarith [le_max_right M (x + 1 + 1 / deriv Real.airyAi (x + 1))]
    simpa only [mul_one_div_cancel h1.ne'] using mul_le_mul_of_nonneg_left hsub h1.le
  have hqy_lt : Real.airyAi y < 1 := hM y (le_max_left _ _)
  have hqx1_pos : 0 < Real.airyAi (x + 1) := real_airyAi_pos (by linarith)
  linarith

/-- `Real.airyAi` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_real_airyAi_Ici : StrictAntiOn Real.airyAi (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) Real.continuous_airyAi.continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  exact deriv_real_airyAi_neg ht.le

/-! ### Shifted-contour Airy integral and identification with `TauCeti.airyAi` -/

/-- Exponent `i (λ + ic) ^ 3 / 3 + i (λ + ic) z` of the shifted-contour Airy integrand. -/
@[expose] def airyContourExponent (c : ℝ) (z : ℂ) (lam : ℝ) : ℂ :=
  I * ((lam : ℂ) + I * c) ^ 3 / 3 + I * ((lam : ℂ) + I * c) * z

/-- Definitional unfolding of `airyContourExponent`. -/
theorem airyContourExponent_def (c : ℝ) (z : ℂ) (lam : ℝ) :
    airyContourExponent c z lam =
      I * ((lam : ℂ) + I * c) ^ 3 / 3 + I * ((lam : ℂ) + I * c) * z := rfl

/-- Shifted-contour Airy integrand `exp (i (λ + ic) ^ 3 / 3 + i (λ + ic) z)`. -/
@[expose] def airyContourIntegrand (c : ℝ) (z : ℂ) (lam : ℝ) : ℂ :=
  Complex.exp (airyContourExponent c z lam)

/-- Definitional unfolding of `airyContourIntegrand`. -/
theorem airyContourIntegrand_def (c : ℝ) (z : ℂ) (lam : ℝ) :
    airyContourIntegrand c z lam = Complex.exp (airyContourExponent c z lam) := rfl

/-- Expression of `airyContour c z` in terms of `airyContourIntegrand`. -/
theorem airyContour_eq_integral_integrand (c : ℝ) (z : ℂ) :
    airyContour c z = (2 * Real.pi : ℂ)⁻¹ * ∫ lam : ℝ, airyContourIntegrand c z lam := by
  rw [airyContour_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
  dsimp only [airyContourIntegrand, airyContourExponent]
  congr 1; ring

private lemma airyContourExponent_eq (c : ℝ) (z : ℂ) (lam : ℝ) :
    airyContourExponent c z lam =
      ((c ^ 3 / 3 - c * z.re - c * lam ^ 2 - z.im * lam : ℝ) : ℂ) +
        ((lam ^ 3 / 3 - c ^ 2 * lam + z.re * lam - c * z.im : ℝ) : ℂ) * I := by
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq, neg_one_mul]
  have hI4 : (I : ℂ) ^ 4 = 1 := by rw [show 4 = 2 + 2 by rfl, pow_add, I_sq]; ring
  dsimp [airyContourExponent]
  conv_lhs => rw [← Complex.re_add_im z]
  push_cast
  linear_combination
    ((c : ℂ) * (lam : ℂ) ^ 2 + (c : ℂ) * (z.re : ℂ) + (lam : ℂ) * (z.im : ℂ)) * I_sq +
      ((c : ℂ) ^ 2 * (lam : ℂ) + (c : ℂ) * (z.im : ℂ)) * hI3 + ((c : ℂ) ^ 3 / 3) * hI4

/-- Real part of `airyContourExponent c z lam`. -/
@[simp]
theorem airyContourExponent_re (c : ℝ) (z : ℂ) (lam : ℝ) :
    (airyContourExponent c z lam).re = c ^ 3 / 3 - c * z.re - c * lam ^ 2 - z.im * lam := by
  rw [airyContourExponent_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero]

/-- Pointwise Gaussian-in-`lam` strip bound for `airyContourIntegrand c z lam`. -/
theorem norm_airyContourIntegrand_strip_le {c : ℝ} (hc : 0 < c) (z : ℂ) (lam : ℝ) :
    ‖airyContourIntegrand c z lam‖ ≤
      Real.exp (c ^ 3 / 3 + z.im ^ 2 / (2 * c) - c * z.re) * Real.exp (-(c / 2) * lam ^ 2) := by
  rw [airyContourIntegrand, Complex.norm_exp, airyContourExponent_re, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hquad : z.im ^ 2 / (2 * c) - (c / 2) * lam ^ 2 - (-c * lam ^ 2 - z.im * lam) =
      (c * lam + z.im) ^ 2 / (2 * c) := by field_simp; ring
  linarith [div_nonneg (sq_nonneg (c * lam + z.im)) (show 0 ≤ 2 * c by positivity)]

private lemma norm_airyContourIntegrand_le {c : ℝ} (hc : 0 < c) (z : ℂ) (lam : ℝ) :
    ‖airyContourIntegrand c z lam‖ ≤
      Real.exp (c ^ 3 / 3 + c * ‖z‖ + ‖z‖ ^ 2 / (2 * c)) * Real.exp (-(c / 2) * lam ^ 2) := by
  refine (norm_airyContourIntegrand_strip_le hc z lam).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
  have hre : -z.re ≤ ‖z‖ := neg_le.mp (neg_le_of_abs_le (Complex.abs_re_le_norm z))
  have him : z.im ^ 2 ≤ ‖z‖ ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg z)] using Complex.abs_im_le_norm z)
  nlinarith [div_le_div_of_nonneg_right him (show 0 ≤ 2 * c by positivity)]

private lemma integrable_const_add_pow_mul_exp {b : ℝ} (hb : 0 < b) (A B : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (A + B * x ^ (2 * k)) * Real.exp (-b * x ^ 2)) := by
  have hpow : Integrable (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-b * x ^ 2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb (s := (2 * k : ℕ))
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])
  exact (((integrable_exp_neg_mul_sq hb).const_mul A).add (hpow.const_mul B)).congr
    (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)

private lemma norm_lam_add_I_mul_pow_le (c lam : ℝ) (k : ℕ) :
    ‖((lam : ℂ) + I * c) ^ k‖ ≤
      (2 : ℝ) ^ k * (1 + |c| ^ k) + (2 : ℝ) ^ k * lam ^ (2 * k) := by
  have h1 : ‖(lam : ℂ) + I * c‖ ≤ |lam| + |c| :=
    (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
  have hpow : (|lam| + |c|) ^ k ≤ (2 : ℝ) ^ k * (|lam| ^ k + |c| ^ k) := by
    calc (|lam| + |c|) ^ k ≤ (2 * max |lam| |c|) ^ k :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [le_max_left |lam| |c|, le_max_right |lam| |c|]) k
      _ = 2 ^ k * (max |lam| |c|) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (|lam| ^ k + |c| ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases max_choice |lam| |c| with hm | hm <;> rw [hm]
          · linarith [pow_nonneg (abs_nonneg c) k]
          · linarith [pow_nonneg (abs_nonneg lam) k]
  have hlam : |lam| ^ k ≤ 1 + lam ^ (2 * k) := by
    by_cases hle : |lam| ≤ 1
    · linarith [pow_le_one₀ (n := k) (abs_nonneg lam) hle,
        show 0 ≤ lam ^ (2 * k) by rw [pow_mul]; positivity]
    · have hle2 := pow_le_pow_right₀ (le_of_not_ge hle) (show k ≤ 2 * k by omega)
      rw [pow_mul, sq_abs, ← pow_mul] at hle2; linarith
  calc ‖((lam : ℂ) + I * c) ^ k‖ = ‖(lam : ℂ) + I * c‖ ^ k := norm_pow _ _
    _ ≤ (|lam| + |c|) ^ k := pow_le_pow_left₀ (norm_nonneg _) h1 k
    _ ≤ 2 ^ k * (|lam| ^ k + |c| ^ k) := hpow
    _ ≤ 2 ^ k * ((1 + lam ^ (2 * k)) + |c| ^ k) := by gcongr
    _ = 2 ^ k * (1 + |c| ^ k) + 2 ^ k * lam ^ (2 * k) := by ring

/-- Weighted contour integrability for `c > 0`, `z : ℂ`, and `k : ℕ`. -/
theorem integrable_pow_mul_airyContourIntegrand {c : ℝ} (hc : 0 < c) (z : ℂ) (k : ℕ) :
    Integrable (fun lam : ℝ ↦ ((lam : ℂ) + I * c) ^ k * airyContourIntegrand c z lam) := by
  have hmeas : AEStronglyMeasurable
      (fun lam : ℝ ↦ ((lam : ℂ) + I * c) ^ k * airyContourIntegrand c z lam) volume := by
    unfold airyContourIntegrand airyContourExponent; fun_prop
  set M := Real.exp (c ^ 3 / 3 + c * ‖z‖ + ‖z‖ ^ 2 / (2 * c))
  have hM : 0 ≤ M := Real.exp_nonneg _
  refine Integrable.mono'
    (integrable_const_add_pow_mul_exp (half_pos hc) (M * (2 ^ k * (1 + |c| ^ k))) (M * 2 ^ k) k)
    hmeas (Eventually.of_forall fun lam ↦ ?_)
  have hlam2 : 0 ≤ lam ^ (2 * k) := by rw [pow_mul]; positivity
  rw [norm_mul]
  calc ‖((lam : ℂ) + I * c) ^ k‖ * ‖airyContourIntegrand c z lam‖
      ≤ (2 ^ k * (1 + |c| ^ k) + 2 ^ k * lam ^ (2 * k)) * (M * Real.exp (-(c / 2) * lam ^ 2)) :=
        mul_le_mul (norm_lam_add_I_mul_pow_le c lam k)
          (norm_airyContourIntegrand_le hc z lam) (norm_nonneg _) (by positivity)
    _ = (M * (2 ^ k * (1 + |c| ^ k)) + M * 2 ^ k * lam ^ (2 * k)) *
          Real.exp (-(c / 2) * lam ^ 2) := by ring

/-- Integrability of the shifted-contour Airy integrand for `c > 0` and `z : ℂ`. -/
theorem integrable_airyContourIntegrand {c : ℝ} (hc : 0 < c) (z : ℂ) :
    Integrable (airyContourIntegrand c z) := by
  simpa only [pow_zero, one_mul] using integrable_pow_mul_airyContourIntegrand hc z 0

/-- Contour-shift invariance: `airyContour c₁ z = airyContour c₂ z` for all `c₁, c₂ > 0`. -/
theorem airyContour_eq_of_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (z : ℂ) :
    airyContour c₁ z = airyContour c₂ z := by
  rw [airyContour_eq_airyAi hc₁, airyContour_eq_airyAi hc₂]

private lemma hasDerivAt_airyContour_pow {c : ℝ} (hc : 0 < c) (z : ℂ) (k : ℕ) :
    HasDerivAt
      (fun w : ℂ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ lam : ℝ, (I * ((lam : ℂ) + I * c)) ^ k * airyContourIntegrand c w lam)
      ((2 * Real.pi : ℂ)⁻¹ *
        ∫ lam : ℝ, (I * ((lam : ℂ) + I * c)) ^ (k + 1) * airyContourIntegrand c z lam) z := by
  have hs : Metric.ball z 1 ∈ 𝓝 z := Metric.ball_mem_nhds z zero_lt_one
  have hF_meas : ∀ᶠ z' in 𝓝 z, AEStronglyMeasurable
      (fun lam : ℝ ↦ (I * ((lam : ℂ) + I * c)) ^ k * airyContourIntegrand c z' lam) volume :=
    Eventually.of_forall fun _ ↦ by unfold airyContourIntegrand airyContourExponent; fun_prop
  have hF'_meas : AEStronglyMeasurable
      (fun lam : ℝ ↦ (I * ((lam : ℂ) + I * c)) ^ (k + 1) * airyContourIntegrand c z lam)
      volume := by unfold airyContourIntegrand airyContourExponent; fun_prop
  have hint_k : Integrable
      (fun lam : ℝ ↦ (I * ((lam : ℂ) + I * c)) ^ k * airyContourIntegrand c z lam) :=
    ((integrable_pow_mul_airyContourIntegrand hc z k).const_mul (I ^ k)).congr
      (Eventually.of_forall fun lam ↦ by dsimp; rw [mul_pow, mul_assoc])
  set M := Real.exp (c ^ 3 / 3 + c * (‖z‖ + 1) + (‖z‖ + 1) ^ 2 / (2 * c))
  have hM : 0 ≤ M := Real.exp_nonneg _
  have h_bound : ∀ᵐ lam : ℝ ∂volume, ∀ z' ∈ Metric.ball z 1,
      ‖(I * ((lam : ℂ) + I * c)) ^ (k + 1) * airyContourIntegrand c z' lam‖ ≤
        (M * (2 ^ (k + 1) * (1 + |c| ^ (k + 1))) + M * 2 ^ (k + 1) * lam ^ (2 * (k + 1))) *
          Real.exp (-(c / 2) * lam ^ 2) := by
    refine Eventually.of_forall fun lam z' hz' ↦ ?_
    have hnorm : ‖z'‖ ≤ ‖z‖ + 1 := by
      have hd : ‖z' - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz'
      linarith [norm_sub_norm_le z' z]
    have hball : ‖airyContourIntegrand c z' lam‖ ≤ M * Real.exp (-(c / 2) * lam ^ 2) := by
      refine (norm_airyContourIntegrand_le hc z' lam).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
      have hsq : ‖z'‖ ^ 2 ≤ (‖z‖ + 1) ^ 2 := by nlinarith [norm_nonneg z', norm_nonneg z]
      have hdiv : ‖z'‖ ^ 2 / (2 * c) ≤ (‖z‖ + 1) ^ 2 / (2 * c) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      nlinarith
    have hpow : ‖(I * ((lam : ℂ) + I * c)) ^ (k + 1)‖ ≤
        2 ^ (k + 1) * (1 + |c| ^ (k + 1)) + 2 ^ (k + 1) * lam ^ (2 * (k + 1)) := by
      rw [mul_pow, norm_mul, norm_pow, norm_I, one_pow, one_mul]
      exact norm_lam_add_I_mul_pow_le c lam (k + 1)
    have hlam2 : 0 ≤ lam ^ (2 * (k + 1)) := by rw [pow_mul]; positivity
    rw [norm_mul]
    exact (mul_le_mul hpow hball (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h_diff : ∀ᵐ lam : ℝ ∂volume, ∀ z' ∈ Metric.ball z 1,
      HasDerivAt
        (fun w : ℂ ↦ (I * ((lam : ℂ) + I * c)) ^ k * airyContourIntegrand c w lam)
        ((I * ((lam : ℂ) + I * c)) ^ (k + 1) * airyContourIntegrand c z' lam) z' :=
    Eventually.of_forall fun lam z' _ ↦ by
      have hlin : HasDerivAt
          (fun w : ℂ ↦ I * ((lam : ℂ) + I * c) ^ 3 / 3 + I * ((lam : ℂ) + I * c) * w)
          (I * ((lam : ℂ) + I * c) * 1) z' := by
        simpa using ((hasDerivAt_id z').const_mul (I * ((lam : ℂ) + I * c))).const_add
          (I * ((lam : ℂ) + I * c) ^ 3 / 3)
      exact (hlin.cexp.const_mul ((I * ((lam : ℂ) + I * c)) ^ k)).congr_deriv
        (by dsimp [airyContourIntegrand, airyContourExponent]; rw [pow_succ]; ring)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hint_k hF'_meas h_bound
    (integrable_const_add_pow_mul_exp (half_pos hc) _ _ (k + 1)) h_diff).2)
    |>.const_mul (2 * Real.pi : ℂ)⁻¹

private lemma hasDerivAt_airyContour {c : ℝ} (hc : 0 < c) (z : ℂ) :
    HasDerivAt (airyContour c)
      ((2 * Real.pi : ℂ)⁻¹ *
        ∫ lam : ℝ, I * ((lam : ℂ) + I * c) * airyContourIntegrand c z lam) z := by
  have heq : airyContour c = fun w : ℂ ↦ (2 * Real.pi : ℂ)⁻¹ *
      ∫ lam : ℝ, airyContourIntegrand c w lam :=
    funext fun w ↦ airyContour_eq_integral_integrand c w
  rw [heq]
  simpa only [pow_zero, one_mul, zero_add, pow_one] using hasDerivAt_airyContour_pow hc z 0

/-- Contour integral representation of `deriv TauCeti.airyAi` at any shift height `c > 0`. -/
theorem deriv_airyAi_eq_contour {c : ℝ} (hc : 0 < c) (z : ℂ) :
    deriv TauCeti.airyAi z =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ lam : ℝ, I * ((lam : ℂ) + I * c) * airyContourIntegrand c z lam := by
  have heq : TauCeti.airyAi = airyContour c := funext fun w ↦ (airyContour_eq_airyAi hc w).symm
  rw [heq]
  exact (hasDerivAt_airyContour hc z).deriv

/-! ### Arbitrary-rate strip exponential decay of `Ai`, `Ai'`, and `K_{Ai}` -/

/-- Arbitrary-rate exponential decay of `TauCeti.airyAi` on horizontal strips `|z.im| ≤ R`. -/
theorem exists_norm_airyAi_le_exp {c R : ℝ} (hc : 0 < c) (_hR : 0 ≤ R) :
    ∃ C > 0, ∀ z : ℂ, |z.im| ≤ R → ‖TauCeti.airyAi z‖ ≤ C * Real.exp (-c * z.re) := by
  set I0 : ℝ := ∫ lam : ℝ, Real.exp (-(c / 2) * lam ^ 2)
  have hI0_pos : 0 < I0 := by
    have heq : I0 = Real.sqrt (Real.pi / (c / 2)) := by
      simpa [I0] using integral_gaussian (c / 2)
    rw [heq]; positivity
  refine ⟨(2 * Real.pi)⁻¹ * Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c)) * I0, by positivity,
    fun z hz ↦ ?_⟩
  rw [← airyContour_eq_airyAi hc z, airyContour_eq_integral_integrand, norm_mul, norm_inv,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
  have hint : Integrable (fun lam : ℝ ↦
      Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) * Real.exp (-(c / 2) * lam ^ 2)) :=
    (integrable_exp_neg_mul_sq (half_pos hc)).const_mul _
  have hbound : ‖∫ lam : ℝ, airyContourIntegrand c z lam‖ ≤
      Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) * I0 := by
    calc ‖∫ lam : ℝ, airyContourIntegrand c z lam‖
        ≤ ∫ lam : ℝ, ‖airyContourIntegrand c z lam‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ lam : ℝ, Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) *
            Real.exp (-(c / 2) * lam ^ 2) := by
          refine integral_mono (integrable_airyContourIntegrand hc z).norm hint fun lam ↦ ?_
          refine (norm_airyContourIntegrand_strip_le hc z lam).trans
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
          have hsq : z.im ^ 2 ≤ R ^ 2 := by
            rw [← sq_abs z.im]
            exact pow_le_pow_left₀ (abs_nonneg _) hz 2
          linarith [div_le_div_of_nonneg_right hsq (show 0 ≤ 2 * c by positivity)]
      _ = Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) * I0 := integral_const_mul _ _
  have hexp_split : Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) =
      Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c)) * Real.exp (-c * z.re) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (2 * Real.pi)⁻¹ * ‖∫ lam : ℝ, airyContourIntegrand c z lam‖
      ≤ (2 * Real.pi)⁻¹ * (Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) * I0) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (2 * Real.pi)⁻¹ * Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c)) * I0 * Real.exp (-c * z.re) := by
        rw [hexp_split]; ring

/-- Arbitrary-rate exponential decay of `deriv TauCeti.airyAi` on horizontal strips `|z.im| ≤ R`. -/
theorem exists_norm_deriv_airyAi_le_exp {c R : ℝ} (hc : 0 < c) (_hR : 0 ≤ R) :
    ∃ C > 0, ∀ z : ℂ, |z.im| ≤ R → ‖deriv TauCeti.airyAi z‖ ≤ C * Real.exp (-c * z.re) := by
  set g : ℝ → ℝ := fun lam ↦ (2 * (1 + |c|) + 2 * lam ^ 2) * Real.exp (-(c / 2) * lam ^ 2)
  have hg_int : Integrable g := by
    simpa [g] using integrable_const_add_pow_mul_exp (half_pos hc) (2 * (1 + |c|)) 2 1
  set I1 : ℝ := ∫ lam : ℝ, g lam
  have hI1_pos : 0 < I1 := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) (by unfold g; fun_prop) hg_int
      (fun lam ↦ by unfold g; positivity) ?_
    simp only [g]
    positivity
  refine ⟨(2 * Real.pi)⁻¹ * Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c)) * I1, by positivity,
    fun z hz ↦ ?_⟩
  rw [deriv_airyAi_eq_contour hc z, norm_mul, norm_inv,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
  have hint_z : Integrable (fun lam : ℝ ↦
      I * ((lam : ℂ) + I * c) * airyContourIntegrand c z lam) := by
    have h := (integrable_pow_mul_airyContourIntegrand hc z 1).const_mul I
    exact h.congr (Eventually.of_forall fun lam ↦ by dsimp; rw [pow_one, mul_assoc])
  have hbound : ‖∫ lam : ℝ, I * ((lam : ℂ) + I * c) * airyContourIntegrand c z lam‖ ≤
      Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) * I1 := by
    calc ‖∫ lam : ℝ, I * ((lam : ℂ) + I * c) * airyContourIntegrand c z lam‖
        ≤ ∫ lam : ℝ, ‖I * ((lam : ℂ) + I * c) * airyContourIntegrand c z lam‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ lam : ℝ, Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) * g lam := by
          refine integral_mono hint_z.norm (hg_int.const_mul _) fun lam ↦ ?_
          rw [norm_mul, norm_mul, norm_I, one_mul]
          have h1 := norm_lam_add_I_mul_pow_le c lam 1
          simp only [pow_one, mul_one] at h1
          have h2 : ‖airyContourIntegrand c z lam‖ ≤
              Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) *
                Real.exp (-(c / 2) * lam ^ 2) := by
            refine (norm_airyContourIntegrand_strip_le hc z lam).trans
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
            have hsq : z.im ^ 2 ≤ R ^ 2 := by
              rw [← sq_abs z.im]
              exact pow_le_pow_left₀ (abs_nonneg _) hz 2
            linarith [div_le_div_of_nonneg_right hsq (show 0 ≤ 2 * c by positivity)]
          calc ‖(lam : ℂ) + I * c‖ * ‖airyContourIntegrand c z lam‖
              ≤ (2 * (1 + |c|) + 2 * lam ^ 2) *
                  (Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) *
                    Real.exp (-(c / 2) * lam ^ 2)) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) * g lam := by dsimp [g]; ring
      _ = Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) * I1 := integral_const_mul _ _
  have hexp_split : Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) =
      Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c)) * Real.exp (-c * z.re) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (2 * Real.pi)⁻¹ * ‖∫ lam : ℝ, I * ((lam : ℂ) + I * c) * airyContourIntegrand c z lam‖
      ≤ (2 * Real.pi)⁻¹ * (Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c) - c * z.re) * I1) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (2 * Real.pi)⁻¹ * Real.exp (c ^ 3 / 3 + R ^ 2 / (2 * c)) * I1 * Real.exp (-c * z.re) := by
        rw [hexp_split]; ring

/-- Arbitrary-rate exponential decay of `Real.airyAi` on `ℝ`. -/
theorem exists_abs_real_airyAi_le_exp {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x : ℝ, |Real.airyAi x| ≤ C * Real.exp (-c * x) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_airyAi_le_exp hc (R := 0) le_rfl
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hx := hbound (x : ℂ) (by simp)
  rwa [TauCeti.airyAi_ofReal, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re] at hx

/-- Arbitrary-rate exponential decay of `deriv Real.airyAi` on `ℝ`. -/
theorem exists_abs_deriv_real_airyAi_le_exp {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x : ℝ, |deriv Real.airyAi x| ≤ C * Real.exp (-c * x) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_deriv_airyAi_le_exp hc (R := 0) le_rfl
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hx := hbound (x : ℂ) (by simp)
  rwa [TauCeti.deriv_airyAi_ofReal, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re] at hx

/-- **Improper integral factorization of the Airy kernel**:
`K_{Ai}(x, y) = ∫ t in (0, ∞), Ai(x + t) * Ai(y + t)` for all `x, y : ℝ`. -/
theorem re_airyKernel_eq_integral_Ioi (x y : ℝ) :
    (airyKernel (x : ℂ) (y : ℂ)).re =
      ∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + t) * Real.airyAi (y + t) := by
  obtain ⟨C₀, hC₀, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  obtain ⟨C₁, hC₁, hdAi⟩ := exists_abs_deriv_real_airyAi_le_exp zero_lt_one
  have hint : IntegrableOn (fun t : ℝ ↦ Real.airyAi (x + t) * Real.airyAi (y + t))
      (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (C₀ ^ 2 * Real.exp (-(x + y))) * Real.exp (-2 * t))
        (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.airyAi (x + t)| * |Real.airyAi (y + t)|
        ≤ (C₀ * Real.exp (-1 * (x + t))) * (C₀ * Real.exp (-1 * (y + t))) :=
          mul_le_mul (hAi _) (hAi _) (abs_nonneg _) (by positivity)
      _ = (C₀ ^ 2 * Real.exp (-(x + y))) * Real.exp (-2 * t) := by
          rw [show (C₀ * Real.exp (-1 * (x + t))) * (C₀ * Real.exp (-1 * (y + t))) =
              C₀ ^ 2 * (Real.exp (-1 * (x + t)) * Real.exp (-1 * (y + t))) by ring,
            ← Real.exp_add, mul_assoc (C₀ ^ 2), ← Real.exp_add]
          congr 2; ring
  have hlim_int : Tendsto (fun L : ℝ ↦ ∫ t in (0 : ℝ)..L,
      Real.airyAi (x + t) * Real.airyAi (y + t)) atTop
      (nhds (∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + t) * Real.airyAi (y + t))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hshift_zero : Tendsto (fun L : ℝ ↦ (airyKernel ((x + L : ℝ) : ℂ) ((y + L : ℝ) : ℂ)).re)
      atTop (nhds 0) := by
    have hAi_lim (a : ℝ) : Tendsto (fun L : ℝ ↦ Real.airyAi (a + L)) atTop (nhds 0) :=
      tendsto_real_airyAi_atTop.comp (tendsto_atTop_add_const_left atTop a tendsto_id)
    have hdAi_lim (a : ℝ) : Tendsto (fun L : ℝ ↦ deriv Real.airyAi (a + L)) atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun L : ℝ ↦ C₁ * Real.exp (-1 * (a + L)))
        (fun L ↦ by simpa [Real.norm_eq_abs] using hdAi (a + L)) ?_
      have hexp : Tendsto (fun L : ℝ ↦ Real.exp (-1 * (a + L))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)
            (tendsto_atTop_add_const_left atTop a tendsto_id))
      simpa using hexp.const_mul C₁
    by_cases hxy : x = y
    · subst hxy
      have hcongr : (fun L : ℝ ↦ (airyKernel ((x + L : ℝ) : ℂ) ((x + L : ℝ) : ℂ)).re) =
          fun L : ℝ ↦ deriv Real.airyAi (x + L) ^ 2 - (x + L) * Real.airyAi (x + L) ^ 2 :=
        funext fun L ↦ by rw [airyKernel_ofReal_diag, Complex.ofReal_re]
      rw [hcongr]
      have hterm1 : Tendsto (fun L : ℝ ↦ deriv Real.airyAi (x + L) ^ 2) atTop (nhds 0) := by
        simpa using (hdAi_lim x).pow 2
      have hterm2 : Tendsto (fun L : ℝ ↦ (x + L) * Real.airyAi (x + L) ^ 2) atTop (nhds 0) := by
        have hdom : Tendsto (fun L : ℝ ↦ C₀ ^ 2 * Real.exp (-2 * x) * ((x + L) * Real.exp (-2 * L)))
            atTop (nhds 0) := by
          have h1 : Tendsto (fun L : ℝ ↦ (x + L) * Real.exp (-2 * L)) atTop (nhds 0) := by
            have hlin := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
            have h2L : Tendsto (fun L : ℝ ↦ 2 * L) atTop atTop :=
              Tendsto.const_mul_atTop (by norm_num) tendsto_id
            have hL := (hlin.comp h2L).const_mul (1 / 2 : ℝ)
            have hC := (Real.tendsto_exp_atBot.comp
              (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id)).const_mul x
            simpa using (hC.add hL).congr fun L ↦ by dsimp [Function.comp]; ring_nf
          simpa using h1.const_mul (C₀ ^ 2 * Real.exp (-2 * x))
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [eventually_ge_atTop (-x)] with L hL
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + L),
          abs_of_nonneg (sq_nonneg _)]
        have hsq : Real.airyAi (x + L) ^ 2 ≤ C₀ ^ 2 * Real.exp (-2 * x) * Real.exp (-2 * L) := by
          have h := hAi (x + L)
          have h2 : |Real.airyAi (x + L)| ^ 2 ≤ (C₀ * Real.exp (-1 * (x + L))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h 2
          rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at h2
          exact h2.trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
        calc (x + L) * Real.airyAi (x + L) ^ 2
            ≤ (x + L) * (C₀ ^ 2 * Real.exp (-2 * x) * Real.exp (-2 * L)) :=
              mul_le_mul_of_nonneg_left hsq (by linarith)
          _ = C₀ ^ 2 * Real.exp (-2 * x) * ((x + L) * Real.exp (-2 * L)) := by ring
      simpa using hterm1.sub hterm2
    · have hcongr : (fun L : ℝ ↦ (airyKernel ((x + L : ℝ) : ℂ) ((y + L : ℝ) : ℂ)).re) =
          fun L : ℝ ↦ (Real.airyAi (x + L) * deriv Real.airyAi (y + L) -
            deriv Real.airyAi (x + L) * Real.airyAi (y + L)) / (x - y) := funext fun L ↦ by
        rw [airyKernel_ofReal_of_ne (fun h ↦ hxy (add_right_cancel h)), Complex.ofReal_re,
          add_sub_add_right_eq_sub]
      rw [hcongr]
      have hnum : Tendsto (fun L : ℝ ↦ Real.airyAi (x + L) * deriv Real.airyAi (y + L) -
          deriv Real.airyAi (x + L) * Real.airyAi (y + L)) atTop (nhds 0) := by
        simpa using ((hAi_lim x).mul (hdAi_lim y)).sub ((hdAi_lim x).mul (hAi_lim y))
      simpa using hnum.div_const (x - y)
  have hlim_sub : Tendsto (fun L : ℝ ↦
      (airyKernel (x : ℂ) (y : ℂ)).re - (airyKernel ((x + L : ℝ) : ℂ) ((y + L : ℝ) : ℂ)).re)
      atTop (nhds ((airyKernel (x : ℂ) (y : ℂ)).re)) := by
    simpa using tendsto_const_nhds.sub hshift_zero
  exact tendsto_nhds_unique hlim_sub
    (hlim_int.congr fun L ↦ (re_airyKernel_ofReal_sub_shift_eq_intervalIntegral x y L).symm)

/-- Arbitrary-rate exponential decay of the real Airy kernel `K_{Ai}(x, y)` on `ℝ × ℝ`. -/
theorem exists_abs_re_airyKernel_le_exp {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x y : ℝ, |(airyKernel (x : ℂ) (y : ℂ)).re| ≤ C * Real.exp (-c * (x + y)) := by
  obtain ⟨C₀, hC₀, hAi⟩ := exists_abs_real_airyAi_le_exp hc
  refine ⟨C₀ ^ 2 / (2 * c), by positivity, fun x y ↦ ?_⟩
  rw [re_airyKernel_eq_integral_Ioi x y]
  have hint_dom : IntegrableOn (fun t : ℝ ↦ (C₀ ^ 2 * Real.exp (-c * (x + y))) *
      Real.exp (-(2 * c) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(2 * c) < 0) 0).const_mul _
  have hint_f : IntegrableOn (fun t : ℝ ↦ Real.airyAi (x + t) * Real.airyAi (y + t))
      (Set.Ioi 0) := by
    refine hint_dom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.airyAi (x + t)| * |Real.airyAi (y + t)|
        ≤ (C₀ * Real.exp (-c * (x + t))) * (C₀ * Real.exp (-c * (y + t))) :=
          mul_le_mul (hAi _) (hAi _) (abs_nonneg _) (by positivity)
      _ = (C₀ ^ 2 * Real.exp (-c * (x + y))) * Real.exp (-(2 * c) * t) := by
          rw [show (C₀ * Real.exp (-c * (x + t))) * (C₀ * Real.exp (-c * (y + t))) =
              C₀ ^ 2 * (Real.exp (-c * (x + t)) * Real.exp (-c * (y + t))) by ring,
            ← Real.exp_add, mul_assoc (C₀ ^ 2), ← Real.exp_add]
          congr 2; ring
  have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * c) * t) = (2 * c)⁻¹ := by
    simpa [mul_zero, Real.exp_zero] using
      integral_exp_mul_Ioi (a := -(2 * c)) (by linarith) 0
  calc |∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + t) * Real.airyAi (y + t)|
      ≤ ∫ t in Set.Ioi (0 : ℝ), |Real.airyAi (x + t) * Real.airyAi (y + t)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun t : ℝ ↦ Real.airyAi (x + t) * Real.airyAi (y + t))
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), (C₀ ^ 2 * Real.exp (-c * (x + y))) *
          Real.exp (-(2 * c) * t) := by
        refine setIntegral_mono_on hint_f.abs hint_dom measurableSet_Ioi fun t _ ↦ ?_
        rw [abs_mul]
        calc |Real.airyAi (x + t)| * |Real.airyAi (y + t)|
            ≤ (C₀ * Real.exp (-c * (x + t))) * (C₀ * Real.exp (-c * (y + t))) :=
              mul_le_mul (hAi _) (hAi _) (abs_nonneg _) (by positivity)
          _ = (C₀ ^ 2 * Real.exp (-c * (x + y))) * Real.exp (-(2 * c) * t) := by
              rw [show (C₀ * Real.exp (-c * (x + t))) * (C₀ * Real.exp (-c * (y + t))) =
                  C₀ ^ 2 * (Real.exp (-c * (x + t)) * Real.exp (-c * (y + t))) by ring,
                ← Real.exp_add, mul_assoc (C₀ ^ 2), ← Real.exp_add]
              congr 2; ring
    _ = C₀ ^ 2 * Real.exp (-c * (x + y)) * (2 * c)⁻¹ := by rw [integral_const_mul, hval]
    _ = C₀ ^ 2 / (2 * c) * Real.exp (-c * (x + y)) := by ring


end ProbabilityTheory
