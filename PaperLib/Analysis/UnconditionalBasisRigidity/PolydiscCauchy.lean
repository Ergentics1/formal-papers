module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscTensor

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Polydisc Cauchy Integral Formula and Taylor Expansions

This module develops the complex-analytic infrastructure on `PolydiscHardy p d` (`0 < p ≤ 2`)
needed to turn the $d$-dimensional wavelet estimates of `PolydiscTensor` into a full unconditional
basis:

1. **Multidimensional Cauchy integral formula & holomorphicity**: proves the iterated Cauchy
   integral formula on `unitPolydisc d` and differentiates under the Cauchy integral via
   `hasFDerivAt_integral_of_dominated_of_fderiv_le`.
2. **Dilation, Taylor polynomials, interior Poisson bound, and continuous Taylor functionals**:
   shows that for every `f : PolydiscHardy p d` and `0 ≤ ρ < s < 1`, the dilated Taylor
   polynomials converge to `dilate f hρ` in `PolydiscHardy p d` quasi-norm, deduces the exact
   interior Poisson bound `‖f z‖ ^ p ≤ (∏ i, (1 + ‖z i‖) / (1 - ‖z i‖)) * ‖f‖ ^ p`, constructs
   continuous linear Taylor coefficient functionals `taylorCoeff p d hp2 α`, and establishes their
   radius independence, monomial biorthogonality, and uniqueness.
-/

open scoped Topology
open MeasureTheory Set Filter Finset

noncomputable section

public section

namespace PolydiscHardy

/-! ### Section 1: 1D and multidimensional Cauchy integral formula and holomorphicity -/

private lemma unitCircle_eq_exp (t : ℝ) :
    HardyMaximal.unitCircle t = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := rfl

private lemma fourier_one_coe_eq_unitCircle (t : ℝ) :
    fourier (T := 1) (1 : ℤ) (t : AddCircle (1 : ℝ)) = HardyMaximal.unitCircle t := by
  rw [fourier_coe_apply, unitCircle_eq_exp]
  congr 1; push_cast; ring

private lemma norm_fourier_one (θ : AddCircle (1 : ℝ)) :
    ‖fourier (T := 1) (1 : ℤ) θ‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private lemma fourier_one_ne_zero (θ : AddCircle (1 : ℝ)) :
    fourier (T := 1) (1 : ℤ) θ ≠ 0 := by
  rw [fourier_apply]; exact Circle.coe_ne_zero _

theorem norm_rpow_inv_rpow {p : ℝ} {d : ℕ} [Fact (0 < p)] (f : PolydiscHardy p d) :
    (‖f‖ ^ p) ^ (1 / p) = ‖f‖ := by
  have hp : 0 < p := Fact.out
  rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma circleMap_zero_two_pi_mul (s t : ℝ) :
    circleMap (0 : ℂ) s (2 * Real.pi * t) = (s : ℂ) * HardyMaximal.unitCircle t := by
  simp only [circleMap, zero_add, unitCircle_eq_exp]
  congr 2; push_cast; ring

/-- One-dimensional Cauchy integral formula parametrized on `[0, 1]` via `unitCircle`. -/
theorem cauchy_integral_1D {s R : ℝ} (hs0 : 0 < s) (hsR : s < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {w : ℂ} (hw : ‖w‖ < s) :
    ∫ t in (0 : ℝ)..1,
      (((s : ℂ) * HardyMaximal.unitCircle t) / ((s : ℂ) * HardyMaximal.unitCircle t - w)) *
        f ((s : ℂ) * HardyMaximal.unitCircle t) = f w := by
  have hdiff : DiffContOnCl ℂ f (Metric.ball 0 s) := by
    refine ⟨hf.mono (Metric.ball_subset_ball hsR.le), ?_⟩
    rw [closure_ball (0 : ℂ) hs0.ne']
    exact hf.continuousOn.mono (Metric.closedBall_subset_ball hsR)
  have hw_ball : w ∈ Metric.ball (0 : ℂ) s := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hcauchy := hdiff.circleIntegral_sub_inv_smul hw_ball
  rw [circleIntegral] at hcauchy
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun θ : ℝ ↦ deriv (circleMap (0 : ℂ) s) θ •
      ((circleMap (0 : ℂ) s θ - w)⁻¹ • f (circleMap (0 : ℂ) s θ)))
    (a := (0 : ℝ)) (b := (1 : ℝ)) hpi
  rw [mul_zero, mul_one, hcauchy] at hsub
  have hrew : (∫ t in (0 : ℝ)..1, deriv (circleMap (0 : ℂ) s) (2 * Real.pi * t) •
        ((circleMap (0 : ℂ) s (2 * Real.pi * t) - w)⁻¹ •
          f (circleMap (0 : ℂ) s (2 * Real.pi * t)))) =
      Complex.I * ∫ t in (0 : ℝ)..1,
        (((s : ℂ) * HardyMaximal.unitCircle t) / ((s : ℂ) * HardyMaximal.unitCircle t - w)) *
          f ((s : ℂ) * HardyMaximal.unitCircle t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [deriv_circleMap, circleMap_zero_two_pi_mul]
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hrew] at hsub
  have hcancel : (2 * Real.pi : ℝ)⁻¹ • ((2 * Real.pi * Complex.I : ℂ) • f w) =
      Complex.I * f w := by
    rw [Complex.real_smul, smul_eq_mul]
    push_cast
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpiC]
  rw [hcancel] at hsub
  exact mul_left_cancel₀ Complex.I_ne_zero hsub

/-- The $d$-dimensional Cauchy kernel
$\prod_{i=1}^d \frac{s e^{2\pi i \theta_i}}{s e^{2\pi i \theta_i} - z_i}$. -/
def cauchyKernel {d : ℕ} (s : ℝ) (z : Fin d → ℂ) (θ : Fin d → AddCircle (1 : ℝ)) : ℂ :=
  ∏ i : Fin d, ((s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i)) /
    ((s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i) - z i)

theorem cauchyKernel_def {d : ℕ} (s : ℝ) (z : Fin d → ℂ) (θ : Fin d → AddCircle (1 : ℝ)) :
    cauchyKernel s z θ =
      ∏ i : Fin d, ((s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i)) /
        ((s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i) - z i) := by rfl

private lemma norm_s_mul_fourier_sub_ge {s : ℝ} (hs : 0 ≤ s) (θ : AddCircle (1 : ℝ)) (w : ℂ) :
    s - ‖w‖ ≤ ‖(s : ℂ) * fourier (T := 1) (1 : ℤ) θ - w‖ := by
  have h1 : ‖(s : ℂ) * fourier (T := 1) (1 : ℤ) θ‖ = s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
      norm_fourier_one, mul_one]
  calc s - ‖w‖ = ‖(s : ℂ) * fourier (T := 1) (1 : ℤ) θ‖ - ‖w‖ := by rw [h1]
    _ ≤ ‖(s : ℂ) * fourier (T := 1) (1 : ℤ) θ - w‖ := norm_sub_norm_le _ _

private lemma s_mul_fourier_sub_ne_zero {s : ℝ} {w : ℂ} (hw : ‖w‖ < s)
    (θ : AddCircle (1 : ℝ)) :
    (s : ℂ) * fourier (T := 1) (1 : ℤ) θ - w ≠ 0 := by
  have hs0 : 0 ≤ s := (_root_.norm_nonneg w).trans hw.le
  have hpos : 0 < ‖(s : ℂ) * fourier (T := 1) (1 : ℤ) θ - w‖ :=
    (sub_pos.mpr hw).trans_le (norm_s_mul_fourier_sub_ge hs0 θ w)
  exact norm_pos_iff.mp hpos

theorem continuous_cauchyKernel_torus {d : ℕ} {s : ℝ} {z : Fin d → ℂ}
    (hz : ∀ i, ‖z i‖ < s) :
    Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦ cauchyKernel s z θ := by
  simp_rw [cauchyKernel_def]
  refine continuous_finsetProd _ fun i _ ↦ ?_
  have hnum : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
      (s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i) :=
    continuous_const.mul ((fourier (T := 1) (1 : ℤ)).continuous.comp (continuous_apply i))
  exact hnum.div (hnum.sub continuous_const) fun θ ↦ s_mul_fourier_sub_ne_zero (hz i) (θ i)

private lemma polydiscRadialPoint_cons {d : ℕ} (r : Fin (d + 1) → ℝ)
    (a : AddCircle (1 : ℝ)) (θ' : Fin d → AddCircle (1 : ℝ)) :
    polydiscRadialPoint r (Fin.cons a θ') =
      Fin.cons ((r 0 : ℂ) * fourier (T := 1) (1 : ℤ) a)
        (polydiscRadialPoint (fun j : Fin d ↦ r j.succ) θ') := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [polydiscRadialPoint_apply]

/-- **Multidimensional Cauchy integral formula** on `unitPolydisc d`. -/
theorem cauchy_integral_polydisc {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc d))
    {z : Fin d → ℂ} (hz : ∀ i, ‖z i‖ < s) :
    ∫ θ, cauchyKernel s z θ * f (polydiscRadialPoint (fun _ ↦ s) θ)
      ∂(polydiscTorusMeasure d) = f z := by
  induction d with
  | zero =>
    rw [integral_polydiscTorusMeasure_zero, cauchyKernel_def, Fintype.prod_empty, one_mul,
      Subsingleton.elim (polydiscRadialPoint (fun _ ↦ s) 0) z]
  | succ d ih =>
    have hcont_f : Continuous fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦
        f (polydiscRadialPoint (fun _ ↦ s) θ) :=
      hf.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
        (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨hs0.le, hs1⟩)
    have hint : Integrable
        (fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦
          cauchyKernel s z θ * f (polydiscRadialPoint (fun _ ↦ s) θ))
        (polydiscTorusMeasure (d + 1)) :=
      integrable_of_continuous_polydiscTorus
        ((continuous_cauchyKernel_torus hz).mul hcont_f)
    rw [integral_polydiscTorusMeasure_succ hint]
    let z' : Fin d → ℂ := fun j ↦ z j.succ
    have hz' : ∀ j : Fin d, ‖z' j‖ < s := fun j ↦ hz j.succ
    have hinner : ∀ t : ℝ,
        (∫ θ', cauchyKernel s z (Fin.cons (t : AddCircle (1 : ℝ)) θ') *
            f (polydiscRadialPoint (fun _ ↦ s) (Fin.cons (t : AddCircle (1 : ℝ)) θ'))
            ∂(polydiscTorusMeasure d)) =
          (((s : ℂ) * HardyMaximal.unitCircle t) /
            ((s : ℂ) * HardyMaximal.unitCircle t - z 0)) *
            f (Fin.cons ((s : ℂ) * HardyMaximal.unitCircle t) z') := fun t ↦ by
      have hfactor : ∀ θ' : Fin d → AddCircle (1 : ℝ),
          cauchyKernel s z (Fin.cons (t : AddCircle (1 : ℝ)) θ') *
              f (polydiscRadialPoint (fun _ ↦ s) (Fin.cons (t : AddCircle (1 : ℝ)) θ')) =
            (((s : ℂ) * HardyMaximal.unitCircle t) /
              ((s : ℂ) * HardyMaximal.unitCircle t - z 0)) *
              (cauchyKernel s z' θ' *
                f (Fin.cons ((s : ℂ) * HardyMaximal.unitCircle t)
                  (polydiscRadialPoint (fun _ ↦ s) θ'))) := fun θ' ↦ by
        rw [cauchyKernel_def, Fin.prod_univ_succ, Fin.cons_zero,
          fourier_one_coe_eq_unitCircle, polydiscRadialPoint_cons, fourier_one_coe_eq_unitCircle]
        simp only [Fin.cons_succ, cauchyKernel_def, z', mul_assoc]
      simp_rw [hfactor]
      rw [integral_const_mul]
      congr 1
      have hf_slice : DifferentiableOn ℂ
          (fun w' : Fin d → ℂ ↦ f (Fin.cons ((s : ℂ) * HardyMaximal.unitCircle t) w'))
          (unitPolydisc d) := by
        refine hf.comp (differentiable_pi.mpr fun i ↦ Fin.cases
          (by simp only [Fin.cons_zero]; exact differentiable_const _)
          (fun j ↦ by simp only [Fin.cons_succ]; exact differentiable_apply j) i).differentiableOn
          fun w' hw' ↦ mem_unitPolydisc_iff.mpr fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hs0.le, HardyMaximal.norm_unitCircle, mul_one]
          exact hs1
        · simp only [Fin.cons_succ]; exact mem_unitPolydisc_iff.mp hw' j
      exact ih hf_slice hz'
    have hcongr : (∫ t in (0 : ℝ)..1,
          ∫ θ', cauchyKernel s z (Fin.cons (t : AddCircle (1 : ℝ)) θ') *
            f (polydiscRadialPoint (fun _ ↦ s) (Fin.cons (t : AddCircle (1 : ℝ)) θ'))
            ∂(polydiscTorusMeasure d)) =
        ∫ t in (0 : ℝ)..1,
          (((s : ℂ) * HardyMaximal.unitCircle t) /
            ((s : ℂ) * HardyMaximal.unitCircle t - z 0)) *
            f (Fin.cons ((s : ℂ) * HardyMaximal.unitCircle t) z') :=
      intervalIntegral.integral_congr fun t _ ↦ hinner t
    rw [hcongr]
    have hf0 : DifferentiableOn ℂ (fun w : ℂ ↦ f (Fin.cons w z')) (Metric.ball 0 1) := by
      refine hf.comp (differentiable_pi.mpr fun i ↦ Fin.cases
        (by simp only [Fin.cons_zero]; exact differentiable_id)
        (fun j ↦ by
          simp only [Fin.cons_succ]
          exact differentiable_const (z' j)) i).differentiableOn
        fun w hw ↦ mem_unitPolydisc_iff.mpr fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.cons_zero]; simpa [Metric.mem_ball, dist_zero_right] using hw
      · simp only [Fin.cons_succ]; exact (hz' j).trans hs1
    have hres := cauchy_integral_1D hs0 hs1 hf0 (hz 0)
    have hcons : Fin.cons (z 0) z' = z := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    rwa [hcons] at hres

private lemma hasFDerivAt_cauchyFactor {d : ℕ} (s : ℝ) (θ : Fin d → AddCircle (1 : ℝ))
    (i : Fin d) {z : Fin d → ℂ} (hzi : ‖z i‖ < s) :
    let w : Fin d → ℂ := fun j ↦ (s : ℂ) * fourier (T := 1) (1 : ℤ) (θ j)
    HasFDerivAt (fun x : Fin d → ℂ ↦ w i / (w i - x i))
      ((w i / (w i - z i) ^ 2) • ContinuousLinearMap.proj (R := ℂ) i) z := by
  intro w
  have hne : w i - z i ≠ 0 := s_mul_fourier_sub_ne_zero hzi (θ i)
  have hd1 : HasDerivAt (fun u : ℂ ↦ w i - u) (-1) (z i) :=
    (hasDerivAt_id (z i)).const_sub (w i)
  have hd2 : HasDerivAt (fun u : ℂ ↦ (w i - u)⁻¹) (1 / (w i - z i) ^ 2) (z i) := by
    have hinv := hd1.inv hne
    have hval : -(-1 : ℂ) / (w i - z i) ^ 2 = 1 / (w i - z i) ^ 2 := by ring
    rwa [hval] at hinv
  have hd3 : HasDerivAt (fun u : ℂ ↦ w i / (w i - u)) (w i / (w i - z i) ^ 2) (z i) := by
    have hmul := hd2.const_mul (w i)
    have hval : w i * (1 / (w i - z i) ^ 2) = w i / (w i - z i) ^ 2 := by ring
    have hfun : (fun u : ℂ ↦ w i * (w i - u)⁻¹) = fun u ↦ w i / (w i - u) :=
      funext fun u ↦ (div_eq_mul_inv _ _).symm
    rwa [hval, hfun] at hmul
  have hf := hd3.hasFDerivAt.comp z (ContinuousLinearMap.proj (R := ℂ) i).hasFDerivAt
  refine hf.congr_fderiv ?_
  ext h; simp [mul_comm]

/-- The Cauchy integral of any continuous function on the $d$-torus is holomorphic on
`{z | ∀ i, ‖z i‖ < s}`. -/
theorem differentiableOn_cauchyIntegral {d : ℕ} {s : ℝ} (hs0 : 0 < s)
    {g : (Fin d → AddCircle (1 : ℝ)) → ℂ} (hg : Continuous g) :
    DifferentiableOn ℂ
      (fun z : Fin d → ℂ ↦ ∫ θ, cauchyKernel s z θ * g θ ∂(polydiscTorusMeasure d))
      {z : Fin d → ℂ | ∀ i, ‖z i‖ < s} := by
  intro z₀ hz₀
  have hrad : ∃ r : ℝ, 0 ≤ r ∧ r < s ∧ ∀ i : Fin d, ‖z₀ i‖ ≤ r := by
    by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ ‖z₀ i‖) hne
      exact ⟨‖z₀ i₀‖, _root_.norm_nonneg _, hz₀ i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩
    · refine ⟨0, le_rfl, hs0, fun i ↦ False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩
  obtain ⟨r, hr0, hrs, hzr⟩ := hrad
  set ε : ℝ := (s - r) / 2 with hε_def
  have hε : 0 < ε := by linarith [hε_def]
  have hball_sub : ∀ z ∈ Metric.ball z₀ ε, ∀ i : Fin d, ‖z i‖ ≤ r + ε := fun z hz i ↦ by
    have hdist : ‖z i - z₀ i‖ < ε :=
      (norm_le_pi_norm (z - z₀) i).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    have htri : ‖z i‖ ≤ ‖z i - z₀ i‖ + ‖z₀ i‖ := by
      simpa [sub_add_cancel] using _root_.norm_add_le (z i - z₀ i) (z₀ i)
    linarith [hzr i]
  have hball_lt : ∀ z ∈ Metric.ball z₀ ε, ∀ i : Fin d, ‖z i‖ < s := fun z hz i ↦ by
    linarith [hball_sub z hz i, hε_def]
  have hden_ge : ∀ z ∈ Metric.ball z₀ ε, ∀ (θ : Fin d → AddCircle (1 : ℝ)) (i : Fin d),
      ε ≤ ‖(s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i) - z i‖ := fun z hz θ i ↦ by
    have h1 := norm_s_mul_fourier_sub_ge hs0.le (θ i) (z i)
    linarith [hball_sub z hz i, hε_def]
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨Mg, hMg⟩ := (isCompact_univ.image hg.norm).isBounded.subset_closedBall 0
  have hMg_nn : 0 ≤ Mg := by
    have h0 := hMg ⟨0, mem_univ _, rfl⟩
    have hnorm : ‖g 0‖ ≤ Mg := by simpa [Metric.mem_closedBall, dist_zero_right] using h0
    exact (_root_.norm_nonneg _).trans hnorm
  let w : (Fin d → AddCircle (1 : ℝ)) → Fin d → ℂ := fun θ i ↦
    (s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i)
  let F : (Fin d → ℂ) → (Fin d → AddCircle (1 : ℝ)) → ℂ := fun z θ ↦ cauchyKernel s z θ * g θ
  let F' : (Fin d → ℂ) → (Fin d → AddCircle (1 : ℝ)) → ((Fin d → ℂ) →L[ℂ] ℂ) := fun z θ ↦
    (g θ) • ∑ i : Fin d,
      ((∏ j ∈ Finset.univ.erase i, w θ j / (w θ j - z j)) * (w θ i / (w θ i - z i) ^ 2)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i
  have hF_diff : ∀ θ : Fin d → AddCircle (1 : ℝ), ∀ z ∈ Metric.ball z₀ ε,
      HasFDerivAt (fun x ↦ F x θ) (F' z θ) z := fun θ z hz ↦ by
    have hprod := HasFDerivAt.finsetProd (u := Finset.univ)
      (fun i _ ↦ hasFDerivAt_cauchyFactor s θ i (hball_lt z hz i))
    have hmul := hprod.mul_const (g θ)
    refine hmul.congr_fderiv ?_
    ext h
    simp only [F', _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hF'_cont : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦ F' z₀ θ := by
    have hw_cont : ∀ j : Fin d, Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦ w θ j := fun j ↦
      continuous_const.mul ((fourier (T := 1) (1 : ℤ)).continuous.comp (continuous_apply j))
    refine hg.smul (continuous_finsetSum _ fun i _ ↦ ?_)
    have hcoef : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
        (∏ j ∈ Finset.univ.erase i, w θ j / (w θ j - z₀ j)) *
          (w θ i / (w θ i - z₀ i) ^ 2) :=
      (continuous_finsetProd _ fun j _ ↦
        (hw_cont j).div ((hw_cont j).sub continuous_const)
          fun θ ↦ s_mul_fourier_sub_ne_zero (hz₀ j) (θ j)).mul
        ((hw_cont i).div (((hw_cont i).sub continuous_const).pow 2)
          fun θ ↦ pow_ne_zero 2 (s_mul_fourier_sub_ne_zero (hz₀ i) (θ i)))
    exact hcoef.smul continuous_const
  set B : ℝ := Mg * ((d : ℝ) * ((s / ε) ^ d * (s / ε ^ 2)))
  have hF'_bound : ∀ θ : Fin d → AddCircle (1 : ℝ), ∀ z ∈ Metric.ball z₀ ε,
      ‖F' z θ‖ ≤ B := fun θ z hz ↦ by
    have hgθ : ‖g θ‖ ≤ Mg := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hMg ⟨θ, mem_univ _, rfl⟩
    have hwi : ∀ j : Fin d, ‖w θ j‖ = s := fun j ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0.le,
        norm_fourier_one, mul_one]
    have hterm : ∀ i : Fin d,
        ‖((∏ j ∈ Finset.univ.erase i, w θ j / (w θ j - z j)) * (w θ i / (w θ i - z i) ^ 2)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i‖ ≤
          (s / ε) ^ d * (s / ε ^ 2) := fun i ↦ by
      rw [_root_.norm_smul, norm_mul, norm_prod, norm_div, norm_pow, hwi i]
      have hproj : ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          simpa [one_mul] using norm_le_pi_norm v i
      have hprod_le : (∏ j ∈ Finset.univ.erase i, ‖w θ j / (w θ j - z j)‖) ≤ (s / ε) ^ d := by
        calc (∏ j ∈ Finset.univ.erase i, ‖w θ j / (w θ j - z j)‖)
            ≤ ∏ _j ∈ Finset.univ.erase i, (s / ε) :=
              Finset.prod_le_prod₀ (fun j _ ↦ _root_.norm_nonneg _) fun j _ ↦ by
                rw [norm_div, hwi j]
                exact div_le_div_of_nonneg_left hs0.le hε (hden_ge z hz θ j)
          _ = (s / ε) ^ (Finset.univ.erase i).card := by rw [Finset.prod_const]
          _ ≤ (s / ε) ^ d := by
              have hcard : (Finset.univ.erase i).card ≤ d := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                  Fintype.card_fin]
                exact Nat.sub_le d 1
              have hge1 : 1 ≤ s / ε := (one_le_div hε).mpr (by linarith [hε_def])
              exact pow_le_pow_right₀ hge1 hcard
      have hfac_le : s / ‖w θ i - z i‖ ^ 2 ≤ s / ε ^ 2 :=
        div_le_div_of_nonneg_left hs0.le (sq_pos_of_pos hε)
          (pow_le_pow_left₀ hε.le (hden_ge z hz θ i) 2)
      calc (∏ j ∈ Finset.univ.erase i, ‖w θ j / (w θ j - z j)‖) * (s / ‖w θ i - z i‖ ^ 2) *
            ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i‖
          ≤ ((s / ε) ^ d * (s / ε ^ 2)) * 1 :=
            mul_le_mul (mul_le_mul hprod_le hfac_le (by positivity) (by positivity))
              hproj (_root_.norm_nonneg _) (by positivity)
        _ = (s / ε) ^ d * (s / ε ^ 2) := mul_one _
    calc ‖F' z θ‖ = ‖g θ‖ * ‖∑ i : Fin d,
            ((∏ j ∈ Finset.univ.erase i, w θ j / (w θ j - z j)) *
              (w θ i / (w θ i - z i) ^ 2)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i‖ :=
          _root_.norm_smul _ _
      _ ≤ Mg * ∑ i : Fin d, ((s / ε) ^ d * (s / ε ^ 2)) :=
          mul_le_mul hgθ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i))
            (_root_.norm_nonneg _) hMg_nn
      _ = B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hhasF := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds z₀ hε)
    (Eventually.mono (Metric.ball_mem_nhds z₀ hε) fun z hz ↦
      ((continuous_cauchyKernel_torus (hball_lt z hz)).mul hg).aestronglyMeasurable)
    (integrable_of_continuous_polydiscTorus ((continuous_cauchyKernel_torus hz₀).mul hg))
    hF'_cont.aestronglyMeasurable
    (Eventually.of_forall hF'_bound)
    (integrable_const B)
    (Eventually.of_forall hF_diff)
  exact hhasF.differentiableAt.differentiableWithinAt

/-! ### Section 2: Dilation, Taylor series, interior Poisson bound, and continuous `taylorCoeff` -/

/-- Radial dilation `z ↦ f(ρ z)` on `PolydiscHardy p d` for `ρ ∈ [0, 1)`. -/
def dilate {p : ℝ} {d : ℕ} [Fact (0 < p)] (f : PolydiscHardy p d) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) : PolydiscHardy p d :=
  mkOfDifferentiableOn (fun z ↦ f (fun i ↦ (ρ : ℂ) * z i))
    (f.differentiableOn.comp
      (differentiable_pi.mpr fun i ↦
        (differentiable_const _).mul (differentiable_apply i)).differentiableOn
      fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ.1]
        have hzi := mem_unitPolydisc_iff.mp hz i
        nlinarith [_root_.norm_nonneg (z i), hρ.1, hρ.2])
    ((satisfiesPolydiscHardyBound_iff p d _).mpr ⟨‖f‖ ^ p, fun r hr ↦ by
      have hrew : polydiscRadialMean p (fun z ↦ f (fun i ↦ (ρ : ℂ) * z i)) r =
          polydiscRadialMean p f (fun i ↦ ρ * r i) := by
        rw [polydiscRadialMean_def, polydiscRadialMean_def]
        refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
        have hpt : (fun i : Fin d ↦ (ρ : ℂ) * polydiscRadialPoint r θ i) =
            polydiscRadialPoint (fun i ↦ ρ * r i) θ := by
          ext i; simp [polydiscRadialPoint_apply, mul_assoc]
        dsimp only; rw [hpt]
      rw [hrew]
      exact polydiscRadialMean_le_norm_rpow f fun i ↦
        ⟨mul_nonneg hρ.1 (hr i).1, by nlinarith [(hr i).1, (hr i).2, hρ.1, hρ.2]⟩⟩)

@[simp]
theorem dilate_apply_of_mem {p : ℝ} {d : ℕ} [Fact (0 < p)] (f : PolydiscHardy p d) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) {z : Fin d → ℂ} (hz : z ∈ unitPolydisc d) :
    dilate f hρ z = f (fun i ↦ (ρ : ℂ) * z i) :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Radial dilation is contractive on `PolydiscHardy p d`. -/
theorem norm_dilate_le {p : ℝ} {d : ℕ} [Fact (0 < p)] (f : PolydiscHardy p d) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) : ‖dilate f hρ‖ ≤ ‖f‖ := by
  have hp : 0 < p := Fact.out
  have hrpow : ‖dilate f hρ‖ ^ p ≤ ‖f‖ ^ p := by
    have : Nonempty {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    rw [norm_rpow_eq_iSup]
    refine ciSup_le fun r ↦ ?_
    have hrew : polydiscRadialMean p (dilate f hρ) r.1 =
        polydiscRadialMean p f (fun i ↦ ρ * r.1 i) := by
      rw [polydiscRadialMean_def, polydiscRadialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [dilate_apply_of_mem f hρ (polydiscRadialPoint_mem_unitPolydisc r.2 θ)]
      have hpt : (fun i : Fin d ↦ (ρ : ℂ) * polydiscRadialPoint r.1 θ i) =
          polydiscRadialPoint (fun i ↦ ρ * r.1 i) θ := by
        ext i; simp [polydiscRadialPoint_apply, mul_assoc]
      rw [hpt]
    rw [hrew]
    exact polydiscRadialMean_le_norm_rpow f fun i ↦
      ⟨mul_nonneg hρ.1 (r.2 i).1, by nlinarith [(r.2 i).1, (r.2 i).2, hρ.1, hρ.2]⟩
  calc ‖dilate f hρ‖ = (‖dilate f hρ‖ ^ p) ^ (1 / p) := (norm_rpow_inv_rpow _).symm
    _ ≤ (‖f‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrpow (by positivity)
    _ = ‖f‖ := norm_rpow_inv_rpow f

/-- The Cauchy-formula Taylor coefficient of `f` at multi-index `α` evaluated on the torus of
radius `s`. -/
def taylorCoeffFun {d : ℕ} (s : ℝ) (α : Fin d → ℕ) (f : (Fin d → ℂ) → ℂ) : ℂ :=
  ∫ θ, (∏ i : Fin d, ((s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
    f (polydiscRadialPoint (fun _ ↦ s) θ) ∂(polydiscTorusMeasure d)

theorem taylorCoeffFun_def {d : ℕ} (s : ℝ) (α : Fin d → ℕ) (f : (Fin d → ℂ) → ℂ) :
    taylorCoeffFun s α f =
      ∫ θ, (∏ i : Fin d, ((s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
        f (polydiscRadialPoint (fun _ ↦ s) θ) ∂(polydiscTorusMeasure d) := by rfl

/-- The `N`-box Taylor polynomial of `f` computed from the radius-`s` torus integral. -/
def taylorPoly {d : ℕ} (s : ℝ) (N : ℕ) (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  ∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N),
    taylorCoeffFun s α f * ∏ i : Fin d, z i ^ α i

theorem taylorPoly_def {d : ℕ} (s : ℝ) (N : ℕ) (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    taylorPoly s N f z =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N),
        taylorCoeffFun s α f * ∏ i : Fin d, z i ^ α i := by rfl

/-- Every Taylor polynomial is an entire function on `Fin d → ℂ`. -/
theorem differentiable_taylorPoly {d : ℕ} (s : ℝ) (N : ℕ) (f : (Fin d → ℂ) → ℂ) :
    Differentiable ℂ (taylorPoly s N f) := by
  have hmono : ∀ α : Fin d → ℕ, Differentiable ℂ (fun z : Fin d → ℂ ↦ ∏ i : Fin d, z i ^ α i) := by
    intro α
    have haux : ∀ t : Finset (Fin d),
        Differentiable ℂ fun z : Fin d → ℂ ↦ ∏ i ∈ t, z i ^ α i := by
      intro t; classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
        simp_rw [Finset.prod_insert hi]
        exact ((differentiable_apply i).pow (α i)).mul ih
    exact haux Finset.univ
  have hsum : ∀ u : Finset (Fin d → ℕ),
      Differentiable ℂ fun z : Fin d → ℂ ↦
        ∑ α ∈ u, taylorCoeffFun s α f * ∏ i : Fin d, z i ^ α i := by
    intro u; classical
    induction u using Finset.induction_on with
    | empty => simp
    | insert α u hα ih =>
      simp_rw [Finset.sum_insert hα]
      exact ((differentiable_const _).mul (hmono α)).add ih
  have hfun : taylorPoly s N f = fun z : Fin d → ℂ ↦
      ∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N),
        taylorCoeffFun s α f * ∏ i : Fin d, z i ^ α i :=
    funext fun z ↦ taylorPoly_def s N f z
  rw [hfun]
  exact hsum _

private lemma norm_prod_sub_prod_le {ι : Type*} (u : Finset ι) (a b : ι → ℂ) {M δ : ℝ}
    (hM : 0 ≤ M) (ha : ∀ i ∈ u, ‖a i‖ ≤ M) (hb : ∀ i ∈ u, ‖b i‖ ≤ M)
    (hd : ∀ i ∈ u, ‖a i - b i‖ ≤ δ) :
    ‖∏ i ∈ u, a i - ∏ i ∈ u, b i‖ ≤ (u.card : ℝ) * M ^ (u.card - 1) * δ := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have hsplit : a i * ∏ j ∈ u, a j - b i * ∏ j ∈ u, b j =
        (a i - b i) * ∏ j ∈ u, a j + b i * (∏ j ∈ u, a j - ∏ j ∈ u, b j) := by ring
    rw [hsplit]
    have hpa : ‖∏ j ∈ u, a j‖ ≤ M ^ u.card := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ _root_.norm_nonneg _)
        (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))).trans_eq (by rw [Finset.prod_const])
    have hih := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hd j (Finset.mem_insert_of_mem hj))
    have hbi : ‖b i‖ ≤ M := hb i (Finset.mem_insert_self i u)
    have hdi : ‖a i - b i‖ ≤ δ := hd i (Finset.mem_insert_self i u)
    have h1 : ‖(a i - b i) * ∏ j ∈ u, a j‖ ≤ δ * M ^ u.card := by
      rw [norm_mul]
      exact mul_le_mul hdi hpa (_root_.norm_nonneg _) ((_root_.norm_nonneg _).trans hdi)
    have h2 : ‖b i * (∏ j ∈ u, a j - ∏ j ∈ u, b j)‖ ≤
        M * ((u.card : ℝ) * M ^ (u.card - 1) * δ) := by
      rw [norm_mul]
      exact mul_le_mul hbi hih (_root_.norm_nonneg _) hM
    refine (_root_.norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    cases hc : u.card with
    | zero => simp
    | succ k =>
      have hpow : M * M ^ k = M ^ (k + 1) := by rw [pow_succ']
      rw [Nat.add_sub_cancel]
      push_cast
      refine le_of_eq ?_
      calc δ * M ^ (k + 1) + M * ((↑k + 1) * M ^ k * δ)
          = δ * M ^ (k + 1) + (↑k + 1) * (M * M ^ k) * δ := by ring
        _ = (↑k + 1 + 1) * M ^ (k + 1) * δ := by rw [hpow]; ring

/-- Uniform geometric error bound for `taylorPoly s N f` on closed subpolydiscs
`{z | ∀ i, ‖z i‖ ≤ ρ}` (`0 ≤ ρ < s < 1`). -/
theorem norm_sub_taylorPoly_le {d : ℕ} {ρ s : ℝ} (hρ0 : 0 ≤ ρ) (hρs : ρ < s) (hs1 : s < 1)
    {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (z : Fin d → ℂ), (∀ i, ‖z i‖ ≤ ρ) →
      ‖f z - taylorPoly s N f z‖ ≤ C * (ρ / s) ^ N := by
  have hs0 : 0 < s := hρ0.trans_lt hρs
  have hcont_f : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
      f (polydiscRadialPoint (fun _ ↦ s) θ) :=
    hf.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
      (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨hs0.le, hs1⟩)
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨Mf, hMf⟩ := (isCompact_univ.image hcont_f.norm).isBounded.subset_closedBall 0
  have hMf_nn : 0 ≤ Mf := by
    have h0 : ‖f (polydiscRadialPoint (fun _ ↦ s) 0)‖ ≤ Mf := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hMf ⟨0, mem_univ _, rfl⟩
    exact (_root_.norm_nonneg _).trans h0
  set M : ℝ := s / (s - ρ)
  have hM0 : 0 ≤ M := div_nonneg hs0.le (sub_pos.mpr hρs).le
  refine ⟨Mf * ((d : ℝ) * M ^ (d - 1) * M), by positivity, fun N z hz ↦ ?_⟩
  have hz_lt : ∀ i, ‖z i‖ < s := fun i ↦ (hz i).trans_lt hρs
  rw [← cauchy_integral_polydisc hs0 hs1 hf hz_lt]
  let w : (Fin d → AddCircle (1 : ℝ)) → Fin d → ℂ := fun θ i ↦
    (s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i)
  let B : (Fin d → AddCircle (1 : ℝ)) → ℂ := fun θ ↦
    ∏ i : Fin d, ∑ k ∈ Finset.range N, (z i * (w θ i)⁻¹) ^ k
  have hB_eq : ∀ θ, B θ =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N),
        (∏ i : Fin d, (w θ i)⁻¹ ^ α i) * (∏ i : Fin d, z i ^ α i) := fun θ ↦ by
    dsimp only [B]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow, mul_comm]
  have hpoly_int : taylorPoly s N f z =
      ∫ θ, B θ * f (polydiscRadialPoint (fun _ ↦ s) θ) ∂(polydiscTorusMeasure d) := by
    rw [taylorPoly_def]
    have hterm : ∀ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N),
        taylorCoeffFun s α f * (∏ i : Fin d, z i ^ α i) =
          ∫ θ, ((∏ i : Fin d, (w θ i)⁻¹ ^ α i) * (∏ i : Fin d, z i ^ α i)) *
            f (polydiscRadialPoint (fun _ ↦ s) θ) ∂(polydiscTorusMeasure d) := fun α _ ↦ by
      rw [taylorCoeffFun_def, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ by ring)
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [hB_eq θ, Finset.sum_mul]
    · intro α _
      refine integrable_of_continuous_polydiscTorus ?_
      have hcw : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
          ∏ i : Fin d, (w θ i)⁻¹ ^ α i :=
        continuous_finsetProd _ fun i _ ↦
          ((continuous_const.mul
            ((fourier (T := 1) (1 : ℤ)).continuous.comp (continuous_apply i))).inv₀
            fun θ ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0.ne')
              (fourier_one_ne_zero _)).pow (α i)
      exact (hcw.mul continuous_const).mul hcont_f
  rw [hpoly_int]
  have hcont_B : Continuous B := by
    refine continuous_finsetProd _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦ ?_
    exact (continuous_const.mul
      ((continuous_const.mul
        ((fourier (T := 1) (1 : ℤ)).continuous.comp (continuous_apply i))).inv₀
        fun θ ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0.ne')
          (fourier_one_ne_zero _))).pow k
  have hint_c : Integrable
      (fun θ : Fin d → AddCircle (1 : ℝ) ↦
        cauchyKernel s z θ * f (polydiscRadialPoint (fun _ ↦ s) θ))
      (polydiscTorusMeasure d) :=
    integrable_of_continuous_polydiscTorus ((continuous_cauchyKernel_torus hz_lt).mul hcont_f)
  have hint_B : Integrable
      (fun θ : Fin d → AddCircle (1 : ℝ) ↦
        B θ * f (polydiscRadialPoint (fun _ ↦ s) θ))
      (polydiscTorusMeasure d) :=
    integrable_of_continuous_polydiscTorus (hcont_B.mul hcont_f)
  rw [← integral_sub hint_c hint_B]
  have hpt : ∀ θ : Fin d → AddCircle (1 : ℝ),
      ‖cauchyKernel s z θ * f (polydiscRadialPoint (fun _ ↦ s) θ) -
        B θ * f (polydiscRadialPoint (fun _ ↦ s) θ)‖ ≤
      Mf * ((d : ℝ) * M ^ (d - 1) * M) * (ρ / s) ^ N := fun θ ↦ by
    rw [← sub_mul, norm_mul]
    have hfθ : ‖f (polydiscRadialPoint (fun _ ↦ s) θ)‖ ≤ Mf := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hMf ⟨θ, mem_univ _, rfl⟩
    have hwi : ∀ i, ‖w θ i‖ = s := fun i ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0.le,
        norm_fourier_one, mul_one]
    have hratio : ∀ i, ‖z i * (w θ i)⁻¹‖ ≤ ρ / s := fun i ↦ by
      rw [norm_mul, norm_inv, hwi i, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hz i) hs0.le
    have hden : ∀ i, s - ρ ≤ ‖w θ i - z i‖ := fun i ↦ by
      linarith [norm_s_mul_fourier_sub_ge hs0.le (θ i) (z i), hz i]
    have ha_le : ∀ i ∈ (Finset.univ : Finset (Fin d)), ‖w θ i / (w θ i - z i)‖ ≤ M := fun i _ ↦ by
      rw [norm_div, hwi i]
      exact div_le_div_of_nonneg_left hs0.le (sub_pos.mpr hρs) (hden i)
    have hb_le : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        ‖∑ k ∈ Finset.range N, (z i * (w θ i)⁻¹) ^ k‖ ≤ M := fun i _ ↦ by
      have hgeom : (∑ k ∈ Finset.range N, (ρ / s) ^ k) ≤ M := by
        have hlt1 : ρ / s < 1 := (div_lt_one hs0).mpr hρs
        rw [geom_sum_eq hlt1.ne]
        have hpos : 0 < 1 - ρ / s := sub_pos.mpr hlt1
        have hnum : 1 - (ρ / s) ^ N ≤ 1 := sub_le_self _ (pow_nonneg (div_nonneg hρ0 hs0.le) N)
        have hrew : ((ρ / s) ^ N - 1) / (ρ / s - 1) = (1 - (ρ / s) ^ N) / (1 - ρ / s) := by
          rw [← neg_div_neg_eq]; ring_nf
        rw [hrew]
        calc (1 - (ρ / s) ^ N) / (1 - ρ / s) ≤ 1 / (1 - ρ / s) :=
              div_le_div_of_nonneg_right hnum hpos.le
          _ = M := by dsimp only [M]; field_simp [hs0.ne', (sub_pos.mpr hρs).ne']
      refine (norm_sum_le _ _).trans ?_
      exact (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_pow]; exact pow_le_pow_left₀ (_root_.norm_nonneg _) (hratio i) k).trans hgeom
    have hd_le : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        ‖w θ i / (w θ i - z i) - ∑ k ∈ Finset.range N, (z i * (w θ i)⁻¹) ^ k‖ ≤
          M * (ρ / s) ^ N := fun i _ ↦ by
      have hwne : w θ i ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0.ne') (fourier_one_ne_zero _)
      have hsub_ne : w θ i - z i ≠ 0 := s_mul_fourier_sub_ne_zero (hz_lt i) (θ i)
      have h1sub : (1 : ℂ) - z i * (w θ i)⁻¹ = (w θ i - z i) * (w θ i)⁻¹ := by
        field_simp [hwne]
      have hdiff_eq : w θ i / (w θ i - z i) - ∑ k ∈ Finset.range N, (z i * (w θ i)⁻¹) ^ k =
          (z i * (w θ i)⁻¹) ^ N * (w θ i / (w θ i - z i)) := by
        have hgs := mul_geom_sum (z i * (w θ i)⁻¹) N
        have hmul_sub : (z i * (w θ i)⁻¹ - 1) *
            (w θ i / (w θ i - z i) - ∑ k ∈ Finset.range N, (z i * (w θ i)⁻¹) ^ k) =
            (z i * (w θ i)⁻¹ - 1) * ((z i * (w θ i)⁻¹) ^ N * (w θ i / (w θ i - z i))) := by
          rw [mul_sub, hgs]
          have hcancel : (z i * (w θ i)⁻¹ - 1) * (w θ i / (w θ i - z i)) = -1 := by
            field_simp [hwne, hsub_ne]; ring
          rw [hcancel, ← mul_assoc, mul_comm (z i * (w θ i)⁻¹ - 1), mul_assoc, hcancel]; ring
        have hfac_ne : z i * (w θ i)⁻¹ - 1 ≠ 0 := by
          intro h0
          have : (1 : ℂ) - z i * (w θ i)⁻¹ = 0 := by linear_combination -h0
          rw [h1sub] at this
          exact mul_ne_zero hsub_ne (inv_ne_zero hwne) this
        exact mul_left_cancel₀ hfac_ne hmul_sub
      rw [hdiff_eq, norm_mul, norm_pow, mul_comm]
      exact mul_le_mul (ha_le i (Finset.mem_univ i))
        (pow_le_pow_left₀ (_root_.norm_nonneg _) (hratio i) N)
        (pow_nonneg (_root_.norm_nonneg _) N) hM0
    have hprod := norm_prod_sub_prod_le Finset.univ
      (fun i ↦ w θ i / (w θ i - z i))
      (fun i ↦ ∑ k ∈ Finset.range N, (z i * (w θ i)⁻¹) ^ k)
      hM0 ha_le hb_le hd_le
    rw [Finset.card_univ, Fintype.card_fin] at hprod
    calc ‖cauchyKernel s z θ - B θ‖ * ‖f (polydiscRadialPoint (fun _ ↦ s) θ)‖
        ≤ ((d : ℝ) * M ^ (d - 1) * (M * (ρ / s) ^ N)) * Mf :=
          mul_le_mul hprod hfθ (_root_.norm_nonneg _) (by positivity)
      _ = Mf * ((d : ℝ) * M ^ (d - 1) * M) * (ρ / s) ^ N := by ring
  calc ‖∫ θ, (cauchyKernel s z θ * f (polydiscRadialPoint (fun _ ↦ s) θ) -
          B θ * f (polydiscRadialPoint (fun _ ↦ s) θ)) ∂(polydiscTorusMeasure d)‖
      ≤ ∫ θ, ‖cauchyKernel s z θ * f (polydiscRadialPoint (fun _ ↦ s) θ) -
          B θ * f (polydiscRadialPoint (fun _ ↦ s) θ)‖ ∂(polydiscTorusMeasure d) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _θ, (Mf * ((d : ℝ) * M ^ (d - 1) * M) * (ρ / s) ^ N) ∂(polydiscTorusMeasure d) :=
        integral_mono (integrable_of_continuous_polydiscTorus
          (((continuous_cauchyKernel_torus hz_lt).mul hcont_f).sub (hcont_B.mul hcont_f)).norm)
          (integrable_const _) hpt
    _ = Mf * ((d : ℝ) * M ^ (d - 1) * M) * (ρ / s) ^ N := by
        rw [integral_const, probReal_univ, one_smul]

/-- For `0 ≤ ρ < s < 1`, the dilated Taylor polynomials converge to `dilate f hρ` in the
`PolydiscHardy p d` quasi-norm (`0 < p ≤ 2`). -/
theorem tendsto_ofEntire_taylorPoly_dilate {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp2 : p ≤ 2)
    (f : PolydiscHardy p d) {ρ s : ℝ} (hρ0 : 0 ≤ ρ) (hρs : ρ < s) (hs1 : s < 1) :
    let hρ : ρ ∈ Set.Ico (0 : ℝ) 1 := ⟨hρ0, hρs.trans hs1⟩
    let g : ℕ → PolydiscHardy p d := fun N ↦
      ofEntire p d hp2 (fun z ↦ taylorPoly s N f (fun i ↦ (ρ : ℂ) * z i))
        ((differentiable_taylorPoly s N f).comp
          (differentiable_pi.mpr fun i ↦ (differentiable_const _).mul (differentiable_apply i)))
    Tendsto (fun N ↦ ‖g N - dilate f hρ‖) atTop (𝓝 0) := by
  intro hρ g
  have hp : 0 < p := Fact.out
  have hs0 : 0 < s := hρ0.trans_lt hρs
  obtain ⟨C, hC0, hC⟩ := norm_sub_taylorPoly_le hρ0 hρs hs1 f.differentiableOn
  have hnorm_le : ∀ N : ℕ, ‖g N - dilate f hρ‖ ≤ C * (ρ / s) ^ N := fun N ↦ by
    have hrpow : ‖g N - dilate f hρ‖ ^ p ≤ (C * (ρ / s) ^ N) ^ p := by
      have : Nonempty {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
        ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
      rw [norm_rpow_eq_iSup]
      refine ciSup_le fun r ↦ ?_
      rw [polydiscRadialMean_def]
      have hpt : ∀ θ : Fin d → AddCircle (1 : ℝ),
          ‖(g N - dilate f hρ) (polydiscRadialPoint r.1 θ)‖ ^ p ≤ (C * (ρ / s) ^ N) ^ p := by
        intro θ
        have hmem := polydiscRadialPoint_mem_unitPolydisc r.2 θ
        rw [sub_apply, ofEntire_apply_of_mem _ _ _ _ _ hmem, dilate_apply_of_mem f hρ hmem,
          _root_.norm_sub_rev]
        have hbd : ∀ i, ‖(ρ : ℂ) * polydiscRadialPoint r.1 θ i‖ ≤ ρ := fun i ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0,
            norm_polydiscRadialPoint_apply, abs_of_nonneg (r.2 i).1]
          nlinarith [(r.2 i).2]
        exact Real.rpow_le_rpow (_root_.norm_nonneg _) (hC N _ hbd) hp.le
      calc ∫ θ, ‖(g N - dilate f hρ) (polydiscRadialPoint r.1 θ)‖ ^ p ∂(polydiscTorusMeasure d)
          ≤ ∫ _θ, (C * (ρ / s) ^ N) ^ p ∂(polydiscTorusMeasure d) :=
            integral_mono (integrable_of_continuous_polydiscTorus
              (((g N - dilate f hρ).continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
                (polydiscRadialPoint_mem_unitPolydisc r.2)).norm.rpow_const
                fun _ ↦ Or.inr hp.le))
              (integrable_const _) hpt
        _ = (C * (ρ / s) ^ N) ^ p := by rw [integral_const, probReal_univ, one_smul]
    calc ‖g N - dilate f hρ‖ = (‖g N - dilate f hρ‖ ^ p) ^ (1 / p) := (norm_rpow_inv_rpow _).symm
      _ ≤ ((C * (ρ / s) ^ N) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrpow (by positivity)
      _ = C * (ρ / s) ^ N := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one]
  have hzero : Tendsto (fun N : ℕ ↦ C * (ρ / s) ^ N) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ0 hs0.le)
      ((div_lt_one hs0).mpr hρs)
    simpa [mul_zero] using hpow.const_mul C
  exact squeeze_zero (fun N ↦ norm_nonneg _) hnorm_le hzero

/-- **Interior Poisson pointwise bound for all `f : PolydiscHardy p d`** (`0 < p ≤ 2`). -/
theorem norm_apply_rpow_le_poisson {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp2 : p ≤ 2)
    (f : PolydiscHardy p d) {z : Fin d → ℂ} (hz : z ∈ unitPolydisc d) :
    ‖f z‖ ^ p ≤ (∏ i : Fin d, (1 + ‖z i‖) / (1 - ‖z i‖)) * ‖f‖ ^ p := by
  have hp : 0 < p := Fact.out
  have hrad : ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧ ∀ i : Fin d, ‖z i‖ ≤ r₀ := by
    by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ ‖z i‖) hne
      exact ⟨‖z i₀‖, _root_.norm_nonneg _, mem_unitPolydisc_iff.mp hz i₀,
        fun i ↦ hi₀ i (Finset.mem_univ i)⟩
    · refine ⟨0, le_rfl, zero_lt_one, fun i ↦ False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩
  obtain ⟨r₀, hr₀0, hr₀1, hzr₀⟩ := hrad
  have hstep : ∀ ρ : ℝ, r₀ < ρ → ρ < 1 →
      ‖f z‖ ^ p ≤ (∏ i : Fin d, (1 + ‖z i‖ / ρ) / (1 - ‖z i‖ / ρ)) * ‖f‖ ^ p := fun ρ hrρ hρ1 ↦ by
    have hρ0 : 0 < ρ := hr₀0.trans_lt hrρ
    set s : ℝ := (ρ + 1) / 2 with hs_def
    have hρs : ρ < s := by linarith [hs_def]
    have hs1 : s < 1 := by linarith [hs_def]
    let hρ : ρ ∈ Set.Ico (0 : ℝ) 1 := ⟨hρ0.le, hρ1⟩
    let w : Fin d → ℂ := fun i ↦ ((ρ⁻¹ : ℝ) : ℂ) * z i
    have hwi : ∀ i, ‖w i‖ = ‖z i‖ / ρ := fun i ↦ by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hρ0.le), inv_mul_eq_div]
    have hw_mem : w ∈ unitPolydisc d := mem_unitPolydisc_iff.mpr fun i ↦ by
      rw [hwi i, div_lt_one hρ0]
      exact (hzr₀ i).trans_lt hrρ
    have hρw : (fun i ↦ (ρ : ℂ) * w i) = z := funext fun i ↦ by
      dsimp only [w]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ0.ne', Complex.ofReal_one, one_mul]
    let P : ℕ → (Fin d → ℂ) → ℂ := fun N x ↦ taylorPoly s N f (fun i ↦ (ρ : ℂ) * x i)
    have hP : ∀ N, Differentiable ℂ (P N) := fun N ↦
      (differentiable_taylorPoly s N f).comp
        (differentiable_pi.mpr fun i ↦ (differentiable_const _).mul (differentiable_apply i))
    let g : ℕ → PolydiscHardy p d := fun N ↦ ofEntire p d hp2 (P N) (hP N)
    obtain ⟨C, hC0, hC⟩ := norm_sub_taylorPoly_le hρ0.le hρs hs1 f.differentiableOn
    have hpt_tend : Tendsto (fun N ↦ ‖P N w‖ ^ p) atTop (𝓝 (‖f z‖ ^ p)) := by
      have hdist : Tendsto (fun N ↦ ‖f z - P N w‖) atTop (𝓝 0) := by
        have hzero : Tendsto (fun N : ℕ ↦ C * (ρ / s) ^ N) atTop (𝓝 0) := by
          have hlt := (div_lt_one (hρ0.trans hρs)).mpr hρs
          simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (div_nonneg hρ0.le (hρ0.trans hρs).le) hlt).const_mul C
        refine squeeze_zero (fun _ ↦ _root_.norm_nonneg _) (fun N ↦ ?_) hzero
        dsimp only [P]; rw [hρw]
        exact hC N z fun i ↦ (hzr₀ i).trans hrρ.le
      have hPw : Tendsto (fun N ↦ P N w) atTop (𝓝 (f z)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simpa only [_root_.norm_sub_rev] using hdist
      exact ((hPw.norm).rpow_const (Or.inr hp.le))
    have hnorm_tend :
        Tendsto (fun N ↦ ‖g N‖ ^ p) atTop (𝓝 (polydiscRadialMean p f (fun _ ↦ ρ))) := by
      have hrewrite : (fun N ↦ ‖g N‖ ^ p) = fun N ↦
          ∫ θ, ‖P N (polydiscUnitPoint θ)‖ ^ p ∂(polydiscTorusMeasure d) :=
        funext fun N ↦ norm_ofEntire_rpow p d hp2 (P N) (hP N)
      rw [hrewrite, polydiscRadialMean_def]
      have hcont_f : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
          f (polydiscRadialPoint (fun _ ↦ ρ) θ) :=
        f.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
          (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ hρ)
      have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      obtain ⟨Mf, hMf⟩ := (isCompact_univ.image hcont_f.norm).isBounded.subset_closedBall 0
      have hMf_nn : 0 ≤ Mf := by
        have h0 : ‖f (polydiscRadialPoint (fun _ ↦ ρ) 0)‖ ≤ Mf := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hMf ⟨0, mem_univ _, rfl⟩
        exact (_root_.norm_nonneg _).trans h0
      have hP_eq : ∀ N (θ : Fin d → AddCircle (1 : ℝ)),
          P N (polydiscUnitPoint θ) = taylorPoly s N f (polydiscRadialPoint (fun _ ↦ ρ) θ) := by
        intro N θ; dsimp only [P]; congr 1; ext i
        simp [polydiscUnitPoint_apply, polydiscRadialPoint_apply]
      have hrat_le : ρ / s ≤ 1 := ((div_lt_one (hρ0.trans hρs)).mpr hρs).le
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (Mf + C) ^ p) ?_
        (integrable_const _) ?_ ?_
      · intro N
        exact (((hP N).continuous.comp (continuous_polydiscUnitPoint d)).norm.rpow_const
          fun _ ↦ Or.inr hp.le).aestronglyMeasurable
      · intro N
        refine Eventually.of_forall fun θ ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p),
          hP_eq N θ]
        have hfθ : ‖f (polydiscRadialPoint (fun _ ↦ ρ) θ)‖ ≤ Mf := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hMf ⟨θ, mem_univ _, rfl⟩
        have hbd : ∀ i, ‖polydiscRadialPoint (fun _ ↦ ρ) θ i‖ ≤ ρ := fun i ↦ by
          rw [norm_polydiscRadialPoint_apply, abs_of_nonneg hρ0.le]
        have herr : ‖f (polydiscRadialPoint (fun _ ↦ ρ) θ) -
            taylorPoly s N f (polydiscRadialPoint (fun _ ↦ ρ) θ)‖ ≤ C :=
          (hC N _ hbd).trans (mul_le_of_le_one_right hC0
            (pow_le_one₀ (div_nonneg hρ0.le (hρ0.trans hρs).le) hrat_le))
        have htri : ‖taylorPoly s N f (polydiscRadialPoint (fun _ ↦ ρ) θ)‖ ≤ Mf + C := by
          have h1 : ‖taylorPoly s N f (polydiscRadialPoint (fun _ ↦ ρ) θ)‖ ≤
              ‖f (polydiscRadialPoint (fun _ ↦ ρ) θ)‖ +
                ‖f (polydiscRadialPoint (fun _ ↦ ρ) θ) -
                  taylorPoly s N f (polydiscRadialPoint (fun _ ↦ ρ) θ)‖ := by
            have heq : taylorPoly s N f (polydiscRadialPoint (fun _ ↦ ρ) θ) =
                f (polydiscRadialPoint (fun _ ↦ ρ) θ) -
                  (f (polydiscRadialPoint (fun _ ↦ ρ) θ) -
                    taylorPoly s N f (polydiscRadialPoint (fun _ ↦ ρ) θ)) := by ring
            calc ‖taylorPoly s N f (polydiscRadialPoint (fun _ ↦ ρ) θ)‖
                = ‖f (polydiscRadialPoint (fun _ ↦ ρ) θ) -
                    (f (polydiscRadialPoint (fun _ ↦ ρ) θ) -
                      taylorPoly s N f (polydiscRadialPoint (fun _ ↦ ρ) θ))‖ := by rw [← heq]
              _ ≤ _ := norm_sub_le _ _
          linarith
        exact Real.rpow_le_rpow (_root_.norm_nonneg _) htri hp.le
      · refine Eventually.of_forall fun θ ↦ ?_
        simp_rw [hP_eq]
        have hdist : Tendsto (fun N ↦ ‖f (polydiscRadialPoint (fun _ ↦ ρ) θ) -
            taylorPoly s N f (polydiscRadialPoint (fun _ ↦ ρ) θ)‖) atTop (𝓝 0) := by
          have hzero : Tendsto (fun N : ℕ ↦ C * (ρ / s) ^ N) atTop (𝓝 0) := by
            simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
              (div_nonneg hρ0.le (hρ0.trans hρs).le)
              ((div_lt_one (hρ0.trans hρs)).mpr hρs)).const_mul C
          refine squeeze_zero (fun _ ↦ _root_.norm_nonneg _) (fun N ↦ hC N _ fun i ↦ ?_) hzero
          rw [norm_polydiscRadialPoint_apply, abs_of_nonneg hρ0.le]
        have ht : Tendsto (fun N ↦ taylorPoly s N f (polydiscRadialPoint (fun _ ↦ ρ) θ))
            atTop (𝓝 (f (polydiscRadialPoint (fun _ ↦ ρ) θ))) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          simpa only [_root_.norm_sub_rev] using hdist
        exact (ht.norm).rpow_const (Or.inr hp.le)
    have hPoisson : ∀ N, ‖P N w‖ ^ p ≤
        (∏ i : Fin d, (1 + ‖z i‖ / ρ) / (1 - ‖z i‖ / ρ)) * ‖g N‖ ^ p := fun N ↦ by
      have h1 := norm_entire_rpow_le_poisson (hP N) hp hp2 hw_mem
      rw [← norm_ofEntire_rpow p d hp2 (P N) (hP N)] at h1
      simpa only [hwi] using h1
    have hlim := le_of_tendsto_of_tendsto hpt_tend
      (hnorm_tend.const_mul _) (Eventually.of_forall hPoisson)
    refine hlim.trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦
      div_nonneg (by positivity) (sub_pos.mpr ((div_lt_one hρ0).mpr ((hzr₀ i).trans_lt hrρ))).le))
    exact polydiscRadialMean_le_norm_rpow f fun _ ↦ hρ
  have hprod_tend : Tendsto (fun ρ : ℝ ↦
        (∏ i : Fin d, (1 + ‖z i‖ / ρ) / (1 - ‖z i‖ / ρ)) * ‖f‖ ^ p)
      (𝓝[<] (1 : ℝ)) (𝓝 ((∏ i : Fin d, (1 + ‖z i‖) / (1 - ‖z i‖)) * ‖f‖ ^ p)) := by
    refine (tendsto_finsetProd _ fun i _ ↦ ?_).mul_const _
    have hdiv : Tendsto (fun ρ : ℝ ↦ ‖z i‖ / ρ) (𝓝[<] (1 : ℝ)) (𝓝 (‖z i‖ / 1)) :=
      tendsto_const_nhds.div (continuous_id.tendsto 1 |>.mono_left nhdsWithin_le_nhds) one_ne_zero
    rw [div_one] at hdiv
    have hne : 1 - ‖z i‖ ≠ 0 := (sub_pos.mpr (mem_unitPolydisc_iff.mp hz i)).ne'
    exact (tendsto_const_nhds.add hdiv).div (tendsto_const_nhds.sub hdiv) hne
  refine ge_of_tendsto hprod_tend ?_
  filter_upwards [Ioo_mem_nhdsLT hr₀1] with ρ hρ
  exact hstep ρ hρ.1 hρ.2

/-- Uniform pointwise bound on a closed subpolydisc `{z | ∀ i, ‖z i‖ ≤ s}` (`0 ≤ s < 1`). -/
theorem norm_apply_le_of_le {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp2 : p ≤ 2)
    (f : PolydiscHardy p d) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {z : Fin d → ℂ} (hz : ∀ i, ‖z i‖ ≤ s) :
    ‖f z‖ ≤ (((1 + s) / (1 - s)) ^ d) ^ (1 / p) * ‖f‖ := by
  have hp : 0 < p := Fact.out
  have hz_mem : z ∈ unitPolydisc d := mem_unitPolydisc_iff.mpr fun i ↦ (hz i).trans_lt hs1
  have h1 := norm_apply_rpow_le_poisson hp2 f hz_mem
  have hprod : (∏ i : Fin d, (1 + ‖z i‖) / (1 - ‖z i‖)) ≤ ((1 + s) / (1 - s)) ^ d := by
    calc (∏ i : Fin d, (1 + ‖z i‖) / (1 - ‖z i‖))
        ≤ ∏ _i : Fin d, ((1 + s) / (1 - s)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (by linarith [_root_.norm_nonneg (z i)])
            (sub_pos.mpr ((hz i).trans_lt hs1)).le) fun i _ ↦
            div_le_div₀ (by linarith) (by linarith [hz i]) (sub_pos.mpr hs1) (by linarith [hz i])
      _ = ((1 + s) / (1 - s)) ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ‖f z‖ ^ p ≤ ((1 + s) / (1 - s)) ^ d * ‖f‖ ^ p :=
    h1.trans (mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (norm_nonneg f) p))
  have hfac_nn : 0 ≤ ((1 + s) / (1 - s)) ^ d :=
    pow_nonneg (div_nonneg (by linarith) (sub_pos.mpr hs1).le) d
  calc ‖f z‖ = (‖f z‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (_root_.norm_nonneg (f z)), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (((1 + s) / (1 - s)) ^ d * ‖f‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (_root_.norm_nonneg (f z)) p) h2 (by positivity)
    _ = (((1 + s) / (1 - s)) ^ d) ^ (1 / p) * ‖f‖ := by
        rw [Real.mul_rpow hfac_nn (Real.rpow_nonneg (norm_nonneg f) p),
          ← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma norm_taylorCoeffFun_le {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp2 : p ≤ 2)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (α : Fin d → ℕ) (f : PolydiscHardy p d) :
    ‖taylorCoeffFun s α f‖ ≤
      (s⁻¹ ^ ∑ i : Fin d, α i) * (((1 + s) / (1 - s)) ^ d) ^ (1 / p) * ‖f‖ := by
  rw [taylorCoeffFun_def]
  have hcont_f : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
      f (polydiscRadialPoint (fun _ ↦ s) θ) :=
    f.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
      (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨hs0.le, hs1⟩)
  have hcont_w : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
      ∏ i : Fin d, ((s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i :=
    continuous_finsetProd _ fun i _ ↦
      ((continuous_const.mul
        ((fourier (T := 1) (1 : ℤ)).continuous.comp (continuous_apply i))).inv₀
        fun θ ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0.ne')
          (fourier_one_ne_zero _)).pow (α i)
  have hpt : ∀ θ : Fin d → AddCircle (1 : ℝ),
      ‖(∏ i : Fin d, ((s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
          f (polydiscRadialPoint (fun _ ↦ s) θ)‖ ≤
        (s⁻¹ ^ ∑ i : Fin d, α i) * (((1 + s) / (1 - s)) ^ d) ^ (1 / p) * ‖f‖ := fun θ ↦ by
    rw [norm_mul, norm_prod]
    have hprod : (∏ i : Fin d, ‖((s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i‖) =
        s⁻¹ ^ ∑ i : Fin d, α i := by
      have hfac : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          ‖((s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i‖ = s⁻¹ ^ α i := fun i _ ↦ by
        rw [norm_pow, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hs0.le, norm_fourier_one, mul_one]
      rw [Finset.prod_congr rfl hfac, Finset.prod_pow_eq_pow_sum]
    rw [hprod, mul_assoc]
    refine mul_le_mul_of_nonneg_left (norm_apply_le_of_le hp2 f hs0.le hs1 fun i ↦ ?_)
      (pow_nonneg (inv_nonneg.mpr hs0.le) _)
    rw [norm_polydiscRadialPoint_apply, abs_of_nonneg hs0.le]
  calc ‖∫ θ, (∏ i : Fin d, ((s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
          f (polydiscRadialPoint (fun _ ↦ s) θ) ∂(polydiscTorusMeasure d)‖
      ≤ ∫ θ, ‖(∏ i : Fin d, ((s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
          f (polydiscRadialPoint (fun _ ↦ s) θ)‖ ∂(polydiscTorusMeasure d) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _θ, ((s⁻¹ ^ ∑ i : Fin d, α i) * (((1 + s) / (1 - s)) ^ d) ^ (1 / p) * ‖f‖)
          ∂(polydiscTorusMeasure d) :=
        integral_mono (integrable_of_continuous_polydiscTorus (hcont_w.mul hcont_f).norm)
          (integrable_const _) hpt
    _ = (s⁻¹ ^ ∑ i : Fin d, α i) * (((1 + s) / (1 - s)) ^ d) ^ (1 / p) * ‖f‖ := by
        rw [integral_const, probReal_univ, one_smul]

/-- The continuous `ℂ`-linear Taylor coefficient functional at multi-index `α` on
`PolydiscHardy p d` (`0 < p ≤ 2`). -/
def taylorCoeff (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp2 : p ≤ 2) (α : Fin d → ℕ) :
    PolydiscHardy p d →L[ℂ] ℂ where
  toFun := fun f ↦ taylorCoeffFun (1 / 2) α f
  map_add' := fun f g ↦ by
    have hcont : ∀ h : PolydiscHardy p d, Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
        (∏ i : Fin d, (((1 / 2 : ℝ) : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
          h (polydiscRadialPoint (fun _ ↦ (1 / 2 : ℝ)) θ) := fun h ↦ by
      refine (continuous_finsetProd _ fun i _ ↦ ?_).mul
        (h.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
          (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨by norm_num, by norm_num⟩))
      exact ((continuous_const.mul
        ((fourier (T := 1) (1 : ℤ)).continuous.comp (continuous_apply i))).inv₀
        fun θ ↦ mul_ne_zero (by norm_num) (fourier_one_ne_zero _)).pow (α i)
    simp only [taylorCoeffFun_def, add_apply, mul_add]
    exact integral_add (integrable_of_continuous_polydiscTorus (hcont f))
      (integrable_of_continuous_polydiscTorus (hcont g))
  map_smul' := fun c f ↦ by
    simp only [RingHom.id_apply, smul_eq_mul, taylorCoeffFun_def, smul_apply]
    have hrew : (fun θ : Fin d → AddCircle (1 : ℝ) ↦
          (∏ i : Fin d, (((1 / 2 : ℝ) : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
            (c * f (polydiscRadialPoint (fun _ ↦ (1 / 2 : ℝ)) θ))) =
        fun θ ↦ c * ((∏ i : Fin d,
            (((1 / 2 : ℝ) : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
          f (polydiscRadialPoint (fun _ ↦ (1 / 2 : ℝ)) θ)) := funext fun _ ↦ by ring
    rw [hrew, integral_const_mul]
  cont := by
    rw [continuous_iff_continuousAt]
    intro f₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    set C : ℝ := ((1 / 2 : ℝ)⁻¹ ^ ∑ i : Fin d, α i) *
      (((1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) ^ d) ^ (1 / p) + 1 with hC_def
    have hC_pos : 0 < C := by positivity
    refine Filter.mem_of_superset ((nhds_hasBasis f₀).mem_of_mem (div_pos hε hC_pos)) fun f hf ↦ ?_
    change ‖f₀ - f‖ < ε / C at hf
    have hsub : taylorCoeffFun (1 / 2) α f - taylorCoeffFun (1 / 2) α f₀ =
        -taylorCoeffFun (1 / 2) α (f₀ - f) := by
      have hcont : ∀ h : PolydiscHardy p d, Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
          (∏ i : Fin d, (((1 / 2 : ℝ) : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
            h (polydiscRadialPoint (fun _ ↦ (1 / 2 : ℝ)) θ) := fun h ↦ by
        refine (continuous_finsetProd _ fun i _ ↦ ?_).mul
          (h.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
            (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨by norm_num, by norm_num⟩))
        exact ((continuous_const.mul
          ((fourier (T := 1) (1 : ℤ)).continuous.comp (continuous_apply i))).inv₀
          fun θ ↦ mul_ne_zero (by norm_num) (fourier_one_ne_zero _)).pow (α i)
      rw [taylorCoeffFun_def, taylorCoeffFun_def, taylorCoeffFun_def]
      have hdiff : (fun θ : Fin d → AddCircle (1 : ℝ) ↦
            (∏ i : Fin d, (((1 / 2 : ℝ) : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
              (⇑f₀ - ⇑f) (polydiscRadialPoint (fun _ ↦ (1 / 2 : ℝ)) θ)) =
          fun θ ↦
            (∏ i : Fin d, (((1 / 2 : ℝ) : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
              f₀ (polydiscRadialPoint (fun _ ↦ (1 / 2 : ℝ)) θ) -
            (∏ i : Fin d, (((1 / 2 : ℝ) : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
              f (polydiscRadialPoint (fun _ ↦ (1 / 2 : ℝ)) θ) := by
        ext θ; simp only [Pi.sub_apply, mul_sub]
      rw [hdiff, integral_sub (integrable_of_continuous_polydiscTorus (hcont f₀))
        (integrable_of_continuous_polydiscTorus (hcont f)), neg_sub]
    change dist (taylorCoeffFun (1 / 2) α f) (taylorCoeffFun (1 / 2) α f₀) < ε
    rw [dist_eq_norm, hsub, _root_.norm_neg]
    have hbd := norm_taylorCoeffFun_le hp2 (s := 1 / 2) (by norm_num) (by norm_num) α (f₀ - f)
    have hleC : (((1 / 2 : ℝ)⁻¹ ^ ∑ i : Fin d, α i) *
        (((1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) ^ d) ^ (1 / p)) ≤ C := by linarith [hC_def]
    calc ‖taylorCoeffFun (1 / 2) α (f₀ - f)‖
        ≤ C * ‖f₀ - f‖ := hbd.trans (mul_le_mul_of_nonneg_right hleC (norm_nonneg _))
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hf hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private lemma integral_unitCircle_zpow (n : ℤ) :
    ∫ t in (0 : ℝ)..1, (HardyMaximal.unitCircle t) ^ n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right hn]
    have hrew : (fun t : ℝ ↦ (HardyMaximal.unitCircle t) ^ n) =
        fun t : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (t : ℂ)) := by
      ext t
      rw [unitCircle_eq_exp, ← Complex.exp_int_mul]
      congr 1; ring
    rw [hrew]
    have hc : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hn)
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one]
      have hcomm : 2 * Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        ring
      rw [hcomm]; exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

private lemma integral_polydiscTorusMeasure_prod {d : ℕ}
    (g : Fin d → AddCircle (1 : ℝ) → ℂ) (hg : ∀ i, Continuous (g i)) :
    ∫ θ, (∏ i : Fin d, g i (θ i)) ∂(polydiscTorusMeasure d) =
      ∏ i : Fin d, ∫ t in (0 : ℝ)..1, g i (t : AddCircle (1 : ℝ)) := by
  induction d with
  | zero => rw [integral_polydiscTorusMeasure_zero, Fintype.prod_empty, Fintype.prod_empty]
  | succ d ih =>
    have hcont : Continuous fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦ ∏ i, g i (θ i) :=
      continuous_finsetProd _ fun i _ ↦ (hg i).comp (continuous_apply i)
    rw [integral_polydiscTorusMeasure_succ (integrable_of_continuous_polydiscTorus hcont),
      Fin.prod_univ_succ]
    have hinner : ∀ t : ℝ,
        (∫ θ', (∏ i : Fin (d + 1),
              g i (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) (t : AddCircle (1 : ℝ)) θ' i))
            ∂(polydiscTorusMeasure d)) =
          g 0 (t : AddCircle (1 : ℝ)) *
            ∏ j : Fin d, ∫ u in (0 : ℝ)..1, g j.succ (u : AddCircle (1 : ℝ)) := fun t ↦ by
      have hrew : (fun θ' : Fin d → AddCircle (1 : ℝ) ↦
            ∏ i : Fin (d + 1),
              g i (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) (t : AddCircle (1 : ℝ)) θ' i)) =
          fun θ' ↦ g 0 (t : AddCircle (1 : ℝ)) * ∏ j : Fin d, g j.succ (θ' j) := by
        ext θ'
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hrew, integral_const_mul, ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ)]
    rw [intervalIntegral.integral_congr fun t _ ↦ hinner t, intervalIntegral.integral_mul_const]

/-- Orthogonality of `taylorCoeffFun` on monomials for any positive radius `s > 0`. -/
theorem taylorCoeffFun_monomial {d : ℕ} {s : ℝ} (hs0 : 0 < s) (α β : Fin d → ℕ) :
    taylorCoeffFun s α (fun z ↦ ∏ i : Fin d, z i ^ β i) = if α = β then 1 else 0 := by
  rw [taylorCoeffFun_def]
  have hrew : (fun θ : Fin d → AddCircle (1 : ℝ) ↦
        (∏ i : Fin d, ((s : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
          ∏ i : Fin d, polydiscRadialPoint (fun _ ↦ s) θ i ^ β i) =
      fun θ ↦ ∏ i : Fin d,
        (((s : ℂ)⁻¹ ^ α i * (s : ℂ) ^ β i) *
          ((fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i * (fourier (T := 1) (1 : ℤ) (θ i)) ^ β i)) := by
    ext θ; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [polydiscRadialPoint_apply, mul_inv, mul_pow, mul_pow]
    ring
  rw [hrew]
  have hcont : ∀ i : Fin d, Continuous fun u : AddCircle (1 : ℝ) ↦
      ((s : ℂ)⁻¹ ^ α i * (s : ℂ) ^ β i) *
        ((fourier (T := 1) (1 : ℤ) u)⁻¹ ^ α i * (fourier (T := 1) (1 : ℤ) u) ^ β i) := fun i ↦
    continuous_const.mul
      ((((fourier (T := 1) (1 : ℤ)).continuous.inv₀ fourier_one_ne_zero).pow (α i)).mul
        ((fourier (T := 1) (1 : ℤ)).continuous.pow (β i)))
  rw [integral_polydiscTorusMeasure_prod _ hcont]
  have hfac : ∀ i : Fin d,
      (∫ t in (0 : ℝ)..1, ((s : ℂ)⁻¹ ^ α i * (s : ℂ) ^ β i) *
          ((fourier (T := 1) (1 : ℤ) (t : AddCircle (1 : ℝ)))⁻¹ ^ α i *
            (fourier (T := 1) (1 : ℤ) (t : AddCircle (1 : ℝ))) ^ β i)) =
        if α i = β i then 1 else 0 := fun i ↦ by
    rw [intervalIntegral.integral_const_mul]
    have hu : (∫ t in (0 : ℝ)..1,
          ((fourier (T := 1) (1 : ℤ) (t : AddCircle (1 : ℝ)))⁻¹ ^ α i *
            (fourier (T := 1) (1 : ℤ) (t : AddCircle (1 : ℝ))) ^ β i)) =
        if (β i : ℤ) - (α i : ℤ) = 0 then 1 else 0 := by
      have hzpow : (fun t : ℝ ↦
            (fourier (T := 1) (1 : ℤ) (t : AddCircle (1 : ℝ)))⁻¹ ^ α i *
              (fourier (T := 1) (1 : ℤ) (t : AddCircle (1 : ℝ))) ^ β i) =
          fun t : ℝ ↦ (HardyMaximal.unitCircle t) ^ ((β i : ℤ) - (α i : ℤ)) := by
        ext t
        rw [fourier_one_coe_eq_unitCircle]
        have hne : HardyMaximal.unitCircle t ≠ 0 := by
          rw [← fourier_one_coe_eq_unitCircle]; exact fourier_one_ne_zero _
        rw [zpow_sub₀ hne, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv, mul_comm]
      rw [hzpow]
      exact integral_unitCircle_zpow _
    rw [hu]
    by_cases h : α i = β i
    · rw [h, sub_self, ite_eq_left rfl, ite_eq_left rfl, mul_one, ← mul_pow,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs0.ne'), one_pow]
    · have hne : (β i : ℤ) - (α i : ℤ) ≠ 0 := by omega
      rw [ite_eq_right hne, ite_eq_right h, mul_zero]
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i]
  by_cases h : α = β
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin d, α i ≠ β i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Radius independence of `taylorCoeffFun`: for any holomorphic `f` on `unitPolydisc d`,
`taylorCoeffFun s α f` is independent of `s ∈ (0, 1)`. -/
theorem taylorCoeffFun_radius_indep {d : ℕ} {s₁ s₂ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁1 : s₁ < 1) (hs₂0 : 0 < s₂) (hs₂1 : s₂ < 1)
    (α : Fin d → ℕ) {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc d)) :
    taylorCoeffFun s₁ α f = taylorCoeffFun s₂ α f := by
  have hlt : ∀ {r s : ℝ}, 0 < r → r < s → s < 1 →
      taylorCoeffFun r α f = taylorCoeffFun s α f := fun {r s} hr0 hrs hs1 ↦ by
    obtain ⟨C, hC0, hC⟩ := norm_sub_taylorPoly_le hr0.le hrs hs1 hf
    have hpoly : ∀ N : ℕ, (∀ i, α i < N) →
        taylorCoeffFun r α (taylorPoly s N f) = taylorCoeffFun s α f := fun N hN ↦ by
      rw [taylorCoeffFun_def]
      simp_rw [taylorPoly_def, Finset.mul_sum]
      have hint : ∀ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N),
          Integrable (fun θ : Fin d → AddCircle (1 : ℝ) ↦
            (∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
              (taylorCoeffFun s β f * ∏ i : Fin d, polydiscRadialPoint (fun _ ↦ r) θ i ^ β i))
            (polydiscTorusMeasure d) := fun β _ ↦ by
        refine integrable_of_continuous_polydiscTorus ?_
        have hcw : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
            ∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i :=
          continuous_finsetProd _ fun i _ ↦
            ((continuous_const.mul
              ((fourier (T := 1) (1 : ℤ)).continuous.comp (continuous_apply i))).inv₀
              fun θ ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne')
                (fourier_one_ne_zero _)).pow (α i)
        have hcp : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
            ∏ i : Fin d, polydiscRadialPoint (fun _ ↦ r) θ i ^ β i :=
          continuous_finsetProd _ fun i _ ↦
            (((continuous_apply i).comp (continuous_polydiscRadialPoint _)).pow (β i))
        exact hcw.mul (continuous_const.mul hcp)
      rw [integral_finsetSum _ hint]
      have hterm : ∀ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N),
          (∫ θ, (∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
              (taylorCoeffFun s β f * ∏ i : Fin d, polydiscRadialPoint (fun _ ↦ r) θ i ^ β i)
              ∂(polydiscTorusMeasure d)) =
            if α = β then taylorCoeffFun s β f else 0 := fun β _ ↦ by
        have hpull : (fun θ : Fin d → AddCircle (1 : ℝ) ↦
              (∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
                (taylorCoeffFun s β f * ∏ i : Fin d, polydiscRadialPoint (fun _ ↦ r) θ i ^ β i)) =
            fun θ ↦ taylorCoeffFun s β f *
              ((∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
                ∏ i : Fin d, polydiscRadialPoint (fun _ ↦ r) θ i ^ β i) :=
          funext fun _ ↦ by ring
        rw [hpull, integral_const_mul]
        change taylorCoeffFun s β f * taylorCoeffFun r α (fun z ↦ ∏ i, z i ^ β i) = _
        rw [taylorCoeffFun_monomial hr0 α β]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm]
      have hmem : α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N) :=
        Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hN i)
      simp [hmem]
    have hdiff : Tendsto
        (fun N : ℕ ↦ ‖taylorCoeffFun r α f - taylorCoeffFun r α (taylorPoly s N f)‖)
        atTop (𝓝 0) := by
      have hzero : Tendsto (fun N : ℕ ↦ (r⁻¹ ^ ∑ i : Fin d, α i) * (C * (r / s) ^ N))
          atTop (𝓝 0) := by
        simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg hr0.le (hr0.trans hrs).le)
          ((div_lt_one (hr0.trans hrs)).mpr hrs)).const_mul C).const_mul (r⁻¹ ^ ∑ i : Fin d, α i)
      refine squeeze_zero (fun _ ↦ _root_.norm_nonneg _) (fun N ↦ ?_) hzero
      rw [taylorCoeffFun_def, taylorCoeffFun_def]
      have hcw : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
          ∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i :=
        continuous_finsetProd _ fun i _ ↦
          ((continuous_const.mul
            ((fourier (T := 1) (1 : ℤ)).continuous.comp (continuous_apply i))).inv₀
            fun θ ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne')
              (fourier_one_ne_zero _)).pow (α i)
      have hcf : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
          f (polydiscRadialPoint (fun _ ↦ r) θ) :=
        hf.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
          (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨hr0.le, hrs.trans hs1⟩)
      have hcp : Continuous fun θ : Fin d → AddCircle (1 : ℝ) ↦
          taylorPoly s N f (polydiscRadialPoint (fun _ ↦ r) θ) :=
        (differentiable_taylorPoly s N f).continuous.comp (continuous_polydiscRadialPoint _)
      have hint_f : Integrable
          (fun θ : Fin d → AddCircle (1 : ℝ) ↦
            (∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
              f (polydiscRadialPoint (fun _ ↦ r) θ))
          (polydiscTorusMeasure d) :=
        integrable_of_continuous_polydiscTorus (hcw.mul hcf)
      have hint_p : Integrable
          (fun θ : Fin d → AddCircle (1 : ℝ) ↦
            (∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
              taylorPoly s N f (polydiscRadialPoint (fun _ ↦ r) θ))
          (polydiscTorusMeasure d) :=
        integrable_of_continuous_polydiscTorus (hcw.mul hcp)
      rw [← integral_sub hint_f hint_p]
      have hpt : ∀ θ : Fin d → AddCircle (1 : ℝ),
          ‖(∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
              f (polydiscRadialPoint (fun _ ↦ r) θ) -
            (∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
              taylorPoly s N f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ≤
            (r⁻¹ ^ ∑ i : Fin d, α i) * (C * (r / s) ^ N) := fun θ ↦ by
        rw [← mul_sub, norm_mul, norm_prod]
        have hprod : (∏ i : Fin d, ‖((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i‖) =
            r⁻¹ ^ ∑ i : Fin d, α i := by
          have hfac : ∀ i ∈ (Finset.univ : Finset (Fin d)),
              ‖((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i‖ = r⁻¹ ^ α i := fun i _ ↦ by
            rw [norm_pow, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hr0.le, norm_fourier_one, mul_one]
          rw [Finset.prod_congr rfl hfac, Finset.prod_pow_eq_pow_sum]
        rw [hprod]
        exact mul_le_mul_of_nonneg_left (hC N _ fun i ↦ by
          rw [norm_polydiscRadialPoint_apply, abs_of_nonneg hr0.le])
          (pow_nonneg (inv_nonneg.mpr hr0.le) _)
      calc ‖∫ θ, ((∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
              f (polydiscRadialPoint (fun _ ↦ r) θ) -
            (∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
              taylorPoly s N f (polydiscRadialPoint (fun _ ↦ r) θ))
            ∂(polydiscTorusMeasure d)‖
          ≤ ∫ θ, ‖(∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
              f (polydiscRadialPoint (fun _ ↦ r) θ) -
            (∏ i : Fin d, ((r : ℂ) * fourier (T := 1) (1 : ℤ) (θ i))⁻¹ ^ α i) *
              taylorPoly s N f (polydiscRadialPoint (fun _ ↦ r) θ)‖
            ∂(polydiscTorusMeasure d) := norm_integral_le_integral_norm _
        _ ≤ ∫ _θ, ((r⁻¹ ^ ∑ i : Fin d, α i) * (C * (r / s) ^ N)) ∂(polydiscTorusMeasure d) :=
            integral_mono (integrable_of_continuous_polydiscTorus
              ((hcw.mul hcf).sub (hcw.mul hcp)).norm) (integrable_const _) hpt
        _ = (r⁻¹ ^ ∑ i : Fin d, α i) * (C * (r / s) ^ N) := by
            rw [integral_const, probReal_univ, one_smul]
    set N₀ : ℕ := (Finset.univ.sup α) + 1
    have hconst : ∀ᶠ N in atTop,
        ‖taylorCoeffFun r α f - taylorCoeffFun r α (taylorPoly s N f)‖ =
          ‖taylorCoeffFun r α f - taylorCoeffFun s α f‖ := by
      filter_upwards [eventually_ge_atTop N₀] with N hN
      rw [hpoly N fun i ↦ lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) (by omega)]
    have hzero_eq : ‖taylorCoeffFun r α f - taylorCoeffFun s α f‖ = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)) hdiff
    exact sub_eq_zero.mp (_root_.norm_eq_zero.mp hzero_eq)
  set r : ℝ := min s₁ s₂ / 2 with hr_def
  have hr0 : 0 < r := by linarith [hr_def, lt_min hs₁0 hs₂0]
  have hrs₁ : r < s₁ := by linarith [hr_def, min_le_left s₁ s₂, lt_min hs₁0 hs₂0]
  have hrs₂ : r < s₂ := by linarith [hr_def, min_le_right s₁ s₂, lt_min hs₁0 hs₂0]
  exact (hlt hr0 hrs₁ hs₁1).symm.trans (hlt hr0 hrs₂ hs₂1)

/-- `taylorCoeff p d hp2 α f` equals `taylorCoeffFun s α f` for every `0 < s < 1`. -/
theorem taylorCoeff_eq_fun {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp2 : p ≤ 2) (α : Fin d → ℕ)
    (f : PolydiscHardy p d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    taylorCoeff p d hp2 α f = taylorCoeffFun s α f :=
  taylorCoeffFun_radius_indep (by norm_num) (by norm_num) hs0 hs1 α f.differentiableOn

/-- Scaling of Taylor coefficients under radial dilation (`0 < ρ < 1`). -/
theorem taylorCoeff_dilate {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp2 : p ≤ 2) (α : Fin d → ℕ)
    (f : PolydiscHardy p d) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    taylorCoeff p d hp2 α (dilate f ⟨hρ0.le, hρ1⟩) =
      ((ρ : ℂ) ^ ∑ i : Fin d, α i) * taylorCoeff p d hp2 α f := by
  have hs0 : 0 < ρ / 2 := by linarith
  have hs1 : ρ / 2 < 1 := by linarith
  rw [taylorCoeff_eq_fun hp2 α (dilate f ⟨hρ0.le, hρ1⟩) (s := 1 / 2) (by norm_num) (by norm_num),
    taylorCoeff_eq_fun hp2 α f hs0 hs1, taylorCoeffFun_def, taylorCoeffFun_def,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  have hmem : polydiscRadialPoint (fun _ ↦ (1 / 2 : ℝ)) θ ∈ unitPolydisc d :=
    polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨by norm_num, by norm_num⟩) θ
  rw [dilate_apply_of_mem f ⟨hρ0.le, hρ1⟩ hmem]
  have hpt : (fun i : Fin d ↦ (ρ : ℂ) * polydiscRadialPoint (fun _ ↦ (1 / 2 : ℝ)) θ i) =
      polydiscRadialPoint (fun _ ↦ ρ / 2) θ := by
    ext i; simp [polydiscRadialPoint_apply, div_eq_mul_inv]; ring
  rw [hpt, ← mul_assoc]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← mul_pow]
  congr 1
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hfC : fourier (T := 1) (1 : ℤ) (θ i) ≠ 0 := fourier_one_ne_zero _
  push_cast
  field_simp [hρC, hfC]

/-- Monomial biorthogonality of `taylorCoeff` on `ofEntire`. -/
theorem taylorCoeff_ofEntire_monomial {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp2 : p ≤ 2)
    (α β : Fin d → ℕ)
    (hβ : Differentiable ℂ (fun z : Fin d → ℂ ↦ ∏ i : Fin d, z i ^ β i)) :
    taylorCoeff p d hp2 α (ofEntire p d hp2 (fun z ↦ ∏ i : Fin d, z i ^ β i) hβ) =
      if α = β then 1 else 0 := by
  rw [taylorCoeff_eq_fun hp2 α _ (s := 1 / 2) (by norm_num) (by norm_num),
    ← taylorCoeffFun_monomial (s := 1 / 2) (by norm_num) α β, taylorCoeffFun_def,
    taylorCoeffFun_def]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [ofEntire_apply_of_mem _ _ _ _ _
    (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨by norm_num, by norm_num⟩) θ)]

/-- Uniqueness of Taylor coefficients on `PolydiscHardy p d` (`0 < p ≤ 2`). -/
theorem eq_zero_of_taylorCoeff_eq_zero {p : ℝ} {d : ℕ} [Fact (0 < p)] (hp2 : p ≤ 2)
    {f : PolydiscHardy p d} (h : ∀ α : Fin d → ℕ, taylorCoeff p d hp2 α f = 0) : f = 0 := by
  ext z hz
  rw [zero_apply]
  have hrad : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i : Fin d, ‖z i‖ ≤ ρ := by
    by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ ‖z i‖) hne
      exact ⟨‖z i₀‖, _root_.norm_nonneg _, mem_unitPolydisc_iff.mp hz i₀,
        fun i ↦ hi₀ i (Finset.mem_univ i)⟩
    · refine ⟨0, le_rfl, zero_lt_one, fun i ↦ False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩
  obtain ⟨ρ, hρ0, hρ1, hzρ⟩ := hrad
  set s : ℝ := (ρ + 1) / 2 with hs_def
  have hρs : ρ < s := by linarith [hs_def]
  have hs0 : 0 < s := by linarith [hs_def]
  have hs1 : s < 1 := by linarith [hs_def]
  obtain ⟨C, hC0, hC⟩ := norm_sub_taylorPoly_le hρ0 hρs hs1 f.differentiableOn
  have hpoly_zero : ∀ N : ℕ, taylorPoly s N f z = 0 := fun N ↦ by
    rw [taylorPoly_def]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [← taylorCoeff_eq_fun hp2 α f hs0 hs1, h α, zero_mul]
  have hle : ∀ N : ℕ, ‖f z‖ ≤ C * (ρ / s) ^ N := fun N ↦ by
    simpa only [hpoly_zero N, sub_zero] using hC N z hzρ
  have hzero : Tendsto (fun N : ℕ ↦ C * (ρ / s) ^ N) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hρ0 hs0.le) ((div_lt_one hs0).mpr hρs)).const_mul C
  exact _root_.norm_eq_zero.mp (le_antisymm (ge_of_tendsto hzero (Eventually.of_forall hle))
    (_root_.norm_nonneg _))

end PolydiscHardy

end
