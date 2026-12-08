module

public import PaperLib.Dynamics.NonautonomousDichotomy.AdaptedNorm

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lyapunov–Perron Contraction Estimates and Fixed-Point Families

This module develops the Lyapunov–Perron contraction estimates for the forward and backward
integral operators `lpFwdOp` and `lpBwdOp`, the abstract Neumann-series fixed-point infrastructure
`lpSeries_props`, and the resulting forward and backward fixed-point solution families `fwdSol` and
`bwdSol` for small continuous operator perturbations of nonuniform exponential dichotomies on
measurable upper-set intervals $I \subseteq \mathbb{R}$.

## Main declarations

- `Dynamics.exp_neg_mul_sub_le_one`, `Dynamics.exp_neg_mul_sub_mono`,
  `Dynamics.evol_pert_exp_cancel`: elementary exponential kernel bounds and cancellation identities.
- `Dynamics.contEvolBack_apply_evol_proj_eq_zero`, `Dynamics.pert_apply_norm_le`: projection
  vanishing and pointwise norm bounds on perturbations from `adaptedDichotomyNorm`.
- `Dynamics.adaptedDichotomyNorm_setIntegral_Ioi_bwd_le`,
  `Dynamics.adaptedDichotomyNorm_setIntegral_Iio_inter_fwd_le`: adapted-norm bounds on forward
  and backward improper Bochner integrals.
- `Dynamics.lpFwdOp_cont_and_bound`, `Dynamics.lpFwdOp_linear`,
  `Dynamics.lpBwdOp_cont_and_bound`, `Dynamics.lpBwdOp_linear`: continuity, contraction, and
  linearity of the Lyapunov–Perron integral operators.
- `Dynamics.lpSeries_props`: abstract Picard-series convergence, uniqueness, and linearity.
- `Dynamics.fwdIter`, `Dynamics.fwdSol`, `Dynamics.fwdSol_props`,
  `Dynamics.bwdIter`, `Dynamics.bwdSol`, `Dynamics.bwdSol_props`: forward and backward
  Lyapunov–Perron fixed-point solution families.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace Dynamics

/-! ### Elementary exponential kernel bounds -/

private lemma intervalIntegral_exp_mul_le {a s t : ℝ} (ha : 0 < a) :
    (∫ r in s..t, Real.exp (a * r)) ≤ Real.exp (a * t) / a := by
  have hd : ∀ x ∈ uIcc s t, HasDerivAt (fun r ↦ Real.exp (a * r) / a) (Real.exp (a * x)) x :=
    fun x _ ↦ by simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ ha.ne'] using
      ((hasDerivAt_id x).const_mul a).exp.div_const a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable s t)]
  linarith [div_nonneg (Real.exp_nonneg (a * s)) ha.le]

private lemma intervalIntegral_exp_neg_mul_le {b t s : ℝ} (hb : 0 < b) :
    (∫ r in t..s, Real.exp (-b * r)) ≤ Real.exp (-b * t) / b := by
  have hd : ∀ x ∈ uIcc t s, HasDerivAt (fun r ↦ -(Real.exp (-b * r) / b)) (Real.exp (-b * x)) x :=
    fun x _ ↦ (((hasDerivAt_id x).const_mul (-b)).exp.div_const b).neg.congr_deriv
      (by simp only [id_eq, mul_one]; field_simp [hb.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable t s)]
  linarith [div_nonneg (Real.exp_nonneg (-b * s)) hb.le]

/-- Auxiliary bound $e^{-a(r - s)} \le 1$ when $0 \le a$ and $s \le r$. -/
lemma exp_neg_mul_sub_le_one {a s r : ℝ} (ha : 0 ≤ a) (hsr : s ≤ r) :
    Real.exp (-a * (r - s)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sub_nonneg.mpr hsr))

/-- Monotonicity of $e^{-(\cdot)(r - s)}$ when $s \le r$. -/
lemma exp_neg_mul_sub_mono {a b s r : ℝ} (hab : a ≤ b) (hsr : s ≤ r) :
    Real.exp (-b * (r - s)) ≤ Real.exp (-a * (r - s)) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) (sub_nonneg.mpr hsr))

/-- Cancellation helper $N e^{a + b} e^{\varepsilon r} (U c e^{-\varepsilon r}) = U N c e^a e^b$. -/
lemma evol_pert_exp_cancel {N U c a b ε r : ℝ} :
    N * Real.exp (a + b) * Real.exp (ε * r) * (U * (c * Real.exp (-ε * r))) =
      U * (N * c * Real.exp a * Real.exp b) := by
  rw [Real.exp_add, show N * (Real.exp a * Real.exp b) * Real.exp (ε * r) *
      (U * (c * Real.exp (-ε * r))) = U * (N * c * Real.exp a * Real.exp b) *
      (Real.exp (ε * r) * Real.exp (-ε * r)) by ring,
    ← Real.exp_add, show ε * r + -ε * r = 0 by ring, Real.exp_zero, mul_one]

/-! ### Lyapunov–Perron contraction estimates and fixed-point families -/

section LyapunovPerronFixedPoints

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- Backward evolution `contEvolBack T P τ t` annihilates `T t r (P r v)` for $r \le t$. -/
lemma contEvolBack_apply_evol_proj_eq_zero {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X}
    {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ} (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {τ t r : ℝ} (ht : t ∈ I) (hr : r ∈ I) (hrt : r ≤ t) (v : X) :
    contEvolBack T P τ t (T t r (P r v)) = 0 := by
  have hcomm := DFunLike.congr_fun (hdich.2.2.2.2.1 t ht r hr hrt) v
  simp only [ContinuousLinearMap.comp_apply] at hcomm; rw [hcomm]
  simpa only [ContinuousLinearMap.comp_apply, zero_apply] using
    DFunLike.congr_fun (contEvolBack_comp_proj (T := T) (P := P) (t := τ) (s := t)) _

omit [CompleteSpace X] in
/-- Pointwise norm bound on $B(r) v$ from an adapted dichotomy norm bound on $v$. -/
lemma pert_apply_norm_le {I : Set ℝ} (hI_up : IsUpperSet I) {T : ℝ → ℝ → X →L[ℝ] X}
    {B P : ℝ → X →L[ℝ] X} {ν ε N c r K E : ℝ} (hT : IsEvolutionFamilyOn I T)
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_bound : ∀ t ∈ I, ‖B t‖ ≤ c * Real.exp (-ε * |t|)) (hr : r ∈ I) (hK : 0 ≤ K) (hE : E ≤ 1)
    {v : X} (hv : adaptedDichotomyNorm I T P ν r v ≤ K * E) :
    ‖B r v‖ ≤ (c * K) * Real.exp (-ε * |r|) := by
  have hc : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (B r)).trans (hB_bound r hr)) (Real.exp_pos _)
  exact (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hB_bound r hr)
    (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left (((norm_le_adaptedDichotomyNorm hI_up hT
      hdich hr v).trans hv).trans (mul_le_of_le_one_right hK hE))
      (by positivity))).trans_eq (by ring)

private lemma adaptedDichotomyNorm_intervalIntegral_fwd_le {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c s t K γ : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (hs : s ∈ I) (hst : s ≤ t) {g : ℝ → X} (hg : ContinuousOn g (Icc s t))
    (hg_norm : ∀ r ∈ Icc s t, adaptedDichotomyNorm I T P ν r (g r) ≤ K * Real.exp (γ * r)) :
    adaptedDichotomyNorm I T P ν t (∫ r in s..t, T t r (P r (B r (g r)))) ≤
      2 * c * N * K * Real.exp (-ν * t) * ∫ r in s..t, Real.exp ((ν + γ) * r) := by
  have ht : t ∈ I := hI_up hst hs
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
    (intervalIntegrable_evol_proj_comp hI_up hT hdich hs hst
      ((hB_cont.mono fun _ (hr : _ ∈ Icc s t) ↦ hI_up hr.1 hs).clm_apply hg))
  let bound := fun r ↦ 2 * c * N * K * Real.exp (-ν * t) * Real.exp ((ν + γ) * r)
  have hbound_int : IntegrableOn bound (Ioc s t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        _).intervalIntegrable s t)
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
    ← integral_const_mul]
  refine (adaptedDichotomyNorm_integral_le ht hint hbound_int (integrable_zero _ _ _) ?_ ?_).trans
    (by simp [bound])
  · intro τ hτ; filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_mem : r ∈ I := hI_up hr.1.le hs
    have hc : 0 ≤ c :=
      nonneg_of_mul_nonneg_left ((norm_nonneg (B s)).trans (hB_bound s hs)) (Real.exp_pos _)
    have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
    have hcomm := DFunLike.congr_fun (hdich.2.2.2.2.1 t ht r hr_mem hr.2) (B r (g r))
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [hcomm, exp_dichotomy_proj_apply_proj hdich ht, ← hcomm,
      hT.comp_apply (hI_up hτ ht) ht hr_mem hr.2 hτ]
    have hfwd := le_adaptedDichotomyNorm_fwd hI_up hdich hr_mem (hr.2.trans hτ) (B r (g r))
    have hpert := (adaptedDichotomyNorm_pert_le hI_up hT hdich hB_bound hr_mem (g r)).trans
      (mul_le_mul_of_nonneg_left (hg_norm r ⟨hr.1.le, hr.2⟩) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left (hfwd.trans hpert) (Real.exp_nonneg (-ν * (t - r)))
    have hexp : Real.exp (ν * (τ - t)) = Real.exp (-ν * (t - r)) * Real.exp (ν * (τ - r)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← mul_assoc, ← hexp] at hmul
    refine hmul.trans_eq ?_
    dsimp only [bound]
    rw [show -ν * (t - r) = -ν * t + ν * r by ring,
      show (ν + γ) * r = ν * r + γ * r by ring, Real.exp_add, Real.exp_add]; ring
  · intro τ _; filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp only [Pi.zero_apply]
    rw [contEvolBack_apply_evol_proj_eq_zero hdich ht (hI_up hr.1.le hs) hr.2, norm_zero, mul_zero]

private lemma adaptedDichotomyNorm_intervalIntegral_bwd_le {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c t s K γ : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (ht : t ∈ I) (hts : t ≤ s) {g : ℝ → X} (hg : ContinuousOn g (Icc t s))
    (hg_norm : ∀ r ∈ Icc t s, adaptedDichotomyNorm I T P ν r (g r) ≤ K * Real.exp (γ * r)) :
    adaptedDichotomyNorm I T P ν t (∫ r in t..s, contEvolBack T P t r (B r (g r))) ≤
      2 * c * N * K * Real.exp (ν * t) * ∫ r in t..s, Real.exp ((γ - ν) * r) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hts).mp
    (intervalIntegrable_contEvolBack_comp hI_up hT hdich ht hts
      ((hB_cont.mono fun _ (hr : _ ∈ Icc t s) ↦ hI_up hr.1 ht).clm_apply hg))
  let bound := fun r ↦ 2 * c * N * K * Real.exp (ν * t) * Real.exp ((γ - ν) * r)
  have hbound_int : IntegrableOn bound (Ioc t s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hts).mp
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        _).intervalIntegrable t s)
  rw [intervalIntegral.integral_of_le hts, intervalIntegral.integral_of_le hts,
    ← integral_const_mul]
  refine (adaptedDichotomyNorm_integral_le ht hint (integrable_zero _ _ _) hbound_int ?_ ?_).trans
    (by simp [bound])
  · intro τ _; filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
    simp only [Pi.zero_apply]
    rw [proj_apply_contEvolBack, map_zero, norm_zero, mul_zero]
  · intro τ hτ; filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_mem : r ∈ I := hI_up hr.1.le ht
    have hc : 0 ≤ c :=
      nonneg_of_mul_nonneg_left ((norm_nonneg (B t)).trans (hB_bound t ht)) (Real.exp_pos _)
    have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
    have hcomp : contEvolBack T P τ t (contEvolBack T P t r (B r (g r))) =
        contEvolBack T P τ r (B r (g r)) := by
      simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun
        (contEvolBack_comp (hT.comp hr_mem ht hτ.1 hτ.2 hr.1.le) (hdich.2.2.2.1 t ht)
          (hdich.2.2.2.1 r hr_mem) (hdich.2.2.2.2.2.1 t ht τ hτ.1 hτ.2)
          (hdich.2.2.2.2.2.1 r hr_mem t ht hr.1.le)) (B r (g r))
    rw [hcomp]
    have hbwd :=
      le_adaptedDichotomyNorm_bwd hI_up hdich hr_mem hτ.1 (hτ.2.trans hr.1.le) (B r (g r))
    have hpert := (adaptedDichotomyNorm_pert_le hI_up hT hdich hB_bound hr_mem (g r)).trans
      (mul_le_mul_of_nonneg_left (hg_norm r ⟨hr.1.le, hr.2⟩) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left (hbwd.trans hpert) (Real.exp_nonneg (-ν * (r - t)))
    have hexp : Real.exp (ν * (t - τ)) = Real.exp (-ν * (r - t)) * Real.exp (ν * (r - τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← mul_assoc, ← hexp] at hmul
    refine hmul.trans_eq ?_
    dsimp only [bound]
    rw [show -ν * (r - t) = ν * t + -ν * r by ring, show (γ - ν) * r = γ * r + -ν * r by ring,
      Real.exp_add, Real.exp_add]; ring

/-- Integral estimate on $(t, \infty)$ for the backward component of `lpFwdOp`. -/
lemma adaptedDichotomyNorm_setIntegral_Ioi_bwd_le {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c s t K α : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (ht : t ∈ I) (hK : 0 ≤ K) (hα : 0 < α) {g : ℝ → X} (hg : ContinuousOn g (Ici t))
    (hg_norm : ∀ r ≥ t, adaptedDichotomyNorm I T P ν r (g r) ≤ K * Real.exp (-α * (r - s))) :
    adaptedDichotomyNorm I T P ν t (∫ r in Ioi t, contEvolBack T P t r (B r (g r))) ≤
      (2 * c * N / (ν + α)) * K * Real.exp (-α * (t - s)) := by
  have hc : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (B t)).trans (hB_bound t ht)) (Real.exp_pos _)
  have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
  have hBg := (hB_cont.mono fun _ (hr : _ ∈ Ici t) ↦ hI_up hr ht).clm_apply hg
  have hBg_bd : ∀ r ≥ t,
      ‖B r (g r)‖ ≤ (c * (K * Real.exp (-α * (t - s)))) * Real.exp (-ε * |r|) := fun r hr ↦
    pert_apply_norm_le hI_up hT hdich hB_bound (hI_up hr ht) (by positivity) le_rfl
      (by
        have hexp : Real.exp (-α * (r - s)) ≤ Real.exp (-α * (t - s)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        simpa only [mul_one] using (hg_norm r hr).trans (mul_le_mul_of_nonneg_left hexp hK))
  let bound := fun r ↦ 2 * c * N * K * Real.exp (ν * t + α * s) * Real.exp (-(ν + α) * r)
  have hνα_pos : 0 < ν + α := by linarith [hdich.1]
  have hle := adaptedDichotomyNorm_integral_le (T := T) (P := P) (ν := ν)
    (g₁ := fun _ ↦ 0) (g₂ := bound) ht
    (integrableOn_Ioi_contEvolBack_comp hI_up hT hdich ht hBg hBg_bd)
    (integrable_zero _ _ _) ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hνα_pos) t).const_mul _)
    (fun _ _ ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      rw [proj_apply_contEvolBack, map_zero, norm_zero, mul_zero])
    (fun τ hτ ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_mem : r ∈ I := hI_up hr.le ht
      have hcomp : contEvolBack T P τ t (contEvolBack T P t r (B r (g r))) =
          contEvolBack T P τ r (B r (g r)) := by
        simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun
          (contEvolBack_comp (hT.comp hr_mem ht hτ.1 hτ.2 hr.le) (hdich.2.2.2.1 t ht)
            (hdich.2.2.2.1 r hr_mem) (hdich.2.2.2.2.2.1 t ht τ hτ.1 hτ.2)
            (hdich.2.2.2.2.2.1 r hr_mem t ht hr.le)) (B r (g r))
      rw [hcomp]
      have hbwd :=
        le_adaptedDichotomyNorm_bwd hI_up hdich hr_mem hτ.1 (hτ.2.trans hr.le) (B r (g r))
      have hpert := (adaptedDichotomyNorm_pert_le hI_up hT hdich hB_bound hr_mem (g r)).trans
        (mul_le_mul_of_nonneg_left (hg_norm r hr.le) (by positivity))
      have hmul := mul_le_mul_of_nonneg_left (hbwd.trans hpert) (Real.exp_nonneg (-ν * (r - t)))
      have hexp : Real.exp (ν * (t - τ)) = Real.exp (-ν * (r - t)) * Real.exp (ν * (r - τ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← mul_assoc, ← hexp] at hmul
      refine hmul.trans_eq ?_
      dsimp only [bound]; rw [show -ν * (r - t) = ν * t + -ν * r by ring,
        show -α * (r - s) = α * s + -α * r by ring, show -(ν + α) * r = -ν * r + -α * r by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring)
  rw [integral_zero, zero_add] at hle; refine hle.trans_eq ?_
  dsimp only [bound]; rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hνα_pos) t,
    show 2 * c * N * K * Real.exp (ν * t + α * s) * (-Real.exp (-(ν + α) * t) / -(ν + α)) =
      2 * c * N * K * (Real.exp (ν * t + α * s) * (-Real.exp (-(ν + α) * t) / -(ν + α))) by ring,
    neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add,
    show ν * t + α * s + -(ν + α) * t = -α * (t - s) by ring]; ring

/-- Integral estimate on $I \cap (-\infty, t)$ for the forward component of `lpBwdOp`. -/
lemma adaptedDichotomyNorm_setIntegral_Iio_inter_fwd_le {I : Set ℝ}
    (hI_meas : MeasurableSet I) (hI_up : IsUpperSet I) {T : ℝ → ℝ → X →L[ℝ] X}
    {B P : ℝ → X →L[ℝ] X} {ν ε N c s t K α : ℝ} (hT : IsEvolutionFamilyOn I T)
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (ht : t ∈ I) (hts : t ≤ s) (hK : 0 ≤ K) (hα : 0 < α) {g : ℝ → X}
    (hg : ContinuousOn g (I ∩ Iic t))
    (hg_norm : ∀ r ∈ I ∩ Iic t,
      adaptedDichotomyNorm I T P ν r (g r) ≤ K * Real.exp (-α * (s - r))) :
    adaptedDichotomyNorm I T P ν t (∫ r in I ∩ Iio t, T t r (P r (B r (g r)))) ≤
      (2 * c * N / (ν + α)) * K * Real.exp (-α * (s - t)) := by
  have hc : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (B t)).trans (hB_bound t ht)) (Real.exp_pos _)
  have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
  have hBg := (hB_cont.mono inter_subset_left).clm_apply hg
  have hBg_bd : ∀ r ∈ I ∩ Iic t, ‖B r (g r)‖ ≤ (c * K) * Real.exp (-ε * |r|) := fun r hr ↦
    pert_apply_norm_le hI_up hT hdich hB_bound hr.1 hK
      (exp_neg_mul_sub_le_one hα.le (hr.2.trans hts)) (hg_norm r hr)
  let bound := fun r ↦ 2 * c * N * K * Real.exp (-ν * t - α * s) * Real.exp ((ν + α) * r)
  have hνα_pos : 0 < ν + α := by linarith [hdich.1]
  have hint_bound : IntegrableOn bound (Iic t) := (integrableOn_exp_mul_Iic hνα_pos t).const_mul _
  have hle := adaptedDichotomyNorm_integral_le (T := T) (P := P) (ν := ν)
    (g₁ := bound) (g₂ := fun _ ↦ 0) ht
    (integrableOn_Iio_inter_evol_proj_comp hI_meas hI_up hT hdich ht hBg hBg_bd)
    (hint_bound.mono_set fun _ (hr : _ ∈ I ∩ Iio t) ↦ hr.2.le) (integrable_zero _ _ _)
    (fun τ hτ ↦ by
      filter_upwards [ae_restrict_mem (hI_meas.inter measurableSet_Iio)] with r hr
      have hcomm := DFunLike.congr_fun (hdich.2.2.2.2.1 t ht r hr.1 hr.2.le) (B r (g r))
      simp only [ContinuousLinearMap.comp_apply] at hcomm
      rw [hcomm, exp_dichotomy_proj_apply_proj hdich ht, ← hcomm,
        hT.comp_apply (hI_up hτ ht) ht hr.1 hr.2.le hτ]
      have hfwd := le_adaptedDichotomyNorm_fwd hI_up hdich hr.1 (hr.2.le.trans hτ) (B r (g r))
      have hpert := (adaptedDichotomyNorm_pert_le hI_up hT hdich hB_bound hr.1 (g r)).trans
        (mul_le_mul_of_nonneg_left (hg_norm r ⟨hr.1, hr.2.le⟩) (by positivity))
      have hmul := mul_le_mul_of_nonneg_left (hfwd.trans hpert) (Real.exp_nonneg (-ν * (t - r)))
      have hexp : Real.exp (ν * (τ - t)) = Real.exp (-ν * (t - r)) * Real.exp (ν * (τ - r)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← mul_assoc, ← hexp] at hmul
      refine hmul.trans_eq ?_
      dsimp only [bound]; rw [show -ν * (t - r) = -ν * t + ν * r by ring,
        show -α * (s - r) = -α * s + α * r by ring, show (ν + α) * r = ν * r + α * r by ring,
        show -ν * t - α * s = -ν * t + -α * s by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring)
    (fun _ _ ↦ by
      filter_upwards [ae_restrict_mem (hI_meas.inter measurableSet_Iio)] with r hr
      rw [contEvolBack_apply_evol_proj_eq_zero hdich ht hr.1 hr.2.le, norm_zero, mul_zero])
  rw [integral_zero, add_zero] at hle
  refine (hle.trans (setIntegral_mono_set hint_bound (ae_of_all _ fun r ↦ by positivity)
    (Filter.Eventually.of_forall fun _ (hr : _ ∈ I ∩ Iio t) ↦ hr.2.le))).trans_eq ?_
  dsimp only [bound]; rw [integral_const_mul, integral_exp_mul_Iic hνα_pos t,
    show 2 * c * N * K * Real.exp (-ν * t - α * s) * (Real.exp ((ν + α) * t) / (ν + α)) =
      (2 * c * N / (ν + α)) * K * (Real.exp (-ν * t - α * s) * Real.exp ((ν + α) * t)) by ring,
    ← Real.exp_add, show -ν * t - α * s + (ν + α) * t = -α * (s - t) by ring]

/-- Continuity and contraction bound for the forward Lyapunov–Perron operator `lpFwdOp`. -/
lemma lpFwdOp_cont_and_bound {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c α s K : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hs : s ∈ I) (hK : 0 ≤ K)
    {g : ℝ → X} (hg : ContinuousOn g (Ici s))
    (hg_bd : ∀ t ≥ s, adaptedDichotomyNorm I T P ν t (g t) ≤ K * Real.exp (-α * (t - s))) :
    ContinuousOn (lpFwdOp T B P s g) (Ici s) ∧
      ∀ t ≥ s, adaptedDichotomyNorm I T P ν t (lpFwdOp T B P s g t) ≤
        (4 * c * N * ν / (ν ^ 2 - α ^ 2)) * K * Real.exp (-α * (t - s)) := by
  have hc : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (B s)).trans (hB_bound s hs)) (Real.exp_pos _)
  have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
  have hBg : ContinuousOn (fun r ↦ B r (g r)) (Ici s) :=
    (hB_cont.mono fun _ (hr : _ ∈ Ici s) ↦ hI_up hr hs).clm_apply hg
  have hBg_bd : ∀ r ≥ s, ‖B r (g r)‖ ≤ (c * K) * Real.exp (-ε * |r|) := fun r hr ↦
    pert_apply_norm_le hI_up hT hdich hB_bound (hI_up hr hs) hK
      (exp_neg_mul_sub_le_one hα_pos.le hr) (hg_bd r hr)
  refine ⟨(continuousOn_forwardIntegral hI_up hT hdich hs hBg).sub
    (continuousOn_backwardIntegral_Ioi hI_up hT hdich hs hBg hBg_bd), fun t ht ↦ ?_⟩
  have ht_mem : t ∈ I := hI_up ht hs
  have h1 := adaptedDichotomyNorm_intervalIntegral_fwd_le hI_up hT hdich hB_cont hB_bound hs ht
    (hg.mono Icc_subset_Ici_self) (K := K * Real.exp (α * s)) (γ := -α) fun r hr ↦
      (hg_bd r hr.1).trans_eq
        (by rw [show -α * (r - s) = α * s + -α * r by ring, Real.exp_add]; ring)
  have h1' : adaptedDichotomyNorm I T P ν t (∫ r in s..t, T t r (P r (B r (g r)))) ≤
      (2 * c * N / (ν - α)) * K * Real.exp (-α * (t - s)) := by
    have hνα_pos : 0 < ν - α := sub_pos.mpr hα_lt
    have hi := intervalIntegral_exp_mul_le (a := ν - α) (s := s) (t := t) hνα_pos
    refine h1.trans ((mul_le_mul_of_nonneg_left (hi.trans_eq' (intervalIntegral.integral_congr
      fun r _ ↦ by ring_nf)) (by positivity)).trans_eq ?_)
    have hcancel : Real.exp (-ν * t) * Real.exp (ν * t) = 1 := by
      rw [← Real.exp_add, show -ν * t + ν * t = 0 by ring, Real.exp_zero]
    rw [show (ν - α) * t = ν * t + -α * t by ring, show -α * (t - s) = α * s + -α * t by ring,
      Real.exp_add, Real.exp_add,
      show 2 * c * N * (K * Real.exp (α * s)) * Real.exp (-ν * t) *
        (Real.exp (ν * t) * Real.exp (-α * t) / (ν - α)) =
        (2 * c * N / (ν - α)) * K * (Real.exp (α * s) * Real.exp (-α * t)) *
          (Real.exp (-ν * t) * Real.exp (ν * t)) by ring, hcancel, mul_one]
  have h2 := adaptedDichotomyNorm_setIntegral_Ioi_bwd_le hI_up hT hdich hB_cont hB_bound ht_mem hK
    hα_pos (hg.mono (Ici_subset_Ici.mpr ht)) fun r hr ↦ hg_bd r (ht.trans hr)
  have hsub : adaptedDichotomyNorm I T P ν t ((∫ r in s..t, T t r (P r (B r (g r)))) -
      ∫ r in Ioi t, contEvolBack T P t r (B r (g r))) ≤
      (2 * c * N / (ν - α)) * K * Real.exp (-α * (t - s)) +
        (2 * c * N / (ν + α)) * K * Real.exp (-α * (t - s)) := by
    rw [sub_eq_add_neg]
    exact (adaptedDichotomyNorm_add_le hI_up hdich ht_mem _ _).trans (by
      rw [adaptedDichotomyNorm_neg hI_up hdich ht_mem]; exact add_le_add h1' h2)
  rw [lpFwdOp_def]
  refine hsub.trans_eq ?_
  have hden : ν ^ 2 - α ^ 2 = (ν - α) * (ν + α) := by ring
  rw [hden]; field_simp [(sub_pos.mpr hα_lt).ne', (add_pos hdich.1 hα_pos).ne']; ring

omit [CompleteSpace X] in
/-- Linearity of `lpFwdOp` on continuous bounded functions. -/
lemma lpFwdOp_linear {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c s t : ℝ} (a : ℝ)
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (hs : s ∈ I) (ht : s ≤ t) {g₁ g₂ : ℝ → X}
    (hg₁ : ContinuousOn g₁ (Ici s)) (hg₂ : ContinuousOn g₂ (Ici s))
    (hg₁_bd : ∃ C₁, ∀ r ≥ s, ‖g₁ r‖ ≤ C₁) (hg₂_bd : ∃ C₂, ∀ r ≥ s, ‖g₂ r‖ ≤ C₂)
    {g : ℝ → X} (hg : ∀ r ≥ s, g r = a • g₁ r + g₂ r) :
    lpFwdOp T B P s g t = a • lpFwdOp T B P s g₁ t + lpFwdOp T B P s g₂ t := by
  have ht_mem : t ∈ I := hI_up ht hs
  have hc : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (B s)).trans (hB_bound s hs)) (Real.exp_pos _)
  obtain ⟨C₁, hC₁⟩ := hg₁_bd; obtain ⟨C₂, hC₂⟩ := hg₂_bd
  have hBg₁ := (hB_cont.mono fun _ (hr : _ ∈ Ici s) ↦ hI_up hr hs).clm_apply hg₁
  have hBg₂ := (hB_cont.mono fun _ (hr : _ ∈ Ici s) ↦ hI_up hr hs).clm_apply hg₂
  have hf1 := intervalIntegrable_evol_proj_comp hI_up hT hdich hs ht (hBg₁.mono Icc_subset_Ici_self)
  have hf2 := intervalIntegrable_evol_proj_comp hI_up hT hdich hs ht (hBg₂.mono Icc_subset_Ici_self)
  have hb1 := integrableOn_Ioi_contEvolBack_comp hI_up hT hdich ht_mem
    (hBg₁.mono (Ici_subset_Ici.mpr ht)) (C := c * max C₁ 0) fun r hr ↦
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (hB_bound r (hI_up hr ht_mem)) (norm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_left ((hC₁ r (ht.trans hr)).trans (le_max_left _ _))
          (by positivity)).trans_eq (by ring))
  have hb2 := integrableOn_Ioi_contEvolBack_comp hI_up hT hdich ht_mem
    (hBg₂.mono (Ici_subset_Ici.mpr ht)) (C := c * max C₂ 0) fun r hr ↦
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (hB_bound r (hI_up hr ht_mem)) (norm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_left ((hC₂ r (ht.trans hr)).trans (le_max_left _ _))
          (by positivity)).trans_eq (by ring))
  have heq1 : (∫ r in s..t, T t r (P r (B r (g r)))) =
      a • (∫ r in s..t, T t r (P r (B r (g₁ r)))) + ∫ r in s..t, T t r (P r (B r (g₂ r))) := by
    rw [← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_add (f := fun r ↦ a • T t r (P r (B r (g₁ r))))
        (hf1.smul a) hf2]
    exact intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le ht] at hr; simp [hg r hr.1]
  have heq2 : (∫ r in Ioi t, contEvolBack T P t r (B r (g r))) =
      a • (∫ r in Ioi t, contEvolBack T P t r (B r (g₁ r))) +
        ∫ r in Ioi t, contEvolBack T P t r (B r (g₂ r)) := by
    rw [← integral_smul,
      ← integral_add (f := fun r ↦ a • contEvolBack T P t r (B r (g₁ r))) (hb1.smul a) hb2]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by simp [hg r (ht.trans hr.le)]
  rw [lpFwdOp_def, heq1, heq2, lpFwdOp_def, lpFwdOp_def, smul_sub]; abel

/-- Continuity and contraction bound for the backward Lyapunov–Perron operator `lpBwdOp`. -/
lemma lpBwdOp_cont_and_bound {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c α s K : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hs : s ∈ I) (hK : 0 ≤ K)
    {g : ℝ → X} (hg : ContinuousOn g (I ∩ Iic s))
    (hg_bd : ∀ t ∈ I ∩ Iic s, adaptedDichotomyNorm I T P ν t (g t) ≤ K * Real.exp (-α * (s - t))) :
    ContinuousOn (lpBwdOp I T B P s g) (I ∩ Iic s) ∧
      ∀ t ∈ I ∩ Iic s, adaptedDichotomyNorm I T P ν t (lpBwdOp I T B P s g t) ≤
        (4 * c * N * ν / (ν ^ 2 - α ^ 2)) * K * Real.exp (-α * (s - t)) := by
  have hc : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (B s)).trans (hB_bound s hs)) (Real.exp_pos _)
  have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
  have hBg : ContinuousOn (fun r ↦ B r (g r)) (I ∩ Iic s) :=
    (hB_cont.mono inter_subset_left).clm_apply hg
  have hBg_bd : ∀ r ∈ I ∩ Iic s, ‖B r (g r)‖ ≤ (c * K) * Real.exp (-ε * |r|) := fun r hr ↦
    pert_apply_norm_le hI_up hT hdich hB_bound hr.1 hK
      (exp_neg_mul_sub_le_one hα_pos.le hr.2) (hg_bd r hr)
  refine ⟨(continuousOn_backwardIntegral_Iio_inter hI_meas hI_up hT hdich hBg hBg_bd).sub
    (continuousOn_backwardIntegral_Icc hI_up hT hdich hBg), fun t ht ↦ ?_⟩
  have h1 := adaptedDichotomyNorm_setIntegral_Iio_inter_fwd_le hI_meas hI_up hT hdich hB_cont
    hB_bound ht.1 ht.2 hK hα_pos (hg.mono fun _ (hr : _ ∈ I ∩ Iic t) ↦ ⟨hr.1, hr.2.trans ht.2⟩)
    fun r hr ↦ hg_bd r ⟨hr.1, hr.2.trans ht.2⟩
  have h2 := adaptedDichotomyNorm_intervalIntegral_bwd_le hI_up hT hdich hB_cont hB_bound ht.1 ht.2
    (hg.mono fun _ (hr : _ ∈ Icc t s) ↦ ⟨hI_up hr.1 ht.1, hr.2⟩) (K := K * Real.exp (-α * s))
    (γ := α) fun r hr ↦
      (hg_bd r ⟨hI_up hr.1 ht.1, hr.2⟩).trans_eq (by
        rw [show -α * (s - r) = -α * s + α * r by ring, Real.exp_add]; ring)
  have h2' : adaptedDichotomyNorm I T P ν t (∫ r in t..s, contEvolBack T P t r (B r (g r))) ≤
      (2 * c * N / (ν - α)) * K * Real.exp (-α * (s - t)) := by
    have hνα_pos : 0 < ν - α := sub_pos.mpr hα_lt
    have hi := intervalIntegral_exp_neg_mul_le (b := ν - α) (t := t) (s := s) hνα_pos
    refine h2.trans ((mul_le_mul_of_nonneg_left (hi.trans_eq' (intervalIntegral.integral_congr
      fun r _ ↦ by ring_nf)) (by positivity)).trans_eq ?_)
    have hcancel : Real.exp (ν * t) * Real.exp (-ν * t) = 1 := by
      rw [← Real.exp_add, show ν * t + -ν * t = 0 by ring, Real.exp_zero]
    rw [show -(ν - α) * t = -ν * t + α * t by ring, show -α * (s - t) = -α * s + α * t by ring,
      Real.exp_add, Real.exp_add,
      show 2 * c * N * (K * Real.exp (-α * s)) * Real.exp (ν * t) *
        (Real.exp (-ν * t) * Real.exp (α * t) / (ν - α)) =
        (2 * c * N / (ν - α)) * K * (Real.exp (-α * s) * Real.exp (α * t)) *
          (Real.exp (ν * t) * Real.exp (-ν * t)) by ring, hcancel, mul_one]
  have hsub : adaptedDichotomyNorm I T P ν t ((∫ r in I ∩ Iio t, T t r (P r (B r (g r)))) -
      ∫ r in t..s, contEvolBack T P t r (B r (g r))) ≤
      (2 * c * N / (ν + α)) * K * Real.exp (-α * (s - t)) +
        (2 * c * N / (ν - α)) * K * Real.exp (-α * (s - t)) := by
    rw [sub_eq_add_neg]
    exact (adaptedDichotomyNorm_add_le hI_up hdich ht.1 _ _).trans (by
      rw [adaptedDichotomyNorm_neg hI_up hdich ht.1]; exact add_le_add h1 h2')
  rw [lpBwdOp_def]
  refine hsub.trans_eq ?_
  have hden : ν ^ 2 - α ^ 2 = (ν - α) * (ν + α) := by ring
  rw [hden]; field_simp [(sub_pos.mpr hα_lt).ne', (add_pos hdich.1 hα_pos).ne']; ring

omit [CompleteSpace X] in
/-- Linearity of `lpBwdOp` on continuous bounded functions. -/
lemma lpBwdOp_linear {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c s t : ℝ} (a : ℝ)
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (hs : s ∈ I) (ht : t ∈ I ∩ Iic s) {g₁ g₂ : ℝ → X}
    (hg₁ : ContinuousOn g₁ (I ∩ Iic s)) (hg₂ : ContinuousOn g₂ (I ∩ Iic s))
    (hg₁_bd : ∃ C₁, ∀ r ∈ I ∩ Iic s, ‖g₁ r‖ ≤ C₁)
    (hg₂_bd : ∃ C₂, ∀ r ∈ I ∩ Iic s, ‖g₂ r‖ ≤ C₂)
    {g : ℝ → X} (hg : ∀ r ∈ I ∩ Iic s, g r = a • g₁ r + g₂ r) :
    lpBwdOp I T B P s g t = a • lpBwdOp I T B P s g₁ t + lpBwdOp I T B P s g₂ t := by
  have hc : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (B s)).trans (hB_bound s hs)) (Real.exp_pos _)
  obtain ⟨C₁, hC₁⟩ := hg₁_bd; obtain ⟨C₂, hC₂⟩ := hg₂_bd
  have hBg₁ := (hB_cont.mono inter_subset_left).clm_apply hg₁
  have hBg₂ := (hB_cont.mono inter_subset_left).clm_apply hg₂
  have hf1 := integrableOn_Iio_inter_evol_proj_comp hI_meas hI_up hT hdich ht.1
    (hBg₁.mono fun _ (hr : _ ∈ I ∩ Iic t) ↦ ⟨hr.1, hr.2.trans ht.2⟩)
    (C := c * max C₁ 0) fun r hr ↦
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hB_bound r hr.1)
        (norm_nonneg _))).trans ((mul_le_mul_of_nonneg_left
          ((hC₁ r ⟨hr.1, hr.2.trans ht.2⟩).trans (le_max_left _ _))
          (by positivity)).trans_eq (by ring))
  have hf2 := integrableOn_Iio_inter_evol_proj_comp hI_meas hI_up hT hdich ht.1
    (hBg₂.mono fun _ (hr : _ ∈ I ∩ Iic t) ↦ ⟨hr.1, hr.2.trans ht.2⟩)
    (C := c * max C₂ 0) fun r hr ↦
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hB_bound r hr.1)
        (norm_nonneg _))).trans ((mul_le_mul_of_nonneg_left
          ((hC₂ r ⟨hr.1, hr.2.trans ht.2⟩).trans (le_max_left _ _))
          (by positivity)).trans_eq (by ring))
  have hb1 := intervalIntegrable_contEvolBack_comp hI_up hT hdich ht.1 ht.2
    (hBg₁.mono fun _ (hr : _ ∈ Icc t s) ↦ ⟨hI_up hr.1 ht.1, hr.2⟩)
  have hb2 := intervalIntegrable_contEvolBack_comp hI_up hT hdich ht.1 ht.2
    (hBg₂.mono fun _ (hr : _ ∈ Icc t s) ↦ ⟨hI_up hr.1 ht.1, hr.2⟩)
  have heq1 : (∫ r in I ∩ Iio t, T t r (P r (B r (g r)))) =
      a • (∫ r in I ∩ Iio t, T t r (P r (B r (g₁ r)))) +
        ∫ r in I ∩ Iio t, T t r (P r (B r (g₂ r))) := by
    rw [← integral_smul,
      ← integral_add (f := fun r ↦ a • T t r (P r (B r (g₁ r)))) (hf1.smul a) hf2]
    exact setIntegral_congr_fun (hI_meas.inter measurableSet_Iio) fun r hr ↦ by
      simp [hg r ⟨hr.1, hr.2.le.trans ht.2⟩]
  have heq2 : (∫ r in t..s, contEvolBack T P t r (B r (g r))) =
      a • (∫ r in t..s, contEvolBack T P t r (B r (g₁ r))) +
        ∫ r in t..s, contEvolBack T P t r (B r (g₂ r)) := by
    rw [← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_add (f := fun r ↦ a • contEvolBack T P t r (B r (g₁ r)))
        (hb1.smul a) hb2]
    exact intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le ht.2] at hr; simp [hg r ⟨hI_up hr.1 ht.1, hr.2⟩]
  rw [lpBwdOp_def, heq1, heq2, lpBwdOp_def, lpBwdOp_def, smul_sub]; abel

private lemma setIntegral_clm_tsum_eq {S : Set ℝ} (hS : MeasurableSet S)
    {A : ℝ → X →L[ℝ] X} {f : ℕ → ℝ → X} {M : ℕ → ℝ} {w : ℝ → ℝ}
    (hM_sum : Summable M) (hw_int : IntegrableOn w S)
    (hf_le : ∀ k r, r ∈ S → ‖f k r‖ ≤ M k) (hAk_int : ∀ k, IntegrableOn (fun r ↦ A r (f k r)) S)
    (hA_le : ∀ k r, r ∈ S → ‖A r (f k r)‖ ≤ M k * w r) :
    (∑' k : ℕ, ∫ r in S, A r (f k r)) = ∫ r in S, A r (∑' k : ℕ, f k r) := by
  have hA_int : ∀ k, Integrable (fun r ↦ A r (f k r)) (volume.restrict S) := hAk_int
  have hsum_norm : ∀ k, (∫ r in S, ‖A r (f k r)‖) ≤ M k * ∫ r in S, w r := fun k ↦ by
    rw [← integral_const_mul]
    exact integral_mono_ae (hA_int k).norm (hw_int.const_mul (M k))
      (by filter_upwards [ae_restrict_mem hS] with r hr; exact hA_le k r hr)
  have hsi : Summable fun k : ℕ ↦ ∫ r in S, ‖A r (f k r)‖ :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_norm
      (hM_sum.mul_right _)
  refine (integral_tsum_of_summable_integral_norm hA_int hsi).trans
    (setIntegral_congr_fun hS fun r hr ↦ ?_)
  exact ((A r).map_tsum (Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ hf_le k r hr) hM_sum))).symm

private lemma setIntegral_clm_tsum_sub {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) {A₁ A₂ : ℝ → X →L[ℝ] X} {f : ℕ → ℝ → X} {M : ℕ → ℝ} {w₁ w₂ : ℝ → ℝ}
    (hM_sum : Summable M) (hw₁_int : IntegrableOn w₁ S₁) (hw₂_int : IntegrableOn w₂ S₂)
    (hf₁ : ∀ k r, r ∈ S₁ → ‖f k r‖ ≤ M k) (hf₂ : ∀ k r, r ∈ S₂ → ‖f k r‖ ≤ M k)
    (hA₁_int : ∀ k, IntegrableOn (fun r ↦ A₁ r (f k r)) S₁)
    (hA₂_int : ∀ k, IntegrableOn (fun r ↦ A₂ r (f k r)) S₂)
    (hA₁_le : ∀ k r, r ∈ S₁ → ‖A₁ r (f k r)‖ ≤ M k * w₁ r)
    (hA₂_le : ∀ k r, r ∈ S₂ → ‖A₂ r (f k r)‖ ≤ M k * w₂ r) :
    (∑' k : ℕ, ((∫ r in S₁, A₁ r (f k r)) - ∫ r in S₂, A₂ r (f k r))) =
      (∫ r in S₁, A₁ r (∑' k : ℕ, f k r)) - ∫ r in S₂, A₂ r (∑' k : ℕ, f k r) := by
  have hnorm₁ : ∀ k, ‖∫ r in S₁, A₁ r (f k r)‖ ≤ M k * ∫ r in S₁, w₁ r := fun k ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae (hA₁_int k).norm (hw₁_int.const_mul (M k))
      (by filter_upwards [ae_restrict_mem hS₁] with r hr; exact hA₁_le k r hr)
  have hnorm₂ : ∀ k, ‖∫ r in S₂, A₂ r (f k r)‖ ≤ M k * ∫ r in S₂, w₂ r := fun k ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae (hA₂_int k).norm (hw₂_int.const_mul (M k))
      (by filter_upwards [ae_restrict_mem hS₂] with r hr; exact hA₂_le k r hr)
  have hs₁ : Summable fun k : ℕ ↦ ∫ r in S₁, A₁ r (f k r) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm₁ (hM_sum.mul_right _)).of_norm
  have hs₂ : Summable fun k : ℕ ↦ ∫ r in S₂, A₂ r (f k r) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm₂ (hM_sum.mul_right _)).of_norm
  rw [hs₁.tsum_sub hs₂, setIntegral_clm_tsum_eq hS₁ hM_sum hw₁_int hf₁ hA₁_int hA₁_le,
    setIntegral_clm_tsum_eq hS₂ hM_sum hw₂_int hf₂ hA₂_int hA₂_le]

/-- Abstract Neumann-series fixed-point infrastructure for `lpFwdOp` and `lpBwdOp`. -/
lemma lpSeries_props {I S : Set ℝ} (hI_up : IsUpperSet I) (hSI : S ⊆ I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N q : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hq_nn : 0 ≤ q) (hq_lt : q < 1) {E : ℝ → ℝ} (hE_nn : ∀ t ∈ S, 0 ≤ E t)
    (hE_le : ∀ t ∈ S, E t ≤ 1) {C₀ : X → ℝ} (hC₀_nn : ∀ v, 0 ≤ C₀ v) (hC₀_zero : C₀ 0 = 0)
    {base : X → ℝ → X} {Φ : (ℝ → X) → ℝ → X}
    (hbase_cont : ∀ v, ContinuousOn (base v) S)
    (hbase_bd : ∀ v, ∀ t ∈ S, adaptedDichotomyNorm I T P ν t (base v t) ≤ C₀ v * E t)
    (hbase_lin : ∀ (a : ℝ) (v₁ v₂ : X), ∀ t ∈ S, base (a • v₁ + v₂) t = a • base v₁ t + base v₂ t)
    (hΦ_bd : ∀ {K : ℝ}, 0 ≤ K → ∀ {g : ℝ → X}, ContinuousOn g S →
      (∀ t ∈ S, adaptedDichotomyNorm I T P ν t (g t) ≤ K * E t) →
      ContinuousOn (Φ g) S ∧ ∀ t ∈ S, adaptedDichotomyNorm I T P ν t (Φ g t) ≤ q * K * E t)
    (hΦ_lin : ∀ {t : ℝ}, t ∈ S → ∀ (a : ℝ) {g₁ g₂ g : ℝ → X},
      ContinuousOn g₁ S → ContinuousOn g₂ S →
      (∃ C₁, ∀ r ∈ S, ‖g₁ r‖ ≤ C₁) → (∃ C₂, ∀ r ∈ S, ‖g₂ r‖ ≤ C₂) →
      (∀ r ∈ S, g r = a • g₁ r + g₂ r) → Φ g t = a • Φ g₁ t + Φ g₂ t)
    {iter : X → ℕ → ℝ → X} (hiter0 : ∀ v, iter v 0 = base v)
    (hiterS : ∀ v k, iter v (k + 1) = Φ (iter v k)) :
    let sol := fun v t ↦ ∑' k : ℕ, iter v k t
    (∀ v k, ContinuousOn (iter v k) S ∧
      ∀ t ∈ S, adaptedDichotomyNorm I T P ν t (iter v k t) ≤ q ^ k * C₀ v * E t) ∧
    (∀ v k, ∀ t ∈ S, ‖iter v k t‖ ≤ q ^ k * C₀ v) ∧
    (∀ v, ∀ t ∈ S, Summable fun k : ℕ ↦ ‖iter v k t‖) ∧
    (∀ v, ContinuousOn (sol v) S) ∧
    (∀ v, ∀ t ∈ S, adaptedDichotomyNorm I T P ν t (sol v t) ≤ (1 - q)⁻¹ * C₀ v * E t) ∧
    (∀ v₁ v₂, ∀ t ∈ S, sol (v₁ + v₂) t = sol v₁ t + sol v₂ t) ∧
    (∀ (a : ℝ) v, ∀ t ∈ S, sol (a • v) t = a • sol v t) ∧
    ((∀ v, ∀ t ∈ S, sol v t = base v t + Φ (sol v) t) →
      ∀ v w, ContinuousOn w S →
        (∃ Cw, ∀ t ∈ S, adaptedDichotomyNorm I T P ν t (w t) ≤ Cw * E t) →
        (∀ t ∈ S, w t = base v t + Φ w t) → ∀ t ∈ S, w t = sol v t) := by
  intro sol
  have hgeom : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq_nn hq_lt
  have hiter : ∀ v k, ContinuousOn (iter v k) S ∧
      ∀ t ∈ S, adaptedDichotomyNorm I T P ν t (iter v k t) ≤ q ^ k * C₀ v * E t := fun v k ↦ by
    induction k with
    | zero => rw [hiter0]; simpa using ⟨hbase_cont v, hbase_bd v⟩
    | succ k ih =>
      rw [hiterS]; refine ⟨(hΦ_bd (mul_nonneg (pow_nonneg hq_nn k) (hC₀_nn v)) ih.1 ih.2).1,
        fun t ht ↦ ((hΦ_bd (mul_nonneg (pow_nonneg hq_nn k) (hC₀_nn v)) ih.1 ih.2).2 t ht).trans_eq
          (by rw [pow_succ']; ring)⟩
  have hnorm_iter : ∀ v k, ∀ t ∈ S, ‖iter v k t‖ ≤ q ^ k * C₀ v := fun v k t ht ↦
    ((norm_le_adaptedDichotomyNorm hI_up hT hdich (hSI ht) _).trans ((hiter v k).2 t ht)).trans
      (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hq_nn k) (hC₀_nn v)) (hE_le t ht))
  have hsum_norm : ∀ v, ∀ t ∈ S, Summable fun k : ℕ ↦ ‖iter v k t‖ := fun v t ht ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hnorm_iter v k t ht)
      (hgeom.mul_right (C₀ v))
  have hcont : ∀ v, ContinuousOn (sol v) S := fun v ↦
    continuousOn_tsum (fun k ↦ (hiter v k).1) (hgeom.mul_right (C₀ v)) fun k t ht ↦
      hnorm_iter v k t ht
  have hbound : ∀ v, ∀ t ∈ S,
      adaptedDichotomyNorm I T P ν t (sol v t) ≤ (1 - q)⁻¹ * C₀ v * E t := fun v t ht ↦
    (adaptedDichotomyNorm_tsum_le hI_up hdich (hSI ht) (hsum_norm v t ht)
      ((hgeom.mul_right (C₀ v)).mul_right (E t)) fun k ↦ (hiter v k).2 t ht).trans_eq
      (by rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one hq_nn hq_lt])
  have hiter_lin : ∀ (a : ℝ) (v₁ v₂ : X) k, ∀ t ∈ S,
      iter (a • v₁ + v₂) k t = a • iter v₁ k t + iter v₂ k t := fun a v₁ v₂ k ↦ by
    induction k with
    | zero => intro t ht; rw [hiter0, hiter0, hiter0]; exact hbase_lin a v₁ v₂ t ht
    | succ k ih =>
      intro t ht; rw [hiterS, hiterS, hiterS]
      exact hΦ_lin ht a (hiter v₁ k).1 (hiter v₂ k).1
        ⟨q ^ k * C₀ v₁, hnorm_iter v₁ k⟩ ⟨q ^ k * C₀ v₂, hnorm_iter v₂ k⟩ ih
  have hlin : ∀ (a : ℝ) (v₁ v₂ : X), ∀ t ∈ S,
      sol (a • v₁ + v₂) t = a • sol v₁ t + sol v₂ t := fun a v₁ v₂ t ht ↦ by
    dsimp only [sol]; simp_rw [hiter_lin a v₁ v₂ _ t ht]
    rw [((hsum_norm v₁ t ht).of_norm.const_smul a).tsum_add (hsum_norm v₂ t ht).of_norm,
      (hsum_norm v₁ t ht).of_norm.tsum_const_smul a]
  have hadd : ∀ v₁ v₂, ∀ t ∈ S, sol (v₁ + v₂) t = sol v₁ t + sol v₂ t := fun v₁ v₂ t ht ↦ by
    simpa only [one_smul] using hlin 1 v₁ v₂ t ht
  have hsmul : ∀ (a : ℝ) v, ∀ t ∈ S, sol (a • v) t = a • sol v t := fun a v t ht ↦ by
    have h0 : ∀ t ∈ S, sol 0 t = 0 := fun t ht ↦
      norm_le_zero_iff.mp ((norm_le_adaptedDichotomyNorm hI_up hT hdich (hSI ht) _).trans
        ((hbound 0 t ht).trans (by rw [hC₀_zero, mul_zero, zero_mul])))
    simpa only [add_zero, h0 t ht] using hlin a v 0 t ht
  refine ⟨hiter, hnorm_iter, hsum_norm, hcont, hbound, hadd, hsmul,
    fun hfp v w hw_cont hw_bd hw_fp ↦ ?_⟩
  obtain ⟨Cw, hCw⟩ := hw_bd
  have hw_nn : ∀ t ∈ S, adaptedDichotomyNorm I T P ν t (w t - sol v t) ≤
      (max Cw 0 + (1 - q)⁻¹ * C₀ v) * E t := fun t ht ↦ by
    have hdiff : adaptedDichotomyNorm I T P ν t (w t - sol v t) ≤
        adaptedDichotomyNorm I T P ν t (w t) + adaptedDichotomyNorm I T P ν t (sol v t) := by
      rw [sub_eq_add_neg]
      exact (adaptedDichotomyNorm_add_le hI_up hdich (hSI ht) _ _).trans_eq (by
        rw [adaptedDichotomyNorm_neg hI_up hdich (hSI ht)])
    exact (hdiff.trans (add_le_add ((hCw t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hE_nn t ht))) (hbound v t ht))).trans_eq (add_mul _ _ _).symm
  have hdiff_fp : ∀ K, 0 ≤ K →
      (∀ t ∈ S, adaptedDichotomyNorm I T P ν t (w t - sol v t) ≤ K * E t) →
      ∀ t ∈ S, adaptedDichotomyNorm I T P ν t (w t - sol v t) ≤ q * K * E t :=
    fun K hK hbd t ht ↦ by
      have hΦ_eq : Φ (fun r ↦ w r - sol v r) t = Φ w t - Φ (sol v) t := by
        have h1 : ∀ r ∈ S, ‖sol v r‖ ≤ (1 - q)⁻¹ * C₀ v := fun r hr ↦
          ((norm_le_adaptedDichotomyNorm hI_up hT hdich (hSI hr) _).trans
            (hbound v r hr)).trans (mul_le_of_le_one_right
              (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_lt.le)) (hC₀_nn v)) (hE_le r hr))
        have h2 : ∀ r ∈ S, ‖w r‖ ≤ max Cw 0 := fun r hr ↦
          ((norm_le_adaptedDichotomyNorm hI_up hT hdich (hSI hr) _).trans
            ((hCw r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hE_nn r hr)))).trans
            (mul_le_of_le_one_right (le_max_right _ _) (hE_le r hr))
        have hsub := hΦ_lin ht (-1 : ℝ) (g₁ := sol v) (g₂ := w) (g := fun r ↦ w r - sol v r)
          (hcont v) hw_cont ⟨(1 - q)⁻¹ * C₀ v, h1⟩ ⟨max Cw 0, h2⟩
          (fun r _ ↦ by rw [neg_one_smul, add_comm, ← sub_eq_add_neg])
        simpa only [neg_one_smul, add_comm, ← sub_eq_add_neg] using hsub
      have hdiff_eq : w t - sol v t = Φ (fun r ↦ w r - sol v r) t := by
        rw [hw_fp t ht, hfp v t ht, hΦ_eq]; abel
      rw [hdiff_eq]
      exact (hΦ_bd hK (hw_cont.sub (hcont v)) hbd).2 t ht
  have hiter_diff : ∀ k : ℕ, ∀ t ∈ S, adaptedDichotomyNorm I T P ν t (w t - sol v t) ≤
      q ^ k * (max Cw 0 + (1 - q)⁻¹ * C₀ v) * E t := fun k ↦ by
    induction k with
    | zero => simpa using hw_nn
    | succ k ih =>
      intro t ht
      exact (hdiff_fp _ (mul_nonneg (pow_nonneg hq_nn k) (add_nonneg (le_max_right _ _)
        (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_lt.le)) (hC₀_nn v)))) ih t ht).trans_eq
        (by rw [pow_succ']; ring)
  intro t ht
  have htend : Tendsto (fun k : ℕ ↦ q ^ k * (max Cw 0 + (1 - q)⁻¹ * C₀ v)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const
      (max Cw 0 + (1 - q)⁻¹ * C₀ v)
  have h0 : ‖w t - sol v t‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall fun k ↦ ?_)
    exact ((norm_le_adaptedDichotomyNorm hI_up hT hdich (hSI ht) _).trans
      (hiter_diff k t ht)).trans (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hq_nn k)
        (add_nonneg (le_max_right _ _) (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_lt.le))
          (hC₀_nn v)))) (hE_le t ht))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- Forward Lyapunov–Perron Picard iterates on $[s, \infty)$. -/
noncomputable def fwdIter (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X) (s : ℝ) (ξ : X) :
    ℕ → ℝ → X
  | 0 => fun t ↦ T t s (P s ξ)
  | k + 1 => lpFwdOp T B P s (fwdIter T B P s ξ k)

omit [CompleteSpace X] in
@[simp, grind =] lemma fwdIter_zero (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X) (s : ℝ) (ξ : X)
    (t : ℝ) : fwdIter T B P s ξ 0 t = T t s (P s ξ) := rfl

omit [CompleteSpace X] in
@[simp, grind =] lemma fwdIter_succ (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X) (s : ℝ) (ξ : X)
    (k : ℕ) (t : ℝ) :
    fwdIter T B P s ξ (k + 1) t = lpFwdOp T B P s (fwdIter T B P s ξ k) t := rfl

/-- Forward Lyapunov–Perron fixed-point solution family on $[s, \infty)$. -/
noncomputable def fwdSol (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X) (s : ℝ) (ξ : X)
    (t : ℝ) : X := ∑' k : ℕ, fwdIter T B P s ξ k t

omit [CompleteSpace X] in
lemma fwdSol_def (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X) (s : ℝ) (ξ : X) (t : ℝ) :
    fwdSol T B P s ξ t = ∑' k : ℕ, fwdIter T B P s ξ k t := rfl

/-- Continuity, exponential decay, fixed-point equation, linearity, and uniqueness of `fwdSol`. -/
lemma fwdSol_props {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c α s : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hsmall : 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2) (hs : s ∈ I) :
    let q := 4 * c * N * ν / (ν ^ 2 - α ^ 2)
    (∀ ξ, ContinuousOn (fwdSol T B P s ξ) (Ici s)) ∧
    (∀ ξ t, s ≤ t → adaptedDichotomyNorm I T P ν t (fwdSol T B P s ξ t) ≤
      (1 - q)⁻¹ * adaptedDichotomyNorm I T P ν s (P s ξ) * Real.exp (-α * (t - s))) ∧
    (∀ ξ t, s ≤ t → fwdSol T B P s ξ t =
      T t s (P s ξ) + lpFwdOp T B P s (fwdSol T B P s ξ) t) ∧
    (∀ ξ₁ ξ₂ t, s ≤ t → fwdSol T B P s (ξ₁ + ξ₂) t =
      fwdSol T B P s ξ₁ t + fwdSol T B P s ξ₂ t) ∧
    (∀ (a : ℝ) ξ t, s ≤ t → fwdSol T B P s (a • ξ) t = a • fwdSol T B P s ξ t) ∧
    (∀ ξ w, ContinuousOn w (Ici s) →
      (∃ Cw, ∀ t ≥ s, adaptedDichotomyNorm I T P ν t (w t) ≤ Cw * Real.exp (-α * (t - s))) →
      (∀ t ≥ s, w t = T t s (P s ξ) + lpFwdOp T B P s w t) →
      ∀ t ≥ s, w t = fwdSol T B P s ξ t) := by
  intro q
  have hc : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (B s)).trans (hB_bound s hs)) (Real.exp_pos _)
  have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
  have hden_pos : 0 < ν ^ 2 - α ^ 2 := by nlinarith [hdich.1]
  have hq_nn : 0 ≤ q := div_nonneg (by positivity [hdich.1]) hden_pos.le
  have hq_lt : q < 1 := by
    linarith [(div_le_iff₀ hden_pos).mpr (by linarith : 4 * c * N * ν ≤ 1 / 2 * (ν ^ 2 - α ^ 2))]
  have hgeom : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq_nn hq_lt
  obtain ⟨hiter, hnorm_iter, hsum_norm, hcont, hbound, hadd, hsmul, huniq⟩ :=
    lpSeries_props (I := I) (S := Ici s) hI_up (fun _ ht ↦ hI_up ht hs) hT hdich hq_nn hq_lt
      (E := fun t ↦ Real.exp (-α * (t - s))) (fun _ _ ↦ Real.exp_nonneg _)
      (fun t ht ↦ exp_neg_mul_sub_le_one hα_pos.le ht)
      (C₀ := fun ξ ↦ adaptedDichotomyNorm I T P ν s (P s ξ))
      (fun _ ↦ adaptedDichotomyNorm_nonneg hI_up hT hdich hs _)
      (by simp [adaptedDichotomyNorm_zero I T P ν hs])
      (base := fun ξ t ↦ T t s (P s ξ)) (Φ := lpFwdOp T B P s)
      (fun ξ ↦ (hT.continuousOn hs (P s ξ)).mono fun _ (ht : _ ∈ Ici s) ↦ ⟨hI_up ht hs, ht⟩)
      (fun ξ t ht ↦ by
        have h1 := adaptedDichotomyNorm_evol_proj_le hI_up hT hdich hs ht (P s ξ)
        rw [exp_dichotomy_proj_apply_proj hdich hs] at h1
        exact (h1.trans (mul_le_mul_of_nonneg_right (exp_neg_mul_sub_mono hα_lt.le ht)
          (adaptedDichotomyNorm_nonneg hI_up hT hdich hs _))).trans_eq (mul_comm _ _))
      (fun _ _ _ _ _ ↦ by simp)
      (fun {_} hK {_} hg hg_bd ↦ lpFwdOp_cont_and_bound hI_up hT hdich hB_cont hB_bound
        hα_pos hα_lt hs hK hg hg_bd)
      (fun ht a _ _ _ hg₁ hg₂ h1 h2 hlin ↦
        lpFwdOp_linear hI_up a hT hdich hB_cont hB_bound hs ht hg₁ hg₂ h1 h2 hlin)
      (iter := fwdIter T B P s) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  have hB_iter_le : ∀ ξ k r, s ≤ r → ‖B r (fwdIter T B P s ξ k r)‖ ≤
      (q ^ k * adaptedDichotomyNorm I T P ν s (P s ξ)) * (c * Real.exp (-ε * |r|)) :=
    fun ξ k r hr ↦
      (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (hB_bound r (hI_up hr hs)) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hnorm_iter ξ k r hr) (by positivity))).trans_eq (by ring)
  have hfp : ∀ ξ t, s ≤ t → fwdSol T B P s ξ t =
      T t s (P s ξ) + lpFwdOp T B P s (fwdSol T B P s ξ) t := fun ξ t ht ↦ by
    have ht_mem : t ∈ I := hI_up ht hs
    set Cξ := adaptedDichotomyNorm I T P ν s (P s ξ)
    have hcomm := setIntegral_clm_tsum_sub measurableSet_Ioc measurableSet_Ioi
      (A₁ := fun r ↦ ((T t r).comp (P r)).comp (B r))
      (A₂ := fun r ↦ (contEvolBack T P t r).comp (B r)) (f := fwdIter T B P s ξ)
      (hgeom.mul_right Cξ) (integrableOn_const (C := N * c) (hs := measure_Ioc_lt_top.ne))
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hdich.1) t).const_mul (N * c * Real.exp (ν * t)))
      (fun k r hr ↦ hnorm_iter ξ k r hr.1.le) (fun k r hr ↦ hnorm_iter ξ k r (ht.trans hr.le))
      (fun k ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
        (intervalIntegrable_evol_proj_comp hI_up hT hdich hs ht
          ((hB_cont.mono fun _ (hr : _ ∈ Icc s t) ↦ hI_up hr.1 hs).clm_apply
            ((hiter ξ k).1.mono Icc_subset_Ici_self))))
      (fun k ↦ integrableOn_Ioi_contEvolBack_comp hI_up hT hdich ht_mem
        ((hB_cont.mono fun _ (hr : _ ∈ Ici t) ↦ hI_up hr ht_mem).clm_apply
          ((hiter ξ k).1.mono (Ici_subset_Ici.mpr ht)))
        (C := c * (q ^ k * Cξ)) fun r hr ↦ (hB_iter_le ξ k r (ht.trans hr)).trans_eq (by ring))
      (fun k r hr ↦ by
        change ‖T t r (P r (B r (fwdIter T B P s ξ k r)))‖ ≤ (q ^ k * Cξ) * (N * c)
        refine (((ContinuousLinearMap.le_opNorm ((T t r).comp (P r)) _).trans
          (mul_le_mul_of_nonneg_right (exp_dichotomy_fwd_bound hdich ht_mem (hI_up hr.1.le hs)
            hr.2) (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left (hB_iter_le ξ k r hr.1.le)
              (by positivity))).trans ?_
        rw [show -ν * (t - r) = 0 + -ν * (t - r) by ring, evol_pert_exp_cancel, Real.exp_zero,
          mul_one]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
          (exp_neg_mul_sub_le_one hdich.1.le hr.2))
          (mul_nonneg (pow_nonneg hq_nn k) (adaptedDichotomyNorm_nonneg hI_up hT hdich hs _)))
      (fun k r hr ↦ by
        change ‖contEvolBack T P t r (B r (fwdIter T B P s ξ k r))‖ ≤ _
        refine (((ContinuousLinearMap.le_opNorm (contEvolBack T P t r) _).trans
          (mul_le_mul_of_nonneg_right (exp_dichotomy_bwd_bound hdich ht_mem (hI_up hr.le ht_mem)
            hr.le) (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left
              (hB_iter_le ξ k r (ht.trans hr.le)) (by positivity))).trans_eq ?_
        rw [show -ν * (r - t) = ν * t + -ν * r by ring]; exact evol_pert_exp_cancel)
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [fwdSol, (hsum_norm ξ t ht).of_norm.tsum_eq_zero_add]
    simp only [fwdIter, lpFwdOp_def, intervalIntegral.integral_of_le ht]
    change T t s (P s ξ) + ∑' k : ℕ, ((∫ r in Ioc s t, _) - ∫ r in Ioi t, _) =
      T t s (P s ξ) + ((∫ r in Ioc s t, T t r (P r (B r (fwdSol T B P s ξ r)))) -
        ∫ r in Ioi t, contEvolBack T P t r (B r (fwdSol T B P s ξ r)))
    exact congrArg (T t s (P s ξ) + ·) hcomm
  exact ⟨hcont, hbound, hfp, hadd, hsmul, huniq hfp⟩

/-- Backward Lyapunov–Perron Picard iterates on $I \cap (-\infty, s]$. -/
noncomputable def bwdIter (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X)
    (s : ℝ) (η : X) : ℕ → ℝ → X
  | 0 => fun t ↦ contEvolBack T P t s η
  | k + 1 => lpBwdOp I T B P s (bwdIter I T B P s η k)

omit [CompleteSpace X] in
@[simp, grind =] lemma bwdIter_zero (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X)
    (s : ℝ) (η : X) (t : ℝ) : bwdIter I T B P s η 0 t = contEvolBack T P t s η := rfl

omit [CompleteSpace X] in
@[simp, grind =] lemma bwdIter_succ (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X)
    (s : ℝ) (η : X) (k : ℕ) (t : ℝ) :
    bwdIter I T B P s η (k + 1) t = lpBwdOp I T B P s (bwdIter I T B P s η k) t := rfl

/-- Backward Lyapunov–Perron fixed-point solution family on $I \cap (-\infty, s]$. -/
noncomputable def bwdSol (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X)
    (s : ℝ) (η : X) (t : ℝ) : X := ∑' k : ℕ, bwdIter I T B P s η k t

omit [CompleteSpace X] in
lemma bwdSol_def (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X) (s : ℝ) (η : X)
    (t : ℝ) : bwdSol I T B P s η t = ∑' k : ℕ, bwdIter I T B P s η k t := rfl

omit [CompleteSpace X] in
private lemma continuousOn_contEvolBack_fst {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N s : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hs : s ∈ I) (η : X) : ContinuousOn (fun t ↦ contEvolBack T P t s η) (I ∩ Iic s) :=
  fun t₀ ht₀ ↦ by
  obtain ⟨a, ha, hat₀, hmem⟩ := exists_lower_nhdsWithin hI_up ht₀
  exact (((hT.continuousOn ha _).mono fun _ (ht : _ ∈ Icc a s) ↦ ⟨hI_up ht.1 ha, ht.1⟩).congr
    (fun t ht ↦ (evol_apply_contEvolBack hT hdich ha (hI_up ht.1 ha) hs ht.1 ht.2 η).symm) t₀
      ⟨hat₀, ht₀.2⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))

/-- Continuity, exponential decay, fixed-point equation, linearity, and uniqueness of `bwdSol`. -/
lemma bwdSol_props {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c α s : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hsmall : 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2) (hs : s ∈ I) :
    let q := 4 * c * N * ν / (ν ^ 2 - α ^ 2)
    (∀ η, ContinuousOn (bwdSol I T B P s η) (I ∩ Iic s)) ∧
    (∀ η t, t ∈ I ∩ Iic s → adaptedDichotomyNorm I T P ν t (bwdSol I T B P s η t) ≤
      (1 - q)⁻¹ * adaptedDichotomyNorm I T P ν s ((ContinuousLinearMap.id ℝ X - P s) η) *
        Real.exp (-α * (s - t))) ∧
    (∀ η t, t ∈ I ∩ Iic s → bwdSol I T B P s η t =
      contEvolBack T P t s η + lpBwdOp I T B P s (bwdSol I T B P s η) t) ∧
    (∀ η₁ η₂ t, t ∈ I ∩ Iic s → bwdSol I T B P s (η₁ + η₂) t =
      bwdSol I T B P s η₁ t + bwdSol I T B P s η₂ t) ∧
    (∀ (a : ℝ) η t, t ∈ I ∩ Iic s → bwdSol I T B P s (a • η) t = a • bwdSol I T B P s η t) ∧
    (∀ η w, ContinuousOn w (I ∩ Iic s) →
      (∃ Cw, ∀ t ∈ I ∩ Iic s, adaptedDichotomyNorm I T P ν t (w t) ≤ Cw * Real.exp (-α * (s - t))) →
      (∀ t ∈ I ∩ Iic s, w t = contEvolBack T P t s η + lpBwdOp I T B P s w t) →
      ∀ t ∈ I ∩ Iic s, w t = bwdSol I T B P s η t) := by
  intro q
  have hc : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (B s)).trans (hB_bound s hs)) (Real.exp_pos _)
  have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
  have hden_pos : 0 < ν ^ 2 - α ^ 2 := by nlinarith [hdich.1]
  have hq_nn : 0 ≤ q := div_nonneg (by positivity [hdich.1]) hden_pos.le
  have hq_lt : q < 1 := by
    linarith [(div_le_iff₀ hden_pos).mpr (by linarith : 4 * c * N * ν ≤ 1 / 2 * (ν ^ 2 - α ^ 2))]
  have hgeom : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq_nn hq_lt
  set Qs : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - P s
  obtain ⟨hiter, hnorm_iter, hsum_norm, hcont, hbound, hadd, hsmul, huniq⟩ :=
    lpSeries_props (I := I) (S := I ∩ Iic s) hI_up inter_subset_left hT hdich hq_nn hq_lt
      (E := fun t ↦ Real.exp (-α * (s - t))) (fun _ _ ↦ Real.exp_nonneg _)
      (fun t ht ↦ exp_neg_mul_sub_le_one hα_pos.le ht.2)
      (C₀ := fun η ↦ adaptedDichotomyNorm I T P ν s (Qs η))
      (fun _ ↦ adaptedDichotomyNorm_nonneg hI_up hT hdich hs _)
      (by simp [adaptedDichotomyNorm_zero I T P ν hs])
      (base := fun η t ↦ contEvolBack T P t s η) (Φ := lpBwdOp I T B P s)
      (fun η ↦ continuousOn_contEvolBack_fst hI_up hT hdich hs η)
      (fun η t ht ↦ by
        rw [(DFunLike.congr_fun (contEvolBack_comp_id_sub_proj T P t s) η).symm]
        exact ((adaptedDichotomyNorm_contEvolBack_le hI_up hT hdich ht.1 ht.2 _).trans
          (mul_le_mul_of_nonneg_right (exp_neg_mul_sub_mono hα_lt.le ht.2)
            (adaptedDichotomyNorm_nonneg hI_up hT hdich hs _))).trans_eq (mul_comm _ _))
      (fun _ _ _ _ _ ↦ by simp)
      (fun {_} hK {_} hg hg_bd ↦ lpBwdOp_cont_and_bound hI_meas hI_up hT hdich hB_cont hB_bound
        hα_pos hα_lt hs hK hg hg_bd)
      (fun ht a _ _ _ hg₁ hg₂ h1 h2 hlin ↦
        lpBwdOp_linear hI_meas hI_up a hT hdich hB_cont hB_bound hs ht hg₁ hg₂ h1 h2 hlin)
      (iter := bwdIter I T B P s) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  have hB_iter_le : ∀ η k r, r ∈ I ∩ Iic s → ‖B r (bwdIter I T B P s η k r)‖ ≤
      (q ^ k * adaptedDichotomyNorm I T P ν s (Qs η)) * (c * Real.exp (-ε * |r|)) :=
    fun η k r hr ↦
      (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (hB_bound r hr.1) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hnorm_iter η k r hr) (by positivity))).trans_eq (by ring)
  have hfp : ∀ η t, t ∈ I ∩ Iic s → bwdSol I T B P s η t =
      contEvolBack T P t s η + lpBwdOp I T B P s (bwdSol I T B P s η) t := fun η t ht ↦ by
    set Cη := adaptedDichotomyNorm I T P ν s (Qs η)
    have hcomm := setIntegral_clm_tsum_sub (hI_meas.inter measurableSet_Iio) measurableSet_Ioc
      (A₁ := fun r ↦ ((T t r).comp (P r)).comp (B r))
      (A₂ := fun r ↦ (contEvolBack T P t r).comp (B r)) (f := bwdIter I T B P s η)
      (hgeom.mul_right Cη)
      (((integrableOn_exp_mul_Iic hdich.1 t).mono_set fun _ (hr : _ ∈ I ∩ Iio t) ↦
        hr.2.le).const_mul (N * c * Real.exp (-ν * t)))
      (integrableOn_const (C := N * c) (hs := measure_Ioc_lt_top.ne))
      (fun k r hr ↦ hnorm_iter η k r ⟨hr.1, hr.2.le.trans ht.2⟩)
      (fun k r hr ↦ hnorm_iter η k r ⟨hI_up hr.1.le ht.1, hr.2⟩)
      (fun k ↦ integrableOn_Iio_inter_evol_proj_comp hI_meas hI_up hT hdich ht.1
        ((hB_cont.mono inter_subset_left).clm_apply
          ((hiter η k).1.mono fun _ (hr : _ ∈ I ∩ Iic t) ↦ ⟨hr.1, hr.2.trans ht.2⟩))
        (C := c * (q ^ k * Cη)) fun r (hr : r ∈ I ∩ Iic t) ↦
          (hB_iter_le η k r ⟨hr.1, hr.2.trans ht.2⟩).trans_eq (by ring))
      (fun k ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mp
        (intervalIntegrable_contEvolBack_comp hI_up hT hdich ht.1 ht.2
          ((hB_cont.mono fun _ (hr : _ ∈ Icc t s) ↦ hI_up hr.1 ht.1).clm_apply
            ((hiter η k).1.mono fun _ (hr : _ ∈ Icc t s) ↦ ⟨hI_up hr.1 ht.1, hr.2⟩))))
      (fun k r hr ↦ by
        change ‖T t r (P r (B r (bwdIter I T B P s η k r)))‖ ≤ _
        refine (((ContinuousLinearMap.le_opNorm ((T t r).comp (P r)) _).trans
          (mul_le_mul_of_nonneg_right (exp_dichotomy_fwd_bound hdich ht.1 hr.1 hr.2.le)
            (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left
              (hB_iter_le η k r ⟨hr.1, hr.2.le.trans ht.2⟩) (by positivity))).trans_eq ?_
        rw [show -ν * (t - r) = -ν * t + ν * r by ring]; exact evol_pert_exp_cancel)
      (fun k r hr ↦ by
        change ‖contEvolBack T P t r (B r (bwdIter I T B P s η k r))‖ ≤ (q ^ k * Cη) * (N * c)
        refine (((ContinuousLinearMap.le_opNorm (contEvolBack T P t r) _).trans
          (mul_le_mul_of_nonneg_right (exp_dichotomy_bwd_bound hdich ht.1 (hI_up hr.1.le ht.1)
            hr.1.le) (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left
              (hB_iter_le η k r ⟨hI_up hr.1.le ht.1, hr.2⟩) (by positivity))).trans ?_
        rw [show -ν * (r - t) = 0 + -ν * (r - t) by ring, evol_pert_exp_cancel, Real.exp_zero,
          mul_one]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
          (exp_neg_mul_sub_le_one hdich.1.le hr.1.le))
          (mul_nonneg (pow_nonneg hq_nn k) (adaptedDichotomyNorm_nonneg hI_up hT hdich hs _)))
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [bwdSol, (hsum_norm η t ht).of_norm.tsum_eq_zero_add]
    simp only [bwdIter, lpBwdOp_def, intervalIntegral.integral_of_le ht.2]
    change contEvolBack T P t s η + ∑' k : ℕ, ((∫ r in I ∩ Iio t, _) - ∫ r in Ioc t s, _) =
      contEvolBack T P t s η +
        ((∫ r in I ∩ Iio t, T t r (P r (B r (bwdSol I T B P s η r)))) -
          ∫ r in Ioc t s, contEvolBack T P t r (B r (bwdSol I T B P s η r)))
    exact congrArg (contEvolBack T P t s η + ·) hcomm
  exact ⟨hcont, hbound, hfp, hadd, hsmul, huniq hfp⟩

end LyapunovPerronFixedPoints

end Dynamics
