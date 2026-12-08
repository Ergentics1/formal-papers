module

public import PaperLib.Dynamics.NonautonomousDichotomy.LyapunovPerron

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import TauCeti.Analysis.ODE.Gronwall

/-!
# Robustness of Nonuniform Exponential and General $\mu$-Dichotomies

This module proves quantitative and existential robustness of continuous-time nonuniform
exponential dichotomies and general $\mu$-dichotomies on $[0, \infty)$ and $\mathbb{R}$ under
small continuous operator perturbations satisfying the variation-of-constants equation.

## Main declarations

- `Dynamics.hasContMuDichotomyOn_of_exp_perturbation`,
  `Dynamics.hasContMuDichotomyOn_Ici_exp_of_perturbation`,
  `Dynamics.exists_small_perturbation_hasContMuDichotomyOn_Ici_exp`,
  `Dynamics.hasContMuDichotomyOn_univ_exp_of_perturbation`,
  `Dynamics.exists_small_perturbation_hasContMuDichotomyOn_univ_exp`,
  `Dynamics.exists_small_perturbation_hasContMuDichotomyOn_univ_exp_abs`: quantitative and
  existential robustness of nonuniform exponential dichotomies on upper-set intervals,
  $[0, \infty)$, and $\mathbb{R}$.
- `Dynamics.hasContMuDichotomyOn_Ici_of_perturbation`,
  `Dynamics.exists_small_perturbation_hasContMuDichotomyOn_Ici`,
  `Dynamics.hasContMuDichotomyOn_univ_of_perturbation`,
  `Dynamics.exists_small_perturbation_hasContMuDichotomyOn_univ`: robustness of general
  $\mu$-dichotomies along $C^1$ growth rates with strictly positive derivative on $[0, \infty)$
  and $\mathbb{R}$.
- `Dynamics.hasContMuDichotomyOn_expContractionEvol_perturbed`,
  `Dynamics.not_hasContMuDichotomyOn_expContractionEvol_add_id`: positive and negative
  `[Nontrivial]` witnesses demonstrating non-vacuity and sharpness of the smallness condition.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace Dynamics

/-! ### 1. Variation-of-constants link, Neumann isomorphism, and perturbed projections -/

section PerturbedProjectionsAndDichotomy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] in
private lemma mul_exp_split {C a b : ℝ} :
    C * Real.exp (a + b) = C * Real.exp a * Real.exp b := by
  rw [Real.exp_add, mul_assoc]

omit [CompleteSpace X] in
private lemma evol_split_proj_add_contEvolBack {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X}
    {P : ℝ → X →L[ℝ] X} {ν ε N s r t : ℝ} (hT : IsEvolutionFamilyOn I T)
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hs : s ∈ I) (hr : r ∈ I) (ht : t ∈ I) (hsr : s ≤ r) (hrt : r ≤ t) (v : X) :
    T t r (P r v) + T t s (contEvolBack T P s r v) = T t r v := by
  rw [← hT.comp_apply ht hr hs hsr hrt, evol_apply_contEvolBack hT hdich hs hr hr hsr le_rfl,
    contEvolBack_self (hT.diag hr) (hdich.2.2.2.1 r hr), ← map_add, sub_apply,
    ContinuousLinearMap.id_apply, add_sub_cancel]

omit [CompleteSpace X] in
private lemma intervalIntegrable_evol_comp {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N s t : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hs : s ∈ I) (hst : s ≤ t) {g : ℝ → X} (hg : ContinuousOn g (Icc s t)) :
    IntervalIntegrable (fun r ↦ T t r (g r)) volume s t := by
  have ht : t ∈ I := hI_up hst hs
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
    (intervalIntegrable_evol_proj_comp hI_up hT hdich hs hst hg)
  have h2 := (T t s).integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
    (intervalIntegrable_contEvolBack_comp hI_up hT hdich hs hst hg))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  exact (h1.add h2).congr_fun
    (fun r hr ↦ evol_split_proj_add_contEvolBack hT hdich hs (hI_up hr.1.le hs) ht hr.1.le hr.2 _)
    measurableSet_Ioc

private lemma sum_proj_add_contEvolBack_integral {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N s τ : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hs : s ∈ I) (hτ : s ≤ τ) {g : ℝ → X} (hg : ContinuousOn g (Icc s τ)) :
    (∫ r in s..τ, T τ r (P r (g r))) + T τ s (∫ r in s..τ, contEvolBack T P s r (g r)) =
      ∫ r in s..τ, T τ r (g r) := by
  have hi1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mp
    (intervalIntegrable_evol_proj_comp hI_up hT hdich hs hτ hg)
  have hi2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mp
    (intervalIntegrable_contEvolBack_comp hI_up hT hdich hs hτ hg)
  rw [intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ,
    intervalIntegral.integral_of_le hτ, ← (T τ s).integral_comp_comm hi2,
    ← integral_add hi1 ((T τ s).integrable_comp hi2)]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
    evol_split_proj_add_contEvolBack hT hdich hs (hI_up hr.1.le hs) (hI_up hτ hs) hr.1.le hr.2 _

private lemma eq_zero_of_eq_integral_evol_pert {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N s₀ t₁ : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hs₀ : s₀ ∈ I) {z : ℝ → X} (hz_cont : ContinuousOn z (Icc s₀ t₁))
    (hz_eq : ∀ t ∈ Icc s₀ t₁, z t = ∫ r in s₀..t, T t r (B r (z r))) :
    ∀ t ∈ Icc s₀ t₁, z t = 0 := by
  have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hB_cont.mono fun _ (hr : _ ∈ Icc s₀ t₁) ↦ hI_up hr.1 hs₀)
  obtain ⟨MT, hMT_nn, hMT⟩ := exists_opNorm_bound_evol hI_up hT hs₀ (t₁ := t₁)
  set C := (N * Real.exp (ε * max |s₀| |t₁|) + MT * N * Real.exp (ε * max |s₀| |t₁|)) * max MB 0
  have hnorm_le : ∀ t ∈ Icc s₀ t₁, ‖z t‖ ≤ 0 + C * ∫ r in s₀..t, ‖z r‖ := fun t ht ↦ by
    have ht_mem : t ∈ I := hI_up ht.1 hs₀
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
      (intervalIntegrable_evol_comp hI_up hT hdich hs₀ ht.1
        ((hB_cont.mono fun _ (hr : _ ∈ Icc s₀ t) ↦ hI_up hr.1 hs₀).clm_apply
          (hz_cont.mono (Icc_subset_Icc_right ht.2))))
    have hznorm_int : IntegrableOn (fun r ↦ C * ‖z r‖) (Ioc s₀ t) :=
      (((hz_cont.mono (Icc_subset_Icc_right ht.2)).norm.const_mul C).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    rw [hz_eq t ht, zero_add, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint.norm hznorm_int ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_mem : r ∈ I := hI_up hr.1.le hs₀
    have hrmax : |r| ≤ max |s₀| |t₁| := abs_le.mpr
      ⟨by linarith [neg_abs_le s₀, le_max_left |s₀| |t₁|, hr.1],
       by linarith [le_abs_self t₁, le_max_right |s₀| |t₁|, hr.2.trans ht.2]⟩
    have h1 := exp_dichotomy_fwd_apply_le hdich ht_mem hr_mem hr.2 hrmax (B r (z r))
    have h2 : ‖T t s₀ (contEvolBack T P s₀ r (B r (z r)))‖ ≤
        MT * N * Real.exp (ε * max |s₀| |t₁|) * ‖B r (z r)‖ :=
      (((ContinuousLinearMap.le_opNorm (T t s₀) _).trans
        (mul_le_mul_of_nonneg_right (hMT t ht) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left
          (exp_dichotomy_bwd_apply_le hdich hs₀ hr_mem hr.1.le hrmax (B r (z r))) hMT_nn)).trans_eq
        (by ring)
    have hBz : ‖B r (z r)‖ ≤ max MB 0 * ‖z r‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((hMB r ⟨hr.1.le, hr.2.trans ht.2⟩).trans (le_max_left _ _)) (norm_nonneg _))
    rw [← evol_split_proj_add_contEvolBack hT hdich hs₀ hr_mem ht_mem hr.1.le hr.2]
    exact (((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (add_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left hBz (by positivity)).trans_eq (by ring))
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hz_cont.norm (by positivity) hnorm_le
  exact fun t ht ↦ norm_le_zero_iff.mp (by simpa using hgron t ht)

private lemma voc_eq_evol {I : Set ℝ} (hI_up : IsUpperSet I)
    {T T_B : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N t₁ t₂ : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hTB : IsEvolutionFamilyOn I T_B)
    (hpert : IsPerturbedEvolOn I T B T_B)
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (ht₁ : t₁ ∈ I) (ht₁₂ : t₁ ≤ t₂) {u : ℝ → X}
    (hu_cont : ContinuousOn u (Icc t₁ t₂))
    (hu_voc : ∀ τ ∈ Icc t₁ t₂, u τ = T τ t₁ (u t₁) + ∫ r in t₁..τ, T τ r (B r (u r))) :
    T_B t₂ t₁ (u t₁) = u t₂ := by
  let z : ℝ → X := fun τ ↦ T_B τ t₁ (u t₁) - u τ
  have hz_cont : ContinuousOn z (Icc t₁ t₂) :=
    ((hTB.continuousOn ht₁ (u t₁)).mono fun _ (hτ : _ ∈ Icc t₁ t₂) ↦ ⟨hI_up hτ.1 ht₁, hτ.1⟩).sub
      hu_cont
  have hz_eq : ∀ τ ∈ Icc t₁ t₂, z τ = ∫ r in t₁..τ, T τ r (B r (z r)) := fun τ hτ ↦ by
    have hint_TB := intervalIntegrable_evol_comp hI_up hT hdich ht₁ hτ.1
      ((hB_cont.mono fun _ (hr : _ ∈ Icc t₁ τ) ↦ hI_up hr.1 ht₁).clm_apply
        ((hTB.continuousOn ht₁ (u t₁)).mono fun _ (hr : _ ∈ Icc t₁ τ) ↦ ⟨hI_up hr.1 ht₁, hr.1⟩))
    have hint_u := intervalIntegrable_evol_comp hI_up hT hdich ht₁ hτ.1
      ((hB_cont.mono fun _ (hr : _ ∈ Icc t₁ τ) ↦ hI_up hr.1 ht₁).clm_apply
        (hu_cont.mono (Icc_subset_Icc_right hτ.2)))
    change T_B τ t₁ (u t₁) - u τ = _
    rw [hpert.eq_add_integral (hI_up hτ.1 ht₁) ht₁ hτ.1 (u t₁), hu_voc τ hτ,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint_TB hint_u]
    exact intervalIntegral.integral_congr fun r _ ↦ by simp only [z, map_sub]
  exact sub_eq_zero.mp (eq_zero_of_eq_integral_evol_pert hI_up hT hdich hB_cont ht₁ hz_cont
    hz_eq t₂ ⟨ht₁₂, le_rfl⟩)

private lemma fwdSol_eq_evol {I : Set ℝ} (hI_up : IsUpperSet I)
    {T T_B : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c α s t : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hTB : IsEvolutionFamilyOn I T_B)
    (hpert : IsPerturbedEvolOn I T B T_B)
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hsmall : 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2)
    (hs : s ∈ I) (hst : s ≤ t) (ξ : X) :
    T_B t s (fwdSol T B P s ξ s) = fwdSol T B P s ξ t := by
  obtain ⟨hcont, hbound, hfp, -, -, -⟩ :=
    fwdSol_props hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall hs
  let u := fwdSol T B P s ξ
  set q := 4 * c * N * ν / (ν ^ 2 - α ^ 2)
  have hden_pos : 0 < ν ^ 2 - α ^ 2 := by nlinarith [hdich.1]
  have hq_lt : q < 1 := by
    linarith [(div_le_iff₀ hden_pos).mpr (by linarith : 4 * c * N * ν ≤ 1 / 2 * (ν ^ 2 - α ^ 2))]
  have hBu_cont : ContinuousOn (fun r ↦ B r (u r)) (Ici s) :=
    (hB_cont.mono fun _ (hr : _ ∈ Ici s) ↦ hI_up hr hs).clm_apply (hcont ξ)
  have hBu_bd : ∀ r ≥ s,
      ‖B r (u r)‖ ≤ (c * ((1 - q)⁻¹ * adaptedDichotomyNorm I T P ν s (P s ξ))) *
        Real.exp (-ε * |r|) := fun r hr ↦
    pert_apply_norm_le hI_up hT hdich hB_bound (hI_up hr hs)
      (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_lt.le))
        (adaptedDichotomyNorm_nonneg hI_up hT hdich hs _))
      (exp_neg_mul_sub_le_one hα_pos.le hr) (hbound ξ r hr)
  refine voc_eq_evol hI_up hT hTB hpert hdich hB_cont hs hst
    ((hcont ξ).mono Icc_subset_Ici_self) fun τ hτ ↦ ?_
  have hus : u s = P s ξ - ∫ r in Ioi s, contEvolBack T P s r (B r (u r)) := by
    have h1 := hfp ξ s le_rfl
    rwa [lpFwdOp_def, intervalIntegral.integral_same, zero_sub, hT.diag hs,
      ContinuousLinearMap.id_apply, ← sub_eq_add_neg] at h1
  have huτ := hfp ξ τ hτ.1
  rw [lpFwdOp_def] at huτ; change u τ = T τ s (u s) + ∫ r in s..τ, T τ r (B r (u r))
  change u τ = T τ s (P s ξ) + (_ - _) at huτ
  rw [huτ, backwardIntegral_Ioi_eq_evol hI_up hT hdich hs hτ.1 hBu_cont hBu_bd, hus, map_sub,
    map_sub, ← sum_proj_add_contEvolBack_integral hI_up hT hdich hs hτ.1
      (hBu_cont.mono Icc_subset_Ici_self)]; abel

private lemma setIntegral_Iio_inter_split {I : Set ℝ} (hI_meas : MeasurableSet I)
    (hI_up : IsUpperSet I) {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N t₁ τ C : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (ht₁ : t₁ ∈ I) (hτ : t₁ ≤ τ) {g : ℝ → X} (hg : ContinuousOn g (I ∩ Iic τ))
    (hg_bd : ∀ r ∈ I ∩ Iic τ, ‖g r‖ ≤ C * Real.exp (-ε * |r|)) :
    (∫ r in I ∩ Iio τ, T τ r (P r (g r))) =
      T τ t₁ (∫ r in I ∩ Iio t₁, T t₁ r (P r (g r))) + ∫ r in t₁..τ, T τ r (P r (g r)) := by
  have hτ_mem : τ ∈ I := hI_up hτ ht₁
  have hset : I ∩ Iio τ = (I ∩ Iio t₁) ∪ Ico t₁ τ := Set.ext fun r ↦
    ⟨fun ⟨hrI, hrτ⟩ ↦ (lt_or_ge r t₁).imp (fun h ↦ ⟨hrI, h⟩) (fun h ↦ ⟨h, hrτ⟩),
     fun h ↦ h.elim (fun ⟨hrI, hrt₁⟩ ↦ ⟨hrI, hrt₁.trans_le hτ⟩)
       (fun ⟨hrt₁, hrτ⟩ ↦ ⟨hI_up hrt₁ ht₁, hrτ⟩)⟩
  have hint_τ := integrableOn_Iio_inter_evol_proj_comp hI_meas hI_up hT hdich hτ_mem hg hg_bd
  have hint_t₁ := integrableOn_Iio_inter_evol_proj_comp hI_meas hI_up hT hdich ht₁
    (hg.mono fun _ (hr : _ ∈ I ∩ Iic t₁) ↦ ⟨hr.1, hr.2.trans hτ⟩)
    (fun r hr ↦ hg_bd r ⟨hr.1, hr.2.trans hτ⟩)
  have hcomp1 : (∫ r in I ∩ Iio t₁, T τ r (P r (g r))) =
      T τ t₁ (∫ r in I ∩ Iio t₁, T t₁ r (P r (g r))) := by
    rw [← (T τ t₁).integral_comp_comm hint_t₁]
    exact setIntegral_congr_fun (hI_meas.inter measurableSet_Iio) fun r hr ↦
      (hT.comp_apply hτ_mem ht₁ hr.1 hr.2.le hτ _).symm
  have hdisj : Disjoint (I ∩ Iio t₁) (Ico t₁ τ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [hset, setIntegral_union hdisj measurableSet_Ico
    (hint_τ.mono_set (hset ▸ subset_union_left)) (hint_τ.mono_set (hset ▸ subset_union_right)),
    hcomp1, intervalIntegral.integral_of_le hτ, setIntegral_congr_set Ico_ae_eq_Ioc]

private lemma bwdSol_eq_evol {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_up : IsUpperSet I)
    {T T_B : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c α s t₁ t₂ : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hTB : IsEvolutionFamilyOn I T_B)
    (hpert : IsPerturbedEvolOn I T B T_B)
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hsmall : 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2)
    (hs : s ∈ I) (ht₁ : t₁ ∈ I) (ht₁₂ : t₁ ≤ t₂) (ht₂s : t₂ ≤ s) (η : X) :
    T_B t₂ t₁ (bwdSol I T B P s η t₁) = bwdSol I T B P s η t₂ := by
  obtain ⟨hcont, hbound, hfp, -, -, -⟩ :=
    bwdSol_props hI_meas hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall hs
  let v := bwdSol I T B P s η
  set q := 4 * c * N * ν / (ν ^ 2 - α ^ 2)
  have hden_pos : 0 < ν ^ 2 - α ^ 2 := by nlinarith [hdich.1]
  have hq_lt : q < 1 := by
    linarith [(div_le_iff₀ hden_pos).mpr (by linarith : 4 * c * N * ν ≤ 1 / 2 * (ν ^ 2 - α ^ 2))]
  have hBv_cont : ContinuousOn (fun r ↦ B r (v r)) (I ∩ Iic s) :=
    (hB_cont.mono inter_subset_left).clm_apply (hcont η)
  have hBv_bd : ∀ r ∈ I ∩ Iic s,
      ‖B r (v r)‖ ≤ (c * ((1 - q)⁻¹ * adaptedDichotomyNorm I T P ν s
        ((ContinuousLinearMap.id ℝ X - P s) η))) * Real.exp (-ε * |r|) := fun r hr ↦
    pert_apply_norm_le hI_up hT hdich hB_bound hr.1
      (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_lt.le))
        (adaptedDichotomyNorm_nonneg hI_up hT hdich hs _))
      (exp_neg_mul_sub_le_one hα_pos.le hr.2) (hbound η r hr)
  refine voc_eq_evol hI_up hT hTB hpert hdich hB_cont ht₁ ht₁₂
    ((hcont η).mono fun _ (hτ : _ ∈ Icc t₁ t₂) ↦ ⟨hI_up hτ.1 ht₁, hτ.2.trans ht₂s⟩) fun τ hτ ↦ ?_
  have hτ_mem : τ ∈ I := hI_up hτ.1 ht₁
  have hτs : τ ≤ s := hτ.2.trans ht₂s
  have hf1 := setIntegral_Iio_inter_split hI_meas hI_up hT hdich ht₁ hτ.1
    (hBv_cont.mono fun _ (hr : _ ∈ I ∩ Iic τ) ↦ ⟨hr.1, hr.2.trans hτs⟩)
    (fun r hr ↦ hBv_bd r ⟨hr.1, hr.2.trans hτs⟩)
  have hbv_s := intervalIntegrable_contEvolBack_comp hI_up hT hdich ht₁ (hτ.1.trans hτs)
    (hBv_cont.mono fun _ (hr : _ ∈ Icc t₁ s) ↦ ⟨hI_up hr.1 ht₁, hr.2⟩)
  have hi_t₁τ := hbv_s.mono_set
    (by rw [uIcc_of_le hτ.1, uIcc_of_le (hτ.1.trans hτs)]; exact Icc_subset_Icc_right hτs)
  have hi_τs := hbv_s.mono_set
    (by rw [uIcc_of_le hτs, uIcc_of_le (hτ.1.trans hτs)]; exact Icc_subset_Icc_left hτ.1)
  have hb1 : T τ t₁ (∫ r in t₁..s, contEvolBack T P t₁ r (B r (v r))) -
      (∫ r in τ..s, contEvolBack T P τ r (B r (v r))) =
      T τ t₁ (∫ r in t₁..τ, contEvolBack T P t₁ r (B r (v r))) := by
    have hcb_τ : T τ t₁ (∫ r in τ..s, contEvolBack T P t₁ r (B r (v r))) =
        ∫ r in τ..s, contEvolBack T P τ r (B r (v r)) := by
      have hi_τs' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hτs).mp hi_τs
      rw [intervalIntegral.integral_of_le hτs, intervalIntegral.integral_of_le hτs,
        ← (T τ t₁).integral_comp_comm hi_τs']
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
        evol_apply_contEvolBack hT hdich ht₁ hτ_mem (hI_up hr.1.le hτ_mem) hτ.1 hr.1.le _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_t₁τ hi_τs, map_add, hcb_τ,
      add_sub_cancel_right]
  have hvτ := hfp η τ ⟨hτ_mem, hτs⟩; have hvt₁ := hfp η t₁ ⟨ht₁, hτ.1.trans hτs⟩
  rw [lpBwdOp_def] at hvτ hvt₁
  change v τ = T τ t₁ (v t₁) + ∫ r in t₁..τ, T τ r (B r (v r))
  change v τ = contEvolBack T P τ s η + ((∫ r in I ∩ Iio τ, T τ r (P r (B r (v r)))) -
    ∫ r in τ..s, contEvolBack T P τ r (B r (v r))) at hvτ
  change v t₁ = contEvolBack T P t₁ s η + ((∫ r in I ∩ Iio t₁, T t₁ r (P r (B r (v r)))) -
    ∫ r in t₁..s, contEvolBack T P t₁ r (B r (v r))) at hvt₁
  rw [hvτ, hvt₁, map_add, map_sub, (evol_apply_contEvolBack hT hdich ht₁ hτ_mem hs hτ.1 hτs η).symm,
    hf1, ← sum_proj_add_contEvolBack_integral hI_up hT hdich ht₁ hτ.1
      (hBv_cont.mono fun _ (hr : _ ∈ Icc t₁ τ) ↦ ⟨hI_up hr.1 ht₁, hr.2.trans hτs⟩), ← hb1]; abel

/-- Invertibility of `id + R` when `R` is a strict contraction in `adaptedDichotomyNorm`. -/
private lemma exists_neumann_inv {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N γ s : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hs : s ∈ I) (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1) (R : X →L[ℝ] X)
    (hR : ∀ x, adaptedDichotomyNorm I T P ν s (R x) ≤ γ * adaptedDichotomyNorm I T P ν s x) :
    ∃ J_inv : X →L[ℝ] X,
      (ContinuousLinearMap.id ℝ X + R).comp J_inv = ContinuousLinearMap.id ℝ X ∧
      J_inv.comp (ContinuousLinearMap.id ℝ X + R) = ContinuousLinearMap.id ℝ X ∧
      ∀ x, adaptedDichotomyNorm I T P ν s (J_inv x) ≤
        (1 - γ)⁻¹ * adaptedDichotomyNorm I T P ν s x := by
  have hiter_ad : ∀ (k : ℕ) (x : X), adaptedDichotomyNorm I T P ν s (((-R) ^ k) x) ≤
      γ ^ k * adaptedDichotomyNorm I T P ν s x := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [show ((-R) ^ (k + 1)) x = -R (((-R) ^ k) x) by
          rw [pow_succ', mul_apply_eq_comp, neg_apply],
        adaptedDichotomyNorm_neg hI_up hdich hs]
      exact ((hR _).trans (mul_le_mul_of_nonneg_left (ih x) hγ_nn)).trans_eq
        (by rw [pow_succ']; ring)
  have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
  have hgeom : Summable (fun k : ℕ ↦ γ ^ k) := summable_geometric_of_lt_one hγ_nn hγ_lt
  have hsum_op : Summable (fun k : ℕ ↦ (-R) ^ k) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
        (((norm_le_adaptedDichotomyNorm hI_up hT hdich hs _).trans (hiter_ad k x)).trans
          (mul_le_mul_of_nonneg_left (adaptedDichotomyNorm_le hI_up hdich hs x)
            (pow_nonneg hγ_nn k))).trans_eq (by ring))
      (hgeom.mul_right (2 * N * Real.exp (ε * |s|)))).of_norm
  set J_inv : X →L[ℝ] X := ∑' k : ℕ, (-R) ^ k
  have hsum_x : ∀ x, Summable (fun k : ℕ ↦ ‖((-R) ^ k) x‖) := fun x ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_le_adaptedDichotomyNorm hI_up hT hdich hs _).trans (hiter_ad k x))
      (hgeom.mul_right _)
  have hstep : ∀ x, J_inv x = x + ∑' k : ℕ, ((-R) ^ (k + 1)) x := fun x ↦ by
    rw [show J_inv x = ∑' k : ℕ, ((-R) ^ k) x from tsum_apply hsum_op x,
      (hsum_x x).of_norm.tsum_eq_zero_add]; simp
  have hleft : (ContinuousLinearMap.id ℝ X + R).comp J_inv = ContinuousLinearMap.id ℝ X := by
    ext x; simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply]
    have hRx : R (J_inv x) = ∑' k : ℕ, R (((-R) ^ k) x) := by
      rw [show J_inv x = ∑' k : ℕ, ((-R) ^ k) x from tsum_apply hsum_op x]
      exact R.map_tsum (hsum_x x).of_norm
    have hsum_Rx : Summable (fun k : ℕ ↦ R (((-R) ^ k) x)) :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun _ ↦ R.le_opNorm _) ((hsum_x x).mul_left ‖R‖)).of_norm
    rw [hRx, hstep x, add_assoc,
      ← ((summable_nat_add_iff 1).mpr (hsum_x x).of_norm).tsum_add hsum_Rx]
    have h0 : ∀ k : ℕ, ((-R) ^ (k + 1)) x + R (((-R) ^ k) x) = 0 := fun k ↦ by
      rw [pow_succ', mul_apply_eq_comp, neg_apply, neg_add_cancel]
    simp [h0]
  have hright : J_inv.comp (ContinuousLinearMap.id ℝ X + R) = ContinuousLinearMap.id ℝ X := by
    ext x; simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply]
    rw [map_add, hstep x,
      show J_inv (R x) = ∑' k : ℕ, ((-R) ^ k) (R x) from tsum_apply hsum_op (R x), add_assoc,
      ← ((summable_nat_add_iff 1).mpr (hsum_x x).of_norm).tsum_add
        (hsum_x (R x)).of_norm]
    have h0 : ∀ k : ℕ, ((-R) ^ (k + 1)) x + ((-R) ^ k) (R x) = 0 := fun k ↦ by
      rw [pow_succ, mul_apply_eq_comp, neg_apply, map_neg, neg_add_cancel]
    simp [h0]
  refine ⟨J_inv, hleft, hright, fun x ↦ ?_⟩
  rw [show J_inv x = ∑' k : ℕ, ((-R) ^ k) x from tsum_apply hsum_op x]
  exact (adaptedDichotomyNorm_tsum_le hI_up hdich hs (hsum_x x) (hgeom.mul_right _)
    (fun k ↦ hiter_ad k x)).trans_eq
    (by rw [tsum_mul_right, tsum_geometric_of_lt_one hγ_nn hγ_lt])

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma continuousOn_glued_bwd {I : Set ℝ} (hI_up : IsUpperSet I) {s t : ℝ} (hst : s ≤ t)
    {v f : ℝ → X} (hv : ContinuousOn v (I ∩ Iic s)) (hf : ContinuousOn f (Icc s t))
    (hvs : f s = v s) : ContinuousOn (fun r ↦ if r ≤ s then v r else f r) (I ∩ Iic t) :=
  fun r₀ hr₀ ↦ by
  rcases lt_trichotomy r₀ s with hlt | rfl | hgt
  · rw [ContinuousWithinAt, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact (((hv r₀ ⟨hr₀.1, hlt.le⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_nhdsWithin.mpr ⟨Iio s, isOpen_Iio, hlt,
        fun _ ⟨h1, h2⟩ ↦ ⟨h2.1, h1.le⟩⟩)))).congr'
      (Filter.Eventually.mono (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt))
        fun r (hr : r < s) ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hr.le h).symm))
  · have hleft : Tendsto (fun r ↦ if r ≤ r₀ then v r else f r) (𝓝[I ∩ Iic r₀] r₀) (𝓝 (v r₀)) :=
      (hv r₀ ⟨hr₀.1, le_rfl⟩).tendsto.congr'
        (eventually_nhdsWithin_of_forall fun r hr ↦
          (ite_eq_left_iff.mpr fun h ↦ absurd hr.2 h).symm)
    have hright : Tendsto (fun r ↦ if r ≤ r₀ then v r else f r) (𝓝[Icc r₀ t] r₀) (𝓝 (v r₀)) := by
      rw [← hvs]; exact (hf r₀ ⟨le_rfl, hst⟩).tendsto.congr'
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          dsimp only; by_cases heq : r ≤ r₀
          · obtain rfl : r = r₀ := le_antisymm heq hr.1
            rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hvs]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq])
    have hunion : I ∩ Iic t = (I ∩ Iic r₀) ∪ Icc r₀ t := Set.ext fun r ↦
      ⟨fun ⟨hrI, hrt⟩ ↦ (le_total r r₀).imp (fun h ↦ ⟨hrI, h⟩) (fun h ↦ ⟨h, hrt⟩),
       fun h ↦ h.elim (fun ⟨hrI, hrr₀⟩ ↦ ⟨hrI, hrr₀.trans hst⟩)
         (fun ⟨hrr₀, hrt⟩ ↦ ⟨hI_up hrr₀ hr₀.1, hrt⟩)⟩
    rw [ContinuousWithinAt, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hunion, nhdsWithin_union]
    exact tendsto_sup.mpr ⟨hleft, hright⟩
  · rw [ContinuousWithinAt, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    exact (((hf r₀ ⟨hgt.le, hr₀.2⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_nhdsWithin.mpr ⟨Ioi s, isOpen_Ioi, hgt,
        fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.2⟩⟩)))).congr'
      (Filter.Eventually.mono (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt))
        fun r (hr : s < r) ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr)).symm))

private lemma fwdSol_restrict {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c α s t τ : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hsmall : 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2)
    (hs : s ∈ I) (hst : s ≤ t) (htτ : t ≤ τ) (ξ : X) :
    fwdSol T B P s ξ τ = fwdSol T B P t (fwdSol T B P s ξ t) τ := by
  have ht : t ∈ I := hI_up hst hs
  obtain ⟨hcont_s, hbound_s, hfp_s, -, -, -⟩ :=
    fwdSol_props hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall hs
  obtain ⟨-, -, -, -, -, huniq_t⟩ :=
    fwdSol_props hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall ht
  let u := fwdSol T B P s ξ
  set q := 4 * c * N * ν / (ν ^ 2 - α ^ 2)
  have hden_pos : 0 < ν ^ 2 - α ^ 2 := by nlinarith [hdich.1]
  have hq_lt : q < 1 := by
    linarith [(div_le_iff₀ hden_pos).mpr (by linarith : 4 * c * N * ν ≤ 1 / 2 * (ν ^ 2 - α ^ 2))]
  have hBu_cont : ContinuousOn (fun r ↦ B r (u r)) (Ici s) :=
    (hB_cont.mono fun _ (hr : _ ∈ Ici s) ↦ hI_up hr hs).clm_apply (hcont_s ξ)
  have hBu_bd : ∀ r ≥ s, ‖B r (u r)‖ ≤
      (c * ((1 - q)⁻¹ * adaptedDichotomyNorm I T P ν s (P s ξ))) * Real.exp (-ε * |r|) :=
    fun r hr ↦
      pert_apply_norm_le hI_up hT hdich hB_bound (hI_up hr hs)
        (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_lt.le))
          (adaptedDichotomyNorm_nonneg hI_up hT hdich hs _))
        (exp_neg_mul_sub_le_one hα_pos.le hr) (hbound_s ξ r hr)
  refine huniq_t (u t) u ((hcont_s ξ).mono (Ici_subset_Ici.mpr hst))
    ⟨(1 - q)⁻¹ * adaptedDichotomyNorm I T P ν s (P s ξ) * Real.exp (-α * (t - s)), fun r hr ↦
      (hbound_s ξ r (hst.trans hr)).trans_eq (by
        rw [show -α * (r - s) = -α * (t - s) + -α * (r - t) by ring, mul_exp_split])⟩
    (fun r hr ↦ ?_) τ htτ
  have hr_mem : r ∈ I := hI_up hr ht
  have hut : P t (u t) = T t s (P s ξ) + ∫ v in s..t, T t v (P v (B v (u v))) := by
    have h1 := congrArg (P t) (hfp_s ξ t hst)
    rw [lpFwdOp_def] at h1; change P t (u t) = P t (T t s (P s ξ) + (_ - _)) at h1
    have hP0 : P t (∫ v in Ioi t, contEvolBack T P t v (B v (u v))) = 0 := by
      rw [← (P t).integral_comp_comm (integrableOn_Ioi_contEvolBack_comp hI_up hT hdich ht
        (hBu_cont.mono (Ici_subset_Ici.mpr hst)) fun v hv ↦ hBu_bd v (hst.trans hv))]
      simp only [proj_apply_contEvolBack, integral_zero]
    have hPi : P t (∫ v in s..t, T t v (P v (B v (u v)))) =
        ∫ v in s..t, T t v (P v (B v (u v))) := by
      rw [intervalIntegral.integral_of_le hst, ← (P t).integral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp (intervalIntegrable_evol_proj_comp
          hI_up hT hdich hs hst (hBu_cont.mono Icc_subset_Ici_self)))]
      exact setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
        have hc := DFunLike.congr_fun (hdich.2.2.2.2.1 t ht v (hI_up hv.1.le hs) hv.2) (B v (u v))
        simp only [ContinuousLinearMap.comp_apply] at hc
        change P t (T t v (P v (B v (u v)))) = T t v (P v (B v (u v)))
        rw [hc, exp_dichotomy_proj_apply_proj hdich ht]
    have hPs : P t (T t s (P s ξ)) = T t s (P s ξ) := by
      have hc := DFunLike.congr_fun (hdich.2.2.2.2.1 t ht s hs hst) ξ
      simp only [ContinuousLinearMap.comp_apply] at hc
      rw [hc, exp_dichotomy_proj_apply_proj hdich ht]
    rw [h1, map_add, map_sub, hPs, hPi, hP0, sub_zero]
  have hcomp_int : T r t (∫ v in s..t, T t v (P v (B v (u v)))) +
      (∫ v in t..r, T r v (P v (B v (u v)))) = ∫ v in s..r, T r v (P v (B v (u v))) := by
    have hi_st0 : Integrable (fun v ↦ T t v (P v (B v (u v)))) (volume.restrict (Ioc s t)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
        (intervalIntegrable_evol_proj_comp hI_up hT hdich hs hst
          (hBu_cont.mono Icc_subset_Ici_self))
    have hi_st : IntervalIntegrable (fun v ↦ T r v (P v (B v (u v)))) volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
        (IntegrableOn.congr_fun ((T r t).integrable_comp hi_st0)
          (fun v hv ↦ hT.comp_apply hr_mem ht (hI_up hv.1.le hs) hv.2 hr _) measurableSet_Ioc)
    have hi_tr := intervalIntegrable_evol_proj_comp hI_up hT hdich ht hr
      (hBu_cont.mono fun _ (hv : _ ∈ Icc t r) ↦ hst.trans hv.1)
    have hT_int : T r t (∫ v in s..t, T t v (P v (B v (u v)))) =
        ∫ v in s..t, T r v (P v (B v (u v))) := by
      rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
        ← (T r t).integral_comp_comm hi_st0]
      exact setIntegral_congr_fun measurableSet_Ioc fun v hv ↦
        hT.comp_apply hr_mem ht (hI_up hv.1.le hs) hv.2 hr _
    rw [hT_int, intervalIntegral.integral_add_adjacent_intervals hi_st hi_tr]
  have hur := hfp_s ξ r (hst.trans hr)
  rw [lpFwdOp_def] at hur; rw [lpFwdOp_def]
  change u r = T r s (P s ξ) + (_ - _) at hur
  change u r = T r t (P t (u t)) + (_ - _)
  rw [hur, hut, map_add, hT.comp_apply hr_mem ht hs hst hr, ← hcomp_int]; abel

private lemma bwdSol_restrict {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c α r s t : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ u ∈ I, ‖B u‖ ≤ c * Real.exp (-ε * |u|))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hsmall : 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2)
    (hr : r ∈ I) (hrs : r ≤ s) (hst : s ≤ t) (η : X) :
    bwdSol I T B P t η r = bwdSol I T B P s (bwdSol I T B P t η s) r := by
  have hs : s ∈ I := hI_up hrs hr
  have ht : t ∈ I := hI_up hst hs
  obtain ⟨hcont_t, hbound_t, hfp_t, -, -, -⟩ :=
    bwdSol_props hI_meas hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall ht
  obtain ⟨-, -, -, -, -, huniq_s⟩ :=
    bwdSol_props hI_meas hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall hs
  let v := bwdSol I T B P t η
  set q := 4 * c * N * ν / (ν ^ 2 - α ^ 2)
  have hden_pos : 0 < ν ^ 2 - α ^ 2 := by nlinarith [hdich.1]
  have hq_lt : q < 1 := by
    linarith [(div_le_iff₀ hden_pos).mpr (by linarith : 4 * c * N * ν ≤ 1 / 2 * (ν ^ 2 - α ^ 2))]
  set Cη := adaptedDichotomyNorm I T P ν t ((ContinuousLinearMap.id ℝ X - P t) η)
  have hBv_cont : ContinuousOn (fun u ↦ B u (v u)) (I ∩ Iic t) :=
    (hB_cont.mono inter_subset_left).clm_apply (hcont_t η)
  have hBv_bd : ∀ u ∈ I ∩ Iic t, ‖B u (v u)‖ ≤ (c * ((1 - q)⁻¹ * Cη)) * Real.exp (-ε * |u|) :=
    fun u hu ↦ pert_apply_norm_le hI_up hT hdich hB_bound hu.1
      (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_lt.le))
        (adaptedDichotomyNorm_nonneg hI_up hT hdich ht _))
      (exp_neg_mul_sub_le_one hα_pos.le hu.2) (hbound_t η u hu)
  refine huniq_s (v s) v ((hcont_t η).mono fun _ (hu : _ ∈ I ∩ Iic s) ↦ ⟨hu.1, hu.2.trans hst⟩)
    ⟨(1 - q)⁻¹ * Cη * Real.exp (-α * (t - s)), fun u hu ↦
      (hbound_t η u ⟨hu.1, hu.2.trans hst⟩).trans_eq (by
        rw [show -α * (t - u) = -α * (t - s) + -α * (s - u) by ring, mul_exp_split])⟩
    (fun u hu ↦ ?_) r ⟨hr, hrs⟩
  have hvs : contEvolBack T P u s (v s) = contEvolBack T P u t η -
      ∫ w in s..t, contEvolBack T P u w (B w (v w)) := by
    have h1 := congrArg (contEvolBack T P u s) (hfp_t η s ⟨hs, hst⟩)
    rw [lpBwdOp_def] at h1
    change contEvolBack T P u s (v s) = contEvolBack T P u s (_ + (_ - _)) at h1
    have hcb0 : contEvolBack T P u s (∫ w in I ∩ Iio s, T s w (P w (B w (v w)))) = 0 := by
      rw [← (contEvolBack T P u s).integral_comp_comm
        (integrableOn_Iio_inter_evol_proj_comp hI_meas hI_up hT hdich hs
          (hBv_cont.mono fun _ (hw : _ ∈ I ∩ Iic s) ↦ ⟨hw.1, hw.2.trans hst⟩)
          fun w hw ↦ hBv_bd w ⟨hw.1, hw.2.trans hst⟩)]
      exact (setIntegral_congr_fun (hI_meas.inter measurableSet_Iio) fun w hw ↦
        contEvolBack_apply_evol_proj_eq_zero hdich hs hw.1 hw.2.le _).trans
        (by simp)
    have hcbi : contEvolBack T P u s (∫ w in s..t, contEvolBack T P s w (B w (v w))) =
        ∫ w in s..t, contEvolBack T P u w (B w (v w)) := by
      rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
        ← (contEvolBack T P u s).integral_comp_comm ((intervalIntegrable_iff_integrableOn_Ioc_of_le
          hst).mp (intervalIntegrable_contEvolBack_comp hI_up hT hdich hs hst
            (hBv_cont.mono fun _ (hw : _ ∈ Icc s t) ↦ ⟨hI_up hw.1 hs, hw.2⟩)))]
      exact setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ DFunLike.congr_fun
        (contEvolBack_comp (hT.comp (hI_up hw.1.le hs) hs hu.1 hu.2 hw.1.le) (hdich.2.2.2.1 s hs)
          (hdich.2.2.2.1 _ (hI_up hw.1.le hs)) (hdich.2.2.2.2.2.1 s hs u hu.1 hu.2)
          (hdich.2.2.2.2.2.1 _ (hI_up hw.1.le hs) s hs hw.1.le)) _
    have hcbt : contEvolBack T P u s (contEvolBack T P s t η) = contEvolBack T P u t η :=
      DFunLike.congr_fun (contEvolBack_comp (hT.comp ht hs hu.1 hu.2 hst) (hdich.2.2.2.1 s hs)
        (hdich.2.2.2.1 t ht) (hdich.2.2.2.2.2.1 s hs u hu.1 hu.2)
        (hdich.2.2.2.2.2.1 t ht s hs hst)) η
    rw [h1, map_add, map_sub, hcbt, hcb0, hcbi, zero_sub, sub_eq_add_neg]
  have hint_ut := intervalIntegrable_contEvolBack_comp hI_up hT hdich hu.1 (hu.2.trans hst)
    (hBv_cont.mono fun _ (hw : _ ∈ Icc u t) ↦ ⟨hI_up hw.1 hu.1, hw.2⟩)
  have hsp := intervalIntegral.integral_add_adjacent_intervals
    (hint_ut.mono_set (by
      rw [uIcc_of_le hu.2, uIcc_of_le (hu.2.trans hst)]; exact Icc_subset_Icc_right hst))
    (hint_ut.mono_set (by
      rw [uIcc_of_le hst, uIcc_of_le (hu.2.trans hst)]; exact Icc_subset_Icc_left hu.2))
  have hvu := hfp_t η u ⟨hu.1, hu.2.trans hst⟩
  rw [lpBwdOp_def] at hvu; rw [lpBwdOp_def]
  change v u = contEvolBack T P u t η + (_ - _) at hvu
  change v u = contEvolBack T P u s (v s) + (_ - _)
  rw [hvu, hvs, ← hsp]; abel

private lemma bwdSol_extend {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_up : IsUpperSet I)
    {T T_B : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c α s t : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hTB : IsEvolutionFamilyOn I T_B)
    (hpert : IsPerturbedEvolOn I T B T_B)
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ u ∈ I, ‖B u‖ ≤ c * Real.exp (-ε * |u|))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hsmall : 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2)
    (hs : s ∈ I) (hst : s ≤ t) (η : X) :
    let v := bwdSol I T B P s η
    let yt := T_B t s (v s)
    ∀ r ∈ I ∩ Iic t, (if r ≤ s then v r else T_B r s (v s)) = bwdSol I T B P t yt r := by
  intro v yt
  have ht : t ∈ I := hI_up hst hs
  obtain ⟨hcont_s, hbound_s, hfp_s, -, -, -⟩ :=
    bwdSol_props hI_meas hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall hs
  obtain ⟨-, -, -, -, -, huniq_t⟩ :=
    bwdSol_props hI_meas hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall ht
  let w : ℝ → X := fun r ↦ if r ≤ s then v r else T_B r s (v s)
  have hw_cont : ContinuousOn w (I ∩ Iic t) := continuousOn_glued_bwd hI_up hst (hcont_s η)
    ((hTB.continuousOn hs (v s)).mono fun _ (hr : _ ∈ Icc s t) ↦ ⟨hI_up hr.1 hs, hr.1⟩)
    (by rw [hTB.diag hs, ContinuousLinearMap.id_apply])
  have hw_evol : ∀ r₁ ∈ I, ∀ r₂, r₁ ≤ r₂ → r₂ ≤ t → T_B r₂ r₁ (w r₁) = w r₂ :=
    fun r₁ hr₁ r₂ hr₁₂ _ ↦ by
      dsimp only [w]
      by_cases h1 : r₁ ≤ s
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        by_cases h2 : r₂ ≤ s
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          exact bwdSol_eq_evol hI_meas hI_up hT hTB hpert hdich hB_cont hB_bound hα_pos hα_lt
            hsmall hs hr₁ hr₁₂ h2 η
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
            ← hTB.comp_apply (hI_up (le_of_not_ge h2) hs) hs hr₁ h1 (le_of_not_ge h2),
            bwdSol_eq_evol hI_meas hI_up hT hTB hpert hdich hB_cont hB_bound hα_pos hα_lt
              hsmall hs hr₁ h1 le_rfl η]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd (hr₁₂.trans h) h1]
        exact hTB.comp_apply (hI_up hr₁₂ hr₁) hr₁ hs (le_of_not_ge h1) hr₁₂ _
  have hwt : w t = yt := by
    dsimp only [w, yt]; by_cases hts : t ≤ s
    · obtain rfl : t = s := le_antisymm hts hst
      rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hTB.diag hs, ContinuousLinearMap.id_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts]
  have hw_bd_ex : ∃ Cw, ∀ r ∈ I ∩ Iic t,
      adaptedDichotomyNorm I T P ν r (w r) ≤ Cw * Real.exp (-α * (t - r)) := by
    set q := 4 * c * N * ν / (ν ^ 2 - α ^ 2)
    set Cs := (1 - q)⁻¹ * adaptedDichotomyNorm I T P ν s ((ContinuousLinearMap.id ℝ X - P s) η)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hTB.continuousOn hs (v s)).mono fun _ (hr : _ ∈ Icc s t) ↦ ⟨hI_up hr.1 hs, hr.1⟩)
    have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
    set D := 2 * N * Real.exp (ε * max |s| |t|) * max M 0
    have hD_nn : 0 ≤ D :=
      mul_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _)) (le_max_right M 0)
    refine ⟨max (Cs * Real.exp (α * (t - s))) (D * Real.exp (α * (t - s))), fun r hr ↦ ?_⟩
    by_cases hrs : r ≤ s
    · have h1 : adaptedDichotomyNorm I T P ν r (w r) ≤
          (Cs * Real.exp (α * (t - s))) * Real.exp (-α * (t - r)) := by
        dsimp only [w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hrs h]
        exact (hbound_s η r ⟨hr.1, hrs⟩).trans_eq (by
          rw [show -α * (s - r) = α * (t - s) + -α * (t - r) by ring, mul_exp_split])
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
    · have hsr : s ≤ r := le_of_not_ge hrs
      dsimp only [w]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrs]
      have hnr : ‖T_B r s (v s)‖ ≤ max M 0 := (hM r ⟨hsr, hr.2⟩).trans (le_max_left _ _)
      have habs : |r| ≤ max |s| |t| := abs_le.mpr
        ⟨by linarith [neg_abs_le s, le_max_left |s| |t|],
         by linarith [le_abs_self t, le_max_right |s| |t|, mem_Iic.mp hr.2]⟩
      have hexp1 : Real.exp (ε * |r|) ≤ Real.exp (ε * max |s| |t|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hdich.2.1)
      have hexp2 : 1 ≤ Real.exp (α * (t - s)) * Real.exp (-α * (t - r)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have h1 : adaptedDichotomyNorm I T P ν r (T_B r s (v s)) ≤
          (D * Real.exp (α * (t - s))) * Real.exp (-α * (t - r)) :=
        (((adaptedDichotomyNorm_le hI_up hdich hr.1 _).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (by positivity)) hnr (norm_nonneg _)
            (by positivity))).trans_eq (mul_one D).symm).trans
          ((mul_le_mul_of_nonneg_left hexp2 hD_nn).trans_eq (by ring))
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  obtain ⟨Cw, hCw⟩ := hw_bd_ex
  have hBw_cont : ContinuousOn (fun u ↦ B u (w u)) (I ∩ Iic t) :=
    (hB_cont.mono inter_subset_left).clm_apply hw_cont
  have hBw_bd : ∀ u ∈ I ∩ Iic t, ‖B u (w u)‖ ≤ (c * max Cw 0) * Real.exp (-ε * |u|) :=
    fun u hu ↦
      pert_apply_norm_le hI_up hT hdich hB_bound hu.1 (le_max_right _ _)
        (exp_neg_mul_sub_le_one hα_pos.le hu.2)
        ((hCw u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))
  refine huniq_t yt w hw_cont ⟨Cw, hCw⟩ ?_
  intro r hr
  have hvoc_rt : yt = T t r (w r) + ∫ u in r..t, T t u (B u (w u)) := by
    rw [← hwt, ← hw_evol r hr.1 t hr.2 le_rfl, hpert.eq_add_integral ht hr.1 hr.2 (w r)]
    congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hr.2] at hu; rw [hw_evol r hr.1 u hu.1 hu.2]
  have hQr : (ContinuousLinearMap.id ℝ X - P r) (w r) =
      contEvolBack T P r t yt - ∫ u in r..t, contEvolBack T P r u (B u (w u)) := by
    have h1 := congrArg (contEvolBack T P r t) hvoc_rt
    have hcb_wr : contEvolBack T P r t (T t r (w r)) =
        (ContinuousLinearMap.id ℝ X - P r) (w r) := by
      have hsplit : w r = P r (w r) + (ContinuousLinearMap.id ℝ X - P r) (w r) := by
        simp [sub_apply]
      nth_rw 1 [hsplit]; rw [map_add, map_add, contEvolBack_apply_evol_proj_eq_zero hdich ht hr.1
        hr.2, zero_add]
      refine contEvolBack_apply_evol_of_mem_ker (hdich.2.2.2.1 t ht)
        (hdich.2.2.2.2.2.1 t ht r hr.1 hr.2) ?_
      change P r ((ContinuousLinearMap.id ℝ X - P r) (w r)) = 0
      simp [exp_dichotomy_proj_apply_proj hdich hr.1]
    have hcb_int : contEvolBack T P r t (∫ u in r..t, T t u (B u (w u))) =
        ∫ u in r..t, contEvolBack T P r u (B u (w u)) := by
      rw [intervalIntegral.integral_of_le hr.2, intervalIntegral.integral_of_le hr.2,
        ← (contEvolBack T P r t).integral_comp_comm ((intervalIntegrable_iff_integrableOn_Ioc_of_le
          hr.2).mp (intervalIntegrable_evol_comp hI_up hT hdich hr.1 hr.2
            (hBw_cont.mono fun _ (hu : _ ∈ Icc r t) ↦ ⟨hI_up hu.1 hr.1, hu.2⟩)))]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      change contEvolBack T P r t (T t u (B u (w u))) = contEvolBack T P r u (B u (w u))
      rw [← evol_split_proj_add_contEvolBack hT hdich hr.1 (hI_up hu.1.le hr.1) ht hu.1.le hu.2,
        map_add, contEvolBack_apply_evol_proj_eq_zero hdich ht (hI_up hu.1.le hr.1) hu.2, zero_add]
      exact contEvolBack_apply_evol_of_mem_ker (hdich.2.2.2.1 t ht)
        (hdich.2.2.2.2.2.1 t ht r hr.1 hr.2) (contEvolBack_apply_mem_ker T P r u _)
    rw [h1, map_add, hcb_wr, hcb_int]; abel
  have hPr_v : ∀ z ∈ I ∩ Iic s, P z (v z) = ∫ u in I ∩ Iio z, T z u (P u (B u (w u))) :=
    fun z hz ↦ by
      have hz1 := congrArg (P z) (hfp_s η z hz)
      rw [lpBwdOp_def] at hz1; change P z (v z) = P z (_ + (_ - _)) at hz1
      have hP_cb1 : P z (contEvolBack T P z s η) = 0 := proj_apply_contEvolBack T P z s η
      have hP_cb2 : P z (∫ u in z..s, contEvolBack T P z u (B u (v u))) = 0 := by
        rw [intervalIntegral.integral_of_le hz.2, ← (P z).integral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz.2).mp
            (intervalIntegrable_contEvolBack_comp hI_up hT hdich hz.1 hz.2
              ((hB_cont.mono fun _ (hu : _ ∈ Icc z s) ↦ hI_up hu.1 hz.1).clm_apply
                ((hcont_s η).mono fun _ (hu : _ ∈ Icc z s) ↦ ⟨hI_up hu.1 hz.1, hu.2⟩))))]
        simp only [proj_apply_contEvolBack, integral_zero]
      have hP_i : P z (∫ u in I ∩ Iio z, T z u (P u (B u (v u)))) =
          ∫ u in I ∩ Iio z, T z u (P u (B u (w u))) := by
        have hi := integrableOn_Iio_inter_evol_proj_comp hI_meas hI_up hT hdich hz.1
          (hBw_cont.mono fun _ (hu : _ ∈ I ∩ Iic z) ↦ ⟨hu.1, hu.2.trans (hz.2.trans hst)⟩)
          (fun u hu ↦ hBw_bd u ⟨hu.1, hu.2.trans (hz.2.trans hst)⟩)
        have heq_vw : ∫ u in I ∩ Iio z, T z u (P u (B u (v u))) =
            ∫ u in I ∩ Iio z, T z u (P u (B u (w u))) :=
          setIntegral_congr_fun (hI_meas.inter measurableSet_Iio) fun u hu ↦ by
            dsimp only [w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hu.2.le.trans hz.2) h]
        rw [heq_vw, ← (P z).integral_comp_comm hi]
        exact setIntegral_congr_fun (hI_meas.inter measurableSet_Iio) fun u hu ↦ by
          have hc := DFunLike.congr_fun (hdich.2.2.2.2.1 z hz.1 u hu.1 hu.2.le) (B u (w u))
          simp only [ContinuousLinearMap.comp_apply] at hc
          change P z (T z u (P u (B u (w u)))) = T z u (P u (B u (w u)))
          rw [hc, exp_dichotomy_proj_apply_proj hdich hz.1]
      rw [hz1, map_add, map_sub, hP_cb1, hP_cb2, hP_i, zero_add, sub_zero]
  have hPr : P r (w r) = ∫ u in I ∩ Iio r, T r u (P u (B u (w u))) := by
    by_cases hrs : r ≤ s
    · dsimp only [w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hrs h]
      exact hPr_v r ⟨hr.1, hrs⟩
    · have hsr : s ≤ r := le_of_not_ge hrs
      have hvoc_sr : w r = T r s (v s) + ∫ u in s..r, T r u (B u (w u)) := by
        have hw_s : w s = v s := by dsimp only [w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        rw [← hw_evol s hs r hsr hr.2, hw_s, hpert.eq_add_integral hr.1 hs hsr (v s)]
        congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hsr] at hu; rw [← hw_s, hw_evol s hs u hu.1 (hu.2.trans hr.2)]
      have h1 := congrArg (P r) hvoc_sr
      have hPr_Ts : P r (T r s (v s)) = T r s (P s (v s)) :=
        (DFunLike.congr_fun (hdich.2.2.2.2.1 r hr.1 s hs hsr) (v s)).symm
      have hPr_int : P r (∫ u in s..r, T r u (B u (w u))) =
          ∫ u in s..r, T r u (P u (B u (w u))) := by
        rw [intervalIntegral.integral_of_le hsr, intervalIntegral.integral_of_le hsr,
          ← (P r).integral_comp_comm ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsr).mp
            (intervalIntegrable_evol_comp hI_up hT hdich hs hsr
              (hBw_cont.mono fun _ (hu : _ ∈ Icc s r) ↦ ⟨hI_up hu.1 hs, hu.2.trans hr.2⟩)))]
        exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
          (DFunLike.congr_fun (hdich.2.2.2.2.1 r hr.1 u (hI_up hu.1.le hs) hu.2)
            (B u (w u))).symm
      rw [h1, map_add, hPr_Ts, hPr_v s ⟨hs, le_rfl⟩, hPr_int,
        ← setIntegral_Iio_inter_split hI_meas hI_up hT hdich hs hsr
          (hBw_cont.mono fun _ (hu : _ ∈ I ∩ Iic r) ↦ ⟨hu.1, hu.2.trans hr.2⟩)
          fun u hu ↦ hBw_bd u ⟨hu.1, hu.2.trans hr.2⟩]
  rw [lpBwdOp_def]
  have hsum : w r = P r (w r) + (ContinuousLinearMap.id ℝ X - P r) (w r) := by simp [sub_apply]
  rw [hsum, hPr, hQr]; abel

/-- Core quantitative exponential robustness construction on a measurable upper-set
$I \subseteq \mathbb{R}$ with explicit perturbed dichotomy constant $\widetilde{N}$. -/
private theorem exists_perturbed_exp_dichotomy {I : Set ℝ} (hI_meas : MeasurableSet I)
    (hI_up : IsUpperSet I) {T T_B : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c α : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hTB : IsEvolutionFamilyOn I T_B)
    (hpert : IsPerturbedEvolOn I T B T_B)
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hc : 0 ≤ c) (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hsmall : 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2) :
    let q := 4 * c * N * ν / (ν ^ 2 - α ^ 2)
    let γ := (2 * c * N / (ν + α)) * (1 - q)⁻¹
    ∃ P_B : ℝ → X →L[ℝ] X,
      HasContMuDichotomyOnWith I T_B P_B Real.exp α ε (2 * N / ((1 - q) * (1 - γ))) := by
  intro q γ
  have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
  have hden_pos : 0 < ν ^ 2 - α ^ 2 := by nlinarith [hdich.1]
  have hq_nn : 0 ≤ q := div_nonneg (by positivity [hdich.1]) hden_pos.le
  have hq_le : q ≤ 1 / 2 :=
    (div_le_iff₀ hden_pos).mpr (by linarith : 4 * c * N * ν ≤ 1 / 2 * (ν ^ 2 - α ^ 2))
  have h1q : 0 < 1 - q := by linarith
  have h2cN : 2 * c * N / (ν + α) ≤ q / 2 := by
    rw [div_le_iff₀ (by linarith [hdich.1] : 0 < ν + α)]
    have hmul : (q / 2) * (ν + α) = 2 * c * N * ν / (ν - α) := by
      dsimp only [q]; field_simp [show ν - α ≠ 0 by linarith, hden_pos.ne']; ring
    rw [hmul, le_div_iff₀ (by linarith : 0 < ν - α)]
    nlinarith [mul_nonneg hc hN]
  have hγ_nn : 0 ≤ γ := mul_nonneg (div_nonneg (by positivity) (by linarith [hdich.1]))
    (inv_nonneg.mpr h1q.le)
  have hγ_le : γ ≤ 1 / 2 := by
    dsimp only [γ]; rw [← div_eq_mul_inv, div_le_iff₀ h1q]; linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hNtilde : 1 ≤ 2 * N / ((1 - q) * (1 - γ)) := by
    rw [one_le_div (mul_pos h1q h1γ)]
    nlinarith [hdich.2.2.1, mul_le_mul (by linarith : 1 - q ≤ 1) (by linarith : 1 - γ ≤ 1)
      h1γ.le zero_le_one]
  set Q : ℝ → X →L[ℝ] X := fun s ↦ ContinuousLinearMap.id ℝ X - P s
  have hQP : ∀ {s}, s ∈ I → ∀ x, Q s (P s x) = 0 := fun hs x ↦ by
    simp [Q, exp_dichotomy_proj_apply_proj hdich hs]
  have hPQ : ∀ {s}, s ∈ I → ∀ x, P s (Q s x) = 0 := fun hs x ↦ by
    simp [Q, exp_dichotomy_proj_apply_proj hdich hs]
  have hQQ : ∀ {s}, s ∈ I → ∀ x, Q s (Q s x) = Q s x := fun hs x ↦ by
    simp [Q, exp_dichotomy_proj_apply_proj hdich hs]
  have hsplit_s : ∀ s : ℝ, ∃ J J_inv : X →L[ℝ] X, s ∈ I →
      J.comp J_inv = ContinuousLinearMap.id ℝ X ∧
      J_inv.comp J = ContinuousLinearMap.id ℝ X ∧
      (∀ x, J (P s x) = fwdSol T B P s x s) ∧
      (∀ x, J (Q s x) = bwdSol I T B P s x s) ∧
      (∀ x, adaptedDichotomyNorm I T P ν s (J_inv x) ≤
        (1 - γ)⁻¹ * adaptedDichotomyNorm I T P ν s x) := fun s ↦ by
    by_cases hs : s ∈ I
    swap
    · exact ⟨0, 0, fun h ↦ absurd h hs⟩
    · obtain ⟨hcf, hbf, hfpf, haddf, hsmulf, huniqf⟩ :=
        fwdSol_props hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall hs
      obtain ⟨hcb, hbb, hfpb, haddb, hsmulb, huniqb⟩ :=
        bwdSol_props hI_meas hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall hs
      let L_lin : X →ₗ[ℝ] X :=
        { toFun := fun ξ ↦ fwdSol T B P s ξ s - P s ξ
          map_add' := fun x y ↦ by rw [haddf x y s le_rfl, map_add]; abel
          map_smul' := fun a x ↦ by rw [hsmulf a x s le_rfl, map_smul, RingHom.id_apply, smul_sub] }
      have hL_ad : ∀ ξ, adaptedDichotomyNorm I T P ν s (L_lin ξ) ≤
          γ * adaptedDichotomyNorm I T P ν s (P s ξ) := fun ξ ↦ by
        have heq : L_lin ξ = -∫ r in Ioi s, contEvolBack T P s r (B r (fwdSol T B P s ξ r)) := by
          have h1 := hfpf ξ s le_rfl
          rw [lpFwdOp_def, intervalIntegral.integral_same, zero_sub, hT.diag hs,
            ContinuousLinearMap.id_apply] at h1
          exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact h1)
        rw [heq, adaptedDichotomyNorm_neg hI_up hdich hs]
        exact (adaptedDichotomyNorm_setIntegral_Ioi_bwd_le hI_up hT hdich hB_cont hB_bound hs
          (mul_nonneg (inv_nonneg.mpr h1q.le) (adaptedDichotomyNorm_nonneg hI_up hT hdich hs _))
          hα_pos (hcf ξ) (hbf ξ)).trans_eq
          (by dsimp only [γ]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]; ring)
      let L_op : X →L[ℝ] X :=
        L_lin.mkContinuous (γ * (2 * N * Real.exp (ε * |s|)) * ‖P s‖) fun ξ ↦
          (((norm_le_adaptedDichotomyNorm hI_up hT hdich hs _).trans (hL_ad ξ)).trans
            (mul_le_mul_of_nonneg_left ((adaptedDichotomyNorm_le hI_up hdich hs _).trans
              (mul_le_mul_of_nonneg_left ((P s).le_opNorm ξ) (by positivity))) hγ_nn)).trans_eq
            (by ring)
      let M_lin : X →ₗ[ℝ] X :=
        { toFun := fun η ↦ bwdSol I T B P s η s - Q s η
          map_add' := fun x y ↦ by rw [haddb x y s ⟨hs, le_rfl⟩, map_add]; abel
          map_smul' := fun a x ↦ by
            rw [hsmulb a x s ⟨hs, le_rfl⟩, map_smul, RingHom.id_apply, smul_sub] }
      have hM_ad : ∀ η, adaptedDichotomyNorm I T P ν s (M_lin η) ≤
          γ * adaptedDichotomyNorm I T P ν s (Q s η) := fun η ↦ by
        have heq : M_lin η = ∫ r in I ∩ Iio s, T s r (P r (B r (bwdSol I T B P s η r))) := by
          have h1 := hfpb η s ⟨hs, le_rfl⟩
          rw [lpBwdOp_def, intervalIntegral.integral_same, sub_zero,
            contEvolBack_self (hT.diag hs) (hdich.2.2.2.1 s hs)] at h1
          exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact h1)
        rw [heq]
        exact (adaptedDichotomyNorm_setIntegral_Iio_inter_fwd_le hI_meas hI_up hT hdich hB_cont
          hB_bound hs le_rfl (mul_nonneg (inv_nonneg.mpr h1q.le)
            (adaptedDichotomyNorm_nonneg hI_up hT hdich hs _)) hα_pos (hcb η) (hbb η)).trans_eq
          (by dsimp only [γ, Q]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]; ring)
      let M_op : X →L[ℝ] X :=
        M_lin.mkContinuous (γ * (2 * N * Real.exp (ε * |s|)) * ‖Q s‖) fun η ↦
          (((norm_le_adaptedDichotomyNorm hI_up hT hdich hs _).trans (hM_ad η)).trans
            (mul_le_mul_of_nonneg_left ((adaptedDichotomyNorm_le hI_up hdich hs _).trans
              (mul_le_mul_of_nonneg_left ((Q s).le_opNorm η) (by positivity))) hγ_nn)).trans_eq
            (by ring)
      set R_op : X →L[ℝ] X := L_op.comp (P s) + M_op.comp (Q s)
      have hR_ad : ∀ x, adaptedDichotomyNorm I T P ν s (R_op x) ≤
          γ * adaptedDichotomyNorm I T P ν s x := fun x ↦ by
        refine ((adaptedDichotomyNorm_add_le hI_up hdich hs _ _).trans (add_le_add
          ((hL_ad (P s x)).trans_eq (by rw [exp_dichotomy_proj_apply_proj hdich hs]))
          ((hM_ad (Q s x)).trans_eq (by rw [hQQ hs])))).trans_eq ?_
        rw [← mul_add, ← adaptedDichotomyNorm_eq_add_proj hdich hs x]
      obtain ⟨J_inv, hleft, hright, hJinv_ad⟩ :=
        exists_neumann_inv hI_up hT hdich hs hγ_nn (by linarith) R_op hR_ad
      have hf_proj : ∀ x, fwdSol T B P s (P s x) s = fwdSol T B P s x s := fun x ↦
        huniqf x (fwdSol T B P s (P s x)) (hcf _)
          ⟨_, hbf (P s x)⟩ (fun t ht ↦ by
            simpa only [exp_dichotomy_proj_apply_proj hdich hs] using hfpf (P s x) t ht) s le_rfl
      have hb_proj : ∀ x, bwdSol I T B P s (Q s x) s = bwdSol I T B P s x s := fun x ↦
        huniqb x (bwdSol I T B P s (Q s x)) (hcb _) ⟨_, hbb (Q s x)⟩ (fun t ht ↦ by
          have hcbQ : contEvolBack T P t s (Q s x) = contEvolBack T P t s x :=
            DFunLike.congr_fun (contEvolBack_comp_id_sub_proj T P t s) x
          simpa only [hcbQ] using hfpb (Q s x) t ht) s ⟨hs, le_rfl⟩
      refine ⟨ContinuousLinearMap.id ℝ X + R_op, J_inv, fun _ ↦ ⟨hleft, hright, fun x ↦ ?_,
        fun x ↦ ?_, hJinv_ad⟩⟩
      · simp only [add_apply, ContinuousLinearMap.id_apply, R_op, ContinuousLinearMap.comp_apply,
          exp_dichotomy_proj_apply_proj hdich hs, hQP hs, map_zero, add_zero]
        change P s x + (fwdSol T B P s (P s x) s - P s (P s x)) = _
        rw [exp_dichotomy_proj_apply_proj hdich hs, hf_proj, add_sub_cancel]
      · simp only [add_apply, ContinuousLinearMap.id_apply, R_op, ContinuousLinearMap.comp_apply,
          hPQ hs, hQQ hs, map_zero, zero_add]
        change Q s x + (bwdSol I T B P s (Q s x) s - Q s (Q s x)) = _
        rw [hQQ hs, hb_proj, add_sub_cancel]
  choose J J_inv hJ_spec using hsplit_s
  let P_B : ℝ → X →L[ℝ] X := fun s ↦ ((J s).comp (P s)).comp (J_inv s)
  have hidem_B : ∀ t ∈ I, IsIdempotentElem (P_B t) := fun t ht ↦ by
    obtain ⟨_, hright, _, _, _⟩ := hJ_spec t ht
    ext x; simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, P_B]
    have h1 : J_inv t (J t (P t (J_inv t x))) = P t (J_inv t x) :=
      DFunLike.congr_fun hright (P t (J_inv t x))
    rw [h1, exp_dichotomy_proj_apply_proj hdich ht]
  have hPB_eq_fwd : ∀ t ∈ I, ∀ x, P_B t x = fwdSol T B P t (J_inv t x) t := fun t ht x ↦
    (hJ_spec t ht).2.2.1 (J_inv t x)
  have hQB_eq_bwd : ∀ t ∈ I, ∀ x,
      (ContinuousLinearMap.id ℝ X - P_B t) x = bwdSol I T B P t (J_inv t x) t := fun t ht x ↦ by
    obtain ⟨hleft, _, _, hJQ, _⟩ := hJ_spec t ht
    have hx : x = J t (J_inv t x) := (DFunLike.congr_fun hleft x).symm
    have hdecomp : J_inv t x = P t (J_inv t x) + Q t (J_inv t x) := by simp [Q, sub_apply]
    calc (ContinuousLinearMap.id ℝ X - P_B t) x = J t (J_inv t x) - J t (P t (J_inv t x)) := by
            simp only [sub_apply, ContinuousLinearMap.id_apply, P_B,
              ContinuousLinearMap.comp_apply]; rw [← hx]
      _ = J t (Q t (J_inv t x)) := by nth_rw 1 [hdecomp]; rw [map_add, add_sub_cancel_left]
      _ = bwdSol I T B P t (J_inv t x) t := hJQ (J_inv t x)
  have hPB_fwd_self : ∀ t ∈ I, ∀ ξ, P_B t (fwdSol T B P t ξ t) = fwdSol T B P t ξ t :=
    fun t ht ξ ↦ by
      obtain ⟨_, hright, hJP, _, _⟩ := hJ_spec t ht
      rw [← hJP ξ]; simp only [P_B, ContinuousLinearMap.comp_apply]
      have hinv : J_inv t (J t (P t ξ)) = P t ξ := DFunLike.congr_fun hright (P t ξ)
      rw [hinv, exp_dichotomy_proj_apply_proj hdich ht]
  have hPB_bwd_zero : ∀ t ∈ I, ∀ η, P_B t (bwdSol I T B P t η t) = 0 := fun t ht η ↦ by
    obtain ⟨_, hright, _, hJQ, _⟩ := hJ_spec t ht
    rw [← hJQ η]; simp only [P_B, ContinuousLinearMap.comp_apply]
    have hinv : J_inv t (J t (Q t η)) = Q t η := DFunLike.congr_fun hright (Q t η)
    rw [hinv, hPQ ht, map_zero]
  have hcomm_B : ∀ t ∈ I, ∀ s ∈ I, s ≤ t → (T_B t s).comp (P_B s) = (P_B t).comp (T_B t s) :=
    fun t ht s hs hst ↦ by
      ext x; simp only [ContinuousLinearMap.comp_apply]
      have h1 : P_B t (T_B t s (P_B s x)) = T_B t s (P_B s x) := by
        rw [hPB_eq_fwd s hs x,
          fwdSol_eq_evol hI_up hT hTB hpert hdich hB_cont hB_bound hα_pos hα_lt hsmall hs hst,
          fwdSol_restrict hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall hs hst le_rfl,
          hPB_fwd_self t ht]
      have h2 : P_B t (T_B t s ((ContinuousLinearMap.id ℝ X - P_B s) x)) = 0 := by
        rw [hQB_eq_bwd s hs x]
        have hext := bwdSol_extend hI_meas hI_up hT hTB hpert hdich hB_cont hB_bound hα_pos hα_lt
          hsmall hs hst (J_inv s x) t ⟨ht, le_rfl⟩
        have hif : (if t ≤ s then bwdSol I T B P s (J_inv s x) t
            else T_B t s (bwdSol I T B P s (J_inv s x) s)) =
            T_B t s (bwdSol I T B P s (J_inv s x) s) := by
          by_cases hts : t ≤ s
          · obtain rfl : t = s := le_antisymm hts hst
            rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hTB.diag hs,
              ContinuousLinearMap.id_apply]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts]
        rw [hif] at hext; rw [hext, hPB_bwd_zero t ht]
      have hsplit : x = P_B s x + (ContinuousLinearMap.id ℝ X - P_B s) x := by simp [sub_apply]
      nth_rw 2 [hsplit]; rw [map_add, map_add, h1, h2, add_zero]
  have hker_B : ∀ t ∈ I, ∀ s ∈ I, s ≤ t → RestrictsToKerEquiv (T_B t s) (P_B s) (P_B t) :=
    fun t ht s hs hst ↦ by
      obtain ⟨hcont_t, hbound_t, hfp_t, hadd_t, hsmul_t, huniq_t⟩ :=
        bwdSol_props hI_meas hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall ht
      let f₁ : LinearMap.ker (P_B s : X →ₗ[ℝ] X) →L[ℝ] LinearMap.ker (P_B t : X →ₗ[ℝ] X) :=
        ((T_B t s).comp (LinearMap.ker (P_B s : X →ₗ[ℝ] X)).subtypeL).codRestrict
          (LinearMap.ker (P_B t : X →ₗ[ℝ] X)) fun y ↦ by
            change P_B t (T_B t s y.1) = 0
            have hc1 := DFunLike.congr_fun (hcomm_B t ht s hs hst) y.1
            simp only [ContinuousLinearMap.comp_apply] at hc1
            have hy0 : P_B s y.1 = 0 := y.2
            rw [← hc1, hy0, map_zero]
      let B_lin : X →ₗ[ℝ] X :=
        { toFun := fun z ↦ bwdSol I T B P t (J_inv t z) s
          map_add' := fun z₁ z₂ ↦ by rw [map_add, hadd_t _ _ s ⟨hs, hst⟩]
          map_smul' := fun a z ↦ by rw [map_smul, hsmul_t a _ s ⟨hs, hst⟩, RingHom.id_apply] }
      let B_op : X →L[ℝ] X := B_lin.mkContinuous
        ((1 - q)⁻¹ * (1 - γ)⁻¹ * (2 * N * Real.exp (ε * |t|))) fun z ↦ by
          have had1 : adaptedDichotomyNorm I T P ν t (Q t (J_inv t z)) ≤
              (1 - γ)⁻¹ * (2 * N * Real.exp (ε * |t|)) * ‖z‖ := by
            have hleQ : adaptedDichotomyNorm I T P ν t (Q t (J_inv t z)) ≤
                adaptedDichotomyNorm I T P ν t (J_inv t z) := by
              rw [adaptedDichotomyNorm_eq_add_proj hdich ht (J_inv t z)]
              exact le_add_of_nonneg_left (adaptedDichotomyNorm_nonneg hI_up hT hdich ht _)
            exact (hleQ.trans ((hJ_spec t ht).2.2.2.2 z)).trans
              ((mul_le_mul_of_nonneg_left (adaptedDichotomyNorm_le hI_up hdich ht z)
                (inv_nonneg.mpr h1γ.le)).trans_eq (by ring))
          exact (((norm_le_adaptedDichotomyNorm hI_up hT hdich hs _).trans
            (hbound_t (J_inv t z) s ⟨hs, hst⟩)).trans (mul_le_of_le_one_right
              (mul_nonneg (inv_nonneg.mpr h1q.le)
                (adaptedDichotomyNorm_nonneg hI_up hT hdich ht _))
              (exp_neg_mul_sub_le_one hα_pos.le hst))).trans
            ((mul_le_mul_of_nonneg_left had1 (inv_nonneg.mpr h1q.le)).trans_eq (by ring))
      let f₂ : LinearMap.ker (P_B t : X →ₗ[ℝ] X) →L[ℝ] LinearMap.ker (P_B s : X →ₗ[ℝ] X) :=
        (B_op.comp (LinearMap.ker (P_B t : X →ₗ[ℝ] X)).subtypeL).codRestrict
          (LinearMap.ker (P_B s : X →ₗ[ℝ] X)) fun z ↦ by
            change P_B s (bwdSol I T B P t (J_inv t z.1) s) = 0
            rw [bwdSol_restrict hI_meas hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall hs
              le_rfl hst, hPB_bwd_zero s hs]
      have hright_inv : ∀ z : LinearMap.ker (P_B t : X →ₗ[ℝ] X), f₁ (f₂ z) = z := fun z ↦ by
        apply Subtype.ext
        change T_B t s (bwdSol I T B P t (J_inv t z.1) s) = z.1
        have hz0 : P_B t z.1 = 0 := z.2
        rw [bwdSol_eq_evol hI_meas hI_up hT hTB hpert hdich hB_cont hB_bound hα_pos hα_lt hsmall
          ht hs hst le_rfl, ← hQB_eq_bwd t ht z.1]
        simp [hz0]
      have hleft_inv : ∀ y : LinearMap.ker (P_B s : X →ₗ[ℝ] X), f₂ (f₁ y) = y := fun y ↦ by
        apply Subtype.ext
        change bwdSol I T B P t (J_inv t (T_B t s y.1)) s = y.1
        have hy0 : P_B s y.1 = 0 := y.2
        have hvs : bwdSol I T B P s (J_inv s y.1) s = y.1 := by
          rw [← hQB_eq_bwd s hs y.1]; simp [hy0]
        set yt := T_B t s y.1
        have hyt0 : P_B t yt = 0 := (f₁ y).2
        have hext := bwdSol_extend hI_meas hI_up hT hTB hpert hdich hB_cont hB_bound hα_pos hα_lt
          hsmall hs hst (J_inv s y.1)
        dsimp only at hext; rw [hvs] at hext
        have heq_Q : Q t (J_inv t yt) = Q t yt := by
          obtain ⟨_, hright_t, _, hJQ_t, _⟩ := hJ_spec t ht
          have h1 : J t (Q t (J_inv t yt)) = J t (Q t yt) := by
            rw [hJQ_t, hJQ_t, ← hQB_eq_bwd t ht yt]
            have hext_t := hext t ⟨ht, le_rfl⟩
            have hif_t : (if t ≤ s then bwdSol I T B P s (J_inv s y.1) t else yt) = yt := by
              by_cases hts : t ≤ s
              · have hts_eq : t = s := le_antisymm hts hst
                rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h]
                simp only [yt, hts_eq, hvs, hTB.diag hs, ContinuousLinearMap.id_apply]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts]
            rw [hif_t] at hext_t; rw [← hext_t]; simp [hyt0]
          have h2 := congrArg (J_inv t) h1
          have hinv1 : J_inv t (J t (Q t (J_inv t yt))) = Q t (J_inv t yt) :=
            DFunLike.congr_fun hright_t (Q t (J_inv t yt))
          have hinv2 : J_inv t (J t (Q t yt)) = Q t yt := DFunLike.congr_fun hright_t (Q t yt)
          rwa [hinv1, hinv2] at h2
        have hbwd_eq : bwdSol I T B P t (J_inv t yt) s = bwdSol I T B P t yt s :=
          huniq_t yt (bwdSol I T B P t (J_inv t yt)) (hcont_t _) ⟨_, hbound_t _⟩ (fun r hr ↦ by
            have hcb1 : contEvolBack T P r t (J_inv t yt) =
                contEvolBack T P r t (Q t (J_inv t yt)) :=
              (DFunLike.congr_fun (contEvolBack_comp_id_sub_proj T P r t) _).symm
            have hcb2 : contEvolBack T P r t yt = contEvolBack T P r t (Q t yt) :=
              (DFunLike.congr_fun (contEvolBack_comp_id_sub_proj T P r t) _).symm
            rw [hfp_t _ r hr, hcb1, heq_Q, ← hcb2]) s ⟨hs, hst⟩
        have hext_s := hext s ⟨hs, hst⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hvs] at hext_s
        rw [hbwd_eq, ← hext_s]
      exact ⟨ContinuousLinearEquiv.equivOfInverse f₁ f₂ hleft_inv hright_inv, fun _ ↦ rfl⟩
  refine ⟨P_B, hα_pos, hdich.2.1, hNtilde, hidem_B, hcomm_B, hker_B,
    fun t ht s hs hst ↦ ?_, fun t ht s hs hts ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    obtain ⟨_, hbf, _, _, _, _⟩ :=
      fwdSol_props hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall hs
    change ‖T_B t s (P_B s x)‖ ≤ _
    rw [hPB_eq_fwd s hs x,
      fwdSol_eq_evol hI_up hT hTB hpert hdich hB_cont hB_bound hα_pos hα_lt hsmall hs hst]
    have hPs_le : adaptedDichotomyNorm I T P ν s (P s (J_inv s x)) ≤
        (1 - γ)⁻¹ * (2 * N * Real.exp (ε * |s|) * ‖x‖) := by
      have h1 : adaptedDichotomyNorm I T P ν s (P s (J_inv s x)) ≤
          adaptedDichotomyNorm I T P ν s (J_inv s x) := by
        rw [adaptedDichotomyNorm_eq_add_proj hdich hs (J_inv s x)]
        exact le_add_of_nonneg_right (adaptedDichotomyNorm_nonneg hI_up hT hdich hs _)
      exact (h1.trans ((hJ_spec s hs).2.2.2.2 x)).trans
        (mul_le_mul_of_nonneg_left (adaptedDichotomyNorm_le hI_up hdich hs x)
          (inv_nonneg.mpr h1γ.le))
    refine (((norm_le_adaptedDichotomyNorm hI_up hT hdich ht _).trans
      (hbf (J_inv s x) t hst)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPs_le (inv_nonneg.mpr h1q.le)) (Real.exp_nonneg _))).trans_eq ?_
    dsimp only [q] at h1q ⊢
    rw [← Real.exp_sub, ← Real.exp_mul, max_exp_inv_exp_rpow,
      show (t - s) * -α = -α * (t - s) by ring]
    field_simp [h1q.ne', h1γ.ne']
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    obtain ⟨_, hbb, _, _, _, _⟩ :=
      bwdSol_props hI_meas hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall hs
    change ‖contEvolBack T_B P_B t s ((ContinuousLinearMap.id ℝ X - P_B s) x)‖ ≤ _
    have hcb_eq : contEvolBack T_B P_B t s ((ContinuousLinearMap.id ℝ X - P_B s) x) =
        bwdSol I T B P s (J_inv s x) t := by
      symm; refine eq_contEvolBack_of_mem_ker (hidem_B s hs) (hker_B s hs t ht hts) ?_ ?_
      · change P_B t (bwdSol I T B P s (J_inv s x) t) = 0
        rw [bwdSol_restrict hI_meas hI_up hT hdich hB_cont hB_bound hα_pos hα_lt hsmall ht le_rfl
          hts, hPB_bwd_zero t ht]
      · rw [bwdSol_eq_evol hI_meas hI_up hT hTB hpert hdich hB_cont hB_bound hα_pos hα_lt hsmall
          hs ht hts le_rfl, ← hQB_eq_bwd s hs x]
        have hid_x : P_B s (P_B s x) = P_B s x := by
          simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hidem_B s hs).eq x
        simp [hid_x]
    rw [hcb_eq]
    have hQs_le : adaptedDichotomyNorm I T P ν s (Q s (J_inv s x)) ≤
        (1 - γ)⁻¹ * (2 * N * Real.exp (ε * |s|) * ‖x‖) := by
      have h1 : adaptedDichotomyNorm I T P ν s (Q s (J_inv s x)) ≤
          adaptedDichotomyNorm I T P ν s (J_inv s x) := by
        rw [adaptedDichotomyNorm_eq_add_proj hdich hs (J_inv s x)]
        exact le_add_of_nonneg_left (adaptedDichotomyNorm_nonneg hI_up hT hdich hs _)
      exact (h1.trans ((hJ_spec s hs).2.2.2.2 x)).trans
        (mul_le_mul_of_nonneg_left (adaptedDichotomyNorm_le hI_up hdich hs x)
          (inv_nonneg.mpr h1γ.le))
    refine (((norm_le_adaptedDichotomyNorm hI_up hT hdich ht _).trans
      (hbb (J_inv s x) t ⟨ht, hts⟩)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQs_le (inv_nonneg.mpr h1q.le)) (Real.exp_nonneg _))).trans_eq ?_
    dsimp only [q] at h1q ⊢
    rw [← Real.exp_sub, ← Real.exp_mul, max_exp_inv_exp_rpow,
      show (s - t) * -α = -α * (s - t) by ring]
    field_simp [h1q.ne', h1γ.ne']

end PerturbedProjectionsAndDichotomy

/-! ### 3. Exponential and general $\mu$-dichotomy robustness theorems -/

section RobustnessTheorems

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Quantitative robustness of nonuniform exponential dichotomies on any measurable upper-set
$I \subseteq \mathbb{R}$ (covering both $[0, \infty)$ and $\mathbb{R}$): if $T$ admits a
nonuniform exponential dichotomy on $I$ with exponents $(\nu, \varepsilon)$ and constant $N$, and
$\|B(t)\| \le c e^{-\varepsilon |t|}$ on $I$ with $4 c N \nu \le \frac{1}{2}(\nu^2 - \alpha^2)$,
then any perturbed evolution family $T_B$ satisfying `IsPerturbedEvolOn I T B T_B` admits a
nonuniform exponential dichotomy on $I$ with exponents $(\alpha, \varepsilon)$. -/
theorem hasContMuDichotomyOn_of_exp_perturbation {I : Set ℝ} (hI_meas : MeasurableSet I)
    (hI_up : IsUpperSet I) {T T_B : ℝ → ℝ → X →L[ℝ] X} {B P : ℝ → X →L[ℝ] X} {ν ε N c α : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hTB : IsEvolutionFamilyOn I T_B)
    (hpert : IsPerturbedEvolOn I T B T_B)
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B I) (hB_bound : ∀ t ∈ I, ‖B t‖ ≤ c * Real.exp (-ε * |t|))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hsmall : 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2) :
    HasContMuDichotomyOn I T_B Real.exp α ε := by
  by_cases hI_ne : I.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hI_ne
    have hc : 0 ≤ c :=
      nonneg_of_mul_nonneg_left ((norm_nonneg (B s₀)).trans (hB_bound s₀ hs₀)) (Real.exp_pos _)
    obtain ⟨P_B, hPB⟩ := exists_perturbed_exp_dichotomy hI_meas hI_up hT hTB hpert hdich hB_cont
      hc hB_bound hα_pos hα_lt hsmall
    exact ⟨_, P_B, hPB⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hI_ne; subst hI_ne
    exact ⟨1, fun _ ↦ 0, hα_pos, hdich.2.1, le_rfl, by simp, by simp, by simp, by simp, by simp⟩

omit [CompleteSpace X] in
private lemma exists_smallness_threshold {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X}
    {μ : ℝ → ℝ} {ν ε α : ℝ} (hdich : HasContMuDichotomyOn I T μ ν ε)
    (hα_pos : 0 < α) (hα_lt : α < ν) :
    ∃ N P, HasContMuDichotomyOnWith I T P μ ν ε N ∧
      0 < (ν ^ 2 - α ^ 2) / (8 * N * ν) ∧
      ∀ {c : ℝ}, c ≤ (ν ^ 2 - α ^ 2) / (8 * N * ν) → 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2 := by
  obtain ⟨N, P, hNP⟩ := hdich
  have hden_pos : 0 < 8 * N * ν :=
    mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hNP.2.2.1)) hNP.1
  exact ⟨N, P, hNP, div_pos (by nlinarith [hα_pos, hα_lt]) hden_pos, fun hc ↦ by
    linarith [(le_div_iff₀ hden_pos).mp hc]⟩

/-- Quantitative robustness of nonuniform exponential dichotomies on $[0, \infty)$
(`\label{thm:nonaut-exp-robustness}`). -/
theorem hasContMuDichotomyOn_Ici_exp_of_perturbation {T T_B : ℝ → ℝ → X →L[ℝ] X}
    {B P : ℝ → X →L[ℝ] X} {ν ε N c α : ℝ}
    (hT : IsHalfLineEvolutionFamily T) (hTB : IsHalfLineEvolutionFamily T_B)
    (hpert : IsPerturbedHalfLineEvol T B T_B)
    (hdich : HasContMuDichotomyOnWith (Ici 0) T P Real.exp ν ε N)
    (hB_cont : ContinuousOn B (Ici 0)) (hB_bound : ∀ t ≥ 0, ‖B t‖ ≤ c * Real.exp (-ε * t))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hsmall : 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2) :
    HasContMuDichotomyOn (Ici 0) T_B Real.exp α ε :=
  hasContMuDichotomyOn_of_exp_perturbation measurableSet_Ici (IsUpperSet.Ici 0) hT hTB hpert hdich
    hB_cont (fun t ht ↦ by rw [abs_of_nonneg ht]; exact hB_bound t ht) hα_pos hα_lt hsmall

/-- Existential smallness formulation of exponential dichotomy robustness on $[0, \infty)$. -/
theorem exists_small_perturbation_hasContMuDichotomyOn_Ici_exp {T : ℝ → ℝ → X →L[ℝ] X}
    {ν ε α : ℝ} (hT : IsHalfLineEvolutionFamily T)
    (hdich : HasContMuDichotomyOn (Ici 0) T Real.exp ν ε) (hα_pos : 0 < α) (hα_lt : α < ν) :
    ∃ c₀ > 0, ∀ {c : ℝ}, c ≤ c₀ → ∀ {B : ℝ → X →L[ℝ] X} {T_B : ℝ → ℝ → X →L[ℝ] X},
      IsHalfLineEvolutionFamily T_B → IsPerturbedHalfLineEvol T B T_B →
      ContinuousOn B (Ici 0) → (∀ t ≥ 0, ‖B t‖ ≤ c * Real.exp (-ε * t)) →
      HasContMuDichotomyOn (Ici 0) T_B Real.exp α ε := by
  obtain ⟨N, P, hNP, hc₀, hbound⟩ := exists_smallness_threshold hdich hα_pos hα_lt
  exact ⟨_, hc₀, fun {c} hc {B} {T_B} hTB hpert hB_cont hB_bd ↦
    hasContMuDichotomyOn_Ici_exp_of_perturbation hT hTB hpert hNP hB_cont hB_bd hα_pos hα_lt
      (hbound hc)⟩

/-- Quantitative robustness of nonuniform exponential dichotomies on $\mathbb{R}$. -/
theorem hasContMuDichotomyOn_univ_exp_of_perturbation {T T_B : ℝ → ℝ → X →L[ℝ] X}
    {B P : ℝ → X →L[ℝ] X} {ν ε N c α : ℝ}
    (hT : IsWholeLineEvolutionFamily T) (hTB : IsWholeLineEvolutionFamily T_B)
    (hpert : IsPerturbedWholeLineEvol T B T_B)
    (hdich : HasContMuDichotomyOnWith univ T P Real.exp ν ε N)
    (hB_cont : Continuous B) (hB_bound : ∀ t, ‖B t‖ ≤ c * Real.exp (-ε * |t|))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hsmall : 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2) :
    HasContMuDichotomyOn univ T_B Real.exp α ε :=
  hasContMuDichotomyOn_of_exp_perturbation MeasurableSet.univ isUpperSet_univ hT hTB hpert hdich
    hB_cont.continuousOn (fun t _ ↦ hB_bound t) hα_pos hα_lt hsmall

/-- Existential smallness formulation of exponential dichotomy robustness on $\mathbb{R}$. -/
theorem exists_small_perturbation_hasContMuDichotomyOn_univ_exp {T : ℝ → ℝ → X →L[ℝ] X}
    {ν ε α : ℝ} (hT : IsWholeLineEvolutionFamily T)
    (hdich : HasContMuDichotomyOn univ T Real.exp ν ε) (hα_pos : 0 < α) (hα_lt : α < ν) :
    ∃ c₀ > 0, ∀ {c : ℝ}, c ≤ c₀ → ∀ {B : ℝ → X →L[ℝ] X} {T_B : ℝ → ℝ → X →L[ℝ] X},
      IsWholeLineEvolutionFamily T_B → IsPerturbedWholeLineEvol T B T_B →
      Continuous B → (∀ t, ‖B t‖ ≤ c * Real.exp (-ε * |t|)) →
      HasContMuDichotomyOn univ T_B Real.exp α ε := by
  obtain ⟨N, P, hNP, hc₀, hbound⟩ := exists_smallness_threshold hdich hα_pos hα_lt
  exact ⟨_, hc₀, fun {c} hc {B} {T_B} hTB hpert hB_cont hB_bd ↦
    hasContMuDichotomyOn_univ_exp_of_perturbation hT hTB hpert hNP hB_cont hB_bd hα_pos hα_lt
      (hbound hc)⟩

/-- Two-sided absolute-value decay formulation on $\mathbb{R}$: perturbations satisfying
$\|B(t)\| \le c e^{-\varepsilon |t|}$ preserve nonuniform exponential dichotomies on
$\mathbb{R}$. -/
theorem exists_small_perturbation_hasContMuDichotomyOn_univ_exp_abs {T : ℝ → ℝ → X →L[ℝ] X}
    {ν ε α : ℝ} (hT : IsWholeLineEvolutionFamily T)
    (hdich : HasContMuDichotomyOn univ T Real.exp ν ε) (hα_pos : 0 < α) (hα_lt : α < ν) :
    ∃ c₀ > 0, ∀ {c : ℝ}, c ≤ c₀ → ∀ {B : ℝ → X →L[ℝ] X} {T_B : ℝ → ℝ → X →L[ℝ] X},
      IsWholeLineEvolutionFamily T_B → IsPerturbedWholeLineEvol T B T_B →
      Continuous B → (∀ t, ‖B t‖ ≤ c * Real.exp (-ε * |t|)) →
      HasContMuDichotomyOn univ T_B Real.exp α ε :=
  exists_small_perturbation_hasContMuDichotomyOn_univ_exp hT hdich hα_pos hα_lt

/-- Quantitative robustness of general nonuniform $\mu$-dichotomies on $[0, \infty)$ along a $C^1$
growth rate $\mu$ with strictly positive right derivative: if
$\|B(t)\| \le c \mu'(t) / \mu(t)^{1 + \varepsilon}$ for $t \ge 0$ and
$4 c N \nu \le \frac{1}{2}(\nu^2 - \alpha^2)$, then $T_B$ admits a nonuniform $\mu$-dichotomy on
$[0, \infty)$ with exponents $(\alpha, \varepsilon)$ (`\label{thm:nonaut-exp-robustness}`). -/
theorem hasContMuDichotomyOn_Ici_of_perturbation {T T_B : ℝ → ℝ → X →L[ℝ] X}
    {B P : ℝ → X →L[ℝ] X} {μ : ℝ → ℝ} {ν ε N c α : ℝ}
    (hμ : IsHalfLineGrowthRate μ) (hc1 : ContDiffOn ℝ 1 μ (Ici 0))
    (hpos : ∀ t ≥ 0, 0 < derivWithin μ (Ici 0) t)
    (hT : IsHalfLineEvolutionFamily T) (hTB : IsHalfLineEvolutionFamily T_B)
    (hpert : IsPerturbedHalfLineEvol T B T_B)
    (hdich : HasContMuDichotomyOnWith (Ici 0) T P μ ν ε N)
    (hB_cont : ContinuousOn B (Ici 0))
    (hB_bound : ∀ t ≥ 0, ‖B t‖ ≤ c * derivWithin μ (Ici 0) t / μ t ^ (1 + ε))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hsmall : 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2) :
    HasContMuDichotomyOn (Ici 0) T_B μ α ε := by
  have hexp : IsHalfLineGrowthRate Real.exp := isWholeLineGrowthRate_exp.isHalfLineGrowthRate
  rw [hasContMuDichotomyOn_Ici_iff_rescaled hμ hexp]
  exact hasContMuDichotomyOn_Ici_exp_of_perturbation (hT.rescaled hμ hexp) (hTB.rescaled hμ hexp)
    (hpert.rescaled hμ (hc1.differentiableOn one_ne_zero) hpos)
    (hdich.rescaledHalfLine hμ hexp) (continuousOn_rescaledHalfLinePert hμ hc1 hpos hB_cont)
    (fun z hz ↦ norm_rescaledHalfLinePert_le hμ hpos hB_bound hz) hα_pos hα_lt hsmall

/-- Existential smallness formulation of general $\mu$-dichotomy robustness on $[0, \infty)$
(`\label{thm:nonaut-exp-robustness}`). -/
theorem exists_small_perturbation_hasContMuDichotomyOn_Ici {T : ℝ → ℝ → X →L[ℝ] X}
    {μ : ℝ → ℝ} {ν ε α : ℝ} (hμ : IsHalfLineGrowthRate μ) (hc1 : ContDiffOn ℝ 1 μ (Ici 0))
    (hpos : ∀ t ≥ 0, 0 < derivWithin μ (Ici 0) t) (hT : IsHalfLineEvolutionFamily T)
    (hdich : HasContMuDichotomyOn (Ici 0) T μ ν ε) (hα_pos : 0 < α) (hα_lt : α < ν) :
    ∃ c₀ > 0, ∀ {c : ℝ}, c ≤ c₀ → ∀ {B : ℝ → X →L[ℝ] X} {T_B : ℝ → ℝ → X →L[ℝ] X},
      IsHalfLineEvolutionFamily T_B → IsPerturbedHalfLineEvol T B T_B →
      ContinuousOn B (Ici 0) →
      (∀ t ≥ 0, ‖B t‖ ≤ c * derivWithin μ (Ici 0) t / μ t ^ (1 + ε)) →
      HasContMuDichotomyOn (Ici 0) T_B μ α ε := by
  obtain ⟨N, P, hNP, hc₀, hbound⟩ := exists_smallness_threshold hdich hα_pos hα_lt
  exact ⟨_, hc₀, fun {c} hc {B} {T_B} hTB hpert hB_cont hB_bd ↦
    hasContMuDichotomyOn_Ici_of_perturbation hμ hc1 hpos hT hTB hpert hNP hB_cont hB_bd hα_pos hα_lt
      (hbound hc)⟩

/-- Quantitative robustness of general nonuniform $\mu$-dichotomies on $\mathbb{R}$ along a $C^1$
whole-line growth rate $\mu$ with strictly positive derivative. -/
theorem hasContMuDichotomyOn_univ_of_perturbation {T T_B : ℝ → ℝ → X →L[ℝ] X}
    {B P : ℝ → X →L[ℝ] X} {μ : ℝ → ℝ} {ν ε N c α : ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hc1 : ContDiff ℝ 1 μ) (hpos : ∀ t, 0 < deriv μ t)
    (hT : IsWholeLineEvolutionFamily T) (hTB : IsWholeLineEvolutionFamily T_B)
    (hpert : IsPerturbedWholeLineEvol T B T_B)
    (hdich : HasContMuDichotomyOnWith univ T P μ ν ε N)
    (hB_cont : Continuous B)
    (hB_bound : ∀ t, ‖B t‖ ≤ c * deriv μ t / (μ t * (max (μ t) (μ t)⁻¹) ^ ε))
    (hα_pos : 0 < α) (hα_lt : α < ν) (hsmall : 4 * c * N * ν ≤ (ν ^ 2 - α ^ 2) / 2) :
    HasContMuDichotomyOn univ T_B μ α ε := by
  have hexp : IsWholeLineGrowthRate Real.exp := isWholeLineGrowthRate_exp
  rw [hasContMuDichotomyOn_univ_iff_rescaled hμ hexp]
  exact hasContMuDichotomyOn_univ_exp_of_perturbation (hT.rescaled hμ hexp) (hTB.rescaled hμ hexp)
    (hpert.rescaled hμ (hc1.differentiable one_ne_zero) hpos)
    (hdich.rescaledWholeLine hμ hexp) (continuous_rescaledWholeLinePert hμ hc1 hpos hB_cont)
    (norm_rescaledWholeLinePert_le hμ hpos hB_bound) hα_pos hα_lt hsmall

/-- Existential smallness formulation of general $\mu$-dichotomy robustness on $\mathbb{R}$. -/
theorem exists_small_perturbation_hasContMuDichotomyOn_univ {T : ℝ → ℝ → X →L[ℝ] X}
    {μ : ℝ → ℝ} {ν ε α : ℝ} (hμ : IsWholeLineGrowthRate μ) (hc1 : ContDiff ℝ 1 μ)
    (hpos : ∀ t, 0 < deriv μ t) (hT : IsWholeLineEvolutionFamily T)
    (hdich : HasContMuDichotomyOn univ T μ ν ε) (hα_pos : 0 < α) (hα_lt : α < ν) :
    ∃ c₀ > 0, ∀ {c : ℝ}, c ≤ c₀ → ∀ {B : ℝ → X →L[ℝ] X} {T_B : ℝ → ℝ → X →L[ℝ] X},
      IsWholeLineEvolutionFamily T_B → IsPerturbedWholeLineEvol T B T_B →
      Continuous B → (∀ t, ‖B t‖ ≤ c * deriv μ t / (μ t * (max (μ t) (μ t)⁻¹) ^ ε)) →
      HasContMuDichotomyOn univ T_B μ α ε := by
  obtain ⟨N, P, hNP, hc₀, hbound⟩ := exists_smallness_threshold hdich hα_pos hα_lt
  exact ⟨_, hc₀, fun {c} hc {B} {T_B} hTB hpert hB_cont hB_bd ↦
    hasContMuDichotomyOn_univ_of_perturbation hμ hc1 hpos hT hTB hpert hNP hB_cont hB_bd hα_pos
      hα_lt (hbound hc)⟩

end RobustnessTheorems

/-! ### 4. Non-vacuity and sharpness witnesses on `[Nontrivial]` carriers -/

section RobustnessWitnesses

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Positive `[Nontrivial]` witness: perturbing `expContractionEvol` on any Banach space by
$\frac{1}{16} \mathrm{Id}$ preserves its uniform exponential dichotomy on $\mathbb{R}$ with
exponent $\alpha = \frac{1}{2}$. -/
theorem hasContMuDichotomyOn_expContractionEvol_perturbed :
    HasContMuDichotomyOn univ
      (fun t s ↦ Real.exp (-(1 - (1 / 16 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X)
      Real.exp (1 / 2) 0 := by
  have hTB : IsWholeLineEvolutionFamily
      (fun t s ↦ Real.exp (-(1 - (1 / 16 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X) := by
    refine ⟨fun t _ ↦ by simp, fun t _ s _ r _ _ _ ↦ ?_, fun s _ v ↦ ?_⟩
    · ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_smul, ← Real.exp_add]; congr 2; ring
    · exact ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).smul
          continuous_const).continuousOn
  exact hasContMuDichotomyOn_univ_exp_of_perturbation isWholeLineEvolutionFamily_expContractionEvol
    hTB (isPerturbedWholeLineEvol_expContractionEvol (1 / 16))
    hasContMuDichotomyOnWith_expContractionEvol continuous_const
    (c := 1 / 16) (fun t ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
      simpa using mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 1 / 16)
        ContinuousLinearMap.norm_id_le)
    (by norm_num) (by norm_num) (by norm_num)

/-- Negative `[Nontrivial]` witness demonstrating sharpness of the smallness condition: perturbing
`expContractionEvol` by $1 \cdot \mathrm{Id}$ ($c = 1$) satisfies `IsPerturbedWholeLineEvol` yet
produces the identity evolution family, which fails to admit a uniform exponential dichotomy on
$[0, \infty)$ for every $\alpha > 0$. -/
theorem not_hasContMuDichotomyOn_expContractionEvol_add_id [Nontrivial X] :
    IsPerturbedWholeLineEvol (expContractionEvol (X := X))
      (fun _ ↦ (1 : ℝ) • ContinuousLinearMap.id ℝ X)
      (fun t s ↦ Real.exp (-(1 - (1 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X) ∧
    ∀ {α : ℝ}, 0 < α → ¬ HasContMuDichotomyOn (Ici 0)
      (fun t s ↦ Real.exp (-(1 - (1 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X)
      Real.exp α 0 := by
  refine ⟨isPerturbedWholeLineEvol_expContractionEvol 1, fun {α} hα ⟨N, P, hNP⟩ ↦ ?_⟩
  exact not_hasContMuDichotomyOn_id_of_lt (X := X) hα ⟨N, P, hNP.congr_evol fun t _ s _ ↦ by simp⟩

end RobustnessWitnesses
end Dynamics
