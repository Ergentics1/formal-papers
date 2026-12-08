module

public import PaperLib.Analysis.FractionalCalculus.CaputoVolterra

import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Autonomous Caputo Fractional Differential Equations: Regularity and Equivalence

Develops interior $C^1$ regularity, singular derivative bounds, and Volterra-to-Caputo equivalence
for autonomous Caputo fractional differential equations
$({}^C D_{a^+}^\alpha x)(t) = f(x(t))$, $x(a) = x_0 \in \Omega \subseteq E$, of order
$0 < \alpha < 1$, on finite-dimensional real normed spaces with locally Lipschitz $f$:

* singular derivative bound $\|\mathrm{deriv}\,x(t)\| \le C_T (t - a)^{\alpha - 1}$ and pointwise
  Riemann–Liouville norm-integrability of $\mathrm{deriv}\,x$ on $(a, T]$;
* interior $C^1$ regularity on $(a, T]$, $(a, T)$, and $I \setminus \{a\}$;
* exact equivalence between Caputo and Volterra solutions on $[a, T]$, $[a, T)$, and $[a, \infty)$.

## Main declarations

* `ODE.IsVolterraCaputoSolutionOn.exists_norm_deriv_le_and_isCaputoSolutionOn_Icc`,
  `ODE.IsVolterraCaputoSolutionOn.isCaputoSolutionOn_Icc`,
  `ODE.IsVolterraCaputoSolutionOn.norm_deriv_le`,
  `ODE.IsVolterraCaputoSolutionOn.riemannLiouvilleIntegrable_norm_deriv`,
  `ODE.IsVolterraCaputoSolutionOn.contDiffOn_Ioc_and_norm_deriv_le`,
  `ODE.IsVolterraCaputoSolutionOn.contDiffOn_Ioo`,
  `ODE.IsVolterraCaputoSolutionOn.contDiffOn_sdiff_singleton`,
  `ODE.isCaputoSolutionOn_Icc_iff_isVolterraCaputoSolutionOn`,
  `ODE.isCaputoSolutionOn_Ico_iff_isVolterraCaputoSolutionOn`,
  `ODE.isCaputoSolutionOn_Ici_iff_isVolterraCaputoSolutionOn`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace ODE

section VolterraRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrableOn_rpow_Ioo {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioo 0 b) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))

private lemma integral_rpow_Ioo {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) :
    (∫ u in Ioo 0 b, u ^ (α - 1)) = b ^ α / α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private lemma ae_eq_Ioo_split {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    (Ioo a b : Set ℝ) =ᵐ[volume] Ioo a c ∪ Ioo c b := by
  refine (ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (union_subset (Ioo_subset_Ioo_right hcb.le)
    (Ioo_subset_Ioo_left hac.le)), measure_empty], measure_mono_null (fun u ⟨hu, hnot⟩ ↦ ?_)
    (measure_singleton c)⟩).symm
  simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  · exact hnot.1.elim (not_lt_of_ge · hu.1) (not_lt_of_ge · h)
  · exact hnot.2.elim (not_lt_of_ge · h) (not_lt_of_ge · hu.2)


private lemma integral_riemannLiouvilleIntegral_Ioo [CompleteSpace E] {β a r : ℝ} {h : ℝ → E}
    (hβ : 0 < β) (hh : IntegrableOn h (Ioo a r)) :
    (∫ τ in Ioo a r, riemannLiouvilleIntegral β a h τ) =
      ∫ u in Ioo a r, ((r - u) ^ β / Real.Gamma (β + 1)) • h u := by
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGβ1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  let G : ℝ × ℝ → E := {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦
    ((p.1 - p.2) ^ (β - 1) / Real.Gamma β) • h p.2
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hp : ∀ u ∈ Ioo a r,
      IntegrableOn (fun τ : ℝ ↦ (τ - u) ^ (β - 1) / Real.Gamma β) (Ioo u r) := fun u hu ↦ by
    have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hu.2).le).mpr
      (integrableOn_rpow_Ioo hβ (sub_pos.mpr hu.2).le)
    have h1 : IntervalIntegrable (fun τ : ℝ ↦ (τ - u) ^ (β - 1)) volume u r := by
      simpa only [zero_add, sub_add_cancel] using h0.comp_sub_right u
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mp h1).div_const _
  have hv : ∀ u ∈ Ioo a r,
      (∫ τ in Ioo u r, (τ - u) ^ (β - 1) / Real.Gamma β) =
        (r - u) ^ β / Real.Gamma (β + 1) := fun u hu ↦ by
    rw [integral_div, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hu.2.le,
      intervalIntegral.integral_comp_sub_right (fun v ↦ v ^ (β - 1)) u, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne',
      sub_zero, Real.Gamma_add_one hβ.ne']
    field_simp [hβ.ne', hGβ.ne']
  let μ := volume.restrict (Ioo a r)
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
    AEStronglyMeasurable.indicator
      ((((measurable_fst.sub measurable_snd).pow_const _).div_const
        _).aestronglyMeasurable.smul hh.1.comp_snd) hS
  have hdom : IntegrableOn
      (fun u : ℝ ↦ ((r - a) ^ β / Real.Gamma (β + 1)) * ‖h u‖) (Ioo a r) :=
    hh.norm.const_mul _
  have hG_int : IntegrableOn G (Ioo a r ×ˢ Ioo a r) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff' hG_meas]
    refine ⟨?_, hdom.mono' hG_meas.norm.prod_swap.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hsub_u : Ioo u r ⊆ Ioo a r := Ioo_subset_Ioo_left hu.1.le
      refine ((integrable_indicator_iff measurableSet_Ioo).mpr (by
        rw [IntegrableOn, Measure.restrict_restrict_of_subset hsub_u]
        exact (hp u hu).smul_const (h u))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      by_cases huτ : u < τ <;> simp [G, huτ, hτ.2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hsub_u : Ioo u r ⊆ Ioo a r := Ioo_subset_Ioo_left hu.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq : (∫ τ, ‖G (τ, u)‖ ∂μ) =
          (∫ τ in Ioo u r, (τ - u) ^ (β - 1) / Real.Gamma β) * ‖h u‖ := by
        calc ∫ τ, ‖G (τ, u)‖ ∂μ
            = ∫ τ, (Ioo u r).indicator
                (fun τ ↦ ((τ - u) ^ (β - 1) / Real.Gamma β) * ‖h u‖) τ ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
              by_cases huτ : u < τ
              · simp [G, huτ, indicator_of_mem (show τ ∈ Ioo u r from ⟨huτ, hτ.2⟩),
                  norm_smul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr huτ) _),
                  abs_of_pos hGβ]
              · simp [G, huτ, show τ ∉ Ioo u r from fun h' ↦ huτ h'.1]
          _ = _ := by
              rw [integral_indicator measurableSet_Ioo,
                Measure.restrict_restrict_of_subset hsub_u, integral_mul_const]
      rw [heq, hv u hu]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_pos.mpr hu.2).le (by linarith [hu.1]) hβ.le)
          hGβ1.le) (norm_nonneg _)
  have h1 : (∫ τ in Ioo a r, riemannLiouvilleIntegral β a h τ) =
      ∫ τ in Ioo a r, ∫ u in Ioo a r, G (τ, u) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hsub_τ : Ioo a τ ⊆ Ioo a r := Ioo_subset_Ioo_right hτ.2.le
    have hsl : (∫ u in Ioo a r, G (τ, u)) = ∫ u in Ioo a r, (Ioo a τ).indicator
        (fun u ↦ ((τ - u) ^ (β - 1) / Real.Gamma β) • h u) u := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      by_cases huτ : u < τ <;> simp [G, huτ, hu.1]
    rw [hsl, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hsub_τ, riemannLiouvilleIntegral_def]
  have h2 : (∫ u in Ioo a r, ∫ τ in Ioo a r, G (τ, u)) =
      ∫ u in Ioo a r, ((r - u) ^ β / Real.Gamma (β + 1)) • h u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hsub_u : Ioo u r ⊆ Ioo a r := Ioo_subset_Ioo_left hu.1.le
    have hsl : (∫ τ in Ioo a r, G (τ, u)) = ∫ τ in Ioo a r, (Ioo u r).indicator
        (fun τ ↦ ((τ - u) ^ (β - 1) / Real.Gamma β) • h u) τ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      by_cases huτ : u < τ <;> simp [G, huτ, hτ.2]
    rw [hsl, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hsub_u, integral_smul_const, hv u hu]
  rw [h1, ← setIntegral_prod G hG_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ G p.swap) hG_int.swap]
  exact h2

private lemma riemannLiouvilleIntegral_integral_Ioo [CompleteSpace E] {β a r : ℝ} {h : ℝ → E}
    (hβ : 0 < β) (hh : IntegrableOn h (Ioo a r)) :
    riemannLiouvilleIntegral β a (fun s ↦ ∫ u in Ioo a s, h u) r =
      ∫ u in Ioo a r, ((r - u) ^ β / Real.Gamma (β + 1)) • h u := by
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGβ1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  let G : ℝ × ℝ → E := {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦
    ((r - p.1) ^ (β - 1) / Real.Gamma β) • h p.2
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hp : ∀ u ∈ Ioo a r,
      IntegrableOn (fun s : ℝ ↦ (r - s) ^ (β - 1) / Real.Gamma β) (Ioo u r) := fun u hu ↦ by
    have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hu.2).le).mpr
      (integrableOn_rpow_Ioo hβ (sub_pos.mpr hu.2).le)
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (r - s) ^ (β - 1)) volume u r := by
      simpa only [sub_sub_cancel, sub_zero] using h0.comp_sub_left r |>.symm
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mp h1).div_const _
  have hv : ∀ u ∈ Ioo a r,
      (∫ s in Ioo u r, (r - s) ^ (β - 1) / Real.Gamma β) =
        (r - u) ^ β / Real.Gamma (β + 1) := fun u hu ↦ by
    rw [integral_div, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hu.2.le,
      intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ (β - 1)) r, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne',
      sub_zero, Real.Gamma_add_one hβ.ne']
    field_simp [hβ.ne', hGβ.ne']
  let μ := volume.restrict (Ioo a r)
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
    AEStronglyMeasurable.indicator
      ((((measurable_const.sub measurable_fst).pow_const _).div_const
        _).aestronglyMeasurable.smul hh.1.comp_snd) hS
  have hdom : IntegrableOn
      (fun u : ℝ ↦ ((r - a) ^ β / Real.Gamma (β + 1)) * ‖h u‖) (Ioo a r) :=
    hh.norm.const_mul _
  have hG_int : IntegrableOn G (Ioo a r ×ˢ Ioo a r) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff' hG_meas]
    refine ⟨?_, hdom.mono' hG_meas.norm.prod_swap.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hsub_u : Ioo u r ⊆ Ioo a r := Ioo_subset_Ioo_left hu.1.le
      refine ((integrable_indicator_iff measurableSet_Ioo).mpr (by
        rw [IntegrableOn, Measure.restrict_restrict_of_subset hsub_u]
        exact (hp u hu).smul_const (h u))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hus : u < s <;> simp [G, hus, hs.2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hsub_u : Ioo u r ⊆ Ioo a r := Ioo_subset_Ioo_left hu.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq : (∫ s, ‖G (s, u)‖ ∂μ) =
          (∫ s in Ioo u r, (r - s) ^ (β - 1) / Real.Gamma β) * ‖h u‖ := by
        calc ∫ s, ‖G (s, u)‖ ∂μ
            = ∫ s, (Ioo u r).indicator
                (fun s ↦ ((r - s) ^ (β - 1) / Real.Gamma β) * ‖h u‖) s ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              by_cases hus : u < s
              · simp [G, hus, indicator_of_mem (show s ∈ Ioo u r from ⟨hus, hs.2⟩),
                  norm_smul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
                  abs_of_pos hGβ]
              · simp [G, hus, show s ∉ Ioo u r from fun h' ↦ hus h'.1]
          _ = _ := by
              rw [integral_indicator measurableSet_Ioo,
                Measure.restrict_restrict_of_subset hsub_u, integral_mul_const]
      rw [heq, hv u hu]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_pos.mpr hu.2).le (by linarith [hu.1]) hβ.le)
          hGβ1.le) (norm_nonneg _)
  have h1 : riemannLiouvilleIntegral β a (fun s ↦ ∫ u in Ioo a s, h u) r =
      ∫ s in Ioo a r, ∫ u in Ioo a r, G (s, u) := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsub_s : Ioo a s ⊆ Ioo a r := Ioo_subset_Ioo_right hs.2.le
    have hsl : (∫ u in Ioo a r, G (s, u)) = ∫ u in Ioo a r, (Ioo a s).indicator
        (fun u ↦ ((r - s) ^ (β - 1) / Real.Gamma β) • h u) u := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      by_cases hus : u < s <;> simp [G, hus, hu.1]
    rw [hsl, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub_s,
      integral_smul]
  have h2 : (∫ u in Ioo a r, ∫ s in Ioo a r, G (s, u)) =
      ∫ u in Ioo a r, ((r - u) ^ β / Real.Gamma (β + 1)) • h u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hsub_u : Ioo u r ⊆ Ioo a r := Ioo_subset_Ioo_left hu.1.le
    have hsl : (∫ s in Ioo a r, G (s, u)) = ∫ s in Ioo a r, (Ioo u r).indicator
        (fun s ↦ ((r - s) ^ (β - 1) / Real.Gamma β) • h u) s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      by_cases hus : u < s <;> simp [G, hus, hs.2]
    rw [hsl, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hsub_u, integral_smul_const, hv u hu]
  rw [h1, ← setIntegral_prod G hG_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ G p.swap) hG_int.swap]
  exact h2

/-- **Compact-interval continuity of `MeasureTheory.riemannLiouvilleIntegral` for bounded
measurable integrands**: on a real Banach space $E$, if $0 < \beta < 1$, $c \le T$, $h$ is
a.e. strongly measurable on $(c, T)$ with $\|h(s)\| \le B$ almost everywhere on $(c, T)$, then
$I_{c^+}^\beta h$ is continuous on $[c, T]$ (with uniform $\beta$-Hölder modulus). -/
private lemma continuousOn_riemannLiouvilleIntegral_of_ae_norm_le {β c T B : ℝ} {h : ℝ → E}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcT : c ≤ T)
    (hmeas : AEStronglyMeasurable h (volume.restrict (Ioo c T)))
    (hB_nn : 0 ≤ B) (hB : ∀ᵐ s ∂volume.restrict (Ioo c T), ‖h s‖ ≤ B) :
    ContinuousOn (riemannLiouvilleIntegral β c h) (Icc c T) := by
  rcases eq_or_lt_of_le hcT with rfl | hlt_cT
  · simp [continuousOn_singleton]
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hGβ1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hrl_int : ∀ t ∈ Icc c T, IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (β - 1) / Real.Gamma β) • h s) (Ioo c t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hct
    · simp
    · have hdom : IntegrableOn (fun s : ℝ ↦ (B / Real.Gamma β) * (t - s) ^ (β - 1)) (Ioo c t) := by
        have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hct).le).mpr
          (integrableOn_rpow_Ioo hβ0 (sub_pos.mpr hct).le)
        have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (β - 1)) volume c t := by
          simpa only [sub_sub_cancel, sub_zero] using h0.comp_sub_left t |>.symm
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp h1).const_mul _
      have hm_t : AEStronglyMeasurable
          (fun s : ℝ ↦ ((t - s) ^ (β - 1) / Real.Gamma β) • h s)
          (volume.restrict (Ioo c t)) :=
        (((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable.smul
          (hmeas.mono_set (Ioo_subset_Ioo_right ht.2))
      refine hdom.mono' hm_t ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hB] with s hs hsB
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hts _),
        abs_of_pos hGβ]
      calc (t - s) ^ (β - 1) / Real.Gamma β * ‖h s‖
          ≤ (t - s) ^ (β - 1) / Real.Gamma β * B :=
            mul_le_mul_of_nonneg_left hsB (div_nonneg (Real.rpow_nonneg hts.le _) hGβ.le)
        _ = (B / Real.Gamma β) * (t - s) ^ (β - 1) := by ring
  have hinc : ∀ t₁ t₂ : ℝ, c ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      ‖riemannLiouvilleIntegral β c h t₂ - riemannLiouvilleIntegral β c h t₁‖ ≤
        (2 * B / Real.Gamma (β + 1)) * (t₂ - t₁) ^ β := by
    intro t₁ t₂ ht₁ ht12 ht₂
    rcases eq_or_lt_of_le ht12 with rfl | hlt12
    · simp [Real.zero_rpow hβ0.ne']
    have hint_sub : ∀ p q : ℝ, c ≤ p → p < q → q ≤ T →
        ‖riemannLiouvilleIntegral β p h q‖ ≤ B * (q - p) ^ β / Real.Gamma (β + 1) := by
      intro p q hp hpq hq
      have hdom : IntegrableOn (fun s : ℝ ↦ (B / Real.Gamma β) * (q - s) ^ (β - 1))
          (Ioo p q) := by
        have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hpq).le).mpr
          (integrableOn_rpow_Ioo hβ0 (sub_pos.mpr hpq).le)
        have h1 : IntervalIntegrable (fun s : ℝ ↦ (q - s) ^ (β - 1)) volume p q := by
          simpa only [sub_sub_cancel, sub_zero] using h0.comp_sub_left q |>.symm
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpq.le).mp h1).const_mul _
      have hval : (∫ s in Ioo p q, (B / Real.Gamma β) * (q - s) ^ (β - 1)) =
          B * (q - p) ^ β / Real.Gamma (β + 1) := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hpq.le,
          intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β - 1)) q, sub_self,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ0.ne', sub_zero,
          Real.Gamma_add_one hβ0.ne']
        field_simp [hβ0.ne', hGβ.ne']
      rw [riemannLiouvilleIntegral_def, ← hval]
      refine norm_integral_le_of_norm_le hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset
          (fun s (hs : s ∈ Ioo p q) ↦ (⟨hp.trans_lt hs.1, hs.2.trans_le hq⟩ : s ∈ Ioo c T))
          hB] with s hs hsB
      have hqs : 0 < q - s := sub_pos.mpr hs.2
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hqs _),
        abs_of_pos hGβ]
      calc (q - s) ^ (β - 1) / Real.Gamma β * ‖h s‖
          ≤ (q - s) ^ (β - 1) / Real.Gamma β * B :=
            mul_le_mul_of_nonneg_left hsB (div_nonneg (Real.rpow_nonneg hqs.le _) hGβ.le)
        _ = (B / Real.Gamma β) * (q - s) ^ (β - 1) := by ring
    rcases eq_or_lt_of_le ht₁ with h_eq | hct₁
    · subst h_eq
      rw [riemannLiouvilleIntegral_same, sub_zero]
      calc ‖riemannLiouvilleIntegral β c h t₂‖
          ≤ B * (t₂ - c) ^ β / Real.Gamma (β + 1) := hint_sub c t₂ le_rfl hlt12 ht₂
        _ ≤ (2 * B / Real.Gamma (β + 1)) * (t₂ - c) ^ β := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (sub_nonneg.mpr ht12) _))
              hGβ1.le
    · have hct₂ : c < t₂ := hct₁.trans hlt12
      have hint2_full := hrl_int t₂ ⟨hct₂.le, ht₂⟩
      have hint2_left := hint2_full.mono_set (Ioo_subset_Ioo_right ht12)
      have hint2_right := hint2_full.mono_set (Ioo_subset_Ioo_left ht₁)
      have hint1_left := hrl_int t₁ ⟨ht₁, ht12.trans ht₂⟩
      have hsplit : riemannLiouvilleIntegral β c h t₂ =
          (∫ s in Ioo c t₁, ((t₂ - s) ^ (β - 1) / Real.Gamma β) • h s) +
            riemannLiouvilleIntegral β t₁ h t₂ := by
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
          setIntegral_congr_set (ae_eq_Ioo_split hct₁ hlt12),
          setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (h₁.2.trans h₂.1).false)
            measurableSet_Ioo hint2_left hint2_right]
      have hdiff_eq : riemannLiouvilleIntegral β c h t₂ - riemannLiouvilleIntegral β c h t₁ =
          (∫ s in Ioo c t₁, (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • h s) +
            riemannLiouvilleIntegral β t₁ h t₂ := by
        rw [hsplit]
        nth_rw 2 [riemannLiouvilleIntegral_def]
        rw [add_sub_right_comm, ← integral_sub hint2_left hint1_left]
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [← sub_smul, sub_div]
      have h1 : IntegrableOn (fun s : ℝ ↦ (t₁ - s) ^ (β - 1)) (Ioo c t₁) := by
        have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hct₁).le).mpr
          (integrableOn_rpow_Ioo hβ0 (sub_pos.mpr hct₁).le)
        have h' : IntervalIntegrable (fun s : ℝ ↦ (t₁ - s) ^ (β - 1)) volume c t₁ := by
          simpa only [sub_sub_cancel, sub_zero] using h0.comp_sub_left t₁ |>.symm
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hct₁.le).mp h'
      have h2 : IntegrableOn (fun s : ℝ ↦ (t₂ - s) ^ (β - 1)) (Ioo c t₁) := by
        have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hct₂).le).mpr
          (integrableOn_rpow_Ioo hβ0 (sub_pos.mpr hct₂).le)
        have h' : IntervalIntegrable (fun s : ℝ ↦ (t₂ - s) ^ (β - 1)) volume c t₂ := by
          simpa only [sub_sub_cancel, sub_zero] using h0.comp_sub_left t₂ |>.symm
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hct₂.le).mp h').mono_set
          (Ioo_subset_Ioo_right ht12)
      have hleft_le : ‖∫ s in Ioo c t₁,
          (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • h s‖ ≤
          B * (t₂ - t₁) ^ β / Real.Gamma (β + 1) := by
        have hint_val1 : (∫ s in Ioo c t₁, (t₁ - s) ^ (β - 1)) = (t₁ - c) ^ β / β := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hct₁.le,
            intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β - 1)) t₁, sub_self,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ0.ne', sub_zero]
        have hint_val2 : (∫ s in Ioo c t₁, (t₂ - s) ^ (β - 1)) =
            ((t₂ - c) ^ β - (t₂ - t₁) ^ β) / β := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hct₁.le,
            intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β - 1)) t₂,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel]
        have hrpow_sub : (t₁ - c) ^ β - ((t₂ - c) ^ β - (t₂ - t₁) ^ β) ≤ (t₂ - t₁) ^ β := by
          have hle : (t₁ - c) ^ β ≤ (t₂ - c) ^ β :=
            Real.rpow_le_rpow (sub_pos.mpr hct₁).le (by linarith) hβ0.le
          linarith
        calc ‖∫ s in Ioo c t₁,
                (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • h s‖
            ≤ ∫ s in Ioo c t₁,
                (B / Real.Gamma β) * ((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) := by
              refine norm_integral_le_of_norm_le ((h1.sub h2).const_mul _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo,
                ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (ht12.trans ht₂))
                  hB] with s hs hsB
              have hs1 : 0 < t₁ - s := sub_pos.mpr hs.2
              have hs2 : t₁ - s ≤ t₂ - s := by linarith
              have hrp : (t₂ - s) ^ (β - 1) ≤ (t₁ - s) ^ (β - 1) :=
                Real.rpow_le_rpow_of_nonpos hs1 hs2 (by linarith)
              rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hGβ,
                abs_of_nonpos (sub_nonpos.mpr hrp), neg_sub]
              calc ((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) / Real.Gamma β * ‖h s‖
                  ≤ ((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) / Real.Gamma β * B :=
                    mul_le_mul_of_nonneg_left hsB (div_nonneg (sub_nonneg.mpr hrp) hGβ.le)
                _ = (B / Real.Gamma β) * ((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) := by ring
          _ = (B / Real.Gamma β) *
                (((t₁ - c) ^ β - ((t₂ - c) ^ β - (t₂ - t₁) ^ β)) / β) := by
              rw [integral_const_mul, integral_sub h1 h2, hint_val1, hint_val2, ← sub_div]
          _ ≤ (B / Real.Gamma β) * ((t₂ - t₁) ^ β / β) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow_sub hβ0.le)
                (div_nonneg hB_nn hGβ.le)
          _ = B * (t₂ - t₁) ^ β / Real.Gamma (β + 1) := by
              rw [Real.Gamma_add_one hβ0.ne']; field_simp [hβ0.ne', hGβ.ne']
      rw [hdiff_eq]
      calc ‖(∫ s in Ioo c t₁, (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • h s) +
              riemannLiouvilleIntegral β t₁ h t₂‖
          ≤ ‖∫ s in Ioo c t₁, (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • h s‖ +
              ‖riemannLiouvilleIntegral β t₁ h t₂‖ := norm_add_le _ _
        _ ≤ B * (t₂ - t₁) ^ β / Real.Gamma (β + 1) + B * (t₂ - t₁) ^ β / Real.Gamma (β + 1) :=
            add_le_add hleft_le (hint_sub t₁ t₂ ht₁ hlt12 ht₂)
        _ = (2 * B / Real.Gamma (β + 1)) * (t₂ - t₁) ^ β := by ring
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let K_c : ℝ := 2 * B / Real.Gamma (β + 1) + 1
  have hKc_pos : 0 < K_c := by positivity
  let δ : ℝ := (ε / K_c) ^ (1 / β)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hKc_pos) _
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have habs_lt : |t - t₀| < δ := by simpa only [Real.dist_eq] using hdist
  have hrp_lt : |t - t₀| ^ β < ε / K_c := by
    calc |t - t₀| ^ β < δ ^ β := Real.rpow_lt_rpow (abs_nonneg _) habs_lt hβ0
      _ = ε / K_c := by
          dsimp [δ]; rw [← Real.rpow_mul (div_nonneg hε.le hKc_pos.le), one_div_mul_cancel hβ0.ne',
            Real.rpow_one]
  have hnorm_le : ‖riemannLiouvilleIntegral β c h t - riemannLiouvilleIntegral β c h t₀‖ ≤
      (2 * B / Real.Gamma (β + 1)) * |t - t₀| ^ β := by
    rcases le_total t₀ t with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hinc t₀ t ht₀.1 hle ht.2
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hinc t t₀ ht.1 hle ht₀.2
  calc ‖riemannLiouvilleIntegral β c h t - riemannLiouvilleIntegral β c h t₀‖
      ≤ (2 * B / Real.Gamma (β + 1)) * |t - t₀| ^ β := hnorm_le
    _ ≤ K_c * |t - t₀| ^ β :=
        mul_le_mul_of_nonneg_right (by dsimp [K_c]; linarith) (Real.rpow_nonneg (abs_nonneg _) _)
    _ < K_c * (ε / K_c) := mul_lt_mul_of_pos_left hrp_lt hKc_pos
    _ = ε := mul_div_cancel₀ ε hKc_pos.ne'

/-- Continuity of `MeasureTheory.caputoDeriv` on $(a, T]$ along an absolutely continuous curve on
$[a, T]$ in finite dimension whose derivative satisfies $\|\mathrm{deriv}\,x(s)\| \le C_T (s -
a)^{\alpha - 1}$ almost everywhere on $(a, T)$. -/
private lemma continuousOn_Ioc_caputoDeriv_of_ac_deriv_le [FiniteDimensional ℝ E] {α a T C_T : ℝ}
    {x : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (haT : a < T) (hCT_nn : 0 ≤ C_T)
    (hac : AbsolutelyContinuousOnInterval x a T)
    (hderiv_ae : ∀ᵐ s ∂volume.restrict (Ioo a T), ‖deriv x s‖ ≤ C_T * (s - a) ^ (α - 1)) :
    ContinuousOn (caputoDeriv α a x) (Ioc a T) := by
  intro t₀ ht₀
  let c : ℝ := (a + t₀) / 2
  have hac_lt : a < c := by dsimp [c]; linarith [ht₀.1]
  have hct₀ : c < t₀ := by dsimp [c]; linarith [ht₀.1]
  have hcT : c < T := hct₀.trans_le ht₀.2
  let δ : ℝ := (t₀ - c) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hderiv_int : IntegrableOn (deriv x) (Ioo a T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le haT.le).mp
      hac.intervalIntegrable_deriv_of_finiteDimensional
  have hderiv_ac : IntegrableOn (deriv x) (Ioo a c) :=
    hderiv_int.mono_set (Ioo_subset_Ioo_right hcT.le)
  -- Tail `t ↦ ∫ s in Ioo a c, ((t - s)^(-α) / Γ(1 - α)) • deriv x s` is continuous at `t₀`!
  have hnhds : Ioo (c + δ) (T + 1) ∈ 𝓝 t₀ :=
    Ioo_mem_nhds (by dsimp [δ]; linarith) (by linarith [ht₀.2])
  have htail_cont : ContinuousAt
      (fun t ↦ ∫ s in Ioo a c, ((t - s) ^ (-α) / Real.Gamma (1 - α)) • deriv x s) t₀ := by
    let K_b : ℝ := δ ^ (-α) / Real.Gamma (1 - α)
    refine continuousAt_of_dominated (bound := fun s ↦ K_b * ‖deriv x s‖)
      (by filter_upwards [hnhds] with t ht
          exact (((measurable_const.sub measurable_id).pow_const _).div_const
            _).aestronglyMeasurable.smul hderiv_ac.1)
      (by filter_upwards [hnhds] with t ht
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts : δ ≤ t - s := by linarith [hs.2, ht.1]
          have hrp : (t - s) ^ (-α) ≤ δ ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos hδ hts (by linarith)
          rw [norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos (hδ.trans_le hts) _), abs_of_pos hG1α]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrp hG1α.le)
            (norm_nonneg _))
      (hderiv_ac.norm.const_mul K_b)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hpos : 0 < t₀ - s := by linarith [hs.2, hct₀]
          exact ((((continuousAt_id.sub continuousAt_const).rpow_const
            (Or.inl hpos.ne')).div_const _).smul continuousAt_const))
  -- Head `riemannLiouvilleIntegral (1 - α) c (deriv x)` is continuous on `Icc c T`!
  have hB_nn : 0 ≤ C_T * (c - a) ^ (α - 1) :=
    mul_nonneg hCT_nn (Real.rpow_nonneg (sub_pos.mpr hac_lt).le _)
  have hhead_cont : ContinuousOn (riemannLiouvilleIntegral (1 - α) c (deriv x)) (Icc c T) := by
    refine continuousOn_riemannLiouvilleIntegral_of_ae_norm_le (by linarith) (by linarith) hcT.le
      (hderiv_int.mono_set (Ioo_subset_Ioo_left hac_lt.le)).1 hB_nn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hac_lt.le) hderiv_ae] with s hs hsB
    have hcs : c - a ≤ s - a := by linarith [hs.1]
    exact hsB.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hac_lt) hcs (by linarith)) hCT_nn)
  have hsum_cont : ContinuousWithinAt
      (fun t ↦ (∫ s in Ioo a c, ((t - s) ^ (-α) / Real.Gamma (1 - α)) • deriv x s) +
        riemannLiouvilleIntegral (1 - α) c (deriv x) t)
      (Ioc c T) t₀ :=
    htail_cont.continuousWithinAt.add
      ((hhead_cont t₀ ⟨hct₀.le, ht₀.2⟩).mono Ioc_subset_Icc_self)
  have hcongr_sum : ContinuousWithinAt (caputoDeriv α a x) (Ioc c T) t₀ := by
    refine hsum_cont.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [caputoDeriv_def, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      have h1 : IntegrableOn (fun s ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) • deriv x s)
          (Ioo a c) := by
        have hdom : IntegrableOn (fun s : ℝ ↦ ((t - c) ^ (-α) / Real.Gamma (1 - α)) * ‖deriv x s‖)
            (Ioo a c) := hderiv_ac.norm.const_mul _
        refine hdom.mono' ((((measurable_const.sub measurable_id).pow_const _).div_const
          _).aestronglyMeasurable.smul hderiv_ac.1) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have htc : 0 < t - c := sub_pos.mpr ht.1
        have hts : t - c ≤ t - s := by linarith [hs.2]
        rw [norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos (htc.trans_le hts) _), abs_of_pos hG1α]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos htc hts (by linarith)) hG1α.le)
          (norm_nonneg _)
      have h2 : IntegrableOn (fun s ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv x s)
          (Ioo c t) := by
        have hdom : IntegrableOn
            (fun s : ℝ ↦ (C_T * (c - a) ^ (α - 1) / Real.Gamma (1 - α)) * (t - s) ^ (1 - α - 1))
            (Ioo c t) := by
          have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr ht.1).le).mpr
            (integrableOn_rpow_Ioo (α := 1 - α) (by linarith) (sub_pos.mpr ht.1).le)
          have h' : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (1 - α - 1)) volume c t := by
            simpa only [sub_sub_cancel, sub_zero] using h0.comp_sub_left t |>.symm
          exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp h').const_mul _
        refine hdom.mono' ((((measurable_const.sub measurable_id).pow_const _).div_const
          _).aestronglyMeasurable.smul
          (hderiv_int.mono_set (fun s (hs : s ∈ Ioo c t) ↦
            (⟨hac_lt.trans hs.1, hs.2.trans_le ht.2⟩ : s ∈ Ioo a T))).1) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset
            (fun s (hs : s ∈ Ioo c t) ↦ (⟨hac_lt.trans hs.1, hs.2.trans_le ht.2⟩ : s ∈ Ioo a T))
            hderiv_ae] with s hs hsB
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hcs : c - a ≤ s - a := by linarith [hs.1]
        have hsB' : ‖deriv x s‖ ≤ C_T * (c - a) ^ (α - 1) :=
          hsB.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hac_lt) hcs (by linarith)) hCT_nn)
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hts _),
          abs_of_pos hG1α]
        calc (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * ‖deriv x s‖
            ≤ (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * (C_T * (c - a) ^ (α - 1)) :=
              mul_le_mul_of_nonneg_left hsB' (div_nonneg (Real.rpow_nonneg hts.le _) hG1α.le)
          _ = (C_T * (c - a) ^ (α - 1) / Real.Gamma (1 - α)) * (t - s) ^ (1 - α - 1) := by ring
      have h1' : IntegrableOn (fun s ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv x s)
          (Ioo a c) :=
        IntegrableOn.congr_fun h1
          (fun s _ ↦ by rw [show (1 : ℝ) - α - 1 = -α by ring]) measurableSet_Ioo
      rw [setIntegral_congr_set (ae_eq_Ioo_split hac_lt ht.1),
        setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (h₁.2.trans h₂.1).false)
          measurableSet_Ioo h1' h2]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [show (1 : ℝ) - α - 1 = -α by ring]
    · rw [caputoDeriv_def, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      -- Same split at `t₀`
      have h1 : IntegrableOn (fun s ↦ ((t₀ - s) ^ (-α) / Real.Gamma (1 - α)) • deriv x s)
          (Ioo a c) := by
        have hdom : IntegrableOn
            (fun s : ℝ ↦ ((t₀ - c) ^ (-α) / Real.Gamma (1 - α)) * ‖deriv x s‖) (Ioo a c) :=
          hderiv_ac.norm.const_mul _
        refine hdom.mono' ((((measurable_const.sub measurable_id).pow_const _).div_const
          _).aestronglyMeasurable.smul hderiv_ac.1) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have htc : 0 < t₀ - c := sub_pos.mpr hct₀
        have hts : t₀ - c ≤ t₀ - s := by linarith [hs.2]
        rw [norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos (htc.trans_le hts) _), abs_of_pos hG1α]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos htc hts (by linarith)) hG1α.le)
          (norm_nonneg _)
      have h2 : IntegrableOn (fun s ↦ ((t₀ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv x s)
          (Ioo c t₀) := by
        have hdom : IntegrableOn
            (fun s : ℝ ↦ (C_T * (c - a) ^ (α - 1) / Real.Gamma (1 - α)) * (t₀ - s) ^ (1 - α - 1))
            (Ioo c t₀) := by
          have h0 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hct₀).le).mpr
            (integrableOn_rpow_Ioo (α := 1 - α) (by linarith) (sub_pos.mpr hct₀).le)
          have h' : IntervalIntegrable (fun s : ℝ ↦ (t₀ - s) ^ (1 - α - 1)) volume c t₀ := by
            simpa only [sub_sub_cancel, sub_zero] using h0.comp_sub_left t₀ |>.symm
          exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hct₀.le).mp h').const_mul _
        refine hdom.mono' ((((measurable_const.sub measurable_id).pow_const _).div_const
          _).aestronglyMeasurable.smul
          (hderiv_int.mono_set (fun s (hs : s ∈ Ioo c t₀) ↦
            (⟨hac_lt.trans hs.1, hs.2.trans_le ht₀.2⟩ : s ∈ Ioo a T))).1) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset
            (fun s (hs : s ∈ Ioo c t₀) ↦ (⟨hac_lt.trans hs.1, hs.2.trans_le ht₀.2⟩ : s ∈ Ioo a T))
            hderiv_ae] with s hs hsB
        have hts : 0 < t₀ - s := sub_pos.mpr hs.2
        have hcs : c - a ≤ s - a := by linarith [hs.1]
        have hsB' : ‖deriv x s‖ ≤ C_T * (c - a) ^ (α - 1) :=
          hsB.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hac_lt) hcs (by linarith)) hCT_nn)
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hts _),
          abs_of_pos hG1α]
        calc (t₀ - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * ‖deriv x s‖
            ≤ (t₀ - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * (C_T * (c - a) ^ (α - 1)) :=
              mul_le_mul_of_nonneg_left hsB' (div_nonneg (Real.rpow_nonneg hts.le _) hG1α.le)
          _ = (C_T * (c - a) ^ (α - 1) / Real.Gamma (1 - α)) * (t₀ - s) ^ (1 - α - 1) := by ring
      have h1' : IntegrableOn (fun s ↦ ((t₀ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv x s)
          (Ioo a c) :=
        IntegrableOn.congr_fun h1
          (fun s _ ↦ by rw [show (1 : ℝ) - α - 1 = -α by ring]) measurableSet_Ioo
      rw [setIntegral_congr_set (ae_eq_Ioo_split hac_lt hct₀),
        setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (h₁.2.trans h₂.1).false)
          measurableSet_Ioo h1' h2]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [show (1 : ℝ) - α - 1 = -α by ring]
  exact hcongr_sum.mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ioc a T) (Ioi_mem_nhds hct₀))
      fun s hs ↦ ⟨hs.2, hs.1.2⟩)

/-- **Singular derivative bound, Riemann–Liouville norm-integrability, and Caputo equivalence** for
any Volterra fractional integral solution on $[a, T]$ ($a < T$) in finite dimension: there exists
$C_T \ge 0$ such that $\|\mathrm{deriv}\,x(t)\| \le C_T (t - a)^{\alpha - 1}$ at every point of
$(a, T)$ where $x$ is differentiable (hence almost everywhere on $(a, T)$),
$\|\mathrm{deriv}\,x\|$ is Riemann–Liouville integrable of order $1 - \alpha$ at every
$t \in (a, T]$, and $x$ is a Caputo solution on $[a, T]$. -/
theorem IsVolterraCaputoSolutionOn.exists_norm_deriv_le_and_isCaputoSolutionOn_Icc
    [FiniteDimensional ℝ E] {α a T : ℝ} {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (haT : a < T) (hf : LocallyLipschitzOn Ω f)
    (hx : IsVolterraCaputoSolutionOn α a (Icc a T) Ω f x₀ x) :
    (∃ C_T : ℝ, 0 ≤ C_T ∧
      (∀ t ∈ Ioo a T, DifferentiableAt ℝ x t → ‖deriv x t‖ ≤ C_T * (t - a) ^ (α - 1)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a T), ‖deriv x t‖ ≤ C_T * (t - a) ^ (α - 1))) ∧
    (∀ t ∈ Ioc a T, RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖deriv x s‖) t) ∧
    IsCaputoSolutionOn α a (Icc a T) Ω f x₀ x := by
  obtain ⟨C_T, hCT_nn, hbound⟩ := hx.norm_sub_le_rpow_sub hα0 hα1 haT hf
  have hac : AbsolutelyContinuousOnInterval x a T :=
    hx.absolutelyContinuousOnInterval hα0 hα1 haT.le hf
  have hderiv_pt : ∀ t ∈ Ioo a T, DifferentiableAt ℝ x t →
      ‖deriv x t‖ ≤ C_T * (t - a) ^ (α - 1) := by
    intro t ht hdiff
    let φ : ℝ → ℝ := fun s ↦ (C_T / α) * (s - a) ^ α
    have hφ_deriv : HasDerivAt φ (C_T * (t - a) ^ (α - 1)) t := by
      have hd := (((hasDerivAt_id' t).sub_const a).rpow_const
        (p := α) (Or.inl (sub_pos.mpr ht.1).ne')).const_mul (C_T / α)
      refine hd.congr_deriv ?_
      field_simp [hα0.ne']
    have hsl_x : Tendsto (fun s ↦ ‖slope x t s‖) (𝓝[>] t) (𝓝 ‖deriv x t‖) :=
      (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).norm.mono_left
        (nhdsWithin_mono t fun _ h ↦ h.ne')
    have hsl_φ : Tendsto (slope φ t) (𝓝[>] t) (𝓝 (C_T * (t - a) ^ (α - 1))) :=
      (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
        (nhdsWithin_mono t fun _ h ↦ h.ne')
    have hev : ∀ᶠ s in 𝓝[>] t, ‖slope x t s‖ ≤ slope φ t s := by
      filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
      have hpos : 0 < s - t := sub_pos.mpr hs.1
      rw [slope_def_module, slope_def_field, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hpos, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      dsimp only [φ]
      rw [← mul_sub]
      exact hbound t s ht.1.le hs.1.le hs.2.le
    exact le_of_tendsto_of_tendsto hsl_x hsl_φ hev
  have hderiv_ae : ∀ᵐ t ∂volume.restrict (Ioo a T), ‖deriv x t‖ ≤ C_T * (t - a) ^ (α - 1) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht ht_mem
    have htu : t ∈ uIcc a T := by rw [uIcc_of_le haT.le]; exact Ioo_subset_Icc_self ht_mem
    exact hderiv_pt t ht_mem (ht htu)
  have hrl_norm : ∀ t ∈ Ioc a T, RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖deriv x s‖) t := by
    intro t ht
    have hderiv_int : IntegrableOn (deriv x) (Ioo a t) := by
      have hsub : uIcc a t ⊆ uIcc a T := by
        rw [uIcc_of_le ht.1.le, uIcc_of_le haT.le]; exact Icc_subset_Icc_right ht.2
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp
        (hac.mono hsub).intervalIntegrable_deriv_of_finiteDimensional
    have hbeta : IntegrableOn
        (fun s : ℝ ↦ (C_T / Real.Gamma (1 - α)) * ((t - s) ^ (-α) * (s - a) ^ (α - 1)))
        (Ioo a t) := by
      have hb := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (p := a) (q := t) (α := α - 1) (β := -α) (by linarith) (by linarith)
      have hb' : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-α) * (s - a) ^ (α - 1)) (Ioo a t) := by
        refine (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp (hb.congr fun s hs ↦ ?_)
        rw [uIoc_of_le ht.1.le] at hs
        rw [abs_of_pos (sub_pos.mpr hs.1), abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub, mul_comm]
      exact hb'.const_mul _
    rw [riemannLiouvilleIntegrable_iff]
    have hmeas : AEStronglyMeasurable
        (fun s : ℝ ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • ‖deriv x s‖)
        (volume.restrict (Ioo a t)) :=
      (((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable.smul
        hderiv_int.1.norm
    refine hbeta.mono' hmeas ?_
    have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hderiv_ae] with s hs hs_le
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [show (1 : ℝ) - α - 1 = -α by ring, smul_eq_mul, Real.norm_of_nonneg
      (mul_nonneg (div_nonneg (Real.rpow_nonneg hts.le _) hG1α.le) (norm_nonneg _))]
    calc (t - s) ^ (-α) / Real.Gamma (1 - α) * ‖deriv x s‖
        ≤ (t - s) ^ (-α) / Real.Gamma (1 - α) * (C_T * (s - a) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hs_le (div_nonneg (Real.rpow_nonneg hts.le _) hG1α.le)
      _ = (C_T / Real.Gamma (1 - α)) * ((t - s) ^ (-α) * (s - a) ^ (α - 1)) := by ring
  have hrl_vec : ∀ t ∈ Ioc a T, RiemannLiouvilleIntegrable (1 - α) a (deriv x) t := by
    intro t ht
    have hderiv_int : IntegrableOn (deriv x) (Ioo a t) := by
      have hsub : uIcc a t ⊆ uIcc a T := by
        rw [uIcc_of_le ht.1.le, uIcc_of_le haT.le]; exact Icc_subset_Icc_right ht.2
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp
        (hac.mono hsub).intervalIntegrable_deriv_of_finiteDimensional
    have hnorm := hrl_norm t ht
    rw [riemannLiouvilleIntegrable_iff] at hnorm ⊢
    have hmeas : AEStronglyMeasurable
        (fun s : ℝ ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv x s)
        (volume.restrict (Ioo a t)) :=
      (((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable.smul
        hderiv_int.1
    have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    refine hnorm.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [norm_smul, smul_eq_mul,
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hts.le _) hG1α.le)]
  have hcap_cont : ContinuousOn (caputoDeriv α a x) (Ioc a T) :=
    continuousOn_Ioc_caputoDeriv_of_ac_deriv_le hα0 hα1 haT hCT_nn hac hderiv_ae
  let gext : ℝ → E := fun s ↦ f (x (min s T))
  have hgext_cont : ContinuousOn gext (Icc a (T + 1)) := by
    let K : Set E := x '' Icc a T
    have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn hx.continuousOn
    obtain ⟨_, hLip⟩ := (hf.mono (image_subset_iff.mpr hx.mapsTo)).exists_lipschitzOnWith_of_compact
      hK_comp
    have hmap : MapsTo (fun s : ℝ ↦ min s T) (Icc a (T + 1)) (Icc a T) := fun s hs ↦
      ⟨le_min hs.1 haT.le, min_le_right s T⟩
    exact hLip.continuousOn.comp
      (hx.continuousOn.comp (continuous_id.min continuous_const).continuousOn hmap)
      (fun s hs ↦ mem_image_of_mem x (hmap hs))
  have hg_cont : ContinuousOn (fun s ↦ f (x s)) (Icc a T) :=
    (hgext_cont.mono (Icc_subset_Icc_right (by linarith))).congr fun s hs ↦ by
      dsimp only [gext]; rw [min_eq_left hs.2]
  let y : ℝ → E := fun s ↦ x₀ + riemannLiouvilleIntegral α a gext s
  have hy_eq : EqOn x y (Icc a T) := fun s hs ↦ by
    rw [hx.volterra_eq s hs hs.1]
    dsimp only [y]
    congr 1
    exact riemannLiouvilleIntegral_congr fun u hu ↦ by
      dsimp only [Function.comp_apply, gext]
      rw [min_eq_left (hu.2.le.trans hs.2)]
  have hprim : ∀ r ∈ Icc a T,
      (∫ τ in Ioo a r, caputoDeriv α a x τ) = ∫ τ in Ioo a r, f (x τ) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | har
    · simp
    · have hsub_r : uIcc a r ⊆ uIcc a T := by
        rw [uIcc_of_le hr.1, uIcc_of_le haT.le]; exact Icc_subset_Icc_right hr.2
      have hderiv_r : IntegrableOn (deriv x) (Ioo a r) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mp
          (hac.mono hsub_r).intervalIntegrable_deriv_of_finiteDimensional
      have hlhs_G₂ : (∫ τ in Ioo a r, caputoDeriv α a x τ) =
          ∫ u in Ioo a r, ((r - u) ^ (1 - α) / Real.Gamma (2 - α)) • deriv x u := by
        simpa only [caputoDeriv_def, show (1 : ℝ) - α + 1 = 2 - α by ring] using
          integral_riemannLiouvilleIntegral_Ioo (β := 1 - α) (by linarith) hderiv_r
      have hrhs_G₁ : riemannLiouvilleIntegral (1 - α) a (fun s ↦ x s - x₀) r =
          ∫ u in Ioo a r, ((r - u) ^ (1 - α) / Real.Gamma (2 - α)) • deriv x u := by
        have hftc : riemannLiouvilleIntegral (1 - α) a (fun s ↦ x s - x₀) r =
            riemannLiouvilleIntegral (1 - α) a (fun s ↦ ∫ u in Ioo a s, deriv x u) r := by
          refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
          have hac_s : AbsolutelyContinuousOnInterval x a s := hac.mono (by
            rw [uIcc_of_le hs.1.le, uIcc_of_le haT.le]
            exact Icc_subset_Icc_right (hs.2.le.trans hr.2))
          rw [← hx.init, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hs.1.le]
          exact hac_s.integral_deriv_eq_sub_of_finiteDimensional.symm
        rw [hftc]
        simpa only [show (1 : ℝ) - α + 1 = 2 - α by ring] using
          riemannLiouvilleIntegral_integral_Ioo (β := 1 - α) (by linarith) hderiv_r
      have hsemi : riemannLiouvilleIntegral (1 - α) a (fun s ↦ x s - x₀) r =
          ∫ τ in Ioo a r, f (x τ) := by
        have hcongr : riemannLiouvilleIntegral (1 - α) a (fun s ↦ x s - x₀) r =
            riemannLiouvilleIntegral (1 - α) a (riemannLiouvilleIntegral α a gext) r :=
          riemannLiouvilleIntegral_congr fun s hs ↦ by
            rw [hy_eq ⟨hs.1.le, hs.2.le.trans hr.2⟩]; dsimp [y]; abel
        rw [hcongr, riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) hα0
          (hgext_cont.mono (Icc_subset_Icc_right (hr.2.trans (by linarith)))) ⟨hr.1, le_rfl⟩,
          sub_add_cancel, riemannLiouvilleIntegral_one]
        exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          dsimp [gext]; rw [min_eq_left (hτ.2.le.trans hr.2)]
      rw [hlhs_G₂, ← hrhs_G₁, hsemi]
  have hcap_int : IntervalIntegrable (caputoDeriv α a x) volume a T := by
    have hderiv_int : IntervalIntegrable (deriv x) volume a T :=
      hac.intervalIntegrable_deriv_of_finiteDimensional
    have hp : IntervalIntegrable (prabhakarIntegral 1 (1 - α) 0 0 a (deriv x)) volume a T :=
      intervalIntegrable_prabhakarIntegral_of_intervalIntegrable zero_lt_one (by linarith) haT.le
        hderiv_int
    exact hp.congr fun t _ ↦ by rw [caputoDeriv_def, prabhakarIntegral_zero_gamma]
  have hcap_Ioo : ∀ t ∈ Ioo a T, caputoDeriv α a x t = f (x t) := by
    intro t ht
    have hd1 : HasDerivAt (fun r ↦ ∫ τ in a..r, caputoDeriv α a x τ) (caputoDeriv α a x t) t :=
      intervalIntegral.integral_hasDerivAt_right (hcap_int.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le haT.le]; exact Ioo_subset_Icc_self ht)))
        ((hcap_cont.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        ((hcap_cont t (Ioo_subset_Ioc_self ht)).continuousAt (Ioc_mem_nhds ht.1 ht.2))
    have hd2 : HasDerivAt (fun r ↦ ∫ τ in a..r, f (x τ)) (f (x t)) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.intervalIntegrable_of_Icc haT.le).mono_set (uIcc_subset_uIcc_left
          (by rw [uIcc_of_le haT.le]; exact Ioo_subset_Icc_self ht)))
        ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        ((hg_cont t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hev : (fun r ↦ ∫ τ in a..r, caputoDeriv α a x τ) =ᶠ[𝓝 t]
        fun r ↦ ∫ τ in a..r, f (x τ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        hprim r (Ioo_subset_Icc_self hr)]
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have hcap_eq : ∀ t ∈ Ioc a T, caputoDeriv α a x t = f (x t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt_tT
    · have hl : Tendsto (caputoDeriv α a x) (𝓝[Ioo a t] t) (𝓝 (caputoDeriv α a x t)) :=
        (hcap_cont t ⟨ht.1, le_rfl⟩).mono Ioo_subset_Ioc_self
      have hr : Tendsto (fun s ↦ f (x s)) (𝓝[Ioo a t] t) (𝓝 (f (x t))) :=
        (hg_cont t ⟨ht.1.le, le_rfl⟩).mono Ioo_subset_Icc_self
      have hne : (𝓝[Ioo a t] t).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht.1.ne]
        exact ⟨ht.1.le, le_rfl⟩
      exact tendsto_nhds_unique hl (hr.congr'
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hcap_Ioo s hs).symm)))
    · exact hcap_Ioo t ⟨ht.1, hlt_tT⟩
  exact ⟨⟨C_T, hCT_nn, hderiv_pt, hderiv_ae⟩, hrl_norm,
    ⟨hx.init, hx.mapsTo,
      fun t ht hat ↦ (hx.mono (Icc_subset_Icc_right ht.2)).absolutelyContinuousOnInterval
        hα0 hα1 hat hf,
      fun t ht hat ↦ hrl_vec t ⟨hat, ht.2⟩,
      fun t ht hat ↦ hcap_eq t ⟨hat, ht.2⟩⟩⟩

/-- **Volterra-to-Caputo direction on $[a, T]$**: in finite dimension, for $0 < \alpha < 1$,
$a \le T$, and $f$ locally Lipschitz on $\Omega$, every Volterra fractional integral solution on
$[a, T]$ is a Caputo solution on $[a, T]$. -/
theorem IsVolterraCaputoSolutionOn.isCaputoSolutionOn_Icc [FiniteDimensional ℝ E] {α a T : ℝ}
    {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (haT : a ≤ T) (hf : LocallyLipschitzOn Ω f)
    (hx : IsVolterraCaputoSolutionOn α a (Icc a T) Ω f x₀ x) :
    IsCaputoSolutionOn α a (Icc a T) Ω f x₀ x := by
  rcases eq_or_lt_of_le haT with h_eq | hlt
  · exact ⟨hx.init, hx.mapsTo,
      fun t ht hat ↦ by
        have hta : t = a := le_antisymm (ht.2.trans_eq h_eq.symm) hat
        subst hta; exact .refl x _,
      fun t ht hat ↦ False.elim ((hat.trans_le (ht.2.trans_eq h_eq.symm)).false),
      fun t ht hat ↦ False.elim ((hat.trans_le (ht.2.trans_eq h_eq.symm)).false)⟩
  · exact (hx.exists_norm_deriv_le_and_isCaputoSolutionOn_Icc hα0 hα1 hlt hf).2.2

/-- **Singular derivative bound for Volterra solutions on $[a, T]$**: in finite dimension, for
$0 < \alpha < 1$, $a < T$, and locally Lipschitz $f$ on $\Omega$, there exists $C_T \ge 0$ such
that $\|\mathrm{deriv}\,x(t)\| \le C_T (t - a)^{\alpha - 1}$ almost everywhere on $(a, T)$ (and at
every point of $(a, T)$ where $x$ is differentiable). -/
theorem IsVolterraCaputoSolutionOn.norm_deriv_le [FiniteDimensional ℝ E] {α a T : ℝ}
    {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (haT : a < T) (hf : LocallyLipschitzOn Ω f)
    (hx : IsVolterraCaputoSolutionOn α a (Icc a T) Ω f x₀ x) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧
      (∀ t ∈ Ioo a T, DifferentiableAt ℝ x t → ‖deriv x t‖ ≤ C_T * (t - a) ^ (α - 1)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a T), ‖deriv x t‖ ≤ C_T * (t - a) ^ (α - 1)) :=
  (hx.exists_norm_deriv_le_and_isCaputoSolutionOn_Icc hα0 hα1 haT hf).1

/-- **Pointwise Riemann–Liouville norm-integrability of $\mathrm{deriv}\,x$**: in finite dimension,
for $0 < \alpha < 1$, $a < T$, and locally Lipschitz $f$ on $\Omega$, every Volterra solution on
$[a, T]$ satisfies `RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖deriv x s‖) t` at every
$t \in (a, T]$. -/
theorem IsVolterraCaputoSolutionOn.riemannLiouvilleIntegrable_norm_deriv [FiniteDimensional ℝ E]
    {α a T : ℝ} {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (haT : a < T) (hf : LocallyLipschitzOn Ω f)
    (hx : IsVolterraCaputoSolutionOn α a (Icc a T) Ω f x₀ x) {t : ℝ} (ht : t ∈ Ioc a T) :
    RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖deriv x s‖) t :=
  (hx.exists_norm_deriv_le_and_isCaputoSolutionOn_Icc hα0 hα1 haT hf).2.1 t ht

/-- **Interior $C^1$ regularity of Volterra solutions on $(a, T]$**: in finite dimension, for
$0 < \alpha < 1$, $a < T$, and locally Lipschitz $f$ on $\Omega$, every Volterra fractional
integral solution $x$ on $[a, T]$ belongs to $C^1((a, T], E)$ (and in particular to
$C^1((a, T), E)$) and satisfies
$\|\mathrm{derivWithin}\,x\,(a, T]\,t\| \le C_T (t - a)^{\alpha - 1}$ for every $t \in (a, T]$. -/
theorem IsVolterraCaputoSolutionOn.contDiffOn_Ioc_and_norm_deriv_le [FiniteDimensional ℝ E]
    {α a T : ℝ} {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (haT : a < T) (hf : LocallyLipschitzOn Ω f)
    (hx : IsVolterraCaputoSolutionOn α a (Icc a T) Ω f x₀ x) :
    ContDiffOn ℝ 1 x (Ioc a T) ∧
      ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ t ∈ Ioc a T,
        ‖derivWithin x (Ioc a T) t‖ ≤ C_T * (t - a) ^ (α - 1) := by
  obtain ⟨C_T, hCT_nn, hbound⟩ := hx.norm_sub_le_rpow_sub hα0 hα1 haT hf
  let K : Set E := x '' Icc a T
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn hx.continuousOn
  obtain ⟨L, hLip⟩ := (hf.mono (image_subset_iff.mpr hx.mapsTo)).exists_lipschitzOnWith_of_compact
    hK_comp
  let g : ℝ → E := f ∘ x
  have hg_cont : ContinuousOn g (Icc a T) :=
    hLip.continuousOn.comp hx.continuousOn (mapsTo_image x (Icc a T))
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hGα1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  -- Show `ContDiffWithinAt ℝ 1 x (Ioc a T) t₀` for each `t₀ ∈ Ioc a T`
  have hcd : ContDiffOn ℝ 1 x (Ioc a T) := by
    intro t₀ ht₀
    let c : ℝ := (a + t₀) / 2
    have hac_lt : a < c := by dsimp [c]; linarith [ht₀.1]
    have hct₀ : c < t₀ := by dsimp [c]; linarith [ht₀.1]
    have hcT : c < T := hct₀.trans_le ht₀.2
    -- On `[c, T]`, `x` is Lipschitz with constant `C_T * (c - a)^(α - 1)`, so `g` is Lipschitz!
    let K_x : ℝ := C_T * (c - a) ^ (α - 1)
    have hKx_nn : 0 ≤ K_x := mul_nonneg hCT_nn (Real.rpow_nonneg (sub_pos.mpr hac_lt).le _)
    have hx_lip : LipschitzOnWith (Real.toNNReal K_x) x (Icc c T) := by
      refine LipschitzOnWith.of_dist_le' fun t₁ ht₁ t₂ ht₂ ↦ ?_
      rcases le_total t₁ t₂ with h12 | h21
      · rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr h12)]
        rcases eq_or_lt_of_le h12 with rfl | hlt12
        · simp
        · have hb := hbound t₁ t₂ (hac_lt.le.trans ht₁.1) h12 ht₂.2
          have hrp' : (C_T / α) * ((t₂ - a) ^ α - (t₁ - a) ^ α) ≤ K_x * (t₂ - t₁) := by
            have h1 : (t₂ - a) ^ α - (t₁ - a) ^ α =
                α * ∫ s in Ioo (t₁ - a) (t₂ - a), s ^ (α - 1) := by
              rw [← integral_Ioc_eq_integral_Ioo,
                ← intervalIntegral.integral_of_le (sub_le_sub_right h12 a),
                integral_rpow (Or.inl (by linarith)), sub_add_cancel,
                mul_div_cancel₀ _ hα0.ne']
            have h2 : (∫ s in Ioo (t₁ - a) (t₂ - a), s ^ (α - 1)) ≤
                (c - a) ^ (α - 1) * (t₂ - t₁) := by
              have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioo (t₁ - a) (t₂ - a)) := by
                refine ContinuousOn.integrableOn_compact isCompact_Icc ?_ |>.mono_set
                  Ioo_subset_Icc_self
                exact continuousOn_id.rpow_const fun s hs ↦
                  Or.inl ((sub_pos.mpr hac_lt).trans_le ((sub_le_sub_right ht₁.1 a).trans hs.1)).ne'
              have hm := setIntegral_mono_on hint_s (integrableOn_const measure_Ioo_lt_top.ne)
                measurableSet_Ioo fun s hs ↦
                  Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hac_lt)
                    ((sub_le_sub_right ht₁.1 a).trans hs.1.le) (by linarith)
              rwa [setIntegral_const, Real.volume_real_Ioo_of_le (sub_le_sub_right h12 a),
                show (t₂ - a) - (t₁ - a) = t₂ - t₁ by ring, smul_eq_mul, mul_comm] at hm
            rw [h1]
            calc (C_T / α) * (α * ∫ s in Ioo (t₁ - a) (t₂ - a), s ^ (α - 1))
                = C_T * ∫ s in Ioo (t₁ - a) (t₂ - a), s ^ (α - 1) := by
                  field_simp [hα0.ne']
              _ ≤ C_T * ((c - a) ^ (α - 1) * (t₂ - t₁)) := mul_le_mul_of_nonneg_left h2 hCT_nn
              _ = K_x * (t₂ - t₁) := by dsimp [K_x]; ring
          exact hb.trans hrp'
      · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h21)]
        rcases eq_or_lt_of_le h21 with rfl | hlt21
        · simp
        · have hb := hbound t₂ t₁ (hac_lt.le.trans ht₂.1) h21 ht₁.2
          have h1 : (t₁ - a) ^ α - (t₂ - a) ^ α =
              α * ∫ s in Ioo (t₂ - a) (t₁ - a), s ^ (α - 1) := by
            rw [← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le (sub_le_sub_right h21 a),
              integral_rpow (Or.inl (by linarith)), sub_add_cancel,
              mul_div_cancel₀ _ hα0.ne']
          have h2 : (∫ s in Ioo (t₂ - a) (t₁ - a), s ^ (α - 1)) ≤
              (c - a) ^ (α - 1) * (t₁ - t₂) := by
            have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioo (t₂ - a) (t₁ - a)) := by
              refine ContinuousOn.integrableOn_compact isCompact_Icc ?_ |>.mono_set
                Ioo_subset_Icc_self
              exact continuousOn_id.rpow_const fun s hs ↦
                Or.inl ((sub_pos.mpr hac_lt).trans_le ((sub_le_sub_right ht₂.1 a).trans hs.1)).ne'
            have hm := setIntegral_mono_on hint_s (integrableOn_const measure_Ioo_lt_top.ne)
              measurableSet_Ioo fun s hs ↦
                Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hac_lt)
                  ((sub_le_sub_right ht₂.1 a).trans hs.1.le) (by linarith)
            rwa [setIntegral_const, Real.volume_real_Ioo_of_le (sub_le_sub_right h21 a),
              show (t₁ - a) - (t₂ - a) = t₁ - t₂ by ring, smul_eq_mul, mul_comm] at hm
          refine hb.trans ?_
          rw [h1]
          calc (C_T / α) * (α * ∫ s in Ioo (t₂ - a) (t₁ - a), s ^ (α - 1))
              = C_T * ∫ s in Ioo (t₂ - a) (t₁ - a), s ^ (α - 1) := by field_simp [hα0.ne']
            _ ≤ C_T * ((c - a) ^ (α - 1) * (t₁ - t₂)) := mul_le_mul_of_nonneg_left h2 hCT_nn
            _ = K_x * (t₁ - t₂) := by dsimp [K_x]; ring
    have hg_lip : LipschitzOnWith (L * Real.toNNReal K_x) g (Icc c T) :=
      hLip.comp hx_lip fun s hs ↦ mem_image_of_mem x ⟨hac_lt.le.trans hs.1, hs.2⟩
    have hg_ac : AbsolutelyContinuousOnInterval g c T :=
      (by rwa [uIcc_of_le hcT.le] :
        LipschitzOnWith (L * Real.toNNReal K_x) g (uIcc c T)).absolutelyContinuousOnInterval
    let B_g : ℝ := (L * Real.toNNReal K_x : ℝ≥0)
    have hBg_nn : 0 ≤ B_g := (L * Real.toNNReal K_x).2
    have hderiv_g_le : ∀ᵐ s ∂volume.restrict (Ioo c T), ‖deriv g s‖ ≤ B_g := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hg_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hs_mem
      have hsu : s ∈ uIcc c T := by rw [uIcc_of_le hcT.le]; exact Ioo_subset_Icc_self hs_mem
      have hsl_g : Tendsto (fun r ↦ ‖slope g s r‖) (𝓝[>] s) (𝓝 ‖deriv g s‖) :=
        (hasDerivAt_iff_tendsto_slope.mp (hs hsu).hasDerivAt).norm.mono_left
          (nhdsWithin_mono s fun _ h ↦ h.ne')
      refine le_of_tendsto hsl_g ?_
      filter_upwards [Ioo_mem_nhdsGT hs_mem.2] with r hr
      have hpos : 0 < r - s := sub_pos.mpr hr.1
      rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_eq_div,
        div_le_iff₀ hpos]
      have hl := hg_lip.dist_le_mul r ⟨hs_mem.1.le.trans hr.1.le, hr.2.le⟩ s
        (Ioo_subset_Icc_self hs_mem)
      rw [dist_eq_norm, Real.dist_eq, abs_of_pos hpos] at hl
      simpa only [B_g] using hl
    have hderiv_g_int : IntegrableOn (deriv g) (Ioo c T) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hcT.le).mp
        hg_ac.intervalIntegrable_deriv_of_finiteDimensional
    -- Decompose `x t` on `Ioc c T` into `x₀ + tail t + bdry t + head t`
    let tail : ℝ → E := fun t ↦ ∫ s in Ioo a c, ((t - s) ^ (α - 1) / Real.Gamma α) • g s
    let bdry : ℝ → E := fun t ↦ ((t - c) ^ α / Real.Gamma (α + 1)) • g c
    let w : ℝ → E := riemannLiouvilleIntegral α c (deriv g)
    let head : ℝ → E := fun t ↦ ∫ u in c..t, w u
    -- 1) `tail` is `C¹` on `Ioi c` via dominated differentiation
    have htail_cd : ContDiffOn ℝ 1 tail (Ioi c) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      let tail' : ℝ → E := fun t ↦
        ∫ s in Ioo a c, (((α - 1) * (t - s) ^ (α - 2)) / Real.Gamma α) • g s
      have hg_ac_int : IntegrableOn g (Ioo a c) :=
        (hg_cont.mono (Icc_subset_Icc_right hcT.le)).integrableOn_compact isCompact_Icc
          |>.mono_set Ioo_subset_Icc_self
      have htail_deriv : ∀ t ∈ Ioi c, HasDerivAt tail (tail' t) t := by
        intro t ht
        let m : ℝ := (c + t) / 2
        have hcm : c < m := by dsimp [m]; linarith [mem_Ioi.mp ht]
        have hmt : m < t := by dsimp [m]; linarith [mem_Ioi.mp ht]
        let B_k : ℝ := |α - 1| * (m - c) ^ (α - 2) / Real.Gamma α
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi m)
          (F := fun r s ↦ ((r - s) ^ (α - 1) / Real.Gamma α) • g s)
          (F' := fun r s ↦ (((α - 1) * (r - s) ^ (α - 2)) / Real.Gamma α) • g s)
          (bound := fun s ↦ B_k * ‖g s‖)
          (Ioi_mem_nhds hmt)
          (Eventually.of_forall fun r ↦
            ((((measurable_const.sub measurable_id).pow_const _).div_const
              _).aestronglyMeasurable.smul hg_ac_int.1))
          (by
            have hdom : IntegrableOn (fun s ↦ ((t - c) ^ (α - 1) / Real.Gamma α) * ‖g s‖)
                (Ioo a c) := hg_ac_int.norm.const_mul _
            refine hdom.mono' ((((measurable_const.sub measurable_id).pow_const _).div_const
              _).aestronglyMeasurable.smul hg_ac_int.1) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have htc : 0 < t - c := sub_pos.mpr ht
            have hts : t - c ≤ t - s := by linarith [hs.2]
            rw [norm_smul, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos (htc.trans_le hts) _), abs_of_pos hGα]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos htc hts (by linarith)) hGα.le)
              (norm_nonneg _))
          ((((measurable_const.sub measurable_id).pow_const _).const_mul _ |>.div_const
            _).aestronglyMeasurable.smul hg_ac_int.1)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs r hr
            have hmc : 0 < m - c := sub_pos.mpr hcm
            have hrs : m - c ≤ r - s := by linarith [hs.2, mem_Ioi.mp hr]
            have hrp : (r - s) ^ (α - 2) ≤ (m - c) ^ (α - 2) :=
              Real.rpow_le_rpow_of_nonpos hmc hrs (by linarith)
            rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos (hmc.trans_le hrs) _), abs_of_pos hGα]
            calc |α - 1| * (r - s) ^ (α - 2) / Real.Gamma α * ‖g s‖
                ≤ |α - 1| * (m - c) ^ (α - 2) / Real.Gamma α * ‖g s‖ :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hrp (abs_nonneg _)) hGα.le)
                    (norm_nonneg _)
              _ = B_k * ‖g s‖ := rfl)
          (hg_ac_int.norm.const_mul B_k)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs r hr
            have hrs : 0 < r - s := by linarith [hs.2, hcm, mem_Ioi.mp hr]
            have hd := ((((hasDerivAt_id' r).sub_const s).rpow_const
              (p := α - 1) (Or.inl hrs.ne')).div_const (Real.Gamma α)).smul_const (g s)
            refine hd.congr_deriv ?_
            congr 1; simp only [one_mul]; congr 2; ring_nf)).2
      have htail'_cont : ContinuousOn tail' (Ioi c) := by
        intro t ht
        refine ContinuousAt.continuousWithinAt ?_
        let m : ℝ := (c + t) / 2
        have hcm : c < m := by dsimp [m]; linarith [mem_Ioi.mp ht]
        have hmt : m < t := by dsimp [m]; linarith [mem_Ioi.mp ht]
        let B_k : ℝ := |α - 1| * (m - c) ^ (α - 2) / Real.Gamma α
        refine continuousAt_of_dominated (bound := fun s ↦ B_k * ‖g s‖)
          (Eventually.of_forall fun r ↦
            ((((measurable_const.sub measurable_id).pow_const _).const_mul _ |>.div_const
              _).aestronglyMeasurable.smul hg_ac_int.1))
          (by
            filter_upwards [Ioi_mem_nhds hmt] with r hr
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hmc : 0 < m - c := sub_pos.mpr hcm
            have hrs : m - c ≤ r - s := by linarith [hs.2, mem_Ioi.mp hr]
            have hrp : (r - s) ^ (α - 2) ≤ (m - c) ^ (α - 2) :=
              Real.rpow_le_rpow_of_nonpos hmc hrs (by linarith)
            rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos (hmc.trans_le hrs) _), abs_of_pos hGα]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrp (abs_nonneg _)) hGα.le) (norm_nonneg _))
          (hg_ac_int.norm.const_mul B_k)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hts : 0 < t - s := by linarith [hs.2, mem_Ioi.mp ht]
            exact (((((continuousAt_id.sub continuousAt_const).rpow_const
              (Or.inl hts.ne')).const_mul _).div_const _).smul continuousAt_const))
      refine ⟨fun t ht ↦ (htail_deriv t ht).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      rw [contDiffOn_zero]
      exact htail'_cont.congr fun t ht ↦ (htail_deriv t ht).deriv
    -- 2) `bdry` is `C¹` on `Ioi c`
    have hbdry_cd : ContDiffOn ℝ 1 bdry (Ioi c) :=
      (((contDiffOn_id.sub contDiffOn_const).rpow_const_of_ne
        fun t ht ↦ (sub_pos.mpr ht).ne').div_const _).smul contDiffOn_const
    -- 3) `head` has `ContDiffOn ℝ 1 head (Icc c T)` via `contDiffOn_one_iff_derivWithin`!
    have hw_cont : ContinuousOn w (Icc c T) :=
      continuousOn_riemannLiouvilleIntegral_of_ae_norm_le hα0 hα1 hcT.le
        hderiv_g_int.1 hBg_nn hderiv_g_le
    have hhead_cd : ContDiffOn ℝ 1 head (Icc c T) := by
      rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hcT)]
      have hhas : ∀ t ∈ Icc c T, HasDerivWithinAt head (w t) (Icc c T) t := by
        intro t ht
        have : Fact (t ∈ Icc c T) := ⟨ht⟩
        exact intervalIntegral.integral_hasDerivWithinAt_right
          ((hw_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
          (hw_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
          (hw_cont t ht)
      refine ⟨fun t ht ↦ (hhas t ht).differentiableWithinAt, ?_⟩
      exact hw_cont.congr fun t ht ↦ (hhas t ht).derivWithin (uniqueDiffOn_Icc hcT t ht)
    -- 4) Identify `x t = x₀ + tail t + bdry t + head t` on `Ioc c T`!
    have hx_decomp : EqOn x (fun t ↦ x₀ + tail t + bdry t + head t) (Ioc c T) := by
      intro t ht
      have ht_mem : t ∈ Icc a T := ⟨(hac_lt.trans ht.1).le, ht.2⟩
      rw [hx.volterra_eq t ht_mem ht_mem.1]
      have hfull := (hg_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
      have hsplit : riemannLiouvilleIntegral α a g t =
          tail t + riemannLiouvilleIntegral α c g t := by
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
          setIntegral_congr_set (ae_eq_Ioo_split hac_lt ht.1),
          setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (h₁.2.trans h₂.1).false)
            measurableSet_Ioo (hfull.mono_set (Ioo_subset_Ioo_right ht.1.le))
            (hfull.mono_set (Ioo_subset_Ioo_left hac_lt.le))]
      -- Evaluate `riemannLiouvilleIntegral α c g t = bdry t + head t` via Fubini
      have hhead_eq : riemannLiouvilleIntegral α c g t = bdry t + head t := by
        -- First write `g u = g c + ∫ r in Ioo c u, deriv g r` for `u ∈ Ioo c t`
        have hg_ftc : ∀ u ∈ Ioo c t, g u = g c + ∫ r in Ioo c u, deriv g r := fun u hu ↦ by
          have hg_u : AbsolutelyContinuousOnInterval g c u := hg_ac.mono (by
            rw [uIcc_of_le hu.1.le, uIcc_of_le hcT.le]
            exact Icc_subset_Icc_right (hu.2.le.trans ht.2))
          have hsub := hg_u.integral_deriv_eq_sub_of_finiteDimensional
          rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo] at hsub
          exact eq_add_of_sub_eq' hsub.symm
        have hconst_part : (∫ u in Ioo c t, ((t - u) ^ (α - 1) / Real.Gamma α) • g c) =
            bdry t := by
          rw [integral_smul_const, integral_div, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le ht.1.le,
            intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ (α - 1)) t, sub_self,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα0.ne',
            sub_zero]
          dsimp only [bdry]; congr 1
          rw [Real.Gamma_add_one hα0.ne']; field_simp [hα0.ne', hGα.ne']
        have hint_c : IntegrableOn (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) • g c) (Ioo c t) :=
          (continuousOn_const (c := g c)).riemannLiouvilleIntegrable hα0
        have hint_g_ct : IntegrableOn (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) • g u)
            (Ioo c t) := hfull.mono_set (Ioo_subset_Ioo_left hac_lt.le)
        -- By Fubini on `Ioo c t ×ˢ Ioo c t`, both terms equal `I^{α+1}_{c+}(deriv g)(t)`
        have hdg_t : IntegrableOn (deriv g) (Ioo c t) :=
          hderiv_g_int.mono_set (Ioo_subset_Ioo_right ht.2)
        have hlhs_H₁ : (∫ u in Ioo c t,
            ((t - u) ^ (α - 1) / Real.Gamma α) • (g u - g c)) =
            ∫ r in Ioo c t, ((t - r) ^ α / Real.Gamma (α + 1)) • deriv g r := by
          have hcongr : (∫ u in Ioo c t, ((t - u) ^ (α - 1) / Real.Gamma α) • (g u - g c)) =
              riemannLiouvilleIntegral α c (fun u ↦ ∫ r in Ioo c u, deriv g r) t := by
            rw [riemannLiouvilleIntegral_def]
            refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
            rw [hg_ftc u hu, add_sub_cancel_left]
          rw [hcongr]
          exact riemannLiouvilleIntegral_integral_Ioo hα0 hdg_t
        have hrhs_H₂ : head t =
            ∫ r in Ioo c t, ((t - r) ^ α / Real.Gamma (α + 1)) • deriv g r := by
          dsimp only [head, w]
          rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
          exact integral_riemannLiouvilleIntegral_Ioo hα0 hdg_t
        have hsub_int : IntegrableOn
            (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) • (g u - g c)) (Ioo c t) :=
          (hint_g_ct.sub hint_c).congr_fun (fun u _ ↦ (smul_sub _ _ _).symm) measurableSet_Ioo
        calc riemannLiouvilleIntegral α c g t
            = ∫ u in Ioo c t, (((t - u) ^ (α - 1) / Real.Gamma α) • g c +
                ((t - u) ^ (α - 1) / Real.Gamma α) • (g u - g c)) := by
              rw [riemannLiouvilleIntegral_def]
              exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
                rw [← smul_add, add_sub_cancel]
          _ = (∫ u in Ioo c t, ((t - u) ^ (α - 1) / Real.Gamma α) • g c) +
                ∫ u in Ioo c t, ((t - u) ^ (α - 1) / Real.Gamma α) • (g u - g c) :=
              integral_add hint_c hsub_int
          _ = bdry t + head t := by rw [hconst_part, hlhs_H₁, hrhs_H₂]
      rw [hsplit, hhead_eq]
      abel_nf
    have hsum_cd : ContDiffWithinAt ℝ 1 (fun t ↦ x₀ + tail t + bdry t + head t) (Ioc c T) t₀ := by
      have h1 : ContDiffWithinAt ℝ 1 (fun _ : ℝ ↦ x₀) (Ioc c T) t₀ := contDiffWithinAt_const
      have h2 : ContDiffWithinAt ℝ 1 tail (Ioc c T) t₀ :=
        (htail_cd t₀ hct₀).mono Ioc_subset_Ioi_self
      have h3 : ContDiffWithinAt ℝ 1 bdry (Ioc c T) t₀ :=
        (hbdry_cd t₀ hct₀).mono Ioc_subset_Ioi_self
      have h4 : ContDiffWithinAt ℝ 1 head (Ioc c T) t₀ :=
        (hhead_cd t₀ ⟨hct₀.le, ht₀.2⟩).mono Ioc_subset_Icc_self
      exact ((h1.add h2).add h3).add h4
    have hloc := hsum_cd.congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ hx_decomp ht))
      (hx_decomp ⟨hct₀, ht₀.2⟩)
    exact hloc.mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin (Ioc a T) (Ioi_mem_nhds hct₀))
        fun s hs ↦ ⟨hs.2, hs.1.2⟩)
  -- Deduce `‖derivWithin x (Ioc a T) t‖ ≤ C_T * (t - a)^(α - 1)` for EVERY `t ∈ Ioc a T`
  have huniq : UniqueDiffOn ℝ (Ioc a T) := uniqueDiffOn_Ioc a T
  have hdw_cont : ContinuousOn (derivWithin x (Ioc a T)) (Ioc a T) :=
    hcd.continuousOn_derivWithin huniq le_rfl
  refine ⟨hcd, C_T, hCT_nn, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt_tT
  · -- At `t = T`, pass to the left limit from `Ioo a t` using `hdw_cont`!
    have hl : Tendsto (fun s ↦ ‖derivWithin x (Ioc a t) s‖) (𝓝[Ioo a t] t)
        (𝓝 ‖derivWithin x (Ioc a t) t‖) :=
      ((hdw_cont t ⟨ht.1, le_rfl⟩).mono Ioo_subset_Ioc_self).norm
    have hr : Tendsto (fun s ↦ C_T * (s - a) ^ (α - 1)) (𝓝[Ioo a t] t)
        (𝓝 (C_T * (t - a) ^ (α - 1))) :=
      (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).rpow_const
        (Or.inl (sub_pos.mpr ht.1).ne'))).continuousWithinAt
    have hne : (𝓝[Ioo a t] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht.1.ne]; exact ⟨ht.1.le, le_rfl⟩
    refine le_of_tendsto_of_tendsto hl hr
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s (hs : s ∈ Ioo a t) ↦ ?_))
    have hdiff_s : DifferentiableAt ℝ x s :=
      ((hcd s (Ioo_subset_Ioc_self hs)).differentiableWithinAt one_ne_zero).differentiableAt
        (Ioc_mem_nhds hs.1 hs.2)
    dsimp only
    rw [derivWithin_of_mem_nhds (Ioc_mem_nhds hs.1 hs.2)]
    -- Use `hbound` directly at `s ∈ Ioo a t` so `C_T` is the exact same `C_T`!
    let φ : ℝ → ℝ := fun u ↦ (C_T / α) * (u - a) ^ α
    have hφ_d : HasDerivAt φ (C_T * (s - a) ^ (α - 1)) s := by
      refine ((((hasDerivAt_id' s).sub_const a).rpow_const
        (p := α) (Or.inl (sub_pos.mpr hs.1).ne')).const_mul (C_T / α)).congr_deriv ?_
      field_simp [hα0.ne']
    exact le_of_tendsto_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.mp hdiff_s.hasDerivAt).norm.mono_left
        (nhdsWithin_mono s (s := Ioi s) fun _ h ↦ h.ne'))
      ((hasDerivAt_iff_tendsto_slope.mp hφ_d).mono_left
        (nhdsWithin_mono s (s := Ioi s) fun _ h ↦ h.ne'))
      (by filter_upwards [Ioo_mem_nhdsGT hs.2] with u hu
          have hp : 0 < u - s := sub_pos.mpr hu.1
          rw [slope_def_module, slope_def_field, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hp, inv_mul_eq_div]
          refine div_le_div_of_nonneg_right ?_ hp.le
          dsimp only [φ]; rw [← mul_sub]; exact hbound s u hs.1.le hu.1.le hu.2.le)
  · have hdiff_t : DifferentiableAt ℝ x t :=
      ((hcd t ht).differentiableWithinAt one_ne_zero).differentiableAt
        (Ioc_mem_nhds ht.1 hlt_tT)
    rw [derivWithin_of_mem_nhds (Ioc_mem_nhds ht.1 hlt_tT)]
    let φ : ℝ → ℝ := fun u ↦ (C_T / α) * (u - a) ^ α
    have hφ_d : HasDerivAt φ (C_T * (t - a) ^ (α - 1)) t := by
      refine ((((hasDerivAt_id' t).sub_const a).rpow_const
        (p := α) (Or.inl (sub_pos.mpr ht.1).ne')).const_mul (C_T / α)).congr_deriv ?_
      field_simp [hα0.ne']
    exact le_of_tendsto_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.mp hdiff_t.hasDerivAt).norm.mono_left
        (nhdsWithin_mono t (s := Ioi t) fun _ h ↦ h.ne'))
      ((hasDerivAt_iff_tendsto_slope.mp hφ_d).mono_left
        (nhdsWithin_mono t (s := Ioi t) fun _ h ↦ h.ne'))
      (by filter_upwards [Ioo_mem_nhdsGT hlt_tT] with u hu
          have hp : 0 < u - t := sub_pos.mpr hu.1
          rw [slope_def_module, slope_def_field, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hp, inv_mul_eq_div]
          refine div_le_div_of_nonneg_right ?_ hp.le
          dsimp only [φ]; rw [← mul_sub]; exact hbound t u ht.1.le hu.1.le hu.2.le)

/-- **Interior $C^1$ regularity on $(a, T)$**: every Volterra fractional integral solution on
$[a, T]$ ($a < T$, $0 < \alpha < 1$, $f$ locally Lipschitz on $\Omega$ in finite dimension) is
continuously differentiable on $(a, T)$. -/
theorem IsVolterraCaputoSolutionOn.contDiffOn_Ioo [FiniteDimensional ℝ E] {α a T : ℝ}
    {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (haT : a < T) (hf : LocallyLipschitzOn Ω f)
    (hx : IsVolterraCaputoSolutionOn α a (Icc a T) Ω f x₀ x) :
    ContDiffOn ℝ 1 x (Ioo a T) :=
  (hx.contDiffOn_Ioc_and_norm_deriv_le hα0 hα1 haT hf).1.mono Ioo_subset_Ioc_self

/-- **Interior $C^1$ regularity on $I \setminus \{a\}$** for any Volterra fractional integral
solution on an order-connected interval $I$ ($a \in I \subseteq [a, \infty)$) in finite dimension:
$x \in C^1(I \setminus \{a\}, E)$. -/
theorem IsVolterraCaputoSolutionOn.contDiffOn_sdiff_singleton [FiniteDimensional ℝ E] {α a : ℝ}
    {I : Set ℝ} {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : LocallyLipschitzOn Ω f)
    (hx : IsVolterraCaputoSolutionOn α a I Ω f x₀ x)
    (haI : a ∈ I) [hord : OrdConnected I] (hI : I ⊆ Ici a) :
    ContDiffOn ℝ 1 x (I \ {a}) := by
  intro t ht
  have hat : a < t := lt_of_le_of_ne (hI ht.1) (Ne.symm ht.2)
  by_cases hmax : ∀ s ∈ I, s ≤ t
  · have hsub : I \ {a} ⊆ Ioc a t := fun s hs ↦
      ⟨lt_of_le_of_ne (hI hs.1) (Ne.symm hs.2), hmax s hs.1⟩
    have hx_sub := hx.mono (hord.out haI ht.1)
    exact ((hx_sub.contDiffOn_Ioc_and_norm_deriv_le hα0 hα1 hat hf).1 t ⟨hat, le_rfl⟩).mono hsub
  · push Not at hmax
    obtain ⟨T, hTI, htT⟩ := hmax
    have haT : a < T := hat.trans htT
    have hx_sub := hx.mono (hord.out haI hTI)
    have hcd_Ioo := hx_sub.contDiffOn_Ioo hα0 hα1 haT hf
    have hnhds : Ioo a T ∈ 𝓝[I \ {a}] t :=
      mem_of_superset (inter_mem_nhdsWithin (I \ {a}) (Ioo_mem_nhds hat htT)) fun s hs ↦ hs.2
    exact (hcd_Ioo t ⟨hat, htT⟩).mono_of_mem_nhdsWithin hnhds

/-- **Exact equivalence between Caputo and Volterra solutions on $[a, T]$** ($a \le T$, $0 < \alpha
< 1$, locally Lipschitz $f$ on $\Omega$ in finite dimension). -/
theorem isCaputoSolutionOn_Icc_iff_isVolterraCaputoSolutionOn [FiniteDimensional ℝ E]
    {α a T : ℝ} {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (haT : a ≤ T) (hf : LocallyLipschitzOn Ω f) :
    IsCaputoSolutionOn α a (Icc a T) Ω f x₀ x ↔
      IsVolterraCaputoSolutionOn α a (Icc a T) Ω f x₀ x :=
  ⟨fun hx ↦ hx.isVolterraCaputoSolutionOn hα0 hα1 ⟨le_rfl, haT⟩ (fun _ hs ↦ hs.1),
   fun hx ↦ hx.isCaputoSolutionOn_Icc hα0 hα1 haT hf⟩

/-- **Exact equivalence between Caputo and Volterra solutions on $[a, T)$** ($a < T$, $0 < \alpha
< 1$, locally Lipschitz $f$ on $\Omega$ in finite dimension). -/
theorem isCaputoSolutionOn_Ico_iff_isVolterraCaputoSolutionOn [FiniteDimensional ℝ E]
    {α a T : ℝ} {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (haT : a < T) (hf : LocallyLipschitzOn Ω f) :
    IsCaputoSolutionOn α a (Ico a T) Ω f x₀ x ↔
      IsVolterraCaputoSolutionOn α a (Ico a T) Ω f x₀ x := by
  refine ⟨fun hx ↦ hx.isVolterraCaputoSolutionOn hα0 hα1 ⟨le_rfl, haT⟩ (fun _ hs ↦ hs.1),
    fun hx ↦ ⟨hx.init, hx.mapsTo, fun t ht hat ↦ ?_, fun t ht hat ↦ ?_, fun t ht hat ↦ ?_⟩⟩
  · exact ((hx.mono (Icc_subset_Ico_right ht.2)).isCaputoSolutionOn_Icc
      hα0 hα1 hat hf).ac_on t ⟨hat, le_rfl⟩ hat
  · exact ((hx.mono (Icc_subset_Ico_right ht.2)).isCaputoSolutionOn_Icc
      hα0 hα1 (le_of_lt hat) hf).rlIntegrable_deriv t ⟨le_of_lt hat, le_rfl⟩ hat
  · exact ((hx.mono (Icc_subset_Ico_right ht.2)).isCaputoSolutionOn_Icc
      hα0 hα1 (le_of_lt hat) hf).caputoDeriv_eq t ⟨le_of_lt hat, le_rfl⟩ hat

/-- **Exact equivalence between Caputo and Volterra solutions on $[a, \infty)$** ($0 < \alpha < 1$,
locally Lipschitz $f$ on $\Omega$ in finite dimension). -/
theorem isCaputoSolutionOn_Ici_iff_isVolterraCaputoSolutionOn [FiniteDimensional ℝ E]
    {α a : ℝ} {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : LocallyLipschitzOn Ω f) :
    IsCaputoSolutionOn α a (Ici a) Ω f x₀ x ↔
      IsVolterraCaputoSolutionOn α a (Ici a) Ω f x₀ x := by
  refine ⟨fun hx ↦ hx.isVolterraCaputoSolutionOn hα0 hα1 le_rfl Subset.rfl,
    fun hx ↦ ⟨hx.init, hx.mapsTo, fun t ht hat ↦ ?_, fun t ht hat ↦ ?_, fun t ht hat ↦ ?_⟩⟩
  · exact ((hx.mono (Icc_subset_Ici_self : Icc a t ⊆ Ici a)).isCaputoSolutionOn_Icc
      hα0 hα1 hat hf).ac_on t ⟨hat, le_rfl⟩ hat
  · exact ((hx.mono (Icc_subset_Ici_self : Icc a t ⊆ Ici a)).isCaputoSolutionOn_Icc
      hα0 hα1 (le_of_lt hat) hf).rlIntegrable_deriv t ⟨le_of_lt hat, le_rfl⟩ hat
  · exact ((hx.mono (Icc_subset_Ici_self : Icc a t ⊆ Ici a)).isCaputoSolutionOn_Icc
      hα0 hα1 (le_of_lt hat) hf).caputoDeriv_eq t ⟨le_of_lt hat, le_rfl⟩ hat

end VolterraRegularity

end ODE
