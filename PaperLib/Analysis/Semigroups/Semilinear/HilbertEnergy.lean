module

public import PaperLib.Analysis.Semigroups.Semilinear.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import PaperLib.Analysis.Semigroups.Approximation
import PaperLib.Analysis.Semigroups.Semilinear.MildWellPosedness
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Dissipative Hilbert Energy Estimates, Shifted Decay, and Uniform Approximation

This file establishes Yosida-regularized quadratic energy estimates, shifted exponential decay
bounds, dissipative stability and uniqueness, and dissipative uniform-approximation well-posedness
for semilinear evolution equations driven by a contraction semigroup `S : ContractionSemigroup H`
on a real Hilbert space `H`:

1. **Yosida energy inequality** (`SemilinearEvolution.norm_duhamel_sq_le`,
   `SemilinearEvolution.norm_duhamel_sub_sq_le`,
   `SemilinearEvolution.norm_sub_sq_le_of_isSemilinearMildSolution`):
   `‖u(t) - v(t)‖² ≤ ‖x - y‖² + 2 ∫₀ᵗ ⟪f(s) - g(s), u(s) - v(s)⟫ ds`.
2. **Shifted Hilbert dissipativity decay** (`SemilinearEvolution.norm_duhamel_le_exp_neg`,
   `SemilinearEvolution.IsSemilinearMildSolution.norm_le_exp_neg`): if the generator satisfies
   `⟪A z, z⟫ ≤ -lam ‖z‖²` (`lam ≥ 0`) and `⟪f(s), u(s)⟫ ≤ 0`, then `‖u(t)‖ ≤ exp(-lam t) ‖x‖`.
3. **Dissipative stability and uniqueness**
   (`SemilinearEvolution.norm_sub_le_of_dissipative_isSemilinearMildSolution`,
   `SemilinearEvolution.eqOn_of_dissipative_isSemilinearMildSolution`,
   `SemilinearEvolution.eqOn_of_continuous_dissipative_isSemilinearMildSolution`): if
   `⟪f(s, z₁) - f(s, z₂), z₁ - z₂⟫ ≤ 0`, then mild solutions are nonexpansive in initial data and
   unique on `[0, T]`.
4. **Dissipative uniform-approximation mild well-posedness**
   (`SemilinearEvolution.existsUnique_semilinearMildSolution_of_dissipative_approx`): if a jointly
   continuous forcing `f` is uniformly approximated on `[0, T] × H` by continuous, Lipschitz,
   dissipative nonlinearities `fn`, then `u'(t) = A u(t) + f(t, u(t))` admits a unique mild solution
   on `[0, T]`, obtained by applying Grönwall's inequality to the Yosida energy difference bound and
   passing to the uniform limit via compactness of `{uₙ(s)} ∪ {u(s)}`.
5. **Sharpness examples**
   (`SemilinearEvolution.dissipative_mildSolution_witness_neg_sqrt`,
   `SemilinearEvolution.shifted_decay_sharpness_witness`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.Semigroups
open scoped InnerProductSpace NNReal Topology

namespace SemilinearEvolution

section HilbertEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma yosida_duhamel_energy_le (S : ContractionSemigroup H) {T : ℝ}
    {h : ℝ → H} (hh : Continuous h) (z : H) {μ : ℝ} (hμ : 0 < μ) :
    let A := S.toStronglyContinuousSemigroup.generator
    let Sμ := yosidaSemigroup A μ (S.isMDissipative_generator.mul_norm_resolvent_le_one hμ) hμ
    let uμ : ℝ → H := Sμ.toStronglyContinuousSemigroup.duhamelFlow h z
    ∀ t ∈ Set.Icc 0 T,
      ‖uμ t‖ ^ 2 ≤ ‖z‖ ^ 2 + 2 * ∫ s in Set.Ioc 0 t, ⟪h s, uμ s⟫_ℝ := by
  intro A Sμ uμ t ht
  have hgen : Sμ.toStronglyContinuousSemigroup.generator =
      (LinearPMap.yosidaApproximation A μ : H →ₗ[ℝ] H).toPMap ⊤ :=
    yosidaSemigroup_generator A μ _ hμ
  have hdom_top : Sμ.toStronglyContinuousSemigroup.domain = ⊤ := by
    rw [← Sμ.toStronglyContinuousSemigroup.generator_domain, hgen, LinearMap.toPMap_domain]
  have hz_dom : z ∈ Sμ.toStronglyContinuousSemigroup.domain := by rw [hdom_top]; trivial
  have hAf : ∃ g : ℝ → H, ContinuousOn g (Set.Ici 0) ∧
      ∀ s : ℝ, 0 ≤ s → ∃ hs : h s ∈ Sμ.toStronglyContinuousSemigroup.domain,
        Sμ.toStronglyContinuousSemigroup.generator
          ⟨h s, by rw [Sμ.toStronglyContinuousSemigroup.generator_domain]; exact hs⟩ = g s := by
    refine ⟨fun s ↦ LinearPMap.yosidaApproximation A μ (h s),
      ((LinearPMap.yosidaApproximation A μ).continuous.comp hh).continuousOn, fun s _ ↦ ?_⟩
    have hs_dom : h s ∈ Sμ.toStronglyContinuousSemigroup.domain := by rw [hdom_top]; trivial
    refine ⟨hs_dom, ?_⟩
    have h1 := LinearPMap.congr_fun hgen
      (by rw [Sμ.toStronglyContinuousSemigroup.generator_domain]; exact hs_dom) trivial
    simpa using h1
  have hu_class : IsInhomogeneousClassicalSolution
      Sμ.toStronglyContinuousSemigroup.generator h z uμ :=
    Sμ.toStronglyContinuousSemigroup.isInhomogeneousClassicalSolution_duhamel hz_dom
      hh.continuousOn hAf
  rw [isInhomogeneousClassicalSolution_iff] at hu_class
  obtain ⟨hu0, u', hu'_cont, hderiv⟩ := hu_class
  have hu_cont : ContinuousOn uμ (Set.Ici 0) :=
    Sμ.toStronglyContinuousSemigroup.continuousOn_duhamel hh.continuousOn z
  have hderiv_cont : ContinuousOn (fun r ↦ 2 * ⟪uμ r, u' r⟫_ℝ) (Set.Ici 0) :=
    (hu_cont.inner hu'_cont).const_mul 2
  have hftc : (∫ s in (0 : ℝ)..t, 2 * ⟪uμ s, u' s⟫_ℝ) = ‖uμ t‖ ^ 2 - ‖z‖ ^ 2 := by
    have hres := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      ((hu_cont.mono Icc_subset_Ici_self).norm.pow 2)
      (fun r hr ↦ by
        obtain ⟨_, hdr, _⟩ := hderiv r hr.1.le
        exact (hdr.mono (Ioi_subset_Ici_iff.mpr hr.1.le)).norm_sq)
      (hderiv_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Ici_self)).intervalIntegrable
    simpa [hu0] using hres
  have hrhs_cont : ContinuousOn (fun r ↦ 2 * ⟪h r, uμ r⟫_ℝ) (Set.Icc 0 t) :=
    (hh.continuousOn.inner (hu_cont.mono Icc_subset_Ici_self)).const_mul 2
  have hmono : (∫ s in (0 : ℝ)..t, 2 * ⟪uμ s, u' s⟫_ℝ) ≤
      ∫ s in (0 : ℝ)..t, 2 * ⟪h s, uμ s⟫_ℝ := by
    refine intervalIntegral.integral_mono_on ht.1
      (hderiv_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Ici_self)).intervalIntegrable
      (hrhs_cont.intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
    obtain ⟨hs_dom, _, heq⟩ := hderiv s hs.1
    rw [heq, inner_add_right]
    have hdiss : ⟪Sμ.toStronglyContinuousSemigroup.generator ⟨uμ s, hs_dom⟩, uμ s⟫_ℝ ≤ 0 :=
      Sμ.real_inner_generator_nonpos ⟨uμ s, hs_dom⟩
    have h1 : ⟪uμ s, Sμ.toStronglyContinuousSemigroup.generator ⟨uμ s, hs_dom⟩⟫_ℝ ≤ 0 := by
      rw [real_inner_comm]
      exact hdiss
    have h2 : ⟪uμ s, h s⟫_ℝ = ⟪h s, uμ s⟫_ℝ := real_inner_comm _ _
    linarith
  rw [hftc, intervalIntegral.integral_of_le ht.1, integral_const_mul] at hmono
  linarith

private lemma norm_duhamel_sq_le_of_continuous (S : ContractionSemigroup H) {T : ℝ}
    {h : ℝ → H} (hh : Continuous h) (z : H) :
    ∀ t ∈ Set.Icc 0 T,
      ‖S.toStronglyContinuousSemigroup.duhamelFlow h z t‖ ^ 2 ≤
        ‖z‖ ^ 2 +
          2 * ∫ s in Set.Ioc 0 t, ⟪h s, S.toStronglyContinuousSemigroup.duhamelFlow h z s⟫_ℝ := by
  intro t ht
  let A := S.toStronglyContinuousSemigroup.generator
  let w : ℝ → ℝ → H := fun μ s ↦
    NormedSpace.exp (s • LinearPMap.yosidaApproximation A μ) z +
      ∫ r in Set.Ioc 0 s, NormedSpace.exp ((s - r) • LinearPMap.yosidaApproximation A μ) (h r)
  have hw_eq : ∀ (μ : ℝ) (hμ : 0 < μ) (s : ℝ), 0 ≤ s →
      w μ s = (yosidaSemigroup A μ (S.isMDissipative_generator.mul_norm_resolvent_le_one hμ)
        hμ).toStronglyContinuousSemigroup.duhamelFlow h z s := by
    intro μ hμ s hs
    let Sμ := yosidaSemigroup A μ (S.isMDissipative_generator.mul_norm_resolvent_le_one hμ) hμ
    have hSμ_op : ∀ {q : ℝ} (hq : 0 ≤ q) (y : H),
        Sμ.toStronglyContinuousSemigroup.realOperator q y =
          NormedSpace.exp (q • LinearPMap.yosidaApproximation A μ) y := fun {q} hq y ↦ by
      rw [StronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply,
        yosidaSemigroup_apply, Real.coe_toNNReal q hq]
    dsimp only [w]
    rw [Sμ.toStronglyContinuousSemigroup.duhamel_apply, hSμ_op hs z]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    exact (hSμ_op (sub_nonneg.mpr hr.2) (h r)).symm
  have hw_norm_bound : ∀ (μ : ℝ), 0 < μ → ∀ s ∈ Set.Icc 0 T,
      ‖w μ s‖ ≤ ‖z‖ + ∫ r in Set.Ioc 0 T, ‖h r‖ := by
    intro μ hμ s hs
    have hres_le : μ * ‖LinearPMap.resolvent A μ‖ ≤ 1 :=
      S.isMDissipative_generator.mul_norm_resolvent_le_one hμ
    have hexp_le : ∀ q : ℝ, 0 ≤ q →
        ‖NormedSpace.exp (q • LinearPMap.yosidaApproximation A μ)‖ ≤ 1 :=
      fun _ hq ↦ norm_exp_smul_yosidaApproximation_le_one hres_le hμ hq
    have h1 : ‖NormedSpace.exp (s • LinearPMap.yosidaApproximation A μ) z‖ ≤ ‖z‖ :=
      (ContinuousLinearMap.le_opNorm
        (NormedSpace.exp (s • LinearPMap.yosidaApproximation A μ)) z).trans
        (mul_le_of_le_one_left (norm_nonneg z) (hexp_le s hs.1))
    have hhint_s : IntegrableOn (fun r ↦ ‖h r‖) (Set.Ioc 0 s) volume :=
      (hh.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hhint_T : IntegrableOn (fun r ↦ ‖h r‖) (Set.Ioc 0 T) volume :=
      (hh.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have h2 : ‖∫ r in Set.Ioc 0 s,
          NormedSpace.exp ((s - r) • LinearPMap.yosidaApproximation A μ) (h r)‖ ≤
        ∫ r in Set.Ioc 0 T, ‖h r‖ := by
      have hmeas : AEStronglyMeasurable
          (fun r ↦ NormedSpace.exp ((s - r) • LinearPMap.yosidaApproximation A μ) (h r))
          (volume.restrict (Set.Ioc 0 s)) := by
        have hc : Continuous
            (fun r ↦ NormedSpace.exp ((s - r) • LinearPMap.yosidaApproximation A μ) (h r)) :=
          ((differentiable_exp_smul_const (𝕂 := ℝ) _).continuous.comp
            (continuous_const.sub continuous_id)).clm_apply hh
        exact hc.aestronglyMeasurable
      calc ‖∫ r in Set.Ioc 0 s,
              NormedSpace.exp ((s - r) • LinearPMap.yosidaApproximation A μ) (h r)‖
          ≤ ∫ r in Set.Ioc 0 s,
              ‖NormedSpace.exp ((s - r) • LinearPMap.yosidaApproximation A μ) (h r)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ r in Set.Ioc 0 s, ‖h r‖ := by
            refine setIntegral_mono_on ?_ hhint_s measurableSet_Ioc fun r hr ↦ ?_
            · refine hhint_s.mono' hmeas.norm ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              rw [norm_norm]
              exact (ContinuousLinearMap.le_opNorm
                (NormedSpace.exp ((s - r) • LinearPMap.yosidaApproximation A μ)) (h r)).trans
                (mul_le_of_le_one_left (norm_nonneg (h r))
                  (hexp_le (s - r) (sub_nonneg.mpr hr.2)))
            · exact (ContinuousLinearMap.le_opNorm
                (NormedSpace.exp ((s - r) • LinearPMap.yosidaApproximation A μ)) (h r)).trans
                (mul_le_of_le_one_left (norm_nonneg (h r))
                  (hexp_le (s - r) (sub_nonneg.mpr hr.2)))
        _ ≤ ∫ r in Set.Ioc 0 T, ‖h r‖ :=
            setIntegral_mono_set hhint_T (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ hr ↦ ⟨hr.1, hr.2.trans hs.2⟩)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hw_tendsto : ∀ s ∈ Set.Icc 0 T,
      Tendsto (fun μ ↦ w μ s) atTop (𝓝 (S.toStronglyContinuousSemigroup.duhamelFlow h z s)) := by
    intro s hs
    have h1 : Tendsto (fun μ ↦ NormedSpace.exp (s • LinearPMap.yosidaApproximation A μ) z)
        atTop (𝓝 (S.toStronglyContinuousSemigroup.realOperator s z)) := by
      have hs0 : 0 ≤ s := hs.1
      have h_op : S.toStronglyContinuousSemigroup.realOperator s z =
          S.toStronglyContinuousSemigroup ⟨s, hs0⟩ z := by
        rw [← S.toStronglyContinuousSemigroup.realOperator_coe ⟨s, hs0⟩]
        rfl
      rw [h_op]
      exact S.toStronglyContinuousSemigroup.tendsto_exp_yosidaApproximation_generator ⟨s, hs0⟩ z
    have hhint_s : IntegrableOn (fun r ↦ ‖h r‖) (Set.Ioc 0 s) volume :=
      (hh.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have h2 : Tendsto
        (fun μ ↦ ∫ r in Set.Ioc 0 s,
          NormedSpace.exp ((s - r) • LinearPMap.yosidaApproximation A μ) (h r))
        atTop (𝓝 (∫ r in Set.Ioc 0 s,
          S.toStronglyContinuousSemigroup.realOperator (s - r) (h r))) := by
      refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Set.Ioc 0 s))
        (fun r ↦ ‖h r‖) ?_ ?_ hhint_s ?_
      · filter_upwards with μ
        have hc : Continuous
            (fun r ↦ NormedSpace.exp ((s - r) • LinearPMap.yosidaApproximation A μ) (h r)) :=
          ((differentiable_exp_smul_const (𝕂 := ℝ) _).continuous.comp
            (continuous_const.sub continuous_id)).clm_apply hh
        exact hc.aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hexp_le : ‖NormedSpace.exp ((s - r) • LinearPMap.yosidaApproximation A μ)‖ ≤ 1 :=
          norm_exp_smul_yosidaApproximation_le_one
            (S.isMDissipative_generator.mul_norm_resolvent_le_one hμ) hμ (sub_nonneg.mpr hr.2)
        exact (ContinuousLinearMap.le_opNorm
          (NormedSpace.exp ((s - r) • LinearPMap.yosidaApproximation A μ)) (h r)).trans
          (mul_le_of_le_one_left (norm_nonneg (h r)) hexp_le)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hsr : 0 ≤ s - r := sub_nonneg.mpr hr.2
        have h_op : S.toStronglyContinuousSemigroup.realOperator (s - r) (h r) =
            S.toStronglyContinuousSemigroup ⟨s - r, hsr⟩ (h r) := by
          rw [← S.toStronglyContinuousSemigroup.realOperator_coe ⟨s - r, hsr⟩]
          rfl
        rw [h_op]
        exact S.toStronglyContinuousSemigroup.tendsto_exp_yosidaApproximation_generator
          ⟨s - r, hsr⟩ (h r)
    simpa only [w, S.toStronglyContinuousSemigroup.duhamel_apply] using h1.add h2
  have hlhs_tendsto : Tendsto (fun μ ↦ ‖w μ t‖ ^ 2) atTop
      (𝓝 (‖S.toStronglyContinuousSemigroup.duhamelFlow h z t‖ ^ 2)) :=
    (hw_tendsto t ht).norm.pow 2
  let B : ℝ := ‖z‖ + ∫ r in Set.Ioc 0 T, ‖h r‖
  have hB_int : IntegrableOn (fun s ↦ ‖h s‖ * B) (Set.Ioc 0 t) volume :=
    ((hh.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self).mul_const B
  have hrhs_tendsto : Tendsto (fun μ ↦ ‖z‖ ^ 2 + 2 * ∫ s in Set.Ioc 0 t, ⟪h s, w μ s⟫_ℝ) atTop
      (𝓝 (‖z‖ ^ 2 + 2 * ∫ s in Set.Ioc 0 t,
        ⟪h s, S.toStronglyContinuousSemigroup.duhamelFlow h z s⟫_ℝ)) := by
    refine tendsto_const_nhds.add (Tendsto.const_mul 2 ?_)
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Set.Ioc 0 t))
      (fun s ↦ ‖h s‖ * B) ?_ ?_ hB_int ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
      let Sμ := yosidaSemigroup A μ (S.isMDissipative_generator.mul_norm_resolvent_le_one hμ) hμ
      have huμ_cont :
          ContinuousOn (Sμ.toStronglyContinuousSemigroup.duhamelFlow h z) (Set.Ioc 0 t) :=
        (Sμ.toStronglyContinuousSemigroup.continuousOn_duhamel hh.continuousOn z).mono
          (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)
      have hcongr : Set.EqOn (fun s ↦ ⟪h s, w μ s⟫_ℝ)
          (fun s ↦ ⟪h s, Sμ.toStronglyContinuousSemigroup.duhamelFlow h z s⟫_ℝ) (Set.Ioc 0 t) :=
        fun s hs ↦ by dsimp only; rw [hw_eq μ hμ s hs.1.le]
      exact ((hh.continuousOn.inner huμ_cont).congr hcongr).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (h s) (w μ s)).trans
        (mul_le_mul_of_nonneg_left (hw_norm_bound μ hμ s hsT) (norm_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      exact tendsto_const_nhds.inner (hw_tendsto s hsT)
  refine le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
  let Sμ := yosidaSemigroup A μ (S.isMDissipative_generator.mul_norm_resolvent_le_one hμ) hμ
  have hε := yosida_duhamel_energy_le S hh z hμ t ht
  have hint_eq : (∫ s in Set.Ioc 0 t, ⟪h s, w μ s⟫_ℝ) =
      ∫ s in Set.Ioc 0 t, ⟪h s, Sμ.toStronglyContinuousSemigroup.duhamelFlow h z s⟫_ℝ :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hw_eq μ hμ s hs.1.le]
  rw [hw_eq μ hμ t ht.1, hint_eq]
  exact hε

/-- **Yosida energy inequality for a single contraction Duhamel trajectory**: for a contraction
semigroup `S` on a real Hilbert space `H`, `T ≥ 0`, forcing `f` continuous on `[0, T]`, and
initial state `x : H`,
`‖S.duhamelFlow f x t‖² ≤ ‖x‖² + 2 ∫ s in (0, t], ⟪f s, S.duhamelFlow f x s⟫` for all
`t ∈ [0, T]`. -/
theorem norm_duhamel_sq_le (S : ContractionSemigroup H) {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → H} (hf : ContinuousOn f (Set.Icc 0 T)) (x : H) :
    ∀ t ∈ Set.Icc 0 T,
      ‖S.toStronglyContinuousSemigroup.duhamelFlow f x t‖ ^ 2 ≤
        ‖x‖ ^ 2 +
          2 * ∫ s in Set.Ioc 0 t, ⟪f s, S.toStronglyContinuousSemigroup.duhamelFlow f x s⟫_ℝ := by
  intro t ht
  let ftilde : ℝ → H := fun s ↦ f (Set.projIcc 0 T hT s)
  have hftilde_cont : Continuous ftilde :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc 0 T hT s).property
  have hdu_eq : ∀ r ∈ Set.Icc 0 T,
      S.toStronglyContinuousSemigroup.duhamelFlow ftilde x r =
        S.toStronglyContinuousSemigroup.duhamelFlow f x r := fun r hr ↦ by
    rw [StronglyContinuousSemigroup.duhamel_apply, StronglyContinuousSemigroup.duhamel_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans hr.2⟩
    simp only [ftilde, Set.projIcc_of_mem hT hs_mem]
  have hmain := norm_duhamel_sq_le_of_continuous S hftilde_cont x t ht
  rw [hdu_eq t ht] at hmain
  refine hmain.trans_eq ?_
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
  dsimp only [ftilde]
  rw [Set.projIcc_of_mem hT hs_mem, hdu_eq s hs_mem]

/-- **Yosida energy inequality for the difference of two contraction Duhamel trajectories**:
for a contraction semigroup `S` on a real Hilbert space `H`, `T ≥ 0`, continuous forcing terms
`f, g` on `[0, T]`, and initial states `x, y : H`, writing `u = S.duhamelFlow f x` and
`v = S.duhamelFlow g y`, we have for every `t ∈ [0, T]`
`‖u(t) - v(t)‖² ≤ ‖x - y‖² + 2 ∫ s in (0, t], ⟪f(s) - g(s), u(s) - v(s)⟫`. -/
theorem norm_duhamel_sub_sq_le (S : ContractionSemigroup H) {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → H} (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (x y : H) :
    ∀ t ∈ Set.Icc 0 T,
      ‖S.toStronglyContinuousSemigroup.duhamelFlow f x t -
          S.toStronglyContinuousSemigroup.duhamelFlow g y t‖ ^ 2 ≤
        ‖x - y‖ ^ 2 +
          2 * ∫ s in Set.Ioc 0 t,
            ⟪f s - g s, S.toStronglyContinuousSemigroup.duhamelFlow f x s -
              S.toStronglyContinuousSemigroup.duhamelFlow g y s⟫_ℝ := by
  intro t ht
  let ftilde : ℝ → H := fun s ↦ f (Set.projIcc 0 T hT s)
  let gtilde : ℝ → H := fun s ↦ g (Set.projIcc 0 T hT s)
  have hftilde_cont : Continuous ftilde :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc 0 T hT s).property
  have hgtilde_cont : Continuous gtilde :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc 0 T hT s).property
  have hsub_eq : ∀ r ∈ Set.Icc 0 T,
      S.toStronglyContinuousSemigroup.duhamelFlow (ftilde - gtilde) (x - y) r =
        S.toStronglyContinuousSemigroup.duhamelFlow f x r -
          S.toStronglyContinuousSemigroup.duhamelFlow g y r := fun r hr ↦ by
    rw [S.toStronglyContinuousSemigroup.duhamelFlow_sub hftilde_cont.continuousOn
      hgtilde_cont.continuousOn x y r]
    have hcongr_f : S.toStronglyContinuousSemigroup.duhamelFlow ftilde x r =
        S.toStronglyContinuousSemigroup.duhamelFlow f x r := by
      rw [StronglyContinuousSemigroup.duhamel_apply, StronglyContinuousSemigroup.duhamel_apply]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp only [ftilde, Set.projIcc_of_mem hT ⟨hs.1.le, hs.2.trans hr.2⟩]
    have hcongr_g : S.toStronglyContinuousSemigroup.duhamelFlow gtilde y r =
        S.toStronglyContinuousSemigroup.duhamelFlow g y r := by
      rw [StronglyContinuousSemigroup.duhamel_apply, StronglyContinuousSemigroup.duhamel_apply]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp only [gtilde, Set.projIcc_of_mem hT ⟨hs.1.le, hs.2.trans hr.2⟩]
    rw [hcongr_f, hcongr_g]
  have hmain := norm_duhamel_sq_le S hT (hf.sub hg) (x - y) t ht
  have hfg_du : ∀ r ∈ Set.Icc 0 T,
      S.toStronglyContinuousSemigroup.duhamelFlow (f - g) (x - y) r =
        S.toStronglyContinuousSemigroup.duhamelFlow f x r -
          S.toStronglyContinuousSemigroup.duhamelFlow g y r := fun r hr ↦ by
    rw [← hsub_eq r hr, StronglyContinuousSemigroup.duhamel_apply,
      StronglyContinuousSemigroup.duhamel_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans hr.2⟩
    simp only [Pi.sub_apply, ftilde, gtilde, Set.projIcc_of_mem hT hs_mem]
  rw [hfg_du t ht] at hmain
  refine hmain.trans_eq ?_
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
  rw [hfg_du s hs_mem]
  rfl

/-- **Yosida energy inequality for two semilinear mild solutions**: for a contraction semigroup
`S` on a real Hilbert space `H`, `T ≥ 0`, and mild solutions `u, v` of `u' = A u + f(t, u)`
and `v' = A v + g(t, v)` with continuous compositions `s ↦ f s (u s)` and `s ↦ g s (v s)` on
`[0, T]`, we have for all `t ∈ [0, T]`
`‖u(t) - v(t)‖² ≤ ‖x - y‖² + 2 ∫ s in (0, t], ⟪f s (u s) - g s (v s), u s - v s⟫`. -/
theorem norm_sub_sq_le_of_isSemilinearMildSolution (S : ContractionSemigroup H)
    {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → H → H} {x y : H} {u v : ℝ → H}
    (hu : IsSemilinearMildSolution S.toStronglyContinuousSemigroup f T x u)
    (hv : IsSemilinearMildSolution S.toStronglyContinuousSemigroup g T y v)
    (hfu : ContinuousOn (fun s ↦ f s (u s)) (Set.Icc 0 T))
    (hfv : ContinuousOn (fun s ↦ g s (v s)) (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T,
      ‖u t - v t‖ ^ 2 ≤
        ‖x - y‖ ^ 2 +
          2 * ∫ s in Set.Ioc 0 t, ⟪f s (u s) - g s (v s), u s - v s⟫_ℝ := by
  intro t ht
  have hmain := norm_duhamel_sub_sq_le S hT hfu hfv x y t ht
  rw [← hu.eq_duhamel ht, ← hv.eq_duhamel ht] at hmain
  refine hmain.trans_eq ?_
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
  rw [← hu.eq_duhamel hs_mem, ← hv.eq_duhamel hs_mem]

/-- **Exponential decay under shifted Hilbert dissipativity**: let `S` be a contraction semigroup
on a real Hilbert space `H` whose generator `A` satisfies `⟪A z, z⟫ ≤ -lam ‖z‖²` on `D(A)` for
some `lam ≥ 0`, let `T ≥ 0`, let `x : H`, and let `f` be continuous on `[0, T]`. If
`u(t) = S.duhamelFlow f x t` satisfies `⟪f(s), u(s)⟫ ≤ 0` for all `s ∈ [0, T]`, then
`‖u(t)‖ ≤ Real.exp (-lam * t) * ‖x‖` for all `t ∈ [0, T]`. -/
theorem norm_duhamel_le_exp_neg (S : ContractionSemigroup H) {lam T : ℝ}
    (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (hgen_diss : ∀ z : S.toStronglyContinuousSemigroup.generator.domain,
      ⟪S.toStronglyContinuousSemigroup.generator z, (z : H)⟫_ℝ ≤ -lam * ‖(z : H)‖ ^ 2)
    {f : ℝ → H} (hf : ContinuousOn f (Set.Icc 0 T)) (x : H)
    (hf_diss : ∀ s ∈ Set.Icc 0 T,
      ⟪f s, S.toStronglyContinuousSemigroup.duhamelFlow f x s⟫_ℝ ≤ 0) :
    ∀ t ∈ Set.Icc 0 T,
      ‖S.toStronglyContinuousSemigroup.duhamelFlow f x t‖ ≤ Real.exp (-lam * t) * ‖x‖ := by
  let A := S.toStronglyContinuousSemigroup.generator
  let B : H →ₗ.[ℝ] H := LinearPMap.subScalar A (-lam)
  have hB_dense : Dense (B.domain : Set H) := by
    rw [LinearPMap.subScalar_domain, S.toStronglyContinuousSemigroup.generator_domain]
    exact S.toStronglyContinuousSemigroup.dense_domain
  have hB_diss : IsDissipative B := by
    rw [isDissipative_iff_real_inner_nonpos]
    intro ⟨z0, hz0⟩
    have hzA : z0 ∈ A.domain := by
      dsimp only [B] at hz0
      rwa [LinearPMap.subScalar_domain] at hz0
    change ⟪(LinearPMap.subScalar A (-lam)) ⟨z0, hz0⟩, z0⟫_ℝ ≤ 0
    rw [LinearPMap.subScalar_apply, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, neg_mul, sub_neg_eq_add]
    have hle := hgen_diss ⟨z0, hzA⟩
    have hsub : A ⟨z0, (LinearPMap.subScalar_domain A (-lam)) ▸ hz0⟩ = A ⟨z0, hzA⟩ := rfl
    rw [hsub]
    linarith
  have hB_range : Function.Surjective fun z : B.domain ↦ (1 + lam) • (z : H) - B z := by
    intro y
    obtain ⟨⟨z0, hz0⟩, hz⟩ := S.isMDissipative_generator.smul_sub_surjective zero_lt_one y
    dsimp only at hz
    have hzB : z0 ∈ B.domain := by
      dsimp only [B]
      rwa [LinearPMap.subScalar_domain]
    refine ⟨⟨z0, hzB⟩, ?_⟩
    change (1 + lam) • z0 - (LinearPMap.subScalar A (-lam)) ⟨z0, hzB⟩ = y
    rw [LinearPMap.subScalar_apply]
    have hsub : A ⟨z0, (LinearPMap.subScalar_domain A (-lam)) ▸ hzB⟩ =
        S.toStronglyContinuousSemigroup.generator ⟨z0, hz0⟩ := rfl
    rw [hsub]
    have heq : (1 + lam) • z0 -
        (S.toStronglyContinuousSemigroup.generator ⟨z0, hz0⟩ - (-lam) • z0) =
        (1 : ℝ) • z0 - S.toStronglyContinuousSemigroup.generator ⟨z0, hz0⟩ := by module
    rw [heq]
    exact hz
  have hB_mdiss : IsMDissipative B := hB_diss.isMDissipative (by linarith) hB_range
  obtain ⟨Tsh, hTsh_gen⟩ := hB_mdiss.exists_contractionSemigroup_generator_eq hB_dense
  have hS_shift :
      S.toStronglyContinuousSemigroup = Tsh.toStronglyContinuousSemigroup.expShift lam := by
    refine StronglyContinuousSemigroup.eq_of_generator_eq ?_
    rw [StronglyContinuousSemigroup.generator_expShift, hTsh_gen, LinearPMap.subScalar_subScalar,
      neg_add_cancel, LinearPMap.subScalar_zero]
  intro t ht
  let u := S.toStronglyContinuousSemigroup.duhamelFlow f x
  let g : ℝ → H := fun s ↦ Real.exp (lam * s) • f s
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hf
  have hdu_shift : ∀ r ∈ Set.Icc 0 T,
      Real.exp (lam * r) • u r =
        Tsh.toStronglyContinuousSemigroup.duhamelFlow g x r := fun r hr ↦ by
    dsimp only [u]
    rw [hS_shift, StronglyContinuousSemigroup.duhamel_apply,
      StronglyContinuousSemigroup.duhamel_apply, smul_add,
      StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ lam r hr.1,
      smul_smul, ← Real.exp_add, show lam * r + -(lam * r) = 0 by ring, Real.exp_zero, one_smul]
    congr 1
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ lam (r - s)
      (sub_nonneg.mpr hs.2), smul_smul, ← Real.exp_add]
    have hexp_eq : lam * r + -(lam * (r - s)) = lam * s := by ring
    dsimp only [g]
    rw [hexp_eq, map_smul]
  have henergy := norm_duhamel_sq_le Tsh hT hg_cont x t ht
  have hint_nonpos : ∫ s in Set.Ioc 0 t,
      ⟪g s, Tsh.toStronglyContinuousSemigroup.duhamelFlow g x s⟫_ℝ ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioc fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [← hdu_shift s hs_mem]
    dsimp only [g, u]
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (hf_diss s hs_mem)
  have hsq : (Real.exp (lam * t) * ‖u t‖) ^ 2 ≤ ‖x‖ ^ 2 := by
    calc (Real.exp (lam * t) * ‖u t‖) ^ 2
        = ‖Real.exp (lam * t) • u t‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      _ = ‖Tsh.toStronglyContinuousSemigroup.duhamelFlow g x t‖ ^ 2 := by rw [hdu_shift t ht]
      _ ≤ ‖x‖ ^ 2 := by linarith
  have hnorm_le : Real.exp (lam * t) * ‖u t‖ ≤ ‖x‖ := by
    nlinarith [mul_nonneg (Real.exp_nonneg (lam * t)) (norm_nonneg (u t)), norm_nonneg x]
  calc ‖u t‖
      = Real.exp (-lam * t) * (Real.exp (lam * t) * ‖u t‖) := by
        rw [← mul_assoc, ← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero,
          one_mul]
    _ ≤ Real.exp (-lam * t) * ‖x‖ := mul_le_mul_of_nonneg_left hnorm_le (Real.exp_nonneg _)

/-- **Shifted Hilbert dissipativity decay for a semilinear mild solution**: if `u` is a mild
solution on `[0, T]` of `u' = A u + f(t, u)` (`u(0) = x`) for a contraction semigroup `S` whose
generator satisfies `⟪A z, z⟫ ≤ -lam ‖z‖²` (`lam ≥ 0`), `s ↦ f s (u s)` is continuous on `[0, T]`,
and `⟪f s (u s), u s⟫ ≤ 0` on `[0, T]`, then `‖u(t)‖ ≤ Real.exp (-lam * t) * ‖x‖` on `[0, T]`. -/
theorem IsSemilinearMildSolution.norm_le_exp_neg {S : ContractionSemigroup H} {lam T : ℝ}
    (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (hgen_diss : ∀ z : S.toStronglyContinuousSemigroup.generator.domain,
      ⟪S.toStronglyContinuousSemigroup.generator z, (z : H)⟫_ℝ ≤ -lam * ‖(z : H)‖ ^ 2)
    {f : ℝ → H → H} {x : H} {u : ℝ → H}
    (hu : IsSemilinearMildSolution S.toStronglyContinuousSemigroup f T x u)
    (hfu : ContinuousOn (fun s ↦ f s (u s)) (Set.Icc 0 T))
    (hf_diss : ∀ s ∈ Set.Icc 0 T, ⟪f s (u s), u s⟫_ℝ ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ Real.exp (-lam * t) * ‖x‖ := by
  intro t ht
  rw [hu.eq_duhamel ht]
  refine norm_duhamel_le_exp_neg S hlam hT hgen_diss hfu x (fun s hs ↦ ?_) t ht
  rw [← hu.eq_duhamel hs]
  exact hf_diss s hs

end HilbertEnergy

section DissipativeWellPosedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Dissipative nonexpansiveness of semilinear mild solutions**: if `f` is dissipative
(`⟪f s z₁ - f s z₂, z₁ - z₂⟫ ≤ 0`) on `[0, T]` and `u, v` are mild solutions starting at `x, y`
with continuous compositions `s ↦ f s (u s)` and `s ↦ f s (v s)` on `[0, T]`, then
`‖u t - v t‖ ≤ ‖x - y‖` for every `t ∈ [0, T]`. -/
theorem norm_sub_le_of_dissipative_isSemilinearMildSolution (S : ContractionSemigroup H)
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → H → H} {x y : H} {u v : ℝ → H}
    (hu : IsSemilinearMildSolution S.toStronglyContinuousSemigroup f T x u)
    (hv : IsSemilinearMildSolution S.toStronglyContinuousSemigroup f T y v)
    (hfu : ContinuousOn (fun s ↦ f s (u s)) (Set.Icc 0 T))
    (hfv : ContinuousOn (fun s ↦ f s (v s)) (Set.Icc 0 T))
    (hf_diss : ∀ s ∈ Set.Icc 0 T, ∀ z₁ z₂ : H, ⟪f s z₁ - f s z₂, z₁ - z₂⟫_ℝ ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, ‖u t - v t‖ ≤ ‖x - y‖ := by
  intro t ht
  have henergy := norm_sub_sq_le_of_isSemilinearMildSolution S hT hu hv hfu hfv t ht
  have hint_nonpos :
      ∫ s in Set.Ioc 0 t, ⟪f s (u s) - f s (v s), u s - v s⟫_ℝ ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioc fun s hs ↦ ?_
    exact hf_diss s ⟨hs.1.le, hs.2.trans ht.2⟩ (u s) (v s)
  have hsq : ‖u t - v t‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (u t - v t), norm_nonneg (x - y)]

/-- **Dissipative uniqueness for semilinear mild solutions** (trajectory-continuous form):
if `f` is dissipative on `[0, T]`, any two mild solutions `u, v` starting from the same initial
state `x` with continuous compositions `s ↦ f s (u s)` and `s ↦ f s (v s)` agree on `[0, T]`. -/
theorem eqOn_of_dissipative_isSemilinearMildSolution (S : ContractionSemigroup H)
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → H → H} {x : H} {u v : ℝ → H}
    (hu : IsSemilinearMildSolution S.toStronglyContinuousSemigroup f T x u)
    (hv : IsSemilinearMildSolution S.toStronglyContinuousSemigroup f T x v)
    (hfu : ContinuousOn (fun s ↦ f s (u s)) (Set.Icc 0 T))
    (hfv : ContinuousOn (fun s ↦ f s (v s)) (Set.Icc 0 T))
    (hf_diss : ∀ s ∈ Set.Icc 0 T, ∀ z₁ z₂ : H, ⟪f s z₁ - f s z₂, z₁ - z₂⟫_ℝ ≤ 0) :
    Set.EqOn u v (Set.Icc 0 T) := by
  intro t ht
  have hle := norm_sub_le_of_dissipative_isSemilinearMildSolution S hT hu hv hfu hfv hf_diss t ht
  rw [sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- **Dissipative uniqueness for jointly continuous nonlinearities**: if
`(t, z) ↦ f t z` is jointly continuous and dissipative on `[0, T] × H`, any two semilinear mild
solutions starting from the same initial state `x` coincide on `[0, T]`. -/
theorem eqOn_of_continuous_dissipative_isSemilinearMildSolution (S : ContractionSemigroup H)
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → H → H} {x : H} {u v : ℝ → H}
    (hf_cont : ContinuousOn (fun p : ℝ × H ↦ f p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hf_diss : ∀ s ∈ Set.Icc 0 T, ∀ z₁ z₂ : H, ⟪f s z₁ - f s z₂, z₁ - z₂⟫_ℝ ≤ 0)
    (hu : IsSemilinearMildSolution S.toStronglyContinuousSemigroup f T x u)
    (hv : IsSemilinearMildSolution S.toStronglyContinuousSemigroup f T x v) :
    Set.EqOn u v (Set.Icc 0 T) := by
  have hfu : ContinuousOn (fun s ↦ f s (u s)) (Set.Icc 0 T) :=
    hf_cont.comp (continuousOn_id.prodMk hu.continuousOn) fun s hs ↦ ⟨hs, Set.mem_univ _⟩
  have hfv : ContinuousOn (fun s ↦ f s (v s)) (Set.Icc 0 T) :=
    hf_cont.comp (continuousOn_id.prodMk hv.continuousOn) fun s hs ↦ ⟨hs, Set.mem_univ _⟩
  exact eqOn_of_dissipative_isSemilinearMildSolution S hT hu hv hfu hfv hf_diss

/-- **Dissipative uniform-approximation mild well-posedness**: on a real Hilbert space `H` with
contraction semigroup `S` and `T ≥ 0`, suppose `f : ℝ → H → H` is jointly continuous on
`[0, T] × H` and uniformly approximated on `[0, T] × H` by a sequence `fn : ℕ → ℝ → H → H` of
jointly continuous, globally Lipschitz, dissipative nonlinearities. Then for every initial state
`x : H`, `u'(t) = A u(t) + f(t, u(t))`, `u(0) = x` admits a semilinear mild solution on `[0, T]`
that is unique on `[0, T]`. -/
theorem existsUnique_semilinearMildSolution_of_dissipative_approx (S : ContractionSemigroup H)
    {f : ℝ → H → H} {T : ℝ} (hT : 0 ≤ T)
    (hf_cont : ContinuousOn (fun p : ℝ × H ↦ f p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    {fn : ℕ → ℝ → H → H} {L : ℕ → ℝ}
    (hfn_cont : ∀ n, ContinuousOn (fun p : ℝ × H ↦ fn n p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hfn_lip : ∀ n, ∀ s ∈ Set.Icc 0 T, ∀ z₁ z₂ : H, ‖fn n s z₁ - fn n s z₂‖ ≤ L n * ‖z₁ - z₂‖)
    (hfn_diss : ∀ n, ∀ s ∈ Set.Icc 0 T, ∀ z₁ z₂ : H,
      ⟪fn n s z₁ - fn n s z₂, z₁ - z₂⟫_ℝ ≤ 0)
    {ε : ℕ → ℝ} (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hfn_unif : ∀ n, ∀ s ∈ Set.Icc 0 T, ∀ z : H, ‖fn n s z - f s z‖ ≤ ε n) (x : H) :
    ∃ u : ℝ → H, IsSemilinearMildSolution S.toStronglyContinuousSemigroup f T x u ∧
      ∀ v : ℝ → H, IsSemilinearMildSolution S.toStronglyContinuousSemigroup f T x v →
        Set.EqOn v u (Set.Icc 0 T) := by
  have hε_nonneg : ∀ n, 0 ≤ ε n := fun n ↦
    (norm_nonneg _).trans (hfn_unif n 0 (left_mem_Icc.mpr hT) 0)
  have hf_diss : ∀ s ∈ Set.Icc 0 T, ∀ z₁ z₂ : H, ⟪f s z₁ - f s z₂, z₁ - z₂⟫_ℝ ≤ 0 := by
    intro s hs z₁ z₂
    have hlim1 : Tendsto (fun n ↦ fn n s z₁) atTop (𝓝 (f s z₁)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) δ hδ
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hεn : ε n < δ := (le_abs_self (ε n)).trans_lt (by simpa [Real.dist_eq] using hN n hn)
      exact (hfn_unif n s hs z₁).trans_lt hεn
    have hlim2 : Tendsto (fun n ↦ fn n s z₂) atTop (𝓝 (f s z₂)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) δ hδ
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hεn : ε n < δ := (le_abs_self (ε n)).trans_lt (by simpa [Real.dist_eq] using hN n hn)
      exact (hfn_unif n s hs z₂).trans_lt hεn
    have hlim_inn :
        Tendsto (fun n ↦ ⟪fn n s z₁ - fn n s z₂, z₁ - z₂⟫_ℝ) atTop
          (𝓝 ⟪f s z₁ - f s z₂, z₁ - z₂⟫_ℝ) :=
      (hlim1.sub hlim2).inner tendsto_const_nhds
    exact le_of_tendsto hlim_inn (Eventually.of_forall fun n ↦ hfn_diss n s hs z₁ z₂)
  have hfn_sol_exists : ∀ n : ℕ, ∃ u : ℝ → H,
      IsSemilinearMildSolution S.toStronglyContinuousSemigroup (fn n) T x u := by
    intro n
    have hmeas : ∀ u : C(Set.Icc 0 T, H),
        AEStronglyMeasurable
          (fun s ↦ fn n s (u ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩))
          (volume.restrict (Set.Icc 0 T)) := by
      intro u
      have hcont : ContinuousOn
          (fun s ↦ fn n s (u ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩))
          (Set.Icc 0 T) := by
        refine (hfn_cont n).comp (continuousOn_id.prodMk ?_) fun s hs ↦ ⟨hs, Set.mem_univ _⟩
        exact (u.continuous.comp (Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_projIcc) _)).continuousOn
      exact hcont.aestronglyMeasurable measurableSet_Icc
    have hzero : IntegrableOn (fun s ↦ fn n s 0) (Set.Icc 0 T) volume := by
      have hcont0 : ContinuousOn (fun s ↦ fn n s 0) (Set.Icc 0 T) :=
        (hfn_cont n).comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs ↦ ⟨hs, Set.mem_univ _⟩
      exact hcont0.integrableOn_Icc
    obtain ⟨u, hu, _⟩ := existsUnique_semilinearMildSolution_of_integrableOn_lipschitz
      S.toStronglyContinuousSemigroup hT (μ := fun _ ↦ L n)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) hmeas (hfn_lip n) hzero x
    exact ⟨u, hu⟩
  choose uSeq huSeq using hfn_sol_exists
  have hfuSeq_cont : ∀ n : ℕ, ContinuousOn (fun s ↦ fn n s (uSeq n s)) (Set.Icc 0 T) := fun n ↦
    (hfn_cont n).comp (continuousOn_id.prodMk (huSeq n).continuousOn)
      fun s hs ↦ ⟨hs, Set.mem_univ _⟩
  let uMap : ℕ → C(Set.Icc 0 T, H) := fun n ↦
    ⟨fun t ↦ uSeq n t.1, continuousOn_iff_continuous_domRestrict.mp (huSeq n).continuousOn⟩
  have hdist_le : ∀ m k : ℕ,
      dist (uMap m) (uMap k) ≤ Real.sqrt (T * Real.exp T) * (ε m + ε k) := by
    intro m k
    have : CompactSpace (Set.Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
    have : Nonempty (Set.Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
    rw [dist_eq_norm]
    let δ : ℝ := ε m + ε k
    have hδ0 : 0 ≤ δ := add_nonneg (hε_nonneg m) (hε_nonneg k)
    refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) hδ0)).2 fun t ↦ ?_
    let φ : ℝ → ℝ := fun r ↦ ‖uSeq m r - uSeq k r‖ ^ 2
    have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
      ((huSeq m).continuousOn.sub (huSeq k).continuousOn).norm.pow 2
    have hgr_le : ∀ r ∈ Set.Icc 0 T, φ r ≤ T * δ ^ 2 + 1 * ∫ s in (0 : ℝ)..r, φ s := by
      intro r hr
      have henergy := norm_sub_sq_le_of_isSemilinearMildSolution S hT (huSeq m) (huSeq k)
        (hfuSeq_cont m) (hfuSeq_cont k) r hr
      rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at henergy
      have h_int_lhs : IntegrableOn
          (fun s ↦ 2 * ⟪fn m s (uSeq m s) - fn k s (uSeq k s), uSeq m s - uSeq k s⟫_ℝ)
          (Set.Ioc 0 r) volume := by
        have hc : ContinuousOn
            (fun s ↦ 2 * ⟪fn m s (uSeq m s) - fn k s (uSeq k s), uSeq m s - uSeq k s⟫_ℝ)
            (Set.Icc 0 T) :=
          (((hfuSeq_cont m).sub (hfuSeq_cont k)).inner
            ((huSeq m).continuousOn.sub (huSeq k).continuousOn)).const_mul 2
        exact (hc.mono (Icc_subset_Icc_right hr.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have h_int_rhs : IntegrableOn (fun s ↦ δ ^ 2 + φ s) (Set.Ioc 0 r) volume :=
        ((continuousOn_const.add hφ_cont).mono
          (Icc_subset_Icc_right hr.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hmono : (2 * ∫ s in Set.Ioc 0 r,
            ⟪fn m s (uSeq m s) - fn k s (uSeq k s), uSeq m s - uSeq k s⟫_ℝ) ≤
          ∫ s in Set.Ioc 0 r, (δ ^ 2 + φ s) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on h_int_lhs h_int_rhs measurableSet_Ioc fun s hs ↦ ?_
        have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans hr.2⟩
        have hsplit : fn m s (uSeq m s) - fn k s (uSeq k s) =
            (fn m s (uSeq m s) - fn m s (uSeq k s)) + (fn m s (uSeq k s) - fn k s (uSeq k s)) := by
          abel
        have hinn1 : ⟪fn m s (uSeq m s) - fn m s (uSeq k s), uSeq m s - uSeq k s⟫_ℝ ≤ 0 :=
          hfn_diss m s hs_mem (uSeq m s) (uSeq k s)
        have hdiff_norm : ‖fn m s (uSeq k s) - fn k s (uSeq k s)‖ ≤ δ := by
          calc ‖fn m s (uSeq k s) - fn k s (uSeq k s)‖
              ≤ ‖fn m s (uSeq k s) - f s (uSeq k s)‖ + ‖f s (uSeq k s) - fn k s (uSeq k s)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ ε m + ε k := by
                rw [norm_sub_rev (f s (uSeq k s))]
                exact add_le_add (hfn_unif m s hs_mem (uSeq k s)) (hfn_unif k s hs_mem (uSeq k s))
        have hinn2 : ⟪fn m s (uSeq k s) - fn k s (uSeq k s), uSeq m s - uSeq k s⟫_ℝ ≤
            δ * ‖uSeq m s - uSeq k s‖ :=
          (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg _))
        have hyoung : 2 * (δ * ‖uSeq m s - uSeq k s‖) ≤ δ ^ 2 + φ s := by
          dsimp only [φ]
          nlinarith [sq_nonneg (δ - ‖uSeq m s - uSeq k s‖)]
        have hinn_sum : ⟪fn m s (uSeq m s) - fn k s (uSeq k s), uSeq m s - uSeq k s⟫_ℝ ≤
            δ * ‖uSeq m s - uSeq k s‖ := by
          rw [hsplit, inner_add_left]
          linarith
        linarith
      have h_int_split : (∫ s in Set.Ioc 0 r, (δ ^ 2 + φ s)) =
          r * δ ^ 2 + ∫ s in (0 : ℝ)..r, φ s := by
        have hint1 : IntegrableOn (fun _ : ℝ ↦ δ ^ 2) (Set.Ioc 0 r) volume :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hint2 : IntegrableOn φ (Set.Ioc 0 r) volume :=
          (hφ_cont.mono (Icc_subset_Icc_right hr.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [integral_add hint1 hint2, setIntegral_const, Real.volume_real_Ioc_of_le hr.1, sub_zero,
          smul_eq_mul, intervalIntegral.integral_of_le hr.1]
      have hrt : r * δ ^ 2 ≤ T * δ ^ 2 := mul_le_mul_of_nonneg_right hr.2 (sq_nonneg δ)
      change φ r ≤ _
      linarith
    have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont zero_le_one hgr_le t.1
      t.property
    have hexp_le : Real.exp (1 * (t.1 - 0)) ≤ Real.exp T := by
      rw [sub_zero, one_mul]
      exact Real.exp_le_exp.mpr t.property.2
    have hsq : ‖(uMap m - uMap k) t‖ ^ 2 ≤ (Real.sqrt (T * Real.exp T) * δ) ^ 2 := by
      calc ‖(uMap m - uMap k) t‖ ^ 2
          = φ t.1 := rfl
        _ ≤ T * δ ^ 2 * Real.exp (1 * (t.1 - 0)) := hgron
        _ ≤ T * δ ^ 2 * Real.exp T :=
            mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hT (sq_nonneg δ))
        _ = (T * Real.exp T) * δ ^ 2 := by ring
        _ = (Real.sqrt (T * Real.exp T) * δ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hT (Real.exp_nonneg T))]
    nlinarith [norm_nonneg ((uMap m - uMap k) t),
      mul_nonneg (Real.sqrt_nonneg (T * Real.exp T)) hδ0]
  have hu_cauchy : CauchySeq uMap := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    let C : ℝ := max (Real.sqrt (T * Real.exp T)) 1
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) (η / (2 * C)) (by positivity)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hεm : ε m < η / (2 * C) :=
      (le_abs_self (ε m)).trans_lt (by simpa [Real.dist_eq] using hN m hm)
    have hεk : ε k < η / (2 * C) :=
      (le_abs_self (ε k)).trans_lt (by simpa [Real.dist_eq] using hN k hk)
    have h1 : Real.sqrt (T * Real.exp T) * (ε m + ε k) ≤ C * (ε m + ε k) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (hε_nonneg m) (hε_nonneg k))
    have h2 : C * (ε m + ε k) < C * (η / (2 * C) + η / (2 * C)) :=
      mul_lt_mul_of_pos_left (add_lt_add hεm hεk) hCpos
    have h3 : C * (η / (2 * C) + η / (2 * C)) = η := by field_simp; ring
    exact (hdist_le m k).trans_lt (h1.trans_lt (h2.trans_eq h3))
  have : CompactSpace (Set.Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨uStarMap, huStar_tendsto⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  let uStar : ℝ → H := fun t ↦ uStarMap ⟨Set.projIcc 0 T hT t, (Set.projIcc 0 T hT t).property⟩
  have huStar_cont : ContinuousOn uStar (Set.Icc 0 T) :=
    (uStarMap.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_projIcc) _)).continuousOn
  have huStar_eq_coe : ∀ (s : ℝ) (hs : s ∈ Set.Icc 0 T), uStar s = uStarMap ⟨s, hs⟩ :=
    fun s hs ↦ by
    dsimp only [uStar]
    have hproj : (⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩ : Set.Icc 0 T) =
        ⟨s, hs⟩ := Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem hT hs))
    rw [hproj]
  have huSeq_tendsto : ∀ s ∈ Set.Icc 0 T, Tendsto (fun n ↦ uSeq n s) atTop (𝓝 (uStar s)) := by
    intro s hs
    have h1 := huStar_tendsto.eval_const ⟨s, hs⟩
    change Tendsto (fun n ↦ uSeq n s) atTop (𝓝 (uStarMap ⟨s, hs⟩)) at h1
    rwa [← huStar_eq_coe s hs] at h1
  have hK : IsCompact ((fun p : C(Set.Icc 0 T, H) × Set.Icc 0 T ↦ p.1 p.2) ''
      ((insert uStarMap (Set.range uMap)) ×ˢ (Set.univ : Set (Set.Icc 0 T)))) :=
    (huStar_tendsto.isCompact_insert_range.prod isCompact_univ).image
      (continuous_fst.eval continuous_snd)
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hf_cont.mono (prod_mono_right (Set.subset_univ _)))
  obtain ⟨Mε, hMε⟩ := hε_tendsto.isCompact_insert_range.bddAbove
  let B : ℝ := max (Mε + Mf) 0
  have hfn_bound : ∀ (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 T), ‖fn n s (uSeq n s)‖ ≤ B := by
    intro n s hs
    have hmem_K : uSeq n s ∈ (fun p : C(Set.Icc 0 T, H) × Set.Icc 0 T ↦ p.1 p.2) ''
        ((insert uStarMap (Set.range uMap)) ×ˢ (Set.univ : Set (Set.Icc 0 T))) :=
      ⟨(uMap n, ⟨s, hs⟩), ⟨Or.inr ⟨n, rfl⟩, Set.mem_univ _⟩, rfl⟩
    have hf_le : ‖f s (uSeq n s)‖ ≤ Mf := hMf (s, uSeq n s) ⟨hs, hmem_K⟩
    have hε_le : ε n ≤ Mε := hMε (Or.inr ⟨n, rfl⟩)
    calc ‖fn n s (uSeq n s)‖
        = ‖(fn n s (uSeq n s) - f s (uSeq n s)) + f s (uSeq n s)‖ := by rw [sub_add_cancel]
      _ ≤ ‖fn n s (uSeq n s) - f s (uSeq n s)‖ + ‖f s (uSeq n s)‖ := norm_add_le _ _
      _ ≤ ε n + Mf := add_le_add (hfn_unif n s hs (uSeq n s)) hf_le
      _ ≤ Mε + Mf := add_le_add hε_le le_rfl
      _ ≤ B := le_max_left _ _
  have huStar_sol : IsSemilinearMildSolution S.toStronglyContinuousSemigroup f T x uStar := by
    have hfu_cont : ContinuousOn (fun s ↦ f s (uStar s)) (Set.Icc 0 T) :=
      hf_cont.comp (continuousOn_id.prodMk huStar_cont) fun s hs ↦ ⟨hs, Set.mem_univ _⟩
    refine isSemilinearMildSolution_of_continuousOn huStar_cont hfu_cont fun t ht ↦ ?_
    have hint_tendsto :
        Tendsto (fun n ↦ ∫ s in Set.Ioc 0 t,
            S.toStronglyContinuousSemigroup.realOperator (t - s) (fn n s (uSeq n s)))
          atTop
          (𝓝 (∫ s in Set.Ioc 0 t,
            S.toStronglyContinuousSemigroup.realOperator (t - s) (f s (uStar s)))) := by
      refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Set.Ioc 0 t))
        (fun _ ↦ B) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards with n
        have hc : ContinuousOn
            (fun s ↦ S.toStronglyContinuousSemigroup.realOperator (t - s) (fn n s (uSeq n s)))
            (Set.Icc 0 t) :=
          S.toStronglyContinuousSemigroup.continuousOn_realOperator_apply
            (continuous_const.sub continuous_id).continuousOn
            ((hfuSeq_cont n).mono (Icc_subset_Icc_right ht.2))
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards with n
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hS1 : ‖S.toStronglyContinuousSemigroup.realOperator (t - s)‖ ≤ 1 :=
          S.contracting_real (t - s)
        exact ((S.toStronglyContinuousSemigroup.realOperator _).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_right hS1 (norm_nonneg _)).trans
            (by simpa only [one_mul] using hfn_bound n hs_mem))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hfn_to_f : Tendsto (fun n ↦ fn n s (uSeq n s)) atTop (𝓝 (f s (uStar s))) := by
          have hf_at : Tendsto (fun n ↦ f s (uSeq n s)) atTop (𝓝 (f s (uStar s))) := by
            have hcwa : ContinuousWithinAt (fun p : ℝ × H ↦ f p.1 p.2)
                (Set.Icc 0 T ×ˢ Set.univ) (s, uStar s) :=
              hf_cont (s, uStar s) ⟨hs_mem, Set.mem_univ _⟩
            have hp : Tendsto (fun n ↦ (s, uSeq n s)) atTop
                (𝓝[Set.Icc 0 T ×ˢ Set.univ] (s, uStar s)) :=
              tendsto_nhdsWithin_iff.mpr
                ⟨by rw [nhds_prod_eq]
                    exact (tendsto_const_nhds (x := s)).prodMk (huSeq_tendsto s hs_mem),
                  Eventually.of_forall fun _ ↦ ⟨hs_mem, Set.mem_univ _⟩⟩
            exact hcwa.tendsto.comp hp
          have hzero_lim : Tendsto (fun n ↦ fn n s (uSeq n s) - f s (uSeq n s)) atTop (𝓝 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mpr
              (squeeze_zero (fun _ ↦ norm_nonneg _)
                (fun n ↦ hfn_unif n s hs_mem (uSeq n s)) hε_tendsto)
          simpa only [sub_add_cancel, zero_add] using hzero_lim.add hf_at
        exact (S.toStronglyContinuousSemigroup.realOperator (t - s)).continuous.tendsto _ |>.comp
          hfn_to_f
    have hrhs_tendsto :
        Tendsto
          (fun n ↦ S.toStronglyContinuousSemigroup.duhamelFlow (fun s ↦ fn n s (uSeq n s)) x t)
          atTop
          (𝓝 (S.toStronglyContinuousSemigroup.duhamelFlow (fun s ↦ f s (uStar s)) x t)) := by
      simpa only [StronglyContinuousSemigroup.duhamel_apply] using
        tendsto_const_nhds.add hint_tendsto
    have hlhs_tendsto :
        Tendsto
          (fun n ↦ S.toStronglyContinuousSemigroup.duhamelFlow (fun s ↦ fn n s (uSeq n s)) x t)
          atTop (𝓝 (uStar t)) := by
      refine (huSeq_tendsto t ht).congr fun n ↦ ?_
      exact (huSeq n).eq_duhamel ht
    exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto
  exact ⟨uStar, huStar_sol, fun v hv ↦
    eqOn_of_continuous_dissipative_isSemilinearMildSolution S hT hf_cont hf_diss hv huStar_sol⟩

end DissipativeWellPosedness

section Witnesses

private lemma sqrt_pos_sub_le {a b δ : ℝ} (ha : δ ≤ a) (hb : δ ≤ b) (hδ : 0 < δ) :
    |Real.sqrt a - Real.sqrt b| ≤ (2 * Real.sqrt δ)⁻¹ * |a - b| := by
  have hsq_pos : 0 < Real.sqrt a + Real.sqrt b :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (hδ.trans_le ha)) (Real.sqrt_nonneg _)
  have hsum_ge : 2 * Real.sqrt δ ≤ Real.sqrt a + Real.sqrt b := by
    linarith [Real.sqrt_le_sqrt ha, Real.sqrt_le_sqrt hb]
  have hdiff : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    have ha0 : 0 ≤ a := hδ.le.trans ha
    have hb0 : 0 ≤ b := hδ.le.trans hb
    nlinarith [Real.mul_self_sqrt ha0, Real.mul_self_sqrt hb0]
  rw [show Real.sqrt a - Real.sqrt b = (a - b) / (Real.sqrt a + Real.sqrt b) from
      eq_div_of_mul_eq hsq_pos.ne' hdiff,
    abs_div, abs_of_pos hsq_pos, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (mul_pos two_pos (Real.sqrt_pos.mpr hδ)) hsum_ge) (abs_nonneg _)

/-- **Non-Lipschitz dissipative mild well-posedness witness**: on `H = ℝ` with the identity
contraction semigroup (`A = 0`), the continuous dissipative nonlinearity
`g(y) = -(Real.sqrt (max y 0))` is not globally Lipschitz, yet for every `T ≥ 0` and `x : ℝ`,
`u'(t) = g(u(t))`, `u(0) = x` admits a unique mild solution on `[0, T]` by
`existsUnique_semilinearMildSolution_of_dissipative_approx`. -/
theorem dissipative_mildSolution_witness_neg_sqrt (x : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    let S := ContractionSemigroup.id ℝ
    let g : ℝ → ℝ := fun y ↦ -(Real.sqrt (max y 0))
    (¬ ∃ L : ℝ, ∀ y₁ y₂ : ℝ, ‖g y₁ - g y₂‖ ≤ L * ‖y₁ - y₂‖) ∧
      (∃ u : ℝ → ℝ,
        IsSemilinearMildSolution S.toStronglyContinuousSemigroup (fun _ y ↦ g y) T x u ∧
        ∀ v : ℝ → ℝ,
          IsSemilinearMildSolution S.toStronglyContinuousSemigroup (fun _ y ↦ g y) T x v →
            Set.EqOn v u (Set.Icc 0 T)) := by
  intro S g
  refine ⟨?_, ?_⟩
  · rintro ⟨L, hL⟩
    let M : ℝ := max L 0 + 1
    have hMpos : 0 < M := by positivity
    let y : ℝ := 1 / M ^ 2
    have hypos : 0 < y := by positivity
    have hbound := hL y 0
    have hgy : g y = -(1 / M) := by
      rw [show y = (M ^ 2)⁻¹ by dsimp only [y]; rw [one_div]]
      dsimp only [g]
      rw [max_eq_left (by positivity), Real.sqrt_inv, Real.sqrt_sq hMpos.le, ← one_div]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hgy, hg0, sub_zero, sub_zero, Real.norm_eq_abs, abs_neg,
      abs_of_pos (one_div_pos.mpr hMpos), Real.norm_eq_abs, abs_of_pos hypos] at hbound
    have h1 : 1 / M ≤ max L 0 * (1 / M ^ 2) :=
      hbound.trans (mul_le_mul_of_nonneg_right (le_max_left L 0) hypos.le)
    have h2 : M ≤ max L 0 := by
      calc M = (1 / M) * M ^ 2 := by field_simp
        _ ≤ (max L 0 * (1 / M ^ 2)) * M ^ 2 := by gcongr
        _ = max L 0 := by field_simp
    linarith [show M = max L 0 + 1 from rfl]
  · let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let gn : ℕ → ℝ → ℝ → ℝ := fun n _ y ↦ -(Real.sqrt (max y 0 + δ n) - Real.sqrt (δ n))
    let L : ℕ → ℝ := fun n ↦ (2 * Real.sqrt (δ n))⁻¹
    let ε : ℕ → ℝ := fun n ↦ Real.sqrt (δ n)
    have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
    have hδ_lim : Tendsto δ atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
    have hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.2) (Set.Icc 0 T ×ˢ Set.univ) :=
      ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).neg.comp
        continuous_snd).continuousOn
    have hfn_cont : ∀ n : ℕ,
        ContinuousOn (fun p : ℝ × ℝ ↦ gn n p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ) := fun n ↦
      (((Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub
        continuous_const).neg.comp continuous_snd).continuousOn
    have hfn_lip : ∀ n : ℕ, ∀ s ∈ Set.Icc 0 T, ∀ y₁ y₂ : ℝ,
        ‖gn n s y₁ - gn n s y₂‖ ≤ L n * ‖y₁ - y₂‖ := fun n _ _ y₁ y₂ ↦ by
      simp only [gn, Real.norm_eq_abs]
      have heq : -(Real.sqrt (max y₁ 0 + δ n) - Real.sqrt (δ n)) -
          -(Real.sqrt (max y₂ 0 + δ n) - Real.sqrt (δ n)) =
          -(Real.sqrt (max y₁ 0 + δ n) - Real.sqrt (max y₂ 0 + δ n)) := by ring
      rw [heq, abs_neg]
      have h1 := sqrt_pos_sub_le (le_add_of_nonneg_left (le_max_right y₁ 0))
        (le_add_of_nonneg_left (le_max_right y₂ 0)) (hδ_pos n)
      have hsub : |max y₁ 0 + δ n - (max y₂ 0 + δ n)| = |max y₁ 0 - max y₂ 0| := by
        congr 1; ring
      have hmax : |max y₁ 0 - max y₂ 0| ≤ |y₁ - y₂| := by
        rcases le_total y₁ 0 with h1y | h1y <;> rcases le_total y₂ 0 with h2y | h2y
        · simp [max_eq_right h1y, max_eq_right h2y]
        · rw [max_eq_right h1y, max_eq_left h2y, zero_sub, abs_neg, abs_of_nonneg h2y]
          rw [abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_left h1y, max_eq_right h2y, sub_zero, abs_of_nonneg h1y,
            abs_of_nonneg (by linarith)]; linarith
        · rw [max_eq_left h1y, max_eq_left h2y]
      rw [hsub] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
    have hfn_diss : ∀ n : ℕ, ∀ s ∈ Set.Icc 0 T, ∀ y₁ y₂ : ℝ,
        ⟪gn n s y₁ - gn n s y₂, y₁ - y₂⟫_ℝ ≤ 0 := fun n _ _ y₁ y₂ ↦ by
      dsimp only [gn]
      rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm]
      have hmono : Monotone (fun y : ℝ ↦ Real.sqrt (max y 0 + δ n) - Real.sqrt (δ n)) :=
        fun a b hab ↦ sub_le_sub_right
          (Real.sqrt_le_sqrt (add_le_add (max_le_max_right 0 hab) le_rfl)) _
      have heq : -(Real.sqrt (max y₁ 0 + δ n) - Real.sqrt (δ n)) -
          -(Real.sqrt (max y₂ 0 + δ n) - Real.sqrt (δ n)) =
          (Real.sqrt (max y₂ 0 + δ n) - Real.sqrt (δ n)) -
            (Real.sqrt (max y₁ 0 + δ n) - Real.sqrt (δ n)) := by ring
      rw [heq]
      rcases le_total y₁ y₂ with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmono h)) (sub_nonpos.mpr h)
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmono h)) (sub_nonneg.mpr h)
    have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
      dsimp only [ε]
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hδ_lim
    have hfn_unif : ∀ n : ℕ, ∀ s ∈ Set.Icc 0 T, ∀ y : ℝ,
        ‖gn n s y - g y‖ ≤ ε n := fun n _ _ y ↦ by
      dsimp only [gn, g, ε]
      rw [Real.norm_eq_abs]
      have heq : -(Real.sqrt (max y 0 + δ n) - Real.sqrt (δ n)) - -(Real.sqrt (max y 0)) =
          Real.sqrt (max y 0) - (Real.sqrt (max y 0 + δ n) - Real.sqrt (δ n)) := by ring
      rw [heq]
      have hlo : Real.sqrt (max y 0) ≤ Real.sqrt (max y 0 + δ n) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (hδ_pos n).le)
      have hhi : Real.sqrt (max y 0 + δ n) ≤ Real.sqrt (max y 0) + Real.sqrt (δ n) := by
        have h1 : 0 ≤ Real.sqrt (max y 0) := Real.sqrt_nonneg _
        have h2 : 0 ≤ Real.sqrt (δ n) := Real.sqrt_nonneg _
        have hsq : Real.sqrt (max y 0 + δ n) ^ 2 ≤ (Real.sqrt (max y 0) + Real.sqrt (δ n)) ^ 2 := by
          rw [Real.sq_sqrt (add_nonneg (le_max_right y 0) (hδ_pos n).le), add_sq,
            Real.sq_sqrt (le_max_right y 0), Real.sq_sqrt (hδ_pos n).le]
          linarith [mul_nonneg h1 h2]
        nlinarith [Real.sqrt_nonneg (max y 0 + δ n)]
      rw [abs_le]
      constructor <;> linarith
    exact existsUnique_semilinearMildSolution_of_dissipative_approx S hT hf_cont hfn_cont
      hfn_lip hfn_diss hε_tendsto hfn_unif x

/-- **Sharpness of `norm_duhamel_le_exp_neg`**: on `H = ℝ`, the shifted contraction semigroup
`S(t) x = Real.exp (-lam * t) * x` (`lam ≥ 0`) with zero forcing satisfies `⟪A z, z⟫ = -lam ‖z‖²`
and achieves exact equality `‖u(t)‖ = Real.exp (-lam * t) * ‖x‖` for every `t ≥ 0`. -/
theorem shifted_decay_sharpness_witness {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let hb : (StronglyContinuousSemigroup.id ℝ).HasGrowthBound lam 1 :=
      (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℝ)).mono_omega hlam
    let S : ContractionSemigroup ℝ :=
      (StronglyContinuousSemigroup.id ℝ).expShiftContraction lam hb
    (∀ z : S.toStronglyContinuousSemigroup.generator.domain,
      ⟪S.toStronglyContinuousSemigroup.generator z, (z : ℝ)⟫_ℝ ≤ -lam * ‖(z : ℝ)‖ ^ 2) ∧
      ‖S.toStronglyContinuousSemigroup.duhamelFlow 0 x t‖ = Real.exp (-lam * t) * ‖x‖ := by
  intro hb S
  have hS_eq : S.toStronglyContinuousSemigroup = (StronglyContinuousSemigroup.id ℝ).expShift lam :=
    StronglyContinuousSemigroup.expShiftContraction_toStronglyContinuousSemigroup _ lam hb
  refine ⟨fun z ↦ ?_, ?_⟩
  · have hgen : S.toStronglyContinuousSemigroup.generator =
        LinearPMap.subScalar (StronglyContinuousSemigroup.id ℝ).generator lam := by
      rw [hS_eq, StronglyContinuousSemigroup.generator_expShift]
    let x0 : ℝ := z
    have hz_id : x0 ∈ (StronglyContinuousSemigroup.id ℝ).generator.domain := by
      have hz : x0 ∈ S.toStronglyContinuousSemigroup.generator.domain := z.property
      rw [hgen, LinearPMap.subScalar_domain] at hz
      exact hz
    have hgen_z : S.toStronglyContinuousSemigroup.generator z = -lam • x0 := by
      have hx0_sub : x0 ∈ (LinearPMap.subScalar (StronglyContinuousSemigroup.id ℝ).generator
          lam).domain := by
        rw [LinearPMap.subScalar_domain]
        exact hz_id
      rw [LinearPMap.congr_fun hgen z.property hx0_sub, LinearPMap.subScalar_apply]
      have hid0 : (StronglyContinuousSemigroup.id ℝ).generator ⟨x0, hz_id⟩ = 0 :=
        LinearPMap.congr_fun StronglyContinuousSemigroup.id_generator_eq_zero hz_id trivial
      rw [hid0, zero_sub, neg_smul]
    change ⟪S.toStronglyContinuousSemigroup.generator z, x0⟫_ℝ ≤ -lam * ‖x0‖ ^ 2
    rw [hgen_z, real_inner_smul_left, real_inner_self_eq_norm_sq, neg_mul]
  · rw [StronglyContinuousSemigroup.duhamel_zero_forcing, hS_eq,
      StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ lam t ht,
      StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply,
      ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      neg_mul]

end Witnesses

end SemilinearEvolution

end
