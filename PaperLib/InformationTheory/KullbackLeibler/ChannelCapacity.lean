module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Kernel.RadonNikodym

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Markov Channel Mutual Information and Topsøe's Saddle-Point Theorem

This module develops the mutual information $I(\mu, \kappa) = I(\mu \otimes_m \kappa)$ of an input
measure $\mu$ transmitted across a Markov kernel $\kappa : \alpha \leadsto \beta$, the
Kemperman–Golden variational identity and dual capacity upper bound, the exact two-point mixture
identity and concavity of $\mu \mapsto I(\mu, \kappa)$, and Topsøe's saddle-point inequality with
its capacity-achieving output uniqueness, minimax radius equality, and Kuhn–Tucker optimality
characterization.

## Main declarations

* `PaperLib.InformationTheory.channelMutualInfo`,
  `PaperLib.InformationTheory.channelMutualInfo_def`: mutual information
  $I(\mu, \kappa) = I(\mu \otimes_m \kappa)$ of an input measure $\mu$ and channel
  kernel $\kappa$.
* `InformationTheory.channelMutualInfo_zero_left`,
  `InformationTheory.channelMutualInfo_zero_right`, `InformationTheory.channelMutualInfo_dirac`,
  `InformationTheory.channelMutualInfo_const`,
  `InformationTheory.channelMutualInfo_eq_klDiv_compProd_prod`,
  `InformationTheory.channelMutualInfo_eq_zero_iff`: vanishing on zero, Dirac, and constant-kernel
  inputs, semi-direct product KL representation, and independence characterization.
* `InformationTheory.channelMutualInfo_add_klDiv_comp`,
  `InformationTheory.channelMutualInfo_eq_lintegral_klDiv`,
  `InformationTheory.channelMutualInfo_eq_zero_iff_ae_eq`,
  `InformationTheory.channelMutualInfo_le_lintegral_klDiv`,
  `InformationTheory.channelMutualInfo_eq_iInf_lintegral_klDiv`,
  `InformationTheory.channelMutualInfo_add_klDiv_comp_le_of_ae_klDiv_le`,
  `InformationTheory.channelMutualInfo_le_of_ae_klDiv_le`: Kemperman–Golden variational identity,
  conditional KL integral representation, variational center-of-gravity infimum, and dual capacity
  upper bounds.
* `InformationTheory.channelMutualInfo_smul_add_smul_eq`,
  `InformationTheory.le_channelMutualInfo_smul_add_smul`: exact two-point convex mixture identity
  and concavity of channel mutual information in the input distribution.
* `InformationTheory.klDiv_comp_add_channelMutualInfo_le`,
  `InformationTheory.toReal_klDiv_comp_le_sub_channelMutualInfo`,
  `InformationTheory.klDiv_comp_add_channelMutualInfo_le_of_forall`,
  `InformationTheory.toReal_klDiv_comp_le_sub_channelMutualInfo_of_forall`: Topsøe's saddle-point
  (Golden) inequality over convex sets of input probability measures and unconstrained priors.
* `InformationTheory.eq_comp_of_achieves_capacity`,
  `InformationTheory.eq_comp_of_achieves_capacity_of_forall`,
  `InformationTheory.klDiv_apply_le_channelMutualInfo`,
  `InformationTheory.klDiv_apply_le_channelMutualInfo_of_forall`,
  `InformationTheory.iSup_klDiv_apply_eq_channelMutualInfo`,
  `InformationTheory.iInf_iSup_klDiv_eq_channelMutualInfo`,
  `InformationTheory.ae_klDiv_apply_eq_channelMutualInfo`,
  `InformationTheory.ae_klDiv_apply_eq_channelMutualInfo_of_ae_dirac_mem`,
  `InformationTheory.ae_klDiv_apply_eq_channelMutualInfo_of_forall`,
  `InformationTheory.achieves_capacity_iff_klDiv_le_and_ae_eq`: uniqueness of the
  capacity-achieving output distribution, minimax divergence radius identity, and pointwise /
  almost-everywhere Kuhn–Tucker optimality conditions.
* `InformationTheory.uniformBoolMeasure_eq_smul_dirac`,
  `InformationTheory.klDiv_dirac_uniformBoolMeasure`,
  `InformationTheory.channelMutualInfo_uniformBoolMeasure_id`,
  `InformationTheory.channelMutualInfo_id_le_uniformBoolMeasure`,
  `InformationTheory.noiselessBool_topsoe_sharp_witness`,
  `InformationTheory.exists_topsoe_strict_lt_witness`: sharpness and strict-slack witnesses on
  `Bool` and `Fin 3 → Bool`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Markov channel mutual information -/

section ChannelMutualInfo

open _root_.InformationTheory (mutualInfo)

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **Markov channel mutual information** $I(\mu, \kappa)$ of an input measure $\mu$ on $\alpha$
transmitted across a kernel $\kappa : \alpha \leadsto \beta$, defined as the mutual information
$I(\mu \otimes_m \kappa)$ of their semi-direct product measure on $\alpha \times \beta$. -/
noncomputable def channelMutualInfo (μ : Measure α) (κ : Kernel α β) : ℝ≥0∞ :=
  mutualInfo (μ ⊗ₘ κ)

/-- Definitional unfolding of `channelMutualInfo` as `mutualInfo (μ ⊗ₘ κ)`. -/
theorem channelMutualInfo_def (μ : Measure α) (κ : Kernel α β) :
    channelMutualInfo μ κ = mutualInfo (μ ⊗ₘ κ) := by
  rfl

end ChannelMutualInfo

end PaperLib.InformationTheory

namespace InformationTheory

open PaperLib.InformationTheory (channelMutualInfo channelMutualInfo_def)

section ChannelMutualInfo

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Channel mutual information vanishes when the input measure is zero. -/
@[simp, grind =]
theorem channelMutualInfo_zero_left (κ : Kernel α β) :
    channelMutualInfo (0 : Measure α) κ = 0 := by
  rw [channelMutualInfo_def, Measure.compProd_zero_left, mutualInfo_zero]

/-- Channel mutual information vanishes when the channel kernel is zero. -/
@[simp, grind =]
theorem channelMutualInfo_zero_right (μ : Measure α) :
    channelMutualInfo μ (0 : Kernel α β) = 0 := by
  rw [channelMutualInfo_def, Measure.compProd_zero_right, mutualInfo_zero]

private lemma dirac_compProd_eq_prod (a : α) (κ : Kernel α β) [IsMarkovKernel κ] :
    Measure.dirac a ⊗ₘ κ = (Measure.dirac a).prod (κ a) := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.compProd_apply_prod hs ht, ← lintegral_indicator hs,
    lintegral_dirac' a ((Kernel.measurable_coe κ ht).indicator hs),
    Measure.dirac_apply' a hs]
  by_cases ha : a ∈ s <;> simp [ha]

/-- Deterministic (Dirac) input measures carry zero mutual information across any Markov kernel. -/
@[simp, grind =]
theorem channelMutualInfo_dirac (a : α) (κ : Kernel α β) [IsMarkovKernel κ] :
    channelMutualInfo (Measure.dirac a) κ = 0 := by
  rw [channelMutualInfo_def, dirac_compProd_eq_prod, mutualInfo_prod]

/-- Constant probability kernels carry zero mutual information for any input probability measure. -/
@[simp, grind =]
theorem channelMutualInfo_const (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    channelMutualInfo μ (Kernel.const α ν) = 0 := by
  rw [channelMutualInfo_def, Measure.compProd_const, mutualInfo_prod]

/-- For an input probability measure $\mu$ and a Markov kernel $\kappa$, the channel mutual
information equals the relative entropy $D(\mu \otimes_m \kappa \Vert \mu \otimes (\kappa \circ_m
\mu))$ between the semi-direct product and the product of input and output laws. -/
theorem channelMutualInfo_eq_klDiv_compProd_prod (μ : Measure α) (κ : Kernel α β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    channelMutualInfo μ κ = klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) := by
  rw [channelMutualInfo_def, mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd]

/-- For an input probability measure $\mu$ and a Markov kernel $\kappa$, the channel mutual
information vanishes if and only if $\mu \otimes_m \kappa = \mu \otimes (\kappa \circ_m \mu)$. -/
theorem channelMutualInfo_eq_zero_iff {μ : Measure α} {κ : Kernel α β}
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    channelMutualInfo μ κ = 0 ↔ μ ⊗ₘ κ = μ.prod (κ ∘ₘ μ) := by
  rw [channelMutualInfo_eq_klDiv_compProd_prod, klDiv_eq_zero_iff]

end ChannelMutualInfo

/-! ### Kemperman–Golden variational identity and dual upper bound -/

section GoldenAndDual

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- **Kemperman–Golden variational identity** for Markov channels: for any input probability measure
$\mu$ on $\alpha$, Markov kernel $\kappa : \alpha \leadsto \beta$, and reference probability
measure $\nu$ on $\beta$,
$I(\mu, \kappa) + D(\kappa \circ_m \mu \Vert \nu) = \int^- x,\, D(\kappa(x) \Vert \nu)\,d\mu(x)$. -/
theorem channelMutualInfo_add_klDiv_comp (μ : Measure α) (κ : Kernel α β) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] [IsProbabilityMeasure ν] :
    channelMutualInfo μ κ + klDiv (κ ∘ₘ μ) ν = ∫⁻ x, klDiv (κ x) ν ∂μ := by
  have hgolden := klDiv_fst_prod_eq_mutualInfo_add (μ ⊗ₘ κ) ν
  rw [Measure.fst_compProd, Measure.snd_compProd, ← channelMutualInfo_def,
    ← Measure.compProd_const, TauCeti.klDiv_compProd_right] at hgolden
  simpa only [Kernel.const_apply] using hgolden.symm

/-- **Conditional relative-entropy representation** of channel mutual information:
$I(\mu, \kappa) = \int^- x,\, D(\kappa(x) \Vert \kappa \circ_m \mu)\,d\mu(x)$. -/
theorem channelMutualInfo_eq_lintegral_klDiv (μ : Measure α) (κ : Kernel α β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    channelMutualInfo μ κ = ∫⁻ x, klDiv (κ x) (κ ∘ₘ μ) ∂μ := by
  simpa only [klDiv_self, add_zero] using channelMutualInfo_add_klDiv_comp μ κ (κ ∘ₘ μ)

/-- For an input probability measure $\mu$ and a Markov kernel $\kappa$, the channel mutual
information vanishes if and only if $\kappa(x) = \kappa \circ_m \mu$ for $\mu$-almost every $x$. -/
theorem channelMutualInfo_eq_zero_iff_ae_eq {μ : Measure α} {κ : Kernel α β}
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    channelMutualInfo μ κ = 0 ↔ ∀ᵐ x ∂μ, κ x = κ ∘ₘ μ := by
  have hmeas : Measurable fun x ↦ klDiv (κ x) (κ ∘ₘ μ) := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv κ (Kernel.const α (κ ∘ₘ μ))
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_eq_zero_iff hmeas]
  refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.zero_apply, klDiv_eq_zero_iff]

/-- **Dual upper bound** at a fixed output reference probability measure $\nu$:
$I(\mu, \kappa) \le \int^- x,\, D(\kappa(x) \Vert \nu)\,d\mu(x)$. -/
theorem channelMutualInfo_le_lintegral_klDiv (μ : Measure α) (κ : Kernel α β) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] [IsProbabilityMeasure ν] :
    channelMutualInfo μ κ ≤ ∫⁻ x, klDiv (κ x) ν ∂μ := by
  rw [← channelMutualInfo_add_klDiv_comp]
  exact le_self_add

/-- **Variational center-of-gravity representation** of channel mutual information:
$I(\mu, \kappa) = \inf_{\nu} \int^- x,\, D(\kappa(x) \Vert \nu)\,d\mu(x)$ over all probability
measures $\nu$ on $\beta$. -/
theorem channelMutualInfo_eq_iInf_lintegral_klDiv (μ : Measure α) (κ : Kernel α β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    channelMutualInfo μ κ =
      ⨅ (ν : Measure β) (_ : IsProbabilityMeasure ν), ∫⁻ x, klDiv (κ x) ν ∂μ := by
  refine le_antisymm (le_iInf₂ fun ν _ ↦ channelMutualInfo_le_lintegral_klDiv μ κ ν) ?_
  refine iInf₂_le_of_le (κ ∘ₘ μ) inferInstance ?_
  rw [channelMutualInfo_eq_lintegral_klDiv]

/-- **Strengthened Kemperman dual bound**: if $D(\kappa(x) \Vert \nu) \le c$ for $\mu$-almost every
$x$, then $I(\mu, \kappa) + D(\kappa \circ_m \mu \Vert \nu) \le c$. -/
theorem channelMutualInfo_add_klDiv_comp_le_of_ae_klDiv_le {μ : Measure α} {κ : Kernel α β}
    {ν : Measure β} [IsProbabilityMeasure μ] [IsMarkovKernel κ] [IsProbabilityMeasure ν]
    {c : ℝ≥0∞} (h : ∀ᵐ x ∂μ, klDiv (κ x) ν ≤ c) :
    channelMutualInfo μ κ + klDiv (κ ∘ₘ μ) ν ≤ c := by
  rw [channelMutualInfo_add_klDiv_comp μ κ ν]
  calc ∫⁻ x, klDiv (κ x) ν ∂μ
      ≤ ∫⁻ _, c ∂μ := lintegral_mono_ae h
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

/-- **Kemperman dual capacity bound**: if $D(\kappa(x) \Vert \nu) \le c$ for $\mu$-almost every $x$
with respect to a probability measure $\nu$ on $\beta$, then $I(\mu, \kappa) \le c$. -/
theorem channelMutualInfo_le_of_ae_klDiv_le {μ : Measure α} {κ : Kernel α β} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] [IsProbabilityMeasure ν]
    {c : ℝ≥0∞} (h : ∀ᵐ x ∂μ, klDiv (κ x) ν ≤ c) :
    channelMutualInfo μ κ ≤ c :=
  le_self_add.trans (channelMutualInfo_add_klDiv_comp_le_of_ae_klDiv_le h)

end GoldenAndDual

/-! ### Exact two-point mixture identity and concavity in the input law -/

section MixtureConcavity

private lemma isProbabilityMeasure_ennreal_smul_add {α : Type*} [MeasurableSpace α]
    (μ₀ μ₁ : Measure α) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {a b : ℝ≥0} (hab : a + b = 1) :
    IsProbabilityMeasure ((a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁) where
  measure_univ := by
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.coe_add, hab, ENNReal.coe_one]

private lemma comp_ennreal_smul_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (μ₀ μ₁ : Measure α) (a b : ℝ≥0∞) :
    κ ∘ₘ (a • μ₀ + b • μ₁) = a • (κ ∘ₘ μ₀) + b • (κ ∘ₘ μ₁) := by
  rw [Measure.comp_add, Measure.comp_smul, Measure.comp_smul]

private lemma comp_dirac_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (a : α) : κ ∘ₘ Measure.dirac a = κ a := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, lintegral_dirac' a (Kernel.measurable_coe κ hs)]

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- **Exact two-point mixture identity** for channel mutual information: for probability measures
$\mu_0, \mu_1$ on $\alpha$, weights $a, b \in \mathbb{R}_{\ge 0}$ with $a + b = 1$, and a Markov
kernel $\kappa : \alpha \leadsto \beta$, setting $\mu_{\mathrm{mix}} = a \mu_0 + b \mu_1$ gives
$I(\mu_{\mathrm{mix}}, \kappa) = a \bigl(I(\mu_0, \kappa) + D(\kappa \circ_m \mu_0 \Vert \kappa
\circ_m \mu_{\mathrm{mix}})\bigr) + b \bigl(I(\mu_1, \kappa) + D(\kappa \circ_m \mu_1 \Vert \kappa
\circ_m \mu_{\mathrm{mix}})\bigr)$. -/
theorem channelMutualInfo_smul_add_smul_eq (μ₀ μ₁ : Measure α) (κ : Kernel α β)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] [IsMarkovKernel κ]
    {a b : ℝ≥0} (hab : a + b = 1) :
    channelMutualInfo ((a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁) κ =
      (a : ℝ≥0∞) * (channelMutualInfo μ₀ κ +
          klDiv (κ ∘ₘ μ₀) (κ ∘ₘ ((a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁))) +
        (b : ℝ≥0∞) * (channelMutualInfo μ₁ κ +
          klDiv (κ ∘ₘ μ₁) (κ ∘ₘ ((a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁))) := by
  let μ_mix : Measure α := (a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁
  have : IsProbabilityMeasure μ_mix := isProbabilityMeasure_ennreal_smul_add μ₀ μ₁ hab
  let ν_mix : Measure β := κ ∘ₘ μ_mix
  rw [channelMutualInfo_eq_lintegral_klDiv μ_mix κ,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul,
    ← channelMutualInfo_add_klDiv_comp μ₀ κ ν_mix,
    ← channelMutualInfo_add_klDiv_comp μ₁ κ ν_mix]

/-- **Concavity of channel mutual information in the input law**: for probability measures
$\mu_0, \mu_1$ on $\alpha$, weights $a, b \in \mathbb{R}_{\ge 0}$ with $a + b = 1$, and a Markov
kernel $\kappa : \alpha \leadsto \beta$,
$a\,I(\mu_0, \kappa) + b\,I(\mu_1, \kappa) \le I(a \mu_0 + b \mu_1, \kappa)$. -/
theorem le_channelMutualInfo_smul_add_smul (μ₀ μ₁ : Measure α) (κ : Kernel α β)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] [IsMarkovKernel κ]
    {a b : ℝ≥0} (hab : a + b = 1) :
    (a : ℝ≥0∞) * channelMutualInfo μ₀ κ + (b : ℝ≥0∞) * channelMutualInfo μ₁ κ ≤
      channelMutualInfo ((a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁) κ := by
  rw [channelMutualInfo_smul_add_smul_eq μ₀ μ₁ κ hab]
  gcongr <;> exact le_self_add

end MixtureConcavity

/-! ### Topsøe's saddle-point inequality, output uniqueness, and KKT optimality -/

section TopsoeSaddlePoint

private lemma binaryKL_lower_of_mul {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    p * (-Real.log t) + (1 - p) * Real.log (1 - p) ≤
      p * Real.log (p / (t * p)) + (1 - p) * Real.log ((1 - p) / (1 - t * p)) := by
  have hlog1 : p * Real.log (p / (t * p)) = p * (-Real.log t) := by
    rw [mul_comm t p, div_mul_eq_div_div, div_self hp0.ne', one_div, Real.log_inv]
  rw [hlog1]
  rcases hp1.eq_or_lt with rfl | hp_lt1
  · simp
  · have h1mp : 0 < 1 - p := sub_pos.2 hp_lt1
    have htp_pos : 0 < t * p := mul_pos ht0 hp0
    have h1mtp : 0 < 1 - t * p := by linarith [mul_le_of_le_one_right ht0.le hp1]
    have hdiv_ge : 1 - p ≤ (1 - p) / (1 - t * p) := by
      rw [le_div_iff₀ h1mtp]
      exact mul_le_of_le_one_right h1mp.le (by linarith)
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log h1mp hdiv_ge) h1mp.le) _

private lemma ac_of_klDiv_mixture_le {β : Type*} [MeasurableSpace β]
    {P Q : Measure β} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      klDiv P ((Real.toNNReal (1 - t) : ℝ≥0∞) • Q + (Real.toNNReal t : ℝ≥0∞) • P) ≤ C) :
    P ≪ Q := by
  refine Measure.AbsolutelyContinuous.mk fun E hE hQE ↦ ?_
  by_contra hPE_ne
  let p : ℝ := P.real E
  have hp0 : 0 < p := ENNReal.toReal_pos hPE_ne (measure_ne_top P E)
  have hp1 : p ≤ 1 := measureReal_le_one
  let K : ℝ := max 1 ((C.toReal - (1 - p) * Real.log (1 - p) + 1) / p)
  let t : ℝ := Real.exp (-K)
  have hK1 : 1 ≤ K := le_max_left _ _
  have ht0 : 0 < t := Real.exp_pos (-K)
  have ht1 : t < 1 := Real.exp_lt_one_iff.2 (by linarith)
  let a : ℝ≥0 := Real.toNNReal (1 - t)
  let b : ℝ≥0 := Real.toNNReal t
  have ha_real : (a : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht1.le)
  have hb_real : (b : ℝ) = t := Real.coe_toNNReal _ ht0.le
  have hab : a + b = 1 := by
    ext
    simp only [NNReal.coe_add, ha_real, hb_real, NNReal.coe_one, sub_add_cancel]
  let Q_t : Measure β := (a : ℝ≥0∞) • Q + (b : ℝ≥0∞) • P
  have : IsProbabilityMeasure Q_t := isProbabilityMeasure_ennreal_smul_add Q P hab
  have hQtE : Q_t.real E = t * p := by
    have hb_coe : (b : ℝ≥0∞) = ENNReal.ofReal t := rfl
    rw [Measure.real_def, add_apply, smul_apply, smul_apply,
      hQE, smul_zero, zero_add, smul_eq_mul, hb_coe,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0.le, ← Measure.real_def]
  have hq0 : 0 < Q_t.real E := by
    rw [hQtE]
    exact mul_pos ht0 hp0
  have hq1 : Q_t.real E < 1 := by
    rw [hQtE]
    exact (mul_le_of_le_one_right ht0.le hp1).trans_lt ht1
  have hbin : binaryKL ⟨P.real E, by simp⟩ ⟨Q_t.real E, by simp⟩ ≤ C :=
    (binaryKL_measureReal_le_klDiv P Q_t hE).trans (hbound t ⟨ht0, ht1⟩)
  rw [binaryKL_of_pos_of_lt_one ⟨P.real E, by simp⟩ hq0 hq1] at hbin
  have hreal_le : p * Real.log (p / (t * p)) + (1 - p) * Real.log ((1 - p) / (1 - t * p)) ≤
      C.toReal := by
    have h' := (ENNReal.ofReal_le_iff_le_toReal hC).1 hbin
    simpa only [hQtE, p] using h'
  have hlow := binaryKL_lower_of_mul hp0 hp1 ht0 ht1
  have hlogt : -Real.log t = K := by
    simp only [t, Real.log_exp, neg_neg]
  have hK_ge : (C.toReal - (1 - p) * Real.log (1 - p) + 1) / p ≤ K := le_max_right _ _
  have hpK : C.toReal - (1 - p) * Real.log (1 - p) + 1 ≤ p * K := by
    have hmul := (div_le_iff₀ hp0).1 hK_ge
    rwa [mul_comm K p] at hmul
  rw [hlogt] at hlow
  linarith

private lemma klDiv_mixture_eq_lintegral {β : Type*} [MeasurableSpace β]
    {P Q : Measure β} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hac : P ≪ Q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    klDiv P ((Real.toNNReal (1 - t) : ℝ≥0∞) • Q + (Real.toNNReal t : ℝ≥0∞) • P) =
      ∫⁻ y, ENNReal.ofReal
        ((1 - t + t * (P.rnDeriv Q y).toReal) *
          klFun ((P.rnDeriv Q y).toReal / (1 - t + t * (P.rnDeriv Q y).toReal))) ∂Q := by
  let a : ℝ≥0 := Real.toNNReal (1 - t)
  let b : ℝ≥0 := Real.toNNReal t
  have ha_pos : 0 < 1 - t := sub_pos.2 ht1
  have ha_real : (a : ℝ) = 1 - t := Real.coe_toNNReal _ ha_pos.le
  have hb_real : (b : ℝ) = t := Real.coe_toNNReal _ ht0.le
  have hab : a + b = 1 := by
    ext
    simp only [NNReal.coe_add, ha_real, hb_real, NNReal.coe_one, sub_add_cancel]
  have hb_ne : (b : ℝ≥0∞) ≠ 0 := by
    rw [ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero, hb_real]
    exact ht0.ne'
  let Q_t : Measure β := (a : ℝ≥0∞) • Q + (b : ℝ≥0∞) • P
  have : IsProbabilityMeasure Q_t := isProbabilityMeasure_ennreal_smul_add Q P hab
  have hPQt : P ≪ Q_t :=
    (Measure.absolutelyContinuous_smul hb_ne).trans
      (Measure.absolutelyContinuous_of_le fun s ↦ le_add_self)
  let g : β → ℝ≥0∞ := fun y ↦ (a : ℝ≥0∞) + (b : ℝ≥0∞) * P.rnDeriv Q y
  have hg_meas : Measurable g := by fun_prop
  have hQt_wd : Q_t = Q.withDensity g := by
    ext s hs
    rw [withDensity_apply _ hs, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    calc (a : ℝ≥0∞) * Q s + (b : ℝ≥0∞) * P s
        = (∫⁻ _ in s, (a : ℝ≥0∞) ∂Q) + (b : ℝ≥0∞) * ∫⁻ y in s, P.rnDeriv Q y ∂Q := by
          rw [setLIntegral_const, Measure.setLIntegral_rnDeriv hac]
      _ = (∫⁻ _ in s, (a : ℝ≥0∞) ∂Q) + ∫⁻ y in s, (b : ℝ≥0∞) * P.rnDeriv Q y ∂Q := by
          rw [lintegral_const_mul _ (P.measurable_rnDeriv Q)]
      _ = ∫⁻ y in s, g y ∂Q := (lintegral_add_left measurable_const _).symm
  let f : β → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (klFun (P.rnDeriv Q_t y).toReal)
  have hf_meas : Measurable f := by fun_prop
  rw [klDiv_eq_lintegral_klFun_of_ac hPQt]
  change ∫⁻ y, f y ∂Q_t = _
  rw [hQt_wd, lintegral_withDensity_eq_lintegral_mul Q hg_meas hf_meas]
  refine lintegral_congr_ae ?_
  have hrn_wd : ∀ᵐ y ∂Q, Q_t.rnDeriv Q y = g y := by
    rw [hQt_wd]
    exact Q.rnDeriv_withDensity hg_meas
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := Q) hPQt, hrn_wd,
    Measure.rnDeriv_lt_top P Q] with y hchain hg_eq hrn_lt
  simp only [Pi.mul_apply, f] at hchain ⊢
  let r : ℝ := (P.rnDeriv Q y).toReal
  have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
  have hd_pos : 0 < 1 - t + t * r := add_pos_of_pos_of_nonneg ha_pos (mul_nonneg ht0.le hr_nonneg)
  have hg_lt : g y ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top hrn_lt.ne⟩
  have hg_toReal : (g y).toReal = 1 - t + t * r := by
    rw [ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hrn_lt.ne),
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, ha_real, hb_real]
  have hprod_real : (P.rnDeriv Q_t y).toReal * (1 - t + t * r) = r := by
    have h1 := congrArg ENNReal.toReal (hg_eq ▸ hchain)
    rwa [ENNReal.toReal_mul, hg_toReal] at h1
  have hquot : (P.rnDeriv Q_t y).toReal = r / (1 - t + t * r) :=
    (eq_div_iff hd_pos.ne').2 hprod_real
  have hg_ofReal : g y = ENNReal.ofReal (1 - t + t * r) := by
    rw [← hg_toReal, ENNReal.ofReal_toReal hg_lt]
  rw [hg_ofReal, hquot, ← ENNReal.ofReal_mul hd_pos.le]

private lemma tendsto_perspective_klFun (u : ℝ) :
    Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((1 - ((n : ℝ) + 2)⁻¹ + ((n : ℝ) + 2)⁻¹ * u) *
        klFun (u / (1 - ((n : ℝ) + 2)⁻¹ + ((n : ℝ) + 2)⁻¹ * u))))
      atTop (nhds (ENNReal.ofReal (klFun u))) := by
  have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hd : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹ + ((n : ℝ) + 2)⁻¹ * u) atTop (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub ht0).add
      (ht0.mul (tendsto_const_nhds (x := u)))
    simpa only [sub_zero, zero_mul, add_zero] using h1
  have hq : Tendsto (fun n : ℕ ↦ u / (1 - ((n : ℝ) + 2)⁻¹ + ((n : ℝ) + 2)⁻¹ * u))
      atTop (nhds u) := by
    have h1 := (tendsto_const_nhds (x := u)).mul (hd.inv₀ one_ne_zero)
    simp_rw [← div_eq_mul_inv, div_one] at h1
    exact h1
  have hkl : Tendsto (fun n : ℕ ↦
      klFun (u / (1 - ((n : ℝ) + 2)⁻¹ + ((n : ℝ) + 2)⁻¹ * u))) atTop (nhds (klFun u)) :=
    (continuous_klFun.tendsto u).comp hq
  have hmul : Tendsto (fun n : ℕ ↦
      (1 - ((n : ℝ) + 2)⁻¹ + ((n : ℝ) + 2)⁻¹ * u) *
        klFun (u / (1 - ((n : ℝ) + 2)⁻¹ + ((n : ℝ) + 2)⁻¹ * u)))
      atTop (nhds (klFun u)) := by
    have h1 := hd.mul hkl
    simpa only [one_mul] using h1
  exact (ENNReal.continuous_ofReal.tendsto (klFun u)).comp hmul

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- **Topsøe's saddle-point (Golden) inequality** over a convex set of input probability measures:
if $S$ is closed under two-point convex combinations of probability measures and $\mu_* \in S$
maximizes $I(\cdot, \kappa)$ over all probability measures in $S$, then for every probability
measure $\mu \in S$,
$D(\kappa \circ_m \mu \Vert \kappa \circ_m \mu_*) + I(\mu, \kappa) \le I(\mu_*, \kappa)$. -/
theorem klDiv_comp_add_channelMutualInfo_le {κ : Kernel α β} [IsMarkovKernel κ]
    {S : Set (Measure α)}
    (hS_conv : ∀ ⦃μ₀ μ₁ : Measure α⦄, μ₀ ∈ S → μ₁ ∈ S →
      IsProbabilityMeasure μ₀ → IsProbabilityMeasure μ₁ →
      ∀ ⦃a b : ℝ≥0⦄, a + b = 1 → (a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁ ∈ S)
    {μ_star : Measure α} [IsProbabilityMeasure μ_star] (hμ_star : μ_star ∈ S)
    (hmax : ∀ ν ∈ S, IsProbabilityMeasure ν →
      channelMutualInfo ν κ ≤ channelMutualInfo μ_star κ)
    {μ : Measure α} [IsProbabilityMeasure μ] (hμ : μ ∈ S) :
    klDiv (κ ∘ₘ μ) (κ ∘ₘ μ_star) + channelMutualInfo μ κ ≤ channelMutualInfo μ_star κ := by
  by_cases hfin : channelMutualInfo μ_star κ = ∞
  · rw [hfin]
    exact le_top
  have hμ_le : channelMutualInfo μ κ ≤ channelMutualInfo μ_star κ := hmax μ hμ inferInstance
  have hfin_μ : channelMutualInfo μ κ ≠ ∞ := ne_top_of_le_ne_top hfin hμ_le
  let P : Measure β := κ ∘ₘ μ
  let Q : Measure β := κ ∘ₘ μ_star
  let Δ : ℝ≥0∞ := channelMutualInfo μ_star κ - channelMutualInfo μ κ
  have hΔ_lt : Δ ≠ ∞ := ne_top_of_le_ne_top hfin tsub_le_self
  have hstep : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      klDiv P ((Real.toNNReal (1 - t) : ℝ≥0∞) • Q + (Real.toNNReal t : ℝ≥0∞) • P) ≤ Δ := by
    rintro t ⟨ht0, ht1⟩
    let a : ℝ≥0 := Real.toNNReal (1 - t)
    let b : ℝ≥0 := Real.toNNReal t
    have ha_real : (a : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht1.le)
    have hb_real : (b : ℝ) = t := Real.coe_toNNReal _ ht0.le
    have hab : a + b = 1 := by
      ext
      simp only [NNReal.coe_add, ha_real, hb_real, NNReal.coe_one, sub_add_cancel]
    have hb0 : (b : ℝ≥0∞) ≠ 0 := by
      rw [ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero, hb_real]
      exact ht0.ne'
    let μ_t : Measure α := (a : ℝ≥0∞) • μ_star + (b : ℝ≥0∞) • μ
    have hμ_t_prob : IsProbabilityMeasure μ_t :=
      isProbabilityMeasure_ennreal_smul_add μ_star μ hab
    have hμ_t_mem : μ_t ∈ S := hS_conv hμ_star hμ inferInstance inferInstance hab
    have hmix_le : channelMutualInfo μ_t κ ≤ channelMutualInfo μ_star κ :=
      hmax μ_t hμ_t_mem hμ_t_prob
    rw [channelMutualInfo_smul_add_smul_eq μ_star μ κ hab,
      comp_ennreal_smul_add κ μ_star μ] at hmix_le
    have hdrop : (a : ℝ≥0∞) * channelMutualInfo μ_star κ +
        (b : ℝ≥0∞) * (channelMutualInfo μ κ + klDiv P ((a : ℝ≥0∞) • Q + (b : ℝ≥0∞) • P)) ≤
        (a : ℝ≥0∞) * channelMutualInfo μ_star κ + (b : ℝ≥0∞) * channelMutualInfo μ_star κ := by
      have h1 : (a : ℝ≥0∞) * channelMutualInfo μ_star κ +
          (b : ℝ≥0∞) * (channelMutualInfo μ κ + klDiv P ((a : ℝ≥0∞) • Q + (b : ℝ≥0∞) • P)) ≤
          (a : ℝ≥0∞) * (channelMutualInfo μ_star κ + klDiv Q ((a : ℝ≥0∞) • Q + (b : ℝ≥0∞) • P)) +
            (b : ℝ≥0∞) * (channelMutualInfo μ κ + klDiv P ((a : ℝ≥0∞) • Q + (b : ℝ≥0∞) • P)) := by
        gcongr
        exact le_self_add
      refine h1.trans (hmix_le.trans_eq ?_)
      rw [← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
    have ha_fin : (a : ℝ≥0∞) * channelMutualInfo μ_star κ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
    have hb_mul_le := (ENNReal.add_le_add_iff_left ha_fin).1 hdrop
    have hsum_le : channelMutualInfo μ κ + klDiv P ((a : ℝ≥0∞) • Q + (b : ℝ≥0∞) • P) ≤
        channelMutualInfo μ_star κ :=
      (ENNReal.mul_le_mul_iff_right hb0 ENNReal.coe_ne_top).1 hb_mul_le
    have hsum_le' : klDiv P ((a : ℝ≥0∞) • Q + (b : ℝ≥0∞) • P) + channelMutualInfo μ κ ≤
        Δ + channelMutualInfo μ κ := by
      rwa [add_comm, tsub_add_cancel_of_le hμ_le]
    exact (ENNReal.add_le_add_iff_right hfin_μ).1 hsum_le'
  have hac : P ≪ Q := ac_of_klDiv_mixture_le hΔ_lt hstep
  let r : β → ℝ := fun y ↦ (P.rnDeriv Q y).toReal
  let F : ℕ → β → ℝ≥0∞ := fun n y ↦
    ENNReal.ofReal ((1 - ((n : ℝ) + 2)⁻¹ + ((n : ℝ) + 2)⁻¹ * r y) *
      klFun (r y / (1 - ((n : ℝ) + 2)⁻¹ + ((n : ℝ) + 2)⁻¹ * r y)))
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun _ ↦ by fun_prop
  have htn_mem : ∀ n : ℕ, ((n : ℝ) + 2)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨inv_pos.2 (zero_lt_one.trans hn2), inv_lt_one_of_one_lt₀ hn2⟩
  have hF_int : ∀ n : ℕ, ∫⁻ y, F n y ∂Q ≤ Δ := fun n ↦ by
    have h_eq := klDiv_mixture_eq_lintegral hac (htn_mem n).1 (htn_mem n).2
    rw [← h_eq]
    exact hstep _ (htn_mem n)
  have hkl_le_Δ : klDiv P Q ≤ Δ := by
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    have hlim : ∀ y : β, ENNReal.ofReal (klFun (r y)) = liminf (fun n ↦ F n y) atTop :=
      fun y ↦ (tendsto_perspective_klFun (r y)).liminf_eq.symm
    simp_rw [show (fun y ↦ ENNReal.ofReal (klFun (P.rnDeriv Q y).toReal)) =
      fun y ↦ liminf (fun n ↦ F n y) atTop from funext hlim]
    calc ∫⁻ y, liminf (fun n ↦ F n y) atTop ∂Q
        ≤ liminf (fun n ↦ ∫⁻ y, F n y ∂Q) atTop :=
          lintegral_liminf_le hF_meas
      _ ≤ liminf (fun _ : ℕ ↦ Δ) atTop :=
          liminf_le_liminf (Eventually.of_forall hF_int)
      _ = Δ := liminf_const Δ
  calc klDiv P Q + channelMutualInfo μ κ
      ≤ Δ + channelMutualInfo μ κ := by gcongr
    _ = channelMutualInfo μ_star κ := tsub_add_cancel_of_le hμ_le

/-- Real subtraction form of Topsøe's saddle-point inequality over a convex set $S$ when
$I(\mu_*, \kappa) < \infty$:
$D(\kappa \circ_m \mu \Vert \kappa \circ_m \mu_*) \le I(\mu_*, \kappa) - I(\mu, \kappa)$. -/
theorem toReal_klDiv_comp_le_sub_channelMutualInfo {κ : Kernel α β} [IsMarkovKernel κ]
    {S : Set (Measure α)}
    (hS_conv : ∀ ⦃μ₀ μ₁ : Measure α⦄, μ₀ ∈ S → μ₁ ∈ S →
      IsProbabilityMeasure μ₀ → IsProbabilityMeasure μ₁ →
      ∀ ⦃a b : ℝ≥0⦄, a + b = 1 → (a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁ ∈ S)
    {μ_star : Measure α} [IsProbabilityMeasure μ_star] (hμ_star : μ_star ∈ S)
    (hfin : channelMutualInfo μ_star κ ≠ ∞)
    (hmax : ∀ ν ∈ S, IsProbabilityMeasure ν →
      channelMutualInfo ν κ ≤ channelMutualInfo μ_star κ)
    {μ : Measure α} [IsProbabilityMeasure μ] (hμ : μ ∈ S) :
    (klDiv (κ ∘ₘ μ) (κ ∘ₘ μ_star)).toReal ≤
      (channelMutualInfo μ_star κ).toReal - (channelMutualInfo μ κ).toReal := by
  have hle := klDiv_comp_add_channelMutualInfo_le hS_conv hμ_star hmax hμ
  have hkl_fin : klDiv (κ ∘ₘ μ) (κ ∘ₘ μ_star) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (le_self_add.trans hle)
  have hμ_fin : channelMutualInfo μ κ ≠ ∞ :=
    ne_top_of_le_ne_top hfin (le_add_self.trans hle)
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_add hkl_fin hμ_fin] at hreal
  linarith

/-- Unconstrained Topsøe saddle-point inequality when $\mu_*$ maximizes $I(\cdot, \kappa)$ over all
probability measures on $\alpha$. -/
theorem klDiv_comp_add_channelMutualInfo_le_of_forall {κ : Kernel α β} [IsMarkovKernel κ]
    {μ_star : Measure α} [IsProbabilityMeasure μ_star]
    (hmax : ∀ ν : Measure α, IsProbabilityMeasure ν →
      channelMutualInfo ν κ ≤ channelMutualInfo μ_star κ)
    (μ : Measure α) [IsProbabilityMeasure μ] :
    klDiv (κ ∘ₘ μ) (κ ∘ₘ μ_star) + channelMutualInfo μ κ ≤ channelMutualInfo μ_star κ :=
  klDiv_comp_add_channelMutualInfo_le (S := Set.univ) (fun _ _ _ _ _ _ _ _ _ ↦ trivial) trivial
    (fun ν _ hν ↦ hmax ν hν) trivial

/-- Unconstrained real subtraction form of Topsøe's saddle-point inequality when
$I(\mu_*, \kappa) < \infty$. -/
theorem toReal_klDiv_comp_le_sub_channelMutualInfo_of_forall {κ : Kernel α β} [IsMarkovKernel κ]
    {μ_star : Measure α} [IsProbabilityMeasure μ_star]
    (hfin : channelMutualInfo μ_star κ ≠ ∞)
    (hmax : ∀ ν : Measure α, IsProbabilityMeasure ν →
      channelMutualInfo ν κ ≤ channelMutualInfo μ_star κ)
    (μ : Measure α) [IsProbabilityMeasure μ] :
    (klDiv (κ ∘ₘ μ) (κ ∘ₘ μ_star)).toReal ≤
      (channelMutualInfo μ_star κ).toReal - (channelMutualInfo μ κ).toReal :=
  toReal_klDiv_comp_le_sub_channelMutualInfo (S := Set.univ) (fun _ _ _ _ _ _ _ _ _ ↦ trivial)
    trivial hfin (fun ν _ hν ↦ hmax ν hν) trivial

/-- **Uniqueness of the capacity-achieving output distribution** on a convex set $S$: if
$\mu_1, \mu_2 \in S$ are probability measures achieving the same finite maximum of
$I(\cdot, \kappa)$ over probability measures in $S$, then $\kappa \circ_m \mu_1 =
\kappa \circ_m \mu_2$. -/
theorem eq_comp_of_achieves_capacity {κ : Kernel α β} [IsMarkovKernel κ]
    {S : Set (Measure α)}
    (hS_conv : ∀ ⦃μ₀ μ₁ : Measure α⦄, μ₀ ∈ S → μ₁ ∈ S →
      IsProbabilityMeasure μ₀ → IsProbabilityMeasure μ₁ →
      ∀ ⦃a b : ℝ≥0⦄, a + b = 1 → (a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁ ∈ S)
    {μ₁ μ₂ : Measure α} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : μ₁ ∈ S) (hμ₂ : μ₂ ∈ S) (hfin : channelMutualInfo μ₁ κ ≠ ∞)
    (hmax : ∀ ν ∈ S, IsProbabilityMeasure ν → channelMutualInfo ν κ ≤ channelMutualInfo μ₁ κ)
    (heq : channelMutualInfo μ₂ κ = channelMutualInfo μ₁ κ) :
    κ ∘ₘ μ₁ = κ ∘ₘ μ₂ := by
  have hle := klDiv_comp_add_channelMutualInfo_le hS_conv hμ₁ hmax hμ₂
  rw [heq] at hle
  nth_rw 2 [← zero_add (channelMutualInfo μ₁ κ)] at hle
  have hkl0 : klDiv (κ ∘ₘ μ₂) (κ ∘ₘ μ₁) = 0 :=
    nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_right hfin).1 hle)
  exact (klDiv_eq_zero_iff.1 hkl0).symm

/-- Unconstrained uniqueness of the capacity-achieving output distribution over all probability
measures on $\alpha$. -/
theorem eq_comp_of_achieves_capacity_of_forall {κ : Kernel α β} [IsMarkovKernel κ]
    {μ₁ μ₂ : Measure α} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hfin : channelMutualInfo μ₁ κ ≠ ∞)
    (hmax : ∀ ν : Measure α, IsProbabilityMeasure ν →
      channelMutualInfo ν κ ≤ channelMutualInfo μ₁ κ)
    (heq : channelMutualInfo μ₂ κ = channelMutualInfo μ₁ κ) :
    κ ∘ₘ μ₁ = κ ∘ₘ μ₂ :=
  eq_comp_of_achieves_capacity (S := Set.univ) (fun _ _ _ _ _ _ _ _ _ ↦ trivial) trivial trivial
    hfin (fun ν _ hν ↦ hmax ν hν) heq

/-- **Pointwise Kuhn–Tucker inequality**: if $\mu_* \in S$ maximizes $I(\cdot, \kappa)$ over
probability measures in $S$, then every point $x \in \alpha$ with $\delta_x \in S$ satisfies
$D(\kappa(x) \Vert \kappa \circ_m \mu_*) \le I(\mu_*, \kappa)$. -/
theorem klDiv_apply_le_channelMutualInfo {κ : Kernel α β} [IsMarkovKernel κ]
    {S : Set (Measure α)}
    (hS_conv : ∀ ⦃μ₀ μ₁ : Measure α⦄, μ₀ ∈ S → μ₁ ∈ S →
      IsProbabilityMeasure μ₀ → IsProbabilityMeasure μ₁ →
      ∀ ⦃a b : ℝ≥0⦄, a + b = 1 → (a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁ ∈ S)
    {μ_star : Measure α} [IsProbabilityMeasure μ_star] (hμ_star : μ_star ∈ S)
    (hmax : ∀ ν ∈ S, IsProbabilityMeasure ν →
      channelMutualInfo ν κ ≤ channelMutualInfo μ_star κ)
    {x : α} (hx : Measure.dirac x ∈ S) :
    klDiv (κ x) (κ ∘ₘ μ_star) ≤ channelMutualInfo μ_star κ := by
  have h := klDiv_comp_add_channelMutualInfo_le hS_conv hμ_star hmax hx
  simpa only [comp_dirac_eq, channelMutualInfo_dirac, add_zero] using h

/-- Unconstrained pointwise Kuhn–Tucker inequality: if $\mu_*$ maximizes $I(\cdot, \kappa)$ over
all probability measures on $\alpha$, then $D(\kappa(x) \Vert \kappa \circ_m \mu_*) \le
I(\mu_*, \kappa)$ for every $x \in \alpha$. -/
theorem klDiv_apply_le_channelMutualInfo_of_forall {κ : Kernel α β} [IsMarkovKernel κ]
    {μ_star : Measure α} [IsProbabilityMeasure μ_star]
    (hmax : ∀ ν : Measure α, IsProbabilityMeasure ν →
      channelMutualInfo ν κ ≤ channelMutualInfo μ_star κ)
    (x : α) :
    klDiv (κ x) (κ ∘ₘ μ_star) ≤ channelMutualInfo μ_star κ :=
  klDiv_apply_le_channelMutualInfo (S := Set.univ) (fun _ _ _ _ _ _ _ _ _ ↦ trivial) trivial
    (fun ν _ hν ↦ hmax ν hν) trivial

/-- **Divergence-radius equality**: for an unconstrained maximizer $\mu_*$ of $I(\cdot, \kappa)$,
the worst-case relative entropy $\sup_{x \in \alpha} D(\kappa(x) \Vert \kappa \circ_m \mu_*)$
equals $I(\mu_*, \kappa)$. -/
theorem iSup_klDiv_apply_eq_channelMutualInfo {κ : Kernel α β} [IsMarkovKernel κ]
    {μ_star : Measure α} [IsProbabilityMeasure μ_star]
    (hmax : ∀ ν : Measure α, IsProbabilityMeasure ν →
      channelMutualInfo ν κ ≤ channelMutualInfo μ_star κ) :
    (⨆ x : α, klDiv (κ x) (κ ∘ₘ μ_star)) = channelMutualInfo μ_star κ := by
  refine le_antisymm (iSup_le (klDiv_apply_le_channelMutualInfo_of_forall hmax)) ?_
  exact channelMutualInfo_le_of_ae_klDiv_le (ν := κ ∘ₘ μ_star)
    (Eventually.of_forall fun x ↦ le_iSup (fun y ↦ klDiv (κ y) (κ ∘ₘ μ_star)) x)

/-- **Kemperman–Topsøe minimax theorem** when capacity is achieved: if a probability measure $\mu_*$
maximizes $I(\cdot, \kappa)$ over all probability measures on $\alpha$, then the minimax relative
entropy radius $\inf_{\nu} \sup_{x \in \alpha} D(\kappa(x) \Vert \nu)$ equals $I(\mu_*, \kappa)$
and is attained at $\nu = \kappa \circ_m \mu_*$. -/
theorem iInf_iSup_klDiv_eq_channelMutualInfo {κ : Kernel α β} [IsMarkovKernel κ]
    {μ_star : Measure α} [IsProbabilityMeasure μ_star]
    (hmax : ∀ ν : Measure α, IsProbabilityMeasure ν →
      channelMutualInfo ν κ ≤ channelMutualInfo μ_star κ) :
    (⨅ (ν : Measure β) (_ : IsProbabilityMeasure ν), ⨆ x : α, klDiv (κ x) ν) =
      channelMutualInfo μ_star κ := by
  refine le_antisymm ?_ ?_
  · refine iInf₂_le_of_le (κ ∘ₘ μ_star) inferInstance ?_
    rw [iSup_klDiv_apply_eq_channelMutualInfo hmax]
  · refine le_iInf₂ fun ν _ ↦ ?_
    exact channelMutualInfo_le_of_ae_klDiv_le (ν := ν)
      (Eventually.of_forall fun x ↦ le_iSup (fun y ↦ klDiv (κ y) ν) x)

/-- **Almost-everywhere Kuhn–Tucker complementary slackness**: if $I(\mu_*, \kappa) < \infty$ and
$D(\kappa(x) \Vert \kappa \circ_m \mu_*) \le I(\mu_*, \kappa)$ for $\mu_*$-almost every $x$, then
$D(\kappa(x) \Vert \kappa \circ_m \mu_*) = I(\mu_*, \kappa)$ for $\mu_*$-almost every $x$. -/
theorem ae_klDiv_apply_eq_channelMutualInfo {κ : Kernel α β} [IsMarkovKernel κ]
    {μ_star : Measure α} [IsProbabilityMeasure μ_star]
    (hfin : channelMutualInfo μ_star κ ≠ ∞)
    (hle : ∀ᵐ x ∂μ_star, klDiv (κ x) (κ ∘ₘ μ_star) ≤ channelMutualInfo μ_star κ) :
    ∀ᵐ x ∂μ_star, klDiv (κ x) (κ ∘ₘ μ_star) = channelMutualInfo μ_star κ := by
  let c : ℝ≥0∞ := channelMutualInfo μ_star κ
  let f : α → ℝ≥0∞ := fun x ↦ klDiv (κ x) (κ ∘ₘ μ_star)
  have hf_meas : Measurable f := by
    simpa only [f, Kernel.const_apply] using
      Kernel.measurable_klDiv κ (Kernel.const α (κ ∘ₘ μ_star))
  have hint_eq : ∫⁻ x, f x ∂μ_star = c := (channelMutualInfo_eq_lintegral_klDiv μ_star κ).symm
  have hint_fin : ∫⁻ x, f x ∂μ_star ≠ ∞ := hint_eq.symm ▸ hfin
  have hsub_zero : ∫⁻ x, (c - f x) ∂μ_star = 0 := by
    rw [lintegral_sub hf_meas hint_fin hle, lintegral_const, measure_univ, mul_one, hint_eq,
      tsub_self]
  have hae_zero : ∀ᵐ x ∂μ_star, c - f x = 0 :=
    (lintegral_eq_zero_iff (measurable_const.sub hf_meas)).1 hsub_zero
  filter_upwards [hle, hae_zero] with x hx_le hx_sub
  exact le_antisymm hx_le (tsub_eq_zero_iff_le.1 hx_sub)

/-- Constrained complementary slackness: if $\mu_* \in S$ maximizes $I(\cdot, \kappa)$ over $S$ with
$I(\mu_*, \kappa) < \infty$ and $\delta_x \in S$ for $\mu_*$-almost every $x$, then
$D(\kappa(x) \Vert \kappa \circ_m \mu_*) = I(\mu_*, \kappa)$ for $\mu_*$-almost every $x$. -/
theorem ae_klDiv_apply_eq_channelMutualInfo_of_ae_dirac_mem {κ : Kernel α β} [IsMarkovKernel κ]
    {S : Set (Measure α)}
    (hS_conv : ∀ ⦃μ₀ μ₁ : Measure α⦄, μ₀ ∈ S → μ₁ ∈ S →
      IsProbabilityMeasure μ₀ → IsProbabilityMeasure μ₁ →
      ∀ ⦃a b : ℝ≥0⦄, a + b = 1 → (a : ℝ≥0∞) • μ₀ + (b : ℝ≥0∞) • μ₁ ∈ S)
    {μ_star : Measure α} [IsProbabilityMeasure μ_star] (hμ_star : μ_star ∈ S)
    (hfin : channelMutualInfo μ_star κ ≠ ∞)
    (hmax : ∀ ν ∈ S, IsProbabilityMeasure ν →
      channelMutualInfo ν κ ≤ channelMutualInfo μ_star κ)
    (hdirac : ∀ᵐ x ∂μ_star, Measure.dirac x ∈ S) :
    ∀ᵐ x ∂μ_star, klDiv (κ x) (κ ∘ₘ μ_star) = channelMutualInfo μ_star κ :=
  ae_klDiv_apply_eq_channelMutualInfo hfin
    (hdirac.mono fun _ hx ↦ klDiv_apply_le_channelMutualInfo hS_conv hμ_star hmax hx)

/-- Unconstrained complementary slackness: if $\mu_*$ maximizes $I(\cdot, \kappa)$ over all
probability measures on $\alpha$ with $I(\mu_*, \kappa) < \infty$, then
$D(\kappa(x) \Vert \kappa \circ_m \mu_*) = I(\mu_*, \kappa)$ for $\mu_*$-almost every $x$. -/
theorem ae_klDiv_apply_eq_channelMutualInfo_of_forall {κ : Kernel α β} [IsMarkovKernel κ]
    {μ_star : Measure α} [IsProbabilityMeasure μ_star]
    (hfin : channelMutualInfo μ_star κ ≠ ∞)
    (hmax : ∀ ν : Measure α, IsProbabilityMeasure ν →
      channelMutualInfo ν κ ≤ channelMutualInfo μ_star κ) :
    ∀ᵐ x ∂μ_star, klDiv (κ x) (κ ∘ₘ μ_star) = channelMutualInfo μ_star κ :=
  ae_klDiv_apply_eq_channelMutualInfo hfin
    (Eventually.of_forall (klDiv_apply_le_channelMutualInfo_of_forall hmax))

/-- **Necessary and sufficient Kuhn–Tucker optimality conditions** for unconstrained Markov channel
capacity: for a probability measure $\mu_*$ on $\alpha$ and a finite constant $c < \infty$, $\mu_*$
maximizes $I(\cdot, \kappa)$ over all probability measures on $\alpha$ with value $I(\mu_*, \kappa)
= c$ if and only if $D(\kappa(x) \Vert \kappa \circ_m \mu_*) \le c$ for all $x \in \alpha$ and
$D(\kappa(x) \Vert \kappa \circ_m \mu_*) = c$ for $\mu_*$-almost every $x \in \alpha$. -/
theorem achieves_capacity_iff_klDiv_le_and_ae_eq {κ : Kernel α β} [IsMarkovKernel κ]
    {μ_star : Measure α} [IsProbabilityMeasure μ_star] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    (channelMutualInfo μ_star κ = c ∧
        ∀ ν : Measure α, IsProbabilityMeasure ν → channelMutualInfo ν κ ≤ c) ↔
      (∀ x : α, klDiv (κ x) (κ ∘ₘ μ_star) ≤ c) ∧
        (∀ᵐ x ∂μ_star, klDiv (κ x) (κ ∘ₘ μ_star) = c) := by
  refine ⟨fun ⟨heq, hmax⟩ ↦ ?_, fun ⟨hle, hae⟩ ↦ ?_⟩
  · have hmax' : ∀ ν : Measure α, IsProbabilityMeasure ν →
        channelMutualInfo ν κ ≤ channelMutualInfo μ_star κ := by
      simpa only [heq] using hmax
    have hfin : channelMutualInfo μ_star κ ≠ ∞ := heq.symm ▸ hc
    refine ⟨fun x ↦ heq ▸ klDiv_apply_le_channelMutualInfo_of_forall hmax' x, ?_⟩
    simpa only [heq] using ae_klDiv_apply_eq_channelMutualInfo_of_forall hfin hmax'
  · refine ⟨?_, fun ν _ ↦ channelMutualInfo_le_of_ae_klDiv_le (Eventually.of_forall hle)⟩
    rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_congr_ae hae, lintegral_const,
      measure_univ, mul_one]

end TopsoeSaddlePoint

/-! ### Non-vacuity, sharpness, and strict-slack witnesses -/

section Witnesses

/-- `uniformBoolMeasure` equals `(2⁻¹ : ℝ≥0∞) • Measure.dirac true +
(2⁻¹ : ℝ≥0∞) • Measure.dirac false`. -/
theorem uniformBoolMeasure_eq_smul_dirac :
    uniformBoolMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := by
  ext s _
  rw [uniformBoolMeasure_def]
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, add_comm]
  norm_num

/-- The relative entropy from any point mass `Measure.dirac b` on `Bool` to `uniformBoolMeasure`
equals `ENNReal.ofReal (Real.log 2)`. -/
@[simp, grind =]
theorem klDiv_dirac_uniformBoolMeasure (b : Bool) :
    klDiv (Measure.dirac b) uniformBoolMeasure = ENNReal.ofReal (Real.log 2) := by
  have hne : ∀ x : Bool, uniformBoolMeasure {x} ≠ 0 := by
    intro x
    rw [uniformBoolMeasure_singleton]
    simp
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
  cases b <;>
    · simp only [Fintype.sum_bool, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _),
        uniformBoolMeasure_singleton, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
      norm_num

/-- Across the noiseless binary channel `Kernel.id` on `Bool`, `uniformBoolMeasure` achieves mutual
information `ENNReal.ofReal (Real.log 2)`. -/
@[simp, grind =]
theorem channelMutualInfo_uniformBoolMeasure_id :
    channelMutualInfo uniformBoolMeasure Kernel.id = ENNReal.ofReal (Real.log 2) := by
  rw [channelMutualInfo_def, Measure.compProd_id]
  have hdiag : uniformBoolMeasure.map Function.diag = diagonalBoolMeasure := by
    rw [diagonalBoolMeasure_def]
    rfl
  rw [hdiag, mutualInfo_diagonalBoolMeasure]

/-- `uniformBoolMeasure` maximizes `channelMutualInfo · Kernel.id` over all probability measures on
`Bool`. -/
theorem channelMutualInfo_id_le_uniformBoolMeasure (μ : Measure Bool) [IsProbabilityMeasure μ] :
    channelMutualInfo μ Kernel.id ≤ channelMutualInfo uniformBoolMeasure Kernel.id := by
  rw [channelMutualInfo_uniformBoolMeasure_id]
  refine channelMutualInfo_le_of_ae_klDiv_le (ν := uniformBoolMeasure) (Eventually.of_forall ?_)
  intro b
  rw [Kernel.id_apply, klDiv_dirac_uniformBoolMeasure]

/-- **Sharpness witness on the noiseless binary channel**: `uniformBoolMeasure` achieves strictly
positive finite capacity `ENNReal.ofReal (Real.log 2)` over all probability measures on `Bool`, and
at `μ = Measure.dirac true` the output KL divergence gap `klDiv (Kernel.id ∘ₘ Measure.dirac true)
(Kernel.id ∘ₘ uniformBoolMeasure)` is strictly positive (`log 2 > 0`) and saturates Topsøe's
saddle-point inequality with exact equality. -/
theorem noiselessBool_topsoe_sharp_witness :
    let idBool : Kernel Bool Bool := Kernel.id
    0 < channelMutualInfo uniformBoolMeasure idBool ∧
      channelMutualInfo uniformBoolMeasure idBool ≠ ∞ ∧
      (∀ ν : Measure Bool, IsProbabilityMeasure ν →
        channelMutualInfo ν idBool ≤ channelMutualInfo uniformBoolMeasure idBool) ∧
      0 < klDiv (idBool ∘ₘ Measure.dirac true) (idBool ∘ₘ uniformBoolMeasure) ∧
      klDiv (idBool ∘ₘ Measure.dirac true) (idBool ∘ₘ uniformBoolMeasure) +
          channelMutualInfo (Measure.dirac true) idBool =
        channelMutualInfo uniformBoolMeasure idBool := by
  intro idBool
  refine ⟨?_, ?_, fun ν _ ↦ channelMutualInfo_id_le_uniformBoolMeasure ν, ?_, ?_⟩
  · rw [channelMutualInfo_uniformBoolMeasure_id, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [channelMutualInfo_uniformBoolMeasure_id]
    exact ENNReal.ofReal_ne_top
  · rw [comp_dirac_eq, Kernel.id_apply, Measure.id_comp, klDiv_dirac_uniformBoolMeasure,
      ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [comp_dirac_eq, Kernel.id_apply, Measure.id_comp, klDiv_dirac_uniformBoolMeasure,
      channelMutualInfo_dirac, add_zero, channelMutualInfo_uniformBoolMeasure_id]

/-- **Strict-slack witness for Topsøe's saddle-point inequality**: there exist a Markov kernel
`κ : Kernel (Fin 3) Bool`, a capacity-achieving input probability measure `μ_star` on `Fin 3` with
`0 < channelMutualInfo μ_star κ < ∞`, and an input probability measure `μ` (`Measure.dirac 2`) for
which `klDiv (κ ∘ₘ μ) (κ ∘ₘ μ_star) + channelMutualInfo μ κ < channelMutualInfo μ_star κ`. -/
theorem exists_topsoe_strict_lt_witness :
    ∃ (κ : Kernel (Fin 3) Bool) (_ : IsMarkovKernel κ)
      (μ_star μ : Measure (Fin 3)) (_ : IsProbabilityMeasure μ_star) (_ : IsProbabilityMeasure μ),
      0 < channelMutualInfo μ_star κ ∧
        channelMutualInfo μ_star κ ≠ ∞ ∧
        (∀ ν : Measure (Fin 3), IsProbabilityMeasure ν →
          channelMutualInfo ν κ ≤ channelMutualInfo μ_star κ) ∧
        klDiv (κ ∘ₘ μ) (κ ∘ₘ μ_star) + channelMutualInfo μ κ < channelMutualInfo μ_star κ := by
  let f : Fin 3 → Measure Bool := ![Measure.dirac false, Measure.dirac true, uniformBoolMeasure]
  let κ : Kernel (Fin 3) Bool := ⟨f, measurable_of_countable f⟩
  have hκ_apply : ∀ i : Fin 3, κ i = f i := fun _ ↦ rfl
  have hκ_markov : IsMarkovKernel κ :=
    ⟨fun i ↦ by rw [hκ_apply]; fin_cases i <;> dsimp [f] <;> infer_instance⟩
  have hhalf : (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) = 1 := by norm_num
  let μ_star : Measure (Fin 3) :=
    ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1
  have hμ_star_prob : IsProbabilityMeasure μ_star :=
    isProbabilityMeasure_ennreal_smul_add (Measure.dirac 0) (Measure.dirac 1) hhalf
  have hcomp_star : κ ∘ₘ μ_star = uniformBoolMeasure := by
    rw [comp_ennreal_smul_add, comp_dirac_eq, comp_dirac_eq, hκ_apply 0, hκ_apply 1]
    dsimp [f]
    rw [uniformBoolMeasure_def, ENNReal.smul_def, ENNReal.smul_def]
  have hle_log2 : ∀ x : Fin 3, klDiv (κ x) (κ ∘ₘ μ_star) ≤ ENNReal.ofReal (Real.log 2) := by
    intro x
    rw [hcomp_star, hκ_apply]
    fin_cases x <;> simp [f]
  have hae_eq : ∀ᵐ x ∂μ_star, klDiv (κ x) (κ ∘ₘ μ_star) = ENNReal.ofReal (Real.log 2) := by
    rw [ae_iff]
    have hnull : μ_star {x : Fin 3 |
        klDiv (κ x) (κ ∘ₘ μ_star) ≠ ENNReal.ofReal (Real.log 2)} ≤ μ_star {2} := by
      refine measure_mono fun x hx ↦ ?_
      fin_cases x
      · exfalso; exact hx (by simp [hcomp_star, hκ_apply, f])
      · exfalso; exact hx (by simp [hcomp_star, hκ_apply, f])
      · rfl
    have h2 : μ_star {2} = 0 := by simp [μ_star]
    exact nonpos_iff_eq_zero.1 (hnull.trans_eq h2)
  have hcap_eq : channelMutualInfo μ_star κ = ENNReal.ofReal (Real.log 2) := by
    rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_congr_ae hae_eq, lintegral_const,
      measure_univ, mul_one]
  refine ⟨κ, hκ_markov, μ_star, Measure.dirac 2, hμ_star_prob, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [hcap_eq, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [hcap_eq]
    exact ENNReal.ofReal_ne_top
  · intro ν _
    rw [hcap_eq]
    exact channelMutualInfo_le_of_ae_klDiv_le (Eventually.of_forall hle_log2)
  · rw [comp_dirac_eq, hκ_apply 2, hcomp_star, channelMutualInfo_dirac, add_zero, hcap_eq]
    dsimp [f]
    rw [klDiv_self, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two

end Witnesses

end InformationTheory
